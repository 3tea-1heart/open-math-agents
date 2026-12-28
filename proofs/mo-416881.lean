import OMAStatements.S_mo_416881

namespace Mo416881

universe u

-- BEGIN SHARED ALG DEFS

structure FinAltDivRing (R : Type u) extends AddCommGroup R where
  one : R
  mul : R → R → R
  inv : R → R
  zero_ne_one : (0 : R) ≠ one
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (b + c) = mul a b + mul a c
  right_distrib : ∀ a b c, mul (a + b) c = mul a c + mul b c
  left_inv_prop : ∀ a, a ≠ 0 → ∀ b, mul (inv a) (mul a b) = b
  right_inv_prop : ∀ a, a ≠ 0 → ∀ b, mul (mul b a) (inv a) = b
-- END SHARED ALG DEFS

namespace FinAltDivRing

private lemma mul_zero {R : Type u} (A : FinAltDivRing R) (a : R) :
    letI := A.toAddCommGroup
    A.mul a 0 = 0 := by
  let _ := A.toAddCommGroup
  have h : A.mul a 0 + A.mul a 0 = A.mul a 0 + 0 := by
    rw [← A.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

private lemma zero_mul {R : Type u} (A : FinAltDivRing R) (a : R) :
    letI := A.toAddCommGroup
    A.mul 0 a = 0 := by
  let _ := A.toAddCommGroup
  have h : A.mul 0 a + A.mul 0 a = A.mul 0 a + 0 := by
    rw [← A.right_distrib, add_zero, add_zero]
  exact add_left_cancel h

private lemma mul_neg {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    A.mul a (-b) = -A.mul a b := by
  let _ := A.toAddCommGroup
  apply eq_neg_of_add_eq_zero_left
  rw [← A.left_distrib, neg_add_cancel, mul_zero]

private lemma neg_mul {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    A.mul (-a) b = -A.mul a b := by
  let _ := A.toAddCommGroup
  apply eq_neg_of_add_eq_zero_left
  rw [← A.right_distrib, neg_add_cancel, zero_mul]

private lemma mul_sub {R : Type u} (A : FinAltDivRing R) (a b c : R) :
    letI := A.toAddCommGroup
    A.mul a (b - c) = A.mul a b - A.mul a c := by
  let _ := A.toAddCommGroup
  rw [sub_eq_add_neg, A.left_distrib, mul_neg, ← sub_eq_add_neg]

private lemma sub_mul {R : Type u} (A : FinAltDivRing R) (a b c : R) :
    letI := A.toAddCommGroup
    A.mul (a - b) c = A.mul a c - A.mul b c := by
  let _ := A.toAddCommGroup
  rw [sub_eq_add_neg, A.right_distrib, neg_mul, ← sub_eq_add_neg]

private lemma inv_ne_zero {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → A.inv a ≠ 0 := by
  let _ := A.toAddCommGroup
  intro ha h0
  have h := A.left_inv_prop a ha A.one
  rw [h0, zero_mul] at h
  exact A.zero_ne_one h

private lemma inv_mul_self {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → A.mul (A.inv a) a = A.one := by
  let _ := A.toAddCommGroup
  intro ha
  have h := A.left_inv_prop a ha A.one
  rwa [A.mul_one] at h

private lemma mul_inv_self {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → A.mul a (A.inv a) = A.one := by
  let _ := A.toAddCommGroup
  intro ha
  have h := A.right_inv_prop a ha A.one
  rwa [A.one_mul] at h

private lemma inv_inv {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → A.inv (A.inv a) = a := by
  let _ := A.toAddCommGroup
  intro ha
  have h := A.left_inv_prop (A.inv a) (inv_ne_zero A ha) a
  rw [inv_mul_self A ha, A.mul_one] at h
  exact h

private lemma mul_inv_cancel_left {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → ∀ b, A.mul a (A.mul (A.inv a) b) = b := by
  let _ := A.toAddCommGroup
  intro ha b
  have h := A.left_inv_prop (A.inv a) (inv_ne_zero A ha) b
  rwa [inv_inv A ha] at h

private lemma mul_eq_zero {R : Type u} (A : FinAltDivRing R) {a b : R} :
    letI := A.toAddCommGroup
    A.mul a b = 0 → a = 0 ∨ b = 0 := by
  let _ := A.toAddCommGroup
  intro h
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := A.left_inv_prop a ha b
    rw [h, mul_zero] at h1
    exact h1.symm

private def op {R : Type u} (A : FinAltDivRing R) : FinAltDivRing R where
  toAddCommGroup := A.toAddCommGroup
  one := A.one
  mul x y := A.mul y x
  inv := A.inv
  zero_ne_one := A.zero_ne_one
  one_mul := A.mul_one
  mul_one := A.one_mul
  left_distrib a b c := A.right_distrib b c a
  right_distrib a b c := A.left_distrib c a b
  left_inv_prop a ha b := A.right_inv_prop a ha b
  right_inv_prop a ha b := A.left_inv_prop a ha b

private def leftOp {R : Type u} (A : FinAltDivRing R) (a : R) :
    letI := A.toAddCommGroup
    AddMonoid.End R :=
  letI := A.toAddCommGroup
  { toFun := A.mul a
    map_zero' := mul_zero A a
    map_add' := A.left_distrib a }

private lemma leftOp_zero {R : Type u} (A : FinAltDivRing R) :
    letI := A.toAddCommGroup
    leftOp A 0 = 0 := by
  let _ := A.toAddCommGroup
  exact AddMonoidHom.ext fun b => zero_mul A b

private lemma leftOp_add {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    leftOp A (a + b) = leftOp A a + leftOp A b := by
  let _ := A.toAddCommGroup
  exact AddMonoidHom.ext fun c => A.right_distrib a b c

private lemma leftOp_neg {R : Type u} (A : FinAltDivRing R) (a : R) :
    letI := A.toAddCommGroup
    leftOp A (-a) = -leftOp A a := by
  let _ := A.toAddCommGroup
  exact AddMonoidHom.ext fun c => neg_mul A a c

private lemma leftOp_sub {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    leftOp A (a - b) = leftOp A a - leftOp A b := by
  let _ := A.toAddCommGroup
  exact AddMonoidHom.ext fun c => sub_mul A a b c

private lemma leftOp_mul_inv {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → leftOp A a * leftOp A (A.inv a) = 1 := by
  let _ := A.toAddCommGroup
  intro ha
  exact AddMonoidHom.ext fun b => mul_inv_cancel_left A ha b

private lemma leftOp_inv_mul {R : Type u} (A : FinAltDivRing R) {a : R} :
    letI := A.toAddCommGroup
    a ≠ 0 → leftOp A (A.inv a) * leftOp A a = 1 := by
  let _ := A.toAddCommGroup
  intro ha
  exact AddMonoidHom.ext fun b => A.left_inv_prop a ha b

private lemma leftOp_inj {R : Type u} (A : FinAltDivRing R) {a b : R} :
    letI := A.toAddCommGroup
    leftOp A a = leftOp A b → a = b := by
  let _ := A.toAddCommGroup
  intro h
  have h1 : A.mul a A.one = A.mul b A.one := congrArg (fun f : AddMonoid.End R => f A.one) h
  rwa [A.mul_one, A.mul_one] at h1

private lemma left_bol {R : Type u} (A : FinAltDivRing R) (a b z : R) :
    A.mul a (A.mul b (A.mul a z)) = A.mul (A.mul a (A.mul b a)) z := by
  let _ := A.toAddCommGroup
  by_cases ha : a = 0
  · subst ha
    simp [zero_mul, mul_zero]
  by_cases hb : b = 0
  · subst hb
    simp [zero_mul, mul_zero]
  by_cases hd : A.inv b - a = 0
  · have hab : a = A.inv b := (sub_eq_zero.mp hd).symm
    rw [hab, mul_inv_cancel_left A hb, mul_inv_self A hb, A.mul_one]
  set d := A.inv b - a with hd_def
  set s := A.inv a + A.inv d with hs_def
  have hs : s ≠ 0 := by
    intro hs0
    have hsum : leftOp A (A.inv a) + leftOp A (A.inv d) = 0 := by
      rw [← leftOp_add, ← hs_def, hs0, leftOp_zero]
    have hneg : leftOp A (A.inv d) = -leftOp A (A.inv a) :=
      eq_neg_of_add_eq_zero_right hsum
    have hcalc : leftOp A a = leftOp A (a - A.inv b) := by
      calc leftOp A a
          = (leftOp A d * leftOp A (A.inv d)) * leftOp A a := by
            rw [leftOp_mul_inv A hd, _root_.one_mul]
        _ = leftOp A d * (-leftOp A (A.inv a)) * leftOp A a := by rw [hneg]
        _ = -(leftOp A d * (leftOp A (A.inv a) * leftOp A a)) := by
            rw [_root_.mul_neg, _root_.neg_mul, _root_.mul_assoc]
        _ = -leftOp A d := by rw [leftOp_inv_mul A ha, _root_.mul_one]
        _ = leftOp A (-d) := (leftOp_neg A d).symm
        _ = leftOp A (a - A.inv b) := by rw [hd_def, neg_sub]
    have heq := leftOp_inj A hcalc
    have hinvb : A.inv b = 0 := by
      have : a - (a - A.inv b) = 0 := sub_eq_zero.mpr heq
      simpa using this
    exact inv_ne_zero A hb hinvb
  set Aop := leftOp A a
  set Bop := leftOp A b
  set Dop := leftOp A d
  set Sop := leftOp A s
  have hDop : Dop * (Bop * Aop) = Aop - Aop * Bop * Aop := by
    calc Dop * (Bop * Aop)
        = (leftOp A (A.inv b) - Aop) * (Bop * Aop) := by
          dsimp only [Dop, Aop]; rw [hd_def, leftOp_sub]
      _ = leftOp A (A.inv b) * (Bop * Aop) - Aop * (Bop * Aop) := _root_.sub_mul _ _ _
      _ = (leftOp A (A.inv b) * Bop) * Aop - Aop * Bop * Aop := by
          rw [_root_.mul_assoc, _root_.mul_assoc]
      _ = Aop - Aop * Bop * Aop := by rw [leftOp_inv_mul A hb, _root_.one_mul]
  have hSop : Sop * (Aop - Aop * Bop * Aop) = 1 := by
    calc Sop * (Aop - Aop * Bop * Aop)
        = (leftOp A (A.inv a) + leftOp A (A.inv d)) * (Aop - Aop * Bop * Aop) := by
          dsimp only [Sop]; rw [hs_def, leftOp_add]
      _ = leftOp A (A.inv a) * (Aop - Aop * Bop * Aop) +
          leftOp A (A.inv d) * (Aop - Aop * Bop * Aop) := _root_.add_mul _ _ _
      _ = (leftOp A (A.inv a) * Aop - (leftOp A (A.inv a) * Aop) * (Bop * Aop)) +
          (leftOp A (A.inv d) * Dop) * (Bop * Aop) := by
          rw [_root_.mul_sub, ← hDop, ← _root_.mul_assoc (leftOp A (A.inv d)),
            _root_.mul_assoc Aop Bop Aop, ← _root_.mul_assoc (leftOp A (A.inv a))]
      _ = (1 - Bop * Aop) + Bop * Aop := by
          rw [leftOp_inv_mul A ha, leftOp_inv_mul A hd, _root_.one_mul]
      _ = 1 := sub_add_cancel _ _
  have hsub : Aop - Aop * Bop * Aop = leftOp A (A.inv s) := by
    calc Aop - Aop * Bop * Aop
        = (leftOp A (A.inv s) * Sop) * (Aop - Aop * Bop * Aop) := by
          rw [leftOp_inv_mul A hs, _root_.one_mul]
      _ = leftOp A (A.inv s) * (Sop * (Aop - Aop * Bop * Aop)) := _root_.mul_assoc _ _ _
      _ = leftOp A (A.inv s) := by rw [hSop, _root_.mul_one]
  have hABA : Aop * Bop * Aop = leftOp A (a - A.inv s) := by
    rw [leftOp_sub, ← hsub]
    dsimp only [Aop]
    abel
  have hc : A.mul a (A.mul b a) = a - A.inv s := by
    have h1 : A.mul a (A.mul b (A.mul a A.one)) = A.mul (a - A.inv s) A.one :=
      congrArg (fun f : AddMonoid.End R => f A.one) hABA
    rwa [A.mul_one, A.mul_one] at h1
  have hz : A.mul a (A.mul b (A.mul a z)) = A.mul (a - A.inv s) z :=
    congrArg (fun f : AddMonoid.End R => f z) hABA
  rwa [← hc] at hz

private lemma left_alt {R : Type u} (A : FinAltDivRing R) (a z : R) :
    A.mul a (A.mul a z) = A.mul (A.mul a a) z := by
  have h := left_bol A a A.one z
  simpa [A.one_mul] using h

private lemma right_alt {R : Type u} (A : FinAltDivRing R) (z a : R) :
    A.mul (A.mul z a) a = A.mul z (A.mul a a) :=
  left_alt A.op a z

private def assoc {R : Type u} (A : FinAltDivRing R) (x y z : R) : R :=
  letI := A.toAddCommGroup
  A.mul (A.mul x y) z - A.mul x (A.mul y z)

private lemma assoc_zero_left {R : Type u} (A : FinAltDivRing R) (y z : R) :
    letI := A.toAddCommGroup
    assoc A 0 y z = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, zero_mul]

private lemma assoc_zero_mid {R : Type u} (A : FinAltDivRing R) (x z : R) :
    letI := A.toAddCommGroup
    assoc A x 0 z = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, mul_zero, zero_mul]

private lemma assoc_zero_right {R : Type u} (A : FinAltDivRing R) (x y : R) :
    letI := A.toAddCommGroup
    assoc A x y 0 = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, mul_zero]

private lemma assoc_one_left {R : Type u} (A : FinAltDivRing R) (y z : R) :
    letI := A.toAddCommGroup
    assoc A A.one y z = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, A.one_mul]

private lemma assoc_one_mid {R : Type u} (A : FinAltDivRing R) (x z : R) :
    letI := A.toAddCommGroup
    assoc A x A.one z = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, A.mul_one, A.one_mul]

private lemma assoc_one_right {R : Type u} (A : FinAltDivRing R) (x y : R) :
    letI := A.toAddCommGroup
    assoc A x y A.one = 0 := by
  let _ := A.toAddCommGroup
  simp [assoc, A.mul_one]

private lemma assoc_add_left {R : Type u} (A : FinAltDivRing R) (x₁ x₂ y z : R) :
    letI := A.toAddCommGroup
    assoc A (x₁ + x₂) y z = assoc A x₁ y z + assoc A x₂ y z := by
  let _ := A.toAddCommGroup
  simp only [assoc, A.right_distrib]
  abel

private lemma assoc_add_mid {R : Type u} (A : FinAltDivRing R) (x y₁ y₂ z : R) :
    letI := A.toAddCommGroup
    assoc A x (y₁ + y₂) z = assoc A x y₁ z + assoc A x y₂ z := by
  let _ := A.toAddCommGroup
  simp only [assoc, A.left_distrib, A.right_distrib]
  abel

private lemma assoc_add_right {R : Type u} (A : FinAltDivRing R) (x y z₁ z₂ : R) :
    letI := A.toAddCommGroup
    assoc A x y (z₁ + z₂) = assoc A x y z₁ + assoc A x y z₂ := by
  let _ := A.toAddCommGroup
  simp only [assoc, A.left_distrib]
  abel

private lemma assoc_neg_left {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A (-x) y z = -assoc A x y z := by
  let _ := A.toAddCommGroup
  simp only [assoc, neg_mul]
  abel

private lemma assoc_neg_mid {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A x (-y) z = -assoc A x y z := by
  let _ := A.toAddCommGroup
  simp only [assoc, mul_neg, neg_mul]
  abel

private lemma assoc_neg_right {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A x y (-z) = -assoc A x y z := by
  let _ := A.toAddCommGroup
  simp only [assoc, mul_neg]
  abel

private lemma assoc_self_left {R : Type u} (A : FinAltDivRing R) (x y : R) :
    letI := A.toAddCommGroup
    assoc A x x y = 0 := by
  let _ := A.toAddCommGroup
  exact sub_eq_zero.mpr (left_alt A x y).symm

private lemma assoc_self_right {R : Type u} (A : FinAltDivRing R) (x y : R) :
    letI := A.toAddCommGroup
    assoc A x y y = 0 := by
  let _ := A.toAddCommGroup
  exact sub_eq_zero.mpr (right_alt A x y)

private lemma assoc_swap_12 {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A x y z = -assoc A y x z := by
  let _ := A.toAddCommGroup
  have h : assoc A (x + y) (x + y) z = 0 := assoc_self_left A (x + y) z
  rw [assoc_add_left, assoc_add_mid, assoc_add_mid, assoc_self_left, assoc_self_left,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma assoc_swap_23 {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A x y z = -assoc A x z y := by
  let _ := A.toAddCommGroup
  have h : assoc A x (y + z) (y + z) = 0 := assoc_self_right A x (y + z)
  rw [assoc_add_mid, assoc_add_right, assoc_add_right, assoc_self_right, assoc_self_right,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma assoc_swap_13 {R : Type u} (A : FinAltDivRing R) (x y z : R) :
    letI := A.toAddCommGroup
    assoc A x y z = -assoc A z y x := by
  let _ := A.toAddCommGroup
  rw [assoc_swap_12 A x y z, assoc_swap_23 A y x z, neg_neg, assoc_swap_12 A y z x]

private lemma assoc_self_outer {R : Type u} (A : FinAltDivRing R) (x y : R) :
    letI := A.toAddCommGroup
    assoc A x y x = 0 := by
  let _ := A.toAddCommGroup
  rw [assoc_swap_12, assoc_self_right, neg_zero]

private lemma teichmuller {R : Type u} (A : FinAltDivRing R) (w x y z : R) :
    letI := A.toAddCommGroup
    A.mul w (assoc A x y z) + A.mul (assoc A w x y) z =
      assoc A (A.mul w x) y z - assoc A w (A.mul x y) z + assoc A w x (A.mul y z) := by
  let _ := A.toAddCommGroup
  simp only [assoc, mul_sub, sub_mul]
  abel

private lemma left_bol_assoc {R : Type u} (A : FinAltDivRing R) (a b d : R) :
    letI := A.toAddCommGroup
    A.mul a (assoc A b a d) + assoc A a (A.mul b a) d = 0 := by
  let _ := A.toAddCommGroup
  simp only [assoc, mul_sub]
  rw [left_bol]
  abel

private inductive Mon {R : Type u} (A : FinAltDivRing R) (a b : R) : ℕ → R → Prop
  | one : Mon A a b 1 A.one
  | genA : Mon A a b 1 a
  | genB : Mon A a b 1 b
  | mul {i j : ℕ} {u v : R} : Mon A a b i u → Mon A a b j v → Mon A a b (i + j) (A.mul u v)

private lemma Mon.pos {R : Type u} {A : FinAltDivRing R} {a b : R} {d : ℕ} {x : R}
    (h : Mon A a b d x) : 1 ≤ d := by
  induction h with
  | one => exact le_rfl
  | genA => exact le_rfl
  | genB => exact le_rfl
  | mul _ _ ihi ihj => omega

private lemma Mon.eq_one_cases {R : Type u} {A : FinAltDivRing R} {a b : R} {x : R}
    (h : Mon A a b 1 x) : x = A.one ∨ x = a ∨ x = b := by
  generalize hd : 1 = d at h
  cases h with
  | one => exact Or.inl rfl
  | genA => exact Or.inr (Or.inl rfl)
  | genB => exact Or.inr (Or.inr rfl)
  | mul hu hv =>
    have := hu.pos
    have := hv.pos
    omega

private lemma Mon.gt_one_cases {R : Type u} {A : FinAltDivRing R} {a b : R} {d : ℕ} {x : R}
    (h : Mon A a b d x) (hd : 1 < d) :
    ∃ i j u v, 1 ≤ i ∧ 1 ≤ j ∧ i + j = d ∧ Mon A a b i u ∧ Mon A a b j v ∧ x = A.mul u v := by
  cases h with
  | one => omega
  | genA => omega
  | genB => omega
  | mul hu hv => exact ⟨_, _, _, _, hu.pos, hv.pos, rfl, hu, hv, rfl⟩

private lemma assoc_mon_zero {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    ∀ D d₁ d₂ d₃, d₁ + d₂ + d₃ = D →
      ∀ m₁ m₂ m₃, Mon A a b d₁ m₁ → Mon A a b d₂ m₂ → Mon A a b d₃ m₃ →
        assoc A m₁ m₂ m₃ = 0 := by
  let _ := A.toAddCommGroup
  intro D
  induction D using Nat.strong_induction_on with
  | h D ihD =>
    have hpeel : ∀ k, 2 ≤ k → k < D → ∀ m, Mon A a b k m →
        ∃ s t, Mon A a b (k - 1) s ∧ Mon A a b 1 t ∧ m = A.mul s t := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro hk2 hkD m hm
        obtain ⟨i, j, u, v, hi, hj, hij, hu, hv, rfl⟩ := hm.gt_one_cases (by omega)
        by_cases hj1 : j = 1
        · subst hj1
          have hi_eq : i = k - 1 := by omega
          subst hi_eq
          exact ⟨u, v, hu, hv, rfl⟩
        · obtain ⟨v₁, t, hv₁, ht, rfl⟩ := ihk j (by omega) (by omega) (by omega) v hv
          have hassoc : assoc A u v₁ t = 0 :=
            ihD k hkD i (j - 1) 1 (by omega) u v₁ t hu hv₁ ht
          have hmul : A.mul u (A.mul v₁ t) = A.mul (A.mul u v₁) t :=
            (sub_eq_zero.mp hassoc).symm
          have hdeg : i + (j - 1) = k - 1 := by omega
          exact ⟨A.mul u v₁, t, hdeg ▸ Mon.mul hu hv₁, ht, hmul⟩
    have hinner : ∀ S d₁ d₂ d₃, d₁ + d₂ + d₃ = D → d₁ + d₃ = S →
        ∀ m₁ m₂ m₃, Mon A a b d₁ m₁ → Mon A a b d₂ m₂ → Mon A a b d₃ m₃ →
          assoc A m₁ m₂ m₃ = 0 := by
      intro S
      induction S using Nat.strong_induction_on with
      | h S ihS =>
        have hstep1 : ∀ d₁ d₂ d₃, 1 < d₁ → d₁ + d₂ + d₃ = D → d₁ + d₃ = S →
            ∀ m₁ m₂ m₃, Mon A a b d₁ m₁ → Mon A a b d₂ m₂ → Mon A a b d₃ m₃ →
              assoc A m₁ m₂ m₃ = 0 := by
          intro d₁ d₂ d₃ hd₁ hD hS m₁ m₂ m₃ hm₁ hm₂ hm₃
          have hd₂ := hm₂.pos
          have hd₃ := hm₃.pos
          obtain ⟨i, j, u, v, hi, hj, hij, hu, hv, rfl⟩ := hm₁.gt_one_cases hd₁
          have h1 : assoc A v m₂ m₃ = 0 :=
            ihD (j + d₂ + d₃) (by omega) j d₂ d₃ rfl v m₂ m₃ hv hm₂ hm₃
          have h2 : assoc A u v m₂ = 0 :=
            ihD (i + j + d₂) (by omega) i j d₂ rfl u v m₂ hu hv hm₂
          have h3 : assoc A u (A.mul v m₂) m₃ = 0 :=
            ihS (i + d₃) (by omega) i (j + d₂) d₃ (by omega) rfl u (A.mul v m₂) m₃
              hu (Mon.mul hv hm₂) hm₃
          have h4 : assoc A u v (A.mul m₂ m₃) = 0 := by
            rw [assoc_swap_23]
            have h4' : assoc A u (A.mul m₂ m₃) v = 0 :=
              ihS (i + j) (by omega) i (d₂ + d₃) j (by omega) rfl u (A.mul m₂ m₃) v
                hu (Mon.mul hm₂ hm₃) hv
            rw [h4', neg_zero]
          have hT := teichmuller A u v m₂ m₃
          rw [h1, h2, h3, h4, mul_zero, zero_mul] at hT
          simpa using hT.symm
        intro d₁ d₂ d₃ hD hS m₁ m₂ m₃ hm₁ hm₂ hm₃
        have hd₁ := hm₁.pos
        have hd₂ := hm₂.pos
        have hd₃ := hm₃.pos
        by_cases h1gt : 1 < d₁
        · exact hstep1 d₁ d₂ d₃ h1gt hD hS m₁ m₂ m₃ hm₁ hm₂ hm₃
        by_cases h3gt : 1 < d₃
        · rw [assoc_swap_13]
          have h0 := hstep1 d₃ d₂ d₁ h3gt (by omega) (by omega) m₃ m₂ m₁ hm₃ hm₂ hm₁
          rw [h0, neg_zero]
        have hd1 : d₁ = 1 := by omega
        have hd3 : d₃ = 1 := by omega
        subst hd1 hd3
        by_cases hm1_one : m₁ = A.one
        · rw [hm1_one, assoc_one_left]
        by_cases hm3_one : m₃ = A.one
        · rw [hm3_one, assoc_one_right]
        by_cases hm13 : m₁ = m₃
        · rw [hm13, assoc_self_outer]
        have hgen : ∀ t, Mon A a b 1 t → t = A.one ∨ t = m₁ ∨ t = m₃ := by
          intro t ht
          rcases hm₁.eq_one_cases with h | h | h
          · exact absurd h hm1_one
          · rcases hm₃.eq_one_cases with h' | h' | h'
            · exact absurd h' hm3_one
            · exact absurd (h.trans h'.symm) hm13
            · rcases ht.eq_one_cases with ht' | ht' | ht'
              · exact Or.inl ht'
              · exact Or.inr (Or.inl (ht'.trans h.symm))
              · exact Or.inr (Or.inr (ht'.trans h'.symm))
          · rcases hm₃.eq_one_cases with h' | h' | h'
            · exact absurd h' hm3_one
            · rcases ht.eq_one_cases with ht' | ht' | ht'
              · exact Or.inl ht'
              · exact Or.inr (Or.inr (ht'.trans h'.symm))
              · exact Or.inr (Or.inl (ht'.trans h.symm))
            · exact absurd (h.trans h'.symm) hm13
        by_cases hd2_one : d₂ = 1
        · subst hd2_one
          rcases hgen m₂ hm₂ with hm2 | hm2 | hm2
          · rw [hm2]; exact assoc_one_mid A m₁ m₃
          · rw [hm2]; exact assoc_self_left A m₁ m₃
          · rw [hm2]; exact assoc_self_right A m₁ m₃
        · obtain ⟨s, t, hs, ht, rfl⟩ := hpeel d₂ (by omega) (by omega) m₂ hm₂
          rcases hgen t ht with ht1 | ht1 | ht1
          · rw [ht1, A.mul_one]
            exact ihD (1 + (d₂ - 1) + 1) (by omega) 1 (d₂ - 1) 1 rfl m₁ s m₃ hm₁ hs hm₃
          · rw [ht1]
            have hbol := left_bol_assoc A m₁ s m₃
            have h0 : assoc A s m₁ m₃ = 0 :=
              ihD ((d₂ - 1) + 1 + 1) (by omega) (d₂ - 1) 1 1 rfl s m₁ m₃ hs hm₁ hm₃
            rw [h0, mul_zero, zero_add] at hbol
            exact hbol
          · rw [ht1, assoc_swap_13]
            have hbol := left_bol_assoc A m₃ s m₁
            have h0 : assoc A s m₃ m₁ = 0 :=
              ihD ((d₂ - 1) + 1 + 1) (by omega) (d₂ - 1) 1 1 rfl s m₃ m₁ hs hm₃ hm₁
            rw [h0, mul_zero, zero_add] at hbol
            rw [hbol, neg_zero]
    intro d₁ d₂ d₃ hD m₁ m₂ m₃ hm₁ hm₂ hm₃
    exact hinner (d₁ + d₃) d₁ d₂ d₃ hD rfl m₁ m₂ m₃ hm₁ hm₂ hm₃

private def sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    AddSubgroup R :=
  letI := A.toAddCommGroup
  AddSubgroup.closure {x : R | ∃ d, Mon A a b d x}

private lemma one_mem_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    A.one ∈ sub2 A a b := by
  let _ := A.toAddCommGroup
  exact AddSubgroup.subset_closure ⟨1, Mon.one⟩

private lemma left_mem_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    a ∈ sub2 A a b := by
  let _ := A.toAddCommGroup
  exact AddSubgroup.subset_closure ⟨1, Mon.genA⟩

private lemma right_mem_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    b ∈ sub2 A a b := by
  let _ := A.toAddCommGroup
  exact AddSubgroup.subset_closure ⟨1, Mon.genB⟩

private lemma mul_mem_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    ∀ {x y : R}, x ∈ sub2 A a b → y ∈ sub2 A a b → A.mul x y ∈ sub2 A a b := by
  let _ := A.toAddCommGroup
  intro x y hx hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, hix⟩
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨j, hjy⟩
      exact AddSubgroup.subset_closure ⟨i + j, Mon.mul hix hjy⟩
    | zero =>
      rw [mul_zero]
      exact (sub2 A a b).zero_mem
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [A.left_distrib]
      exact (sub2 A a b).add_mem ih₁ ih₂
    | neg y _ ih =>
      rw [mul_neg]
      exact (sub2 A a b).neg_mem ih
  | zero =>
    rw [zero_mul]
    exact (sub2 A a b).zero_mem
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [A.right_distrib]
    exact (sub2 A a b).add_mem ih₁ ih₂
  | neg x _ ih =>
    rw [neg_mul]
    exact (sub2 A a b).neg_mem ih

private lemma assoc_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    ∀ {x y z : R}, x ∈ sub2 A a b → y ∈ sub2 A a b → z ∈ sub2 A a b → assoc A x y z = 0 := by
  let _ := A.toAddCommGroup
  intro x y z hx hy hz
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨d₁, hm₁⟩
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨d₂, hm₂⟩
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨d₃, hm₃⟩
        exact assoc_mon_zero A a b (d₁ + d₂ + d₃) d₁ d₂ d₃ rfl x y z hm₁ hm₂ hm₃
      | zero => exact assoc_zero_right A x y
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [assoc_add_right, ih₁, ih₂, add_zero]
      | neg z _ ih => rw [assoc_neg_right, ih, neg_zero]
    | zero => exact assoc_zero_mid A x z
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [assoc_add_mid, ih₁, ih₂, add_zero]
    | neg y _ ih => rw [assoc_neg_mid, ih, neg_zero]
  | zero => exact assoc_zero_left A y z
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [assoc_add_left, ih₁, ih₂, add_zero]
  | neg x _ ih => rw [assoc_neg_left, ih, neg_zero]

private lemma mul_assoc_sub2 {R : Type u} (A : FinAltDivRing R) (a b : R) :
    letI := A.toAddCommGroup
    ∀ {x y z : R}, x ∈ sub2 A a b → y ∈ sub2 A a b → z ∈ sub2 A a b →
      A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  let _ := A.toAddCommGroup
  intro x y z hx hy hz
  exact sub_eq_zero.mp (assoc_sub2 A a b hx hy hz)

theorem mul_assoc {R : Type u} (A : FinAltDivRing R) [Finite R] (a b c : R) :
    A.mul (A.mul a b) c = A.mul a (A.mul b c) := by
  classical
  let _ := A.toAddCommGroup
  let S := sub2 A a b
  let _ : Ring S :=
    { (inferInstance : AddCommGroup S) with
      one := ⟨A.one, one_mem_sub2 A a b⟩
      mul x y := ⟨A.mul x.1 y.1, mul_mem_sub2 A a b x.2 y.2⟩
      mul_assoc x y z := Subtype.ext (mul_assoc_sub2 A a b x.2 y.2 z.2)
      one_mul x := Subtype.ext (A.one_mul x.1)
      mul_one x := Subtype.ext (A.mul_one x.1)
      left_distrib x y z := Subtype.ext (A.left_distrib x.1 y.1 z.1)
      right_distrib x y z := Subtype.ext (A.right_distrib x.1 y.1 z.1)
      zero_mul x := Subtype.ext (zero_mul A x.1)
      mul_zero x := Subtype.ext (mul_zero A x.1) }
  have _ : Nontrivial S :=
    ⟨⟨⟨0, S.zero_mem⟩, ⟨A.one, one_mem_sub2 A a b⟩, fun h => A.zero_ne_one (congrArg Subtype.val h)⟩⟩
  have _ : NoZeroDivisors S :=
    ⟨fun {x y} h => by
      rcases mul_eq_zero A (congrArg Subtype.val h) with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hy)⟩
  have _ : IsDomain S := NoZeroDivisors.to_isDomain S
  have _ : Fintype S := Fintype.ofFinite S
  let _ : DivisionRing S := Fintype.divisionRingOfIsDomain S
  let _ : Field S := littleWedderburn S
  have _ : Finite Sˣ := Finite.of_injective Units.val Units.val_injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Sˣ)
  have hpow : ∀ n : ℕ, (((g : S) ^ n : S) : R) ∈ sub2 A g.1.1 c := by
    intro n
    induction n with
    | zero =>
      change A.one ∈ sub2 A g.1.1 c
      exact one_mem_sub2 A g.1.1 c
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_sub2 A g.1.1 c ih (left_mem_sub2 A g.1.1 c)
  have hsub : ∀ x : S, (x : R) ∈ sub2 A g.1.1 c := by
    intro x
    by_cases hx : x = 0
    · rw [hx]
      exact (sub2 A g.1.1 c).zero_mem
    · let u : Sˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := hg u
      change g ^ k = u at hk
      have hn : 0 < orderOf g := orderOf_pos g
      have hmod : g ^ (k % (orderOf g : ℤ)).toNat = u := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)),
          zpow_mod_orderOf, hk]
      have hux : x = (g : S) ^ (k % (orderOf g : ℤ)).toNat := by
        have h1 : (u : S) = ((g ^ (k % (orderOf g : ℤ)).toNat : Sˣ) : S) :=
          congrArg Units.val hmod.symm
        simpa [u] using h1
      rw [hux]
      exact hpow (k % (orderOf g : ℤ)).toNat
  have ha : a ∈ sub2 A g.1.1 c := hsub ⟨a, left_mem_sub2 A a b⟩
  have hb : b ∈ sub2 A g.1.1 c := hsub ⟨b, right_mem_sub2 A a b⟩
  have hc : c ∈ sub2 A g.1.1 c := right_mem_sub2 A g.1.1 c
  exact mul_assoc_sub2 A g.1.1 c ha hb hc

theorem mul_comm {R : Type u} (A : FinAltDivRing R) [Finite R] (a b : R) :
    A.mul a b = A.mul b a := by
  classical
  let _ : Ring R :=
    { A.toAddCommGroup with
      one := A.one
      mul := A.mul
      mul_assoc := A.mul_assoc
      one_mul := A.one_mul
      mul_one := A.mul_one
      left_distrib := A.left_distrib
      right_distrib := A.right_distrib
      zero_mul := zero_mul A
      mul_zero := mul_zero A }
  have _ : Nontrivial R := ⟨⟨0, A.one, A.zero_ne_one⟩⟩
  have _ : NoZeroDivisors R := ⟨fun h => mul_eq_zero A h⟩
  have _ : IsDomain R := NoZeroDivisors.to_isDomain R
  have _ : Fintype R := Fintype.ofFinite R
  let _ : DivisionRing R := Fintype.divisionRingOfIsDomain R
  let _ : Field R := littleWedderburn R
  exact _root_.mul_comm a b

theorem exists_field_type0 {R : Type u} (A : FinAltDivRing R) [Finite R] :
    letI := A.toAddCommGroup
    ∃ (F : Type) (_ : Field F), Finite F ∧ ∃ (e : R ≃ F),
      e 0 = 0 ∧ e A.one = 1 ∧ (∀ x y, e (x + y) = e x + e y) ∧ (∀ x y, e (A.mul x y) = e x * e y) := by
  classical
  let _ : Ring R :=
    { A.toAddCommGroup with
      one := A.one
      mul := A.mul
      mul_assoc := A.mul_assoc
      one_mul := A.one_mul
      mul_one := A.mul_one
      left_distrib := A.left_distrib
      right_distrib := A.right_distrib
      zero_mul := zero_mul A
      mul_zero := mul_zero A }
  have _ : Nontrivial R := ⟨⟨0, A.one, A.zero_ne_one⟩⟩
  have _ : NoZeroDivisors R := ⟨fun h => mul_eq_zero A h⟩
  have _ : IsDomain R := NoZeroDivisors.to_isDomain R
  have _ : Fintype R := Fintype.ofFinite R
  let _ : DivisionRing R := Fintype.divisionRingOfIsDomain R
  let _ : Field R := littleWedderburn R
  let F : Type := Fin (Fintype.card R)
  let e : R ≃ F := Fintype.equivFin R
  let hF : Field F := e.symm.field
  refine ⟨F, hF, inferInstance, e, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro x y
    change e (x + y) = e (e.symm (e x) + e.symm (e y))
    simp
  · intro x y
    change e (x * y) = e (e.symm (e x) * e.symm (e y))
    simp

end FinAltDivRing

-- BEGIN SHARED GEOM DEFS

open Configuration Configuration.HasLines Configuration.HasPoints Configuration.Nondegenerate

structure Collin (P L : Type u) [Membership P L] where
  toP : P ≃ P
  toL : L ≃ L
  map_mem : ∀ p l, p ∈ l ↔ toP p ∈ toL l

theorem Collin.ext {P L : Type u} [Membership P L] {g h : Collin P L}
    (hp : g.toP = h.toP) (hl : g.toL = h.toL) : g = h := by
  cases g; cases h; simp only [Collin.mk.injEq]; exact ⟨hp, hl⟩

instance instGroupCollin {P L : Type u} [Membership P L] : Group (Collin P L) where
  mul g h := ⟨g.toP * h.toP, g.toL * h.toL, fun p l => (h.map_mem p l).trans (g.map_mem _ _)⟩
  one := ⟨1, 1, fun _ _ => Iff.rfl⟩
  inv g := ⟨g.toP⁻¹, g.toL⁻¹, fun p l => by
    have := g.map_mem (g.toP⁻¹ p) (g.toL⁻¹ l)
    simpa using this.symm⟩
  mul_assoc a b c := Collin.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := Collin.ext (one_mul _) (one_mul _)
  mul_one a := Collin.ext (mul_one _) (mul_one _)
  inv_mul_cancel a := Collin.ext (inv_mul_cancel _) (inv_mul_cancel _)

instance instMulActionCollinP {P L : Type u} [Membership P L] : MulAction (Collin P L) P where
  smul g p := g.toP p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance instMulActionCollinL {P L : Type u} [Membership P L] : MulAction (Collin P L) L where
  smul g l := g.toL l
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def IsAntiFlagTrans {P L : Type u} [Membership P L] (G : Subgroup (Collin P L)) : Prop :=
  ∀ (p : P) (l : L) (p' : P) (l' : L), p ∉ l → p' ∉ l' → ∃ g ∈ G, g • p = p' ∧ g • l = l'

def IsTwoTransP {P L : Type u} [Membership P L] (G : Subgroup (Collin P L)) : Prop :=
  ∀ p₁ p₂ q₁ q₂ : P, p₁ ≠ p₂ → q₁ ≠ q₂ → ∃ g ∈ G, g • p₁ = q₁ ∧ g • p₂ = q₂

def IsTwoTransL {P L : Type u} [Membership P L] (G : Subgroup (Collin P L)) : Prop :=
  ∀ l₁ l₂ m₁ m₂ : L, l₁ ≠ l₂ → m₁ ≠ m₂ → ∃ g ∈ G, g • l₁ = m₁ ∧ g • l₂ = m₂

def IsCentral {P L : Type u} [Membership P L] (g : Collin P L) (c : P) : Prop :=
  ∀ l : L, c ∈ l → g • l = l

def IsAxial {P L : Type u} [Membership P L] (g : Collin P L) (a : L) : Prop :=
  ∀ p : P, p ∈ a → g • p = p

def IsPersp {P L : Type u} [Membership P L] (g : Collin P L) (c : P) (a : L) : Prop :=
  IsCentral g c ∧ IsAxial g a

def IsElation {P L : Type u} [Membership P L] (g : Collin P L) (c : P) (a : L) : Prop :=
  IsPersp g c a ∧ c ∈ a

def IsHomology {P L : Type u} [Membership P L] (g : Collin P L) (c : P) (a : L) : Prop :=
  IsPersp g c a ∧ c ∉ a

def IsMoufangIn {P L : Type u} [Membership P L] (G : Subgroup (Collin P L)) : Prop :=
  ∀ (a : L) (c : P), c ∈ a → ∀ (l : L), c ∈ l → l ≠ a → ∀ p q : P,
    p ∈ l → q ∈ l → p ≠ c → q ≠ c → ∃ g ∈ G, IsElation g c a ∧ g • p = q
-- END SHARED GEOM DEFS

open Classical

/-! ### Part 0: Basic Plane & Collineation Infrastructure -/

section BasicCollin

variable {P L : Type u} [Membership P L]

theorem Collin.smul_mem_smul (g : Collin P L) (p : P) (l : L) :
    g • p ∈ g • l ↔ p ∈ l :=
  (g.map_mem p l).symm

theorem Collin.mem_smul_iff (g : Collin P L) (p : P) (l : L) :
    p ∈ g • l ↔ g⁻¹ • p ∈ l := by
  have h := g.smul_mem_smul (g⁻¹ • p) l
  rwa [smul_inv_smul] at h

theorem Collin.smul_mem_iff (g : Collin P L) (p : P) (l : L) :
    g • p ∈ l ↔ p ∈ g⁻¹ • l := by
  have h := g.smul_mem_smul p (g⁻¹ • l)
  rwa [smul_inv_smul] at h

def Collin.dual : Collin P L ≃* Collin (Configuration.Dual L) (Configuration.Dual P) where
  toFun g := ⟨g.toL, g.toP, fun l p => g.map_mem p l⟩
  invFun g := ⟨g.toL, g.toP, fun p l => g.map_mem l p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem isCentral_dual_iff (g : Collin P L) (a : L) :
    IsCentral (Collin.dual g) (a : Configuration.Dual L) ↔ IsAxial g a :=
  Iff.rfl

theorem isAxial_dual_iff (g : Collin P L) (c : P) :
    IsAxial (Collin.dual g) (c : Configuration.Dual P) ↔ IsCentral g c :=
  Iff.rfl

theorem isPersp_dual_iff (g : Collin P L) (c : P) (a : L) :
    IsPersp (Collin.dual g) (a : Configuration.Dual L) (c : Configuration.Dual P) ↔
      IsPersp g c a :=
  and_comm

theorem isAntiFlagTrans_dual (G : Subgroup (Collin P L)) (hG : IsAntiFlagTrans G) :
    IsAntiFlagTrans (G.map Collin.dual.toMonoidHom) := by
  intro l p l' p' hlp hlp'
  obtain ⟨g, hg, hgp, hgl⟩ := hG p l p' l' hlp hlp'
  exact ⟨Collin.dual g, ⟨g, hg, rfl⟩, hgl, hgp⟩

theorem isTwoTransL_of_dual (G : Subgroup (Collin P L))
    (h : IsTwoTransP (G.map Collin.dual.toMonoidHom)) : IsTwoTransL G := by
  intro l₁ l₂ m₁ m₂ hl hm
  obtain ⟨g', ⟨g, hg, rfl⟩, h1, h2⟩ := h l₁ l₂ m₁ m₂ hl hm
  exact ⟨g, hg, h1, h2⟩

theorem persp_inv {g : Collin P L} {c : P} {a : L} (h : IsPersp g c a) :
    IsPersp g⁻¹ c a := by
  refine ⟨fun l hl => ?_, fun p hp => ?_⟩
  · exact inv_smul_eq_iff.mpr (h.1 l hl).symm
  · exact inv_smul_eq_iff.mpr (h.2 p hp).symm

theorem persp_mul {g h : Collin P L} {c : P} {a : L}
    (hg : IsPersp g c a) (hh : IsPersp h c a) : IsPersp (g * h) c a := by
  refine ⟨fun l hl => ?_, fun p hp => ?_⟩
  · simp [mul_smul, hh.1 l hl, hg.1 l hl]
  · simp [mul_smul, hh.2 p hp, hg.2 p hp]

theorem persp_conj {g k : Collin P L} {c : P} {a : L} (h : IsPersp g c a) :
    IsPersp (k * g * k⁻¹) (k • c) (k • a) := by
  refine ⟨fun l hl => ?_, fun p hp => ?_⟩
  · have hl' : c ∈ k⁻¹ • l := (k.smul_mem_iff c l).mp hl
    calc (k * g * k⁻¹) • l = k • (g • (k⁻¹ • l)) := by simp [mul_smul]
      _ = k • (k⁻¹ • l) := by rw [h.1 _ hl']
      _ = l := smul_inv_smul k l
  · have hp' : k⁻¹ • p ∈ a := (k.mem_smul_iff p a).mp hp
    calc (k * g * k⁻¹) • p = k • (g • (k⁻¹ • p)) := by simp [mul_smul]
      _ = k • (k⁻¹ • p) := by rw [h.2 _ hp']
      _ = p := smul_inv_smul k p

end BasicCollin

section BasicPlane

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

theorem mkLine_eq_of_mem {p₁ p₂ : P} {l : L} (h : p₁ ≠ p₂) (h1 : p₁ ∈ l) (h2 : p₂ ∈ l) :
    mkLine (L := L) h = l :=
  (eq_or_eq (mkLine_ax h).1 (mkLine_ax h).2 h1 h2).resolve_left h

theorem mkPoint_eq_of_mem {l₁ l₂ : L} {p : P} (h : l₁ ≠ l₂) (h1 : p ∈ l₁) (h2 : p ∈ l₂) :
    mkPoint (P := P) h = p :=
  (eq_or_eq (mkPoint_ax h).1 h1 (mkPoint_ax h).2 h2).resolve_right h

theorem mkLine_symm {p₁ p₂ : P} (h : p₁ ≠ p₂) : mkLine (L := L) h.symm = mkLine (L := L) h :=
  mkLine_eq_of_mem h.symm (mkLine_ax h).2 (mkLine_ax h).1

theorem mkPoint_symm {l₁ l₂ : L} (h : l₁ ≠ l₂) : mkPoint (P := P) h.symm = mkPoint (P := P) h :=
  mkPoint_eq_of_mem h.symm (mkPoint_ax h).2 (mkPoint_ax h).1

private theorem project_three_points {l l' : L} {x a b c : P}
    (hxl : x ∉ l) (hxl' : x ∉ l')
    (ha : a ∈ l') (hb : b ∈ l') (hc : c ∈ l')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v w : P, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ∈ l ∧ v ∈ l ∧ w ∈ l := by
  have hxa : x ≠ a := fun h => hxl' (h ▸ ha)
  have hxb : x ≠ b := fun h => hxl' (h ▸ hb)
  have hxc : x ≠ c := fun h => hxl' (h ▸ hc)
  have hmla : mkLine (L := L) hxa ≠ l := fun h => hxl (h ▸ (mkLine_ax hxa).1)
  have hmlb : mkLine (L := L) hxb ≠ l := fun h => hxl (h ▸ (mkLine_ax hxb).1)
  have hmlc : mkLine (L := L) hxc ≠ l := fun h => hxl (h ▸ (mkLine_ax hxc).1)
  have inj : ∀ {s t : P} (hs : s ∈ l') (ht : t ∈ l') (hxs : x ≠ s) (hxt : x ≠ t)
      (hms : mkLine (L := L) hxs ≠ l) (hmt : mkLine (L := L) hxt ≠ l),
      mkPoint (P := P) hms = mkPoint (P := P) hmt → s = t := by
    intro s t hs ht hxs hxt hms hmt heq
    have hwx : mkPoint (P := P) hms ≠ x := fun h => hxl (h ▸ (mkPoint_ax hms).2)
    have hline : mkLine (L := L) hxs = mkLine (L := L) hxt :=
      (eq_or_eq (mkPoint_ax hms).1 (mkLine_ax hxs).1
        (heq ▸ (mkPoint_ax hmt).1) (mkLine_ax hxt).1).resolve_left hwx
    have hml' : mkLine (L := L) hxs ≠ l' := fun h => hxl' (h ▸ (mkLine_ax hxs).1)
    exact (eq_or_eq (mkLine_ax hxs).2 (hline ▸ (mkLine_ax hxt).2) hs ht).resolve_right hml'
  exact ⟨mkPoint (P := P) hmla, mkPoint (P := P) hmlb, mkPoint (P := P) hmlc,
    fun h => hab (inj ha hb hxa hxb hmla hmlb h),
    fun h => hac (inj ha hc hxa hxc hmla hmlc h),
    fun h => hbc (inj hb hc hxb hxc hmlb hmlc h),
    (mkPoint_ax hmla).2, (mkPoint_ax hmlb).2, (mkPoint_ax hmlc).2⟩

theorem line_exists_three_points (l : L) :
    ∃ p₁ p₂ p₃ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := by
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    @ProjectivePlane.exists_config P L _ _
  have hl₂₃ : l₂ ≠ l₃ := fun h => h₃₃ (h ▸ h₃₂)
  have hl₁₂ : l₁ ≠ l₂ := fun h => h₂₁ (h.symm ▸ h₂₂)
  have hl₁₃ : l₁ ≠ l₃ := fun h => h₂₁ (h.symm ▸ h₂₃)
  set q₂ : P := mkPoint (P := P) hl₁₂
  have hq₂₁ : q₂ ∈ l₁ := (mkPoint_ax hl₁₂).1
  have hq₂₂ : q₂ ∈ l₂ := (mkPoint_ax hl₁₂).2
  have hp₂₃ : p₂ ≠ p₃ := fun h => h₃₃ (h ▸ h₂₃)
  have hp₂q : p₂ ≠ q₂ := fun h => h₂₁ (h ▸ hq₂₁)
  have hp₃q : p₃ ≠ q₂ := fun h => h₃₁ (h ▸ hq₂₁)
  by_cases hll₂ : l = l₂
  · subst hll₂
    exact ⟨p₂, p₃, q₂, hp₂₃, hp₂q, hp₃q, h₂₂, h₃₂, hq₂₂⟩
  · by_cases hp₁l : p₁ ∉ l
    · exact project_three_points hp₁l h₁₂ h₂₂ h₃₂ hq₂₂ hp₂₃ hp₂q hp₃q
    · push Not at hp₁l
      set q₃ : P := mkPoint (P := P) hl₁₃
      have hq₃₁ : q₃ ∈ l₁ := (mkPoint_ax hl₁₃).1
      have hq₃₃ : q₃ ∈ l₃ := (mkPoint_ax hl₁₃).2
      have hq₃l₂ : q₃ ∉ l₂ := by
        intro h
        have : q₃ = p₂ := (eq_or_eq h h₂₂ hq₃₃ h₂₃).resolve_right hl₂₃
        exact h₂₁ (this ▸ hq₃₁)
      by_cases hq₃l : q₃ ∉ l
      · exact project_three_points hq₃l hq₃l₂ h₂₂ h₃₂ hq₂₂ hp₂₃ hp₂q hp₃q
      · push Not at hq₃l
        set r : P := mkPoint (P := P) hll₂
        have hrl : r ∈ l := (mkPoint_ax hll₂).1
        have hrl₂ : r ∈ l₂ := (mkPoint_ax hll₂).2
        have hp₁q₃ : p₁ ≠ q₃ := fun h => h₁₃ (h ▸ hq₃₃)
        have hp₁r : p₁ ≠ r := fun h => h₁₂ (h ▸ hrl₂)
        have hq₃r : q₃ ≠ r := fun h => hq₃l₂ (h ▸ hrl₂)
        exact ⟨p₁, q₃, r, hp₁q₃, hp₁r, hq₃r, hp₁l, hq₃l, hrl⟩

theorem line_exists_two_points (l : L) : ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l := by
  obtain ⟨p₁, p₂, _, h12, _, _, hp1, hp2, _⟩ := line_exists_three_points (P := P) l
  exact ⟨p₁, p₂, h12, hp1, hp2⟩

theorem point_exists_three_lines (p : P) :
    ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧ p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ :=
  @line_exists_three_points (Configuration.Dual L) (Configuration.Dual P) _ _ p

theorem point_exists_two_lines (p : P) : ∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ p ∈ l₁ ∧ p ∈ l₂ :=
  @line_exists_two_points (Configuration.Dual L) (Configuration.Dual P) _ _ p

theorem exists_point_not_mem_two_lines (l₁ l₂ : L) : ∃ p : P, p ∉ l₁ ∧ p ∉ l₂ := by
  by_cases h : l₁ = l₂
  · subst h
    obtain ⟨p, hp⟩ := exists_point (P := P) l₁
    exact ⟨p, hp, hp⟩
  · set r : P := mkPoint (P := P) h
    have hr₁ : r ∈ l₁ := (mkPoint_ax h).1
    have hr₂ : r ∈ l₂ := (mkPoint_ax h).2
    obtain ⟨a₁, a₂, ha12, ha1, ha2⟩ := line_exists_two_points (P := P) l₁
    obtain ⟨a, hal₁, har⟩ : ∃ a, a ∈ l₁ ∧ a ≠ r :=
      if ha1r : a₁ = r then ⟨a₂, ha2, ha1r ▸ ha12.symm⟩ else ⟨a₁, ha1, ha1r⟩
    obtain ⟨b₁, b₂, hb12, hb1, hb2⟩ := line_exists_two_points (P := P) l₂
    obtain ⟨b, hbl₂, hbr⟩ : ∃ b, b ∈ l₂ ∧ b ≠ r :=
      if hb1r : b₁ = r then ⟨b₂, hb2, hb1r ▸ hb12.symm⟩ else ⟨b₁, hb1, hb1r⟩
    have hal₂ : a ∉ l₂ := fun ha2' => har ((eq_or_eq hal₁ hr₁ ha2' hr₂).resolve_right h)
    have hbl₁ : b ∉ l₁ := fun hb1' => hbr ((eq_or_eq hb1' hr₁ hbl₂ hr₂).resolve_right h)
    have hab : a ≠ b := fun heq => hal₂ (heq ▸ hbl₂)
    set m : L := mkLine (L := L) hab
    have hm1 : m ≠ l₁ := fun heq => hbl₁ (heq ▸ (mkLine_ax hab).2)
    have hm2 : m ≠ l₂ := fun heq => hal₂ (heq ▸ (mkLine_ax hab).1)
    obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hc1, hc2, hc3⟩ := line_exists_three_points (P := P) m
    obtain ⟨c, hcm, hca, hcb⟩ : ∃ c, c ∈ m ∧ c ≠ a ∧ c ≠ b := by
      by_cases h1 : c₁ ≠ a ∧ c₁ ≠ b
      · exact ⟨c₁, hc1, h1.1, h1.2⟩
      · by_cases h2 : c₂ ≠ a ∧ c₂ ≠ b
        · exact ⟨c₂, hc2, h2.1, h2.2⟩
        · refine ⟨c₃, hc3, ?_, ?_⟩
          · intro hc3a
            rcases not_and_or.mp h1 with h1a | h1b
            · exact hc13 (not_not.mp h1a ▸ hc3a.symm)
            · rcases not_and_or.mp h2 with h2a | h2b
              · exact hc23 (not_not.mp h2a ▸ hc3a.symm)
              · exact hc12 ((not_not.mp h1b).trans (not_not.mp h2b).symm)
          · intro hc3b
            rcases not_and_or.mp h1 with h1a | h1b
            · rcases not_and_or.mp h2 with h2a | h2b
              · exact hc12 ((not_not.mp h1a).trans (not_not.mp h2a).symm)
              · exact hc23 (not_not.mp h2b ▸ hc3b.symm)
            · exact hc13 (not_not.mp h1b ▸ hc3b.symm)
    refine ⟨c, ?_, ?_⟩
    · intro hcl₁
      exact hca ((eq_or_eq hcm (mkLine_ax hab).1 hcl₁ hal₁).resolve_right hm1)
    · intro hcl₂
      exact hcb ((eq_or_eq hcm (mkLine_ax hab).2 hcl₂ hbl₂).resolve_right hm2)

theorem exists_line_not_mem_two_points (p₁ p₂ : P) : ∃ l : L, p₁ ∉ l ∧ p₂ ∉ l :=
  @exists_point_not_mem_two_lines (Configuration.Dual L) (Configuration.Dual P) _ _ p₁ p₂

theorem finite_L [Finite P] : Finite L := by
  refine Finite.of_injective (fun l : L => {p : P | p ∈ l}) ?_
  intro l₁ l₂ h
  obtain ⟨p₁, p₂, hp, h1, h2⟩ := line_exists_two_points (P := P) l₁
  have h1' : p₁ ∈ l₂ := by
    have := (Set.ext_iff.mp h p₁).mp h1
    exact this
  have h2' : p₂ ∈ l₂ := by
    have := (Set.ext_iff.mp h p₂).mp h2
    exact this
  exact (eq_or_eq h1 h2 h1' h2').resolve_left hp

instance instFiniteCollin [Finite P] : Finite (Collin P L) := by
  have : Finite L := finite_L (P := P)
  refine Finite.of_injective (fun g : Collin P L => (g.toP, g.toL)) ?_
  intro g h heq
  exact Collin.ext (congr_arg Prod.fst heq) (congr_arg Prod.snd heq)

theorem Collin.ext_toP {g h : Collin P L} (hp : g.toP = h.toP) : g = h := by
  refine Collin.ext hp ?_
  ext l
  obtain ⟨p₁, p₂, hne, h1, h2⟩ := line_exists_two_points (P := P) l
  have hg1 : g.toP p₁ ∈ g.toL l := (g.map_mem p₁ l).mp h1
  have hg2 : g.toP p₂ ∈ g.toL l := (g.map_mem p₂ l).mp h2
  have hh1 : g.toP p₁ ∈ h.toL l := hp ▸ (h.map_mem p₁ l).mp h1
  have hh2 : g.toP p₂ ∈ h.toL l := hp ▸ (h.map_mem p₂ l).mp h2
  exact (eq_or_eq hg1 hg2 hh1 hh2).resolve_left (g.toP.injective.ne hne)

theorem Collin.ext_toL {g h : Collin P L} (hl : g.toL = h.toL) : g = h := by
  have : Collin.dual g = Collin.dual h := Collin.ext_toP hl
  exact Collin.dual.injective this

theorem Collin.map_mkLine (g : Collin P L) {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    g • mkLine (L := L) h = mkLine (L := L) (g.toP.injective.ne h) := by
  symm
  exact mkLine_eq_of_mem (g.toP.injective.ne h)
    ((g.smul_mem_smul p₁ _).mpr (mkLine_ax h).1)
    ((g.smul_mem_smul p₂ _).mpr (mkLine_ax h).2)

theorem Collin.map_mkPoint (g : Collin P L) {l₁ l₂ : L} (h : l₁ ≠ l₂) :
    g • mkPoint (P := P) h = mkPoint (P := P) (g.toL.injective.ne h) := by
  symm
  exact mkPoint_eq_of_mem (g.toL.injective.ne h)
    ((g.smul_mem_smul _ l₁).mpr (mkPoint_ax h).1)
    ((g.smul_mem_smul _ l₂).mpr (mkPoint_ax h).2)

theorem card_points_on_line [Fintype P] [Finite L] (l : L) :
    Fintype.card {p : P // p ∈ l} = ProjectivePlane.order P L + 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact ProjectivePlane.pointCount_eq P l

theorem card_lines_through_point [Finite P] [Fintype L] (p : P) :
    Fintype.card {l : L // p ∈ l} = ProjectivePlane.order P L + 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact ProjectivePlane.lineCount_eq L p

theorem card_points_not_mem [Fintype P] [Finite L] (l : L) :
    Fintype.card {p : P // p ∉ l} = ProjectivePlane.order P L ^ 2 := by
  rw [Fintype.card_subtype_compl (· ∈ l), ProjectivePlane.card_points P L,
    card_points_on_line l]
  omega

theorem card_lines_not_mem [Finite P] [Fintype L] (p : P) :
    Fintype.card {l : L // p ∉ l} = ProjectivePlane.order P L ^ 2 := by
  rw [Fintype.card_subtype_compl (p ∈ ·), ProjectivePlane.card_lines P L,
    card_lines_through_point p]
  omega

theorem card_antiflags [Fintype P] [Fintype L] :
    Fintype.card {x : P × L // x.1 ∉ x.2} =
      (ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1) *
        ProjectivePlane.order P L ^ 2 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (p : P) (l : L) => p ∉ l)),
    Fintype.card_sigma]
  simp_rw [card_lines_not_mem, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ProjectivePlane.card_points P L]

end BasicPlane

/-! ### Part 1: Module 1 — Anti-Flag Transitive ⇒ 2-Transitive on Points and Lines -/

section Module1

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

theorem card_fixedP_eq_card_fixedL [Fintype P] [Fintype L] (g : Collin P L) :
    Fintype.card {p : P // g • p = p} = Fintype.card {l : L // g • l = l} := by
  let n : ℕ := ProjectivePlane.order P L
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (ProjectivePlane.one_lt_order P L))
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hN_eq : Fintype.card P = Fintype.card L := ProjectivePlane.card_points_eq_card_lines P L
  let N : ℕ := Fintype.card P
  have hN_nonneg : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hnN_ne : (n : ℚ) + (N : ℚ) ≠ 0 := ne_of_gt (by linarith)
  let A : Matrix P L ℚ := Matrix.of fun p l => if p ∈ l then (1 : ℚ) else 0
  let JP : Matrix P P ℚ := Matrix.of fun _ _ => (1 : ℚ)
  let JL : Matrix L L ℚ := Matrix.of fun _ _ => (1 : ℚ)
  have hAAt : A * A.transpose = (n : ℚ) • (1 : Matrix P P ℚ) + JP := by
    ext p₁ p₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JP, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hp : p₁ = p₂
    · subst hp
      simp only [ite_true]
      have hite : ∀ j : L, (if p₁ ∈ j then if p₁ ∈ j then (1 : ℚ) else 0 else 0) =
          if p₁ ∈ j then 1 else 0 := fun j => by by_cases h : p₁ ∈ j <;> simp [h]
      simp_rw [hite]
      have hsum : ∑ l : L, (if p₁ ∈ l then (1 : ℚ) else 0) =
          (Fintype.card {l : L // p₁ ∈ l} : ℚ) := by
        rw [Fintype.card_subtype, ← Finset.sum_boole]
      rw [hsum, card_lines_through_point p₁]
      push_cast
      ring
    · simp only [hp, ite_false, zero_add]
      have huniq : ∀ l : L, (if p₂ ∈ l then if p₁ ∈ l then (1 : ℚ) else 0 else 0) =
          if l = mkLine (L := L) hp then 1 else 0 := by
        intro l
        by_cases h3 : l = mkLine (L := L) hp
        · subst h3
          simp [(mkLine_ax hp).1, (mkLine_ax hp).2]
        · simp only [h3, ite_false]
          split_ifs with h2 h1
          · exact False.elim (h3 (mkLine_eq_of_mem hp h1 h2).symm)
          · rfl
          · rfl
      simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hAtA : A.transpose * A = (n : ℚ) • (1 : Matrix L L ℚ) + JL := by
    ext l₁ l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JL, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [ite_true]
      have hite : ∀ j : P, (if j ∈ l₁ then if j ∈ l₁ then (1 : ℚ) else 0 else 0) =
          if j ∈ l₁ then 1 else 0 := fun j => by by_cases h : j ∈ l₁ <;> simp [h]
      simp_rw [hite]
      have hsum : ∑ p : P, (if p ∈ l₁ then (1 : ℚ) else 0) =
          (Fintype.card {p : P // p ∈ l₁} : ℚ) := by
        rw [Fintype.card_subtype, ← Finset.sum_boole]
      rw [hsum, card_points_on_line l₁]
      push_cast
      ring
    · simp only [hl, ite_false, zero_add]
      have huniq : ∀ p : P, (if p ∈ l₂ then if p ∈ l₁ then (1 : ℚ) else 0 else 0) =
          if p = mkPoint (P := P) hl then 1 else 0 := by
        intro p
        by_cases h3 : p = mkPoint (P := P) hl
        · subst h3
          simp [(mkPoint_ax hl).1, (mkPoint_ax hl).2]
        · simp only [h3, ite_false]
          split_ifs with h2 h1
          · exact False.elim (h3 (mkPoint_eq_of_mem hl h1 h2).symm)
          · rfl
          · rfl
      simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hAtJP : A.transpose * JP = JL * A.transpose := by
    ext l p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, JP, JL, Matrix.of_apply,
      mul_one, one_mul]
    have h1 : ∑ p' : P, (if p' ∈ l then (1 : ℚ) else 0) = ((n + 1 : ℕ) : ℚ) := by
      rw [← card_points_on_line l, Fintype.card_subtype, ← Finset.sum_boole]
    have h2 : ∑ l' : L, (if p ∈ l' then (1 : ℚ) else 0) = ((n + 1 : ℕ) : ℚ) := by
      rw [← card_lines_through_point p, Fintype.card_subtype, ← Finset.sum_boole]
    rw [h1, h2]
  have hJPJP : JP * JP = (N : ℚ) • JP := by
    ext p₁ p₂
    simp [Matrix.mul_apply, JP, N]
  have hJLJL : JL * JL = (N : ℚ) • JL := by
    ext l₁ l₂
    simp [Matrix.mul_apply, JL, N, hN_eq]
  let a : ℚ := (n : ℚ)⁻¹
  let b : ℚ := -((n : ℚ) * ((n : ℚ) + (N : ℚ)))⁻¹
  let KP : Matrix P P ℚ := a • (1 : Matrix P P ℚ) + b • JP
  let KL : Matrix L L ℚ := a • (1 : Matrix L L ℚ) + b • JL
  have hab1 : (n : ℚ) * a = 1 := mul_inv_cancel₀ hn_ne
  have hab2 : (n : ℚ) * b + a + (N : ℚ) * b = 0 := by
    have : (n : ℚ) * b + a + (N : ℚ) * b = ((n : ℚ) + (N : ℚ)) * b + a := by ring
    rw [this]
    dsimp only [a, b]
    field_simp [hn_ne, hnN_ne]
    ring
  have hAK : (A * A.transpose) * KP = 1 := by
    rw [hAAt]
    dsimp only [KP]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJPJP, smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JP, Matrix.of_apply,
      smul_eq_mul]
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> linarith [hab1, hab2]
  have hKA : KL * (A.transpose * A) = 1 := by
    rw [hAtA]
    dsimp only [KL]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJLJL, smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JL, Matrix.of_apply,
      smul_eq_mul]
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> linarith [hab1, hab2]
  let B : Matrix L P ℚ := A.transpose * KP
  have hAB : A * B = 1 := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, hAK]
  have hBA : B * A = 1 := by
    have hcomm : A.transpose * KP = KL * A.transpose := by
      dsimp only [KP, KL]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hAtJP]
    dsimp only [B]
    rw [hcomm, Matrix.mul_assoc, hKA]
  let Pg : Matrix P P ℚ := Matrix.of fun p₁ p₂ => if g • p₁ = p₂ then (1 : ℚ) else 0
  let Qg : Matrix L L ℚ := Matrix.of fun l₁ l₂ => if g • l₁ = l₂ then (1 : ℚ) else 0
  have hPQ : Pg * A = A * Qg := by
    ext p l
    simp only [Matrix.mul_apply, Pg, Qg, A, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    have hL : ∀ j : P, (if j ∈ l then if g • p = j then (1 : ℚ) else 0 else 0) =
        if g • p = j then (if j ∈ l then (1 : ℚ) else 0) else 0 := fun j => by
      by_cases h1 : j ∈ l <;> by_cases h2 : g • p = j <;> simp [h1, h2]
    have hR : ∀ j : L, (if g • j = l then if p ∈ j then (1 : ℚ) else 0 else 0) =
        if j = g⁻¹ • l then (if p ∈ j then (1 : ℚ) else 0) else 0 := by
      intro j
      by_cases h : g • j = l
      · have h' : j = g⁻¹ • l := eq_inv_smul_iff.mpr h
        simp [h']
      · have h' : j ≠ g⁻¹ • l := fun heq => h (eq_inv_smul_iff.mp heq)
        simp [h, h']
    simp_rw [hL, hR, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      g.smul_mem_iff]
  have htr : Pg.trace = Qg.trace := by
    calc Pg.trace = (Pg * (A * B)).trace := by rw [hAB, Matrix.mul_one]
      _ = ((Pg * A) * B).trace := by rw [Matrix.mul_assoc]
      _ = ((A * Qg) * B).trace := by rw [hPQ]
      _ = (A * (Qg * B)).trace := by rw [Matrix.mul_assoc]
      _ = ((Qg * B) * A).trace := Matrix.trace_mul_comm A (Qg * B)
      _ = (Qg * (B * A)).trace := by rw [Matrix.mul_assoc]
      _ = Qg.trace := by rw [hBA, Matrix.mul_one]
  have htrP : Pg.trace = (Fintype.card {p : P // g • p = p} : ℚ) := by
    simp only [Matrix.trace, Matrix.diag, Pg, Matrix.of_apply]
    rw [Fintype.card_subtype, ← Finset.sum_boole]
  have htrQ : Qg.trace = (Fintype.card {l : L // g • l = l} : ℚ) := by
    simp only [Matrix.trace, Matrix.diag, Qg, Matrix.of_apply]
    rw [Fintype.card_subtype, ← Finset.sum_boole]
  rw [htrP, htrQ] at htr
  exact Nat.cast_injective htr

theorem antiFlagTrans_imp_twoTransP [Finite P] (G : Subgroup (Collin P L))
    (hG : IsAntiFlagTrans G) : IsTwoTransP G := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  -- Step 1: G is line-transitive
  have htransL : ∀ l₁ l₂ : L, ∃ g ∈ G, g • l₁ = l₂ := by
    intro l₁ l₂
    obtain ⟨p₁, hp₁⟩ := exists_point (P := P) l₁
    obtain ⟨p₂, hp₂⟩ := exists_point (P := P) l₂
    obtain ⟨g, hg, _, hgl⟩ := hG p₁ l₁ p₂ l₂ hp₁ hp₂
    exact ⟨g, hg, hgl⟩
  -- Step 2: For every flag (x, l), G_{x, l} is transitive on l \ {x}
  have hflag_line_trans : ∀ (x : P) (l : L), x ∈ l → ∀ y₁ y₂ : P,
      y₁ ∈ l → y₂ ∈ l → y₁ ≠ x → y₂ ≠ x → ∃ g ∈ G, g • x = x ∧ g • y₁ = y₂ := by
    intro x l hxl y₁ y₂ hy₁ hy₂ hy₁x hy₂x
    let H : Subgroup (Collin P L) := G ⊓ MulAction.stabilizer (Collin P L) x
    cases nonempty_fintype H
    have hH_mem : ∀ h : H, (h : Collin P L) ∈ G ∧ (h : Collin P L) • x = x :=
      fun h => ⟨h.2.1, h.2.2⟩
    have hsmulP : ∀ (h : H) (p : P), h • p = (h : Collin P L) • p := fun _ _ => rfl
    have hsmulL : ∀ (h : H) (m : L), h • m = (h : Collin P L) • m := fun _ _ => rfl
    -- By Burnside + card_fixedP_eq_card_fixedL, #(H-orbits on P) = #(H-orbits on L)
    have horb_eq : Fintype.card (Quotient (MulAction.orbitRel H P)) =
        Fintype.card (Quotient (MulAction.orbitRel H L)) := by
      have hP := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H P
      have hL := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H L
      have hsum : ∑ h : H, Fintype.card ↑(MulAction.fixedBy P h) =
          ∑ h : H, Fintype.card ↑(MulAction.fixedBy L h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have eP : ↑(MulAction.fixedBy P h) ≃ {p : P // (h : Collin P L) • p = p} :=
          Equiv.subtypeEquivRight fun _ => Iff.rfl
        have eL : ↑(MulAction.fixedBy L h) ≃ {m : L // (h : Collin P L) • m = m} :=
          Equiv.subtypeEquivRight fun _ => Iff.rfl
        rw [Fintype.card_congr eP, Fintype.card_congr eL]
        exact card_fixedP_eq_card_fixedL (h : Collin P L)
      rw [hsum, hL] at hP
      have hHpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
      exact Nat.eq_of_mul_eq_mul_right hHpos hP.symm
    -- Classify H-orbits on P by (· = x), and H-orbits on L by (x ∈ ·)
    let isX : Quotient (MulAction.orbitRel H P) → Prop :=
      Quotient.lift (fun p : P => p = x) (by
        intro p₁ p₂ ⟨h, hh⟩
        dsimp only at hh
        rw [← hh, hsmulP]
        have hx : (h : Collin P L) • x = x := (hH_mem h).2
        exact propext ⟨fun heq => by
          have : (h : Collin P L) • p₂ = (h : Collin P L) • x := heq.trans hx.symm
          exact (h : Collin P L).toP.injective this,
          fun heq => heq ▸ hx⟩)
    let memX : Quotient (MulAction.orbitRel H L) → Prop :=
      Quotient.lift (fun m : L => x ∈ m) (by
        intro m₁ m₂ ⟨h, hh⟩
        dsimp only at hh
        rw [← hh, hsmulL]
        have hx : (h : Collin P L) • x = x := (hH_mem h).2
        exact propext (by
          calc x ∈ (h : Collin P L) • m₂
              ↔ (h : Collin P L) • x ∈ (h : Collin P L) • m₂ := by rw [hx]
            _ ↔ x ∈ m₂ := (h : Collin P L).smul_mem_smul x m₂))
    have hcard_isX : Fintype.card {o : Quotient (MulAction.orbitRel H P) // isX o} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟦x⟧, rfl⟩, fun ⟨o, ho⟩ => ?_⟩
      induction o using Quotient.ind with
      | _ p =>
        have hpx : p = x := ho
        subst hpx
        rfl
    have hcard_not_memX : Fintype.card {o : Quotient (MulAction.orbitRel H L) // ¬ memX o} = 1 := by
      obtain ⟨m₀, hm₀⟩ := exists_line (L := L) x
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟦m₀⟧, hm₀⟩, fun ⟨o, ho⟩ => ?_⟩
      induction o using Quotient.ind with
      | _ m =>
        have hxm : x ∉ m := ho
        obtain ⟨g, hg, hgx, hgm⟩ := hG x m₀ x m hm₀ hxm
        apply Subtype.ext
        apply Quotient.sound
        exact ⟨⟨g, hg, hgx⟩, hgm⟩
    have hcard_off : Fintype.card {o : Quotient (MulAction.orbitRel H P) // ¬ isX o} =
        Fintype.card {o : Quotient (MulAction.orbitRel H L) // memX o} := by
      have h1 := Fintype.card_subtype_compl isX
      have h2 := Fintype.card_subtype_compl memX
      rw [hcard_isX] at h1
      rw [hcard_not_memX] at h2
      have hle1 : 1 ≤ Fintype.card (Quotient (MulAction.orbitRel H P)) := by
        rw [← hcard_isX]
        exact Fintype.card_subtype_le isX
      have hle2 : 1 ≤ Fintype.card (Quotient (MulAction.orbitRel H L)) := by
        rw [← hcard_not_memX]
        exact Fintype.card_subtype_le (fun o => ¬ memX o)
      omega
    -- Map H-orbits on {p ≠ x} surjectively onto H-orbits on {m ∋ x}
    let Φ : {o : Quotient (MulAction.orbitRel H P) // ¬ isX o} →
        {o : Quotient (MulAction.orbitRel H L) // memX o} := fun o =>
      ⟨Quotient.liftOn o.1
        (fun p => if hp : p ≠ x then (⟦mkLine (L := L) hp⟧ : Quotient (MulAction.orbitRel H L)) else ⟦l⟧)
        (by
          intro p₁ p₂ ⟨h, hh⟩
          dsimp only at hh
          have hx : (h : Collin P L) • x = x := (hH_mem h).2
          have hiff : p₁ ≠ x ↔ p₂ ≠ x := by
            rw [← hh, hsmulP]
            exact ⟨fun h1 h2 => h1 (h2 ▸ hx),
              fun h2 h1 => h2 ((h : Collin P L).toP.injective (h1.trans hx.symm))⟩
          by_cases hp₂ : p₂ ≠ x
          · have hp₁ : p₁ ≠ x := hiff.mpr hp₂
            rw [dif_pos hp₁, dif_pos hp₂]
            apply Quotient.sound
            refine ⟨h, ?_⟩
            dsimp only
            rw [hsmulL, Collin.map_mkLine]
            refine mkLine_eq_of_mem _ ?_ ?_
            · change (h : Collin P L) • p₂ ∈ mkLine (L := L) hp₁
              have : (h : Collin P L) • p₂ = p₁ := hh
              rw [this]
              exact (mkLine_ax hp₁).1
            · change (h : Collin P L) • x ∈ mkLine (L := L) hp₁
              rw [hx]
              exact (mkLine_ax hp₁).2
          · have hp₁ : ¬ p₁ ≠ x := mt hiff.mp hp₂
            rw [dif_neg hp₁, dif_neg hp₂]),
      by
        rcases o with ⟨o, ho⟩
        induction o using Quotient.ind with
        | _ p =>
          have hp : p ≠ x := ho
          change memX (if hp' : p ≠ x then ⟦mkLine (L := L) hp'⟧ else ⟦l⟧)
          rw [dif_pos hp]
          exact (mkLine_ax hp).2⟩
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨o, ho⟩
      induction o using Quotient.ind with
      | _ m =>
        have hxm : x ∈ m := ho
        obtain ⟨a, b, hab, ham, hbm⟩ := line_exists_two_points (P := P) m
        obtain ⟨y, hym, hyx⟩ : ∃ y, y ∈ m ∧ y ≠ x :=
          if hax : a = x then ⟨b, hbm, hax ▸ hab.symm⟩ else ⟨a, ham, hax⟩
        refine ⟨⟨⟦y⟧, hyx⟩, ?_⟩
        apply Subtype.ext
        change (if hp : y ≠ x then ⟦mkLine (L := L) hp⟧ else ⟦l⟧) = ⟦m⟧
        rw [dif_pos hyx, mkLine_eq_of_mem hyx hym hxm]
    have hΦ_inj : Function.Injective Φ :=
      ((Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hΦ_surj, hcard_off⟩).1
    have hΦ_eq : Φ ⟨⟦y₁⟧, hy₁x⟩ = Φ ⟨⟦y₂⟧, hy₂x⟩ := by
      apply Subtype.ext
      change (if hp : y₁ ≠ x then ⟦mkLine (L := L) hp⟧ else ⟦l⟧) =
        (if hp : y₂ ≠ x then ⟦mkLine (L := L) hp⟧ else ⟦l⟧)
      rw [dif_pos hy₁x, dif_pos hy₂x, mkLine_eq_of_mem hy₁x hy₁ hxl,
        mkLine_eq_of_mem hy₂x hy₂ hxl]
    have hq_eq : (⟦y₁⟧ : Quotient (MulAction.orbitRel H P)) = ⟦y₂⟧ :=
      congr_arg Subtype.val (hΦ_inj hΦ_eq)
    obtain ⟨h, hh⟩ := Quotient.exact hq_eq
    refine ⟨(h : Collin P L)⁻¹, G.inv_mem (hH_mem h).1, ?_, ?_⟩
    · exact inv_smul_eq_iff.mpr (hH_mem h).2.symm
    · exact inv_smul_eq_iff.mpr hh.symm
  -- Step 3: For every line l, G_l is transitive on l
  have hline_trans : ∀ (l : L) (a b : P), a ∈ l → b ∈ l → ∃ g ∈ G, g • l = l ∧ g • a = b := by
    intro l a b ha hb
    by_cases hab : a = b
    · exact ⟨1, G.one_mem, one_smul _ _, by rw [one_smul, hab]⟩
    · obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hc1, hc2, hc3⟩ := line_exists_three_points (P := P) l
      obtain ⟨c, hcl, hca, hcb⟩ : ∃ c, c ∈ l ∧ c ≠ a ∧ c ≠ b := by
        by_cases h1 : c₁ ≠ a ∧ c₁ ≠ b
        · exact ⟨c₁, hc1, h1.1, h1.2⟩
        · by_cases h2 : c₂ ≠ a ∧ c₂ ≠ b
          · exact ⟨c₂, hc2, h2.1, h2.2⟩
          · refine ⟨c₃, hc3, ?_, ?_⟩
            · intro hc3a
              rcases not_and_or.mp h1 with h1a | h1b
              · exact hc13 (not_not.mp h1a ▸ hc3a.symm)
              · rcases not_and_or.mp h2 with h2a | h2b
                · exact hc23 (not_not.mp h2a ▸ hc3a.symm)
                · exact hc12 ((not_not.mp h1b).trans (not_not.mp h2b).symm)
            · intro hc3b
              rcases not_and_or.mp h1 with h1a | h1b
              · rcases not_and_or.mp h2 with h2a | h2b
                · exact hc12 ((not_not.mp h1a).trans (not_not.mp h2a).symm)
                · exact hc23 (not_not.mp h2b ▸ hc3b.symm)
              · exact hc13 (not_not.mp h1b ▸ hc3b.symm)
      obtain ⟨g, hg, hgc, hga⟩ := hflag_line_trans c l hcl a b ha hb hca.symm hcb.symm
      refine ⟨g, hg, ?_, hga⟩
      have hgc' : c ∈ g • l := hgc ▸ (g.smul_mem_smul c l).mpr hcl
      have hgb' : b ∈ g • l := hga ▸ (g.smul_mem_smul a l).mpr ha
      exact (eq_or_eq hgc' hgb' hcl hb).resolve_left hcb
  -- Step 4: Flag-transitivity, then 2-transitivity on P
  intro p₁ p₂ q₁ q₂ hp hq
  let l₁ : L := mkLine (L := L) hp
  let l₂ : L := mkLine (L := L) hq
  obtain ⟨g₁, hg₁, hgl₁⟩ := htransL l₁ l₂
  have hgp₁ : g₁ • p₁ ∈ l₂ := hgl₁ ▸ (g₁.smul_mem_smul p₁ l₁).mpr (mkLine_ax hp).1
  obtain ⟨g₂, hg₂, hg₂l₂, hg₂p₁⟩ := hline_trans l₂ (g₁ • p₁) q₁ hgp₁ (mkLine_ax hq).1
  let k := g₂ * g₁
  have hk : k ∈ G := G.mul_mem hg₂ hg₁
  have hkp₁ : k • p₁ = q₁ := by simp [k, mul_smul, hg₂p₁]
  have hkl₁ : k • l₁ = l₂ := by simp [k, mul_smul, hgl₁, hg₂l₂]
  have hkp₂_mem : k • p₂ ∈ l₂ := hkl₁ ▸ (k.smul_mem_smul p₂ l₁).mpr (mkLine_ax hp).2
  have hkp₂_ne : k • p₂ ≠ q₁ := by
    rw [← hkp₁]
    exact k.toP.injective.ne hp.symm
  obtain ⟨g₃, hg₃, hg₃q₁, hg₃p₂⟩ :=
    hflag_line_trans q₁ l₂ (mkLine_ax hq).1 (k • p₂) q₂ hkp₂_mem (mkLine_ax hq).2 hkp₂_ne hq.symm
  refine ⟨g₃ * k, G.mul_mem hg₃ hk, ?_, ?_⟩
  · simp [mul_smul, hkp₁, hg₃q₁]
  · simp [mul_smul, hg₃p₂]

theorem antiFlagTrans_imp_twoTransL [Finite P] (G : Subgroup (Collin P L))
    (hG : IsAntiFlagTrans G) : IsTwoTransL G := by
  have : Finite L := finite_L (P := P)
  exact isTwoTransL_of_dual G
    (antiFlagTrans_imp_twoTransP (P := Configuration.Dual L) (L := Configuration.Dual P)
      (G.map Collin.dual.toMonoidHom) (isAntiFlagTrans_dual G hG))

end Module1

/-! ### Part 2: Module 2 — Perspectivities, Elations, Baer's Theorem, Bruck's Lemma -/

section Module2

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

theorem IsCentral.fix_center {g : Collin P L} {c : P} (hc : IsCentral g c) : g • c = c := by
  obtain ⟨l₁, l₂, hne, h1, h2⟩ := point_exists_two_lines (L := L) c
  have hg1 : g • c ∈ l₁ := hc l₁ h1 ▸ (g.smul_mem_smul c l₁).mpr h1
  have hg2 : g • c ∈ l₂ := hc l₂ h2 ▸ (g.smul_mem_smul c l₂).mpr h2
  exact (eq_or_eq hg1 h1 hg2 h2).resolve_right hne

theorem IsAxial.fix_axis {g : Collin P L} {a : L} (ha : IsAxial g a) : g • a = a :=
  IsCentral.fix_center (P := Configuration.Dual L) (L := Configuration.Dual P)
    (g := Collin.dual g) (c := a) ha

private theorem fix_off_line_of_axial_and_two {g : Collin P L} {a : L} (ha : IsAxial g a)
    {p q : P} (hp : p ∉ a) (hq : q ∉ a) (hpq : p ≠ q)
    (hgp : g • p = p) (hgq : g • q = q) {x : P} (hx : x ∉ mkLine (L := L) hpq) : g • x = x := by
  have hxp : x ≠ p := fun h => hx (by rw [h]; exact (mkLine_ax hpq).1)
  have hxq : x ≠ q := fun h => hx (by rw [h]; exact (mkLine_ax hpq).2)
  set m₁ : L := mkLine (L := L) hxp
  set m₂ : L := mkLine (L := L) hxq
  have hm₁a : m₁ ≠ a := fun h => hp (h ▸ (mkLine_ax hxp).2)
  have hm₂a : m₂ ≠ a := fun h => hq (h ▸ (mkLine_ax hxq).2)
  set r₁ : P := mkPoint (P := P) hm₁a
  set r₂ : P := mkPoint (P := P) hm₂a
  have hr₁p : r₁ ≠ p := fun h => hp (h ▸ (mkPoint_ax hm₁a).2)
  have hr₂q : r₂ ≠ q := fun h => hq (h ▸ (mkPoint_ax hm₂a).2)
  have hgm₁ : g • m₁ = m₁ := by
    have h1 : r₁ ∈ g • m₁ := ha r₁ (mkPoint_ax hm₁a).2 ▸ (g.smul_mem_smul r₁ m₁).mpr (mkPoint_ax hm₁a).1
    have h2 : p ∈ g • m₁ := hgp ▸ (g.smul_mem_smul p m₁).mpr (mkLine_ax hxp).2
    exact (eq_or_eq h1 h2 (mkPoint_ax hm₁a).1 (mkLine_ax hxp).2).resolve_left hr₁p
  have hgm₂ : g • m₂ = m₂ := by
    have h1 : r₂ ∈ g • m₂ := ha r₂ (mkPoint_ax hm₂a).2 ▸ (g.smul_mem_smul r₂ m₂).mpr (mkPoint_ax hm₂a).1
    have h2 : q ∈ g • m₂ := hgq ▸ (g.smul_mem_smul q m₂).mpr (mkLine_ax hxq).2
    exact (eq_or_eq h1 h2 (mkPoint_ax hm₂a).1 (mkLine_ax hxq).2).resolve_left hr₂q
  have hm₁₂ : m₁ ≠ m₂ := by
    intro h
    have hm1eq : m₁ = mkLine (L := L) hpq :=
      (mkLine_eq_of_mem hpq (mkLine_ax hxp).2 (by change q ∈ m₁; rw [h]; exact (mkLine_ax hxq).2)).symm
    exact hx (hm1eq ▸ (mkLine_ax hxp).1)
  have hgx1 : g • x ∈ m₁ := hgm₁ ▸ (g.smul_mem_smul x m₁).mpr (mkLine_ax hxp).1
  have hgx2 : g • x ∈ m₂ := hgm₂ ▸ (g.smul_mem_smul x m₂).mpr (mkLine_ax hxq).1
  exact (eq_or_eq hgx1 (mkLine_ax hxp).1 hgx2 (mkLine_ax hxq).1).resolve_right hm₁₂

theorem eq_one_of_axial_and_fix_two_off {g : Collin P L} {a : L} (ha : IsAxial g a)
    {p q : P} (hp : p ∉ a) (hq : q ∉ a) (hpq : p ≠ q)
    (hgp : g • p = p) (hgq : g • q = q) : g = 1 := by
  apply Collin.ext_toP
  ext x
  change g • x = x
  by_cases hxa : x ∈ a
  · exact ha x hxa
  · by_cases hx : x ∉ mkLine (L := L) hpq
    · exact fix_off_line_of_axial_and_two ha hp hq hpq hgp hgq hx
    · push Not at hx
      by_cases hxp : x = p
      · exact hxp ▸ hgp
      · obtain ⟨y, hya, hyl⟩ := exists_point_not_mem_two_lines a (mkLine (L := L) hpq)
        have hgy : g • y = y := fix_off_line_of_axial_and_two ha hp hq hpq hgp hgq hyl
        have hpy : p ≠ y := fun h => hyl (by rw [← h]; exact (mkLine_ax hpq).1)
        have hxpy : x ∉ mkLine (L := L) hpy := by
          intro hxm
          have heq : mkLine (L := L) hpq = mkLine (L := L) hpy :=
            (eq_or_eq hx (mkLine_ax hpq).1 hxm (mkLine_ax hpy).1).resolve_left hxp
          exact hyl (heq ▸ (mkLine_ax hpy).2)
        exact fix_off_line_of_axial_and_two ha hp hya hpy hgp hgy hxpy

theorem eq_one_of_central_and_fix_two_off {g : Collin P L} {c : P} (hc : IsCentral g c)
    {l m : L} (hl : c ∉ l) (hm : c ∉ m) (hlm : l ≠ m)
    (hgl : g • l = l) (hgm : g • m = m) : g = 1 := by
  have : Collin.dual g = 1 :=
    eq_one_of_axial_and_fix_two_off (P := Configuration.Dual L) (L := Configuration.Dual P)
      (g := Collin.dual g) (a := c) hc hl hm hlm hgl hgm
  exact Collin.dual.injective (this.trans (map_one Collin.dual).symm)

theorem persp_eq_of_map_eq {g h : Collin P L} {c : P} {a : L}
    (hg : IsPersp g c a) (hh : IsPersp h c a)
    {p : P} (hpa : p ∉ a) (hpc : p ≠ c) (heq : g • p = h • p) : g = h := by
  let k := h⁻¹ * g
  suffices hk1 : k = 1 by
    calc g = h * k := by simp [k]
      _ = h * 1 := by rw [hk1]
      _ = h := mul_one h
  have hk : IsPersp k c a := persp_mul (persp_inv hh) hg
  have hkp : k • p = p := by
    simp [k, mul_smul, heq]
  by_cases hca : c ∈ a
  · let l : L := mkLine (L := L) hpc
    obtain ⟨q, hqa, hql⟩ := exists_point_not_mem_two_lines a l
    have hqp : q ≠ p := fun h' => hql (by rw [h']; exact (mkLine_ax hpc).1)
    have hqc : q ≠ c := fun h' => hqa (h' ▸ hca)
    have hkm1 : k • mkLine (L := L) hqc = mkLine (L := L) hqc := hk.1 _ (mkLine_ax hqc).2
    have hm2a : mkLine (L := L) hqp ≠ a := fun h' => hpa (h' ▸ (mkLine_ax hqp).2)
    set r : P := mkPoint (P := P) hm2a
    have hrp : r ≠ p := fun h' => hpa (h' ▸ (mkPoint_ax hm2a).2)
    have hkm2 : k • mkLine (L := L) hqp = mkLine (L := L) hqp := by
      have h1 : r ∈ k • mkLine (L := L) hqp := by
        have hm := (k.smul_mem_smul r (mkLine (L := L) hqp)).mpr (mkPoint_ax hm2a).1
        rwa [hk.2 r (mkPoint_ax hm2a).2] at hm
      have h2 : p ∈ k • mkLine (L := L) hqp := by
        have hm := (k.smul_mem_smul p (mkLine (L := L) hqp)).mpr (mkLine_ax hqp).2
        rwa [hkp] at hm
      exact (eq_or_eq h1 h2 (mkPoint_ax hm2a).1 (mkLine_ax hqp).2).resolve_left hrp
    have hm12 : mkLine (L := L) hqc ≠ mkLine (L := L) hqp := by
      intro h'
      have : mkLine (L := L) hqc = l :=
        (mkLine_eq_of_mem hpc (h' ▸ (mkLine_ax hqp).2) (mkLine_ax hqc).2).symm
      exact hql (this ▸ (mkLine_ax hqc).1)
    have hkq : k • q = q := by
      have h1 : k • q ∈ mkLine (L := L) hqc := hkm1 ▸ (k.smul_mem_smul q _).mpr (mkLine_ax hqc).1
      have h2 : k • q ∈ mkLine (L := L) hqp := hkm2 ▸ (k.smul_mem_smul q _).mpr (mkLine_ax hqp).1
      exact (eq_or_eq h1 (mkLine_ax hqc).1 h2 (mkLine_ax hqp).1).resolve_right hm12
    exact eq_one_of_axial_and_fix_two_off hk.2 hpa hqa hqp.symm hkp hkq
  · exact eq_one_of_axial_and_fix_two_off hk.2 hpa hca hpc hkp hk.1.fix_center

private theorem isCentral_of_axial_and_fix_off {g : Collin P L} {a : L}
    (ha : IsAxial g a) {d : P} (hda : d ∉ a) (hgd : g • d = d) : IsCentral g d := by
  intro m hdm
  have hma : m ≠ a := fun h => hda (h ▸ hdm)
  set r : P := mkPoint (P := P) hma
  have hrd : r ≠ d := fun h => hda (h ▸ (mkPoint_ax hma).2)
  have h1 : r ∈ g • m := ha r (mkPoint_ax hma).2 ▸ (g.smul_mem_smul r m).mpr (mkPoint_ax hma).1
  have h2 : d ∈ g • m := hgd ▸ (g.smul_mem_smul d m).mpr hdm
  exact (eq_or_eq h1 h2 (mkPoint_ax hma).1 hdm).resolve_left hrd

theorem exists_center_of_axial {g : Collin P L} {a : L} (ha : IsAxial g a) :
    ∃ c, IsCentral g c := by
  by_cases hfix : ∃ d : P, d ∉ a ∧ g • d = d
  · obtain ⟨d, hda, hgd⟩ := hfix
    exact ⟨d, isCentral_of_axial_and_fix_off ha hda hgd⟩
  · push Not at hfix
    have htrace : ∀ (x : P) (hxa : x ∉ a),
        g • mkLine (L := L) (hfix x hxa).symm = mkLine (L := L) (hfix x hxa).symm := by
      intro x hxa
      have hne : x ≠ g • x := (hfix x hxa).symm
      set lx : L := mkLine (L := L) hne
      have hlxa : lx ≠ a := fun h => hxa (h ▸ (mkLine_ax hne).1)
      set r : P := mkPoint (P := P) hlxa
      have hrx : r ≠ x := fun h => hxa (h ▸ (mkPoint_ax hlxa).2)
      have hrgx : g • r ≠ g • x := g.toP.injective.ne hrx
      have h1 : g • r ∈ g • lx := (g.smul_mem_smul r lx).mpr (mkPoint_ax hlxa).1
      have h2 : g • x ∈ g • lx := (g.smul_mem_smul x lx).mpr (mkLine_ax hne).1
      have h1' : g • r ∈ lx := by rw [ha r (mkPoint_ax hlxa).2]; exact (mkPoint_ax hlxa).1
      have h2' : g • x ∈ lx := (mkLine_ax hne).2
      exact (eq_or_eq h1 h2 h1' h2').resolve_left hrgx
    obtain ⟨p, hpa⟩ := exists_point (P := P) a
    have hpne : p ≠ g • p := (hfix p hpa).symm
    set l₁ : L := mkLine (L := L) hpne
    have hgl₁ : g • l₁ = l₁ := htrace p hpa
    have hl₁a : l₁ ≠ a := fun h => hpa (h ▸ (mkLine_ax hpne).1)
    set c : P := mkPoint (P := P) hl₁a
    refine ⟨c, fun m hcm => ?_⟩
    by_cases hma : m = a
    · exact hma ▸ ha.fix_axis
    · obtain ⟨x₁, x₂, hx12, hx1, hx2⟩ := line_exists_two_points (P := P) m
      obtain ⟨x, hxm, hxc⟩ : ∃ x, x ∈ m ∧ x ≠ c :=
        if h1 : x₁ = c then ⟨x₂, hx2, h1 ▸ hx12.symm⟩ else ⟨x₁, hx1, h1⟩
      have hxa : x ∉ a := fun hx' =>
        hxc ((eq_or_eq hxm hcm hx' (mkPoint_ax hl₁a).2).resolve_right hma)
      have hxne : x ≠ g • x := (hfix x hxa).symm
      set lx : L := mkLine (L := L) hxne
      have hglx : g • lx = lx := htrace x hxa
      by_cases hlxl₁ : lx = l₁
      · have hml₁ : m = l₁ :=
          (eq_or_eq hxm hcm (hlxl₁ ▸ (mkLine_ax hxne).1) (mkPoint_ax hl₁a).1).resolve_left hxc
        exact hml₁ ▸ hgl₁
      · set d : P := mkPoint (P := P) hlxl₁
        have hgd : g • d = d := by
          have h1 : g • d ∈ lx := hglx ▸ (g.smul_mem_smul d lx).mpr (mkPoint_ax hlxl₁).1
          have h2 : g • d ∈ l₁ := hgl₁ ▸ (g.smul_mem_smul d l₁).mpr (mkPoint_ax hlxl₁).2
          exact (eq_or_eq h1 (mkPoint_ax hlxl₁).1 h2 (mkPoint_ax hlxl₁).2).resolve_right hlxl₁
        have hda : d ∈ a := by
          by_contra hda'
          exact hfix d hda' hgd
        have hdc : d = c :=
          (eq_or_eq (mkPoint_ax hlxl₁).2 (mkPoint_ax hl₁a).1 hda (mkPoint_ax hl₁a).2).resolve_right hl₁a
        have hclx : c ∈ lx := hdc ▸ (mkPoint_ax hlxl₁).1
        have hmlx : m = lx :=
          (eq_or_eq hxm hcm (mkLine_ax hxne).1 hclx).resolve_left hxc
        exact hmlx ▸ hglx

theorem exists_axis_of_central {g : Collin P L} {c : P} (hc : IsCentral g c) :
    ∃ a, IsAxial g a :=
  exists_center_of_axial (P := Configuration.Dual L) (L := Configuration.Dual P)
    (g := Collin.dual g) (a := c) hc

theorem axial_iff_central {g : Collin P L} (_hg : g ≠ 1) :
    (∃ a, IsAxial g a) ↔ (∃ c, IsCentral g c) :=
  ⟨fun ⟨_, ha⟩ => exists_center_of_axial ha, fun ⟨_, hc⟩ => exists_axis_of_central hc⟩

theorem persp_center_unique {g : Collin P L} (hg : g ≠ 1) {c₁ c₂ : P}
    (h1 : IsCentral g c₁) (h2 : IsCentral g c₂) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨m₁, m₂, m₃, hm12, hm13, hm23, h2m1, h2m2, h2m3⟩ := point_exists_three_lines (L := L) c₂
  have not_two_mem : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → c₂ ∈ l₁ → c₂ ∈ l₂ → c₁ ∈ l₁ → c₁ ∉ l₂ := by
    intro l₁ l₂ hl h21 h22 h11 h12
    exact hne ((eq_or_eq h11 h21 h12 h22).resolve_right hl)
  obtain ⟨l₁, l₂, hl12, h1l1, h1l2, h2l1, h2l2⟩ :
      ∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ c₁ ∉ l₁ ∧ c₁ ∉ l₂ ∧ c₂ ∈ l₁ ∧ c₂ ∈ l₂ := by
    by_cases h11 : c₁ ∈ m₁
    · exact ⟨m₂, m₃, hm23, not_two_mem hm12 h2m1 h2m2 h11, not_two_mem hm13 h2m1 h2m3 h11, h2m2, h2m3⟩
    · by_cases h12 : c₁ ∈ m₂
      · exact ⟨m₁, m₃, hm13, h11, not_two_mem hm23 h2m2 h2m3 h12, h2m1, h2m3⟩
      · exact ⟨m₁, m₂, hm12, h11, h12, h2m1, h2m2⟩
  exact hg (eq_one_of_central_and_fix_two_off h1 h1l1 h1l2 hl12 (h2 l₁ h2l1) (h2 l₂ h2l2))

theorem persp_axis_unique {g : Collin P L} (hg : g ≠ 1) {a₁ a₂ : L}
    (h1 : IsAxial g a₁) (h2 : IsAxial g a₂) : a₁ = a₂ := by
  have hgd : Collin.dual g ≠ 1 := fun h => hg (Collin.dual.injective (h.trans (map_one Collin.dual).symm))
  exact persp_center_unique (P := Configuration.Dual L) (L := Configuration.Dual P) hgd h1 h2

theorem mul_elation_same_axis {g h : Collin P L} {c₁ c₂ : P} {a : L}
    (hg : IsElation g c₁ a) (hh : IsElation h c₂ a) :
    g * h = 1 ∨ ∃ c ∈ a, IsElation (g * h) c a := by
  by_cases hgh : g * h = 1
  · exact Or.inl hgh
  · right
    have hax : IsAxial (g * h) a := fun p hp => by
      simp [mul_smul, hh.1.2 p hp, hg.1.2 p hp]
    obtain ⟨c, hc⟩ := exists_center_of_axial hax
    have hca : c ∈ a := by
      by_contra hca'
      by_cases hh1 : h = 1
      · subst hh1
        rw [mul_one] at hc hgh
        have heq := persp_center_unique hgh hc hg.1.1
        exact hca' (heq ▸ hg.2)
      · by_cases hc12 : c₁ = c₂
        · subst hc12
          have hcent1 : IsCentral (g * h) c₁ := fun l hl => by
            simp [mul_smul, hh.1.1 l hl, hg.1.1 l hl]
          have heq := persp_center_unique hgh hc hcent1
          exact hca' (heq ▸ hg.2)
        · have hcc1 : c ≠ c₁ := fun heq => hca' (heq ▸ hg.2)
          have hcc2 : c ≠ c₂ := fun heq => hca' (heq ▸ hh.2)
          have hghc : (g * h) • c = c := hc.fix_center
          have hhc_eq : h • c = g⁻¹ • c := by
            rw [← inv_smul_eq_iff, ← mul_smul]
            exact hghc
          have hginv : IsCentral g⁻¹ c₁ := (persp_inv hg.1).1
          have hl1 : g⁻¹ • mkLine (L := L) hcc1 = mkLine (L := L) hcc1 := hginv _ (mkLine_ax hcc1).2
          have hl2 : h • mkLine (L := L) hcc2 = mkLine (L := L) hcc2 := hh.1.1 _ (mkLine_ax hcc2).2
          have hm1 : h • c ∈ mkLine (L := L) hcc1 := by
            rw [hhc_eq]
            exact hl1 ▸ (g⁻¹.smul_mem_smul c _).mpr (mkLine_ax hcc1).1
          have hm2 : h • c ∈ mkLine (L := L) hcc2 :=
            hl2 ▸ (h.smul_mem_smul c _).mpr (mkLine_ax hcc2).1
          have hl12 : mkLine (L := L) hcc1 ≠ mkLine (L := L) hcc2 := by
            intro heq
            have h12a : mkLine (L := L) hcc1 = a :=
              (mkLine_eq_of_mem hc12 hg.2 hh.2).symm.trans
                (mkLine_eq_of_mem hc12 (mkLine_ax hcc1).2 (heq ▸ (mkLine_ax hcc2).2)) |>.symm
            exact hca' (h12a ▸ (mkLine_ax hcc1).1)
          have hhc : h • c = c :=
            (eq_or_eq hm1 (mkLine_ax hcc1).1 hm2 (mkLine_ax hcc2).1).resolve_right hl12
          have hcent_h : IsCentral h c := isCentral_of_axial_and_fix_off hh.1.2 hca' hhc
          have heq := persp_center_unique hh1 hcent_h hh.1.1
          exact hca' (heq ▸ hh.2)
    exact ⟨c, hca, ⟨hc, hax⟩, hca⟩

private theorem even_card_of_fpf_involution {α : Type u} [DecidableEq α] :
    ∀ (s : Finset α) (f : α → α),
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) →
      Even s.card := by
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    intro f hmem hinv hfpf
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp at hcard; omega⟩
    · have hfx : f x ∈ s := hmem x hx
      have hne : f x ≠ x := hfpf x hx
      let s' := (s.erase x).erase (f x)
      have hfx_in : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_in
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro heq
          have : y = x := by rw [← hinv y hy2.2, heq, hinv x hx]
          exact hy2.1 this
        · intro heq
          have : y = f x := by rw [← hinv y hy2.2, heq]
          exact hy1.1 this
      have hs'_inv : ∀ y ∈ s', f (f y) = y := fun y hy =>
        hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hs'_fpf : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hfpf y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl f hs'_mem hs'_inv hs'_fpf
      rcases heven' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

theorem involution_elation_iff_even [Finite P] {g : Collin P L} (hg : g ≠ 1) (h2 : g * g = 1)
    {c : P} {a : L} (hp : IsPersp g c a) : c ∈ a ↔ Even (ProjectivePlane.order P L) := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hgg : ∀ p : P, g • (g • p) = p := fun p => by
    rw [← mul_smul, h2, one_smul]
  obtain ⟨l₁, l₂, hl12, hcl1, hcl2⟩ := point_exists_two_lines (L := L) c
  obtain ⟨l, hcl, hla⟩ : ∃ l : L, c ∈ l ∧ l ≠ a :=
    if h1 : l₁ = a then ⟨l₂, hcl2, h1 ▸ hl12.symm⟩ else ⟨l₁, hcl1, h1⟩
  have hgl : g • l = l := hp.1 l hcl
  have hno_fix : ∀ p : P, p ∈ l → p ≠ c → p ∉ a → g • p ≠ p := by
    intro p _ hpc hpa hgp
    have h1 : IsPersp (1 : Collin P L) c a := ⟨fun _ _ => one_smul _ _, fun _ _ => one_smul _ _⟩
    exact hg (persp_eq_of_map_eq hp h1 hpa hpc (by simp [hgp]))
  have hn_gt : 1 < ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  constructor
  · intro hca
    let s : Finset P := Finset.univ.filter fun p => p ∈ l ∧ p ≠ c
    have hs_mem : ∀ p ∈ s, g • p ∈ s := by
      intro p hps
      obtain ⟨hpl, hpc⟩ := (Finset.mem_filter.mp hps).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl ▸ (g.smul_mem_smul p l).mpr hpl, ?_⟩
      intro heq
      exact hpc (g.toP.injective (heq.trans hp.1.fix_center.symm))
    have hs_fpf : ∀ p ∈ s, g • p ≠ p := by
      intro p hps
      obtain ⟨hpl, hpc⟩ := (Finset.mem_filter.mp hps).2
      have hpa : p ∉ a := fun h => hpc ((eq_or_eq hpl hcl h hca).resolve_right hla)
      exact hno_fix p hpl hpc hpa
    have hev : Even s.card := even_card_of_fpf_involution s (g • ·) hs_mem (fun p _ => hgg p) hs_fpf
    have hscard : s.card = ProjectivePlane.order P L := by
      have h1 : s = (Finset.univ.filter (· ∈ l)).erase c := by
        ext p
        simp [s, and_comm]
      have hc_in : c ∈ Finset.univ.filter (· ∈ l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
      have hcard_l : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
        rw [← Fintype.card_subtype, card_points_on_line l]
      rw [h1, Finset.card_erase_of_mem hc_in, hcard_l]
      omega
    exact hscard ▸ hev
  · intro hev
    by_contra hca
    set r : P := mkPoint (P := P) hla
    have hrl : r ∈ l := (mkPoint_ax hla).1
    have hra : r ∈ a := (mkPoint_ax hla).2
    have hrc : r ≠ c := fun heq => hca (heq ▸ hra)
    have hgr : g • r = r := hp.2 r hra
    let s : Finset P := Finset.univ.filter fun p => p ∈ l ∧ p ≠ c ∧ p ≠ r
    have hs_mem : ∀ p ∈ s, g • p ∈ s := by
      intro p hps
      obtain ⟨hpl, hpc, hpr⟩ := (Finset.mem_filter.mp hps).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl ▸ (g.smul_mem_smul p l).mpr hpl, ?_, ?_⟩
      · intro heq
        exact hpc (g.toP.injective (heq.trans hp.1.fix_center.symm))
      · intro heq
        exact hpr (g.toP.injective (heq.trans hgr.symm))
    have hs_fpf : ∀ p ∈ s, g • p ≠ p := by
      intro p hps
      obtain ⟨hpl, hpc, hpr⟩ := (Finset.mem_filter.mp hps).2
      have hpa : p ∉ a := fun h => hpr ((eq_or_eq hpl hrl h hra).resolve_right hla)
      exact hno_fix p hpl hpc hpa
    have hev' : Even s.card :=
      even_card_of_fpf_involution s (g • ·) hs_mem (fun p _ => hgg p) hs_fpf
    have hscard : s.card + 2 = ProjectivePlane.order P L + 1 := by
      have h1 : s = ((Finset.univ.filter (· ∈ l)).erase c).erase r := by
        ext p
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        tauto
      have hc_in : c ∈ Finset.univ.filter (· ∈ l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
      have hr_in : r ∈ (Finset.univ.filter (· ∈ l)).erase c :=
        Finset.mem_erase.mpr ⟨hrc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl⟩⟩
      have hcard_l : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
        rw [← Fintype.card_subtype, card_points_on_line l]
      have h2 := Finset.card_erase_add_one hr_in
      have h3 := Finset.card_erase_add_one hc_in
      rw [h1]
      omega
    rcases hev with ⟨k, hk⟩
    rcases hev' with ⟨j, hj⟩
    omega

/-! ### Baer's Theorem and Bruck's Semiregularity Lemma -/

def FixP {P L : Type u} [Membership P L] (g : Collin P L) := {p : P // g • p = p}
def FixL {P L : Type u} [Membership P L] (g : Collin P L) := {l : L // g • l = l}

instance instMemFix {P L : Type u} [Membership P L] (g : Collin P L) :
    Membership (FixP g) (FixL g) :=
  ⟨fun l p => p.1 ∈ l.1⟩

@[simp]
theorem mem_fix_iff {P L : Type u} [Membership P L] {g : Collin P L} {p : FixP g} {l : FixL g} :
    p ∈ l ↔ p.1 ∈ l.1 :=
  Iff.rfl

instance instFiniteFixP {P L : Type u} [Membership P L] [Finite P] (g : Collin P L) :
    Finite (FixP g) :=
  Subtype.finite

instance instFiniteFixL {P L : Type u} [Membership P L] [Finite L] (g : Collin P L) :
    Finite (FixL g) :=
  Subtype.finite

noncomputable instance instFintypeFixP {P L : Type u} [Membership P L] [Fintype P] (g : Collin P L) :
    Fintype (FixP g) :=
  Subtype.fintype _

noncomputable instance instFintypeFixL {P L : Type u} [Membership P L] [Fintype L] (g : Collin P L) :
    Fintype (FixL g) :=
  Subtype.fintype _

private theorem smul_mkPoint_of_fix {g : Collin P L} {l₁ l₂ : L}
    (h1 : g • l₁ = l₁) (h2 : g • l₂ = l₂) (hne : l₁ ≠ l₂) :
    g • mkPoint (P := P) hne = mkPoint (P := P) hne := by
  rw [Collin.map_mkPoint]
  apply mkPoint_eq_of_mem
  · change mkPoint (P := P) hne ∈ g • l₁; rw [h1]; exact (mkPoint_ax hne).1
  · change mkPoint (P := P) hne ∈ g • l₂; rw [h2]; exact (mkPoint_ax hne).2

private theorem smul_mkLine_of_fix {g : Collin P L} {p₁ p₂ : P}
    (h1 : g • p₁ = p₁) (h2 : g • p₂ = p₂) (hne : p₁ ≠ p₂) :
    g • mkLine (L := L) hne = mkLine (L := L) hne := by
  rw [Collin.map_mkLine]
  apply mkLine_eq_of_mem
  · change g • p₁ ∈ mkLine (L := L) hne; rw [h1]; exact (mkLine_ax hne).1
  · change g • p₂ ∈ mkLine (L := L) hne; rw [h2]; exact (mkLine_ax hne).2

private theorem inv_nonfixed_point_unique_line {g : Collin P L} (h2 : g * g = 1)
    {p : P} (hp : g • p ≠ p) : ∃! l : L, p ∈ l ∧ g • l = l := by
  have hgg : g • (g • p) = p := by rw [← mul_smul, h2, one_smul]
  refine ⟨mkLine (L := L) hp.symm, ⟨(mkLine_ax hp.symm).1, ?_⟩, ?_⟩
  · have h1 : g • p ∈ g • mkLine (L := L) hp.symm := (g.smul_mem_smul p _).mpr (mkLine_ax hp.symm).1
    have h2' : p ∈ g • mkLine (L := L) hp.symm := by
      have hm := (g.smul_mem_smul (g • p) (mkLine (L := L) hp.symm)).mpr (mkLine_ax hp.symm).2
      rwa [hgg] at hm
    exact (eq_or_eq h2' h1 (mkLine_ax hp.symm).1 (mkLine_ax hp.symm).2).resolve_left hp.symm
  · rintro l ⟨hpl, hgl⟩
    have hgpl : g • p ∈ l := hgl ▸ (g.smul_mem_smul p l).mpr hpl
    exact (mkLine_eq_of_mem hp.symm hpl hgpl).symm

private theorem inv_nonfixed_line_unique_point {g : Collin P L} (h2 : g * g = 1)
    {l : L} (hl : g • l ≠ l) : ∃! p : P, p ∈ l ∧ g • p = p := by
  have hgg : g • (g • l) = l := by rw [← mul_smul, h2, one_smul]
  refine ⟨mkPoint (P := P) hl.symm, ⟨(mkPoint_ax hl.symm).1, ?_⟩, ?_⟩
  · have h1 : g • mkPoint (P := P) hl.symm ∈ g • l :=
      (g.smul_mem_smul _ l).mpr (mkPoint_ax hl.symm).1
    have h2' : g • mkPoint (P := P) hl.symm ∈ l := by
      have hm := (g.smul_mem_smul (mkPoint (P := P) hl.symm) (g • l)).mpr (mkPoint_ax hl.symm).2
      rwa [hgg] at hm
    exact (eq_or_eq h2' (mkPoint_ax hl.symm).1 h1 (mkPoint_ax hl.symm).2).resolve_right hl.symm
  · rintro p ⟨hpl, hgp⟩
    have hpl' : p ∈ g • l := hgp ▸ (g.smul_mem_smul p l).mpr hpl
    exact (mkPoint_eq_of_mem hl.symm hpl hpl').symm

private theorem exists_config_or_near_pencil
    {P' L' : Type u} [Membership P' L'] [HasPoints P' L'] [HasLines P' L']
    (hne : Nonempty P') :
    (∃ (p₁ p₂ p₃ : P') (l₁ l₂ l₃ : L'),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃) ∨
    ∃ (m : L') (p₀ : P'), ∀ p : P', p ∈ m ∨ p = p₀ := by
  by_cases hnp : ∃ (m : L') (p₀ : P'), ∀ p : P', p ∈ m ∨ p = p₀
  · exact Or.inr hnp
  · left
    push Not at hnp
    obtain ⟨p₁⟩ := hne
    obtain ⟨l₀, _⟩ := exists_line (L := L') p₁
    obtain ⟨q₁, _, hq₁p₁⟩ := hnp l₀ p₁
    have hp₁q₁ : p₁ ≠ q₁ := hq₁p₁.symm
    set s₃ : L' := mkLine (L := L') hp₁q₁
    obtain ⟨q₂, hq₂s₃⟩ := exists_point (P := P') s₃
    have hq₁q₂ : q₁ ≠ q₂ := fun h => hq₂s₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).2)
    have hp₁q₂ : p₁ ≠ q₂ := fun h => hq₂s₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).1)
    set s₁ : L' := mkLine (L := L') hq₁q₂
    set s₂ : L' := mkLine (L := L') hp₁q₂
    have hp₁s₁ : p₁ ∉ s₁ := fun h => by
      have heq : s₁ = s₃ :=
        (eq_or_eq h (mkLine_ax (L := L') hq₁q₂).1 (mkLine_ax (L := L') hp₁q₁).1
          (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
      exact hq₂s₃ (heq ▸ (mkLine_ax (L := L') hq₁q₂).2)
    have hq₁s₂ : q₁ ∉ s₂ := fun h => by
      have heq : s₂ = s₃ :=
        (eq_or_eq (mkLine_ax (L := L') hp₁q₂).1 h (mkLine_ax (L := L') hp₁q₁).1
          (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
      exact hq₂s₃ (heq ▸ (mkLine_ax (L := L') hp₁q₂).2)
    -- Helper: 4 points in general position give exists_config
    have four_pts : ∀ {a b c d : P'},
        ∀ (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d),
        a ∉ mkLine (L := L') hbc → a ∉ mkLine (L := L') hbd →
        b ∉ mkLine (L := L') had → c ∉ mkLine (L := L') had → c ∉ mkLine (L := L') hbd →
        ∃ (p₁ p₂ p₃ : P') (l₁ l₂ l₃ : L'),
          p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
      intro a b c d hbc had hbd h1 h2 h3 h6 h8
      exact ⟨a, b, c, mkLine (L := L') had, mkLine (L := L') hbc, mkLine (L := L') hbd,
        h1, h2, h3, (mkLine_ax (L := L') hbc).1, (mkLine_ax (L := L') hbd).1,
        h6, (mkLine_ax (L := L') hbc).2, h8⟩
    -- Helper: given a triangle (a, b, c) with r on ac (r ≠ a, c) and t on bc (t ≠ b, c)
    have two_tri_sides : ∀ {a b c r t : P'} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        a ∉ mkLine (L := L') hbc →
        r ∈ mkLine (L := L') hac → r ≠ a → r ≠ c →
        t ∈ mkLine (L := L') hbc → t ≠ b → t ≠ c →
        ∃ (p₁ p₂ p₃ : P') (l₁ l₂ l₃ : L'),
          p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
      intro a b c r t _ hac hbc ha_bc hr hra hrc ht htb htc
      have hb_ac : b ∉ mkLine (L := L') hac := fun h =>
        ha_bc ((eq_or_eq h (mkLine_ax (L := L') hac).2 (mkLine_ax (L := L') hbc).1
          (mkLine_ax (L := L') hbc).2).resolve_left hbc ▸ (mkLine_ax (L := L') hac).1)
      have hbr : b ≠ r := fun h => hb_ac (h ▸ hr)
      have ht_ac : t ∉ mkLine (L := L') hac := fun h =>
        htc ((eq_or_eq ht (mkLine_ax (L := L') hbc).2 h (mkLine_ax (L := L') hac).2).resolve_right
          (fun heq => ha_bc (heq ▸ (mkLine_ax (L := L') hac).1)))
      have hr_bc : r ∉ mkLine (L := L') hbc := fun h =>
        hrc ((eq_or_eq hr (mkLine_ax (L := L') hac).2 h (mkLine_ax (L := L') hbc).2).resolve_right
          (fun heq => ha_bc (heq ▸ (mkLine_ax (L := L') hac).1)))
      refine ⟨a, b, t, mkLine (L := L') hac, mkLine (L := L') hbc, mkLine (L := L') hbr,
        ha_bc, ?_, hb_ac, (mkLine_ax (L := L') hbc).1, (mkLine_ax (L := L') hbr).1, ht_ac, ht, ?_⟩
      · intro ha_br
        have : mkLine (L := L') hbr = mkLine (L := L') hac :=
          (eq_or_eq ha_br (mkLine_ax (L := L') hbr).2 (mkLine_ax (L := L') hac).1 hr).resolve_left hra.symm
        exact hb_ac (this ▸ (mkLine_ax (L := L') hbr).1)
      · intro ht_br
        have : mkLine (L := L') hbr = mkLine (L := L') hbc :=
          (eq_or_eq (mkLine_ax (L := L') hbr).1 ht_br (mkLine_ax (L := L') hbc).1 ht).resolve_left htb.symm
        exact hr_bc (this ▸ (mkLine_ax (L := L') hbr).2)
    -- Pick r ∉ s₁, r ≠ p₁
    obtain ⟨r, hrs₁, hrp₁⟩ := hnp s₁ p₁
    by_cases hrs₂ : r ∈ s₂
    · have hrq₂ : r ≠ q₂ := fun h => hrs₁ (h ▸ (mkLine_ax (L := L') hq₁q₂).2)
      obtain ⟨t, hts₂, htq₁⟩ := hnp s₂ q₁
      by_cases hts₁ : t ∈ s₁
      · have htq₂ : t ≠ q₂ := fun h => hts₂ (h ▸ (mkLine_ax (L := L') hp₁q₂).2)
        exact two_tri_sides hp₁q₁ hp₁q₂ hq₁q₂ hp₁s₁ hrs₂ hrp₁ hrq₂ hts₁ htq₁ htq₂
      · by_cases hts₃ : t ∈ s₃
        · have htp₁ : t ≠ p₁ := fun h => hts₂ (h ▸ (mkLine_ax (L := L') hp₁q₂).1)
          have hq₂p₁ : q₂ ≠ p₁ := hp₁q₂.symm
          have hq₁p₁ : q₁ ≠ p₁ := hp₁q₁.symm
          have hs₂' : mkLine (L := L') hq₂p₁ = s₂ :=
            (eq_or_eq (mkLine_ax (L := L') hq₂p₁).2 (mkLine_ax (L := L') hq₂p₁).1
              (mkLine_ax (L := L') hp₁q₂).1 (mkLine_ax (L := L') hp₁q₂).2).resolve_left hp₁q₂
          have hs₃' : mkLine (L := L') hq₁p₁ = s₃ :=
            (eq_or_eq (mkLine_ax (L := L') hq₁p₁).2 (mkLine_ax (L := L') hq₁p₁).1
              (mkLine_ax (L := L') hp₁q₁).1 (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
          exact two_tri_sides hq₁q₂.symm hq₂p₁ hq₁p₁ (hs₃' ▸ hq₂s₃)
            (hs₂'.symm ▸ hrs₂) hrq₂ hrp₁ (hs₃'.symm ▸ hts₃) htq₁ htp₁
        · have hq₁t : q₁ ≠ t := htq₁.symm
          have hp₁t : p₁ ≠ t := fun h => hts₂ (h ▸ (mkLine_ax (L := L') hp₁q₂).1)
          refine four_pts hq₁q₂ hp₁t hq₁t hp₁s₁ ?_ ?_ ?_ ?_
          · intro h
            have : mkLine (L := L') hq₁t = s₃ :=
              (eq_or_eq h (mkLine_ax (L := L') hq₁t).1 (mkLine_ax (L := L') hp₁q₁).1
                (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
            exact hts₃ (this ▸ (mkLine_ax (L := L') hq₁t).2)
          · intro h
            have : mkLine (L := L') hp₁t = s₃ :=
              (eq_or_eq (mkLine_ax (L := L') hp₁t).1 h (mkLine_ax (L := L') hp₁q₁).1
                (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
            exact hts₃ (this ▸ (mkLine_ax (L := L') hp₁t).2)
          · intro h
            have : mkLine (L := L') hp₁t = s₂ :=
              (eq_or_eq (mkLine_ax (L := L') hp₁t).1 h (mkLine_ax (L := L') hp₁q₂).1
                (mkLine_ax (L := L') hp₁q₂).2).resolve_left hp₁q₂
            exact hts₂ (this ▸ (mkLine_ax (L := L') hp₁t).2)
          · intro h
            have : mkLine (L := L') hq₁t = s₁ :=
              (eq_or_eq (mkLine_ax (L := L') hq₁t).1 h (mkLine_ax (L := L') hq₁q₂).1
                (mkLine_ax (L := L') hq₁q₂).2).resolve_left hq₁q₂
            exact hts₁ (this ▸ (mkLine_ax (L := L') hq₁t).2)
    · by_cases hrs₃ : r ∈ s₃
      · have hrq₁ : r ≠ q₁ := fun h => hrs₁ (h ▸ (mkLine_ax (L := L') hq₁q₂).1)
        obtain ⟨t, hts₃, htq₂⟩ := hnp s₃ q₂
        by_cases hts₁ : t ∈ s₁
        · have htq₁ : t ≠ q₁ := fun h => hts₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).2)
          have hq₂q₁ : q₂ ≠ q₁ := hq₁q₂.symm
          have hs₁' : mkLine (L := L') hq₂q₁ = s₁ :=
            (eq_or_eq (mkLine_ax (L := L') hq₂q₁).2 (mkLine_ax (L := L') hq₂q₁).1
              (mkLine_ax (L := L') hq₁q₂).1 (mkLine_ax (L := L') hq₁q₂).2).resolve_left hq₁q₂
          exact two_tri_sides hp₁q₂ hp₁q₁ hq₂q₁ (hs₁' ▸ hp₁s₁) hrs₃ hrp₁ hrq₁
            (hs₁'.symm ▸ hts₁) htq₂ htq₁
        · by_cases hts₂ : t ∈ s₂
          · have htp₁ : t ≠ p₁ := fun h => hts₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).1)
            have hq₁p₁ : q₁ ≠ p₁ := hp₁q₁.symm
            have hq₂p₁ : q₂ ≠ p₁ := hp₁q₂.symm
            have hs₃' : mkLine (L := L') hq₁p₁ = s₃ :=
              (eq_or_eq (mkLine_ax (L := L') hq₁p₁).2 (mkLine_ax (L := L') hq₁p₁).1
                (mkLine_ax (L := L') hp₁q₁).1 (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
            have hs₂' : mkLine (L := L') hq₂p₁ = s₂ :=
              (eq_or_eq (mkLine_ax (L := L') hq₂p₁).2 (mkLine_ax (L := L') hq₂p₁).1
                (mkLine_ax (L := L') hp₁q₂).1 (mkLine_ax (L := L') hp₁q₂).2).resolve_left hp₁q₂
            exact two_tri_sides hq₁q₂ hq₁p₁ hq₂p₁ (hs₂' ▸ hq₁s₂)
              (hs₃'.symm ▸ hrs₃) hrq₁ hrp₁ (hs₂'.symm ▸ hts₂) htq₂ htp₁
          · have hq₁t : q₁ ≠ t := fun h => hts₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).2)
            have hp₁t : p₁ ≠ t := fun h => hts₃ (h ▸ (mkLine_ax (L := L') hp₁q₁).1)
            refine four_pts hq₁q₂ hp₁t hq₁t hp₁s₁ ?_ ?_ ?_ ?_
            · intro h
              have : mkLine (L := L') hq₁t = s₃ :=
                (eq_or_eq h (mkLine_ax (L := L') hq₁t).1 (mkLine_ax (L := L') hp₁q₁).1
                  (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
              exact hts₃ (this ▸ (mkLine_ax (L := L') hq₁t).2)
            · intro h
              have : mkLine (L := L') hp₁t = s₃ :=
                (eq_or_eq (mkLine_ax (L := L') hp₁t).1 h (mkLine_ax (L := L') hp₁q₁).1
                  (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
              exact hts₃ (this ▸ (mkLine_ax (L := L') hp₁t).2)
            · intro h
              have : mkLine (L := L') hp₁t = s₂ :=
                (eq_or_eq (mkLine_ax (L := L') hp₁t).1 h (mkLine_ax (L := L') hp₁q₂).1
                  (mkLine_ax (L := L') hp₁q₂).2).resolve_left hp₁q₂
              exact hts₂ (this ▸ (mkLine_ax (L := L') hp₁t).2)
            · intro h
              have : mkLine (L := L') hq₁t = s₁ :=
                (eq_or_eq (mkLine_ax (L := L') hq₁t).1 h (mkLine_ax (L := L') hq₁q₂).1
                  (mkLine_ax (L := L') hq₁q₂).2).resolve_left hq₁q₂
              exact hts₁ (this ▸ (mkLine_ax (L := L') hq₁t).2)
      · have hp₁r : p₁ ≠ r := hrp₁.symm
        have hq₁r : q₁ ≠ r := fun h => hrs₁ (h ▸ (mkLine_ax (L := L') hq₁q₂).1)
        refine four_pts hq₁q₂ hp₁r hq₁r hp₁s₁ ?_ ?_ ?_ ?_
        · intro h
          have : mkLine (L := L') hq₁r = s₃ :=
            (eq_or_eq h (mkLine_ax (L := L') hq₁r).1 (mkLine_ax (L := L') hp₁q₁).1
              (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
          exact hrs₃ (this ▸ (mkLine_ax (L := L') hq₁r).2)
        · intro h
          have : mkLine (L := L') hp₁r = s₃ :=
            (eq_or_eq (mkLine_ax (L := L') hp₁r).1 h (mkLine_ax (L := L') hp₁q₁).1
              (mkLine_ax (L := L') hp₁q₁).2).resolve_left hp₁q₁
          exact hrs₃ (this ▸ (mkLine_ax (L := L') hp₁r).2)
        · intro h
          have : mkLine (L := L') hp₁r = s₂ :=
            (eq_or_eq (mkLine_ax (L := L') hp₁r).1 h (mkLine_ax (L := L') hp₁q₂).1
              (mkLine_ax (L := L') hp₁q₂).2).resolve_left hp₁q₂
          exact hrs₂ (this ▸ (mkLine_ax (L := L') hp₁r).2)
        · intro h
          have : mkLine (L := L') hq₁r = s₁ :=
            (eq_or_eq (mkLine_ax (L := L') hq₁r).1 h (mkLine_ax (L := L') hq₁q₂).1
              (mkLine_ax (L := L') hq₁q₂).2).resolve_left hq₁q₂
          exact hrs₁ (this ▸ (mkLine_ax (L := L') hq₁r).2)

theorem baer_or_persp [Finite P] {g : Collin P L} (hg : g ≠ 1) (h2 : g * g = 1) :
    (∃ c a, IsPersp g c a) ∨
    ∃ (m : ℕ) (inst : Configuration.ProjectivePlane (FixP g) (FixL g)),
      ProjectivePlane.order P L = m * m ∧ 1 < m ∧
      @ProjectivePlane.order (FixP g) (FixL g) _ inst = m ∧
      (∀ l : L, g • l ≠ l → ∃! p : P, p ∈ l ∧ g • p = p) ∧
      (∀ l : L, g • l = l → Nat.card {p : P // p ∈ l ∧ g • p = p} = m + 1) := by
  by_cases hpersp : ∃ c a, IsPersp g c a
  · exact Or.inl hpersp
  · right
    have : Finite L := finite_L (P := P)
    cases nonempty_fintype P
    cases nonempty_fintype L
    have hno_ax : ∀ a : L, ¬ IsAxial g a := fun a ha => by
      obtain ⟨c, hc⟩ := exists_center_of_axial ha
      exact hpersp ⟨c, a, hc, ha⟩
    have hno_cent : ∀ c : P, ¬ IsCentral g c := fun c hc => by
      obtain ⟨a, ha⟩ := exists_axis_of_central hc
      exact hpersp ⟨c, a, hc, ha⟩
    -- Build Nondegenerate, HasPoints, HasLines on (FixP g, FixL g)
    have hnondeg : Nondegenerate (FixP g) (FixL g) :=
      { exists_point := fun l => by
          have hna : ¬ IsAxial g l.1 := hno_ax l.1
          unfold IsAxial at hna
          push Not at hna
          obtain ⟨x, hxl, hgx⟩ := hna
          obtain ⟨m₁, m₂, hm12, hxm1, hxm2⟩ := point_exists_two_lines (L := L) x
          obtain ⟨m, hxm, hml⟩ : ∃ m : L, x ∈ m ∧ m ≠ l.1 :=
            if h1 : m₁ = l.1 then ⟨m₂, hxm2, h1 ▸ hm12.symm⟩ else ⟨m₁, hxm1, h1⟩
          have hgm : g • m ≠ m := by
            intro heq
            have hx1 : g • x ∈ m := heq ▸ (g.smul_mem_smul x m).mpr hxm
            have hx2 : g • x ∈ l.1 := l.2 ▸ (g.smul_mem_smul x l.1).mpr hxl
            exact hgx ((eq_or_eq hx1 hxm hx2 hxl).resolve_right hml)
          obtain ⟨p, ⟨hpm, hgp⟩, _⟩ := inv_nonfixed_line_unique_point h2 hgm
          refine ⟨⟨p, hgp⟩, ?_⟩
          intro hpl
          have hpl' : p ∈ l.1 := mem_fix_iff.mp hpl
          have hpx : p = x := (eq_or_eq hpm hxm hpl' hxl).resolve_right hml
          exact hgx (hpx ▸ hgp)
        exists_line := fun p => by
          have hnc : ¬ IsCentral g p.1 := hno_cent p.1
          unfold IsCentral at hnc
          push Not at hnc
          obtain ⟨l, hpl, hgl⟩ := hnc
          obtain ⟨y₁, y₂, hy12, hy1, hy2⟩ := line_exists_two_points (P := P) l
          obtain ⟨y, hyl, hyp⟩ : ∃ y : P, y ∈ l ∧ y ≠ p.1 :=
            if h1 : y₁ = p.1 then ⟨y₂, hy2, h1 ▸ hy12.symm⟩ else ⟨y₁, hy1, h1⟩
          have hgy : g • y ≠ y := by
            intro heq
            have hy1' : y ∈ g • l := heq ▸ (g.smul_mem_smul y l).mpr hyl
            have hp1' : p.1 ∈ g • l := p.2 ▸ (g.smul_mem_smul p.1 l).mpr hpl
            exact hgl ((eq_or_eq hy1' hp1' hyl hpl).resolve_left hyp)
          obtain ⟨m, ⟨hym, hgm⟩, _⟩ := inv_nonfixed_point_unique_line h2 hgy
          refine ⟨⟨m, hgm⟩, ?_⟩
          intro hpm
          have hpm' : p.1 ∈ m := mem_fix_iff.mp hpm
          have hml : m = l := (eq_or_eq hym hpm' hyl hpl).resolve_left hyp
          exact hgl (hml ▸ hgm)
        eq_or_eq := fun h1 h2' h3 h4 => by
          rcases @eq_or_eq P L _ _ _ _ _ _ (mem_fix_iff.mp h1) (mem_fix_iff.mp h2')
              (mem_fix_iff.mp h3) (mem_fix_iff.mp h4) with hp | hl
          · exact Or.inl (Subtype.ext hp)
          · exact Or.inr (Subtype.ext hl) }
    have hHP : HasPoints (FixP g) (FixL g) :=
      { hnondeg with
        mkPoint := fun {l₁ l₂} hl =>
          let hne : l₁.1 ≠ l₂.1 := fun h => hl (Subtype.ext h)
          ⟨mkPoint (P := P) hne, smul_mkPoint_of_fix l₁.2 l₂.2 hne⟩
        mkPoint_ax := fun {l₁ l₂} hl => mkPoint_ax (P := P) (fun h => hl (Subtype.ext h)) }
    have hHL : HasLines (FixP g) (FixL g) :=
      { hnondeg with
        mkLine := fun {p₁ p₂} hp =>
          let hne : p₁.1 ≠ p₂.1 := fun h => hp (Subtype.ext h)
          ⟨mkLine (L := L) hne, smul_mkLine_of_fix p₁.2 p₂.2 hne⟩
        mkLine_ax := fun {p₁ p₂} hp => mkLine_ax (L := L) (fun h => hp (Subtype.ext h)) }
    -- FixP g is nonempty
    have hne_fix : Nonempty (FixP g) := by
      have hex : ∃ x : P, g • x ≠ x := by
        by_contra h
        push Not at h
        apply hg
        apply Collin.ext_toP
        ext x
        exact h x
      obtain ⟨x, hx⟩ := hex
      obtain ⟨l, ⟨_, hgl⟩, _⟩ := inv_nonfixed_point_unique_line h2 hx
      obtain ⟨p, _⟩ := hnondeg.exists_point ⟨l, hgl⟩
      exact ⟨p⟩
    -- Prove exists_config by ruling out the near-pencil case
    have hconfig :
        ∃ (p₁ p₂ p₃ : FixP g) (l₁ l₂ l₃ : FixL g),
          p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
      rcases @exists_config_or_near_pencil (FixP g) (FixL g) _ hHP hHL hne_fix with hok | ⟨m, p₀, hall⟩
      · exact hok
      · exfalso
        have hp₀m : p₀.1 ∉ m.1 := by
          intro h
          obtain ⟨q, hqm⟩ := hnondeg.exists_point m
          rcases hall q with h1 | h2'
          · exact hqm h1
          · exact hqm (h2'.symm ▸ mem_fix_iff.mpr h)
        -- Every fixed line ≠ m must be mkLine (p₀, q) for some fixed q ∈ m
        let S : Type u := {q : P // q ∈ m.1 ∧ g • q = q}
        have hcardP : Fintype.card (FixP g) = Fintype.card S + 1 := by
          have e : FixP g ≃ Option S :=
            { toFun := fun p =>
                if hpm : p.1 ∈ m.1 then some ⟨p.1, hpm, p.2⟩ else none
              invFun := fun o =>
                match o with
                | some q => ⟨q.1, q.2.2⟩
                | none => p₀
              left_inv := fun p => by
                by_cases hpm : p.1 ∈ m.1
                · simp only [hpm, dite_true]
                  exact Subtype.ext rfl
                · simp only [hpm, dite_false]
                  rcases hall p with h1 | h2'
                  · exact False.elim (hpm (mem_fix_iff.mp h1))
                  · exact h2'.symm
              right_inv := fun o => by
                cases o with
                | none => simp [hp₀m]
                | some q => simp [q.2.1] }
          rw [Fintype.card_congr e, Fintype.card_option]
        have hcardPL : Fintype.card (FixP g) = Fintype.card (FixL g) :=
          card_fixedP_eq_card_fixedL g
        let fL : Option S → FixL g := fun o =>
          match o with
          | none => m
          | some q =>
            let hne : p₀.1 ≠ q.1 := fun h => hp₀m (h ▸ q.2.1)
            ⟨mkLine (L := L) hne, smul_mkLine_of_fix p₀.2 q.2.2 hne⟩
        have hfL_inj : Function.Injective fL := by
          intro o₁ o₂ heq
          cases o₁ with
          | none =>
            cases o₂ with
            | none => rfl
            | some q₂ =>
              have hne : p₀.1 ≠ q₂.1 := fun h => hp₀m (h ▸ q₂.2.1)
              have hval : m.1 = mkLine (L := L) hne := congr_arg Subtype.val heq
              exact False.elim (hp₀m (hval ▸ (mkLine_ax hne).1))
          | some q₁ =>
            cases o₂ with
            | none =>
              have hne : p₀.1 ≠ q₁.1 := fun h => hp₀m (h ▸ q₁.2.1)
              have hval : mkLine (L := L) hne = m.1 := congr_arg Subtype.val heq
              exact False.elim (hp₀m (hval ▸ (mkLine_ax hne).1))
            | some q₂ =>
              congr 1
              apply Subtype.ext
              have hne1 : p₀.1 ≠ q₁.1 := fun h => hp₀m (h ▸ q₁.2.1)
              have hne2 : p₀.1 ≠ q₂.1 := fun h => hp₀m (h ▸ q₂.2.1)
              have hval : mkLine (L := L) hne1 = mkLine (L := L) hne2 := congr_arg Subtype.val heq
              have hne_m : mkLine (L := L) hne1 ≠ m.1 := fun h => hp₀m (h ▸ (mkLine_ax hne1).1)
              exact (eq_or_eq (mkLine_ax hne1).2 (hval ▸ (mkLine_ax hne2).2)
                q₁.2.1 q₂.2.1).resolve_right hne_m
        have hfL_surj : Function.Surjective fL :=
          ((Fintype.bijective_iff_injective_and_card fL).mpr
            ⟨hfL_inj, by rw [Fintype.card_option, ← hcardP, hcardPL]⟩).2
        -- Partition {x : P // x ∉ m.1 ∧ x ≠ p₀.1} via direct bijection from sigma type
        let n := ProjectivePlane.order P L
        let gpart : (Σ q : S,
            {x : P // x ∈ mkLine (L := L) (show p₀.1 ≠ q.1 from fun h => hp₀m (h ▸ q.2.1)) ∧
              x ≠ p₀.1 ∧ x ≠ q.1}) → {x : P // x ∉ m.1 ∧ x ≠ p₀.1} := fun ⟨q, x⟩ =>
          have hne : p₀.1 ≠ q.1 := fun h => hp₀m (h ▸ q.2.1)
          have hne_m : mkLine (L := L) hne ≠ m.1 := fun h => hp₀m (h ▸ (mkLine_ax hne).1)
          ⟨x.1, fun hxm => x.2.2.2
            ((eq_or_eq x.2.1 (mkLine_ax hne).2 hxm q.2.1).resolve_right hne_m), x.2.2.1⟩
        have hgpart_bij : Function.Bijective gpart := by
          constructor
          · rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ heq
            have hx_eq : x₁.1 = x₂.1 := congr_arg Subtype.val heq
            have hne1 : p₀.1 ≠ q₁.1 := fun h => hp₀m (h ▸ q₁.2.1)
            have hne2 : p₀.1 ≠ q₂.1 := fun h => hp₀m (h ▸ q₂.2.1)
            have hline_eq : mkLine (L := L) hne1 = mkLine (L := L) hne2 :=
              (eq_or_eq (mkLine_ax hne1).1 x₁.2.1 (mkLine_ax hne2).1 (hx_eq ▸ x₂.2.1)).resolve_left
                x₁.2.2.1.symm
            have hne_m : mkLine (L := L) hne1 ≠ m.1 := fun h => hp₀m (h ▸ (mkLine_ax hne1).1)
            have hq_val : q₁.1 = q₂.1 :=
              (eq_or_eq (mkLine_ax hne1).2 (hline_eq ▸ (mkLine_ax hne2).2)
                q₁.2.1 q₂.2.1).resolve_right hne_m
            have hq_eq : q₁ = q₂ := Subtype.ext hq_val
            subst hq_eq
            exact Sigma.subtype_ext rfl hx_eq
          · rintro ⟨x, hxm, hxp0⟩
            have hgx : g • x ≠ x := fun hfix => by
              rcases hall ⟨x, hfix⟩ with h1 | h2'
              · exact hxm (mem_fix_iff.mp h1)
              · exact hxp0 (congr_arg Subtype.val h2')
            obtain ⟨l, ⟨hxl, hgl⟩, _⟩ := inv_nonfixed_point_unique_line h2 hgx
            obtain ⟨o, ho⟩ := hfL_surj ⟨l, hgl⟩
            cases o with
            | none =>
              have hlm : m.1 = l := congr_arg Subtype.val ho
              exact False.elim (hxm (hlm.symm ▸ hxl))
            | some q =>
              have hne : p₀.1 ≠ q.1 := fun h => hp₀m (h ▸ q.2.1)
              have hlq : mkLine (L := L) hne = l := congr_arg Subtype.val ho
              refine ⟨⟨q, ⟨x, hlq ▸ hxl, hxp0, fun hxq => hxm (hxq ▸ q.2.1)⟩⟩, ?_⟩
              exact Subtype.ext rfl
        have hLHS : Fintype.card {x : P // x ∉ m.1 ∧ x ≠ p₀.1} + 1 = n ^ 2 := by
          have e1 : {x : P // x ∉ m.1 ∧ x ≠ p₀.1} ≃ {y : {x : P // x ∉ m.1} // ¬ y.1 = p₀.1} :=
            { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr e1]
          have hsub := Fintype.card_subtype_compl (fun y : {x : P // x ∉ m.1} => y.1 = p₀.1)
          have h1 : Fintype.card {y : {x : P // x ∉ m.1} // y.1 = p₀.1} = 1 := by
            rw [Fintype.card_eq_one_iff]
            exact ⟨⟨⟨p₀.1, hp₀m⟩, rfl⟩, fun ⟨⟨y, _⟩, hy⟩ => Subtype.ext (Subtype.ext hy)⟩
          have h2' : Fintype.card {x : P // x ∉ m.1} = n ^ 2 := card_points_not_mem m.1
          have hpos : 1 ≤ n ^ 2 := by
            have := ProjectivePlane.one_lt_order P L
            nlinarith
          rw [hsub, h1, h2']
          omega
        have hfiber : ∀ q : S,
            Fintype.card {x : P // x ∈ mkLine (L := L) (show p₀.1 ≠ q.1 from fun h => hp₀m (h ▸ q.2.1)) ∧
              x ≠ p₀.1 ∧ x ≠ q.1} + 2 = n + 1 := by
          intro q
          have hne : p₀.1 ≠ q.1 := fun h => hp₀m (h ▸ q.2.1)
          let lq : L := mkLine (L := L) hne
          change Fintype.card {x : P // x ∈ lq ∧ x ≠ p₀.1 ∧ x ≠ q.1} + 2 = n + 1
          let s1 : Finset P := Finset.univ.filter (· ∈ lq)
          have hp0_in : p₀.1 ∈ s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mkLine_ax hne).1⟩
          have hq_in : q.1 ∈ s1.erase p₀.1 :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mkLine_ax hne).2⟩⟩
          have hs1_card : s1.card = n + 1 := by
            rw [← Fintype.card_subtype, card_points_on_line lq]
          have hfilt : (s1.erase p₀.1).erase q.1 =
              Finset.univ.filter (fun x => x ∈ lq ∧ x ≠ p₀.1 ∧ x ≠ q.1) := by
            ext x
            simp only [s1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          have hcard_eq : Fintype.card {x : P // x ∈ lq ∧ x ≠ p₀.1 ∧ x ≠ q.1} =
              ((s1.erase p₀.1).erase q.1).card := by
            rw [hfilt, Fintype.card_subtype]
          have ha := Finset.card_erase_add_one hq_in
          have hb := Finset.card_erase_add_one hp0_in
          omega
        have hRHS : Fintype.card {x : P // x ∉ m.1 ∧ x ≠ p₀.1} = Fintype.card S * (n - 1) := by
          rw [← Fintype.card_of_bijective hgpart_bij, Fintype.card_sigma]
          have hfn : ∀ q : S,
              Fintype.card {x : P // x ∈ mkLine (L := L) (show p₀.1 ≠ q.1 from fun h => hp₀m (h ▸ q.2.1)) ∧
                x ≠ p₀.1 ∧ x ≠ q.1} = n - 1 := fun q => by
            have := hfiber q
            omega
          simp_rw [hfn, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hn_gt : 1 < n := ProjectivePlane.one_lt_order P L
        have hScard : Fintype.card S = n + 1 := by
          have hmul : Fintype.card S * (n - 1) = (n + 1) * (n - 1) := by
            zify [Nat.le_of_lt hn_gt] at hLHS hRHS ⊢
            nlinarith
          exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
        -- Therefore every point of m.1 is fixed by g, contradicting hno_ax m.1
        have hax_m : IsAxial g m.1 := by
          let fS : S → {p : P // p ∈ m.1} := fun q => ⟨q.1, q.2.1⟩
          have hfS_inj : Function.Injective fS := fun q₁ q₂ h =>
            Subtype.ext (congr_arg (fun x : {p : P // p ∈ m.1} => x.1) h)
          have hfS_surj : Function.Surjective fS :=
            ((Fintype.bijective_iff_injective_and_card fS).mpr
              ⟨hfS_inj, by rw [hScard, card_points_on_line m.1]⟩).2
          intro p hpm
          obtain ⟨q, hq⟩ := hfS_surj ⟨p, hpm⟩
          have hpq : q.1 = p := congr_arg Subtype.val hq
          exact hpq ▸ q.2.2
        exact hno_ax m.1 hax_m
    let inst : Configuration.ProjectivePlane (FixP g) (FixL g) :=
      { hHP, hHL with exists_config := hconfig }
    let m : ℕ := @ProjectivePlane.order (FixP g) (FixL g) _ inst
    have hm_gt : 1 < m := @ProjectivePlane.one_lt_order (FixP g) (FixL g) _ inst _ _
    have hfix_on_line : ∀ l : L, g • l = l → Nat.card {p : P // p ∈ l ∧ g • p = p} = m + 1 := by
      intro l hl
      let lg : FixL g := ⟨l, hl⟩
      have e : {p : P // p ∈ l ∧ g • p = p} ≃ {p : FixP g // p ∈ lg} :=
        { toFun := fun p => ⟨⟨p.1, p.2.2⟩, mem_fix_iff.mpr p.2.1⟩
          invFun := fun p => ⟨p.1.1, mem_fix_iff.mp p.2, p.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      exact @ProjectivePlane.pointCount_eq (FixP g) (FixL g) _ inst _ _ lg
    -- Prove n = m * m by counting all points of P
    let n := ProjectivePlane.order P L
    have hcard_fixP : Fintype.card (FixP g) = m ^ 2 + m + 1 :=
      @ProjectivePlane.card_points (FixP g) (FixL g) _ inst _ _
    have hcard_fixL : Fintype.card (FixL g) = m ^ 2 + m + 1 :=
      @ProjectivePlane.card_lines (FixP g) (FixL g) _ inst _ _
    let gpart_nonfix : (Σ l : FixL g, {p : P // p ∈ l.1 ∧ g • p ≠ p}) →
        {p : P // g • p ≠ p} := fun ⟨_, p⟩ => ⟨p.1, p.2.2⟩
    have hgpart_nonfix_bij : Function.Bijective gpart_nonfix := by
      constructor
      · rintro ⟨l₁, p₁⟩ ⟨l₂, p₂⟩ heq
        have hp_eq : p₁.1 = p₂.1 := congr_arg Subtype.val heq
        obtain ⟨l, _, hl_uniq⟩ := inv_nonfixed_point_unique_line h2 p₁.2.2
        have hl1 : l₁.1 = l := hl_uniq l₁.1 ⟨p₁.2.1, l₁.2⟩
        have hl2 : l₂.1 = l := hl_uniq l₂.1 ⟨hp_eq ▸ p₂.2.1, l₂.2⟩
        have hl_eq : l₁ = l₂ := Subtype.ext (hl1.trans hl2.symm)
        subst hl_eq
        exact Sigma.subtype_ext rfl hp_eq
      · rintro ⟨p, hgp⟩
        obtain ⟨l, ⟨hpl, hgl⟩, _⟩ := inv_nonfixed_point_unique_line h2 hgp
        exact ⟨⟨⟨l, hgl⟩, ⟨p, hpl, hgp⟩⟩, rfl⟩
    have hline_nonfix : ∀ l : FixL g,
        Fintype.card {p : P // p ∈ l.1 ∧ g • p ≠ p} + (m + 1) = n + 1 := by
      intro l
      have e1 : {p : P // p ∈ l.1 ∧ g • p ≠ p} ≃ {p : {p : P // p ∈ l.1} // ¬ g • p.1 = p.1} :=
        { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
          invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have e2 : {p : {p : P // p ∈ l.1} // g • p.1 = p.1} ≃ {p : P // p ∈ l.1 ∧ g • p = p} :=
        { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
          invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hfix_card : Fintype.card {p : P // p ∈ l.1 ∧ g • p = p} = m + 1 := by
        rw [← Nat.card_eq_fintype_card]
        exact hfix_on_line l.1 l.2
      rw [Fintype.card_congr e1,
        Fintype.card_subtype_compl (fun p : {p : P // p ∈ l.1} => g • p.1 = p.1),
        Fintype.card_congr e2, hfix_card, card_points_on_line l.1]
      have hle : m + 1 ≤ n + 1 := by
        rw [← hfix_card, ← card_points_on_line l.1]
        exact Fintype.card_le_of_injective (fun p : {p : P // p ∈ l.1 ∧ g • p = p} => ⟨p.1, p.2.1⟩)
          (fun _ _ h => Subtype.ext (congr_arg (fun x : {p : P // p ∈ l.1} => x.1) h))
      omega
    have hm_lt_n : m < n := by
      obtain ⟨l₀⟩ : Nonempty (FixL g) := by
        obtain ⟨p⟩ := hne_fix
        obtain ⟨l, _⟩ := hnondeg.exists_line p
        exact ⟨l⟩
      have hna : ¬ IsAxial g l₀.1 := hno_ax l₀.1
      unfold IsAxial at hna
      push Not at hna
      obtain ⟨x, hxl, hgx⟩ := hna
      have hpos : 0 < Fintype.card {p : P // p ∈ l₀.1 ∧ g • p ≠ p} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, hxl, hgx⟩⟩
      have := hline_nonfix l₀
      omega
    have htotal : n ^ 2 + n + 1 = (m ^ 2 + m + 1) + (m ^ 2 + m + 1) * (n - m) := by
      have hsplit : Fintype.card P =
          Fintype.card {p : P // g • p = p} + Fintype.card {p : P // g • p ≠ p} := by
        have h1 : Fintype.card {p : P // g • p ≠ p} =
            Fintype.card P - Fintype.card {p : P // g • p = p} :=
          Fintype.card_subtype_compl (fun p : P => g • p = p)
        have hle := Fintype.card_subtype_le (fun p : P => g • p = p)
        omega
      have hfix_eq : Fintype.card {p : P // g • p = p} = m ^ 2 + m + 1 := hcard_fixP
      have hnonfix_eq : Fintype.card {p : P // g • p ≠ p} = (m ^ 2 + m + 1) * (n - m) := by
        rw [← Fintype.card_of_bijective hgpart_nonfix_bij, Fintype.card_sigma]
        have hfn : ∀ l : FixL g, Fintype.card {p : P // p ∈ l.1 ∧ g • p ≠ p} = n - m := fun l => by
          have := hline_nonfix l
          omega
        simp_rw [hfn, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_fixL]
      rw [ProjectivePlane.card_points P L] at hsplit
      rw [hfix_eq, hnonfix_eq] at hsplit
      exact hsplit
    have hord : n = m * m := by
      set d := n - m
      have hd_pos : 0 < d := by omega
      have hn_eq : n = m + d := by omega
      rw [hn_eq] at htotal
      nlinarith
    exact ⟨m, inst, hord, hm_gt, rfl, fun l hl => inv_nonfixed_line_unique_point h2 hl, hfix_on_line⟩

theorem ker_fix_off_baer_eq_one [Finite P] {z k : Collin P L} {m : ℕ}
    (inst : Configuration.ProjectivePlane (FixP z) (FixL z))
    (hord : ProjectivePlane.order P L = m * m)
    (hm : @ProjectivePlane.order (FixP z) (FixL z) _ inst = m)
    (hk_fix : ∀ p : P, z • p = p → k • p = p)
    {l₀ : L} (hl₀ : z • l₀ = l₀) {q : P} (hql₀ : q ∈ l₀) (hqz : z • q ≠ q)
    (hkq : k • q = q) : k = 1 := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  -- Step 1: k fixes every line fixed by z
  have hk_fixL : ∀ l : L, z • l = l → k • l = l := by
    intro l hl
    obtain ⟨p₁, p₂, hp12, hp1l, hp2l⟩ :=
      @line_exists_two_points (FixP z) (FixL z) _ inst ⟨l, hl⟩
    have hp1l' : p₁.1 ∈ l := mem_fix_iff.mp hp1l
    have hp2l' : p₂.1 ∈ l := mem_fix_iff.mp hp2l
    have hne : p₁.1 ≠ p₂.1 := fun h => hp12 (Subtype.ext h)
    have h1 : p₁.1 ∈ k • l := hk_fix p₁.1 p₁.2 ▸ (k.smul_mem_smul p₁.1 l).mpr hp1l'
    have h2 : p₂.1 ∈ k • l := hk_fix p₂.1 p₂.2 ▸ (k.smul_mem_smul p₂.1 l).mpr hp2l'
    exact (eq_or_eq h1 h2 hp1l' hp2l').resolve_left hne
  -- Step 2: Build ProjectivePlane (FixP k) (FixL k) by lifting inst.exists_config
  obtain ⟨zp₁, zp₂, zp₃, zl₁, zl₂, zl₃, hz12, hz13, hz21, hz22, hz23, hz31, hz32, hz33⟩ :=
    inst.exists_config
  have hz12' : zp₁.1 ∉ zl₂.1 := fun h => hz12 (mem_fix_iff.mpr h)
  have hz13' : zp₁.1 ∉ zl₃.1 := fun h => hz13 (mem_fix_iff.mpr h)
  have hz21' : zp₂.1 ∉ zl₁.1 := fun h => hz21 (mem_fix_iff.mpr h)
  have hz22' : zp₂.1 ∈ zl₂.1 := mem_fix_iff.mp hz22
  have hz23' : zp₂.1 ∈ zl₃.1 := mem_fix_iff.mp hz23
  have hz31' : zp₃.1 ∉ zl₁.1 := fun h => hz31 (mem_fix_iff.mpr h)
  have hz32' : zp₃.1 ∈ zl₂.1 := mem_fix_iff.mp hz32
  have hz33' : zp₃.1 ∉ zl₃.1 := fun h => hz33 (mem_fix_iff.mpr h)
  have hnondegK : Nondegenerate (FixP k) (FixL k) :=
    { exists_point := fun l => by
        by_cases h1 : zp₁.1 ∉ l.1
        · exact ⟨⟨zp₁.1, hk_fix zp₁.1 zp₁.2⟩, fun hm' => h1 (mem_fix_iff.mp hm')⟩
        · push Not at h1
          by_cases h2 : zp₂.1 ∉ l.1
          · exact ⟨⟨zp₂.1, hk_fix zp₂.1 zp₂.2⟩, fun hm' => h2 (mem_fix_iff.mp hm')⟩
          · push Not at h2
            by_cases h3 : zp₃.1 ∉ l.1
            · exact ⟨⟨zp₃.1, hk_fix zp₃.1 zp₃.2⟩, fun hm' => h3 (mem_fix_iff.mp hm')⟩
            · push Not at h3
              have hp23 : zp₂.1 ≠ zp₃.1 := fun h => hz33' (h ▸ hz23')
              have hle : l.1 = zl₂.1 := (eq_or_eq h2 h3 hz22' hz32').resolve_left hp23
              exact False.elim (hz12' (hle ▸ h1))
      exists_line := fun p => by
        by_cases h1 : p.1 ∉ zl₁.1
        · exact ⟨⟨zl₁.1, hk_fixL zl₁.1 zl₁.2⟩, fun hm' => h1 (mem_fix_iff.mp hm')⟩
        · push Not at h1
          by_cases h2 : p.1 ∉ zl₂.1
          · exact ⟨⟨zl₂.1, hk_fixL zl₂.1 zl₂.2⟩, fun hm' => h2 (mem_fix_iff.mp hm')⟩
          · push Not at h2
            by_cases h3 : p.1 ∉ zl₃.1
            · exact ⟨⟨zl₃.1, hk_fixL zl₃.1 zl₃.2⟩, fun hm' => h3 (mem_fix_iff.mp hm')⟩
            · push Not at h3
              have hl23 : zl₂.1 ≠ zl₃.1 := fun h => hz33' (h ▸ hz32')
              have hpe : p.1 = zp₂.1 := (eq_or_eq h2 hz22' h3 hz23').resolve_right hl23
              exact False.elim (hz21' (hpe ▸ h1))
      eq_or_eq := fun h1 h2' h3 h4 => by
        rcases @eq_or_eq P L _ _ _ _ _ _ (mem_fix_iff.mp h1) (mem_fix_iff.mp h2')
            (mem_fix_iff.mp h3) (mem_fix_iff.mp h4) with hp | hl
        · exact Or.inl (Subtype.ext hp)
        · exact Or.inr (Subtype.ext hl) }
  let instK : Configuration.ProjectivePlane (FixP k) (FixL k) :=
    { hnondegK with
      mkPoint := fun {l₁ l₂} hl =>
        let hne : l₁.1 ≠ l₂.1 := fun h => hl (Subtype.ext h)
        ⟨mkPoint (P := P) hne, smul_mkPoint_of_fix l₁.2 l₂.2 hne⟩
      mkPoint_ax := fun {l₁ l₂} hl => mkPoint_ax (P := P) (fun h => hl (Subtype.ext h))
      mkLine := fun {p₁ p₂} hp =>
        let hne : p₁.1 ≠ p₂.1 := fun h => hp (Subtype.ext h)
        ⟨mkLine (L := L) hne, smul_mkLine_of_fix p₁.2 p₂.2 hne⟩
      mkLine_ax := fun {p₁ p₂} hp => mkLine_ax (L := L) (fun h => hp (Subtype.ext h))
      exists_config :=
        ⟨⟨zp₁.1, hk_fix _ zp₁.2⟩, ⟨zp₂.1, hk_fix _ zp₂.2⟩, ⟨zp₃.1, hk_fix _ zp₃.2⟩,
         ⟨zl₁.1, hk_fixL _ zl₁.2⟩, ⟨zl₂.1, hk_fixL _ zl₂.2⟩, ⟨zl₃.1, hk_fixL _ zl₃.2⟩,
         hz12', hz13', hz21', hz22', hz23', hz31', hz32', hz33'⟩ }
  -- Step 3: Show order(Fix(k)) ≥ m + 1
  let r := @ProjectivePlane.order (FixP k) (FixL k) _ instK
  have hkl₀ : k • l₀ = l₀ := hk_fixL l₀ hl₀
  have hr_ge : m + 1 ≤ r := by
    let l₀z : FixL z := ⟨l₀, hl₀⟩
    let l₀k : FixL k := ⟨l₀, hkl₀⟩
    let f : Option {p : FixP z // p ∈ l₀z} → {p : FixP k // p ∈ l₀k} := fun o =>
      match o with
      | none => ⟨⟨q, hkq⟩, mem_fix_iff.mpr hql₀⟩
      | some p => ⟨⟨p.1.1, hk_fix p.1.1 p.1.2⟩, mem_fix_iff.mpr (mem_fix_iff.mp p.2)⟩
    have hf_inj : Function.Injective f := by
      intro o₁ o₂ heq
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some p₂ =>
          have hqp : q = p₂.1.1 := congr_arg (fun x => x.1.1) heq
          exact False.elim (hqz (hqp ▸ p₂.1.2))
      | some p₁ =>
        cases o₂ with
        | none =>
          have hqp : p₁.1.1 = q := congr_arg (fun x => x.1.1) heq
          exact False.elim (hqz (hqp ▸ p₁.1.2))
        | some p₂ =>
          congr 1
          exact Subtype.ext (Subtype.ext (congr_arg (fun x => x.1.1) heq))
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_option] at hle
    have hcz : Fintype.card {p : FixP z // p ∈ l₀z} = m + 1 := by
      rw [@card_points_on_line (FixP z) (FixL z) _ inst _ _ l₀z, hm]
    have hck : Fintype.card {p : FixP k // p ∈ l₀k} = r + 1 :=
      @card_points_on_line (FixP k) (FixL k) _ instK _ _ l₀k
    omega
  -- Step 4: If k ≠ 1, find p₀ ∈ FixP k and a line M ∋ p₀ not fixed by k
  by_contra hk
  have hp23_ne : zp₂.1 ≠ zp₃.1 := fun h => hz33' (h ▸ hz23')
  have hex_pM : ∃ (p₀ : FixP k) (M : L), p₀.1 ∈ M ∧ k • M ≠ M := by
    by_cases h2c : IsCentral k zp₂.1
    · have h3nc : ¬ IsCentral k zp₃.1 := fun h3c =>
        hp23_ne (persp_center_unique hk h2c h3c)
      unfold IsCentral at h3nc
      push Not at h3nc
      obtain ⟨M, h3M, hkM⟩ := h3nc
      exact ⟨⟨zp₃.1, hk_fix _ zp₃.2⟩, M, h3M, hkM⟩
    · unfold IsCentral at h2c
      push Not at h2c
      obtain ⟨M, h2M, hkM⟩ := h2c
      exact ⟨⟨zp₂.1, hk_fix _ zp₂.2⟩, M, h2M, hkM⟩
  obtain ⟨p₀, M, hp₀M, hkM⟩ := hex_pM
  -- Step 5: r^2 lines of FixL k not through p₀ meet M \ {p₀} in distinct points
  let ψ : {l : FixL k // p₀ ∉ l} → {x : P // x ∈ M ∧ x ≠ p₀.1} := fun l =>
    have hlM : l.1.1 ≠ M := fun h => l.2 (mem_fix_iff.mpr (h ▸ hp₀M))
    ⟨mkPoint (P := P) hlM, (mkPoint_ax hlM).2,
      fun h => l.2 (mem_fix_iff.mpr (h ▸ (mkPoint_ax hlM).1))⟩
  have hψ_inj : Function.Injective ψ := by
    intro l₁ l₂ heq
    by_contra hne
    have hl₁₂ : l₁.1.1 ≠ l₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
    have hl1M : l₁.1.1 ≠ M := fun h => l₁.2 (mem_fix_iff.mpr (h ▸ hp₀M))
    have hl2M : l₂.1.1 ≠ M := fun h => l₂.2 (mem_fix_iff.mpr (h ▸ hp₀M))
    set x : P := mkPoint (P := P) hl1M
    have hx1 : x ∈ l₁.1.1 := (mkPoint_ax hl1M).1
    have hx2 : x ∈ l₂.1.1 := by
      have h' : x = mkPoint (P := P) hl2M := congr_arg Subtype.val heq
      rw [h']
      exact (mkPoint_ax hl2M).1
    have hxM : x ∈ M := (mkPoint_ax hl1M).2
    have hxp0 : x ≠ p₀.1 := fun h => l₁.2 (mem_fix_iff.mpr (h ▸ hx1))
    have hkx : k • x = x := by
      have h1 : k • x ∈ l₁.1.1 := l₁.1.2 ▸ (k.smul_mem_smul x l₁.1.1).mpr hx1
      have h2 : k • x ∈ l₂.1.1 := l₂.1.2 ▸ (k.smul_mem_smul x l₂.1.1).mpr hx2
      exact (eq_or_eq h1 hx1 h2 hx2).resolve_right hl₁₂
    have hkM_eq : k • M = M := by
      have h1 : x ∈ k • M := hkx ▸ (k.smul_mem_smul x M).mpr hxM
      have h2 : p₀.1 ∈ k • M := p₀.2 ▸ (k.smul_mem_smul p₀.1 M).mpr hp₀M
      exact (eq_or_eq h1 h2 hxM hp₀M).resolve_left hxp0
    exact hkM hkM_eq
  have hle_r : Fintype.card {l : FixL k // p₀ ∉ l} ≤ Fintype.card {x : P // x ∈ M ∧ x ≠ p₀.1} :=
    Fintype.card_le_of_injective ψ hψ_inj
  have hdom : Fintype.card {l : FixL k // p₀ ∉ l} = r ^ 2 :=
    @card_lines_not_mem (FixP k) (FixL k) _ instK _ _ p₀
  have hcod : Fintype.card {x : P // x ∈ M ∧ x ≠ p₀.1} = ProjectivePlane.order P L := by
    have h1 : Finset.univ.filter (fun x : P => x ∈ M ∧ x ≠ p₀.1) =
        (Finset.univ.filter (· ∈ M)).erase p₀.1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hp0_in : p₀.1 ∈ Finset.univ.filter (· ∈ M) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀M⟩
    have hMcard : (Finset.univ.filter (· ∈ M)).card = ProjectivePlane.order P L + 1 := by
      rw [← Fintype.card_subtype, card_points_on_line M]
    rw [Fintype.card_subtype, h1, Finset.card_erase_of_mem hp0_in, hMcard]
    omega
  rw [hdom, hcod, hord] at hle_r
  nlinarith

end Module2

-- BEGIN OW_PART1

/-! ### Part 3: Ostrom-Wagner Section 5 & Wagner Theorem 2 (Part 1) -/

section OWHelpersBasic

variable {P L : Type u} [Membership P L]

theorem persp_one (c : P) (a : L) : IsPersp (1 : Collin P L) c a :=
  ⟨fun _ _ => one_smul _ _, fun _ _ => one_smul _ _⟩

theorem persp_pow {g : Collin P L} {c : P} {a : L} (h : IsPersp g c a) :
    ∀ k : ℕ, IsPersp (g ^ k) c a
  | 0 => by simpa using persp_one (L := L) c a
  | k + 1 => by rw [pow_succ]; exact persp_mul (persp_pow h k) h

theorem isElation_dual_iff (g : Collin P L) (c : P) (a : L) :
    IsElation (Collin.dual g) (a : Configuration.Dual L) (c : Configuration.Dual P) ↔
      IsElation g c a := by
  simp only [IsElation, isPersp_dual_iff]
  rfl

theorem isHomology_dual_iff (g : Collin P L) (c : P) (a : L) :
    IsHomology (Collin.dual g) (a : Configuration.Dual L) (c : Configuration.Dual P) ↔
      IsHomology g c a := by
  simp only [IsHomology, isPersp_dual_iff]
  rfl

theorem elation_conj {g k : Collin P L} {c : P} {a : L} (h : IsElation g c a) :
    IsElation (k * g * k⁻¹) (k • c) (k • a) :=
  ⟨persp_conj h.1, (k.smul_mem_smul c a).mpr h.2⟩

theorem homology_conj {g k : Collin P L} {c : P} {a : L} (h : IsHomology g c a) :
    IsHomology (k * g * k⁻¹) (k • c) (k • a) :=
  ⟨persp_conj h.1, fun hm => h.2 ((k.smul_mem_smul c a).mp hm)⟩

end OWHelpersBasic

section OWHelpers

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

theorem fixed_point_mem_axis_of_persp {g : Collin P L} (hg : g ≠ 1) {c : P} {a : L}
    (hp : IsPersp g c a) {p : P} (hpc : p ≠ c) (hgp : g • p = p) : p ∈ a := by
  by_contra hpa
  exact hg (persp_eq_of_map_eq hp (persp_one c a) hpa hpc (by simpa using hgp))

theorem fixed_line_mem_center_of_persp {g : Collin P L} (hg : g ≠ 1) {c : P} {a : L}
    (hp : IsPersp g c a) {l : L} (hla : l ≠ a) (hgl : g • l = l) : c ∈ l := by
  have hgd : Collin.dual g ≠ 1 := fun h =>
    hg (Collin.dual.injective (h.trans (map_one Collin.dual).symm))
  exact fixed_point_mem_axis_of_persp (P := Configuration.Dual L) (L := Configuration.Dual P)
    hgd ((isPersp_dual_iff g c a).mpr hp) hla hgl

theorem fixed_point_mem_axis_of_elation {g : Collin P L} (hg : g ≠ 1) {c : P} {a : L}
    (he : IsElation g c a) {p : P} (hgp : g • p = p) : p ∈ a := by
  by_cases hpc : p = c
  · exact hpc ▸ he.2
  · exact fixed_point_mem_axis_of_persp hg he.1 hpc hgp

theorem fixed_line_mem_center_of_elation {g : Collin P L} (hg : g ≠ 1) {c : P} {a : L}
    (he : IsElation g c a) {l : L} (hgl : g • l = l) : c ∈ l := by
  by_cases hla : l = a
  · exact hla ▸ he.2
  · exact fixed_line_mem_center_of_persp hg he.1 hla hgl

theorem order_dual [Finite P] :
    ProjectivePlane.order (Configuration.Dual L) (Configuration.Dual P) =
      ProjectivePlane.order P L := by
  have : Finite L := finite_L (P := P)
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := @ProjectivePlane.exists_config P L _ _
  let p' : Configuration.Dual P := p
  have h1 := @ProjectivePlane.pointCount_eq (Configuration.Dual L) (Configuration.Dual P) _ _ _ _ p'
  have h2 := ProjectivePlane.lineCount_eq L p
  have heq : pointCount (Configuration.Dual L) p' = lineCount L p := rfl
  rw [heq, h2] at h1
  omega

theorem card_points_on_line_ne [Fintype P] [Finite L] {l : L} {c : P} (hcl : c ∈ l) :
    Fintype.card {p : P // p ∈ l ∧ p ≠ c} = ProjectivePlane.order P L := by
  have h1 : Finset.univ.filter (fun p : P => p ∈ l ∧ p ≠ c) =
      (Finset.univ.filter (· ∈ l)).erase c := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  have hcin : c ∈ Finset.univ.filter (· ∈ l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
  have hcl_card : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
    rw [← Fintype.card_subtype, card_points_on_line l]
  rw [Fintype.card_subtype, h1, Finset.card_erase_of_mem hcin, hcl_card]
  omega

private theorem card_dvd_of_semiregular {H X : Type*} [Group H] [Finite H] [Finite X]
    [MulAction H X] (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) :
    Nat.card H ∣ Nat.card X := by
  cases nonempty_fintype H
  cases nonempty_fintype X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard_orb : ∀ x : X, Fintype.card {y : X // (⟦y⟧ : Quotient (MulAction.orbitRel H X)) = ⟦x⟧} =
      Fintype.card H := by
    intro x
    let f : H → {y : X // (⟦y⟧ : Quotient (MulAction.orbitRel H X)) = ⟦x⟧} :=
      fun h => ⟨h • x, Quotient.sound ⟨h, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro h₁ h₂ heq
        have hval : h₁ • x = h₂ • x := congr_arg Subtype.val heq
        have h1 : (h₂⁻¹ * h₁) • x = x := by rw [mul_smul, hval, inv_smul_smul]
        have h2 := hfree _ x h1
        exact (eq_of_inv_mul_eq_one h2).symm
      · rintro ⟨y, hy⟩
        obtain ⟨h, hh⟩ := Quotient.exact hy
        exact ⟨h, Subtype.ext hh⟩
    exact (Fintype.card_of_bijective hf_bij).symm
  have hpart : Fintype.card X =
      ∑ ω : Quotient (MulAction.orbitRel H X),
        Fintype.card {y : X // (⟦y⟧ : Quotient (MulAction.orbitRel H X)) = ω} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun x => ⟨⟦x⟧, ⟨x, rfl⟩⟩
        invFun := fun s => s.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨ω, ⟨y, hy⟩⟩ => by subst hy; rfl }
  have hconst : ∀ ω : Quotient (MulAction.orbitRel H X),
      Fintype.card {y : X // (⟦y⟧ : Quotient (MulAction.orbitRel H X)) = ω} = Fintype.card H := by
    intro ω
    induction ω using Quotient.ind with
    | _ x => exact hcard_orb x
  rw [hpart]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact dvd_mul_left _ _

private theorem primePow_of_sq_eq_prime_pow {p n k : ℕ} (hp : Nat.Prime p) (hn : 1 < n)
    (hsq : n ^ 2 = p ^ k) : ∃ r : ℕ, 0 < r ∧ n = p ^ r := by
  have hdvd : n ∣ p ^ k := by
    rw [← hsq, sq]
    exact dvd_mul_right n n
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨r, ?_, hr⟩
  by_contra hr0
  have hr0' : r = 0 := by omega
  rw [hr0', pow_zero] at hr
  omega

end OWHelpers

/-! ### Subsection 1: Elation Groups & Arithmetic Miracle -/

section OWElations

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

def elationAxisSubgroup (G : Subgroup (Collin P L)) (a : L) : Subgroup G where
  carrier := {g : G | g.1 = 1 ∨ ∃ c : P, IsElation g.1 c a}
  one_mem' := Or.inl rfl
  mul_mem' {g h} hg hh := by
    rcases hg with hg1 | ⟨c₁, hgc₁⟩
    · have hg_eq : g = 1 := Subtype.ext hg1
      rw [hg_eq, one_mul]
      exact hh
    · rcases hh with hh1 | ⟨c₂, hhc₂⟩
      · have hh_eq : h = 1 := Subtype.ext hh1
        rw [hh_eq, mul_one]
        exact Or.inr ⟨c₁, hgc₁⟩
      · rcases mul_elation_same_axis hgc₁ hhc₂ with h1 | ⟨c, _, hc⟩
        · exact Or.inl h1
        · exact Or.inr ⟨c, hc⟩
  inv_mem' {g} hg := by
    rcases hg with hg1 | ⟨c, hgc⟩
    · left
      change g.1⁻¹ = 1
      rw [hg1, inv_one]
    · right
      exact ⟨c, persp_inv hgc.1, hgc.2⟩

def elationCenterAxisSubgroup (G : Subgroup (Collin P L)) (c : P) (a : L) : Subgroup G where
  carrier := {g : G | g.1 = 1 ∨ IsElation g.1 c a}
  one_mem' := Or.inl rfl
  mul_mem' {g h} hg hh := by
    rcases hg with hg1 | hgc
    · have hg_eq : g = 1 := Subtype.ext hg1
      rw [hg_eq, one_mul]
      exact hh
    · rcases hh with hh1 | hhc
      · have hh_eq : h = 1 := Subtype.ext hh1
        rw [hh_eq, mul_one]
        exact Or.inr hgc
      · exact Or.inr ⟨persp_mul hgc.1 hhc.1, hgc.2⟩
  inv_mem' {g} hg := by
    rcases hg with hg1 | hgc
    · left
      change g.1⁻¹ = 1
      rw [hg1, inv_one]
    · exact Or.inr ⟨persp_inv hgc.1, hgc.2⟩

theorem card_elationAxisSubgroup_dvd [Finite P] (G : Subgroup (Collin P L)) (a : L) :
    Nat.card (elationAxisSubgroup G a) ∣ ProjectivePlane.order P L ^ 2 := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let H := elationAxisSubgroup G a
  let X := {p : P // p ∉ a}
  have hfixa : ∀ h : H, h.1.1 • a = a := fun h => by
    rcases h.2 with h1 | ⟨c, hc⟩
    · rw [h1, one_smul]
    · exact hc.1.2.fix_axis
  let instAct : MulAction H X :=
    { smul := fun h x => ⟨h.1.1 • x.1, fun hm => by
        let p : P := x.1
        have hp : h.1.1 • p ∈ h.1.1 • a := (hfixa h).symm ▸ hm
        exact x.2 ((h.1.1.smul_mem_smul p a).mp hp)⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  have hfree : ∀ (h : H) (x : X), instAct.smul h x = x → h = 1 := by
    intro h x hfix
    have hval : h.1.1 • x.1 = x.1 := congr_arg Subtype.val hfix
    apply Subtype.ext
    apply Subtype.ext
    change h.1.1 = 1
    by_contra hne
    rcases h.2 with h1 | ⟨c, hc⟩
    · exact hne h1
    · exact x.2 (fixed_point_mem_axis_of_elation hne hc hval)
  have hdvd := @card_dvd_of_semiregular H X _ _ _ instAct hfree
  rwa [Nat.card_eq_fintype_card (α := X), card_points_not_mem a] at hdvd

theorem card_elationCenterAxisSubgroup_dvd [Finite P] (G : Subgroup (Collin P L))
    {c : P} {a : L} (hca : c ∈ a) :
    Nat.card (elationCenterAxisSubgroup G c a) ∣ ProjectivePlane.order P L := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  obtain ⟨l₁, l₂, hl12, hcl1, hcl2⟩ := point_exists_two_lines (L := L) c
  obtain ⟨l, hcl, hla⟩ : ∃ l : L, c ∈ l ∧ l ≠ a :=
    if h1 : l₁ = a then ⟨l₂, hcl2, h1 ▸ hl12.symm⟩ else ⟨l₁, hcl1, h1⟩
  let H := elationCenterAxisSubgroup G c a
  let X := {p : P // p ∈ l ∧ p ≠ c}
  have hel : ∀ h : H, IsElation h.1.1 c a := fun h => by
    rcases h.2 with h1 | he
    · rw [h1]; exact ⟨persp_one c a, hca⟩
    · exact he
  let instAct : MulAction H X :=
    { smul := fun h x => ⟨h.1.1 • x.1,
        by
          let p : P := x.1
          have hgl : h.1.1 • l = l := (hel h).1.1 l hcl
          have hm : h.1.1 • p ∈ h.1.1 • l := (h.1.1.smul_mem_smul p l).mpr x.2.1
          rwa [hgl] at hm,
        fun hm => x.2.2 (h.1.1.toP.injective (hm.trans (hel h).1.1.fix_center.symm))⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  have hfree : ∀ (h : H) (x : X), instAct.smul h x = x → h = 1 := by
    intro h x hfix
    have hval : h.1.1 • x.1 = x.1 := congr_arg Subtype.val hfix
    apply Subtype.ext
    apply Subtype.ext
    change h.1.1 = 1
    by_contra hne
    have hxa : x.1 ∈ a := fixed_point_mem_axis_of_elation hne (hel h) hval
    exact x.2.2 ((eq_or_eq x.2.1 hcl hxa hca).resolve_right hla)
  have hdvd := @card_dvd_of_semiregular H X _ _ _ instAct hfree
  rwa [Nat.card_eq_fintype_card (α := X), card_points_on_line_ne hcl] at hdvd

theorem elations_comm_of_ne_center {α β : Collin P L} {c₁ c₂ : P} {a : L}
    (hα : IsElation α c₁ a) (hβ : IsElation β c₂ a) (hc12 : c₁ ≠ c₂) :
    α * β = β * α := by
  apply Collin.ext_toP
  ext p
  change α • (β • p) = β • (α • p)
  by_cases hpa : p ∈ a
  · rw [hα.1.2 p hpa, hβ.1.2 p hpa, hα.1.2 p hpa]
  · have hαp : α • p ∉ a := fun hm => by
      rw [← hα.1.2.fix_axis] at hm
      exact hpa ((α.smul_mem_smul p a).mp hm)
    have hβp : β • p ∉ a := fun hm => by
      rw [← hβ.1.2.fix_axis] at hm
      exact hpa ((β.smul_mem_smul p a).mp hm)
    have hc1p : c₁ ≠ p := fun h => hpa (h ▸ hα.2)
    have hc2p : c₂ ≠ p := fun h => hpa (h ▸ hβ.2)
    have hc1β : c₁ ≠ β • p := fun h => hβp (h ▸ hα.2)
    have hc2α : c₂ ≠ α • p := fun h => hαp (h ▸ hβ.2)
    let l₁ : L := mkLine (L := L) hc1β
    let l₂ : L := mkLine (L := L) hc2α
    let m₁ : L := mkLine (L := L) hc1p
    let m₂ : L := mkLine (L := L) hc2p
    have h1 : α • (β • p) ∈ l₁ := by
      have hfix : α • l₁ = l₁ := hα.1.1 l₁ (mkLine_ax hc1β).1
      rw [← hfix]
      exact (α.smul_mem_smul (β • p) l₁).mpr (mkLine_ax hc1β).2
    have hβm1 : β • m₁ = l₁ := by
      have hm1a : c₁ ∈ β • m₁ := hβ.1.2 c₁ hα.2 ▸ (β.smul_mem_smul c₁ m₁).mpr (mkLine_ax hc1p).1
      have hm1b : β • p ∈ β • m₁ := (β.smul_mem_smul p m₁).mpr (mkLine_ax hc1p).2
      exact (mkLine_eq_of_mem hc1β hm1a hm1b).symm
    have hαpm1 : α • p ∈ m₁ := by
      have hfix : α • m₁ = m₁ := hα.1.1 m₁ (mkLine_ax hc1p).1
      rw [← hfix]
      exact (α.smul_mem_smul p m₁).mpr (mkLine_ax hc1p).2
    have h2 : β • (α • p) ∈ l₁ := by
      rw [← hβm1]
      exact (β.smul_mem_smul (α • p) m₁).mpr hαpm1
    have h3 : β • (α • p) ∈ l₂ := by
      have hfix : β • l₂ = l₂ := hβ.1.1 l₂ (mkLine_ax hc2α).1
      rw [← hfix]
      exact (β.smul_mem_smul (α • p) l₂).mpr (mkLine_ax hc2α).2
    have hαm2 : α • m₂ = l₂ := by
      have hm2a : c₂ ∈ α • m₂ := hα.1.2 c₂ hβ.2 ▸ (α.smul_mem_smul c₂ m₂).mpr (mkLine_ax hc2p).1
      have hm2b : α • p ∈ α • m₂ := (α.smul_mem_smul p m₂).mpr (mkLine_ax hc2p).2
      exact (mkLine_eq_of_mem hc2α hm2a hm2b).symm
    have hβpm2 : β • p ∈ m₂ := by
      have hfix : β • m₂ = m₂ := hβ.1.1 m₂ (mkLine_ax hc2p).1
      rw [← hfix]
      exact (β.smul_mem_smul p m₂).mpr (mkLine_ax hc2p).2
    have h4 : α • (β • p) ∈ l₂ := by
      rw [← hαm2]
      exact (α.smul_mem_smul (β • p) m₂).mpr hβpm2
    have hl12 : l₁ ≠ l₂ := by
      intro heq
      have hc2_l1 : c₂ ∈ l₁ := by rw [heq]; exact (mkLine_ax hc2α).1
      have h1a : l₁ = a := (eq_or_eq (mkLine_ax hc1β).1 hc2_l1 hα.2 hβ.2).resolve_left hc12
      exact hβp (h1a ▸ (mkLine_ax hc1β).2)
    exact (eq_or_eq h1 h2 h4 h3).resolve_right hl12

theorem elationAxisSubgroup_comm (G : Subgroup (Collin P L)) {a : L}
    {c₁ c₂ : P} (hc12 : c₁ ≠ c₂)
    {g₁ g₂ : G} (hg1 : g₁.1 ≠ 1) (hg2 : g₂.1 ≠ 1)
    (he1 : IsElation g₁.1 c₁ a) (he2 : IsElation g₂.1 c₂ a) :
    ∀ x y : elationAxisSubgroup G a, x * y = y * x := by
  intro x y
  by_cases hx1 : x.1.1 = 1
  · apply Subtype.ext; apply Subtype.ext; change x.1.1 * y.1.1 = y.1.1 * x.1.1
    rw [hx1, one_mul, mul_one]
  · by_cases hy1 : y.1.1 = 1
    · apply Subtype.ext; apply Subtype.ext; change x.1.1 * y.1.1 = y.1.1 * x.1.1
      rw [hy1, one_mul, mul_one]
    · obtain ⟨dx, hdx⟩ := x.2.resolve_left hx1
      obtain ⟨dy, hdy⟩ := y.2.resolve_left hy1
      by_cases hdxy : dx ≠ dy
      · apply Subtype.ext; apply Subtype.ext
        exact elations_comm_of_ne_center hdx hdy hdxy
      · push Not at hdxy
        have hdy' : IsElation y.1.1 dx a := hdxy ▸ hdy
        obtain ⟨z, hz1, dz, hdz, hdz_ne⟩ :
            ∃ (z : Collin P L), z ≠ 1 ∧ ∃ dz : P, IsElation z dz a ∧ dz ≠ dx :=
          if h : c₁ = dx then ⟨g₂.1, hg2, c₂, he2, fun heq => hc12 (h.trans heq.symm)⟩
          else ⟨g₁.1, hg1, c₁, he1, h⟩
        have hyz_ne : y.1.1 * z ≠ 1 := by
          intro h1
          have hzeq : z = y.1.1⁻¹ := eq_inv_of_mul_eq_one_right h1
          have hz_dx : IsCentral z dx := hzeq ▸ (persp_inv hdy'.1).1
          exact hdz_ne (persp_center_unique hz1 hdz.1.1 hz_dx)
        obtain ⟨dw, _, hdw⟩ := (mul_elation_same_axis hdy' hdz).resolve_left hyz_ne
        have hdw_ne : dw ≠ dx := by
          intro heq
          subst heq
          have hz_eq : z = y.1.1⁻¹ * (y.1.1 * z) := by simp
          have hz_dx : IsCentral z dw := hz_eq ▸ (persp_mul (persp_inv hdy'.1) hdw.1).1
          exact hdz_ne (persp_center_unique hz1 hdz.1.1 hz_dx)
        have hcomm1 : x.1.1 * (y.1.1 * z) = (y.1.1 * z) * x.1.1 :=
          elations_comm_of_ne_center hdx hdw hdw_ne.symm
        have hcomm2 : x.1.1 * z = z * x.1.1 :=
          elations_comm_of_ne_center hdx hdz hdz_ne.symm
        apply Subtype.ext; apply Subtype.ext
        change x.1.1 * y.1.1 = y.1.1 * x.1.1
        apply mul_right_cancel (b := z)
        calc x.1.1 * y.1.1 * z = x.1.1 * (y.1.1 * z) := mul_assoc _ _ _
          _ = y.1.1 * z * x.1.1 := hcomm1
          _ = y.1.1 * (z * x.1.1) := mul_assoc _ _ _
          _ = y.1.1 * (x.1.1 * z) := by rw [← hcomm2]
          _ = y.1.1 * x.1.1 * z := (mul_assoc _ _ _).symm

theorem elation_group_prime_order [Finite P] (G : Subgroup (Collin P L)) {a : L}
    {c₁ c₂ : P} (hc12 : c₁ ≠ c₂)
    {g₁ g₂ : G} (hg1 : g₁.1 ≠ 1) (hg2 : g₂.1 ≠ 1)
    (he1 : IsElation g₁.1 c₁ a) (he2 : IsElation g₂.1 c₂ a) :
    ∃ p : ℕ, Nat.Prime p ∧
      (∀ x : elationAxisSubgroup G a, x ≠ 1 → orderOf x.1.1 = p) ∧
      IsPGroup p (elationAxisSubgroup G a) := by
  have hcomm := elationAxisSubgroup_comm G hc12 hg1 hg2 he1 he2
  let H₁ := elationCenterAxisSubgroup G c₁ a
  have hH1_nontriv : 1 < Nat.card H₁ := by
    have : Nontrivial H₁ := ⟨⟨⟨g₁, Or.inr he1⟩, 1, fun h =>
      hg1 (congr_arg (fun z : H₁ => z.1.1) h)⟩⟩
    exact Finite.one_lt_card
  let p := (Nat.card H₁).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ Nat.card H₁ := Nat.minFac_dvd _
  obtain ⟨γ, hγ_ord⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  have hγ_ne : γ.1.1 ≠ 1 := by
    intro h1
    have : γ = 1 := Subtype.ext (Subtype.ext h1)
    rw [this, orderOf_one] at hγ_ord
    have := hp.two_le
    omega
  have hγ_el : IsElation γ.1.1 c₁ a := γ.2.resolve_left hγ_ne
  have hγ_pow : γ.1.1 ^ p = 1 := by
    have hpow : γ ^ p = 1 := by rw [← hγ_ord]; exact pow_orderOf_eq_one γ
    have := congr_arg (fun z : H₁ => z.1.1) hpow
    simpa using this
  let γE : elationAxisSubgroup G a := ⟨γ.1, Or.inr ⟨c₁, hγ_el⟩⟩
  have hpow_of_ne : ∀ (u v : elationAxisSubgroup G a) (du dv : P),
      u.1.1 ≠ 1 → v.1.1 ≠ 1 → IsElation u.1.1 du a → IsElation v.1.1 dv a →
      du ≠ dv → u.1.1 ^ p = 1 → v.1.1 ^ p = 1 := by
    intro u v du dv hu1 hv1 hue hve hduv hup
    have huv_ne : u.1.1 * v.1.1 ≠ 1 := by
      intro h1
      have hveq : v.1.1 = u.1.1⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact hduv (persp_center_unique hv1 (hveq ▸ (persp_inv hue.1).1) hve.1.1)
    obtain ⟨dw, _, hdw⟩ := (mul_elation_same_axis hue hve).resolve_left huv_ne
    have hdw_ne : dw ≠ dv := by
      intro heq
      subst heq
      have hueq : u.1.1 = (u.1.1 * v.1.1) * v.1.1⁻¹ := by simp
      exact hduv (persp_center_unique hu1 hue.1.1 (hueq ▸ (persp_mul hdw.1 (persp_inv hve.1)).1))
    have hcomm_uv : Commute u.1.1 v.1.1 := congr_arg (fun z : elationAxisSubgroup G a => z.1.1) (hcomm u v)
    have heq_pow : (u.1.1 * v.1.1) ^ p = v.1.1 ^ p := by
      rw [hcomm_uv.mul_pow, hup, one_mul]
    by_contra hvp
    have hcent1 : IsCentral (v.1.1 ^ p) dw := heq_pow ▸ (persp_pow hdw.1 p).1
    have hcent2 : IsCentral (v.1.1 ^ p) dv := (persp_pow hve.1 p).1
    exact hdw_ne (persp_center_unique hvp hcent1 hcent2)
  let g₂E : elationAxisSubgroup G a := ⟨g₂, Or.inr ⟨c₂, he2⟩⟩
  have hg2_pow : g₂.1 ^ p = 1 := hpow_of_ne γE g₂E c₁ c₂ hγ_ne hg2 hγ_el he2 hc12 hγ_pow
  have hall_pow : ∀ x : elationAxisSubgroup G a, x.1.1 ^ p = 1 := by
    intro x
    by_cases hx1 : x.1.1 = 1
    · rw [hx1, one_pow]
    · obtain ⟨dx, hdx⟩ := x.2.resolve_left hx1
      by_cases hdx1 : c₁ ≠ dx
      · exact hpow_of_ne γE x c₁ dx hγ_ne hx1 hγ_el hdx hdx1 hγ_pow
      · push Not at hdx1
        subst hdx1
        exact hpow_of_ne g₂E x c₂ c₁ hg2 hx1 he2 hdx hc12.symm hg2_pow
  refine ⟨p, hp, ?_, ?_⟩
  · intro x hx
    have hx1 : x.1.1 ≠ 1 := fun h => hx (Subtype.ext (Subtype.ext h))
    exact orderOf_eq_prime (hall_pow x) hx1
  · intro x
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Subtype.ext; apply Subtype.ext
    simpa using hall_pow x

private theorem elation_const_order_eq_order_aux [Finite P]
    (G : Subgroup (Collin P L)) (a : L) (q : ℕ) (hq : 1 < q)
    (hconst : ∀ c : P, c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q) :
    q = ProjectivePlane.order P L ∧
      Nat.card (elationAxisSubgroup G a) = ProjectivePlane.order P L ^ 2 := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  cases nonempty_fintype G
  let n := ProjectivePlane.order P L
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  obtain ⟨c₀, _, _, hc₀a, _⟩ := line_exists_two_points (P := P) a
  have hqdvd : q ∣ n := by
    have := card_elationCenterAxisSubgroup_dvd G hc₀a
    rwa [show Nat.card (elationCenterAxisSubgroup G c₀ a) = q from hconst c₀ hc₀a] at this
  obtain ⟨k, hk⟩ := hqdvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  -- Partition E_G(a) \ {1} by unique center c ∈ a
  let E := elationAxisSubgroup G a
  let f : (Σ c : {c : P // c ∈ a}, {g : elationCenterAxisSubgroup G c.1 a // g ≠ 1}) →
      {g : E // g ≠ 1} := fun ⟨c, g⟩ =>
    ⟨⟨g.1.1, by
      rcases g.1.2 with h1 | he
      · exact Or.inl h1
      · exact Or.inr ⟨c.1, he⟩⟩,
     fun h => g.2 (Subtype.ext (Subtype.ext (congr_arg (fun z : E => z.1.1) h)))⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨c₁, g₁⟩ ⟨c₂, g₂⟩ heq
      have hgval : g₁.1.1 = g₂.1.1 := congr_arg (fun z : {g : E // g ≠ 1} => z.1.1) heq
      have hg1_ne : g₁.1.1.1 ≠ 1 := fun h => g₁.2 (Subtype.ext (Subtype.ext h))
      have he1 : IsElation g₁.1.1.1 c₁.1 a := g₁.1.2.resolve_left hg1_ne
      have he2 : IsElation g₁.1.1.1 c₂.1 a := hgval ▸ g₂.1.2.resolve_left (hgval ▸ hg1_ne)
      have hc_eq : c₁ = c₂ := Subtype.ext (persp_center_unique hg1_ne he1.1.1 he2.1.1)
      subst hc_eq
      congr 1
      exact Subtype.ext (Subtype.ext hgval)
    · rintro ⟨g, hg⟩
      have hg1 : g.1.1 ≠ 1 := fun h => hg (Subtype.ext (Subtype.ext h))
      obtain ⟨c, hc⟩ := g.2.resolve_left hg1
      refine ⟨⟨⟨c, hc.2⟩, ⟨⟨g.1, Or.inr hc⟩, fun h => hg1 (congr_arg (fun z => z.1.1) h)⟩⟩, ?_⟩
      exact Subtype.ext (Subtype.ext rfl)
  have hcard_ne1 : ∀ {α : Type u} [Group α] [Fintype α],
      Fintype.card {x : α // x ≠ 1} + 1 = Fintype.card α := by
    intro α _ _
    have h1 : Fintype.card {x : α // x ≠ 1} = Fintype.card α - Fintype.card {x : α // x = 1} :=
      Fintype.card_subtype_compl (fun x : α => x = 1)
    have h2 : Fintype.card {x : α // x = 1} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨1, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  have hcardE : Nat.card E = 1 + (n + 1) * (q - 1) := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Fintype.card {g : E // g ≠ 1} =
        ∑ c : {c : P // c ∈ a}, Fintype.card {g : elationCenterAxisSubgroup G c.1 a // g ≠ 1} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_of_bijective hf_bij).symm
    have hfiber : ∀ c : {c : P // c ∈ a},
        Fintype.card {g : elationCenterAxisSubgroup G c.1 a // g ≠ 1} = q - 1 := fun c => by
      have ha : Fintype.card {g : elationCenterAxisSubgroup G c.1 a // g ≠ 1} + 1 =
          Fintype.card (elationCenterAxisSubgroup G c.1 a) := by
        convert hcard_ne1 (α := ↥(elationCenterAxisSubgroup G c.1 a))
      have hb : Fintype.card (elationCenterAxisSubgroup G c.1 a) = q := by
        rw [← Nat.card_eq_fintype_card]
        exact hconst c.1 c.2
      rw [hb] at ha
      omega
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_points_on_line a] at h1
    have hE : Fintype.card {g : E // g ≠ 1} + 1 = Fintype.card E := by
      convert hcard_ne1 (α := ↥E)
    dsimp only [n]
    omega
  -- 7-line arithmetic miracle
  let d := 1 + k * (q - 1)
  have hE_eq : Nat.card E = q * d := by
    rw [hcardE, hk]
    dsimp only [d]
    zify [Nat.le_of_lt hq]
    ring
  have hdvdE : q * d ∣ n ^ 2 := hE_eq ▸ card_elationAxisSubgroup_dvd G a
  have hdvd_d : d ∣ q * k ^ 2 := by
    have h1 : q * d ∣ q * (q * k ^ 2) := by
      have : n ^ 2 = q * (q * k ^ 2) := by rw [hk]; ring
      rwa [← this]
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h1
  have hcop_dk : Nat.Coprime d k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd d k ∣ d := Nat.gcd_dvd_left d k
    have h2 : Nat.gcd d k ∣ k * (q - 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d k) (q - 1)
    have h3 : Nat.gcd d k ∣ 1 := by
      have hsub := Nat.dvd_sub h1 h2
      have : d - k * (q - 1) = 1 := by dsimp only [d]; omega
      rwa [this] at hsub
    exact Nat.eq_one_of_dvd_one h3
  have hdvd_q : d ∣ q := (hcop_dk.pow_right 2).dvd_of_dvd_mul_right hdvd_d
  have hd_le : d ≤ q := Nat.le_of_dvd (by omega) hdvd_q
  have hk_eq : k = 1 := by
    have h1 : k * (q - 1) ≤ 1 * (q - 1) := by dsimp only [d] at hd_le; omega
    have h2 : k ≤ 1 := Nat.le_of_mul_le_mul_right h1 (by omega)
    omega
  have hqn : q = n := by rw [hk, hk_eq, mul_one]
  refine ⟨hqn, ?_⟩
  rw [hE_eq]
  dsimp only [d]
  rw [hk_eq, hqn]
  zify [Nat.le_of_lt hn]
  ring

theorem elation_const_order_eq_order {P L : Type u} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P]
    (G : Subgroup (Collin P L)) (a : L) (q : ℕ) (hq : 1 < q)
    (hconst : ∀ c : P, c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q) :
    ∀ (c : P), c ∈ a → ∀ (l : L), c ∈ l → l ≠ a → ∀ p₁ p₂ : P,
      p₁ ∈ l → p₂ ∈ l → p₁ ≠ c → p₂ ≠ c →
      ∃ g ∈ G, IsElation g c a ∧ g • p₁ = p₂ := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hqn : q = ProjectivePlane.order P L :=
    (elation_const_order_eq_order_aux G a q hq hconst).1
  intro c hca l hcl hla p₁ p₂ hp₁l hp₂l hp₁c hp₂c
  let H := elationCenterAxisSubgroup G c a
  cases nonempty_fintype H
  let X := {p : P // p ∈ l ∧ p ≠ c}
  have hel : ∀ h : H, IsElation h.1.1 c a := fun h => by
    rcases h.2 with h1 | he
    · rw [h1]; exact ⟨persp_one c a, hca⟩
    · exact he
  let f : H → X := fun h =>
    ⟨h.1.1 • p₁,
     by
       have hgl : h.1.1 • l = l := (hel h).1.1 l hcl
       rw [← hgl]
       exact (h.1.1.smul_mem_smul p₁ l).mpr hp₁l,
     fun hm => hp₁c (h.1.1.toP.injective (hm.trans (hel h).1.1.fix_center.symm))⟩
  have hf_inj : Function.Injective f := by
    intro h₁ h₂ heq
    have hval : h₁.1.1 • p₁ = h₂.1.1 • p₁ := congr_arg Subtype.val heq
    have hp₁a : p₁ ∉ a := fun hm => hp₁c ((eq_or_eq hp₁l hcl hm hca).resolve_right hla)
    exact Subtype.ext (Subtype.ext (persp_eq_of_map_eq (hel h₁).1 (hel h₂).1 hp₁a hp₁c hval))
  have hcard_eq : Fintype.card H = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, show Nat.card H = q from hconst c hca, hqn,
      card_points_on_line_ne hcl]
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩).2
  obtain ⟨h, hh⟩ := hf_surj ⟨p₂, hp₂l, hp₂c⟩
  exact ⟨h.1.1, h.1.2, hel h, congr_arg Subtype.val hh⟩

theorem elation_const_order_primePow [Finite P]
    (G : Subgroup (Collin P L)) (a : L) (q : ℕ) (hq : 1 < q)
    (hconst : ∀ c : P, c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  have : Finite L := finite_L (P := P)
  have haux := elation_const_order_eq_order_aux G a q hq hconst
  obtain ⟨c₁, c₂, hc12, hc1a, hc2a⟩ := line_exists_two_points (P := P) a
  have hex : ∀ c : P, c ∈ a → ∃ g : G, g.1 ≠ 1 ∧ IsElation g.1 c a := by
    intro c hca
    have h1 : 1 < Nat.card (elationCenterAxisSubgroup G c a) := by
      rw [show Nat.card (elationCenterAxisSubgroup G c a) = q from hconst c hca]; exact hq
    have : Nontrivial (elationCenterAxisSubgroup G c a) :=
      Finite.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨g, hg⟩ := exists_ne (1 : elationCenterAxisSubgroup G c a)
    have hg1 : g.1.1 ≠ 1 := fun h => hg (Subtype.ext (Subtype.ext h))
    exact ⟨g.1, hg1, g.2.resolve_left hg1⟩
  obtain ⟨g₁, hg1, he1⟩ := hex c₁ hc1a
  obtain ⟨g₂, hg2, he2⟩ := hex c₂ hc2a
  obtain ⟨p, hp, _, hpg⟩ := elation_group_prime_order G hc12 hg1 hg2 he1 he2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  rw [haux.2] at hk
  obtain ⟨r, hr_pos, hr⟩ := primePow_of_sq_eq_prime_pow hp (ProjectivePlane.one_lt_order P L) hk
  exact ⟨p, r, hp, hr_pos, hr⟩

end OWElations

/-! ### Subsection 2: Gleason's Lemma -/

section OWGleason

theorem gleason_orbit_trans {H X : Type*} [Group H] [Finite H] [Finite X] [MulAction H X]
    {p : ℕ} (hp : Nat.Prime p)
    (hfix : ∀ x : X, ∃ h : H, orderOf h = p ∧ h • x = x ∧ ∀ y : X, h • y = y → y = x) :
    ∀ x y : X, ∃ h : H, h • x = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hfree_pow : ∀ (h : H) (x : X), orderOf h = p → (∀ y : X, h • y = y → y = x) →
      ∀ (k : Subgroup.zpowers h) (y : X), y ≠ x → k.1 • y = y → k = 1 := by
    intro h x hord huniq k y hyx hky
    by_contra hk1
    have hk_ne : k.1 ≠ 1 := fun h1 => hk1 (Subtype.ext h1)
    have hk_ord : orderOf k.1 = p := by
      have hdvd : orderOf k.1 ∣ Nat.card (Subgroup.zpowers h) := by
        rw [Subgroup.orderOf_coe (H := Subgroup.zpowers h) k]
        exact orderOf_dvd_natCard k
      rw [Nat.card_zpowers, hord] at hdvd
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hk_ne (orderOf_eq_one_iff.mp h1))
    have hsub : Subgroup.zpowers k.1 = Subgroup.zpowers h := by
      apply Subgroup.eq_of_le_of_card_ge
      · exact Subgroup.zpowers_le.mpr k.2
      · rw [Nat.card_zpowers, Nat.card_zpowers, hk_ord, hord]
    have hmem : h ∈ Subgroup.zpowers k.1 := by
      rw [hsub]
      exact Subgroup.mem_zpowers h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hhy : h • y = y := by
      rw [← hm]
      have hstab : k.1 ∈ MulAction.stabilizer H y := hky
      exact (MulAction.stabilizer H y).zpow_mem hstab m
    exact hyx (huniq y hhy)
  have horb_mod : ∀ x : X, Nat.card {y : X // y ∈ MulAction.orbit H x} % p = 1 := by
    intro x
    obtain ⟨h, hord, hfx, huniq⟩ := hfix x
    let K := Subgroup.zpowers h
    let Y := {y : X // y ∈ MulAction.orbit H x ∧ y ≠ x}
    let instAct : MulAction K Y :=
      { smul := fun k y => ⟨k.1 • y.1,
          by
            obtain ⟨g, hg⟩ := y.2.1
            dsimp only at hg
            exact ⟨k.1 * g, by change (k.1 * g) • x = k.1 • y.1; rw [mul_smul, hg]⟩,
          fun hm => y.2.2 (by
            have hkx : k.1 • x = x := by
              obtain ⟨m, hm'⟩ := Subgroup.mem_zpowers_iff.mp k.2
              rw [← hm']
              exact (MulAction.stabilizer H x).zpow_mem hfx m
            have : k.1 • y.1 = k.1 • x := hm.trans hkx.symm
            exact (MulAction.injective k.1) this)⟩
        one_smul := fun _ => Subtype.ext (one_smul _ _)
        mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
    have hfree : ∀ (k : K) (y : Y), instAct.smul k y = y → k = 1 := fun k y hky =>
      hfree_pow h x hord huniq k y.1 y.2.2 (congr_arg Subtype.val hky)
    have hdvd : p ∣ Nat.card Y := by
      have := @card_dvd_of_semiregular K Y _ _ _ instAct hfree
      rwa [Nat.card_zpowers, hord] at this
    have hcard_eq : Nat.card {y : X // y ∈ MulAction.orbit H x} = Nat.card Y + 1 := by
      cases nonempty_fintype X
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let e : {y : X // y ∈ MulAction.orbit H x} ≃ Option Y :=
        { toFun := fun y => if hy : y.1 = x then none else some ⟨y.1, y.2, hy⟩
          invFun := fun o => match o with
            | none => ⟨x, MulAction.mem_orbit_self x⟩
            | some y => ⟨y.1, y.2.1⟩
          left_inv := fun y => by
            by_cases hy : y.1 = x
            · simp [hy]; exact Subtype.ext hy.symm
            · simp [hy]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some y => simp [y.2.2] }
      rw [Fintype.card_congr e, Fintype.card_option]
    obtain ⟨m, hm⟩ := hdvd
    rw [hcard_eq, hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
  intro x y
  by_contra hnot
  have hyx : y ∉ MulAction.orbit H x := fun ⟨h, hh⟩ => hnot ⟨h, hh⟩
  have hxy : x ∉ MulAction.orbit H y := fun h => hyx ((MulAction.mem_orbit_symm).mp h)
  obtain ⟨h, hord, _, huniq⟩ := hfix x
  let K := Subgroup.zpowers h
  let O := {z : X // z ∈ MulAction.orbit H y}
  let instAct : MulAction K O :=
    { smul := fun k z => ⟨k.1 • z.1, by
        obtain ⟨g, hg⟩ := z.2
        dsimp only at hg
        exact ⟨k.1 * g, by change (k.1 * g) • y = k.1 • z.1; rw [mul_smul, hg]⟩⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  have hfree : ∀ (k : K) (z : O), instAct.smul k z = z → k = 1 := fun k z hkz =>
    hfree_pow h x hord huniq k z.1 (fun heq => hxy (heq ▸ z.2)) (congr_arg Subtype.val hkz)
  have hdvd : p ∣ Nat.card O := by
    have := @card_dvd_of_semiregular K O _ _ _ instAct hfree
    rwa [Nat.card_zpowers, hord] at this
  have hmod0 : Nat.card O % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod1 : Nat.card O % p = 1 := horb_mod y
  omega

end OWGleason

/-! ### Subsection 3: Baer's Polarity Theorem -/

section OWBaerPolarity

theorem baer_polarity_has_absolute_point {P L : Type u} [Membership P L]
    [ProjectivePlane P L] [Finite P]
    (θ : P ≃ L) (hsym : ∀ p q : P, p ∈ θ q ↔ q ∈ θ p) :
    ∃ p : P, p ∈ θ p := by
  by_contra hno
  push Not at hno
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let n := ProjectivePlane.order P L
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  let M : Matrix P P ℝ := Matrix.of fun p q => if p ∈ θ q then (1 : ℝ) else 0
  have hM : M.IsHermitian := by
    ext p q
    simp [M, Matrix.conjTranspose_apply, hsym]
  have hM_trace : M.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply]
    exact Finset.sum_eq_zero fun p _ => if_neg (hno p)
  have hM_sq : M * M = (n : ℝ) • (1 : Matrix P P ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) := by
    ext p q
    simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true]
      have hite : ∀ r : P, (if r ∈ θ p then if p ∈ θ r then (1 : ℝ) else 0 else 0) =
          if r ∈ θ p then 1 else 0 := fun r => by
        by_cases hr : r ∈ θ p
        · simp [hr, (hsym p r).mpr hr]
        · simp [hr]
      simp_rw [hite]
      have hsum : ∑ r : P, (if r ∈ θ p then (1 : ℝ) else 0) =
          (Fintype.card {r : P // r ∈ θ p} : ℝ) := by
        rw [Fintype.card_subtype, ← Finset.sum_boole]
      rw [hsum, card_points_on_line (θ p)]
      push_cast
      ring
    · simp only [hpq, ite_false, zero_add]
      have hθne : θ p ≠ θ q := fun h => hpq (θ.injective h)
      have huniq : ∀ r : P, (if r ∈ θ q then if p ∈ θ r then (1 : ℝ) else 0 else 0) =
          if r = mkPoint (P := P) hθne then 1 else 0 := by
        intro r
        by_cases hr : r = mkPoint (P := P) hθne
        · subst hr
          have h1 : mkPoint (P := P) hθne ∈ θ p := (mkPoint_ax hθne).1
          have h2 : mkPoint (P := P) hθne ∈ θ q := (mkPoint_ax hθne).2
          simp [h2, (hsym p _).mpr h1]
        · simp only [hr, ite_false]
          split_ifs with hq' hp'
          · exact False.elim (hr (mkPoint_eq_of_mem hθne ((hsym p r).mp hp') hq').symm)
          · rfl
          · rfl
      simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrow_sum : ∀ q : P, ∑ p : P, M p q = (n : ℝ) + 1 := by
    intro q
    simp only [M, Matrix.of_apply]
    have hsum : ∑ p : P, (if p ∈ θ q then (1 : ℝ) else 0) =
        (Fintype.card {p : P // p ∈ θ q} : ℝ) := by
      rw [Fintype.card_subtype, ← Finset.sum_boole]
    rw [hsum, card_points_on_line (θ q)]
    push_cast
    rfl
  have heig_dich : ∀ (w : P → ℝ) (t : ℝ), w ≠ 0 → Matrix.mulVec M w = t • w →
      ((∑ p : P, w p ≠ 0) ∧ t = (n : ℝ) + 1) ∨
      ((∑ p : P, w p = 0) ∧ (t = Real.sqrt n ∨ t = -Real.sqrt n)) := by
    intro w t hw hMw
    by_cases hsum : ∑ p : P, w p = 0
    · right
      refine ⟨hsum, ?_⟩
      have hM2w : Matrix.mulVec (M * M) w = (t ^ 2) • w := by
        rw [← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_smul, hMw, smul_smul, sq]
      have hM2w' : Matrix.mulVec (M * M) w = (n : ℝ) • w := by
        rw [hM_sq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        ext p
        simp [Matrix.mulVec, dotProduct, hsum]
      obtain ⟨p, hp⟩ : ∃ p : P, w p ≠ 0 := Function.ne_iff.mp hw
      have hpt : t ^ 2 * w p = (n : ℝ) * w p := by
        have := congr_fun (hM2w.symm.trans hM2w') p
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hsq : t ^ 2 = (Real.sqrt n) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        exact mul_right_cancel₀ hp hpt
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · left
      refine ⟨hsum, ?_⟩
      have h1 : ∑ p : P, Matrix.mulVec M w p = t * ∑ p : P, w p := by
        rw [hMw]
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have h2 : ∑ p : P, Matrix.mulVec M w p = ((n : ℝ) + 1) * ∑ q : P, w q := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        have : ∀ q : P, ∑ p : P, M p q * w q = ((n : ℝ) + 1) * w q := fun q => by
          rw [← Finset.sum_mul, hrow_sum q]
        simp_rw [this, ← Finset.mul_sum]
      exact mul_right_cancel₀ hsum (h1.symm.trans h2)
  let μ := hM.eigenvalues
  let b := hM.eigenvectorBasis
  have hμ_cases : ∀ i : P, μ i = (n : ℝ) + 1 ∨ μ i = Real.sqrt n ∨ μ i = -Real.sqrt n := by
    intro i
    have hne : (⇑(b i) : P → ℝ) ≠ 0 := by
      intro h0
      have hb0 : b i = 0 := WithLp.ofLp_injective 2 h0
      exact b.orthonormal.ne_zero i hb0
    rcases heig_dich ⇑(b i) (μ i) hne (hM.mulVec_eigenvectorBasis i) with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- Exactly one index has eigenvalue n + 1
  have hex_top : ∃ i : P, μ i = (n : ℝ) + 1 := by
    by_contra hnone
    push Not at hnone
    let ones : EuclideanSpace ℝ P := WithLp.toLp 2 (fun _ : P => (1 : ℝ))
    have hrepr0 : ∀ i : P, b.repr ones i = 0 := by
      intro i
      have hne : (⇑(b i) : P → ℝ) ≠ 0 := fun h0 =>
        b.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
      have hsum0 : ∑ p : P, (b i : P → ℝ) p = 0 := by
        rcases heig_dich ⇑(b i) (μ i) hne (hM.mulVec_eigenvectorBasis i) with ⟨_, h⟩ | ⟨h, _⟩
        · exact False.elim (hnone i h)
        · exact h
      rw [b.repr_apply_apply ones i, EuclideanSpace.inner_eq_star_dotProduct]
      simp [ones, dotProduct, hsum0]
    have hones0 : ones = 0 := b.repr.injective (by ext i; simp [hrepr0 i])
    obtain ⟨p₀, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := @ProjectivePlane.exists_config P L _ _
    have h10 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp hones0) p₀
    norm_num at h10
  have huniq_top : ∀ i j : P, μ i = (n : ℝ) + 1 → μ j = (n : ℝ) + 1 → i = j := by
    intro i j hi hj
    by_contra hij
    let s₁ : ℝ := ∑ p : P, (b i : P → ℝ) p
    let s₂ : ℝ := ∑ p : P, (b j : P → ℝ) p
    have hs₂_ne : s₂ ≠ 0 := by
      intro hs₂0
      have hne : (⇑(b j) : P → ℝ) ≠ 0 := fun h0 =>
        b.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h0)
      rcases heig_dich ⇑(b j) (μ j) hne (hM.mulVec_eigenvectorBasis j) with ⟨hne', _⟩ | ⟨_, hsq⟩
      · exact hne' hs₂0
      · have h1 : ((n : ℝ) + 1) ^ 2 = (n : ℝ) := by
          rcases hsq with h | h
          · rw [← hj, h, Real.sq_sqrt (Nat.cast_nonneg n)]
          · rw [← hj, h, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
    let wE : EuclideanSpace ℝ P := s₂ • b i - s₁ • b j
    let w : P → ℝ := ⇑wE
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hwE0 : wE = 0 := WithLp.ofLp_injective 2 hw0
      have hinn : inner ℝ (b i) wE = s₂ := by
        simp [wE, inner_sub_right, inner_smul_right,
          b.orthonormal.1 i, b.orthonormal.2 hij]
      rw [hwE0, inner_zero_right] at hinn
      exact hs₂_ne hinn.symm
    have hw_sum : ∑ p : P, w p = 0 := by
      have : ∀ p : P, w p = s₂ * (b i : P → ℝ) p - s₁ * (b j : P → ℝ) p := fun _ => rfl
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [s₁, s₂]
      ring
    have hMw : Matrix.mulVec M w = ((n : ℝ) + 1) • w := by
      have hw_eq : w = s₂ • (⇑(b i) : P → ℝ) - s₁ • (⇑(b j) : P → ℝ) := rfl
      rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hM.mulVec_eigenvectorBasis i, hM.mulVec_eigenvectorBasis j]
      dsimp only [μ, b] at hi hj ⊢
      rw [hi, hj]
      ext p
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rcases heig_dich w ((n : ℝ) + 1) hw_ne hMw with ⟨hne', _⟩ | ⟨_, hsq⟩
    · exact hne' hw_sum
    · have h1 : ((n : ℝ) + 1) ^ 2 = (n : ℝ) := by
        rcases hsq with h | h
        · rw [h, Real.sq_sqrt (Nat.cast_nonneg n)]
        · rw [h, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  -- Sum the eigenvalues = trace = 0
  have hsum_eig : ∑ i : P, μ i = 0 := by
    have h := hM.trace_eq_sum_eigenvalues
    rw [hM_trace] at h
    exact h.symm
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have htop_ne_pos : (n : ℝ) + 1 ≠ Real.sqrt n := by
    intro h
    have hsq : ((n : ℝ) + 1) ^ 2 = (n : ℝ) := by
      rw [h, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have htop_ne_neg : (n : ℝ) + 1 ≠ -Real.sqrt n := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpos_ne_neg : Real.sqrt n ≠ -Real.sqrt n := by linarith
  let S₀ := Finset.univ.filter fun i : P => μ i = (n : ℝ) + 1
  let S₁ := Finset.univ.filter fun i : P => μ i = Real.sqrt n
  let S₂ := Finset.univ.filter fun i : P => μ i = -Real.sqrt n
  have hS0_card : S₀.card = 1 := by
    obtain ⟨i₀, hi₀⟩ := hex_top
    have : S₀ = {i₀} := by
      ext i
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => huniq_top i i₀ hi hi₀, fun h => h ▸ hi₀⟩
    rw [this, Finset.card_singleton]
  have hunion : (Finset.univ : Finset P) = S₀ ∪ (S₁ ∪ S₂) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, S₀, S₁, S₂, Finset.mem_filter, true_and,
      true_iff]
    exact hμ_cases i
  have hd0 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi12
    simp only [S₀, S₁, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi0 hi12
    rcases hi12 with h1 | h2
    · exact htop_ne_pos (hi0.symm.trans h1)
    · exact htop_ne_neg (hi0.symm.trans h2)
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hpos_ne_neg (hi1.symm.trans hi2)
  have hsum_split : ∑ i : P, μ i =
      (n : ℝ) + 1 + ((S₁.card : ℤ) - (S₂.card : ℤ) : ℝ) * Real.sqrt n := by
    rw [hunion, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ i ∈ S₀, μ i = (n : ℝ) + 1 := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
        hS0_card, one_smul]
    have hs1 : ∑ i ∈ S₁, μ i = (S₁.card : ℝ) * Real.sqrt n := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
        nsmul_eq_mul]
    have hs2 : ∑ i ∈ S₂, μ i = -(S₂.card : ℝ) * Real.sqrt n := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hs0, hs1, hs2]
    push_cast
    ring
  rw [hsum_eig] at hsum_split
  let k : ℤ := (S₁.card : ℤ) - (S₂.card : ℤ)
  have hreal_sq : ((n + 1 : ℕ) : ℝ) ^ 2 = ((k.natAbs ^ 2 * n : ℕ) : ℝ) := by
    have hk_eq : (n : ℝ) + 1 = -(k : ℝ) * Real.sqrt n := by
      dsimp only [k]
      push_cast at hsum_split ⊢
      linarith
    have hk2 : ((k.natAbs : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
      have h : ((k.natAbs : ℤ) ^ 2) = k ^ 2 := Int.natAbs_sq k
      have h' := congr_arg (Int.cast (R := ℝ)) h
      simp only [Int.cast_pow, Int.cast_natCast] at h'
      exact h'
    push_cast
    rw [hk_eq, mul_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n), hk2]
  have hnat_sq : (n + 1) ^ 2 = k.natAbs ^ 2 * n := by exact_mod_cast hreal_sq
  have hdvd1 : n ∣ 1 := by
    have h1 : n ∣ (n + 1) ^ 2 := ⟨k.natAbs ^ 2, by linarith⟩
    have h2 : n ∣ n * (n + 2) := dvd_mul_right n (n + 2)
    have hsub := Nat.dvd_sub h1 h2
    have heq : (n + 1) ^ 2 - n * (n + 2) = 1 := by
      have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
      omega
    rwa [heq] at hsub
  have := Nat.le_of_dvd Nat.zero_lt_one hdvd1
  omega

end OWBaerPolarity

/-! ### Subsection 4: Ostrom Lemma 4, Lemma 4 Dual, and Lemma 6 -/

section OWOstrom

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

private theorem exists_point_on_line_ne_two (l : L) (u v : P) :
    ∃ x : P, x ∈ l ∧ x ≠ u ∧ x ≠ v := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := line_exists_three_points (P := P) l
  by_cases h1 : a ≠ u ∧ a ≠ v
  · exact ⟨a, ha, h1.1, h1.2⟩
  · by_cases h2 : b ≠ u ∧ b ≠ v
    · exact ⟨b, hb, h2.1, h2.2⟩
    · refine ⟨c, hc, ?_, ?_⟩
      · intro hcu
        rcases not_and_or.mp h1 with h1a | h1b
        · exact hac ((not_not.mp h1a).trans hcu.symm)
        · rcases not_and_or.mp h2 with h2a | h2b
          · exact hbc ((not_not.mp h2a).trans hcu.symm)
          · exact hab ((not_not.mp h1b).trans (not_not.mp h2b).symm)
      · intro hcv
        rcases not_and_or.mp h1 with h1a | h1b
        · rcases not_and_or.mp h2 with h2a | h2b
          · exact hab ((not_not.mp h1a).trans (not_not.mp h2a).symm)
          · exact hbc ((not_not.mp h2b).trans hcv.symm)
        · exact hac ((not_not.mp h1b).trans hcv.symm)

theorem ostrom_lemma4 {ρ σ : Collin P L}
    (hρ1 : ρ ≠ 1) (hρ2 : ρ * ρ = 1) (hσ1 : σ ≠ 1) (hσ2 : σ * σ = 1)
    {c₁ c₂ : P} {a : L} (hc12 : c₁ ≠ c₂)
    (hρ : IsHomology ρ c₁ a) (hσ : IsHomology σ c₂ a) :
    ρ * σ ≠ 1 ∧
      IsElation (ρ * σ)
        (mkPoint (P := P) (show mkLine (L := L) hc12 ≠ a from
          fun h => hρ.2 (h ▸ (mkLine_ax hc12).1))) a := by
  have hρinv : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_right hρ2
  have hσinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ2
  have hρσ_ne : ρ * σ ≠ 1 := by
    intro h1
    have hσeq : σ = ρ := by
      have := eq_inv_of_mul_eq_one_right h1
      rwa [hρinv] at this
    exact hc12 (persp_center_unique hρ1 hρ.1.1 (hσeq ▸ hσ.1.1))
  have hax : IsAxial (ρ * σ) a := fun p hp => by
    simp [mul_smul, hσ.1.2 p hp, hρ.1.2 p hp]
  obtain ⟨d', hd'⟩ := exists_center_of_axial hax
  have hρσ_inv : (ρ * σ)⁻¹ = σ * ρ := by rw [mul_inv_rev, hρinv, hσinv]
  have hconj_ρ : ρ * (ρ * σ) * ρ⁻¹ = (ρ * σ)⁻¹ := by
    rw [hρσ_inv, hρinv, ← mul_assoc, hρ2, one_mul]
  have hconj_σ : σ * (ρ * σ) * σ⁻¹ = (ρ * σ)⁻¹ := by
    rw [hρσ_inv, hσinv, mul_assoc, mul_assoc, hσ2, mul_one]
  have hinv_ne : (ρ * σ)⁻¹ ≠ 1 := inv_ne_one.mpr hρσ_ne
  have hρd' : ρ • d' = d' := by
    have hc1 : IsCentral (ρ * σ)⁻¹ (ρ • d') := hconj_ρ ▸ (persp_conj (k := ρ) ⟨hd', hax⟩).1
    have hc2 : IsCentral (ρ * σ)⁻¹ d' := (persp_inv ⟨hd', hax⟩).1
    exact persp_center_unique hinv_ne hc1 hc2
  have hσd' : σ • d' = d' := by
    have hc1 : IsCentral (ρ * σ)⁻¹ (σ • d') := hconj_σ ▸ (persp_conj (k := σ) ⟨hd', hax⟩).1
    have hc2 : IsCentral (ρ * σ)⁻¹ d' := (persp_inv ⟨hd', hax⟩).1
    exact persp_center_unique hinv_ne hc1 hc2
  have hd'a : d' ∈ a := by
    by_contra hd'a'
    have h1 : d' = c₁ := by
      by_contra hne
      exact hd'a' (fixed_point_mem_axis_of_persp hρ1 hρ.1 hne hρd')
    have h2 : d' = c₂ := by
      by_contra hne
      exact hd'a' (fixed_point_mem_axis_of_persp hσ1 hσ.1 hne hσd')
    exact hc12 (h1.symm.trans h2)
  have hl : mkLine (L := L) hc12 ≠ a := fun h => hρ.2 (h ▸ (mkLine_ax hc12).1)
  have hfix_m : (ρ * σ) • mkLine (L := L) hc12 = mkLine (L := L) hc12 := by
    rw [mul_smul, hσ.1.1 _ (mkLine_ax hc12).2, hρ.1.1 _ (mkLine_ax hc12).1]
  have hd'm : d' ∈ mkLine (L := L) hc12 :=
    fixed_line_mem_center_of_persp hρσ_ne ⟨hd', hax⟩ hl hfix_m
  have hd'_eq : d' = mkPoint (P := P) hl := (mkPoint_eq_of_mem hl hd'm hd'a).symm
  refine ⟨hρσ_ne, ?_⟩
  rw [← hd'_eq]
  exact ⟨⟨hd', hax⟩, hd'a⟩

theorem ostrom_lemma4_dual {ρ σ : Collin P L}
    (hρ1 : ρ ≠ 1) (hρ2 : ρ * ρ = 1) (hσ1 : σ ≠ 1) (hσ2 : σ * σ = 1)
    {c : P} {a₁ a₂ : L} (ha12 : a₁ ≠ a₂)
    (hρ : IsHomology ρ c a₁) (hσ : IsHomology σ c a₂) :
    ρ * σ ≠ 1 ∧
      IsElation (ρ * σ) c
        (mkLine (L := L) (show c ≠ mkPoint (P := P) ha12 from
          fun h => hρ.2 (h ▸ (mkPoint_ax ha12).1))) := by
  have hρ1d : Collin.dual ρ ≠ 1 := fun h =>
    hρ1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm))
  have hσ1d : Collin.dual σ ≠ 1 := fun h =>
    hσ1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm))
  have hρ2d : Collin.dual ρ * Collin.dual ρ = 1 := by
    rw [← map_mul, hρ2, map_one]
  have hσ2d : Collin.dual σ * Collin.dual σ = 1 := by
    rw [← map_mul, hσ2, map_one]
  have hres := ostrom_lemma4 (P := Configuration.Dual L) (L := Configuration.Dual P)
    hρ1d hρ2d hσ1d hσ2d ha12
    ((isHomology_dual_iff ρ c a₁).mpr hρ) ((isHomology_dual_iff σ c a₂).mpr hσ)
  have hne : ρ * σ ≠ 1 := fun h => hres.1 (by rw [← map_mul, h, map_one])
  have hel : IsElation (ρ * σ) c
      (mkLine (L := L) (show mkPoint (P := P) ha12 ≠ c from
        fun h => hρ.2 (h ▸ (mkPoint_ax ha12).1))) := by
    have h2 := hres.2
    rw [← map_mul] at h2
    exact (isElation_dual_iff (ρ * σ) c _).mp h2
  refine ⟨hne, ?_⟩
  have hsymm : mkLine (L := L) (show c ≠ mkPoint (P := P) ha12 from
      fun h => hρ.2 (h ▸ (mkPoint_ax ha12).1)) =
      mkLine (L := L) (show mkPoint (P := P) ha12 ≠ c from
        fun h => hρ.2 (h ▸ (mkPoint_ax ha12).1)) :=
    mkLine_symm (show mkPoint (P := P) ha12 ≠ c from fun h => hρ.2 (h ▸ (mkPoint_ax ha12).1))
  rwa [hsymm]

theorem ostrom_lemma6 [Finite P] {ρ σ : Collin P L}
    (hρ1 : ρ ≠ 1) (hρ2 : ρ * ρ = 1) (hσ1 : σ ≠ 1) (hσ2 : σ * σ = 1)
    {c₁ c₂ : P} {a₁ a₂ : L}
    (hρ : IsHomology ρ c₁ a₁) (hσ : IsHomology σ c₂ a₂)
    (h12 : c₁ ∈ a₂) (h21 : c₂ ∈ a₁) :
    ρ * σ ≠ 1 ∧ (ρ * σ) * (ρ * σ) = 1 ∧
      IsHomology (ρ * σ)
        (mkPoint (P := P) (show a₁ ≠ a₂ from fun h => hρ.2 (h ▸ h12)))
        (mkLine (L := L) (show c₁ ≠ c₂ from fun h => hρ.2 (h ▸ h21))) := by
  have hc12 : c₁ ≠ c₂ := fun h => hρ.2 (h ▸ h21)
  have ha12 : a₁ ≠ a₂ := fun h => hρ.2 (h ▸ h12)
  let r : P := mkPoint (P := P) ha12
  let l : L := mkLine (L := L) hc12
  have hra1 : r ∈ a₁ := (mkPoint_ax ha12).1
  have hra2 : r ∈ a₂ := (mkPoint_ax ha12).2
  have hrc1 : r ≠ c₁ := fun h => hρ.2 (h ▸ hra1)
  have hrc2 : r ≠ c₂ := fun h => hσ.2 (h ▸ hra2)
  have hrl : r ∉ l := by
    intro hm
    have hla1 : l = a₁ := (eq_or_eq hm (mkLine_ax hc12).2 hra1 h21).resolve_left hrc2
    exact hρ.2 (hla1 ▸ (mkLine_ax hc12).1)
  let τ := ρ * σ
  have hσa1 : σ • a₁ = a₁ := hσ.1.1 a₁ h21
  have hρa2 : ρ • a₂ = a₂ := hρ.1.1 a₂ h12
  have hτ_on_a1 : ∀ x : P, x ∈ a₁ → τ • x = σ • x := fun x hx => by
    have hσx : σ • x ∈ a₁ := hσa1 ▸ (σ.smul_mem_smul x a₁).mpr hx
    simp only [τ, mul_smul, hρ.1.2 _ hσx]
  have hτ_on_a2 : ∀ y : P, y ∈ a₂ → τ • y = ρ • y := fun y hy => by
    simp only [τ, mul_smul, hσ.1.2 y hy]
  have hτa1 : τ • a₁ = a₁ := by simp [τ, mul_smul, hσa1, hρ.1.2.fix_axis]
  have hτc1 : τ • c₁ = c₁ := by simp [τ, mul_smul, hσ.1.2 c₁ h12, hρ.1.1.fix_center]
  have hτc2 : τ • c₂ = c₂ := by simp [τ, mul_smul, hσ.1.1.fix_center, hρ.1.2 c₂ h21]
  have hτr : τ • r = r := by simp [τ, mul_smul, hσ.1.2 r hra2, hρ.1.2 r hra1]
  have hτ2 : τ * τ = 1 := by
    have hax1 : IsAxial (τ * τ) a₁ := fun x hx => by
      have hσx : σ • x ∈ a₁ := hσa1 ▸ (σ.smul_mem_smul x a₁).mpr hx
      rw [mul_smul, hτ_on_a1 x hx, hτ_on_a1 _ hσx, ← mul_smul, hσ2, one_smul]
    have hax2 : IsAxial (τ * τ) a₂ := fun y hy => by
      have hρy : ρ • y ∈ a₂ := hρa2 ▸ (ρ.smul_mem_smul y a₂).mpr hy
      rw [mul_smul, hτ_on_a2 y hy, hτ_on_a2 _ hρy, ← mul_smul, hρ2, one_smul]
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hu1, hu2, hu3⟩ := line_exists_three_points (P := P) a₂
    obtain ⟨p, q, hpq, hpa2, hqa2, hpr, hqr⟩ :
        ∃ p q : P, p ≠ q ∧ p ∈ a₂ ∧ q ∈ a₂ ∧ p ≠ r ∧ q ≠ r := by
      by_cases h1 : u₁ = r
      · exact ⟨u₂, u₃, hu23, hu2, hu3, fun h => hu12 (h1.trans h.symm),
          fun h => hu13 (h1.trans h.symm)⟩
      · by_cases h2 : u₂ = r
        · exact ⟨u₁, u₃, hu13, hu1, hu3, h1, fun h => hu23 (h2.trans h.symm)⟩
        · exact ⟨u₁, u₂, hu12, hu1, hu2, h1, h2⟩
    have hpa1 : p ∉ a₁ := fun hm => hpr ((eq_or_eq hm hra1 hpa2 hra2).resolve_right ha12)
    have hqa1 : q ∉ a₁ := fun hm => hqr ((eq_or_eq hm hra1 hqa2 hra2).resolve_right ha12)
    exact eq_one_of_axial_and_fix_two_off hax1 hpa1 hqa1 hpq (hax2 p hpa2) (hax2 q hqa2)
  have hnot_ax1 : ¬ IsAxial τ a₁ := by
    intro hax
    obtain ⟨x, hxa1, hxc2, hxr⟩ := exists_point_on_line_ne_two a₁ c₂ r
    have hxa2 : x ∉ a₂ := fun hm => hxr ((eq_or_eq hxa1 hra1 hm hra2).resolve_right ha12)
    have hσx : σ • x = x := (hτ_on_a1 x hxa1).symm.trans (hax x hxa1)
    exact hxa2 (fixed_point_mem_axis_of_persp hσ1 hσ.1 hxc2 hσx)
  have hnot_ax2 : ¬ IsAxial τ a₂ := by
    intro hax
    obtain ⟨y, hya2, hyc1, hyr⟩ := exists_point_on_line_ne_two a₂ c₁ r
    have hya1 : y ∉ a₁ := fun hm => hyr ((eq_or_eq hm hra1 hya2 hra2).resolve_right ha12)
    have hρy : ρ • y = y := (hτ_on_a2 y hya2).symm.trans (hax y hya2)
    exact hya1 (fixed_point_mem_axis_of_persp hρ1 hρ.1 hyc1 hρy)
  have hτ1 : τ ≠ 1 := fun h1 => hnot_ax1 (h1 ▸ (persp_one r a₁).2)
  have hfix_a1 : ∀ x : P, x ∈ a₁ → τ • x = x → x = c₂ ∨ x = r := by
    intro x hxa1 hτx
    by_cases hxc2 : x = c₂
    · exact Or.inl hxc2
    · right
      have hσx : σ • x = x := (hτ_on_a1 x hxa1).symm.trans hτx
      have hxa2 : x ∈ a₂ := fixed_point_mem_axis_of_persp hσ1 hσ.1 hxc2 hσx
      exact (eq_or_eq hxa1 hra1 hxa2 hra2).resolve_right ha12
  have hcard_a1 : Nat.card {p : P // p ∈ a₁ ∧ τ • p = p} = 2 := by
    let e : {p : P // p ∈ a₁ ∧ τ • p = p} ≃ Bool :=
      { toFun := fun p => if p.1 = c₂ then true else false
        invFun := fun b => if b then ⟨c₂, h21, hτc2⟩ else ⟨r, hra1, hτr⟩
        left_inv := fun p => by
          by_cases h : p.1 = c₂
          · simp [h]; exact Subtype.ext h.symm
          · simp only [h, ite_false, Bool.false_eq_true]
            have hrp : p.1 = r := (hfix_a1 p.1 p.2.1 p.2.2).resolve_left h
            exact Subtype.ext hrp.symm
        right_inv := fun b => by
          cases b with
          | true => simp
          | false => simp [hrc2] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hpersp : ∃ c a, IsPersp τ c a := by
    rcases baer_or_persp hτ1 hτ2 with hp | ⟨m, _, _, hm_gt, _, _, hfix_line⟩
    · exact hp
    · have hm2 : m + 1 = 2 := (hfix_line a₁ hτa1).symm.trans hcard_a1
      omega
  obtain ⟨c, a, hτp⟩ := hpersp
  have hmem_or : ∀ p : P, τ • p = p → p = c ∨ p ∈ a := fun p htp =>
    if h : p = c then Or.inl h else Or.inr (fixed_point_mem_axis_of_persp hτ1 hτp h htp)
  have hc_ne_c1 : c ≠ c₁ := by
    intro h
    have hc2a : c₂ ∈ a := (hmem_or c₂ hτc2).resolve_left (h ▸ hc12.symm)
    have hra : r ∈ a := (hmem_or r hτr).resolve_left (h ▸ hrc1)
    have ha_eq : a = a₁ := (eq_or_eq hra hc2a hra1 h21).resolve_left hrc2
    exact hnot_ax1 (ha_eq ▸ hτp.2)
  have hc_ne_c2 : c ≠ c₂ := by
    intro h
    have hc1a : c₁ ∈ a := (hmem_or c₁ hτc1).resolve_left (h ▸ hc12)
    have hra : r ∈ a := (hmem_or r hτr).resolve_left (h ▸ hrc2)
    have ha_eq : a = a₂ := (eq_or_eq hra hc1a hra2 h12).resolve_left hrc1
    exact hnot_ax2 (ha_eq ▸ hτp.2)
  have hc1a : c₁ ∈ a := (hmem_or c₁ hτc1).resolve_left hc_ne_c1.symm
  have hc2a : c₂ ∈ a := (hmem_or c₂ hτc2).resolve_left hc_ne_c2.symm
  have ha_eq : a = l := (mkLine_eq_of_mem hc12 hc1a hc2a).symm
  have hc_eq : c = r := ((hmem_or r hτr).resolve_right (ha_eq ▸ hrl)).symm
  subst hc_eq
  subst ha_eq
  exact ⟨hτ1, hτ2, hτp, hrl⟩

end OWOstrom

/-! ### Subsection 5: Wagner Theorem 1 -/

section OWWagner1

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

private theorem wagner_thm1_ineq [Fintype P] [Fintype L]
    (G : Subgroup (Collin P L))
    (hP : ∀ c : P, ∃ g ∈ G, ∃ a : L, g ≠ 1 ∧ IsElation g c a)
    {c : P} {a : L} (hca : c ∈ a)
    (hno : ∀ g ∈ G, g ≠ 1 → ¬ IsElation g c a) :
    Fintype.card {d : P // ∃ g ∈ G, g ≠ 1 ∧ IsElation g d a} <
      Fintype.card {m : L // ∃ g ∈ G, g ≠ 1 ∧ IsElation g c m} := by
  let S := {d : P // ∃ g ∈ G, g ≠ 1 ∧ IsElation g d a}
  let T := {m : L // ∃ g ∈ G, g ≠ 1 ∧ IsElation g c m}
  obtain ⟨ρ₁, hρ₁G, m₁, hρ₁1, hρ₁el⟩ := hP c
  have hm₁a : m₁ ≠ a := fun h => hno ρ₁ hρ₁G hρ₁1 (h ▸ hρ₁el)
  have hT_pos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨⟨m₁, ρ₁, hρ₁G, hρ₁1, hρ₁el⟩⟩
  let lam : S → Collin P L := fun d => Classical.choose d.2
  have hlam : ∀ d : S, lam d ∈ G ∧ lam d ≠ 1 ∧ IsElation (lam d) d.1 a :=
    fun d => Classical.choose_spec d.2
  have hd_ne_c : ∀ d : S, d.1 ≠ c := fun d h =>
    hno (lam d) (hlam d).1 (hlam d).2.1 (h ▸ (hlam d).2.2)
  have hd_not_m1 : ∀ d : S, d.1 ∉ m₁ := fun d hm =>
    hd_ne_c d ((eq_or_eq (hlam d).2.2.2 hca hm hρ₁el.2).resolve_right hm₁a.symm)
  let f : S → {m : T // m.1 ≠ m₁} := fun d =>
    let k := lam d
    have hk := hlam d
    ⟨⟨k • m₁, k * ρ₁ * k⁻¹, G.mul_mem (G.mul_mem hk.1 hρ₁G) (G.inv_mem hk.1),
      fun h1 => hρ₁1 (by
        have h2 : k * ρ₁ = k := eq_of_mul_inv_eq_one h1
        exact mul_left_cancel (h2.trans (mul_one k).symm)),
      by
        have hkc : k • c = c := hk.2.2.1.2 c hca
        simpa [hkc] using elation_conj (k := k) hρ₁el⟩,
     fun hfix => hd_not_m1 d (fixed_line_mem_center_of_persp hk.2.1 hk.2.2.1 hm₁a hfix)⟩
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ heq
    have hm_eq : lam d₁ • m₁ = lam d₂ • m₁ := congr_arg (fun z : {m : T // m.1 ≠ m₁} => z.1.1) heq
    let g := (lam d₂)⁻¹ * lam d₁
    have hgG : g ∈ G := G.mul_mem (G.inv_mem (hlam d₂).1) (hlam d₁).1
    have hgm1 : g • m₁ = m₁ := by
      simp only [g, mul_smul, hm_eq, inv_smul_smul]
    have hg1 : g = 1 := by
      by_contra hne
      have hel2 : IsElation (lam d₂)⁻¹ d₂.1 a := ⟨persp_inv (hlam d₂).2.2.1, (hlam d₂).2.2.2⟩
      obtain ⟨e, hea, hgel⟩ := (mul_elation_same_axis hel2 (hlam d₁).2.2).resolve_left hne
      have hem1 : e ∈ m₁ := fixed_line_mem_center_of_persp hne hgel.1 hm₁a hgm1
      have hec : e = c := (eq_or_eq hea hca hem1 hρ₁el.2).resolve_right hm₁a.symm
      exact hno g hgG hne (hec ▸ hgel)
    have hlam_eq : lam d₁ = lam d₂ := (eq_of_inv_mul_eq_one hg1).symm
    exact Subtype.ext (persp_center_unique (hlam d₁).2.1 (hlam d₁).2.2.1.1
      (hlam_eq ▸ (hlam d₂).2.2.1.1))
  have hle : Fintype.card S ≤ Fintype.card {m : T // m.1 ≠ m₁} :=
    Fintype.card_le_of_injective f hf_inj
  have hsub : Fintype.card {m : T // m.1 ≠ m₁} + 1 = Fintype.card T := by
    have h1 : Fintype.card {m : T // m.1 ≠ m₁} =
        Fintype.card T - Fintype.card {m : T // m.1 = m₁} :=
      Fintype.card_subtype_compl (fun m : T => m.1 = m₁)
    have h2 : Fintype.card {m : T // m.1 = m₁} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨⟨m₁, ρ₁, hρ₁G, hρ₁1, hρ₁el⟩, rfl⟩, fun ⟨_, hm⟩ => Subtype.ext (Subtype.ext hm)⟩
    omega
  change Fintype.card S < Fintype.card T
  omega

theorem wagner_thm1 [Finite P] (G : Subgroup (Collin P L))
    (hP : ∀ c : P, ∃ g ∈ G, ∃ a : L, g ≠ 1 ∧ IsElation g c a)
    (hL : ∀ a : L, ∃ g ∈ G, ∃ c : P, g ≠ 1 ∧ IsElation g c a) :
    ∀ (c : P) (a : L), c ∈ a → ∃ g ∈ G, g ≠ 1 ∧ IsElation g c a := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  intro c a hca
  by_contra hno
  push Not at hno
  have h1 := wagner_thm1_ineq G hP hca hno
  let Gd := G.map Collin.dual.toMonoidHom
  have hPd : ∀ a' : Configuration.Dual L,
      ∃ g ∈ Gd, ∃ c' : Configuration.Dual P, g ≠ 1 ∧ IsElation g a' c' := by
    intro a'
    obtain ⟨g, hgG, c', hg1, hgel⟩ := hL a'
    refine ⟨Collin.dual g, ⟨g, hgG, rfl⟩, c', ?_, (isElation_dual_iff g c' a').mpr hgel⟩
    exact fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm))
  have hnod : ∀ g ∈ Gd, g ≠ 1 → ¬ IsElation g (a : Configuration.Dual L) (c : Configuration.Dual P) := by
    rintro _ ⟨g, hgG, rfl⟩ hg1 hgel
    have hg1' : g ≠ 1 := fun h => hg1 (by rw [h, map_one])
    exact hno g hgG hg1' ((isElation_dual_iff g c a).mp hgel)
  have h2 := wagner_thm1_ineq (P := Configuration.Dual L) (L := Configuration.Dual P)
    Gd hPd (c := (a : Configuration.Dual L)) (a := (c : Configuration.Dual P)) hca hnod
  have eS : {d : P // ∃ g ∈ G, g ≠ 1 ∧ IsElation g d a} ≃
      {d : Configuration.Dual P // ∃ g ∈ Gd, g ≠ 1 ∧ IsElation g (a : Configuration.Dual L) d} :=
    { toFun := fun d => ⟨d.1, by
        obtain ⟨g, hgG, hg1, hgel⟩ := d.2
        exact ⟨Collin.dual g, ⟨g, hgG, rfl⟩,
          fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)),
          (isElation_dual_iff g d.1 a).mpr hgel⟩⟩
      invFun := fun d => ⟨d.1, by
        obtain ⟨_, ⟨g, hgG, rfl⟩, hg1, hgel⟩ := d.2
        exact ⟨g, hgG, fun h => hg1 (by rw [h, map_one]),
          (isElation_dual_iff g d.1 a).mp hgel⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eT : {m : L // ∃ g ∈ G, g ≠ 1 ∧ IsElation g c m} ≃
      {m : Configuration.Dual L // ∃ g ∈ Gd, g ≠ 1 ∧ IsElation g m (c : Configuration.Dual P)} :=
    { toFun := fun m => ⟨m.1, by
        obtain ⟨g, hgG, hg1, hgel⟩ := m.2
        exact ⟨Collin.dual g, ⟨g, hgG, rfl⟩,
          fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)),
          (isElation_dual_iff g c m.1).mpr hgel⟩⟩
      invFun := fun m => ⟨m.1, by
        obtain ⟨_, ⟨g, hgG, rfl⟩, hg1, hgel⟩ := m.2
        exact ⟨g, hgG, fun h => hg1 (by rw [h, map_one]),
          (isElation_dual_iff g c m.1).mp hgel⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr eS, Fintype.card_congr eT] at h1
  omega

end OWWagner1

/-! ### Subsection 6: Ostrom-Wagner Section 5 & Wagner Theorem 2 (`figureC_persp_imp_primePow`) -/

section OWFigureC

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

private def HasFigureC (P L : Type u) [Membership P L] : Prop :=
  ∀ (A B : P) (l : L), A ≠ B → A ∈ l → B ∉ l →
    ∃ g : Collin P L, g ≠ 1 ∧ g * g = 1 ∧ (∃ c a, IsPersp g c a) ∧
      g • A = A ∧ g • B = B ∧ g • l = l

private theorem figureC_dual (hC : HasFigureC P L) :
    HasFigureC (Configuration.Dual L) (Configuration.Dual P) := by
  intro l₁ l₂ p hl12 hpl1 hpl2
  let l₁' : L := l₁
  let l₂' : L := l₂
  let p' : P := p
  have hl12' : l₁' ≠ l₂' := hl12
  have hpl1' : p' ∈ l₁' := hpl1
  have hpl2' : p' ∉ l₂' := hpl2
  let q : P := mkPoint (P := P) hl12'
  have hql1 : q ∈ l₁' := (mkPoint_ax hl12').1
  have hql2 : q ∈ l₂' := (mkPoint_ax hl12').2
  have hqp : q ≠ p' := fun h => hpl2' (h ▸ hql2)
  obtain ⟨g, hg1, hg2, ⟨c, a, hgp⟩, hgq, hgp_fix, hgl2⟩ := hC q p' l₂' hqp hql2 hpl2'
  have hgl1 : g • l₁' = l₁' := by
    have h1 : q ∈ g • l₁' := hgq ▸ (g.smul_mem_smul q l₁').mpr hql1
    have h2 : p' ∈ g • l₁' := hgp_fix ▸ (g.smul_mem_smul p' l₁').mpr hpl1'
    exact (eq_or_eq h1 h2 hql1 hpl1').resolve_left hqp
  refine ⟨Collin.dual g,
    fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)),
    by rw [← map_mul, hg2, map_one],
    ⟨a, c, (isPersp_dual_iff g c a).mpr hgp⟩,
    hgl1, hgl2, hgp_fix⟩

private theorem trans_on_line_of_elations [Finite P] {a : L} {p : ℕ} (hp : Nat.Prime p)
    (hstep : ∀ c : P, c ∈ a → ∃ g : Collin P L, ∃ m : L,
      g ≠ 1 ∧ orderOf g = p ∧ m ≠ a ∧ IsElation g c m) :
    ∀ c₁ c₂ : P, c₁ ∈ a → c₂ ∈ a → ∃ h : Collin P L, h • a = a ∧ h • c₁ = c₂ := by
  let H := MulAction.stabilizer (Collin P L) a
  let X := {c : P // c ∈ a}
  let instAct : MulAction H X :=
    { smul := fun h c => ⟨h.1 • c.1, by
        let q : P := c.1
        have hha : h.1 • a = a := h.2
        have hm : h.1 • q ∈ h.1 • a := (h.1.smul_mem_smul q a).mpr c.2
        rwa [hha] at hm⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  have hfix : ∀ x : X, ∃ h : H, orderOf h = p ∧ instAct.smul h x = x ∧
      ∀ y : X, instAct.smul h y = y → y = x := by
    intro x
    obtain ⟨g, m, hg1, hord, hma, hgel⟩ := hstep x.1 x.2
    have hga : g • a = a := hgel.1.1 a x.2
    refine ⟨⟨g, hga⟩, ?_, Subtype.ext hgel.1.1.fix_center, ?_⟩
    · rw [← Subgroup.orderOf_coe (H := H) ⟨g, hga⟩]
      exact hord
    · intro y hy
      have hgy : g • y.1 = y.1 := congr_arg Subtype.val hy
      have hym : y.1 ∈ m := fixed_point_mem_axis_of_elation hg1 hgel hgy
      exact Subtype.ext ((eq_or_eq hym hgel.2 y.2 x.2).resolve_right hma)
  intro c₁ c₂ hc1 hc2
  obtain ⟨h, hh⟩ := @gleason_orbit_trans H X _ _ _ instAct p hp hfix ⟨c₁, hc1⟩ ⟨c₂, hc2⟩
  exact ⟨h.1, h.2, congr_arg Subtype.val hh⟩

private theorem primePow_of_line_trans_and_elation [Finite P] {a : L}
    (htrans : ∀ c₁ c₂ : P, c₁ ∈ a → c₂ ∈ a → ∃ h : Collin P L, h • a = a ∧ h • c₁ = c₂)
    (hex : ∃ c₀ : P, c₀ ∈ a ∧ ∃ g : Collin P L, g ≠ 1 ∧ IsElation g c₀ a) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  obtain ⟨c₀, hc₀a, g₀, hg₀1, hg₀el⟩ := hex
  let G : Subgroup (Collin P L) := ⊤
  let q := Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a}
  have hq : 1 < q := by
    have : Nontrivial {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a} :=
      ⟨⟨⟨⟨g₀, trivial⟩, Or.inr hg₀el⟩, ⟨1, Or.inl rfl⟩,
        fun h => hg₀1 (congr_arg (fun z : {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a} => z.1.1) h)⟩⟩
    exact Finite.one_lt_card
  have hconst : ∀ c : P, c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q := by
    intro c hca
    obtain ⟨h, hha, hhc⟩ := htrans c₀ c hc₀a hca
    let e : {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a} ≃
        {g : G // g.1 = 1 ∨ IsElation g.1 c a} :=
      { toFun := fun g => ⟨⟨h * g.1.1 * h⁻¹, trivial⟩, by
          rcases g.2 with h1 | hel
          · left; simp [h1]
          · right; simpa [hhc, hha] using elation_conj (k := h) hel⟩
        invFun := fun g => ⟨⟨h⁻¹ * g.1.1 * h, trivial⟩, by
          rcases g.2 with h1 | hel
          · left; simp [h1]
          · right
            have h1 := elation_conj (k := h⁻¹) hel
            have hinv_c : h⁻¹ • c = c₀ := inv_smul_eq_iff.mpr hhc.symm
            have hinv_a : h⁻¹ • a = a := inv_smul_eq_iff.mpr hha.symm
            simpa [hinv_c, hinv_a] using h1⟩
        left_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext; simp [mul_assoc]
        right_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext; simp [mul_assoc] }
    exact (Nat.card_congr e).symm
  exact elation_const_order_primePow G a q hq hconst

private theorem figureC_even_imp_primePow [Finite P] (hC : HasFigureC P L)
    (hev : Even (ProjectivePlane.order P L)) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  have hflag : ∀ (A : P) (m : L), A ∈ m →
      ∃ g : Collin P L, g ≠ 1 ∧ g * g = 1 ∧ IsElation g A m := by
    intro A m hAm
    obtain ⟨B₁, B₂, hB12, hB1m, hB2m⟩ := line_exists_two_points (P := P) m
    obtain ⟨B, hBm, hBA⟩ : ∃ B : P, B ∈ m ∧ B ≠ A :=
      if h : B₁ = A then ⟨B₂, hB2m, h ▸ hB12.symm⟩ else ⟨B₁, hB1m, h⟩
    obtain ⟨l₁, l₂, hl12, hAl1, hAl2⟩ := point_exists_two_lines (L := L) A
    obtain ⟨l, hAl, hlm⟩ : ∃ l : L, A ∈ l ∧ l ≠ m :=
      if h : l₁ = m then ⟨l₂, hAl2, h ▸ hl12.symm⟩ else ⟨l₁, hAl1, h⟩
    have hBl : B ∉ l := fun hm => hBA ((eq_or_eq hBm hAm hm hAl).resolve_right hlm.symm)
    obtain ⟨g, hg1, hg2, ⟨c, a, hgp⟩, hgA, hgB, hgl⟩ := hC A B l hBA.symm hAl hBl
    have hca : c ∈ a := (involution_elation_iff_even hg1 hg2 hgp).mpr hev
    have hgel : IsElation g c a := ⟨hgp, hca⟩
    have hAa : A ∈ a := fixed_point_mem_axis_of_elation hg1 hgel hgA
    have hBa : B ∈ a := fixed_point_mem_axis_of_elation hg1 hgel hgB
    have ham : a = m := (eq_or_eq hAa hBa hAm hBm).resolve_left hBA.symm
    have hcl : c ∈ l := fixed_line_mem_center_of_elation hg1 hgel hgl
    have hcA : c = A := (eq_or_eq hcl hAl (ham ▸ hca) hAm).resolve_right hlm
    exact ⟨g, hg1, hg2, hcA ▸ ham ▸ hgel⟩
  obtain ⟨_, _, _, a, _, _, _, _, _, _, _, _, _, _⟩ := @ProjectivePlane.exists_config P L _ _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htrans := trans_on_line_of_elations (a := a) Nat.prime_two fun c hca => by
    obtain ⟨m₁, m₂, hm12, hcm1, hcm2⟩ := point_exists_two_lines (L := L) c
    obtain ⟨m, hcm, hma⟩ : ∃ m : L, c ∈ m ∧ m ≠ a :=
      if h : m₁ = a then ⟨m₂, hcm2, h ▸ hm12.symm⟩ else ⟨m₁, hcm1, h⟩
    obtain ⟨g, hg1, hg2, hgel⟩ := hflag c m hcm
    exact ⟨g, m, hg1, orderOf_eq_prime (by rw [sq]; exact hg2) hg1, hma, hgel⟩
  obtain ⟨c₀, _, _, hc₀a, _⟩ := line_exists_two_points (P := P) a
  obtain ⟨g₀, hg₀1, _, hg₀el⟩ := hflag c₀ a hc₀a
  exact primePow_of_line_trans_and_elation htrans ⟨c₀, hc₀a, g₀, hg₀1, hg₀el⟩

private def IsInvHomCenter (c : P) (a : L) : Prop :=
  ∃ g : Collin P L, g ≠ 1 ∧ g * g = 1 ∧ IsHomology g c a

omit [ProjectivePlane P L] in
private theorem isInvHomCenter_conj {c : P} {a : L} (h : IsInvHomCenter c a) (k : Collin P L) :
    IsInvHomCenter (k • c) (k • a) := by
  obtain ⟨g, hg1, hg2, hgh⟩ := h
  refine ⟨k * g * k⁻¹, ?_, ?_, homology_conj hgh⟩
  · intro h1
    have h2 : k * g = k := eq_of_mul_inv_eq_one h1
    exact hg1 (mul_left_cancel (h2.trans (mul_one k).symm))
  · calc (k * g * k⁻¹) * (k * g * k⁻¹) = k * (g * g) * k⁻¹ := by group
      _ = 1 := by rw [hg2, mul_one, mul_inv_cancel]

private theorem figureC_odd_every_axis [Finite P] (hC : HasFigureC P L)
    (hodd : ¬ Even (ProjectivePlane.order P L)) :
    ∀ m : L, ∃ c : P, IsInvHomCenter c m := by
  intro m
  by_contra hno_ax
  push Not at hno_ax
  let R : P → P → Prop := fun X Y => ∃ a : L, IsInvHomCenter X a ∧ Y ∈ a
  have hR_conj : ∀ (k : Collin P L) (X Y : P), R X Y → R (k • X) (k • Y) := by
    rintro k X Y ⟨a, hXa, hYa⟩
    exact ⟨k • a, isInvHomCenter_conj hXa k, (k.smul_mem_smul Y a).mpr hYa⟩
  have hR_asym : ∀ X Y : P, X ∈ m → Y ∈ m → X ≠ Y → ¬ (R X Y ∧ R Y X) := by
    rintro X Y hXm hYm hXY ⟨⟨a₁, ⟨g₁, hg1, hg12, hh1⟩, hYa1⟩, ⟨a₂, ⟨g₂, hg2, hg22, hh2⟩, hXa2⟩⟩
    have h6 := ostrom_lemma6 hg1 hg12 hg2 hg22 hh1 hh2 hXa2 hYa1
    have hline : mkLine (L := L) hXY = m := mkLine_eq_of_mem hXY hXm hYm
    exact hno_ax _ ⟨g₁ * g₂, h6.1, h6.2.1, hline ▸ h6.2.2⟩
  have hR_tot : ∀ X Y : P, X ∈ m → Y ∈ m → X ≠ Y → R X Y ∨ R Y X := by
    intro X Y hXm hYm hXY
    obtain ⟨l₁, l₂, hl12, hXl1, hXl2⟩ := point_exists_two_lines (L := L) X
    obtain ⟨l, hXl, hlm⟩ : ∃ l : L, X ∈ l ∧ l ≠ m :=
      if h : l₁ = m then ⟨l₂, hXl2, h ▸ hl12.symm⟩ else ⟨l₁, hXl1, h⟩
    have hYl : Y ∉ l := fun hm => hXY ((eq_or_eq hXm hYm hXl hm).resolve_right hlm.symm)
    obtain ⟨g, hg1, hg2, ⟨c, a, hgp⟩, hgX, hgY, hgl⟩ := hC X Y l hXY hXl hYl
    have hca : c ∉ a := (involution_elation_iff_even hg1 hg2 hgp).not.mpr hodd
    have hgh : IsHomology g c a := ⟨hgp, hca⟩
    by_cases hal : a = l
    · subst hal
      have hcY : c = Y := by
        by_contra hne
        exact hYl (fixed_point_mem_axis_of_persp hg1 hgp (Ne.symm hne) hgY)
      exact Or.inr ⟨a, ⟨g, hg1, hg2, hcY ▸ hgh⟩, hXl⟩
    · have hcl : c ∈ l := fixed_line_mem_center_of_persp hg1 hgp (Ne.symm hal) hgl
      have hYc : Y ≠ c := fun h => hYl (h ▸ hcl)
      have hYa : Y ∈ a := fixed_point_mem_axis_of_persp hg1 hgp hYc hgY
      by_cases hXc : X = c
      · exact Or.inl ⟨a, ⟨g, hg1, hg2, hXc ▸ hgh⟩, hYa⟩
      · have hXa : X ∈ a := fixed_point_mem_axis_of_persp hg1 hgp hXc hgX
        have ham : a = m := (eq_or_eq hXa hYa hXm hYm).resolve_left hXY
        exact False.elim (hno_ax c ⟨g, hg1, hg2, ham ▸ hgh⟩)
  obtain ⟨X₀, Y₀, hXY0, hX0m, hY0m⟩ := line_exists_two_points (P := P) m
  obtain ⟨X, Y, hXm, hYm, hXY, hRXY⟩ : ∃ X Y : P, X ∈ m ∧ Y ∈ m ∧ X ≠ Y ∧ R X Y := by
    rcases hR_tot X₀ Y₀ hX0m hY0m hXY0 with h | h
    · exact ⟨X₀, Y₀, hX0m, hY0m, hXY0, h⟩
    · exact ⟨Y₀, X₀, hY0m, hX0m, hXY0.symm, h⟩
  obtain ⟨a, ⟨g, hg1, hg2, hgh⟩, hYa⟩ := hRXY
  have hgm : g • m = m := hgh.1.1 m hXm
  have ham : a ≠ m := fun h => hgh.2 (h ▸ hXm)
  obtain ⟨Z, hZm, hZX, hZY⟩ := exists_point_on_line_ne_two m X Y
  have hZa : Z ∉ a := fun hm => hZY ((eq_or_eq hm hYa hZm hYm).resolve_right ham)
  have hgZ_ne : g • Z ≠ Z := fun h => hZa (fixed_point_mem_axis_of_persp hg1 hgh.1 hZX h)
  have hgZm : g • Z ∈ m := hgm ▸ (g.smul_mem_smul Z m).mpr hZm
  have hggZ : g • (g • Z) = Z := by rw [← mul_smul, hg2, one_smul]
  rcases hR_tot Z (g • Z) hZm hgZm hgZ_ne.symm with h1 | h2
  · have h1' : R (g • Z) Z := by have := hR_conj g Z (g • Z) h1; rwa [hggZ] at this
    exact hR_asym Z (g • Z) hZm hgZm hgZ_ne.symm ⟨h1, h1'⟩
  · have h2' : R Z (g • Z) := by have := hR_conj g (g • Z) Z h2; rwa [hggZ] at this
    exact hR_asym Z (g • Z) hZm hgZm hgZ_ne.symm ⟨h2', h2⟩

private theorem figureC_odd_every_center [Finite P] (hC : HasFigureC P L)
    (hodd : ¬ Even (ProjectivePlane.order P L)) :
    ∀ c : P, ∃ a : L, IsInvHomCenter c a := by
  have : Finite L := finite_L (P := P)
  have hodd_d : ¬ Even (ProjectivePlane.order (Configuration.Dual L) (Configuration.Dual P)) := by
    rw [order_dual]; exact hodd
  intro c
  obtain ⟨a, g, hg1, hg2, hgh⟩ :=
    figureC_odd_every_axis (P := Configuration.Dual L) (L := Configuration.Dual P)
      (figureC_dual hC) hodd_d (c : Configuration.Dual P)
  let g' := Collin.dual.symm g
  have hg'eq : Collin.dual g' = g := Collin.dual.apply_symm_apply g
  refine ⟨a, g', fun h => hg1 (by rw [← hg'eq, h, map_one]),
    Collin.dual.injective (by rw [map_mul, hg'eq, hg2, map_one]),
    (isHomology_dual_iff g' c a).mp (hg'eq ▸ hgh)⟩

private theorem figureC_odd_fixed_line_imp_primePow [Finite P]
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a)
    {l₀ : L} (hfix : ∀ g : Collin P L, g • l₀ = l₀) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let n := ProjectivePlane.order P L
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  have hall_c : ∀ c : P, c ∉ l₀ → IsInvHomCenter c l₀ := by
    intro c hcl₀
    obtain ⟨a, g, hg1, hg2, hgh⟩ := hcent c
    have ha : a = l₀ := by
      by_contra hne
      exact hcl₀ (fixed_line_mem_center_of_persp hg1 hgh.1 (Ne.symm hne) (hfix g))
    exact ⟨g, hg1, hg2, ha ▸ hgh⟩
  obtain ⟨c₀, hc₀⟩ := exists_point (P := P) l₀
  obtain ⟨σ₀, hσ₀1, hσ₀2, hσ₀h⟩ := hall_c c₀ hc₀
  let σ : {c : P // c ∉ l₀} → Collin P L := fun c =>
    if c.1 = c₀ then σ₀ else Classical.choose (hall_c c.1 c.2)
  have hσ : ∀ c : {c : P // c ∉ l₀}, σ c ≠ 1 ∧ σ c * σ c = 1 ∧ IsHomology (σ c) c.1 l₀ := by
    intro c
    by_cases h : c.1 = c₀
    · simp only [σ, h, ite_true]
      exact ⟨hσ₀1, hσ₀2, h ▸ hσ₀h⟩
    · simp only [σ, h, ite_false]
      exact Classical.choose_spec (hall_c c.1 c.2)
  let G : Subgroup (Collin P L) := ⊤
  let E := elationAxisSubgroup G l₀
  cases nonempty_fintype E
  let f : {c : P // c ∉ l₀} → E := fun c =>
    ⟨⟨σ₀ * σ c, trivial⟩, by
      by_cases h : c.1 = c₀
      · left
        change σ₀ * σ c = 1
        simp only [σ, h, ite_true, hσ₀2]
      · right
        have h4 := ostrom_lemma4 hσ₀1 hσ₀2 (hσ c).1 (hσ c).2.1 (Ne.symm h) hσ₀h (hσ c).2.2
        exact ⟨_, h4.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hmul : σ₀ * σ c₁ = σ₀ * σ c₂ := congr_arg (fun z : E => z.1.1) heq
    have hσeq : σ c₁ = σ c₂ := mul_left_cancel hmul
    exact Subtype.ext (persp_center_unique (hσ c₁).1 (hσ c₁).2.2.1.1 (hσeq ▸ (hσ c₂).2.2.1.1))
  have hle : n ^ 2 ≤ Nat.card E := by
    rw [Nat.card_eq_fintype_card, ← card_points_not_mem l₀]
    exact Fintype.card_le_of_injective f hf_inj
  have hdvd : Nat.card E ∣ n ^ 2 := card_elationAxisSubgroup_dvd G l₀
  have hcardE : Nat.card E = n ^ 2 :=
    Nat.dvd_antisymm hdvd (by
      have hpos : 0 < n ^ 2 := by nlinarith
      have hle2 : Nat.card E ≤ n ^ 2 := Nat.le_of_dvd hpos hdvd
      have heq : Nat.card E = n ^ 2 := le_antisymm hle2 hle
      exact heq ▸ dvd_refl _)
  -- Produce two distinct centers on l₀
  obtain ⟨d₁, d₂, hd12, hd1l, hd2l⟩ := line_exists_two_points (P := P) l₀
  have hex_el : ∀ d : P, d ∈ l₀ → ∃ g : G, g.1 ≠ 1 ∧ IsElation g.1 d l₀ := by
    intro d hdl
    have hc0d : c₀ ≠ d := fun h => hc₀ (h ▸ hdl)
    let md := mkLine (L := L) hc0d
    have hmdl : md ≠ l₀ := fun h => hc₀ (h ▸ (mkLine_ax hc0d).1)
    obtain ⟨c, hcmd, hcc0, hcd⟩ := exists_point_on_line_ne_two md c₀ d
    have hcl0 : c ∉ l₀ := fun hm => hcd ((eq_or_eq hcmd (mkLine_ax hc0d).2 hm hdl).resolve_right hmdl)
    have h4 := ostrom_lemma4 hσ₀1 hσ₀2 (hσ ⟨c, hcl0⟩).1 (hσ ⟨c, hcl0⟩).2.1 hcc0.symm hσ₀h (hσ ⟨c, hcl0⟩).2.2
    have hml : mkLine (L := L) hcc0.symm = md := mkLine_eq_of_mem hcc0.symm (mkLine_ax hc0d).1 hcmd
    have hpt : mkPoint (P := P) (show mkLine (L := L) hcc0.symm ≠ l₀ from
        fun h => hσ₀h.2 (h ▸ (mkLine_ax hcc0.symm).1)) = d :=
      mkPoint_eq_of_mem _ (hml ▸ (mkLine_ax hc0d).2) hdl
    exact ⟨⟨σ₀ * σ ⟨c, hcl0⟩, trivial⟩, h4.1, hpt ▸ h4.2⟩
  obtain ⟨g₁, hg1, he1⟩ := hex_el d₁ hd1l
  obtain ⟨g₂, hg2, he2⟩ := hex_el d₂ hd2l
  obtain ⟨p, hp, _, hpg⟩ := elation_group_prime_order G hd12 hg1 hg2 he1 he2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  rw [hcardE] at hk
  obtain ⟨r, hr_pos, hr⟩ := primePow_of_sq_eq_prime_pow hp hn hk
  exact ⟨p, r, hp, hr_pos, hr⟩

private theorem figureC_odd_stmt1 [Finite P]
    (hax : ∀ l : L, ∃ c : P, IsInvHomCenter c l)
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a) :
    (∃ (l : L) (c₁ c₂ : P), c₁ ≠ c₂ ∧ IsInvHomCenter c₁ l ∧ IsInvHomCenter c₂ l) ∨
    (∃ (c : P) (l₁ l₂ : L), l₁ ≠ l₂ ∧ IsInvHomCenter c l₁ ∧ IsInvHomCenter c l₂) := by
  by_contra hno
  push Not at hno
  have huniq_c : ∀ (l : L) (c₁ c₂ : P), IsInvHomCenter c₁ l → IsInvHomCenter c₂ l → c₁ = c₂ := by
    intro l c₁ c₂ h1 h2
    by_contra hne
    exact hno.1 l c₁ c₂ hne h1 h2
  have huniq_a : ∀ (c : P) (l₁ l₂ : L), IsInvHomCenter c l₁ → IsInvHomCenter c l₂ → l₁ = l₂ := by
    intro c l₁ l₂ h1 h2
    by_contra hne
    exact hno.2 c l₁ l₂ hne h1 h2
  let θfun : P → L := fun p => Classical.choose (hcent p)
  let φfun : L → P := fun l => Classical.choose (hax l)
  have hθ : ∀ p : P, IsInvHomCenter p (θfun p) := fun p => Classical.choose_spec (hcent p)
  have hφ : ∀ l : L, IsInvHomCenter (φfun l) l := fun l => Classical.choose_spec (hax l)
  let θ : P ≃ L :=
    { toFun := θfun
      invFun := φfun
      left_inv := fun p => huniq_c (θfun p) (φfun (θfun p)) p (hφ (θfun p)) (hθ p)
      right_inv := fun l => huniq_a (φfun l) (θfun (φfun l)) l (hθ (φfun l)) (hφ l) }
  have hnot_abs : ∀ p : P, p ∉ θ p := fun p => by
    obtain ⟨_, _, _, hh⟩ := hθ p
    exact hh.2
  have hsym_imp : ∀ p q : P, p ∈ θ q → q ∈ θ p := by
    intro p q hpq
    have hpq_ne : p ≠ q := fun h => hnot_abs q (h ▸ hpq)
    obtain ⟨σ, hσ1, _, hσh⟩ := hθ q
    have hσp : σ • p = p := hσh.1.2 p hpq
    have hconj : IsInvHomCenter p (σ • θ p) := by
      have := isInvHomCenter_conj (hθ p) σ
      rwa [hσp] at this
    have hfix_θp : σ • θ p = θ p := huniq_a p (σ • θ p) (θ p) hconj (hθ p)
    have hθne : θ p ≠ θ q := fun h => hpq_ne (θ.injective h)
    exact fixed_line_mem_center_of_persp hσ1 hσh.1 hθne hfix_θp
  have hsym : ∀ p q : P, p ∈ θ q ↔ q ∈ θ p := fun p q => ⟨hsym_imp p q, hsym_imp q p⟩
  obtain ⟨p, hp⟩ := baer_polarity_has_absolute_point θ hsym
  exact hnot_abs p hp

private theorem figureC_odd_c1_step [Finite P]
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a)
    (hno3 : ∀ (l : L) (c₁ c₂ c₃ : P), IsInvHomCenter c₁ l → IsInvHomCenter c₂ l →
      IsInvHomCenter c₃ l → ∀ (h12 : c₁ ≠ c₂), c₃ ∈ mkLine (L := L) h12)
    {l : L} {c₁ c₂ : P} (hc12 : c₁ ≠ c₂)
    (h1 : IsInvHomCenter c₁ l) (h2 : IsInvHomCenter c₂ l) :
    let m := mkLine (L := L) hc12
    have hml : m ≠ l := fun h => by
      obtain ⟨_, _, _, hh⟩ := h1
      exact hh.2 (h ▸ (mkLine_ax hc12).1)
    let E := mkPoint (P := P) hml
    (∀ D : P, D ∈ l → D ≠ E → IsInvHomCenter D m) ∧
    Nat.card (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E m) =
      ProjectivePlane.order P L := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let m := mkLine (L := L) hc12
  have hml : m ≠ l := fun h => by
    obtain ⟨_, _, _, hh⟩ := h1
    exact hh.2 (h ▸ (mkLine_ax hc12).1)
  let E := mkPoint (P := P) hml
  have hEm : E ∈ m := (mkPoint_ax hml).1
  have hEl : E ∈ l := (mkPoint_ax hml).2
  have hD_cent : ∀ D : P, D ∈ l → D ≠ E → IsInvHomCenter D m := by
    intro D hDl hDE
    have hDm : D ∉ m := fun hm => hDE ((eq_or_eq hm hEm hDl hEl).resolve_right hml)
    obtain ⟨a, lg, hlg1, hlg2, hlgh⟩ := hcent D
    have hlgl : lg • l = l := hlgh.1.1 l hDl
    have hlgc1 : IsInvHomCenter (lg • c₁) l := hlgl ▸ isInvHomCenter_conj h1 lg
    have hlgc2 : IsInvHomCenter (lg • c₂) l := hlgl ▸ isInvHomCenter_conj h2 lg
    have hlgc1m : lg • c₁ ∈ m := hno3 l c₁ c₂ (lg • c₁) h1 h2 hlgc1 hc12
    have hlgc2m : lg • c₂ ∈ m := hno3 l c₁ c₂ (lg • c₂) h1 h2 hlgc2 hc12
    have hlgm : lg • m = m := by
      rw [Collin.map_mkLine]
      exact mkLine_eq_of_mem (lg.toP.injective.ne hc12) hlgc1m hlgc2m
    have ham : a = m := by
      by_contra hne
      exact hDm (fixed_line_mem_center_of_persp hlg1 hlgh.1 (Ne.symm hne) hlgm)
    exact ⟨lg, hlg1, hlg2, ham ▸ hlgh⟩
  refine ⟨hD_cent, ?_⟩
  let n := ProjectivePlane.order P L
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  obtain ⟨D₀, hD₀l, hD₀E, _⟩ := exists_point_on_line_ne_two l E E
  obtain ⟨σ₀, hσ₀1, hσ₀2, hσ₀h⟩ := hD_cent D₀ hD₀l hD₀E
  let σ : {D : P // D ∈ l ∧ D ≠ E} → Collin P L := fun D =>
    if D.1 = D₀ then σ₀ else Classical.choose (hD_cent D.1 D.2.1 D.2.2)
  have hσ : ∀ D : {D : P // D ∈ l ∧ D ≠ E}, σ D ≠ 1 ∧ σ D * σ D = 1 ∧ IsHomology (σ D) D.1 m := by
    intro D
    by_cases h : D.1 = D₀
    · simp only [σ, h, ite_true]
      exact ⟨hσ₀1, hσ₀2, h ▸ hσ₀h⟩
    · simp only [σ, h, ite_false]
      exact Classical.choose_spec (hD_cent D.1 D.2.1 D.2.2)
  let H := elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E m
  cases nonempty_fintype H
  let f : {D : P // D ∈ l ∧ D ≠ E} → H := fun D =>
    ⟨⟨σ₀ * σ D, trivial⟩, by
      by_cases h : D.1 = D₀
      · left
        change σ₀ * σ D = 1
        simp only [σ, h, ite_true, hσ₀2]
      · right
        have h4 := ostrom_lemma4 hσ₀1 hσ₀2 (hσ D).1 (hσ D).2.1 (Ne.symm h) hσ₀h (hσ D).2.2
        have hline : mkLine (L := L) (Ne.symm h) = l := mkLine_eq_of_mem (Ne.symm h) hD₀l D.2.1
        have hpt : mkPoint (P := P) (show mkLine (L := L) (Ne.symm h) ≠ m from
            fun heq => hσ₀h.2 (heq ▸ (mkLine_ax (Ne.symm h)).1)) = E :=
          mkPoint_eq_of_mem _ (by rw [hline]; exact hEl) hEm
        have h4el := h4.2
        rwa [hpt] at h4el⟩
  have hf_inj : Function.Injective f := by
    intro D₁ D₂ heq
    have hmul : σ₀ * σ D₁ = σ₀ * σ D₂ := congr_arg (fun z : H => z.1.1) heq
    have hσeq : σ D₁ = σ D₂ := mul_left_cancel hmul
    exact Subtype.ext (persp_center_unique (hσ D₁).1 (hσ D₁).2.2.1.1 (hσeq ▸ (hσ D₂).2.2.1.1))
  have hle : n ≤ Nat.card H := by
    dsimp only [n]
    rw [Nat.card_eq_fintype_card, ← card_points_on_line_ne hEl]
    exact Fintype.card_le_of_injective f hf_inj
  have hdvd : Nat.card H ∣ n := card_elationCenterAxisSubgroup_dvd (⊤ : Subgroup (Collin P L)) hEm
  exact le_antisymm (Nat.le_of_dvd (by omega) hdvd) hle

private theorem figureC_odd_c1 [Finite P]
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a)
    (hno3 : ∀ (l : L) (c₁ c₂ c₃ : P), IsInvHomCenter c₁ l → IsInvHomCenter c₂ l →
      IsInvHomCenter c₃ l → ∀ (h12 : c₁ ≠ c₂), c₃ ∈ mkLine (L := L) h12)
    {l : L} {c₁ c₂ : P} (hc12 : c₁ ≠ c₂)
    (h1 : IsInvHomCenter c₁ l) (h2 : IsInvHomCenter c₂ l) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  have : Finite L := finite_L (P := P)
  let n := ProjectivePlane.order P L
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  let m := mkLine (L := L) hc12
  have hml : m ≠ l := fun h => by
    obtain ⟨_, _, _, hh⟩ := h1
    exact hh.2 (h ▸ (mkLine_ax hc12).1)
  let E := mkPoint (P := P) hml
  have hEm : E ∈ m := (mkPoint_ax hml).1
  have hEl : E ∈ l := (mkPoint_ax hml).2
  have hstep1 := figureC_odd_c1_step hcent hno3 hc12 h1 h2
  have hD_cent : ∀ D : P, D ∈ l → D ≠ E → IsInvHomCenter D m := hstep1.1
  have hcard_Em : Nat.card (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E m) = n :=
    hstep1.2
  -- Pick two distinct points D₁, D₂ ∈ l \ {E}
  obtain ⟨D₁, hD₁l, hD₁E, _⟩ := exists_point_on_line_ne_two l E E
  obtain ⟨D₂, hD₂l, hD₂E, hD₂1⟩ := exists_point_on_line_ne_two l E D₁
  have hstep2 := figureC_odd_c1_step hcent hno3 hD₂1.symm
    (hD_cent D₁ hD₁l hD₁E) (hD_cent D₂ hD₂l hD₂E)
  have hml2 : mkLine (L := L) hD₂1.symm = l := mkLine_eq_of_mem hD₂1.symm hD₁l hD₂l
  have hE2 : mkPoint (P := P) (show mkLine (L := L) hD₂1.symm ≠ m from
      fun h => by
        obtain ⟨_, _, _, hh⟩ := hD_cent D₁ hD₁l hD₁E
        exact hh.2 (h ▸ (mkLine_ax hD₂1.symm).1)) = E :=
    mkPoint_eq_of_mem _ (hml2 ▸ hEl) hEm
  have hcard_El : Nat.card (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E l) = n := by
    have := hstep2.2
    rwa [hE2, hml2] at this
  -- Extract nontrivial (E, m)- and (E, l)-elations
  have hex_nt : ∀ (a : L), Nat.card (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E a) = n →
      ∃ g : Collin P L, g ≠ 1 ∧ IsElation g E a := by
    intro a hcard
    have : Nontrivial (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E a) :=
      Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hn)
    obtain ⟨g, hg⟩ := exists_ne (1 : elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E a)
    have hg1 : g.1.1 ≠ 1 := fun h => hg (Subtype.ext (Subtype.ext h))
    exact ⟨g.1.1, hg1, g.2.resolve_left hg1⟩
  obtain ⟨gm, hgm1, hgmel⟩ := hex_nt m hcard_Em
  obtain ⟨gl, hgl1, hglel⟩ := hex_nt l hcard_El
  -- Dual elation group with center E has two distinct axes m ≠ l, hence is a p-group
  let GtopD : Subgroup (Collin (Configuration.Dual L) (Configuration.Dual P)) := ⊤
  obtain ⟨p, hp, hord_d, _⟩ := elation_group_prime_order
    (P := Configuration.Dual L) (L := Configuration.Dual P) GtopD hml
    (g₁ := ⟨Collin.dual gm, trivial⟩) (g₂ := ⟨Collin.dual gl, trivial⟩)
    (fun h => hgm1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)))
    (fun h => hgl1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)))
    ((isElation_dual_iff gm E m).mpr hgmel) ((isElation_dual_iff gl E l).mpr hglel)
  have hpg : IsPGroup p (elationCenterAxisSubgroup (⊤ : Subgroup (Collin P L)) E m) := by
    intro g
    by_cases hg1 : g.1.1 = 1
    · refine ⟨0, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simpa using hg1
    · refine ⟨1, ?_⟩
      have hgel : IsElation g.1.1 E m := g.2.resolve_left hg1
      let gd : elationAxisSubgroup GtopD (E : Configuration.Dual P) :=
        ⟨⟨Collin.dual g.1.1, trivial⟩, Or.inr ⟨m, (isElation_dual_iff g.1.1 E m).mpr hgel⟩⟩
      have hgd1 : gd ≠ 1 := fun h =>
        hg1 (Collin.dual.injective ((congr_arg (fun z : elationAxisSubgroup GtopD (E : Configuration.Dual P) => z.1.1) h).trans
          (map_one Collin.dual).symm))
      have hord : orderOf (Collin.dual g.1.1) = p := hord_d gd hgd1
      have hpow_d : (Collin.dual g.1.1) ^ p = 1 := hord ▸ pow_orderOf_eq_one (Collin.dual g.1.1)
      have hpow : g.1.1 ^ p = 1 :=
        Collin.dual.injective (by rw [map_pow, hpow_d, map_one])
      rw [pow_one]
      apply Subtype.ext; apply Subtype.ext
      simpa using hpow
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hpg
  rw [hcard_Em] at hr
  refine ⟨p, r, hp, ?_, hr⟩
  by_contra hr0
  have hr0' : r = 0 := by omega
  rw [hr0', pow_zero] at hr
  omega

private theorem figureC_odd_c2 [Finite P]
    (hax : ∀ l : L, ∃ c : P, IsInvHomCenter c l)
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a)
    (hno_fixL : ∀ l : L, ∃ g : Collin P L, g • l ≠ l)
    (hno_fixP : ∀ p : P, ∃ g : Collin P L, g • p ≠ p)
    {l₁ : L} {c₁ c₂ c₃ : P} (hc12 : c₁ ≠ c₂)
    (h1 : IsInvHomCenter c₁ l₁) (h2 : IsInvHomCenter c₂ l₁) (h3 : IsInvHomCenter c₃ l₁)
    (hc3_not : c₃ ∉ mkLine (L := L) hc12) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  have : Finite L := finite_L (P := P)
  -- Step 1: l₁ has Property 1 (every D ∈ l₁ has a nontrivial (D, l₁)-elation)
  let Prop1 : L → Prop := fun l => ∀ D : P, D ∈ l → ∃ g : Collin P L, g ≠ 1 ∧ IsElation g D l
  have hProp1_conj : ∀ {l : L} (k : Collin P L), Prop1 l → Prop1 (k • l) := by
    intro l k hl D hD
    have hD' : k⁻¹ • D ∈ l := (k.mem_smul_iff D l).mp hD
    obtain ⟨g, hg1, hgel⟩ := hl (k⁻¹ • D) hD'
    refine ⟨k * g * k⁻¹, ?_, ?_⟩
    · intro h1
      have h2 : k * g = k := eq_of_mul_inv_eq_one h1
      exact hg1 (mul_left_cancel (h2.trans (mul_one k).symm))
    · simpa [smul_inv_smul] using elation_conj (k := k) hgel
  have hl₁_prop1 : Prop1 l₁ := by
    obtain ⟨σ₁, hσ1, hσ12, hσ1h⟩ := h1
    obtain ⟨σ₂, hσ2, hσ22, hσ2h⟩ := h2
    obtain ⟨σ₃, hσ3, hσ32, hσ3h⟩ := h3
    have hc13 : c₁ ≠ c₃ := fun h => hc3_not (h ▸ (mkLine_ax hc12).1)
    have hc23 : c₂ ≠ c₃ := fun h => hc3_not (h ▸ (mkLine_ax hc12).2)
    have h41 := ostrom_lemma4 hσ1 hσ12 hσ3 hσ32 hc13 hσ1h hσ3h
    have h42 := ostrom_lemma4 hσ2 hσ22 hσ3 hσ32 hc23 hσ2h hσ3h
    let hl13 : mkLine (L := L) hc13 ≠ l₁ := fun h => hσ1h.2 (h ▸ (mkLine_ax hc13).1)
    let hl23 : mkLine (L := L) hc23 ≠ l₁ := fun h => hσ2h.2 (h ▸ (mkLine_ax hc23).1)
    let D₁ : P := mkPoint (P := P) hl13
    let D₂ : P := mkPoint (P := P) hl23
    have hD12 : D₁ ≠ D₂ := by
      intro heq
      have hD1c3 : D₁ ≠ c₃ := fun h => hσ3h.2 (h ▸ (mkPoint_ax hl13).2)
      have hD1_m23 : D₁ ∈ mkLine (L := L) hc23 := by rw [heq]; exact (mkPoint_ax hl23).1
      have hm_eq : mkLine (L := L) hc13 = mkLine (L := L) hc23 :=
        (eq_or_eq (mkPoint_ax hl13).1 (mkLine_ax hc13).2 hD1_m23 (mkLine_ax hc23).2).resolve_left hD1c3
      have hm12 : mkLine (L := L) hc13 = mkLine (L := L) hc12 :=
        mkLine_eq_of_mem hc12 (mkLine_ax hc13).1 (hm_eq ▸ (mkLine_ax hc23).1) |>.symm
      exact hc3_not (hm12 ▸ (mkLine_ax hc13).2)
    intro D hDl1
    by_cases hD1 : D = D₁
    · exact ⟨σ₁ * σ₃, h41.1, hD1 ▸ h41.2⟩
    · by_cases hD2 : D = D₂
      · exact ⟨σ₂ * σ₃, h42.1, hD2 ▸ h42.2⟩
      · obtain ⟨m, lg, hlg1, hlg2, hlgh⟩ := hcent D
        have hml1 : m ≠ l₁ := fun h => hlgh.2 (h ▸ hDl1)
        obtain ⟨D', ρ, hρ1, hρel, hD'm⟩ :
            ∃ (D' : P) (ρ : Collin P L), ρ ≠ 1 ∧ IsElation ρ D' l₁ ∧ D' ∉ m := by
          by_cases h1m : D₁ ∈ m
          · have h2m : D₂ ∉ m := fun hm =>
              hml1 ((eq_or_eq h1m hm (mkPoint_ax hl13).2 (mkPoint_ax hl23).2).resolve_left hD12)
            exact ⟨D₂, σ₂ * σ₃, h42.1, h42.2, h2m⟩
          · exact ⟨D₁, σ₁ * σ₃, h41.1, h41.2, h1m⟩
        let lg' := ρ * lg * ρ⁻¹
        have hlg'1 : lg' ≠ 1 := fun h => hlg1 (by
          have h2' : ρ * lg = ρ := eq_of_mul_inv_eq_one h
          exact mul_left_cancel (h2'.trans (mul_one ρ).symm))
        have hlg'2 : lg' * lg' = 1 := by
          calc (ρ * lg * ρ⁻¹) * (ρ * lg * ρ⁻¹) = ρ * (lg * lg) * ρ⁻¹ := by group
            _ = 1 := by rw [hlg2, mul_one, mul_inv_cancel]
        have hρD : ρ • D = D := hρel.1.2 D hDl1
        have hlg'h : IsHomology lg' D (ρ • m) := hρD ▸ homology_conj (k := ρ) hlgh
        have hρm_ne : m ≠ ρ • m := fun heq =>
          hD'm (fixed_line_mem_center_of_persp hρ1 hρel.1 hml1 heq.symm)
        have h4d := ostrom_lemma4_dual hlg1 hlg2 hlg'1 hlg'2 hρm_ne hlgh hlg'h
        let Q : P := mkPoint (P := P) hml1
        have hQm : Q ∈ m := (mkPoint_ax hml1).1
        have hQl1 : Q ∈ l₁ := (mkPoint_ax hml1).2
        have hQρm : Q ∈ ρ • m := hρel.1.2 Q hQl1 ▸ (ρ.smul_mem_smul Q m).mpr hQm
        have hpt : mkPoint (P := P) hρm_ne = Q := mkPoint_eq_of_mem hρm_ne hQm hQρm
        have hline : mkLine (L := L) (show D ≠ mkPoint (P := P) hρm_ne from
            fun h => hlgh.2 (h ▸ (mkPoint_ax hρm_ne).1)) = l₁ := by
          have : mkPoint (P := P) hρm_ne ∈ l₁ := hpt ▸ hQl1
          exact mkLine_eq_of_mem _ hDl1 this
        exact ⟨lg * lg', h4d.1, hline ▸ h4d.2⟩
  -- Step 2: Find three non-concurrent lines l₁, l₂, l₃ with Property 1
  obtain ⟨g₂, hg₂⟩ := hno_fixL l₁
  let l₂ := g₂ • l₁
  have hl12 : l₁ ≠ l₂ := hg₂.symm
  have hl₂_prop1 : Prop1 l₂ := hProp1_conj g₂ hl₁_prop1
  let E₃ : P := mkPoint (P := P) hl12
  obtain ⟨g₃, hg₃⟩ := hno_fixP E₃
  obtain ⟨l₃, hl₃_prop1, hE3l3⟩ : ∃ l₃ : L, Prop1 l₃ ∧ E₃ ∉ l₃ := by
    by_cases h : E₃ ∉ g₃ • l₁
    · exact ⟨g₃ • l₁, hProp1_conj g₃ hl₁_prop1, h⟩
    · push Not at h
      refine ⟨g₃ • l₂, hProp1_conj g₃ hl₂_prop1, ?_⟩
      intro hm
      have h1' : g₃⁻¹ • E₃ ∈ l₁ := (g₃.mem_smul_iff E₃ l₁).mp h
      have h2' : g₃⁻¹ • E₃ ∈ l₂ := (g₃.mem_smul_iff E₃ l₂).mp hm
      have heq : g₃⁻¹ • E₃ = E₃ := (eq_or_eq h1' (mkPoint_ax hl12).1 h2' (mkPoint_ax hl12).2).resolve_right hl12
      exact hg₃ (eq_inv_smul_iff.mp heq.symm)
  have hl23 : l₂ ≠ l₃ := fun h => hE3l3 (h ▸ (mkPoint_ax hl12).2)
  have hl31 : l₃ ≠ l₁ := fun h => hE3l3 (h.symm ▸ (mkPoint_ax hl12).1)
  let E₁ : P := mkPoint (P := P) hl23
  let E₂ : P := mkPoint (P := P) hl31
  -- Step 3A: Every line is the axis of a nontrivial elation
  have h_el_from_line : ∀ {m l : L} (hl : Prop1 l) {C : P},
      IsInvHomCenter C m → C ∉ l → ∀ (hml : m ≠ l),
      ∃ g : Collin P L, g ≠ 1 ∧ IsElation g (mkPoint (P := P) hml) m := by
    intro m l hl C ⟨lg, hlg1, hlg2, hlgh⟩ hCl hml
    let Q := mkPoint (P := P) hml
    obtain ⟨ρ, hρ1, hρel⟩ := hl Q (mkPoint_ax hml).2
    let lg' := ρ * lg * ρ⁻¹
    have hlg'1 : lg' ≠ 1 := fun h => hlg1 (by
      have h2' : ρ * lg = ρ := eq_of_mul_inv_eq_one h
      exact mul_left_cancel (h2'.trans (mul_one ρ).symm))
    have hlg'2 : lg' * lg' = 1 := by
      calc (ρ * lg * ρ⁻¹) * (ρ * lg * ρ⁻¹) = ρ * (lg * lg) * ρ⁻¹ := by group
        _ = 1 := by rw [hlg2, mul_one, mul_inv_cancel]
    have hρm : ρ • m = m := hρel.1.1 m (mkPoint_ax hml).1
    have hlg'h : IsHomology lg' (ρ • C) m := hρm ▸ homology_conj (k := ρ) hlgh
    have hCne : C ≠ ρ • C := fun heq => hCl (fixed_point_mem_axis_of_elation hρ1 hρel heq.symm)
    have h4 := ostrom_lemma4 hlg1 hlg2 hlg'1 hlg'2 hCne hlgh hlg'h
    have hQC : Q ≠ C := fun h => hlgh.2 (h ▸ (mkPoint_ax hml).1)
    have hρQC : ρ • mkLine (L := L) hQC = mkLine (L := L) hQC := hρel.1.1 _ (mkLine_ax hQC).1
    have hρC_in : ρ • C ∈ mkLine (L := L) hQC :=
      hρQC ▸ (ρ.smul_mem_smul C _).mpr (mkLine_ax hQC).2
    have hline : mkLine (L := L) hCne = mkLine (L := L) hQC :=
      mkLine_eq_of_mem hCne (mkLine_ax hQC).2 hρC_in
    have hpt : mkPoint (P := P) (show mkLine (L := L) hCne ≠ m from
        fun h => hlgh.2 (h ▸ (mkLine_ax hCne).1)) = Q :=
      mkPoint_eq_of_mem _ (hline ▸ (mkLine_ax hQC).1) (mkPoint_ax hml).1
    have h4el := h4.2
    rw [hpt] at h4el
    exact ⟨lg * lg', h4.1, h4el⟩
  have hL_el : ∀ m : L, ∃ g : Collin P L, ∃ c : P, g ≠ 1 ∧ IsElation g c m := by
    intro m
    by_cases h1m : m = l₁
    · obtain ⟨D, _, _, hDm, _⟩ := line_exists_two_points (P := P) m
      obtain ⟨g, hg1, hgel⟩ := hl₁_prop1 D (h1m ▸ hDm)
      exact ⟨g, D, hg1, h1m.symm ▸ hgel⟩
    · by_cases h2m : m = l₂
      · obtain ⟨D, _, _, hDm, _⟩ := line_exists_two_points (P := P) m
        obtain ⟨g, hg1, hgel⟩ := hl₂_prop1 D (h2m ▸ hDm)
        exact ⟨g, D, hg1, h2m.symm ▸ hgel⟩
      · by_cases h3m : m = l₃
        · obtain ⟨D, _, _, hDm, _⟩ := line_exists_two_points (P := P) m
          obtain ⟨g, hg1, hgel⟩ := hl₃_prop1 D (h3m ▸ hDm)
          exact ⟨g, D, hg1, h3m.symm ▸ hgel⟩
        · obtain ⟨C, hCm⟩ := hax m
          by_cases hCl1 : C ∉ l₁
          · obtain ⟨g, hg1, hgel⟩ := h_el_from_line hl₁_prop1 hCm hCl1 h1m
            exact ⟨g, _, hg1, hgel⟩
          · push Not at hCl1
            by_cases hCl2 : C ∉ l₂
            · obtain ⟨g, hg1, hgel⟩ := h_el_from_line hl₂_prop1 hCm hCl2 h2m
              exact ⟨g, _, hg1, hgel⟩
            · push Not at hCl2
              have hCE3 : C = E₃ :=
                (eq_or_eq hCl1 (mkPoint_ax hl12).1 hCl2 (mkPoint_ax hl12).2).resolve_right hl12
              have hCl3 : C ∉ l₃ := hCE3 ▸ hE3l3
              obtain ⟨g, hg1, hgel⟩ := h_el_from_line hl₃_prop1 hCm hCl3 h3m
              exact ⟨g, _, hg1, hgel⟩
  -- Step 3B: E₁, E₂, E₃ have Dual Property 1
  let DualProp1 : P → Prop := fun E => ∀ m : L, E ∈ m → ∃ g : Collin P L, g ≠ 1 ∧ IsElation g E m
  have hdual_of_inter : ∀ {la lb : L} (hab : la ≠ lb), Prop1 la → Prop1 lb →
      DualProp1 (mkPoint (P := P) hab) := by
    intro la lb hab hla hlb m hEm
    let E := mkPoint (P := P) hab
    by_cases hma : m = la
    · subst hma
      exact hla E (mkPoint_ax hab).1
    · by_cases hmb : m = lb
      · subst hmb
        exact hlb E (mkPoint_ax hab).2
      · obtain ⟨C, hCm⟩ := hax m
        have hCE : C ≠ E := fun h => by
          obtain ⟨_, _, _, hh⟩ := hCm
          exact hh.2 (h ▸ hEm)
        by_cases hCla : C ∉ la
        · obtain ⟨g, hg1, hgel⟩ := h_el_from_line hla hCm hCla hma
          have hpt : mkPoint (P := P) hma = E := mkPoint_eq_of_mem hma hEm (mkPoint_ax hab).1
          rw [hpt] at hgel
          exact ⟨g, hg1, hgel⟩
        · push Not at hCla
          have hClb : C ∉ lb := fun hm =>
            hCE ((eq_or_eq hCla (mkPoint_ax hab).1 hm (mkPoint_ax hab).2).resolve_right hab)
          obtain ⟨g, hg1, hgel⟩ := h_el_from_line hlb hCm hClb hmb
          have hpt : mkPoint (P := P) hmb = E := mkPoint_eq_of_mem hmb hEm (mkPoint_ax hab).2
          rw [hpt] at hgel
          exact ⟨g, hg1, hgel⟩
  have hE1_dp : DualProp1 E₁ := hdual_of_inter hl23 hl₂_prop1 hl₃_prop1
  have hE2_dp : DualProp1 E₂ := hdual_of_inter hl31 hl₃_prop1 hl₁_prop1
  have hE3_dp : DualProp1 E₃ := hdual_of_inter hl12 hl₁_prop1 hl₂_prop1
  -- Step 3C: Every point is the center of a nontrivial elation
  have hE1_ne_E2 : E₁ ≠ E₂ := by
    intro heq
    have h1' : E₁ ∈ l₁ := by rw [heq]; exact (mkPoint_ax hl31).2
    have h2' : E₁ ∈ l₂ := (mkPoint_ax hl23).1
    have h13 : E₁ = E₃ := (eq_or_eq h1' (mkPoint_ax hl12).1 h2' (mkPoint_ax hl12).2).resolve_right hl12
    exact hE3l3 (h13 ▸ (mkPoint_ax hl23).2)
  have hP_el : ∀ c : P, ∃ g : Collin P L, ∃ m : L, g ≠ 1 ∧ IsElation g c m := by
    intro c
    by_cases h1c : c = E₁
    · obtain ⟨m, _, _, hcm, _⟩ := point_exists_two_lines (L := L) c
      obtain ⟨g, hg1, hgel⟩ := hE1_dp m (h1c ▸ hcm)
      exact ⟨g, m, hg1, h1c.symm ▸ hgel⟩
    · by_cases h2c : c = E₂
      · obtain ⟨m, _, _, hcm, _⟩ := point_exists_two_lines (L := L) c
        obtain ⟨g, hg1, hgel⟩ := hE2_dp m (h2c ▸ hcm)
        exact ⟨g, m, hg1, h2c.symm ▸ hgel⟩
      · by_cases h3c : c = E₃
        · obtain ⟨m, _, _, hcm, _⟩ := point_exists_two_lines (L := L) c
          obtain ⟨g, hg1, hgel⟩ := hE3_dp m (h3c ▸ hcm)
          exact ⟨g, m, hg1, h3c.symm ▸ hgel⟩
        · obtain ⟨m, hcm⟩ := hcent c
          have h_from_E : ∀ {E : P} (hE : DualProp1 E), c ≠ E → E ∉ m →
              ∃ g : Collin P L, ∃ a : L, g ≠ 1 ∧ IsElation g c a := by
            intro E hE hcE hEm
            obtain ⟨lg, hlg1, hlg2, hlgh⟩ := hcm
            let k := mkLine (L := L) hcE
            obtain ⟨ρ, hρ1, hρel⟩ := hE k (mkLine_ax hcE).2
            let lg' := ρ * lg * ρ⁻¹
            have hlg'1 : lg' ≠ 1 := fun h => hlg1 (by
              have h2' : ρ * lg = ρ := eq_of_mul_inv_eq_one h
              exact mul_left_cancel (h2'.trans (mul_one ρ).symm))
            have hlg'2 : lg' * lg' = 1 := by
              calc (ρ * lg * ρ⁻¹) * (ρ * lg * ρ⁻¹) = ρ * (lg * lg) * ρ⁻¹ := by group
                _ = 1 := by rw [hlg2, mul_one, mul_inv_cancel]
            have hρc : ρ • c = c := hρel.1.2 c (mkLine_ax hcE).1
            have hlg'h : IsHomology lg' c (ρ • m) := hρc ▸ homology_conj (k := ρ) hlgh
            have hmk : m ≠ k := fun h => hEm (h ▸ (mkLine_ax hcE).2)
            have hρm_ne : m ≠ ρ • m := fun heq =>
              hEm (fixed_line_mem_center_of_persp hρ1 hρel.1 hmk heq.symm)
            have h4d := ostrom_lemma4_dual hlg1 hlg2 hlg'1 hlg'2 hρm_ne hlgh hlg'h
            exact ⟨lg * lg', _, h4d.1, h4d.2⟩
          by_cases hE1m : E₁ ∉ m
          · exact h_from_E hE1_dp h1c hE1m
          · push Not at hE1m
            by_cases hE2m : E₂ ∉ m
            · exact h_from_E hE2_dp h2c hE2m
            · push Not at hE2m
              have hml3 : m = l₃ :=
                (eq_or_eq hE1m hE2m (mkPoint_ax hl23).2 (mkPoint_ax hl31).1).resolve_left hE1_ne_E2
              have hE3m : E₃ ∉ m := hml3 ▸ hE3l3
              exact h_from_E hE3_dp h3c hE3m
  -- Step 4: Wagner Theorem 1 ⇒ every flag has a nontrivial elation ⇒ Gleason ⇒ prime power
  let G : Subgroup (Collin P L) := ⊤
  have hall_flag : ∀ (c : P) (a : L), c ∈ a → ∃ g : Collin P L, g ≠ 1 ∧ IsElation g c a := by
    intro c a hca
    obtain ⟨g, _, hg1, hgel⟩ := wagner_thm1 G
      (fun p => by obtain ⟨g, m, hg1, hgel⟩ := hP_el p; exact ⟨g, trivial, m, hg1, hgel⟩)
      (fun l => by obtain ⟨g, p, hg1, hgel⟩ := hL_el l; exact ⟨g, trivial, p, hg1, hgel⟩)
      c a hca
    exact ⟨g, hg1, hgel⟩
  obtain ⟨_, _, _, a, _, _, _, _, _, _, _, _, _, _⟩ := @ProjectivePlane.exists_config P L _ _
  obtain ⟨d₁, d₂, hd12, hd1a, hd2a⟩ := line_exists_two_points (P := P) a
  obtain ⟨gd1, hgd1, hed1⟩ := hall_flag d₁ a hd1a
  obtain ⟨gd2, hgd2, hed2⟩ := hall_flag d₂ a hd2a
  obtain ⟨p, hp, hord_a, _⟩ := elation_group_prime_order G hd12
    (g₁ := ⟨gd1, trivial⟩) (g₂ := ⟨gd2, trivial⟩) hgd1 hgd2 hed1 hed2
  have htrans := trans_on_line_of_elations (a := a) hp fun c hca => by
    obtain ⟨m₁, m₂, hm12, hcm1, hcm2⟩ := point_exists_two_lines (L := L) c
    obtain ⟨m, hcm, hma⟩ : ∃ m : L, c ∈ m ∧ m ≠ a :=
      if h : m₁ = a then ⟨m₂, hcm2, h ▸ hm12.symm⟩ else ⟨m₁, hcm1, h⟩
    obtain ⟨g1, hg1, heg1⟩ := hall_flag c m₁ hcm1
    obtain ⟨g2, hg2, heg2⟩ := hall_flag c m₂ hcm2
    let GtopD : Subgroup (Collin (Configuration.Dual L) (Configuration.Dual P)) := ⊤
    obtain ⟨pc, hpc, hord_c, _⟩ := elation_group_prime_order
      (P := Configuration.Dual L) (L := Configuration.Dual P) GtopD hm12
      (g₁ := ⟨Collin.dual g1, trivial⟩) (g₂ := ⟨Collin.dual g2, trivial⟩)
      (fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)))
      (fun h => hg2 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)))
      ((isElation_dual_iff g1 c m₁).mpr heg1) ((isElation_dual_iff g2 c m₂).mpr heg2)
    have hord_eq_pc : ∀ {l : L} {g : Collin P L}, g ≠ 1 → IsElation g c l → orderOf g = pc := by
      intro l g hg hgel
      let gd : elationAxisSubgroup GtopD (c : Configuration.Dual P) :=
        ⟨⟨Collin.dual g, trivial⟩, Or.inr ⟨l, (isElation_dual_iff g c l).mpr hgel⟩⟩
      have hgd1 : gd ≠ 1 := fun h =>
        hg (Collin.dual.injective ((congr_arg (fun z : elationAxisSubgroup GtopD (c : Configuration.Dual P) => z.1.1) h).trans
          (map_one Collin.dual).symm))
      have h1' : orderOf (Collin.dual g) = pc := hord_c gd hgd1
      have hpow_d : (Collin.dual g) ^ pc = 1 := h1' ▸ pow_orderOf_eq_one (Collin.dual g)
      have hpow : g ^ pc = 1 := Collin.dual.injective (by rw [map_pow, hpow_d, map_one])
      have : Fact pc.Prime := ⟨hpc⟩
      exact orderOf_eq_prime hpow hg
    obtain ⟨ga, hga1, hgael⟩ := hall_flag c a hca
    have hpa : orderOf ga = p := by
      let gaE : elationAxisSubgroup G a := ⟨⟨ga, trivial⟩, Or.inr ⟨c, hgael⟩⟩
      have hgaE : gaE ≠ 1 := fun h => hga1 (congr_arg (fun z : elationAxisSubgroup G a => z.1.1) h)
      exact hord_a gaE hgaE
    have hpc_eq : pc = p := (hord_eq_pc hga1 hgael).symm.trans hpa
    obtain ⟨gm, hgm1, hgmel⟩ := hall_flag c m hcm
    exact ⟨gm, m, hgm1, (hord_eq_pc hgm1 hgmel).trans hpc_eq, hma, hgmel⟩
  exact primePow_of_line_trans_and_elation htrans ⟨d₁, hd1a, gd1, hgd1, hed1⟩

private theorem figureC_odd_has_two_centers_imp_primePow [Finite P]
    (hax : ∀ l : L, ∃ c : P, IsInvHomCenter c l)
    (hcent : ∀ c : P, ∃ a : L, IsInvHomCenter c a)
    (hno_fixL : ∀ l : L, ∃ g : Collin P L, g • l ≠ l)
    (hno_fixP : ∀ p : P, ∃ g : Collin P L, g • p ≠ p)
    (htwo : ∃ (l : L) (c₁ c₂ : P), c₁ ≠ c₂ ∧ IsInvHomCenter c₁ l ∧ IsInvHomCenter c₂ l) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ ProjectivePlane.order P L = p ^ r := by
  by_cases h3 : ∃ (l : L) (c₁ c₂ c₃ : P) (h12 : c₁ ≠ c₂),
      IsInvHomCenter c₁ l ∧ IsInvHomCenter c₂ l ∧ IsInvHomCenter c₃ l ∧ c₃ ∉ mkLine (L := L) h12
  · obtain ⟨l₁, c₁, c₂, c₃, hc12, h1, h2, h3', hnot⟩ := h3
    exact figureC_odd_c2 hax hcent hno_fixL hno_fixP hc12 h1 h2 h3' hnot
  · push Not at h3
    obtain ⟨l, c₁, c₂, hc12, h1, h2⟩ := htwo
    exact figureC_odd_c1 hcent (fun l' a b c ha hb hc hab => h3 l' a b c hab ha hb hc) hc12 h1 h2

end OWFigureC

theorem figureC_persp_imp_primePow {P L : Type u} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P]
    (hC : ∀ (A B : P) (l : L), A ≠ B → A ∈ l → B ∉ l →
      ∃ g : Collin P L, g ≠ 1 ∧ g * g = 1 ∧ (∃ c a, IsPersp g c a) ∧
        g • A = A ∧ g • B = B ∧ g • l = l) :
    ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ Configuration.ProjectivePlane.order P L = p ^ r := by
  by_cases hev : Even (ProjectivePlane.order P L)
  · exact figureC_even_imp_primePow hC hev
  · have : Finite L := finite_L (P := P)
    have hax := figureC_odd_every_axis hC hev
    have hcent := figureC_odd_every_center hC hev
    by_cases hfixL : ∃ l₀ : L, ∀ g : Collin P L, g • l₀ = l₀
    · obtain ⟨l₀, hl₀⟩ := hfixL
      exact figureC_odd_fixed_line_imp_primePow hcent hl₀
    · by_cases hfixP : ∃ p₀ : P, ∀ g : Collin P L, g • p₀ = p₀
      · obtain ⟨p₀, hp₀⟩ := hfixP
        let p₀' : Configuration.Dual P := p₀
        have hodd_d : ¬ Even (ProjectivePlane.order (Configuration.Dual L) (Configuration.Dual P)) := by
          rw [order_dual]; exact hev
        have hcent_d := figureC_odd_every_center
          (P := Configuration.Dual L) (L := Configuration.Dual P) (figureC_dual hC) hodd_d
        have hfix_d : ∀ g : Collin (Configuration.Dual L) (Configuration.Dual P),
            g • p₀' = p₀' := fun g => hp₀ (Collin.dual.symm g)
        obtain ⟨p, r, hp, hr_pos, hr⟩ := figureC_odd_fixed_line_imp_primePow
          (P := Configuration.Dual L) (L := Configuration.Dual P) hcent_d hfix_d
        rw [order_dual] at hr
        exact ⟨p, r, hp, hr_pos, hr⟩
      · push Not at hfixL hfixP
        rcases figureC_odd_stmt1 hax hcent with htwoP | htwoL
        · exact figureC_odd_has_two_centers_imp_primePow hax hcent hfixL hfixP htwoP
        · have hodd_d : ¬ Even (ProjectivePlane.order (Configuration.Dual L) (Configuration.Dual P)) := by
            rw [order_dual]; exact hev
          have hax_d := figureC_odd_every_axis
            (P := Configuration.Dual L) (L := Configuration.Dual P) (figureC_dual hC) hodd_d
          have hcent_d := figureC_odd_every_center
            (P := Configuration.Dual L) (L := Configuration.Dual P) (figureC_dual hC) hodd_d
          have hnoL_d : ∀ l : Configuration.Dual P,
              ∃ g : Collin (Configuration.Dual L) (Configuration.Dual P), g • l ≠ l := fun p => by
            obtain ⟨g, hg⟩ := hfixP p
            exact ⟨Collin.dual g, hg⟩
          have hnoP_d : ∀ p : Configuration.Dual L,
              ∃ g : Collin (Configuration.Dual L) (Configuration.Dual P), g • p ≠ p := fun l => by
            obtain ⟨g, hg⟩ := hfixL l
            exact ⟨Collin.dual g, hg⟩
          have htwo_d : ∃ (l : Configuration.Dual P) (c₁ c₂ : Configuration.Dual L),
              c₁ ≠ c₂ ∧ IsInvHomCenter c₁ l ∧ IsInvHomCenter c₂ l := by
            obtain ⟨c, l₁, l₂, hl12, ⟨g₁, hg1, hg12, hh1⟩, ⟨g₂, hg2, hg22, hh2⟩⟩ := htwoL
            refine ⟨c, l₁, l₂, hl12,
              ⟨Collin.dual g₁,
                fun h => hg1 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)),
                by rw [← map_mul, hg12, map_one], (isHomology_dual_iff g₁ c l₁).mpr hh1⟩,
              ⟨Collin.dual g₂,
                fun h => hg2 (Collin.dual.injective (h.trans (map_one Collin.dual).symm)),
                by rw [← map_mul, hg22, map_one], (isHomology_dual_iff g₂ c l₂).mpr hh2⟩⟩
          obtain ⟨p, r, hp, hr_pos, hr⟩ := figureC_odd_has_two_centers_imp_primePow
            (P := Configuration.Dual L) (L := Configuration.Dual P)
            hax_d hcent_d hnoL_d hnoP_d htwo_d
          rw [order_dual] at hr
          exact ⟨p, r, hp, hr_pos, hr⟩

-- END OW_PART1

-- BEGIN OW_PART2

section OWPart2

/-! #### Group & Cardinality Helpers -/

private theorem ow_set_eq_of_card_le {α : Type*} [Finite α] {s t : Set α}
    (hsub : s ⊆ t) (hle : Nat.card t ≤ Nat.card s) : s = t := by
  cases nonempty_fintype α
  refine Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub) ?_)
  rwa [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

private theorem ow_eq_or_eq_card_two {α : Type*} [Finite α] {a b : α}
    (hcard : Nat.card α = 2) (hab : a ≠ b) (x : α) : x = a ∨ x = b := by
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card] at hcard
  have heq : ({a, b} : Finset α) = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_pair hab, Finset.card_univ, hcard])
  simpa using (heq ▸ Finset.mem_univ x : x ∈ ({a, b} : Finset α))

private theorem ow_card_dvd_le {α : Type*} [Group α] {H₁ H₂ : Subgroup α} (hle : H₁ ≤ H₂) :
    Nat.card H₁ ∣ Nat.card H₂ := by
  rw [Nat.card_congr (⟨fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩,
    fun _ => rfl, fun _ => rfl⟩ : H₁ ≃ (H₁.subgroupOf H₂ : Subgroup H₂))]
  exact Subgroup.card_subgroup_dvd_card _

private theorem ow_orbit_stab {α : Type*} [Group α] [Finite α]
    {X : Type*} [MulAction α X] [Finite X] (H : Subgroup α) (x : X) :
    Nat.card (MulAction.orbit H x) *
      Nat.card (H ⊓ MulAction.stabilizer α x : Subgroup α) = Nat.card H := by
  let S : Subgroup H := MulAction.stabilizer H x
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x),
    ← Nat.card_congr (⟨fun g => ⟨g.1.1, g.1.2, g.2⟩, fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : S ≃ (H ⊓ MulAction.stabilizer α x : Subgroup α))]
  exact Subgroup.index_mul_card S

private theorem ow_card_range_mul_ker {α β : Type*} [Group α] [Group β] (f : α →* β) :
    Nat.card f.range * Nat.card f.ker = Nat.card α := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact Subgroup.index_mul_card f.ker

private theorem ow_central_prime_order {α : Type*} [Group α] [Finite α] {p : ℕ}
    (hp : Nat.Prime p) (hP : IsPGroup p α) (hgt : 1 < Nat.card α) :
    ∃ z : α, z ∈ Subgroup.center α ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card] at hgt
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hgt
  have : Nontrivial (Subgroup.center α) := hP.center_nontrivial
  cases nonempty_fintype (Subgroup.center α)
  have hZgt : 1 < Fintype.card (Subgroup.center α) := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hdvd : p ∣ Fintype.card (Subgroup.center α) := by
    rw [← Nat.card_eq_fintype_card]
    exact (hP.to_subgroup _).card_eq_or_dvd.resolve_left (by rw [Nat.card_eq_fintype_card]; omega)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hdvd
  exact ⟨z.1, z.2, hz ▸ orderOf_injective (Subgroup.center α).subtype Subtype.val_injective z⟩

private theorem ow_index_two_over {α : Type*} [Group α] [Finite α] {Φ Λ : Subgroup α}
    (hΦΛ : Φ ≤ Λ) (hcard : Nat.card Φ < Nat.card Λ) (hΛ : IsPGroup 2 Λ) :
    ∃ Φ' : Subgroup α, Φ ≤ Φ' ∧ Φ' ≤ Λ ∧
      (∀ x ∈ Φ', ∀ y ∈ Φ, x * y * x⁻¹ ∈ Φ) ∧ Nat.card Φ' = 2 * Nat.card Φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Φ₀ : Subgroup Λ := Φ.subgroupOf Λ
  have hΦ₀_card : Nat.card Φ₀ = Nat.card Φ := Nat.card_congr
    ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hΦΛ x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hΦ₀_lt : Φ₀ < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have := htop ▸ (Nat.card_congr Subgroup.topEquiv.toEquiv : Nat.card (⊤ : Subgroup Λ) = Nat.card Λ)
    omega
  have : Group.IsNilpotent Λ := hΛ.isNilpotent
  have hN_gt : Φ₀ < Subgroup.normalizer (Φ₀ : Set Λ) :=
    Group.normalizerCondition_of_isNilpotent Φ₀ hΦ₀_lt
  let N : Subgroup Λ := Subgroup.normalizer (Φ₀ : Set Λ)
  let K : Subgroup N := Φ₀.subgroupOf N
  have : K.Normal := Subgroup.normal_in_normalizer
  have hK_card : Nat.card K = Nat.card Φ := Nat.card_congr
    ⟨fun x => ⟨x.1.1.1, x.2⟩, fun x => ⟨⟨⟨x.1, hΦΛ x.2⟩, Subgroup.le_normalizer x.2⟩, x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have : Nontrivial (N ⧸ K) := by
    obtain ⟨w, hwN, hwΦ⟩ : ∃ w : Λ, w ∈ N ∧ w ∉ Φ₀ := by
      by_contra h; push Not at h; exact hN_gt.not_ge h
    exact ⟨⟨QuotientGroup.mk ⟨w, hwN⟩, 1, fun h => hwΦ ((QuotientGroup.eq_one_iff (N := K) _).mp h)⟩⟩
  cases nonempty_fintype (N ⧸ K)
  have hQgt : 1 < Fintype.card (N ⧸ K) := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hdvd : 2 ∣ Fintype.card (N ⧸ K) := by
    rw [← Nat.card_eq_fintype_card]
    exact ((hΛ.to_subgroup N).to_quotient K).card_eq_or_dvd.resolve_left
      (by rw [Nat.card_eq_fintype_card]; omega)
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card 2 hdvd
  let C : Subgroup (N ⧸ K) := Subgroup.zpowers q
  let π : N →* N ⧸ K := QuotientGroup.mk' K
  let M : Subgroup N := C.comap π
  let f : M →* C :=
    ⟨⟨fun x => ⟨π x.1, x.2⟩, Subtype.ext (map_one π)⟩, fun x y => Subtype.ext (map_mul π x.1 y.1)⟩
  have hf_surj : Function.Surjective f := fun ⟨c, hc⟩ => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective K c
    exact ⟨⟨n, by change π n ∈ C; rwa [hn]⟩, Subtype.ext hn⟩
  have hfrange : Nat.card f.range = 2 := by
    rw [Nat.card_congr (⟨fun x => x.1, fun c => ⟨c, hf_surj c⟩, fun _ => rfl, fun _ => rfl⟩ : f.range ≃ C),
      Nat.card_zpowers, hq]
  have hfker : Nat.card f.ker = Nat.card Φ := by
    rw [Nat.card_congr (⟨fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff (N := K) x.1.1).mp (congr_arg Subtype.val x.2)⟩,
      fun k => ⟨⟨k.1, by
          change π k.1 ∈ C
          have h1 : π k.1 = 1 := (QuotientGroup.eq_one_iff (N := K) k.1).mpr k.2
          rw [h1]; exact C.one_mem⟩,
        Subtype.ext ((QuotientGroup.eq_one_iff (N := K) k.1).mpr k.2)⟩,
      fun _ => rfl, fun _ => rfl⟩ : f.ker ≃ K), hK_card]
  have hM_card : Nat.card M = 2 * Nat.card Φ := by
    have hmul := ow_card_range_mul_ker f; rw [hfrange, hfker] at hmul; exact hmul.symm
  let Φ' : Subgroup α := (M.map N.subtype).map Λ.subtype
  refine ⟨Φ', ?_, fun _ ⟨u, _, h⟩ => h ▸ u.2, ?_, ?_⟩
  · intro y hy
    refine ⟨⟨y, hΦΛ hy⟩, ⟨⟨⟨y, hΦΛ hy⟩, Subgroup.le_normalizer (show (⟨y, hΦΛ hy⟩ : Λ) ∈ Φ₀ from hy)⟩, ?_, rfl⟩, rfl⟩
    change π ⟨⟨y, hΦΛ hy⟩, _⟩ ∈ C
    have h1 : π ⟨⟨y, hΦΛ hy⟩, Subgroup.le_normalizer (show (⟨y, hΦΛ hy⟩ : Λ) ∈ Φ₀ from hy)⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := K) _).mpr hy
    rw [h1]; exact C.one_mem
  · rintro x ⟨_, ⟨n, _, rfl⟩, rfl⟩ y hy
    exact ((Subgroup.mem_normalizer_iff.mp (n.2 : n.1 ∈ Subgroup.normalizer (Φ₀ : Set Λ))) ⟨y, hΦΛ hy⟩).mp hy
  · rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ Λ.subtype Subtype.val_injective).toEquiv,
      ← Nat.card_congr (Subgroup.equivMapOfInjective _ N.subtype Subtype.val_injective).toEquiv, hM_card]

private theorem ow_le_sylow_strict {α : Type*} [Group α] [Finite α] {p : ℕ}
    (hp : Nat.Prime p) {Φ H : Subgroup α} (hΦH : Φ ≤ H) (hΦ : IsPGroup p Φ)
    (hdvd : p * Nat.card Φ ∣ Nat.card H) :
    ∃ Λ : Subgroup α, Φ ≤ Λ ∧ Λ ≤ H ∧ IsPGroup p Λ ∧ Nat.card Φ < Nat.card Λ := by
  have : Fact p.Prime := ⟨hp⟩
  let Φ₀ : Subgroup H := Φ.subgroupOf H
  have hΦ₀ : IsPGroup p Φ₀ := hΦ.of_equiv
    { toFun := fun x => ⟨⟨x.1, hΦH x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  obtain ⟨S, hle⟩ := hΦ₀.exists_le_sylow
  obtain ⟨u, hu⟩ := (IsPGroup.iff_card (p := p)).mp hΦ
  have hle_fac : u + 1 ≤ (Nat.card H).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by rw [pow_succ', ← hu]; exact hdvd)
  refine ⟨(S : Subgroup H).map H.subtype, fun x hx => ⟨⟨x, hΦH hx⟩, hle hx, rfl⟩,
    fun _ ⟨u, _, h⟩ => h ▸ u.2, S.isPGroup'.map H.subtype, ?_⟩
  rw [← Nat.card_congr (Subgroup.equivMapOfInjective (S : Subgroup H) H.subtype Subtype.val_injective).toEquiv,
    Sylow.card_eq_multiplicity S, hu]
  exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self u)).trans_le (Nat.pow_le_pow_right hp.pos hle_fac)

/-! #### Projective Plane Helpers & Ostrom–Wagner Lemmas 2 & 3 -/

section PlaneStabilizers

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

private def stabP (G : Subgroup (Collin P L)) (A : P) := G ⊓ MulAction.stabilizer (Collin P L) A
private def stabL (G : Subgroup (Collin P L)) (l : L) := G ⊓ MulAction.stabilizer (Collin P L) l
private def stabPP (G : Subgroup (Collin P L)) (A B : P) := stabP G A ⊓ MulAction.stabilizer (Collin P L) B
private def stabPL (G : Subgroup (Collin P L)) (B : P) (l : L) := stabP G B ⊓ MulAction.stabilizer (Collin P L) l
private def stabPPL (G : Subgroup (Collin P L)) (A B : P) (l : L) := stabPP G A B ⊓ MulAction.stabilizer (Collin P L) l
private def stabLL (G : Subgroup (Collin P L)) (l m : L) := stabL G l ⊓ MulAction.stabilizer (Collin P L) m

private theorem ow_order_eq_of_equiv {P₁ L₁ P₂ L₂ : Type u} [Membership P₁ L₁] [Membership P₂ L₂]
    [Finite P₁] [Finite P₂] (inst₁ : ProjectivePlane P₁ L₁) (inst₂ : ProjectivePlane P₂ L₂)
    (eP : P₁ ≃ P₂) :
    @ProjectivePlane.order P₁ L₁ _ inst₁ = @ProjectivePlane.order P₂ L₂ _ inst₂ := by
  have : Finite L₁ := @finite_L P₁ L₁ _ inst₁ _
  have : Finite L₂ := @finite_L P₂ L₂ _ inst₂ _
  cases nonempty_fintype P₁; cases nonempty_fintype L₁
  cases nonempty_fintype P₂; cases nonempty_fintype L₂
  have h1 := @ProjectivePlane.card_points P₁ L₁ _ inst₁ _ _
  have h2 := @ProjectivePlane.card_points P₂ L₂ _ inst₂ _ _
  have h3 : Fintype.card P₁ = Fintype.card P₂ := Fintype.card_congr eP
  nlinarith

private theorem ow_order_dual [Finite P] :
    ProjectivePlane.order (Configuration.Dual L) (Configuration.Dual P) = ProjectivePlane.order P L := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P; cases nonempty_fintype L
  have h1 := ProjectivePlane.card_points (Configuration.Dual L) (Configuration.Dual P)
  have h2 := ProjectivePlane.card_points P L
  have h3 : Fintype.card (Configuration.Dual L) = Fintype.card P :=
    (ProjectivePlane.card_points_eq_card_lines P L).symm
  nlinarith

private theorem ow_card_points_ne [Finite P] (c : P) :
    Nat.card ({p : P | p ≠ c} : Set P) = ProjectivePlane.order P L * (ProjectivePlane.order P L + 1) := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {p : P // p ≠ c} = _
  have h1 : Fintype.card {p : P // p = c} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨c, rfl⟩, fun ⟨_, hy⟩ => Subtype.ext hy⟩
  rw [Fintype.card_subtype_compl (fun p : P => p = c), h1, ProjectivePlane.card_points P L]
  have := ProjectivePlane.one_lt_order P L
  zify [show 1 ≤ ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 by omega]; ring

private theorem ow_card_line_ne [Finite P] (l : L) {c : P} (hcl : c ∈ l) :
    Nat.card ({p : P | p ∈ l ∧ p ≠ c} : Set P) = ProjectivePlane.order P L := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {p : P // p ∈ l ∧ p ≠ c} = _
  have h1 : Finset.univ.filter (fun p : P => p ∈ l ∧ p ≠ c) = (Finset.univ.filter (· ∈ l)).erase c := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
  have hcard : (Finset.univ.filter (· ∈ l)).card = ProjectivePlane.order P L + 1 := by
    rw [← Fintype.card_subtype, card_points_on_line l]
  rw [Fintype.card_subtype, h1,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩), hcard]
  omega

private theorem ow_card_line_ne_two [Finite P] (l : L) {c r : P}
    (hcl : c ∈ l) (hrl : r ∈ l) (hcr : c ≠ r) :
    Nat.card {p : P // p ∈ l ∧ p ≠ c ∧ p ≠ r} = ProjectivePlane.order P L - 1 := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card]
  let s1 : Finset P := Finset.univ.filter (· ∈ l)
  have h1 : Finset.univ.filter (fun p : P => p ∈ l ∧ p ≠ c ∧ p ≠ r) = (s1.erase c).erase r := by
    ext p; simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
  have hc := Finset.card_erase_add_one (show c ∈ s1 from Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcl⟩)
  have hr := Finset.card_erase_add_one (show r ∈ s1.erase c from
    Finset.mem_erase.mpr ⟨hcr.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrl⟩⟩)
  have hcard : s1.card = ProjectivePlane.order P L + 1 := by
    rw [← Fintype.card_subtype, card_points_on_line l]
  rw [Fintype.card_subtype, h1]; omega

theorem antiFlagTrans_flagTrans [Finite P] (G : Subgroup (Collin P L))
    (hG : IsAntiFlagTrans G) (A : P) (l : L) (B : P) (m : L)
    (hAl : A ∈ l) (hBm : B ∈ m) :
    ∃ g ∈ G, g • A = B ∧ g • l = m := by
  have h2P := antiFlagTrans_imp_twoTransP G hG
  obtain ⟨a₁, a₂, ha12, ha1, ha2⟩ := line_exists_two_points (P := P) l
  obtain ⟨A', hA'l, hAA'⟩ : ∃ A', A' ∈ l ∧ A ≠ A' :=
    if h : a₁ = A then ⟨a₂, ha2, h ▸ ha12⟩ else ⟨a₁, ha1, Ne.symm h⟩
  obtain ⟨b₁, b₂, hb12, hb1, hb2⟩ := line_exists_two_points (P := P) m
  obtain ⟨B', hB'm, hBB'⟩ : ∃ B', B' ∈ m ∧ B ≠ B' :=
    if h : b₁ = B then ⟨b₂, hb2, h ▸ hb12⟩ else ⟨b₁, hb1, Ne.symm h⟩
  obtain ⟨g, hg, hgA, hgA'⟩ := h2P A A' B B' hAA' hBB'
  exact ⟨g, hg, hgA, (eq_or_eq (hgA ▸ (g.smul_mem_smul A l).mpr hAl)
    (hgA' ▸ (g.smul_mem_smul A' l).mpr hA'l) hBm hB'm).resolve_left hBB'⟩

private theorem ow_card_stabs_primal [Finite P] (G : Subgroup (Collin P L))
    (hG : IsAntiFlagTrans G) :
    ∃ k : ℕ, 0 < k ∧
      let n := ProjectivePlane.order P L
      Nat.card G = (n ^ 2 + n + 1) * n ^ 2 * (n + 1) * k ∧
      (∀ A B : P, A ≠ B → Nat.card (stabPP G A B) = n * k) ∧
      (∀ A B : P, ∀ l : L, A ≠ B → A ∈ l → B ∉ l → Nat.card (stabPPL G A B l) = k) := by
  have : Finite L := finite_L (P := P)
  cases nonempty_fintype P; cases nonempty_fintype L
  let n := ProjectivePlane.order P L
  have hn_gt : 1 < n := ProjectivePlane.one_lt_order P L
  have h2P := antiFlagTrans_imp_twoTransP G hG
  have hG_A : ∀ A : P, (n ^ 2 + n + 1) * Nat.card (stabP G A) = Nat.card G := fun A => by
    have horb : MulAction.orbit G A = Set.univ := by
      ext B; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      by_cases hAB : A = B
      · exact ⟨1, by simp [hAB]⟩
      · obtain ⟨g, hg, h1, _⟩ := h2P A B B A hAB (Ne.symm hAB); exact ⟨⟨g, hg⟩, h1⟩
    have hc : Nat.card (MulAction.orbit G A) = n ^ 2 + n + 1 := by
      rw [horb, Nat.card_congr (Equiv.Set.univ P), Nat.card_eq_fintype_card]
      exact ProjectivePlane.card_points P L
    have hos := ow_orbit_stab G A; rwa [hc] at hos
  have hG_AB : ∀ A B : P, A ≠ B → n * (n + 1) * Nat.card (stabPP G A B) = Nat.card (stabP G A) := by
    intro A B hAB
    have horb : MulAction.orbit (stabP G A) B = {C : P | C ≠ A} := by
      ext C; simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨⟨g, _, hgA⟩, h⟩ hCA => hAB (g.toP.injective (hgA.trans (h.trans hCA).symm)),
        fun hCA => by obtain ⟨g, hg, h1, h2⟩ := h2P A B A C hAB hCA.symm; exact ⟨⟨g, hg, h1⟩, h2⟩⟩
    have hc : Nat.card (MulAction.orbit (stabP G A) B) = n * (n + 1) := horb ▸ ow_card_points_ne A
    have hos := ow_orbit_stab (stabP G A) B; rwa [hc] at hos
  have hG_Bl : ∀ B : P, ∀ l : L, B ∉ l → n ^ 2 * Nat.card (stabPL G B l) = Nat.card (stabP G B) := by
    intro B l hBl
    have horb : MulAction.orbit (stabP G B) l = {m : L | B ∉ m} := by
      ext m; simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨⟨g, _, hgB⟩, h⟩ hBm => hBl ((g.smul_mem_smul B l).mp (h ▸ hgB.symm ▸ hBm)),
        fun hBm => by obtain ⟨g, hg, h1, h2⟩ := hG B l B m hBl hBm; exact ⟨⟨g, hg, h1⟩, h2⟩⟩
    have hc : Nat.card (MulAction.orbit (stabP G B) l) = n ^ 2 := by
      rw [horb, Nat.card_eq_fintype_card]
      exact (card_points_not_mem (P := Configuration.Dual L) (L := Configuration.Dual P) B).trans
        (by rw [ow_order_dual])
    have hos := ow_orbit_stab (stabP G B) l; rwa [hc] at hos
  obtain ⟨A₀, B₀, _, _, l₀, _, hA₀l₀, _, _, hB₀l₀, _, _, _, _⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have hcop : Nat.Coprime (n ^ 2) (n + 1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).pow_left 2
  obtain ⟨k, hk⟩ : n ^ 2 * (n + 1) ∣ Nat.card (stabP G A₀) := hcop.mul_dvd_of_dvd_of_dvd
    (hG_Bl A₀ l₀ hA₀l₀ ▸ dvd_mul_right _ _)
    (hG_AB A₀ B₀ (fun h => hA₀l₀ (h ▸ hB₀l₀)) ▸ ⟨n * Nat.card (stabPP G A₀ B₀), by ring⟩)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 =>
    (Nat.card_pos (α := stabP G A₀)).ne' (by rw [hk, hk0, mul_zero])
  have hcardG : Nat.card G = (n ^ 2 + n + 1) * n ^ 2 * (n + 1) * k := by rw [← hG_A A₀, hk]; ring
  have hcardA : ∀ A : P, Nat.card (stabP G A) = n ^ 2 * (n + 1) * k := fun A => by
    have h1 := hG_A A; rw [hcardG] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n ^ 2 + n + 1) (by linear_combination h1)
  have hcardAB : ∀ A B : P, A ≠ B → Nat.card (stabPP G A B) = n * k := fun A B hAB => by
    have h1 := hG_AB A B hAB; rw [hcardA A] at h1
    have hpos : 0 < n * (n + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.eq_of_mul_eq_mul_left hpos (by linear_combination h1)
  have hcardBl : ∀ B : P, ∀ l : L, B ∉ l → Nat.card (stabPL G B l) = (n + 1) * k := fun B l hBl => by
    have h1 := hG_Bl B l hBl; rw [hcardA B] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < n ^ 2) (by linear_combination h1)
  refine ⟨k, hk_pos, hcardG, hcardAB, fun A B l hAB hAl hBl => ?_⟩
  have hdk : Nat.card (stabPPL G A B l) ∣ k := by
    have hg := Nat.dvd_gcd (hcardAB A B hAB ▸ ow_card_dvd_le (H₁ := stabPPL G A B l) (H₂ := stabPP G A B) inf_le_left)
      (hcardBl B l hBl ▸ ow_card_dvd_le (H₁ := stabPPL G A B l) (H₂ := stabPL G B l)
        fun _ ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩)
    rwa [Nat.gcd_mul_right, (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).gcd_eq_one,
      one_mul] at hg
  have horb_sub : MulAction.orbit (stabPP G A B) l ⊆ {m : L | A ∈ m ∧ m ≠ mkLine (L := L) hAB} := by
    rintro m ⟨⟨g, ⟨_, hgA⟩, hgB⟩, rfl⟩
    have hgA' : g • A = A := hgA; have hgB' : g • B = B := hgB
    change A ∈ g • l ∧ g • l ≠ mkLine (L := L) hAB
    refine ⟨by have := (g.smul_mem_smul A l).mpr hAl; rwa [hgA'] at this, fun heq => hBl ?_⟩
    exact (g.smul_mem_smul B l).mp (by rw [hgB', heq]; exact (mkLine_ax hAB).2)
  have hs_le : Nat.card (MulAction.orbit (stabPP G A B) l) ≤ n := by
    have hle : Nat.card (MulAction.orbit (stabPP G A B) l) ≤
        Nat.card ({m : L | A ∈ m ∧ m ≠ mkLine (L := L) hAB} : Set L) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective
        (fun x : MulAction.orbit (stabPP G A B) l =>
          (⟨x.1, horb_sub x.2⟩ : ({m : L | A ∈ m ∧ m ≠ mkLine (L := L) hAB} : Set L)))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    have hc : Nat.card ({m : L | A ∈ m ∧ m ≠ mkLine (L := L) hAB} : Set L) = n := by
      dsimp only [n]; rw [← ow_order_dual (P := P) (L := L)]
      exact @ow_card_line_ne (Configuration.Dual L) (Configuration.Dual P) _ _ _ A _ (mkLine_ax hAB).1
    omega
  have hos : Nat.card (MulAction.orbit (stabPP G A B) l) * Nat.card (stabPPL G A B l) = n * k :=
    hcardAB A B hAB ▸ ow_orbit_stab (stabPP G A B) l
  obtain ⟨r, hr⟩ := hdk
  have hd_pos : 0 < Nat.card (stabPPL G A B l) := Nat.card_pos
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hk_pos.ne' (by rw [hr, hr0, mul_zero])
  have hs_eq : Nat.card (MulAction.orbit (stabPP G A B) l) = n * r :=
    Nat.eq_of_mul_eq_mul_right hd_pos (by rw [hr] at hos; linear_combination hos)
  have hr1 : r = 1 := by nlinarith
  rw [hr, hr1, mul_one]

private theorem ow_card_stabs [Finite P] (G : Subgroup (Collin P L)) (hG : IsAntiFlagTrans G) :
    ∃ k : ℕ, 0 < k ∧
      let n := ProjectivePlane.order P L
      Nat.card G = (n ^ 2 + n + 1) * n ^ 2 * (n + 1) * k ∧
      (∀ A B : P, ∀ l : L, A ≠ B → A ∈ l → B ∉ l → Nat.card (stabPPL G A B l) = k) ∧
      (∀ l m : L, l ≠ m → Nat.card (stabLL G l m) = n * k) := by
  have : Finite L := finite_L (P := P)
  obtain ⟨k, hk_pos, hcardG, _, hcardABl⟩ := ow_card_stabs_primal G hG
  let Gd := G.map Collin.dual.toMonoidHom
  obtain ⟨kd, _, hcardGd, hcardLLd, _⟩ :=
    @ow_card_stabs_primal (Configuration.Dual L) (Configuration.Dual P) _ _ _ Gd (isAntiFlagTrans_dual G hG)
  have hkd : kd = k := by
    have hGd : Nat.card Gd = Nat.card G :=
      (Nat.card_congr (Subgroup.equivMapOfInjective G Collin.dual.toMonoidHom Collin.dual.injective).toEquiv).symm
    rw [hGd, hcardG, ow_order_dual] at hcardGd
    have := ProjectivePlane.one_lt_order P L
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hcardGd.symm
  refine ⟨k, hk_pos, hcardG, hcardABl, fun l m hlm => ?_⟩
  have e : stabLL G l m ≃ @stabPP (Configuration.Dual L) (Configuration.Dual P) _ Gd l m :=
    { toFun := fun g => ⟨Collin.dual g.1, ⟨⟨g.1, g.2.1.1, rfl⟩, g.2.1.2⟩, g.2.2⟩
      invFun := fun g => ⟨Collin.dual.symm g.1,
        ⟨by
          rcases g.2.1.1 with ⟨x, hx, hxd⟩
          have : Collin.dual.symm g.1 = x := by rw [← hxd]; exact Collin.dual.symm_apply_apply x
          exact this ▸ hx,
         g.2.1.2⟩, g.2.2⟩
      left_inv := fun g => Subtype.ext (Collin.dual.symm_apply_apply g.1)
      right_inv := fun g => Subtype.ext (Collin.dual.apply_symm_apply g.1) }
  rw [Nat.card_congr e, hcardLLd l m hlm, ow_order_dual, hkd]

end PlaneStabilizers

/-! #### Fixed Subplanes of Subgroups & Restriction Homomorphisms -/

section FixedSubplanes

def FixP_sub {P L : Type u} [Membership P L] (Φ : Subgroup (Collin P L)) : Type u :=
  {p : P // ∀ g ∈ Φ, g • p = p}

def FixL_sub {P L : Type u} [Membership P L] (Φ : Subgroup (Collin P L)) : Type u :=
  {l : L // ∀ g ∈ Φ, g • l = l}

instance instMemFixSub {P L : Type u} [Membership P L] (Φ : Subgroup (Collin P L)) :
    Membership (FixP_sub Φ) (FixL_sub Φ) := ⟨fun l p => p.1 ∈ l.1⟩

@[simp]
theorem mem_fixSub_iff {P L : Type u} [Membership P L] {Φ : Subgroup (Collin P L)}
    {p : FixP_sub Φ} {l : FixL_sub Φ} : p ∈ l ↔ p.1 ∈ l.1 := Iff.rfl

instance instFiniteFixPSub {P L : Type u} [Membership P L] [Finite P]
    (Φ : Subgroup (Collin P L)) : Finite (FixP_sub Φ) := Subtype.finite

instance instFiniteFixLSub {P L : Type u} [Membership P L] [Finite L]
    (Φ : Subgroup (Collin P L)) : Finite (FixL_sub Φ) := Subtype.finite

private noncomputable abbrev ow_plane_of_equiv
    {P₁ L₁ P₂ L₂ : Type u} [Membership P₁ L₁] [Membership P₂ L₂]
    (inst : ProjectivePlane P₁ L₁) (eP : P₁ ≃ P₂) (eL : L₁ ≃ L₂)
    (hmem : ∀ p l, p ∈ l ↔ eP p ∈ eL l) : ProjectivePlane P₂ L₂ := by
  have hmem' : ∀ (p : P₂) (l : L₂), p ∈ l ↔ eP.symm p ∈ eL.symm l := fun p l => by
    simpa using (hmem (eP.symm p) (eL.symm l)).symm
  refine
    { exists_point := fun l => let ⟨p, hp⟩ := inst.exists_point (eL.symm l)
        ⟨eP p, fun h => hp (by simpa using (hmem' (eP p) l).mp h)⟩
      exists_line := fun p => let ⟨l, hl⟩ := inst.exists_line (eP.symm p)
        ⟨eL l, fun h => hl (by simpa using (hmem' p (eL l)).mp h)⟩
      eq_or_eq := fun h1 h2 h3 h4 =>
        (inst.eq_or_eq ((hmem' _ _).mp h1) ((hmem' _ _).mp h2)
          ((hmem' _ _).mp h3) ((hmem' _ _).mp h4)).imp
          (fun h => eP.symm.injective h) (fun h => eL.symm.injective h)
      mkPoint := fun hl => eP (inst.mkPoint (eL.symm.injective.ne hl))
      mkPoint_ax := fun hl =>
        let h := inst.mkPoint_ax (eL.symm.injective.ne hl)
        ⟨(hmem' _ _).mpr (by simpa using h.1), (hmem' _ _).mpr (by simpa using h.2)⟩
      mkLine := fun hp => eL (inst.mkLine (eP.symm.injective.ne hp))
      mkLine_ax := fun hp =>
        let h := inst.mkLine_ax (eP.symm.injective.ne hp)
        ⟨(hmem' _ _).mpr (by simpa using h.1), (hmem' _ _).mpr (by simpa using h.2)⟩
      exists_config :=
        let ⟨p₁, p₂, p₃, l₁, l₂, l₃, h12, h13, h21, h22, h23, h31, h32, h33⟩ := inst.exists_config
        ⟨eP p₁, eP p₂, eP p₃, eL l₁, eL l₂, eL l₃,
          mt (hmem _ _).mpr h12, mt (hmem _ _).mpr h13, mt (hmem _ _).mpr h21,
          (hmem _ _).mp h22, (hmem _ _).mp h23, mt (hmem _ _).mpr h31,
          (hmem _ _).mp h32, mt (hmem _ _).mpr h33⟩ }

def restrictCollin {P L : Type u} [Membership P L]
    (Φ Φ' : Subgroup (Collin P L)) (hnorm : ∀ x ∈ Φ', ∀ y ∈ Φ, x * y * x⁻¹ ∈ Φ) :
    Φ' →* Collin (FixP_sub Φ) (FixL_sub Φ) where
  toFun x :=
    have hconj1 : ∀ y ∈ Φ, x.1⁻¹ * y * x.1 ∈ Φ := fun y hy => by
      simpa [inv_inv] using hnorm x.1⁻¹ (Φ'.inv_mem x.2) y hy
    { toP :=
        ⟨fun p => ⟨x.1 • p.1, fun y hy => by
            calc y • (x.1 • p.1) = x.1 • ((x.1⁻¹ * y * x.1) • p.1) := by simp [mul_smul]
              _ = x.1 • p.1 := by rw [p.2 _ (hconj1 y hy)]⟩,
         fun p => ⟨x.1⁻¹ • p.1, fun y hy => by
            calc y • (x.1⁻¹ • p.1) = x.1⁻¹ • ((x.1 * y * x.1⁻¹) • p.1) := by simp [mul_smul]
              _ = x.1⁻¹ • p.1 := by rw [p.2 _ (hnorm x.1 x.2 y hy)]⟩,
         fun p => Subtype.ext (inv_smul_smul x.1 p.1), fun p => Subtype.ext (smul_inv_smul x.1 p.1)⟩
      toL :=
        ⟨fun l => ⟨x.1 • l.1, fun y hy => by
            calc y • (x.1 • l.1) = x.1 • ((x.1⁻¹ * y * x.1) • l.1) := by simp [mul_smul]
              _ = x.1 • l.1 := by rw [l.2 _ (hconj1 y hy)]⟩,
         fun l => ⟨x.1⁻¹ • l.1, fun y hy => by
            calc y • (x.1⁻¹ • l.1) = x.1⁻¹ • ((x.1 * y * x.1⁻¹) • l.1) := by simp [mul_smul]
              _ = x.1⁻¹ • l.1 := by rw [l.2 _ (hnorm x.1 x.2 y hy)]⟩,
         fun l => Subtype.ext (inv_smul_smul x.1 l.1), fun l => Subtype.ext (smul_inv_smul x.1 l.1)⟩
      map_mem := fun p l => x.1.map_mem p.1 l.1 }
  map_one' := Collin.ext (Equiv.ext fun _ => Subtype.ext (one_smul _ _))
    (Equiv.ext fun _ => Subtype.ext (one_smul _ _))
  map_mul' := fun _ _ => Collin.ext (Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _))
    (Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _))

private def ow_restrict_fix {P L : Type u} [Membership P L]
    (φ : Collin P L) (Φ : Subgroup (Collin P L)) (hcomm : ∀ x ∈ Φ, x * φ = φ * x) :
    Φ →* Collin (FixP φ) (FixL φ) where
  toFun x :=
    have hci : x.1⁻¹ * φ = φ * x.1⁻¹ := by
      simpa [mul_assoc] using (congr_arg (fun t => x.1⁻¹ * t * x.1⁻¹) (hcomm x.1 x.2)).symm
    { toP := ⟨fun p => ⟨x.1 • p.1, by rw [← mul_smul, ← hcomm x.1 x.2, mul_smul, p.2]⟩,
        fun p => ⟨x.1⁻¹ • p.1, by rw [← mul_smul, ← hci, mul_smul, p.2]⟩,
        fun p => Subtype.ext (inv_smul_smul x.1 p.1), fun p => Subtype.ext (smul_inv_smul x.1 p.1)⟩
      toL := ⟨fun l => ⟨x.1 • l.1, by rw [← mul_smul, ← hcomm x.1 x.2, mul_smul, l.2]⟩,
        fun l => ⟨x.1⁻¹ • l.1, by rw [← mul_smul, ← hci, mul_smul, l.2]⟩,
        fun l => Subtype.ext (inv_smul_smul x.1 l.1), fun l => Subtype.ext (smul_inv_smul x.1 l.1)⟩
      map_mem := fun p l => x.1.map_mem p.1 l.1 }
  map_one' := Collin.ext (Equiv.ext fun _ => Subtype.ext (one_smul _ _))
    (Equiv.ext fun _ => Subtype.ext (one_smul _ _))
  map_mul' := fun _ _ => Collin.ext (Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _))
    (Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _))

private theorem ow_not_persp_of_fix_subplane {P L : Type u} [Membership P L] [ProjectivePlane P L]
    {Φ : Subgroup (Collin P L)} (inst : ProjectivePlane (FixP_sub Φ) (FixL_sub Φ))
    {φ : Collin P L} (hφΦ : φ ∈ Φ) (hφ1 : φ ≠ 1) {c : P} {a : L} : ¬ IsPersp φ c a := by
  intro hpersp
  have hex_two : ∃ x y : FixP_sub Φ, x.1 ≠ y.1 ∧ x.1 ∉ a ∧ y.1 ∉ a := by
    by_cases htwo : ∃ u v : FixP_sub Φ, u.1 ≠ v.1 ∧ u.1 ∈ a ∧ v.1 ∈ a
    · obtain ⟨u, v, huv, hua, hva⟩ := htwo
      let a' : FixL_sub Φ := ⟨a, fun g hg => by
        rw [← mkLine_eq_of_mem huv hua hva, Collin.map_mkLine]
        exact mkLine_eq_of_mem _ (by change g • u.1 ∈ _; rw [u.2 g hg]; exact (mkLine_ax huv).1)
          (by change g • v.1 ∈ _; rw [v.2 g hg]; exact (mkLine_ax huv).2)⟩
      obtain ⟨x, hxa'⟩ := inst.exists_point a'
      have hxu : x ≠ u := fun h => hxa' (h ▸ mem_fixSub_iff.mpr hua)
      let m : FixL_sub Φ := @mkLine (FixP_sub Φ) (FixL_sub Φ) _ inst.toHasLines x u hxu
      have hma' : m ≠ a' := fun h => hxa' (h ▸ (@mkLine_ax (FixP_sub Φ) (FixL_sub Φ) _ inst.toHasLines x u hxu).1)
      obtain ⟨q₁, q₂, q₃, h12, h13, h23, hq1, hq2, hq3⟩ :=
        @line_exists_three_points (FixP_sub Φ) (FixL_sub Φ) _ inst m
      have hnb : ∀ {r s : FixP_sub Φ}, r ≠ s → r ∈ m → s ∈ m → r.1 ∈ a → s.1 ∉ a :=
        fun hrs hrm hsm hra hsa => hma' ((inst.eq_or_eq hrm hsm hra hsa).resolve_left hrs)
      by_cases h1 : q₁.1 ∈ a
      · exact ⟨q₂, q₃, fun h => h23 (Subtype.ext h), hnb h12 hq1 hq2 h1, hnb h13 hq1 hq3 h1⟩
      · by_cases h2 : q₂.1 ∈ a
        · exact ⟨q₁, q₃, fun h => h13 (Subtype.ext h), h1, hnb h23 hq2 hq3 h2⟩
        · exact ⟨q₁, q₂, fun h => h12 (Subtype.ext h), h1, h2⟩
    · push Not at htwo
      obtain ⟨p₁, p₂, p₃, _, _, _, h12, _, _, h22, h23, _, h32, h33⟩ := inst.exists_config
      have hp23 : p₂.1 ≠ p₃.1 := fun h => h33 (Subtype.ext h ▸ h23)
      have hp12 : p₁.1 ≠ p₂.1 := fun h => h12 (Subtype.ext h ▸ h22)
      have hp13 : p₁.1 ≠ p₃.1 := fun h => h12 (Subtype.ext h ▸ h32)
      by_cases h1 : p₁.1 ∈ a
      · exact ⟨p₂, p₃, hp23, htwo p₁ p₂ hp12 h1, htwo p₁ p₃ hp13 h1⟩
      · by_cases h2 : p₂.1 ∈ a
        · exact ⟨p₁, p₃, hp13, h1, htwo p₂ p₃ hp23 h2⟩
        · exact ⟨p₁, p₂, hp12, h1, h2⟩
  obtain ⟨x, y, hxy, hxa, hya⟩ := hex_two
  exact hφ1 (eq_one_of_axial_and_fix_two_off hpersp.2 hxa hya hxy (x.2 φ hφΦ) (y.2 φ hφΦ))

end FixedSubplanes

/-! #### Ostrom–Wagner Theorem 6 -/

theorem two_subplane_order_pow_two : ∀ (N : ℕ) {P L : Type u} [Membership P L]
    [ProjectivePlane P L] [Finite P] (Φ : Subgroup (Collin P L)),
    Nat.card Φ ≤ N → IsPGroup 2 Φ →
    ∀ (inst : ProjectivePlane (FixP_sub Φ) (FixL_sub Φ)),
      ∃ g : ℕ, ProjectivePlane.order P L =
        (@ProjectivePlane.order (FixP_sub Φ) (FixL_sub Φ) _ inst) ^ (2 ^ g) := by
  intro N; induction N with
  | zero => intro _ _ _ _ _ Φ hle; exact absurd hle (Nat.not_le_of_gt Nat.card_pos)
  | succ N ih =>
    intro P L _ _ _ Φ hle hP inst
    have hpos : 0 < Nat.card Φ := Nat.card_pos
    by_cases h1 : Nat.card Φ = 1
    · have hall1 : ∀ g ∈ Φ, g = 1 := fun g hg => by
        cases nonempty_fintype Φ; rw [Nat.card_eq_fintype_card] at h1
        have : Subsingleton Φ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congr_arg Subtype.val (Subsingleton.elim ⟨g, hg⟩ (1 : Φ))
      exact ⟨0, by
        rw [pow_zero, pow_one]
        exact (ow_order_eq_of_equiv inst inferInstance
          ⟨Subtype.val, fun p => ⟨p, fun g hg => by rw [hall1 g hg, one_smul]⟩,
            fun _ => rfl, fun _ => rfl⟩).symm⟩
    · obtain ⟨z, hz_cent, hz_ord⟩ := ow_central_prime_order Nat.prime_two hP (by omega)
      let φ : Collin P L := z.1
      have hφ1 : φ ≠ 1 := fun h => by
        have hz1 : z = 1 := Subtype.ext h; rw [hz1, orderOf_one] at hz_ord; omega
      have hφ2 : φ * φ = 1 := congr_arg Subtype.val (show z * z = 1 by
        have := pow_orderOf_eq_one z; rwa [hz_ord, sq] at this)
      have hcomm : ∀ x ∈ Φ, x * φ = φ * x := fun x hx =>
        congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz_cent ⟨x, hx⟩)
      rcases baer_or_persp hφ1 hφ2 with ⟨_, _, hpersp⟩ | ⟨m, instB, hord, _, hm_ord, _, _⟩
      · exact False.elim (ow_not_persp_of_fix_subplane inst z.2 hφ1 hpersp)
      · let ψ := ow_restrict_fix φ Φ hcomm
        let Φ₁ := ψ.range
        have hz_ker : z ∈ ψ.ker := Collin.ext_toP (Equiv.ext fun p => Subtype.ext p.2)
        have hker_ge : 2 ≤ Nat.card ψ.ker := by
          cases nonempty_fintype ψ.ker; rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card_iff.mpr ⟨⟨z, hz_ker⟩, 1, fun h => hφ1 (congr_arg (fun t => t.1.1) h)⟩
        have hΦ₁_le : Nat.card Φ₁ ≤ N := by
          have := ow_card_range_mul_ker ψ; have : 0 < Nat.card Φ₁ := Nat.card_pos; nlinarith
        let eP : FixP_sub Φ ≃ FixP_sub Φ₁ :=
          ⟨fun p => ⟨⟨p.1, p.2 φ z.2⟩, fun _ ⟨x, hx⟩ => hx ▸ Subtype.ext (p.2 x.1 x.2)⟩,
           fun q => ⟨q.1.1, fun x hx => congr_arg Subtype.val (q.2 (ψ ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩)⟩,
           fun _ => rfl, fun _ => rfl⟩
        let eL : FixL_sub Φ ≃ FixL_sub Φ₁ :=
          ⟨fun l => ⟨⟨l.1, l.2 φ z.2⟩, fun _ ⟨x, hx⟩ => hx ▸ Subtype.ext (l.2 x.1 x.2)⟩,
           fun q => ⟨q.1.1, fun x hx => congr_arg Subtype.val (q.2 (ψ ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩)⟩,
           fun _ => rfl, fun _ => rfl⟩
        let inst₁ := ow_plane_of_equiv inst eP eL (fun _ _ => Iff.rfl)
        obtain ⟨g', hg'⟩ := @ih (FixP φ) (FixL φ) _ instB _ Φ₁ hΦ₁_le
          (hP.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective) inst₁
        exact ⟨g' + 1, by
          rw [hord, ← hm_ord, hg', (ow_order_eq_of_equiv inst inst₁ eP).symm,
            pow_succ, mul_two, pow_add]⟩

/-! #### Ostrom–Wagner Lemma 4 -/

private def IsPlanarTwoSub {P L : Type u} [Membership P L] (G Φ : Subgroup (Collin P L)) : Prop :=
  Φ ≤ G ∧ IsPGroup 2 Φ ∧ Nonempty (ProjectivePlane (FixP_sub Φ) (FixL_sub Φ))

theorem minimal_two_subplane_has_persp {P L : Type u} [Membership P L]
    [ProjectivePlane P L] [Finite P] (G : Subgroup (Collin P L)) (hG : IsAntiFlagTrans G) :
    ∃ (Φ : Subgroup (Collin P L)) (_ : IsPGroup 2 Φ)
      (_ : ProjectivePlane (FixP_sub Φ) (FixL_sub Φ)),
      ∀ (A B : FixP_sub Φ) (l : FixL_sub Φ), A ≠ B → A ∈ l → B ∉ l →
        ∃ g : Collin (FixP_sub Φ) (FixL_sub Φ),
          g ≠ 1 ∧ g * g = 1 ∧ (∃ c a, IsPersp g c a) ∧ g • A = A ∧ g • B = B ∧ g • l = l := by
  have : Finite L := finite_L (P := P)
  let n := ProjectivePlane.order P L
  obtain ⟨k, _, hcardG, hcardABl, _⟩ := ow_card_stabs G hG
  have hbot : IsPlanarTwoSub G (⊥ : Subgroup (Collin P L)) :=
    ⟨bot_le, IsPGroup.of_bot, ⟨ow_plane_of_equiv inferInstance
      ⟨fun p => ⟨p, fun g hg => by rw [Subgroup.mem_bot.mp hg, one_smul]⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
      ⟨fun l => ⟨l, fun g hg => by rw [Subgroup.mem_bot.mp hg, one_smul]⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
      (fun _ _ => Iff.rfl)⟩⟩
  have hord_ex : ∃ m, ∃ Φ, IsPlanarTwoSub G Φ ∧
      ∃ inst : ProjectivePlane (FixP_sub Φ) (FixL_sub Φ), @ProjectivePlane.order _ _ _ inst = m :=
    let ⟨i0⟩ := hbot.2.2; ⟨_, ⊥, hbot, i0, rfl⟩
  let n₀ := Nat.find hord_ex
  have hn₀_min : ∀ Φ', IsPlanarTwoSub G Φ' → ∀ i' : ProjectivePlane (FixP_sub Φ') (FixL_sub Φ'),
      n₀ ≤ @ProjectivePlane.order _ _ _ i' := fun Φ' h i' => Nat.find_min' hord_ex ⟨Φ', h, i', rfl⟩
  have hd_ex : ∃ d, ∃ Φ, IsPlanarTwoSub G Φ ∧
      (∃ inst : ProjectivePlane (FixP_sub Φ) (FixL_sub Φ), @ProjectivePlane.order _ _ _ inst = n₀) ∧
      Nat.card G - Nat.card Φ = d :=
    let ⟨Φ₀, hΦ₀, hi₀⟩ := Nat.find_spec hord_ex; ⟨_, Φ₀, hΦ₀, hi₀, rfl⟩
  obtain ⟨Φ, ⟨hΦG, hΦP, _⟩, ⟨inst, hΦ_ord⟩, hΦ_diff⟩ := Nat.find_spec hd_ex
  have hΦ_max : ∀ Φ', IsPlanarTwoSub G Φ' →
      (∃ i' : ProjectivePlane (FixP_sub Φ') (FixL_sub Φ'), @ProjectivePlane.order _ _ _ i' = n₀) →
      Nat.card Φ' ≤ Nat.card Φ := fun Φ' hΦ' hi' => by
    have := Nat.find_min' hd_ex ⟨Φ', hΦ', hi', rfl⟩
    have := Nat.le_of_dvd Nat.card_pos (ow_card_dvd_le hΦG)
    have := Nat.le_of_dvd Nat.card_pos (ow_card_dvd_le hΦ'.1); omega
  have hstep : ∀ (Φ' : Subgroup (Collin P L)), Φ ≤ Φ' → Φ' ≤ G → IsPGroup 2 Φ' →
      (hnorm : ∀ x ∈ Φ', ∀ y ∈ Φ, x * y * x⁻¹ ∈ Φ) → Nat.card Φ' = 2 * Nat.card Φ →
      ∃ (g : Collin P L) (hg : g ∈ Φ'),
        let ψ := restrictCollin Φ Φ' hnorm
        let φs := ψ ⟨g, hg⟩
        φs ≠ 1 ∧ φs * φs = 1 ∧ (∃ c a, IsPersp φs c a) ∧ ∀ x : Φ', ψ x = 1 ∨ ψ x = φs := by
    intro Φ' hle hΦ'G hΦ'P hnorm hcard'
    obtain ⟨g, hg, hgn⟩ : ∃ g ∈ Φ', g ∉ Φ := by
      by_contra h; push Not at h
      have := Nat.le_of_dvd Nat.card_pos (ow_card_dvd_le h)
      have : 0 < Nat.card Φ := Nat.card_pos; omega
    let ψ := restrictCollin Φ Φ' hnorm
    let φs := ψ ⟨g, hg⟩
    let Φ₀ : Subgroup Φ' := Φ.subgroupOf Φ'
    have : Φ₀.Normal := ⟨fun n hn x => hnorm x.1 x.2 n.1 hn⟩
    have hΦ₀_card : Nat.card Φ₀ = Nat.card Φ := Nat.card_congr
      ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hQ_card : Nat.card (Φ' ⧸ Φ₀) = 2 := by
      have hmul := Subgroup.index_mul_card Φ₀; rw [hΦ₀_card, hcard'] at hmul
      exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Φ)) hmul
    have hψ1 : ∀ x : Φ', x.1 ∈ Φ → ψ x = 1 := fun x hx =>
      Collin.ext (Equiv.ext fun p => Subtype.ext (p.2 x.1 hx))
        (Equiv.ext fun l => Subtype.ext (l.2 x.1 hx))
    have hq_ne : (QuotientGroup.mk (s := Φ₀) ⟨g, hg⟩ : Φ' ⧸ Φ₀) ≠ 1 :=
      fun h => hgn ((QuotientGroup.eq_one_iff (N := Φ₀) ⟨g, hg⟩).mp h)
    have hψ_dich : ∀ x : Φ', ψ x = 1 ∨ ψ x = φs := fun x => by
      rcases ow_eq_or_eq_card_two hQ_card hq_ne.symm (QuotientGroup.mk (s := Φ₀) x) with h1 | h2
      · exact Or.inl (hψ1 x ((QuotientGroup.eq_one_iff (N := Φ₀) x).mp h1))
      · right
        have h1 : ψ (x * ⟨g, hg⟩⁻¹) = 1 := hψ1 _ ((QuotientGroup.eq_one_iff (N := Φ₀) _).mp (by
          change QuotientGroup.mk (s := Φ₀) x * (QuotientGroup.mk (s := Φ₀) ⟨g, hg⟩)⁻¹ = 1
          rw [h2, mul_inv_cancel]))
        rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    have hfixP : ∀ p : FixP_sub Φ, φs • p = p → ∀ x ∈ Φ', x • p.1 = p.1 := fun p hp x hx => by
      change (ψ ⟨x, hx⟩ • p).1 = p.1
      rcases hψ_dich ⟨x, hx⟩ with h | h <;> simp [h, hp]
    have hfixL : ∀ l : FixL_sub Φ, φs • l = l → ∀ x ∈ Φ', x • l.1 = l.1 := fun l hl x hx => by
      change (ψ ⟨x, hx⟩ • l).1 = l.1
      rcases hψ_dich ⟨x, hx⟩ with h | h <;> simp [h, hl]
    have hφs_ne : φs ≠ 1 := fun heq => by
      let eP : FixP_sub Φ ≃ FixP_sub Φ' :=
        ⟨fun p => ⟨p.1, hfixP p (by rw [heq, one_smul])⟩,
         fun p => ⟨p.1, fun y hy => p.2 y (hle hy)⟩, fun _ => rfl, fun _ => rfl⟩
      let eL : FixL_sub Φ ≃ FixL_sub Φ' :=
        ⟨fun l => ⟨l.1, hfixL l (by rw [heq, one_smul])⟩,
         fun l => ⟨l.1, fun y hy => l.2 y (hle hy)⟩, fun _ => rfl, fun _ => rfl⟩
      let inst' := ow_plane_of_equiv inst eP eL (fun _ _ => Iff.rfl)
      have := hΦ_max Φ' ⟨hΦ'G, hΦ'P, ⟨inst'⟩⟩ ⟨inst', hΦ_ord ▸ (ow_order_eq_of_equiv inst inst' eP).symm⟩
      have : 0 < Nat.card Φ := Nat.card_pos; omega
    have hφs_sq : φs * φs = 1 := by
      cases nonempty_fintype (Φ' ⧸ Φ₀)
      have hq2 : (QuotientGroup.mk (s := Φ₀) ⟨g, hg⟩ : Φ' ⧸ Φ₀) ^ 2 = 1 := by
        rw [← (by rw [← Nat.card_eq_fintype_card, hQ_card] : Fintype.card (Φ' ⧸ Φ₀) = 2)]
        exact pow_card_eq_one
      have hgg : g * g ∈ Φ := (QuotientGroup.eq_one_iff (N := Φ₀) (⟨g, hg⟩ * ⟨g, hg⟩)).mp (by
        change QuotientGroup.mk (s := Φ₀) ⟨g, hg⟩ * QuotientGroup.mk (s := Φ₀) ⟨g, hg⟩ = 1
        rwa [← sq])
      calc φs * φs = ψ (⟨g, hg⟩ * ⟨g, hg⟩) := (map_mul ψ _ _).symm
        _ = 1 := hψ1 _ hgg
    have hpersp : ∃ c a, IsPersp φs c a := by
      rcases @baer_or_persp (FixP_sub Φ) (FixL_sub Φ) _ inst _ φs hφs_ne hφs_sq with
        hp | ⟨m, instB, hord, hm_gt, hm_ord, _, _⟩
      · exact hp
      · exfalso
        let eP : FixP φs ≃ FixP_sub Φ' :=
          ⟨fun p => ⟨p.1.1, hfixP p.1 p.2⟩,
           fun p => ⟨⟨p.1, fun y hy => p.2 y (hle hy)⟩, Subtype.ext (p.2 g hg)⟩,
           fun _ => rfl, fun _ => rfl⟩
        let eL : FixL φs ≃ FixL_sub Φ' :=
          ⟨fun l => ⟨l.1.1, hfixL l.1 l.2⟩,
           fun l => ⟨⟨l.1, fun y hy => l.2 y (hle hy)⟩, Subtype.ext (l.2 g hg)⟩,
           fun _ => rfl, fun _ => rfl⟩
        let inst' := ow_plane_of_equiv instB eP eL (fun _ _ => Iff.rfl)
        have hmin := hn₀_min Φ' ⟨hΦ'G, hΦ'P, ⟨inst'⟩⟩ inst'
        rw [(ow_order_eq_of_equiv instB inst' eP).symm, hm_ord, ← hΦ_ord, hord] at hmin
        nlinarith
    exact ⟨g, hg, hφs_ne, hφs_sq, hpersp, hψ_dich⟩
  have h2Φ_dvd_k : 2 * Nat.card Φ ∣ k := by
    have hΦ_dvd_k : Nat.card Φ ∣ k := by
      obtain ⟨p₁, p₂, _, _, l₂, _, h12, _, _, h22, _, _, _, _⟩ := inst.exists_config
      rw [← hcardABl p₂.1 p₁.1 l₂.1 (fun h => h12 (Subtype.ext h.symm ▸ h22)) h22 h12]
      exact ow_card_dvd_le fun x hx => ⟨⟨⟨hΦG hx, p₂.2 x hx⟩, p₁.2 x hx⟩, l₂.2 x hx⟩
    have h2_dvd_G : 2 * Nat.card Φ ∣ Nat.card G := by
      rw [hcardG]
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
      obtain ⟨r, hr⟩ := hΦ_dvd_k
      exact ⟨(n ^ 2 + n + 1) * n * t * r, by
        calc (n ^ 2 + n + 1) * n ^ 2 * (n + 1) * k
            = (n ^ 2 + n + 1) * n * (n * (n + 1)) * k := by ring
          _ = (n ^ 2 + n + 1) * n * (2 * t) * (Nat.card Φ * r) := by rw [ht, hr]
          _ = 2 * Nat.card Φ * ((n ^ 2 + n + 1) * n * t * r) := by ring⟩
    obtain ⟨Λ, hΦΛ, hΛG, hΛP, hlt⟩ := ow_le_sylow_strict Nat.prime_two hΦG hΦP h2_dvd_G
    obtain ⟨Φ', hΦΦ', hΦ'Λ, hnorm, hcard'⟩ := ow_index_two_over hΦΛ hlt hΛP
    obtain ⟨g, hg, _, _, ⟨c, a, hpersp⟩, hψ_dich⟩ :=
      hstep Φ' hΦΦ' (hΦ'Λ.trans hΛG) (hΛP.to_le hΦ'Λ) hnorm hcard'
    obtain ⟨d₁, d₂, hd12, hd1a, hd2a⟩ := @line_exists_two_points (FixP_sub Φ) (FixL_sub Φ) _ inst a
    obtain ⟨D, hDa, hDc⟩ : ∃ D : FixP_sub Φ, D ∈ a ∧ D ≠ c :=
      if h : d₁ = c then ⟨d₂, hd2a, h ▸ hd12.symm⟩ else ⟨d₁, hd1a, h⟩
    obtain ⟨m₁, m₂, hm12, hcm1, hcm2⟩ := @point_exists_two_lines (FixP_sub Φ) (FixL_sub Φ) _ inst c
    obtain ⟨m, hcm, hDm⟩ : ∃ m : FixL_sub Φ, c ∈ m ∧ D ∉ m :=
      if h1 : D ∈ m₁ then ⟨m₂, hcm2, fun h2 => hDc ((inst.eq_or_eq h1 hcm1 h2 hcm2).resolve_right hm12)⟩
      else ⟨m₁, hcm1, h1⟩
    have hc_fix := @IsCentral.fix_center (FixP_sub Φ) (FixL_sub Φ) _ inst _ _ hpersp.1
    have hD_fix := hpersp.2 D hDa
    have hm_fix := hpersp.1 m hcm
    rw [← hcard', ← hcardABl c.1 D.1 m.1 (fun h => hDc (Subtype.ext h.symm)) hcm hDm]
    refine ow_card_dvd_le fun x hx => ⟨⟨⟨hΛG (hΦ'Λ hx), ?_⟩, ?_⟩, ?_⟩
    · change (restrictCollin Φ Φ' hnorm ⟨x, hx⟩ • c).1 = c.1
      rcases hψ_dich ⟨x, hx⟩ with h | h <;> simp [h, hc_fix]
    · change (restrictCollin Φ Φ' hnorm ⟨x, hx⟩ • D).1 = D.1
      rcases hψ_dich ⟨x, hx⟩ with h | h <;> simp [h, hD_fix]
    · change (restrictCollin Φ Φ' hnorm ⟨x, hx⟩ • m).1 = m.1
      rcases hψ_dich ⟨x, hx⟩ with h | h <;> simp [h, hm_fix]
  refine ⟨Φ, hΦP, inst, fun A B l hAB hAl hBl => ?_⟩
  let H := stabPPL G A.1 B.1 l.1
  have hΦH : Φ ≤ H := fun x hx => ⟨⟨⟨hΦG hx, A.2 x hx⟩, B.2 x hx⟩, l.2 x hx⟩
  have h2H : 2 * Nat.card Φ ∣ Nat.card H :=
    (hcardABl A.1 B.1 l.1 (fun h => hAB (Subtype.ext h)) hAl hBl).symm ▸ h2Φ_dvd_k
  obtain ⟨Λ', hΦΛ', hΛ'H, hΛ'P, hlt'⟩ := ow_le_sylow_strict Nat.prime_two hΦH hΦP h2H
  obtain ⟨Φ', hΦΦ', hΦ'Λ', hnorm, hcard'⟩ := ow_index_two_over hΦΛ' hlt' hΛ'P
  have hΦ'H : Φ' ≤ H := hΦ'Λ'.trans hΛ'H
  obtain ⟨g, hg, hne, hsq, hpersp, _⟩ :=
    hstep Φ' hΦΦ' (hΦ'H.trans fun _ hx => hx.1.1.1) (hΛ'P.to_le hΦ'Λ') hnorm hcard'
  exact ⟨restrictCollin Φ Φ' hnorm ⟨g, hg⟩, hne, hsq, hpersp,
    Subtype.ext (hΦ'H hg).1.1.2, Subtype.ext (hΦ'H hg).1.2, Subtype.ext (hΦ'H hg).2⟩

/-! #### Result V for Prime Order `p` -/

theorem persp_prime_order_elation {P L : Type u} [Membership P L]
    [ProjectivePlane P L] [Finite P] {g : Collin P L} {c : P} {a : L} {p : ℕ}
    (hp : Nat.Prime p) (hord : orderOf g = p) (hpersp : IsPersp g c a)
    (hdvd : p ∣ ProjectivePlane.order P L) : IsElation g c a := by
  refine ⟨hpersp, ?_⟩; by_contra hca
  have : Finite L := finite_L (P := P)
  obtain ⟨m, _, _, hcm, _⟩ := point_exists_two_lines (L := L) c
  have hma : m ≠ a := fun h => hca (h ▸ hcm)
  set r : P := mkPoint (P := P) hma
  have hrm : r ∈ m := (mkPoint_ax hma).1
  have hra : r ∈ a := (mkPoint_ax hma).2
  have hcr : c ≠ r := fun h => hca (h ▸ hra)
  let Pca : Subgroup (Collin P L) :=
    { carrier := {h | IsPersp h c a}, mul_mem' := persp_mul,
      one_mem' := ⟨fun _ _ => one_smul _ _, fun _ _ => one_smul _ _⟩, inv_mem' := persp_inv }
  let H := Subgroup.zpowers g
  have hHPca : H ≤ Pca := Subgroup.zpowers_le.mpr hpersp
  let S : Type u := {x : P // x ∈ m ∧ x ≠ c ∧ x ≠ r}
  let : MulAction H S :=
    { smul := fun h x =>
        have hp_h : IsPersp h.1 c a := hHPca h.2
        ⟨h.1 • x.1, by have := (h.1.smul_mem_smul x.1 m).mpr x.2.1; rwa [hp_h.1 m hcm] at this,
          fun heq => x.2.2.1 (h.1.toP.injective (heq.trans hp_h.1.fix_center.symm)),
          fun heq => x.2.2.2 (h.1.toP.injective (heq.trans (hp_h.2 r hra).symm))⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  have horb_card : ∀ x : S, Nat.card (MulAction.orbit H x) = p := fun x => by
    have hstab : MulAction.stabilizer H x = ⊥ := by
      ext h; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
      refine ⟨fun hhx => Subtype.ext (persp_eq_of_map_eq (hHPca h.2)
        ⟨fun _ _ => one_smul _ _, fun _ _ => one_smul _ _⟩
        (fun hx => x.2.2.2 ((eq_or_eq x.2.1 hrm hx hra).resolve_right hma))
        x.2.2.1 (congr_arg Subtype.val hhx)), fun h1 => by rw [h1, one_smul]⟩
    rw [Nat.card_congr ((hstab ▸ MulAction.orbitEquivQuotientStabilizer H x).trans
      QuotientGroup.quotientBot.toEquiv), Nat.card_zpowers, hord]
  cases nonempty_fintype S; cases nonempty_fintype (MulAction.orbitRel.Quotient H S)
  have hdvd_sub : p ∣ ProjectivePlane.order P L - 1 := by
    rw [← ow_card_line_ne_two m hcm hrm hcr, Nat.card_eq_fintype_card,
      Fintype.card_congr (MulAction.selfEquivSigmaOrbits H S), Fintype.card_sigma]
    have hfn : ∀ ω : MulAction.orbitRel.Quotient H S,
        Fintype.card (MulAction.orbit H (Quotient.out ω)) = p := fun ω => by
      rw [← Nat.card_eq_fintype_card]; exact horb_card _
    simp_rw [hfn, Finset.sum_const, Finset.card_univ, smul_eq_mul]; exact dvd_mul_left p _
  have := ProjectivePlane.one_lt_order P L
  exact hp.not_dvd_one ((show ProjectivePlane.order P L - (ProjectivePlane.order P L - 1) = 1 by omega) ▸
    Nat.dvd_sub hdvd hdvd_sub)

/-! #### Ostrom–Wagner Lemmas 5 & 6 and Theorem 5 -/

theorem antiFlagTrans_imp_isMoufangIn {P L : Type u} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P]
    (G : Subgroup (Collin P L)) (hG : IsAntiFlagTrans G)
    (hFigC : ∀ {P' L' : Type u} [Membership P' L']
      [Configuration.ProjectivePlane P' L'] [Finite P'],
      (∀ (A B : P') (l : L'), A ≠ B → A ∈ l → B ∉ l →
        ∃ g : Collin P' L', g ≠ 1 ∧ g * g = 1 ∧ (∃ c a, IsPersp g c a) ∧
          g • A = A ∧ g • B = B ∧ g • l = l) →
      ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ Configuration.ProjectivePlane.order P' L' = p ^ r)
    (hElat : ∀ (a : L) (q : ℕ), 1 < q →
      (∀ c : P, c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q) →
      ∀ (c : P), c ∈ a → ∀ (l : L), c ∈ l → l ≠ a → ∀ p₁ p₂ : P,
        p₁ ∈ l → p₂ ∈ l → p₁ ≠ c → p₂ ≠ c →
        ∃ g ∈ G, IsElation g c a ∧ g • p₁ = p₂) :
    IsMoufangIn G := by
  have : Finite L := finite_L (P := P)
  let n := ProjectivePlane.order P L
  have hn_gt : 1 < n := ProjectivePlane.one_lt_order P L
  -- Step 1: n is a prime power p ^ s
  obtain ⟨Φ, hΦP, instΦ, hΦ_figC⟩ := minimal_two_subplane_has_persp G hG
  obtain ⟨p, r, hp, hr, hΦ_ord⟩ := @hFigC (FixP_sub Φ) (FixL_sub Φ) _ instΦ _ hΦ_figC
  obtain ⟨e, he⟩ := two_subplane_order_pow_two (Nat.card Φ) Φ le_rfl hΦP instΦ
  have hn_pow : n = p ^ (r * 2 ^ e) := by
    change ProjectivePlane.order P L = _; rw [he, hΦ_ord, ← pow_mul]
  let s := r * 2 ^ e
  have hs_pos : 0 < s := Nat.mul_pos hr (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  -- Step 2: Sylow p-subgroup Λ of G_{l, m}
  obtain ⟨k, hk_pos, _, hcardABl, hcardLL⟩ := ow_card_stabs G hG
  obtain ⟨_, _, _, _, l, m, _, _, _, _, _, _, h32, h33⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have hlm : l ≠ m := fun h => h33 (h ▸ h32)
  set S : P := mkPoint (P := P) hlm
  have hSl : S ∈ l := (mkPoint_ax hlm).1
  have hSm : S ∈ m := (mkPoint_ax hlm).2
  let H := stabLL G l m
  have hH_card : Nat.card H = p ^ s * k := by rw [hcardLL l m hlm]; exact congr_arg (· * k) hn_pow
  obtain ⟨Λ₀⟩ := Sylow.nonempty (p := p) (G := H)
  let Λ : Subgroup (Collin P L) := (Λ₀ : Subgroup H).map H.subtype
  have hΛH : Λ ≤ H := fun _ ⟨u, _, h⟩ => h ▸ u.2
  have hΛP : IsPGroup p Λ := Λ₀.isPGroup'.map H.subtype
  have hΛ_fixS : ∀ g ∈ Λ, g • S = S := fun g hg => smul_mkPoint_of_fix (hΛH hg).1.2 (hΛH hg).2 hlm
  have hΛ_card : Nat.card Λ = n * p ^ (k.factorization p) := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective (Λ₀ : Subgroup H) H.subtype Subtype.val_injective).toEquiv,
      Sylow.card_eq_multiplicity Λ₀, hH_card, Nat.factorization_mul (pow_ne_zero s hp.ne_zero) hk_pos.ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one, pow_add, hn_pow]
  -- Step 3: For every T ≠ S, |Λ • T| ≥ n
  have horb_ge : ∀ T : P, T ≠ S → n ≤ Nat.card (MulAction.orbit Λ T) := fun T hTS => by
    let ΛT := Λ ⊓ MulAction.stabilizer (Collin P L) T
    obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p)).mp (hΛP.to_inf_left : IsPGroup p ΛT)
    have hpa : p ^ a ∣ k := by
      rw [← ha]
      by_cases hTl : T ∈ l
      · have hTm : T ∉ m := fun h => hTS (mkPoint_eq_of_mem hlm hTl h).symm
        rw [← hcardABl S T m hTS.symm hSm hTm]
        exact ow_card_dvd_le fun g ⟨hgΛ, hgT⟩ => ⟨⟨⟨(hΛH hgΛ).1.1, hΛ_fixS g hgΛ⟩, hgT⟩, (hΛH hgΛ).2⟩
      · rw [← hcardABl S T l hTS.symm hSl hTl]
        exact ow_card_dvd_le fun g ⟨hgΛ, hgT⟩ => ⟨⟨⟨(hΛH hgΛ).1.1, hΛ_fixS g hgΛ⟩, hgT⟩, (hΛH hgΛ).1.2⟩
    obtain ⟨c, hc⟩ := ha ▸ Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hk_pos.ne').mp hpa)
    have hos := ow_orbit_stab Λ T; rw [hΛ_card, hc] at hos
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 =>
      pow_ne_zero _ hp.ne_zero (by rw [hc, h0, mul_zero])
    have heq : Nat.card (MulAction.orbit Λ T) = n * c :=
      Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ΛT)) (by linear_combination hos)
    nlinarith
  have horb_line : ∀ m' : L, (∀ g ∈ Λ, g • m' = m') → S ∈ m' →
      ∀ T : P, T ∈ m' → T ≠ S → MulAction.orbit Λ T = {x : P | x ∈ m' ∧ x ≠ S} :=
    fun m' hm' hSm' T hTm' hTS => ow_set_eq_of_card_le
      (fun _ ⟨⟨g, hgΛ⟩, h⟩ => h ▸ ⟨hm' g hgΛ ▸ (g.smul_mem_smul T m').mpr hTm',
        fun heq => hTS (g.toP.injective (heq.trans (hΛ_fixS g hgΛ).symm))⟩)
      (by rw [ow_card_line_ne m' hSm']; exact horb_ge T hTS)
  -- Step 4: Central element lam ∈ Z(Λ) of order p is axial
  have hΛ_gt : 1 < Nat.card Λ := by
    rw [hΛ_card]; have : 0 < p ^ (k.factorization p) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero); nlinarith
  obtain ⟨z, hz_cent, hz_ord⟩ := ow_central_prime_order hp hΛP hΛ_gt
  let lam : Collin P L := z.1
  have hlamΛ : lam ∈ Λ := z.2
  have hlam_ord : orderOf lam = p := hz_ord ▸ orderOf_injective Λ.subtype Subtype.val_injective z
  have hlam1 : lam ≠ 1 := fun h => hp.ne_one ((h ▸ hlam_ord).symm.trans orderOf_one)
  have hlam_comm : ∀ x ∈ Λ, x * lam = lam * x := fun x hx =>
    congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz_cent ⟨x, hx⟩)
  have hlam_orb : ∀ {T : P}, lam • T = T → ∀ U ∈ MulAction.orbit Λ T, lam • U = U := by
    rintro T hT _ ⟨⟨x, hxΛ⟩, rfl⟩
    change lam • (x • T) = x • T; rw [← mul_smul, ← hlam_comm x hxΛ, mul_smul, hT]
  have hex_T : ∃ T : P, T ≠ S ∧ lam • T = T := by
    cases nonempty_fintype P; cases nonempty_fintype L
    have hP2 : 1 < Fintype.card {x : P // lam • x = x} := by
      rw [card_fixedP_eq_card_fixedL lam]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨l, (hΛH hlamΛ).1.2⟩, ⟨m, (hΛH hlamΛ).2⟩,
        fun h => hlm (congr_arg Subtype.val h)⟩
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := Fintype.one_lt_card_iff.mp hP2
    exact if hxS : x = S then ⟨y, fun hyS => hxy (Subtype.ext (hxS.trans hyS.symm)), hy⟩ else ⟨x, hxS, hx⟩
  obtain ⟨T, hTS, hlamT⟩ := hex_T
  have hax_of : ∀ m' : L, (∀ g ∈ Λ, g • m' = m') → S ∈ m' →
      ∀ V : P, V ∈ m' → V ≠ S → lam • V = V → IsAxial lam m' := fun m' hm' hSm' V hVm' hVS hlamV x hxm' =>
    if hxS : x = S then hxS ▸ hΛ_fixS lam hlamΛ
    else hlam_orb hlamV x (by rw [horb_line m' hm' hSm' V hVm' hVS]; exact ⟨hxm', hxS⟩)
  have hex_ax : ∃ a₀ : L, IsAxial lam a₀ := by
    by_cases hTl : T ∈ l
    · exact ⟨l, hax_of l (fun g hg => (hΛH hg).1.2) hSl T hTl hTS hlamT⟩
    · by_cases hTm : T ∈ m
      · exact ⟨m, hax_of m (fun g hg => (hΛH hg).2) hSm T hTm hTS hlamT⟩
      · let st : L := mkLine (L := L) hTS
        have horb_sub : MulAction.orbit Λ T ⊆ {x : P | x ∈ st ∧ x ≠ S} := fun U hU => by
          have hUS : U ≠ S := by
            rcases hU with ⟨⟨g, hgΛ⟩, rfl⟩
            exact fun heq => hTS (g.toP.injective (heq.trans (hΛ_fixS g hgΛ).symm))
          refine ⟨?_, hUS⟩; by_contra hUst
          have hUT : U ≠ T := fun h => hUst (h ▸ (mkLine_ax hTS).1)
          let tu : L := mkLine (L := L) hUT
          have hStu : S ∉ tu := fun h => by
            have hteq : tu = st :=
              (eq_or_eq (mkLine_ax hUT).2 h (mkLine_ax hTS).1 (mkLine_ax hTS).2).resolve_left hTS
            exact hUst (hteq ▸ (mkLine_ax hUT).1)
          have htul : tu ≠ l := fun h => hStu (h ▸ hSl)
          have htum : tu ≠ m := fun h => hStu (h ▸ hSm)
          have hlam_tu : lam • tu = tu := smul_mkLine_of_fix (hlam_orb hlamT U hU) hlamT hUT
          exact hlm (persp_axis_unique hlam1
            (hax_of l (fun g hg => (hΛH hg).1.2) hSl (mkPoint htul) (mkPoint_ax htul).2
              (fun h => hStu (h ▸ (mkPoint_ax htul).1))
              (smul_mkPoint_of_fix hlam_tu (hΛH hlamΛ).1.2 htul))
            (hax_of m (fun g hg => (hΛH hg).2) hSm (mkPoint htum) (mkPoint_ax htum).2
              (fun h => hStu (h ▸ (mkPoint_ax htum).1))
              (smul_mkPoint_of_fix hlam_tu (hΛH hlamΛ).2 htum)))
        have horb_eq := ow_set_eq_of_card_le horb_sub
          (by rw [ow_card_line_ne st (mkLine_ax hTS).2]; exact horb_ge T hTS)
        exact ⟨st, fun x hxst => if hxS : x = S then hxS ▸ hΛ_fixS lam hlamΛ
          else hlam_orb hlamT x (by rw [horb_eq]; exact ⟨hxst, hxS⟩)⟩
  -- Step 5: lam is a nontrivial elation; flag-transitivity equalizes elation counts; apply hElat
  obtain ⟨a₀, ha₀⟩ := hex_ax
  obtain ⟨c₀, hc₀⟩ := exists_center_of_axial ha₀
  have hp_dvd_n : p ∣ ProjectivePlane.order P L := by
    change p ∣ n; rw [hn_pow]; exact dvd_pow_self p hs_pos.ne'
  have hlam_elat : IsElation lam c₀ a₀ :=
    persp_prime_order_elation hp hlam_ord ⟨hc₀, ha₀⟩ hp_dvd_n
  let q := Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a₀}
  have hq : 1 < q := by
    cases nonempty_fintype {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a₀}
    dsimp only [q]; rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨⟨1, G.one_mem⟩, Or.inl rfl⟩,
      ⟨⟨lam, (hΛH hlamΛ).1.1⟩, Or.inr hlam_elat⟩, fun h => hlam1 (congr_arg (fun x => x.1.1) h).symm⟩
  have hcard_eq : ∀ (c : P) (a : L), c ∈ a → Nat.card {g : G // g.1 = 1 ∨ IsElation g.1 c a} = q := by
    intro c a hca
    obtain ⟨w, hwG, hwc, hwa⟩ := antiFlagTrans_flagTrans G hG c₀ a₀ c a hlam_elat.2 hca
    have e : {g : G // g.1 = 1 ∨ IsElation g.1 c₀ a₀} ≃ {g : G // g.1 = 1 ∨ IsElation g.1 c a} :=
      { toFun := fun x => ⟨⟨w * x.1.1 * w⁻¹, G.mul_mem (G.mul_mem hwG x.1.2) (G.inv_mem hwG)⟩,
          x.2.elim (fun h1 => Or.inl (by simp [h1])) (fun hel => Or.inr ⟨hwc ▸ hwa ▸ persp_conj hel.1, hca⟩)⟩
        invFun := fun x => ⟨⟨w⁻¹ * x.1.1 * w, G.mul_mem (G.mul_mem (G.inv_mem hwG) x.1.2) hwG⟩,
          x.2.elim (fun h1 => Or.inl (by simp [h1])) (fun hel => Or.inr ⟨by
            have h := persp_conj (k := w⁻¹) hel.1
            rwa [inv_inv, inv_smul_eq_iff.mpr hwc.symm, inv_smul_eq_iff.mpr hwa.symm] at h, hlam_elat.2⟩)⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (by simp [mul_assoc]))
        right_inv := fun x => Subtype.ext (Subtype.ext (by simp [mul_assoc])) }
    exact (Nat.card_congr e).symm
  intro a c hca l hcl hla p₁ p₂ hp₁ hp₂ hp₁c hp₂c
  exact hElat a q hq (fun c' hc' => hcard_eq c' a hc') c hca l hcl hla p₁ p₂ hp₁ hp₂ hp₁c hp₂c

end OWPart2

-- END OW_PART2





namespace MoufangCoord

variable {P L : Type u} [Membership P L] [ProjectivePlane P L]

private def join (L : Type u) [Membership P L] [ProjectivePlane P L] {p₁ p₂ : P} (h : p₁ ≠ p₂) : L :=
  mkLine (L := L) h

private def meet (P : Type u) [Membership P L] [ProjectivePlane P L] {l₁ l₂ : L} (h : l₁ ≠ l₂) : P :=
  mkPoint (P := P) h

private lemma join_ax (L : Type u) [Membership P L] [ProjectivePlane P L] {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    p₁ ∈ join L h ∧ p₂ ∈ join L h :=
  mkLine_ax (L := L) h

private lemma meet_ax (P : Type u) [Membership P L] [ProjectivePlane P L] {l₁ l₂ : L} (h : l₁ ≠ l₂) :
    meet P h ∈ l₁ ∧ meet P h ∈ l₂ :=
  mkPoint_ax (P := P) h

omit [ProjectivePlane P L] in
private lemma mem_smul_iff (g : Collin P L) (p : P) (l : L) :
    g • p ∈ g • l ↔ p ∈ l := (g.map_mem p l).symm

private lemma join_eq_of_mem {p₁ p₂ : P} (h : p₁ ≠ p₂) {l : L} (h1 : p₁ ∈ l) (h2 : p₂ ∈ l) :
    join L h = l :=
  (eq_or_eq (join_ax L h).1 (join_ax L h).2 h1 h2).resolve_left h

private lemma meet_eq_of_mem {l₁ l₂ : L} (h : l₁ ≠ l₂) {p : P} (h1 : p ∈ l₁) (h2 : p ∈ l₂) :
    meet P h = p :=
  (eq_or_eq (meet_ax P h).1 h1 (meet_ax P h).2 h2).resolve_right h

private lemma smul_join (g : Collin P L) {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    g • join L h = join L (show g • p₁ ≠ g • p₂ from g.toP.injective.ne h) := by
  symm; apply join_eq_of_mem
  · exact (g.map_mem p₁ (join L h)).mp (join_ax L h).1
  · exact (g.map_mem p₂ (join L h)).mp (join_ax L h).2

private lemma smul_line_eq_of_mem (g : Collin P L) {l l' : L} {p₁ p₂ : P} (h : p₁ ≠ p₂)
    (h1 : p₁ ∈ l) (h2 : p₂ ∈ l) (h1' : g • p₁ ∈ l') (h2' : g • p₂ ∈ l') : g • l = l' := by
  rw [← join_eq_of_mem h h1 h2, smul_join]
  exact join_eq_of_mem _ h1' h2'

private lemma line_exists_two_pts (l : L) : ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ l ∧ p₂ ∈ l := by
  obtain ⟨q₁, q₂, q₃, m₁, m₂, m₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    @ProjectivePlane.exists_config P L _ _
  have h12 : m₁ ≠ m₂ := fun h => h₂₁ (h ▸ h₂₂)
  have h13 : m₁ ≠ m₃ := fun h => h₂₁ (h ▸ h₂₃)
  have h23 : m₂ ≠ m₃ := fun h => h₃₃ (h ▸ h₃₂)
  by_cases hl1 : l = m₁
  · subst hl1
    refine ⟨meet P h12, meet P h13, ?_, (meet_ax P h12).1, (meet_ax P h13).1⟩
    intro heq
    have hm2 : meet P h12 ∈ m₃ := heq ▸ (meet_ax P h13).2
    have hq2 : meet P h12 = q₂ := (eq_or_eq (meet_ax P h12).2 h₂₂ hm2 h₂₃).resolve_right h23
    exact h₂₁ (hq2 ▸ (meet_ax P h12).1)
  · by_cases hl2 : l = m₂
    · subst hl2
      exact ⟨q₂, q₃, fun h => h₃₃ (h ▸ h₂₃), h₂₂, h₃₂⟩
    · by_cases hl3 : l = m₃
      · subst hl3
        refine ⟨q₂, meet P h13, fun h => h₂₁ (h ▸ (meet_ax P h13).1), h₂₃, (meet_ax P h13).2⟩
      · by_cases hsame : meet P hl1 = meet P hl2
        · refine ⟨meet P hl1, meet P hl3, ?_, (meet_ax P hl1).1, (meet_ax P hl3).1⟩
          intro h13eq
          have hmem2 : meet P hl1 ∈ m₂ := hsame ▸ (meet_ax P hl2).2
          have hmem3 : meet P hl1 ∈ m₃ := h13eq ▸ (meet_ax P hl3).2
          have hq2 : meet P hl1 = q₂ := (eq_or_eq hmem2 h₂₂ hmem3 h₂₃).resolve_right h23
          exact h₂₁ (hq2 ▸ (meet_ax P hl1).2)
        · exact ⟨meet P hl1, meet P hl2, hsame, (meet_ax P hl1).1, (meet_ax P hl2).1⟩

private lemma finite_L_local [Finite P] : Finite L := by
  have hinj : Function.Injective (fun l : L => {p : P | p ∈ l}) := by
    intro l₁ l₂ h
    obtain ⟨p₁, p₂, hne, h1, h2⟩ := line_exists_two_pts (P := P) l₁
    have h1' : p₁ ∈ l₂ := by simpa [Set.ext_iff] using (Set.ext_iff.mp h p₁).mp h1
    have h2' : p₂ ∈ l₂ := by simpa [Set.ext_iff] using (Set.ext_iff.mp h p₂).mp h2
    exact (eq_or_eq h1 h2 h1' h2').resolve_left hne
  exact Finite.of_injective _ hinj

private lemma line_exists_third [Finite P] (l : L) (p₁ p₂ : P) :
    ∃ p : P, p ∈ l ∧ p ≠ p₁ ∧ p ≠ p₂ := by
  classical
  have : Finite L := finite_L_local (P := P)
  have : Fintype P := Fintype.ofFinite P
  have h3 : 2 < Fintype.card {p : P // p ∈ l} := by
    have := ProjectivePlane.two_lt_pointCount P l
    rwa [Configuration.pointCount, Nat.card_eq_fintype_card] at this
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h3
  have hab' : a ≠ b := fun h => hab (Subtype.ext h)
  have hac' : a ≠ c := fun h => hac (Subtype.ext h)
  have hbc' : b ≠ c := fun h => hbc (Subtype.ext h)
  by_cases h1 : a ≠ p₁ ∧ a ≠ p₂
  · exact ⟨a, ha, h1.1, h1.2⟩
  · by_cases h2 : b ≠ p₁ ∧ b ≠ p₂
    · exact ⟨b, hb, h2.1, h2.2⟩
    · refine ⟨c, hc, ?_, ?_⟩ <;> {
        intro heq; subst heq; simp only [not_and_or, not_not] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all }

private lemma collin_ext_toP {g h : Collin P L} (hp : ∀ p : P, g • p = h • p) : g = h := by
  have htoP : g.toP = h.toP := Equiv.ext hp
  apply Collin.ext htoP
  apply Equiv.ext
  intro l
  obtain ⟨p₁, p₂, hne, h1, h2⟩ := line_exists_two_pts (P := P) l
  have hg1 : g • p₁ ∈ g • l := (g.map_mem p₁ l).mp h1
  have hg2 : g • p₂ ∈ g • l := (g.map_mem p₂ l).mp h2
  have hh1 : g • p₁ ∈ h • l := by rw [hp p₁]; exact (h.map_mem p₁ l).mp h1
  have hh2 : g • p₂ ∈ h • l := by rw [hp p₂]; exact (h.map_mem p₂ l).mp h2
  exact (eq_or_eq hg1 hg2 hh1 hh2).resolve_left (g.toP.injective.ne hne)

private lemma axial_fixes_axis {g : Collin P L} {a : L} (ha : IsAxial g a) : g • a = a := by
  obtain ⟨x, y, hxy, hxa, hya⟩ := line_exists_two_pts (P := P) a
  exact smul_line_eq_of_mem g hxy hxa hya (by rw [ha x hxa]; exact hxa) (by rw [ha y hya]; exact hya)

private lemma eq_one_of_axial_two_off [Finite P] {g : Collin P L} {a : L} (ha : IsAxial g a)
    {p q : P} (hp : p ∉ a) (hq : q ∉ a) (hpq : p ≠ q) (hgp : g • p = p) (hgq : g • q = q) :
    g = 1 := by
  apply collin_ext_toP
  intro x
  change g • x = x
  by_cases hxa : x ∈ a
  · exact ha x hxa
  · have hfix_off : ∀ r : P, r ∉ a → r ≠ p → r ∉ join L hpq → g • r = r := by
      intro r hra hrp hrpq
      have hpr_ne : join L hrp ≠ a := fun h => hp (h ▸ (join_ax L hrp).2)
      let u := meet P hpr_ne
      have hu1 : u ∈ join L hrp := (meet_ax P hpr_ne).1
      have hu2 : u ∈ a := (meet_ax P hpr_ne).2
      have hup : u ≠ p := fun h => hp (h ▸ hu2)
      have hfix_pr : g • join L hrp = join L hrp :=
        smul_line_eq_of_mem g hup hu1 (join_ax L hrp).2
          (by rw [ha u hu2]; exact hu1) (by rw [hgp]; exact (join_ax L hrp).2)
      have hrq : r ≠ q := fun h => hrpq (h ▸ (join_ax L hpq).2)
      have hqr_ne : join L hrq ≠ a := fun h => hq (h ▸ (join_ax L hrq).2)
      let v := meet P hqr_ne
      have hv1 : v ∈ join L hrq := (meet_ax P hqr_ne).1
      have hv2 : v ∈ a := (meet_ax P hqr_ne).2
      have hvq : v ≠ q := fun h => hq (h ▸ hv2)
      have hfix_qr : g • join L hrq = join L hrq :=
        smul_line_eq_of_mem g hvq hv1 (join_ax L hrq).2
          (by rw [ha v hv2]; exact hv1) (by rw [hgq]; exact (join_ax L hrq).2)
      have hne_lines : join L hrp ≠ join L hrq := by
        intro heq
        have hqp : q ∈ join L hrp := heq ▸ (join_ax L hrq).2
        have hl : join L hrp = join L hpq := (join_eq_of_mem hpq (join_ax L hrp).2 hqp).symm
        exact hrpq (hl ▸ (join_ax L hrp).1)
      have h1 : g • r ∈ join L hrp := by rw [← hfix_pr, mem_smul_iff]; exact (join_ax L hrp).1
      have h2 : g • r ∈ join L hrq := by rw [← hfix_qr, mem_smul_iff]; exact (join_ax L hrq).1
      exact (eq_or_eq h1 (join_ax L hrp).1 h2 (join_ax L hrq).1).resolve_right hne_lines
    by_cases hxp : x = p
    · exact hxp ▸ hgp
    · by_cases hxpq : x ∉ join L hpq
      · exact hfix_off x hxa hxp hxpq
      · push Not at hxpq
        obtain ⟨s, hs, hsp⟩ : ∃ s : P, s ∈ a ∧ s ∉ join L hpq := by
          have hlne : a ≠ join L hpq := fun h => hp (h ▸ (join_ax L hpq).1)
          obtain ⟨s, hsa, hs1, _⟩ := line_exists_third a (meet P hlne) (meet P hlne)
          refine ⟨s, hsa, fun hsm => hs1 (meet_eq_of_mem hlne hsa hsm).symm⟩
        have hps : p ≠ s := fun h => hp (h ▸ hs)
        obtain ⟨r, hrps, hrp, hrs⟩ := line_exists_third (join L hps) p s
        have hra : r ∉ a := fun hra' => hrs ((eq_or_eq hrps (join_ax L hps).2 hra' hs).resolve_right
          (fun h => hp (h ▸ (join_ax L hps).1)))
        have hrpq : r ∉ join L hpq := fun hrpq' => hrp
          ((eq_or_eq hrps (join_ax L hps).1 hrpq' (join_ax L hpq).1).resolve_right
            (fun h => hsp (h ▸ (join_ax L hps).2)))
        have hgr : g • r = r := hfix_off r hra hrp hrpq
        have hrx_ne : x ≠ r := fun h => hrpq (h ▸ hxpq)
        have hxr_ne : join L hrx_ne ≠ a := fun h => hra (h ▸ (join_ax L hrx_ne).2)
        let u := meet P hxr_ne
        have hu1 : u ∈ join L hrx_ne := (meet_ax P hxr_ne).1
        have hu2 : u ∈ a := (meet_ax P hxr_ne).2
        have hur : u ≠ r := fun h => hra (h ▸ hu2)
        have hfix_xr : g • join L hrx_ne = join L hrx_ne :=
          smul_line_eq_of_mem g hur hu1 (join_ax L hrx_ne).2
            (by rw [ha u hu2]; exact hu1) (by rw [hgr]; exact (join_ax L hrx_ne).2)
        have hfix_pq : g • join L hpq = join L hpq :=
          smul_line_eq_of_mem g hpq (join_ax L hpq).1 (join_ax L hpq).2
            (by rw [hgp]; exact (join_ax L hpq).1) (by rw [hgq]; exact (join_ax L hpq).2)
        have hne_l : join L hrx_ne ≠ join L hpq := fun h => hrpq (h ▸ (join_ax L hrx_ne).2)
        have h1 : g • x ∈ join L hrx_ne := by rw [← hfix_xr, mem_smul_iff]; exact (join_ax L hrx_ne).1
        have h2 : g • x ∈ join L hpq := by rw [← hfix_pq, mem_smul_iff]; exact hxpq
        exact (eq_or_eq h1 (join_ax L hrx_ne).1 h2 hxpq).resolve_right hne_l

private lemma elation_eq_one_of_fix_off [Finite P] {g : Collin P L} {c : P} {a : L}
    (hg : IsElation g c a) {p : P} (hpa : p ∉ a) (hgp : g • p = p) : g = 1 := by
  obtain ⟨r, hra, hrc, _⟩ := line_exists_third a c c
  have hpr : p ≠ r := fun h => hpa (h ▸ hra)
  obtain ⟨q, hqpr, hqp, hqr⟩ := line_exists_third (join L hpr) p r
  have hqa : q ∉ a := fun hqa' => hqr
    ((eq_or_eq hqpr (join_ax L hpr).2 hqa' hra).resolve_right (fun h => hpa (h ▸ (join_ax L hpr).1)))
  have hqc : q ≠ c := fun h => hqa (h ▸ hg.2)
  have hfix_pr : g • join L hpr = join L hpr :=
    smul_line_eq_of_mem g hpr (join_ax L hpr).1 (join_ax L hpr).2
      (by rw [hgp]; exact (join_ax L hpr).1) (by rw [hg.1.2 r hra]; exact (join_ax L hpr).2)
  have hfix_qc : g • join L hqc = join L hqc := hg.1.1 (join L hqc) (join_ax L hqc).2
  have hne_l : join L hpr ≠ join L hqc := by
    intro heq
    have hcpr : c ∈ join L hpr := heq ▸ (join_ax L hqc).2
    have hcr : c = r := (eq_or_eq hcpr (join_ax L hpr).2 hg.2 hra).resolve_right
      (fun h => hpa (h ▸ (join_ax L hpr).1))
    exact hrc hcr.symm
  have hgq1 : g • q ∈ join L hpr := by rw [← hfix_pr, mem_smul_iff]; exact hqpr
  have hgq2 : g • q ∈ join L hqc := by rw [← hfix_qc, mem_smul_iff]; exact (join_ax L hqc).1
  have hgq : g • q = q :=
    (eq_or_eq hgq1 hqpr hgq2 (join_ax L hqc).1).resolve_right hne_l
  exact eq_one_of_axial_two_off hg.1.2 hpa hqa hqp.symm hgp hgq

omit [ProjectivePlane P L] in
private lemma elation_inv {g : Collin P L} {c : P} {a : L} (hg : IsElation g c a) :
    IsElation g⁻¹ c a := by
  refine ⟨⟨fun l hl => ?_, fun p hp => ?_⟩, hg.2⟩
  · have h := hg.1.1 l hl
    calc g⁻¹ • l = g⁻¹ • (g • l) := by rw [h]
      _ = l := inv_smul_smul g l
  · have h := hg.1.2 p hp
    calc g⁻¹ • p = g⁻¹ • (g • p) := by rw [h]
      _ = p := inv_smul_smul g p

omit [ProjectivePlane P L] in
private lemma elation_conj {g k : Collin P L} {c : P} {a : L} (hg : IsElation g c a) :
    IsElation (k * g * k⁻¹) (k • c) (k • a) := by
  refine ⟨⟨fun l hl => ?_, fun p hp => ?_⟩, (k.map_mem c a).mp hg.2⟩
  · have hl' : c ∈ k⁻¹ • l := by
      rw [← mem_smul_iff k, smul_inv_smul]; exact hl
    calc (k * g * k⁻¹) • l = k • (g • (k⁻¹ • l)) := by simp [mul_smul]
      _ = k • (k⁻¹ • l) := by rw [hg.1.1 _ hl']
      _ = l := smul_inv_smul k l
  · have hp' : k⁻¹ • p ∈ a := by
      rw [← mem_smul_iff k, smul_inv_smul]; exact hp
    calc (k * g * k⁻¹) • p = k • (g • (k⁻¹ • p)) := by simp [mul_smul]
      _ = k • (k⁻¹ • p) := by rw [hg.1.2 _ hp']
      _ = p := smul_inv_smul k p

private lemma central_unique [Finite P] {g : Collin P L} (hg : g ≠ 1) {c₁ c₂ : P}
    (h1 : IsCentral g c₁) (h2 : IsCentral g c₂) : c₁ = c₂ := by
  by_contra hne
  apply hg
  apply collin_ext_toP
  intro p
  change g • p = p
  have hfix_off : ∀ x : P, x ∉ join L hne → g • x = x := by
    intro x hx
    have hx1 : x ≠ c₁ := fun h => hx (h ▸ (join_ax L hne).1)
    have hx2 : x ≠ c₂ := fun h => hx (h ▸ (join_ax L hne).2)
    have hl1 : g • join L hx1 = join L hx1 := h1 _ (join_ax L hx1).2
    have hl2 : g • join L hx2 = join L hx2 := h2 _ (join_ax L hx2).2
    have hne_l : join L hx1 ≠ join L hx2 := fun h =>
      hx ((join_eq_of_mem hne (join_ax L hx1).2 (h ▸ (join_ax L hx2).2)).symm ▸ (join_ax L hx1).1)
    have hm1 : g • x ∈ join L hx1 := by rw [← hl1, mem_smul_iff]; exact (join_ax L hx1).1
    have hm2 : g • x ∈ join L hx2 := by rw [← hl2, mem_smul_iff]; exact (join_ax L hx2).1
    exact (eq_or_eq hm1 (join_ax L hx1).1 hm2 (join_ax L hx2).1).resolve_right hne_l
  by_cases hp : p ∉ join L hne
  · exact hfix_off p hp
  · push Not at hp
    obtain ⟨x, hx⟩ := exists_point (P := P) (join L hne)
    have hpx : p ≠ x := fun h => hx (h ▸ hp)
    obtain ⟨y, hy, hyp, hyx⟩ := line_exists_third (join L hpx) p x
    have hy_off : y ∉ join L hne := fun h => hyp
      ((eq_or_eq hy (join_ax L hpx).1 h hp).resolve_right (fun heq => hx (heq ▸ (join_ax L hpx).2)))
    have hfix_px : g • join L hpx = join L hpx :=
      smul_line_eq_of_mem g hyx hy (join_ax L hpx).2
        (by rw [hfix_off y hy_off]; exact hy) (by rw [hfix_off x hx]; exact (join_ax L hpx).2)
    have hfix_c : g • join L hne = join L hne := h1 _ (join_ax L hne).1
    have hne_l : join L hpx ≠ join L hne := fun h => hx (h ▸ (join_ax L hpx).2)
    have hm1 : g • p ∈ join L hpx := by rw [← hfix_px, mem_smul_iff]; exact (join_ax L hpx).1
    have hm2 : g • p ∈ join L hne := by rw [← hfix_c, mem_smul_iff]; exact hp
    exact (eq_or_eq hm1 (join_ax L hpx).1 hm2 hp).resolve_right hne_l

private lemma mul_elation_same_axis [Finite P] {g h : Collin P L} {c₁ c₂ : P} {a : L}
    (hg : IsElation g c₁ a) (hh : IsElation h c₂ a) :
    g * h = 1 ∨ ∃ c ∈ a, IsElation (g * h) c a := by
  by_cases hgh : g * h = 1
  · exact Or.inl hgh
  · right
    have hax : IsAxial (g * h) a := fun p hp => by
      change g • (h • p) = p; rw [hh.1.2 p hp, hg.1.2 p hp]
    by_cases hc : c₁ = c₂
    · subst hc
      refine ⟨c₁, hg.2, ⟨fun l hl => ?_, hax⟩, hg.2⟩
      change g • (h • l) = l; rw [hh.1.1 l hl, hg.1.1 l hl]
    · have hno_fix : ∀ p : P, p ∉ a → (g * h) • p ≠ p := by
        intro p hpa hfix
        have h1 : h • p = g⁻¹ • p := by
          calc h • p = g⁻¹ • (g • (h • p)) := (inv_smul_smul g _).symm
            _ = g⁻¹ • ((g * h) • p) := by rw [mul_smul]
            _ = g⁻¹ • p := by rw [hfix]
        have hp1 : p ≠ c₁ := fun e => hpa (e ▸ hg.2)
        have hp2 : p ≠ c₂ := fun e => hpa (e ▸ hh.2)
        have hmem1 : h • p ∈ join L hp1 := by
          rw [h1, ← (elation_inv hg).1.1 _ (join_ax L hp1).2, mem_smul_iff]
          exact (join_ax L hp1).1
        have hmem2 : h • p ∈ join L hp2 := by
          rw [← hh.1.1 _ (join_ax L hp2).2, mem_smul_iff]
          exact (join_ax L hp2).1
        have hne_l : join L hp1 ≠ join L hp2 := fun e =>
          hc ((eq_or_eq (join_ax L hp1).2 (e ▸ (join_ax L hp2).2) hg.2 hh.2).resolve_right
            (fun e' => hpa (e' ▸ (join_ax L hp1).1)))
        have hhp : h • p = p :=
          (eq_or_eq hmem1 (join_ax L hp1).1 hmem2 (join_ax L hp2).1).resolve_right hne_l
        have hh1 : h = 1 := elation_eq_one_of_fix_off hh hpa hhp
        have hgp : g • p = p := by
          have : (g * 1) • p = p := hh1 ▸ hfix
          simpa using this
        have hg1 : g = 1 := elation_eq_one_of_fix_off hg hpa hgp
        exact hgh (by rw [hg1, hh1, mul_one])
      obtain ⟨p, hpa⟩ := exists_point (P := P) a
      have hp_ne : p ≠ (g * h) • p := (hno_fix p hpa).symm
      have hl_ne : join L hp_ne ≠ a := fun e => hpa (e ▸ (join_ax L hp_ne).1)
      let c := meet P hl_ne
      have hca : c ∈ a := (meet_ax P hl_ne).2
      have hcl : c ∈ join L hp_ne := (meet_ax P hl_ne).1
      have hfix_lp : (g * h) • join L hp_ne = join L hp_ne := by
        have hpc : p ≠ c := fun e => hpa (e ▸ hca)
        exact smul_line_eq_of_mem (g * h) hpc (join_ax L hp_ne).1 hcl
          (join_ax L hp_ne).2 (by rw [hax c hca]; exact hcl)
      have hcent : IsCentral (g * h) c := by
        intro l hcl'
        by_cases hla : l = a
        · exact hla ▸ axial_fixes_axis hax
        · by_cases hlp : l = join L hp_ne
          · exact hlp ▸ hfix_lp
          · obtain ⟨q, hql, hqc, _⟩ := line_exists_third l c c
            have hqa : q ∉ a := fun hqa' => hqc
              ((eq_or_eq hql hcl' hqa' hca).resolve_right hla)
            have hq_lp : q ∉ join L hp_ne := fun hq' => hqc
              ((eq_or_eq hql hcl' hq' hcl).resolve_right hlp)
            have hq_ne : q ≠ (g * h) • q := (hno_fix q hqa).symm
            have hql_ne : join L hq_ne ≠ a := fun e => hqa (e ▸ (join_ax L hq_ne).1)
            let c' := meet P hql_ne
            have hc'a : c' ∈ a := (meet_ax P hql_ne).2
            have hc'l : c' ∈ join L hq_ne := (meet_ax P hql_ne).1
            have hqc' : q ≠ c' := fun e => hqa (e ▸ hc'a)
            have hfix_lq : (g * h) • join L hq_ne = join L hq_ne :=
              smul_line_eq_of_mem (g * h) hqc' (join_ax L hq_ne).1 hc'l
                (join_ax L hq_ne).2 (by rw [hax c' hc'a]; exact hc'l)
            have hne_pq : join L hp_ne ≠ join L hq_ne := fun e => hq_lp (e ▸ (join_ax L hq_ne).1)
            let z := meet P hne_pq
            have hz_fix : (g * h) • z = z := by
              have h1 : (g * h) • z ∈ join L hp_ne := by
                rw [← hfix_lp, mem_smul_iff]; exact (meet_ax P hne_pq).1
              have h2 : (g * h) • z ∈ join L hq_ne := by
                rw [← hfix_lq, mem_smul_iff]; exact (meet_ax P hne_pq).2
              exact (eq_or_eq h1 (meet_ax P hne_pq).1 h2 (meet_ax P hne_pq).2).resolve_right hne_pq
            have hza : z ∈ a := by
              by_contra hza'
              exact hno_fix z hza' hz_fix
            have hzc : z = c := (eq_or_eq (meet_ax P hne_pq).1 hcl hza hca).resolve_right hl_ne
            have hzc' : z = c' := (eq_or_eq (meet_ax P hne_pq).2 hc'l hza hc'a).resolve_right hql_ne
            have hcc' : c = c' := hzc.symm.trans hzc'
            have hle : join L hq_ne = l := by
              have h1 : join L hqc = join L hq_ne := join_eq_of_mem hqc (join_ax L hq_ne).1 (hcc' ▸ hc'l)
              have h2 : join L hqc = l := join_eq_of_mem hqc hql hcl'
              exact h1.symm.trans h2
            exact hle ▸ hfix_lq
      exact ⟨c, hca, ⟨hcent, hax⟩, hca⟩

def axisElations [Finite P] (a : L) : Subgroup (Collin P L) where
  carrier := {g | g = 1 ∨ ∃ c ∈ a, IsElation g c a}
  mul_mem' := by
    rintro g h (rfl | ⟨c₁, -, hg⟩) (rfl | ⟨c₂, -, hh⟩)
    · exact Or.inl (one_mul 1)
    · exact Or.inr ⟨c₂, hh.2, by simpa using hh⟩
    · exact Or.inr ⟨c₁, hg.2, by simpa using hg⟩
    · exact mul_elation_same_axis hg hh
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro g (rfl | ⟨c, hc, hg⟩)
    · exact Or.inl inv_one
    · exact Or.inr ⟨c, hc, elation_inv hg⟩

def centerAxisElations (c : P) (a : L) (hca : c ∈ a) : Subgroup (Collin P L) where
  carrier := {g | IsElation g c a}
  mul_mem' := fun {g h} hg hh =>
    ⟨⟨fun l hl => by change g • (h • l) = l; rw [hh.1.1 l hl, hg.1.1 l hl],
      fun p hp => by change g • (h • p) = p; rw [hh.1.2 p hp, hg.1.2 p hp]⟩, hca⟩
  one_mem' := ⟨⟨fun _ _ => one_smul _ _, fun _ _ => one_smul _ _⟩, hca⟩
  inv_mem' := fun hg => elation_inv hg

private lemma axisElations_eq_of_map_eq [Finite P] {a : L} {g h : Collin P L}
    (hg : g ∈ axisElations a) (hh : h ∈ axisElations a) {p : P} (hpa : p ∉ a)
    (heq : g • p = h • p) : g = h := by
  have hmem : h⁻¹ * g ∈ axisElations a := (axisElations a).mul_mem ((axisElations a).inv_mem hh) hg
  have hfix : (h⁻¹ * g) • p = p := by
    rw [mul_smul, heq, inv_smul_smul]
  rcases hmem with h1 | ⟨c, -, hel⟩
  · exact (inv_mul_eq_one.mp h1).symm
  · exact (inv_mul_eq_one.mp (elation_eq_one_of_fix_off hel hpa hfix)).symm

private lemma axisElations_comm [Finite P] {G : Subgroup (Collin P L)} (hM : IsMoufangIn G)
    (a : L) {g h : Collin P L} (hg : g ∈ axisElations a) (hh : h ∈ axisElations a) :
    g * h = h * g := by
  have hdiff : ∀ {u v : Collin P L} {c₁ c₂ : P}, c₁ ≠ c₂ →
      IsElation u c₁ a → IsElation v c₂ a → u * v = v * u := by
    intro u v c₁ c₂ hc hu hv
    have hcomm_c2 : IsElation (u * v * u⁻¹ * v⁻¹) c₂ a := by
      have h1 : IsElation (u * v * u⁻¹) (u • c₂) a := by
        have h0 := elation_conj (k := u) hv
        rwa [axial_fixes_axis hu.1.2] at h0
      rw [hu.1.2 c₂ hv.2] at h1
      exact (centerAxisElations c₂ a hv.2).mul_mem h1 (elation_inv hv)
    have hcomm_c1 : IsElation (u * v * u⁻¹ * v⁻¹) c₁ a := by
      have h1 : IsElation (v * u⁻¹ * v⁻¹) (v • c₁) a := by
        have h0 := elation_conj (k := v) (elation_inv hu)
        rwa [axial_fixes_axis hv.1.2] at h0
      rw [hv.1.2 c₁ hu.2] at h1
      have h2 : u * (v * u⁻¹ * v⁻¹) ∈ centerAxisElations c₁ a hu.2 :=
        (centerAxisElations c₁ a hu.2).mul_mem hu h1
      have heq : u * (v * u⁻¹ * v⁻¹) = u * v * u⁻¹ * v⁻¹ := by group
      rw [← heq]; exact h2
    have h1 : u * v * u⁻¹ * v⁻¹ = 1 := by
      by_contra hne
      exact hc (central_unique hne hcomm_c1.1.1 hcomm_c2.1.1)
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = v * u := by rw [h1, one_mul]
  rcases hg with rfl | ⟨c₁, hc₁, hg'⟩
  · simp
  rcases hh with rfl | ⟨c₂, hc₂, hh'⟩
  · simp
  by_cases hc : c₁ ≠ c₂
  · exact hdiff hc hg' hh'
  · push Not at hc; subst hc
    obtain ⟨c', hc'a, hc'ne, _⟩ := line_exists_third a c₁ c₁
    obtain ⟨p, hpa⟩ := exists_point (P := P) a
    have hpc' : p ≠ c' := fun e => hpa (e ▸ hc'a)
    have hl_ne : join L hpc' ≠ a := fun e => hpa (e ▸ (join_ax L hpc').1)
    obtain ⟨q, hql, hqc', hqp⟩ := line_exists_third (join L hpc') c' p
    obtain ⟨s, -, hs, hspq⟩ := hM a c' hc'a (join L hpc') (join_ax L hpc').2 hl_ne p q
      (join_ax L hpc').1 hql hpc' hqc'
    have hs_ne : s ≠ 1 := fun e => hqp.symm (by simpa [e] using hspq)
    have hhs_mem : h * s ∈ axisElations a :=
      (axisElations a).mul_mem (Or.inr ⟨c₁, hc₁, hh'⟩) (Or.inr ⟨c', hc'a, hs⟩)
    rcases hhs_mem with h1 | ⟨c'', hc''a, hhs⟩
    · have hcomm_s : g * s = s * g := hdiff hc'ne.symm hg' hs
      have hh_eq : h = s⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [hh_eq]
      exact Commute.inv_right hcomm_s
    · have hc''ne : c₁ ≠ c'' := by
        intro heq; subst heq
        have hs_c1 : IsElation s c₁ a := by
          have hm : h⁻¹ * (h * s) ∈ centerAxisElations c₁ a hc₁ :=
            (centerAxisElations c₁ a hc₁).mul_mem (elation_inv hh') hhs
          exact (by simpa [inv_mul_cancel_left] using hm : s ∈ centerAxisElations c₁ a hc₁)
        exact hc'ne (central_unique hs_ne hs.1.1 hs_c1.1.1)
      have h1 : g * s = s * g := hdiff hc'ne.symm hg' hs
      have h2 : g * (h * s) = (h * s) * g := hdiff hc''ne hg' hhs
      have h3 : (g * h) * s = (h * g) * s := by
        calc (g * h) * s = g * (h * s) := mul_assoc _ _ _
          _ = (h * s) * g := h2
          _ = h * (s * g) := mul_assoc _ _ _
          _ = h * (g * s) := by rw [h1]
          _ = (h * g) * s := (mul_assoc _ _ _).symm
      exact mul_right_cancel h3

private lemma axisElations_existsUnique [Finite P] {G : Subgroup (Collin P L)} (hM : IsMoufangIn G)
    (a : L) {p q : P} (hp : p ∉ a) (hq : q ∉ a) :
    ∃! t : axisElations a, t.1 • p = q := by
  by_cases hpq : p = q
  · subst hpq
    refine ⟨1, one_smul _ _, fun t ht => Subtype.ext ?_⟩
    exact axisElations_eq_of_map_eq t.2 (axisElations a).one_mem hp (by simpa using ht)
  · have hl_ne : join L hpq ≠ a := fun e => hp (e ▸ (join_ax L hpq).1)
    let c := meet P hl_ne
    have hca : c ∈ a := (meet_ax P hl_ne).2
    have hcl : c ∈ join L hpq := (meet_ax P hl_ne).1
    have hpc : p ≠ c := fun e => hp (e ▸ hca)
    have hqc : q ≠ c := fun e => hq (e ▸ hca)
    obtain ⟨g, -, hg, hgpq⟩ := hM a c hca (join L hpq) hcl hl_ne p q
      (join_ax L hpq).1 (join_ax L hpq).2 hpc hqc
    refine ⟨⟨g, Or.inr ⟨c, hca, hg⟩⟩, hgpq, fun t ht => Subtype.ext ?_⟩
    exact axisElations_eq_of_map_eq t.2 (Or.inr ⟨c, hca, hg⟩) hp (ht.trans hgpq.symm)

private lemma centerAxisElations_existsUnique [Finite P] {G : Subgroup (Collin P L)}
    (hM : IsMoufangIn G) {c : P} {a : L} (hca : c ∈ a) {l : L} (hcl : c ∈ l) (hla : l ≠ a)
    {p q : P} (hpl : p ∈ l) (hql : q ∈ l) (hpc : p ≠ c) (hqc : q ≠ c) :
    ∃! t : centerAxisElations c a hca, t.1 • p = q := by
  have hpa : p ∉ a := fun h => hpc ((eq_or_eq hpl hcl h hca).resolve_right hla)
  obtain ⟨g, -, hg, hgpq⟩ := hM a c hca l hcl hla p q hpl hql hpc hqc
  refine ⟨⟨g, hg⟩, hgpq, fun t ht => Subtype.ext ?_⟩
  exact axisElations_eq_of_map_eq (Or.inr ⟨c, hca, t.2⟩) (Or.inr ⟨c, hca, hg⟩) hpa (ht.trans hgpq.symm)

structure Quad (P L : Type u) [Membership P L] [ProjectivePlane P L] where
  O : P
  X : P
  Y : P
  I : P
  hXY : X ≠ Y
  hOX : O ≠ X
  hOY : O ≠ Y
  hO_inf : O ∉ join L hXY
  hI_inf : I ∉ join L hXY
  hI_x : I ∉ join L hOX
  hI_y : I ∉ join L hOY

private lemma exists_quad [Finite P] : Nonempty (Quad P L) := by
  obtain ⟨q₁, q₂, q₃, m₁, m₂, m₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    @ProjectivePlane.exists_config P L _ _
  have h13 : m₁ ≠ m₃ := fun h => h₂₁ (h ▸ h₂₃)
  let O := q₃
  let Y := q₂
  let X := meet P h13
  have hXY : X ≠ Y := fun h => by
    have hm1 : X ∈ m₁ := (meet_ax P h13).1
    rw [h] at hm1; exact h₂₁ hm1
  have hlm3 : join L hXY = m₃ := join_eq_of_mem hXY (meet_ax P h13).2 h₂₃
  have hO_inf : O ∉ join L hXY := by rw [hlm3]; exact h₃₃
  have hOX : O ≠ X := fun h => hO_inf (h ▸ (join_ax L hXY).1)
  have hOY : O ≠ Y := fun h => hO_inf (h ▸ (join_ax L hXY).2)
  have h23 : m₂ ≠ m₃ := fun h => h₃₃ (h ▸ h₃₂)
  have hX_y : X ∉ join L hOY := by
    have hlm2 : join L hOY = m₂ := join_eq_of_mem hOY h₃₂ h₂₂
    rw [hlm2]; intro hXm2
    have hXY' : X = Y := (eq_or_eq hXm2 h₂₂ (meet_ax P h13).2 h₂₃).resolve_right h23
    exact hXY hXY'
  have hY_x : Y ∉ join L hOX := fun hYx =>
    hO_inf ((join_eq_of_mem hXY (join_ax L hOX).2 hYx).symm ▸ (join_ax L hOX).1)
  obtain ⟨px, hpx1, hpxO, hpxX⟩ := line_exists_third (join L hOX) O X
  obtain ⟨py, hpy1, hpyO, hpyY⟩ := line_exists_third (join L hOY) O Y
  have hYpx : Y ≠ px := fun h => hY_x (h ▸ hpx1)
  have hXpy : X ≠ py := fun h => hX_y (h ▸ hpy1)
  have hM_ne : join L hYpx ≠ join L hXpy := by
    intro heq
    have hX_Ypx : X ∈ join L hYpx := heq ▸ (join_ax L hXpy).1
    have h1 : join L hYpx = join L hXY := (join_eq_of_mem hXY hX_Ypx (join_ax L hYpx).1).symm
    have hpx_inf : px ∈ join L hXY := h1 ▸ (join_ax L hYpx).2
    have hne_l : join L hOX ≠ join L hXY := fun h => hO_inf (h ▸ (join_ax L hOX).1)
    exact hpxX ((eq_or_eq hpx1 (join_ax L hOX).2 hpx_inf (join_ax L hXY).1).resolve_right hne_l)
  let I := meet P hM_ne
  have hI_inf : I ∉ join L hXY := by
    intro hI
    have hne1 : join L hYpx ≠ join L hXY := by
      intro h; have hpx_inf : px ∈ join L hXY := h ▸ (join_ax L hYpx).2
      have hne_l : join L hOX ≠ join L hXY := fun e => hO_inf (e ▸ (join_ax L hOX).1)
      exact hpxX ((eq_or_eq hpx1 (join_ax L hOX).2 hpx_inf (join_ax L hXY).1).resolve_right hne_l)
    have hIY : I = Y := (eq_or_eq (meet_ax P hM_ne).1 (join_ax L hYpx).1 hI (join_ax L hXY).2).resolve_right hne1
    have hY_Xpy : Y ∈ join L hXpy := hIY ▸ (meet_ax P hM_ne).2
    have h2 : join L hXpy = join L hXY := (join_eq_of_mem hXY (join_ax L hXpy).1 hY_Xpy).symm
    have hpy_inf : py ∈ join L hXY := h2 ▸ (join_ax L hXpy).2
    have hne_l2 : join L hOY ≠ join L hXY := fun e => hO_inf (e ▸ (join_ax L hOY).1)
    exact hpyY ((eq_or_eq hpy1 (join_ax L hOY).2 hpy_inf (join_ax L hXY).2).resolve_right hne_l2)
  have hI_x : I ∉ join L hOX := by
    intro hI
    have hne1 : join L hYpx ≠ join L hOX := fun h => hY_x (h ▸ (join_ax L hYpx).1)
    have hIpx : I = px := (eq_or_eq (meet_ax P hM_ne).1 (join_ax L hYpx).2 hI hpx1).resolve_right hne1
    have hpx_Xpy : px ∈ join L hXpy := hIpx ▸ (meet_ax P hM_ne).2
    have h2 : join L hXpy = join L hOX := (join_eq_of_mem hpxX hpx_Xpy (join_ax L hXpy).1).symm.trans
      (join_eq_of_mem hpxX hpx1 (join_ax L hOX).2)
    have hpy_x : py ∈ join L hOX := h2 ▸ (join_ax L hXpy).2
    have hne_xy : join L hOY ≠ join L hOX := fun h => hX_y (h ▸ (join_ax L hOX).2)
    exact hpyO ((eq_or_eq hpy1 (join_ax L hOY).1 hpy_x (join_ax L hOX).1).resolve_right hne_xy)
  have hI_y : I ∉ join L hOY := by
    intro hI
    have hne1 : join L hXpy ≠ join L hOY := fun h => hX_y (h ▸ (join_ax L hXpy).1)
    have hIpy : I = py := (eq_or_eq (meet_ax P hM_ne).2 (join_ax L hXpy).2 hI hpy1).resolve_right hne1
    have hpy_Ypx : py ∈ join L hYpx := hIpy ▸ (meet_ax P hM_ne).1
    have h2 : join L hYpx = join L hOY := (join_eq_of_mem hpyY hpy_Ypx (join_ax L hYpx).1).symm.trans
      (join_eq_of_mem hpyY hpy1 (join_ax L hOY).2)
    have hpx_y : px ∈ join L hOY := h2 ▸ (join_ax L hYpx).2
    have hne_xy : join L hOX ≠ join L hOY := fun h => hY_x (h ▸ (join_ax L hOY).2)
    exact hpxO ((eq_or_eq hpx1 (join_ax L hOX).1 hpx_y (join_ax L hOY).1).resolve_right hne_xy)
  exact ⟨⟨O, X, Y, I, hXY, hOX, hOY, hO_inf, hI_inf, hI_x, hI_y⟩⟩

private lemma finite_collin_local [Finite P] : Finite (Collin P L) := by
  have : Finite L := finite_L_local (P := P)
  have hinj : Function.Injective (fun g : Collin P L => (g.toP, g.toL)) := by
    intro g₁ g₂ h
    exact Collin.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact Finite.of_injective _ hinj

-- Basic helper lemmas on a Quad
namespace Quad

variable {P L : Type u} [Membership P L] [ProjectivePlane P L] (q : Quad P L)

def lInf : L := join L q.hXY
def lX : L := join L q.hOX
def lY : L := join L q.hOY

lemma hX_lInf : q.X ∈ q.lInf := (join_ax L q.hXY).1
lemma hY_lInf : q.Y ∈ q.lInf := (join_ax L q.hXY).2
lemma hO_lX : q.O ∈ q.lX := (join_ax L q.hOX).1
lemma hX_lX : q.X ∈ q.lX := (join_ax L q.hOX).2
lemma hO_lY : q.O ∈ q.lY := (join_ax L q.hOY).1
lemma hY_lY : q.Y ∈ q.lY := (join_ax L q.hOY).2

lemma hX_not_lY : q.X ∉ q.lY := fun h =>
  q.hO_inf ((join_eq_of_mem q.hXY h q.hY_lY).symm ▸ q.hO_lY)

lemma hY_not_lX : q.Y ∉ q.lX := fun h =>
  q.hO_inf ((join_eq_of_mem q.hXY q.hX_lX h).symm ▸ q.hO_lX)

lemma hO_not_lInf : q.O ∉ q.lInf := q.hO_inf
lemma hlX_ne_lInf : q.lX ≠ q.lInf := fun h => q.hO_not_lInf (by rw [← h]; exact q.hO_lX)
lemma hlY_ne_lInf : q.lY ≠ q.lInf := fun h => q.hO_not_lInf (by rw [← h]; exact q.hO_lY)
lemma hlX_ne_lY : q.lX ≠ q.lY := fun h => q.hX_not_lY (h ▸ q.hX_lX)

lemma hOI : q.O ≠ q.I := fun h => q.hI_x (h ▸ q.hO_lX)
def l1 : L := join L q.hOI
lemma hO_l1 : q.O ∈ q.l1 := (join_ax L q.hOI).1
lemma hI_l1 : q.I ∈ q.l1 := (join_ax L q.hOI).2
lemma hl1_ne_lInf : q.l1 ≠ q.lInf := fun h => q.hO_not_lInf (by rw [← h]; exact q.hO_l1)
def E : P := meet P q.hl1_ne_lInf
lemma hE_l1 : q.E ∈ q.l1 := (meet_ax P q.hl1_ne_lInf).1
lemma hE_lInf : q.E ∈ q.lInf := (meet_ax P q.hl1_ne_lInf).2
lemma hE_ne_X : q.E ≠ q.X := fun h =>
  q.hI_x ((join_eq_of_mem q.hOX q.hO_l1 (h ▸ q.hE_l1)).symm ▸ q.hI_l1)
lemma hE_ne_Y : q.E ≠ q.Y := fun h =>
  q.hI_y ((join_eq_of_mem q.hOY q.hO_l1 (h ▸ q.hE_l1)).symm ▸ q.hI_l1)
lemma hY_not_l1 : q.Y ∉ q.l1 := fun h =>
  q.hE_ne_Y ((eq_or_eq q.hE_l1 h q.hE_lInf q.hY_lInf).resolve_right q.hl1_ne_lInf)
lemma hX_not_l1 : q.X ∉ q.l1 := fun h =>
  q.hE_ne_X ((eq_or_eq q.hE_l1 h q.hE_lInf q.hX_lInf).resolve_right q.hl1_ne_lInf)

end Quad

/-- Helper: if a translation `t ∈ axisElations a` maps `p ∉ a` to `p' ∉ a` with `p, p' ∈ l` and
`c ∈ l ∩ a`, then `IsElation t c a`. -/
private lemma axisElation_center_of_line [Finite P] {a l : L} {c p : P}
    (hca : c ∈ a) (hcl : c ∈ l) (hpa : p ∉ a) (hpl : p ∈ l)
    {t : Collin P L} (ht : t ∈ axisElations a) (htp : t • p ∈ l) :
    IsElation t c a := by
  rcases ht with rfl | ⟨c', hc'a, hel⟩
  · exact (centerAxisElations c a hca).one_mem
  · by_cases ht1 : t = 1
    · subst ht1; exact (centerAxisElations c a hca).one_mem
    · have htp_ne : t • p ≠ p := fun h => ht1 (elation_eq_one_of_fix_off hel hpa h)
      have hpc' : p ≠ c' := fun h => hpa (h ▸ hc'a)
      have h1 : t • p ∈ join L hpc' := by
        rw [← hel.1.1 _ (join_ax L hpc').2, mem_smul_iff]; exact (join_ax L hpc').1
      have hl_eq : l = join L hpc' :=
        (eq_or_eq hpl htp (join_ax L hpc').1 h1).resolve_left htp_ne.symm
      have hc'l : c' ∈ l := hl_eq ▸ (join_ax L hpc').2
      have hla : l ≠ a := fun h => hpa (h ▸ hpl)
      have hcc' : c' = c := (eq_or_eq hc'l hcl hc'a hca).resolve_right hla
      exact hcc' ▸ hel

-- Core coordinatization bundle built from a Moufang plane and a fixed quadrangle.
section CoordCore

variable [Finite P] {G : Subgroup (Collin P L)}

/-- The coordinate group `R = Additive T_X` for a fixed quadrangle `q`. -/
abbrev CoordR (q : Quad P L) := Additive (centerAxisElations (P := P) q.X q.lInf q.hX_lInf)

private noncomputable def coordAddCommGroup (hM : IsMoufangIn G) (q : Quad P L) :
    AddCommGroup (CoordR q) := by
  letI : CommGroup (centerAxisElations (P := P) q.X q.lInf q.hX_lInf) :=
    { (inferInstance : Group (centerAxisElations (P := P) q.X q.lInf q.hX_lInf)) with
      mul_comm := fun a b => Subtype.ext (axisElations_comm hM q.lInf
        (Or.inr ⟨q.X, q.hX_lInf, a.2⟩) (Or.inr ⟨q.X, q.hX_lInf, b.2⟩)) }
  exact inferInstance

private def tx {q : Quad P L} (x : CoordR q) : Collin P L :=
  (Additive.toMul x).1

private lemma tx_elation {q : Quad P L} (x : CoordR q) : IsElation (tx x) q.X q.lInf :=
  (Additive.toMul x).2

private lemma tx_mem_T {q : Quad P L} (x : CoordR q) : tx x ∈ axisElations q.lInf :=
  Or.inr ⟨q.X, q.hX_lInf, tx_elation x⟩

private lemma tx_inj {q : Quad P L} : Function.Injective (tx (q := q)) := by
  intro a b h
  exact Additive.toMul.injective (Subtype.ext h)

private lemma tx_zero (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    tx (q := q) 0 = 1 := rfl

private lemma tx_add (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    letI := coordAddCommGroup hM q
    tx (x + y) = tx x * tx y := rfl

private lemma tx_neg (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    letI := coordAddCommGroup hM q
    tx (-x) = (tx x)⁻¹ := rfl

private lemma smul_not_mem_lInf {q : Quad P L} {t : Collin P L} (ht : t ∈ axisElations q.lInf)
    {p : P} (hp : p ∉ q.lInf) : t • p ∉ q.lInf := by
  have hfix : t • q.lInf = q.lInf := by
    rcases ht with rfl | ⟨_, _, hel⟩
    · exact one_smul _ _
    · exact axial_fixes_axis hel.1.2
  intro hmem
  rw [← hfix, mem_smul_iff] at hmem
  exact hp hmem

private lemma tx_smul_O_mem_lX {q : Quad P L} (x : CoordR q) : tx x • q.O ∈ q.lX := by
  have hfix : tx x • q.lX = q.lX := (tx_elation x).1.1 q.lX q.hX_lX
  rw [← hfix, mem_smul_iff]; exact q.hO_lX

/-- Given `x : CoordR q`, the unique diagonal translation `tE_of hM q x` with center `E` and
axis `lInf` whose image of `O` lies on the vertical line through `tx x • O`. -/
private noncomputable def tE_of (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    centerAxisElations (P := P) q.E q.lInf q.hE_lInf := by
  have hpx_not_inf : tx x • q.O ∉ q.lInf := smul_not_mem_lInf (tx_mem_T x) q.hO_inf
  have hpx_ne_Y : tx x • q.O ≠ q.Y := fun h => hpx_not_inf (h ▸ q.hY_lInf)
  have hv_ne_l1 : join L hpx_ne_Y ≠ q.l1 := fun h => q.hY_not_l1 (h ▸ (join_ax L hpx_ne_Y).2)
  let pd := meet P hv_ne_l1
  have hpd_l1 : pd ∈ q.l1 := (meet_ax P hv_ne_l1).2
  have hpd_ne_E : pd ≠ q.E := by
    intro h
    have hEv : q.E ∈ join L hpx_ne_Y := h ▸ (meet_ax P hv_ne_l1).1
    have hveq : join L hpx_ne_Y = q.lInf :=
      (join_eq_of_mem q.hE_ne_Y hEv (join_ax L hpx_ne_Y).2).symm.trans
        (join_eq_of_mem q.hE_ne_Y q.hE_lInf q.hY_lInf)
    exact hpx_not_inf (hveq ▸ (join_ax L hpx_ne_Y).1)
  have hO_ne_E : q.O ≠ q.E := fun h => q.hO_inf (h ▸ q.hE_lInf)
  exact Classical.choose (centerAxisElations_existsUnique hM q.hE_lInf q.hE_l1 q.hl1_ne_lInf
    q.hO_l1 hpd_l1 hO_ne_E hpd_ne_E)

private lemma tE_of_spec (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    (tE_of hM q x).1 • q.O ∈ q.l1 ∧
    (tE_of hM q x).1 • q.O ∈ join L (show tx x • q.O ≠ q.Y from
      fun h => smul_not_mem_lInf (tx_mem_T x) q.hO_inf (h ▸ q.hY_lInf)) := by
  have hpx_not_inf : tx x • q.O ∉ q.lInf := smul_not_mem_lInf (tx_mem_T x) q.hO_inf
  have hpx_ne_Y : tx x • q.O ≠ q.Y := fun h => hpx_not_inf (h ▸ q.hY_lInf)
  have hv_ne_l1 : join L hpx_ne_Y ≠ q.l1 := fun h => q.hY_not_l1 (h ▸ (join_ax L hpx_ne_Y).2)
  have hspec := (Classical.choose_spec (centerAxisElations_existsUnique hM q.hE_lInf q.hE_l1
    q.hl1_ne_lInf q.hO_l1 (meet_ax P hv_ne_l1).2
    (fun h => q.hO_inf (h ▸ q.hE_lInf))
    (fun h => by
      have hEv : q.E ∈ join L hpx_ne_Y := h ▸ (meet_ax P hv_ne_l1).1
      have hveq : join L hpx_ne_Y = q.lInf :=
        (join_eq_of_mem q.hE_ne_Y hEv (join_ax L hpx_ne_Y).2).symm.trans
          (join_eq_of_mem q.hE_ne_Y q.hE_lInf q.hY_lInf)
      exact hpx_not_inf (hveq ▸ (join_ax L hpx_ne_Y).1)))).1
  change (tE_of hM q x).1 • q.O = meet P hv_ne_l1 at hspec
  rw [hspec]
  exact ⟨(meet_ax P hv_ne_l1).2, (meet_ax P hv_ne_l1).1⟩

private noncomputable def ty (hM : IsMoufangIn G) (q : Quad P L) (y : CoordR q) : Collin P L :=
  (tx y)⁻¹ * (tE_of hM q y).1

private lemma ty_mem_T (hM : IsMoufangIn G) (q : Quad P L) (y : CoordR q) :
    ty hM q y ∈ axisElations q.lInf :=
  (axisElations q.lInf).mul_mem ((axisElations q.lInf).inv_mem (tx_mem_T y))
    (Or.inr ⟨q.E, q.hE_lInf, (tE_of hM q y).2⟩)

private lemma ty_elation (hM : IsMoufangIn G) (q : Quad P L) (y : CoordR q) :
    IsElation (ty hM q y) q.Y q.lInf := by
  have hpx_not_inf : tx y • q.O ∉ q.lInf := smul_not_mem_lInf (tx_mem_T y) q.hO_inf
  have hpx_ne_Y : tx y • q.O ≠ q.Y := fun h => hpx_not_inf (h ▸ q.hY_lInf)
  have hcomm : (tx y)⁻¹ * (tE_of hM q y).1 = (tE_of hM q y).1 * (tx y)⁻¹ :=
    axisElations_comm hM q.lInf ((axisElations q.lInf).inv_mem (tx_mem_T y))
      (Or.inr ⟨q.E, q.hE_lInf, (tE_of hM q y).2⟩)
  have hmap : ty hM q y • (tx y • q.O) = (tE_of hM q y).1 • q.O := by
    unfold ty
    rw [hcomm, mul_smul, inv_smul_smul]
  exact axisElation_center_of_line q.hY_lInf (join_ax L hpx_ne_Y).2 hpx_not_inf
    (join_ax L hpx_ne_Y).1 (ty_mem_T hM q y) (hmap.symm ▸ (tE_of_spec hM q y).2)

private lemma tx_mul_ty (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    tx x * ty hM q x = (tE_of hM q x).1 := by
  unfold ty; simp

private lemma tx_comm_ty (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    tx x * ty hM q y = ty hM q y * tx x :=
  axisElations_comm hM q.lInf (tx_mem_T x) (ty_mem_T hM q y)

private lemma ty_zero (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    ty hM q 0 = 1 := by
  letI := coordAddCommGroup hM q
  have h1 : (tE_of hM q 0).1 • q.O = q.O := by
    have hsp := tE_of_spec hM q 0
    have htx0 : tx (q := q) 0 = 1 := rfl
    have hline : join L (show tx (q := q) 0 • q.O ≠ q.Y from
        fun h => smul_not_mem_lInf (tx_mem_T 0) q.hO_inf (h ▸ q.hY_lInf)) = q.lY :=
      join_eq_of_mem _ (by rw [htx0, one_smul]; exact q.hO_lY) q.hY_lY
    have hm1 : (tE_of hM q 0).1 • q.O ∈ q.l1 := hsp.1
    have hm2 : (tE_of hM q 0).1 • q.O ∈ q.lY := hline ▸ hsp.2
    have hne : q.l1 ≠ q.lY := fun h => q.hY_not_l1 (h ▸ q.hY_lY)
    exact (eq_or_eq hm1 q.hO_l1 hm2 q.hO_lY).resolve_right hne
  have htE1 : (tE_of hM q 0).1 = 1 := elation_eq_one_of_fix_off (tE_of hM q 0).2 q.hO_inf h1
  unfold ty; rw [tx_zero hM q, htE1]; simp

private lemma ty_add (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    letI := coordAddCommGroup hM q
    ty hM q (x + y) = ty hM q x * ty hM q y := by
  letI := coordAddCommGroup hM q
  -- Show (tE_of x * tE_of y) • O = (tE_of (x + y)) • O!
  have hprod_E : IsElation ((tE_of hM q x).1 * (tE_of hM q y).1) q.E q.lInf :=
    (centerAxisElations q.E q.lInf q.hE_lInf).mul_mem (tE_of hM q x).2 (tE_of hM q y).2
  have hprod_eq : (tE_of hM q x).1 * (tE_of hM q y).1 = tx (x + y) * (ty hM q x * ty hM q y) := by
    rw [← tx_mul_ty hM q x, ← tx_mul_ty hM q y, tx_add hM q x y]
    calc (tx x * ty hM q x) * (tx y * ty hM q y)
        = tx x * (ty hM q x * tx y) * ty hM q y := by group
      _ = tx x * (tx y * ty hM q x) * ty hM q y := by rw [← tx_comm_ty hM q y x]
      _ = (tx x * tx y) * (ty hM q x * ty hM q y) := by group
  have hty_prod_Y : IsElation (ty hM q x * ty hM q y) q.Y q.lInf :=
    (centerAxisElations q.Y q.lInf q.hY_lInf).mul_mem (ty_elation hM q x) (ty_elation hM q y)
  have hmem_l1 : ((tE_of hM q x).1 * (tE_of hM q y).1) • q.O ∈ q.l1 := by
    rw [← hprod_E.1.1 q.l1 q.hE_l1, mem_smul_iff]; exact q.hO_l1
  have hpxy_not_inf : tx (x + y) • q.O ∉ q.lInf := smul_not_mem_lInf (tx_mem_T (x + y)) q.hO_inf
  have hpxy_ne_Y : tx (x + y) • q.O ≠ q.Y := fun h => hpxy_not_inf (h ▸ q.hY_lInf)
  have hmem_vert : ((tE_of hM q x).1 * (tE_of hM q y).1) • q.O ∈ join L hpxy_ne_Y := by
    rw [hprod_eq]
    have hcomm : tx (x + y) * (ty hM q x * ty hM q y) = (ty hM q x * ty hM q y) * tx (x + y) :=
      axisElations_comm hM q.lInf (tx_mem_T (x + y)) (Or.inr ⟨q.Y, q.hY_lInf, hty_prod_Y⟩)
    rw [hcomm, mul_smul, ← hty_prod_Y.1.1 (join L hpxy_ne_Y) (join_ax L hpxy_ne_Y).2, mem_smul_iff]
    exact (join_ax L hpxy_ne_Y).1
  have hne_vl1 : join L hpxy_ne_Y ≠ q.l1 := fun h => q.hY_not_l1 (h ▸ (join_ax L hpxy_ne_Y).2)
  have hpt_eq : ((tE_of hM q x).1 * (tE_of hM q y).1) • q.O = (tE_of hM q (x + y)).1 • q.O :=
    (eq_or_eq hmem_vert (tE_of_spec hM q (x + y)).2 hmem_l1 (tE_of_spec hM q (x + y)).1).resolve_right hne_vl1
  have htE_eq : (tE_of hM q x).1 * (tE_of hM q y).1 = (tE_of hM q (x + y)).1 :=
    axisElations_eq_of_map_eq (Or.inr ⟨q.E, q.hE_lInf, hprod_E⟩)
      (Or.inr ⟨q.E, q.hE_lInf, (tE_of hM q (x + y)).2⟩) q.hO_inf hpt_eq
  calc ty hM q (x + y) = (tx (x + y))⁻¹ * (tE_of hM q (x + y)).1 := rfl
    _ = (tx (x + y))⁻¹ * (tx (x + y) * (ty hM q x * ty hM q y)) := by rw [← htE_eq, hprod_eq]
    _ = ty hM q x * ty hM q y := by group

private lemma ty_neg (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    letI := coordAddCommGroup hM q
    ty hM q (-x) = (ty hM q x)⁻¹ := by
  letI := coordAddCommGroup hM q
  apply eq_inv_of_mul_eq_one_left
  rw [← ty_add hM q (-x) x, neg_add_cancel, ty_zero hM q]

private lemma ty_inj (hM : IsMoufangIn G) (q : Quad P L) :
    Function.Injective (ty hM q) := by
  letI := coordAddCommGroup hM q
  intro x y hxy
  have h1 : ty hM q (x - y) = 1 := by
    rw [sub_eq_add_neg, ty_add hM q, ty_neg hM q, hxy, mul_inv_cancel]
  have htE : (tE_of hM q (x - y)).1 = tx (x - y) := by
    rw [← tx_mul_ty hM q (x - y), h1, mul_one]
  have htx1 : tx (x - y) = 1 := by
    by_contra hne
    exact q.hE_ne_X (central_unique hne (htE ▸ (tE_of hM q (x - y)).2).1.1 (tx_elation (x - y)).1.1)
  have hsub : x - y = 0 := tx_inj (htx1.trans (tx_zero hM q).symm)
  exact sub_eq_zero.mp hsub

private lemma tx_mul_ty_eq_iff (hM : IsMoufangIn G) (q : Quad P L) (x₁ y₁ x₂ y₂ : CoordR q) :
    tx x₁ * ty hM q y₁ = tx x₂ * ty hM q y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  letI := coordAddCommGroup hM q
  constructor
  · intro h
    have h1 : tx (x₁ - x₂) = ty hM q (y₂ - y₁) := by
      rw [sub_eq_add_neg, tx_add hM q, tx_neg hM q, sub_eq_add_neg, ty_add hM q, ty_neg hM q]
      have hc : tx x₂ * ty hM q y₂ = ty hM q y₂ * tx x₂ := tx_comm_ty hM q x₂ y₂
      have hc1 : tx x₁ * ty hM q y₁ = ty hM q y₁ * tx x₁ := tx_comm_ty hM q x₁ y₁
      have hcomm2 : (tx x₂)⁻¹ * ty hM q y₂ = ty hM q y₂ * (tx x₂)⁻¹ :=
        axisElations_comm hM q.lInf ((axisElations q.lInf).inv_mem (tx_mem_T x₂)) (ty_mem_T hM q y₂)
      calc tx x₁ * (tx x₂)⁻¹
          = (tx x₁ * ty hM q y₁) * (ty hM q y₁)⁻¹ * (tx x₂)⁻¹ := by group
        _ = (tx x₂ * ty hM q y₂) * (ty hM q y₁)⁻¹ * (tx x₂)⁻¹ := by rw [h]
        _ = (ty hM q y₂ * (ty hM q y₁)⁻¹) * (tx x₂ * (tx x₂)⁻¹) := by
            have hcomm3 : tx x₂ * (ty hM q y₂ * (ty hM q y₁)⁻¹) =
                (ty hM q y₂ * (ty hM q y₁)⁻¹) * tx x₂ :=
              axisElations_comm hM q.lInf (tx_mem_T x₂)
                ((axisElations q.lInf).mul_mem (ty_mem_T hM q y₂)
                  ((axisElations q.lInf).inv_mem (ty_mem_T hM q y₁)))
            calc (tx x₂ * ty hM q y₂) * (ty hM q y₁)⁻¹ * (tx x₂)⁻¹
                = (tx x₂ * (ty hM q y₂ * (ty hM q y₁)⁻¹)) * (tx x₂)⁻¹ := by group
              _ = ((ty hM q y₂ * (ty hM q y₁)⁻¹) * tx x₂) * (tx x₂)⁻¹ := by rw [hcomm3]
              _ = (ty hM q y₂ * (ty hM q y₁)⁻¹) * (tx x₂ * (tx x₂)⁻¹) := by group
        _ = ty hM q y₂ * (ty hM q y₁)⁻¹ := by simp
    have hx : tx (x₁ - x₂) = 1 := by
      by_contra hne
      have helY : IsElation (tx (x₁ - x₂)) q.Y q.lInf := h1 ▸ ty_elation hM q (y₂ - y₁)
      exact q.hXY (central_unique hne (tx_elation (x₁ - x₂)).1.1 helY.1.1)
    have hy : ty hM q (y₂ - y₁) = 1 := h1.symm.trans hx
    exact ⟨sub_eq_zero.mp (tx_inj (hx.trans (tx_zero hM q).symm)),
      (sub_eq_zero.mp (ty_inj hM q (hy.trans (ty_zero hM q).symm))).symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Affine point with coordinates `(x, y)`. -/
private noncomputable def pt (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) : P :=
  (tx x * ty hM q y) • q.O

private lemma pt_not_inf (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    pt hM q x y ∉ q.lInf :=
  smul_not_mem_lInf ((axisElations q.lInf).mul_mem (tx_mem_T x) (ty_mem_T hM q y)) q.hO_inf

private lemma pt_eq_iff (hM : IsMoufangIn G) (q : Quad P L) (x₁ y₁ x₂ y₂ : CoordR q) :
    pt hM q x₁ y₁ = pt hM q x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have heq := axisElations_eq_of_map_eq
      ((axisElations q.lInf).mul_mem (tx_mem_T x₁) (ty_mem_T hM q y₁))
      ((axisElations q.lInf).mul_mem (tx_mem_T x₂) (ty_mem_T hM q y₂))
      q.hO_inf h
    exact (tx_mul_ty_eq_iff hM q x₁ y₁ x₂ y₂).mp heq
  · rintro ⟨rfl, rfl⟩; rfl

private lemma pt_zero_zero (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    pt hM q 0 0 = q.O := by
  letI := coordAddCommGroup hM q
  unfold pt; rw [tx_zero hM q, ty_zero hM q]; simp

private lemma tx_smul_pt (hM : IsMoufangIn G) (q : Quad P L) (a x y : CoordR q) :
    letI := coordAddCommGroup hM q
    tx a • pt hM q x y = pt hM q (a + x) y := by
  letI := coordAddCommGroup hM q
  unfold pt; rw [← mul_smul, tx_add hM q, mul_assoc]

private lemma ty_smul_pt (hM : IsMoufangIn G) (q : Quad P L) (b x y : CoordR q) :
    letI := coordAddCommGroup hM q
    ty hM q b • pt hM q x y = pt hM q x (b + y) := by
  letI := coordAddCommGroup hM q
  unfold pt
  rw [← mul_smul, ty_add hM q]
  have hc : ty hM q b * (tx x * ty hM q y) = tx x * (ty hM q b * ty hM q y) := by
    calc ty hM q b * (tx x * ty hM q y) = (ty hM q b * tx x) * ty hM q y := (mul_assoc _ _ _).symm
      _ = (tx x * ty hM q b) * ty hM q y := by rw [← tx_comm_ty hM q x b]
      _ = tx x * (ty hM q b * ty hM q y) := mul_assoc _ _ _
  rw [hc]

private lemma pt_surj (hM : IsMoufangIn G) (q : Quad P L) {p : P} (hp : p ∉ q.lInf) :
    ∃ x y : CoordR q, pt hM q x y = p := by
  -- Project p vertically onto lX -> px, and horizontally onto lY -> py
  have hpY : p ≠ q.Y := fun h => hp (h ▸ q.hY_lInf)
  have hpX : p ≠ q.X := fun h => hp (h ▸ q.hX_lInf)
  have hv_ne_lX : join L hpY ≠ q.lX := fun h => q.hY_not_lX (h ▸ (join_ax L hpY).2)
  have hh_ne_lY : join L hpX ≠ q.lY := fun h => q.hX_not_lY (h ▸ (join_ax L hpX).2)
  let px := meet P hv_ne_lX
  let py := meet P hh_ne_lY
  have hpx_ne_X : px ≠ q.X := by
    intro h
    have hXv : q.X ∈ join L hpY := h ▸ (meet_ax P hv_ne_lX).1
    have heq : join L hpY = q.lInf := (join_eq_of_mem q.hXY hXv (join_ax L hpY).2).symm
    exact hp (by rw [← heq]; exact (join_ax L hpY).1)
  have hpy_ne_Y : py ≠ q.Y := by
    intro h
    have hYh : q.Y ∈ join L hpX := h ▸ (meet_ax P hh_ne_lY).1
    have heq : join L hpX = q.lInf := (join_eq_of_mem q.hXY (join_ax L hpX).2 hYh).symm
    exact hp (by rw [← heq]; exact (join_ax L hpX).1)
  -- Find x with tx x • O = px
  obtain ⟨ux, hux_map, -⟩ := centerAxisElations_existsUnique hM q.hX_lInf q.hX_lX q.hlX_ne_lInf
    q.hO_lX (meet_ax P hv_ne_lX).2 q.hOX hpx_ne_X
  let x : CoordR q := Additive.ofMul ux
  have hx_map : tx x • q.O = px := hux_map
  -- Find y with ty y • O = py: project py horizontally onto l1 -> pd, vertically onto lX -> qx!
  have hpy_not_inf : py ∉ q.lInf := fun h =>
    hpy_ne_Y ((eq_or_eq (meet_ax P hh_ne_lY).2 q.hY_lY h q.hY_lInf).resolve_right q.hlY_ne_lInf)
  have hpy_ne_X : py ≠ q.X := fun h => hpy_not_inf (h ▸ q.hX_lInf)
  have hhy_ne_l1 : join L hpy_ne_X ≠ q.l1 := fun h => q.hX_not_l1 (h ▸ (join_ax L hpy_ne_X).2)
  let pd := meet P hhy_ne_l1
  have hpd_not_inf : pd ∉ q.lInf := by
    intro h
    have hpdE : pd = q.E := (eq_or_eq (meet_ax P hhy_ne_l1).2 q.hE_l1 h q.hE_lInf).resolve_right q.hl1_ne_lInf
    have hEh : q.E ∈ join L hpy_ne_X := hpdE ▸ (meet_ax P hhy_ne_l1).1
    exact hpy_not_inf ((join_eq_of_mem q.hE_ne_X hEh (join_ax L hpy_ne_X).2).symm.trans
      (join_eq_of_mem q.hE_ne_X q.hE_lInf q.hX_lInf) ▸ (join_ax L hpy_ne_X).1)
  have hpd_ne_Y : pd ≠ q.Y := fun h => hpd_not_inf (h ▸ q.hY_lInf)
  have hvpd_ne_lX : join L hpd_ne_Y ≠ q.lX := fun h => q.hY_not_lX (h ▸ (join_ax L hpd_ne_Y).2)
  let qx := meet P hvpd_ne_lX
  have hqx_ne_X : qx ≠ q.X := by
    intro h
    have hXv : q.X ∈ join L hpd_ne_Y := h ▸ (meet_ax P hvpd_ne_lX).1
    have heq : join L hpd_ne_Y = q.lInf := (join_eq_of_mem q.hXY hXv (join_ax L hpd_ne_Y).2).symm
    exact hpd_not_inf (by rw [← heq]; exact (join_ax L hpd_ne_Y).1)
  obtain ⟨uy, huy_map, -⟩ := centerAxisElations_existsUnique hM q.hX_lInf q.hX_lX q.hlX_ne_lInf
    q.hO_lX (meet_ax P hvpd_ne_lX).2 q.hOX hqx_ne_X
  let y : CoordR q := Additive.ofMul uy
  have hy_map : ty hM q y • q.O = py := by
    -- First show (tE_of y) • O = pd!
    have htE_pd : (tE_of hM q y).1 • q.O = pd := by
      have hsp := tE_of_spec hM q y
      have h1 : join L (show tx y • q.O ≠ q.Y from
          fun h => smul_not_mem_lInf (tx_mem_T y) q.hO_inf (h ▸ q.hY_lInf)) = join L hpd_ne_Y := by
        apply join_eq_of_mem
        · change uy.1 • q.O ∈ join L hpd_ne_Y; rw [huy_map]; exact (meet_ax P hvpd_ne_lX).1
        · exact (join_ax L hpd_ne_Y).2
      have hm2 : (tE_of hM q y).1 • q.O ∈ join L hpd_ne_Y := h1 ▸ hsp.2
      have hne : join L hpd_ne_Y ≠ q.l1 := fun h => q.hY_not_l1 (h ▸ (join_ax L hpd_ne_Y).2)
      exact (eq_or_eq hm2 (join_ax L hpd_ne_Y).1 hsp.1 (meet_ax P hhy_ne_l1).2).resolve_right hne
    -- ty y • O ∈ lY (since ty y is Y-elation) AND ty y • O = (tx y)⁻¹ • pd ∈ join(pd, X) = join(py, X)!
    have hm1 : ty hM q y • q.O ∈ q.lY := by
      rw [← (ty_elation hM q y).1.1 q.lY q.hY_lY, mem_smul_iff]; exact q.hO_lY
    have hm2 : ty hM q y • q.O ∈ join L hpy_ne_X := by
      unfold ty
      rw [mul_smul, htE_pd, ← (elation_inv (tx_elation y)).1.1 (join L hpy_ne_X) (join_ax L hpy_ne_X).2, mem_smul_iff]
      exact (meet_ax P hhy_ne_l1).1
    have hne : join L hpy_ne_X ≠ q.lY := fun h => q.hX_not_lY (h ▸ (join_ax L hpy_ne_X).2)
    exact (eq_or_eq hm2 (join_ax L hpy_ne_X).1 hm1 (meet_ax P hh_ne_lY).2).resolve_right hne
  -- Now show pt x y = p!
  refine ⟨x, y, ?_⟩
  unfold pt
  have h1 : (tx x * ty hM q y) • q.O ∈ join L hpX := by
    rw [mul_smul, hy_map]
    have hfix : tx x • join L hpX = join L hpX := (tx_elation x).1.1 _ (join_ax L hpX).2
    rw [← hfix, mem_smul_iff]; exact (meet_ax P hh_ne_lY).1
  have h2 : (tx x * ty hM q y) • q.O ∈ join L hpY := by
    rw [tx_comm_ty hM q x y, mul_smul, hx_map]
    have hfix : ty hM q y • join L hpY = join L hpY := (ty_elation hM q y).1.1 _ (join_ax L hpY).2
    rw [← hfix, mem_smul_iff]; exact (meet_ax P hv_ne_lX).1
  have hne : join L hpX ≠ join L hpY := fun h => by
    have heq : join L hpX = q.lInf := (join_eq_of_mem q.hXY (join_ax L hpX).2 (h ▸ (join_ax L hpY).2)).symm
    exact hp (by rw [← heq]; exact (join_ax L hpX).1)
  exact (eq_or_eq h1 (join_ax L hpX).1 h2 (join_ax L hpY).1).resolve_right hne

private lemma pt_mem_lX (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    letI := coordAddCommGroup hM q
    pt hM q x y ∈ q.lX ↔ y = 0 := by
  letI := coordAddCommGroup hM q
  constructor
  · intro h
    have h1 : ty hM q y • q.O ∈ q.lX := by
      have hfix := (elation_inv (tx_elation x)).1.1 q.lX q.hX_lX
      have : (tx x)⁻¹ • pt hM q x y ∈ q.lX := by rw [← hfix, mem_smul_iff]; exact h
      simpa [pt, mul_smul] using this
    have h2 : ty hM q y • q.O ∈ q.lY := by
      rw [← (ty_elation hM q y).1.1 q.lY q.hY_lY, mem_smul_iff]; exact q.hO_lY
    have hO : ty hM q y • q.O = q.O := (eq_or_eq h1 q.hO_lX h2 q.hO_lY).resolve_right q.hlX_ne_lY
    exact ty_inj hM q ((elation_eq_one_of_fix_off (ty_elation hM q y) q.hO_inf hO).trans (ty_zero hM q).symm)
  · rintro rfl; unfold pt; rw [ty_zero hM q, mul_one]; exact tx_smul_O_mem_lX x

private lemma pt_mem_lY (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    letI := coordAddCommGroup hM q
    pt hM q x y ∈ q.lY ↔ x = 0 := by
  letI := coordAddCommGroup hM q
  constructor
  · intro h
    have h1 : tx x • q.O ∈ q.lY := by
      have hfix := (elation_inv (ty_elation hM q y)).1.1 q.lY q.hY_lY
      have : (ty hM q y)⁻¹ • pt hM q x y ∈ q.lY := by rw [← hfix, mem_smul_iff]; exact h
      unfold pt at this
      rw [tx_comm_ty hM q x y, mul_smul, inv_smul_smul] at this
      exact this
    have h2 : tx x • q.O ∈ q.lX := tx_smul_O_mem_lX x
    have hO : tx x • q.O = q.O := (eq_or_eq h2 q.hO_lX h1 q.hO_lY).resolve_right q.hlX_ne_lY
    exact tx_inj ((elation_eq_one_of_fix_off (tx_elation x) q.hO_inf hO).trans (tx_zero hM q).symm)
  · rintro rfl; unfold pt; rw [tx_zero hM q, one_mul]
    rw [← (ty_elation hM q y).1.1 q.lY q.hY_lY, mem_smul_iff]; exact q.hO_lY

private lemma pt_mem_l1 (hM : IsMoufangIn G) (q : Quad P L) (x y : CoordR q) :
    pt hM q x y ∈ q.l1 ↔ x = y := by
  letI := coordAddCommGroup hM q
  constructor
  · intro h
    have h1 : ty hM q (y - x) • q.O ∈ q.l1 := by
      have hfix := (elation_inv (tE_of hM q x).2).1.1 q.l1 q.hE_l1
      have : ((tE_of hM q x).1)⁻¹ • pt hM q x y ∈ q.l1 := by rw [← hfix, mem_smul_iff]; exact h
      have heq : ((tE_of hM q x).1)⁻¹ * (tx x * ty hM q y) = ty hM q (y - x) := by
        rw [← tx_mul_ty hM q x, sub_eq_add_neg, ty_add hM q, ty_neg hM q]
        have hc : ty hM q y * (ty hM q x)⁻¹ = (ty hM q x)⁻¹ * ty hM q y :=
          axisElations_comm hM q.lInf (ty_mem_T hM q y) ((axisElations q.lInf).inv_mem (ty_mem_T hM q x))
        rw [hc]; group
      unfold pt at this
      rwa [← mul_smul, heq] at this
    have h2 : ty hM q (y - x) • q.O ∈ q.lY := by
      rw [← (ty_elation hM q (y - x)).1.1 q.lY q.hY_lY, mem_smul_iff]; exact q.hO_lY
    have hne : q.l1 ≠ q.lY := fun e => q.hY_not_l1 (e ▸ q.hY_lY)
    have hO : ty hM q (y - x) • q.O = q.O := (eq_or_eq h1 q.hO_l1 h2 q.hO_lY).resolve_right hne
    have h0 := ty_inj hM q ((elation_eq_one_of_fix_off (ty_elation hM q (y - x)) q.hO_inf hO).trans
      (ty_zero hM q).symm)
    exact (sub_eq_zero.mp h0).symm
  · rintro rfl; unfold pt; rw [tx_mul_ty hM q x]; exact (tE_of_spec hM q x).1

/-- Unit element `oneR : CoordR q` determined by `pt oneR oneR = q.I`. -/
private noncomputable def oneR (hM : IsMoufangIn G) (q : Quad P L) : CoordR q :=
  Classical.choose (pt_surj hM q q.hI_inf)

private lemma pt_oneR_oneR (hM : IsMoufangIn G) (q : Quad P L) :
    pt hM q (oneR hM q) (oneR hM q) = q.I := by
  obtain ⟨y, hy⟩ := Classical.choose_spec (pt_surj hM q q.hI_inf)
  change pt hM q (oneR hM q) y = q.I at hy
  have h1 : oneR hM q = y := (pt_mem_l1 hM q (oneR hM q) y).mp (hy.symm ▸ q.hI_l1)
  rwa [← h1] at hy

private lemma zero_ne_oneR (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    (0 : CoordR q) ≠ oneR hM q := by
  letI := coordAddCommGroup hM q
  intro h
  have hI : q.I ∈ q.lX := by
    rw [← pt_oneR_oneR hM q, pt_mem_lX hM q]; exact h.symm
  exact q.hI_x hI

/-- Vertical line `x = c`. -/
private noncomputable def vertL (hM : IsMoufangIn G) (q : Quad P L) (c : CoordR q) : L :=
  letI := coordAddCommGroup hM q
  join L (show pt hM q c 0 ≠ q.Y from fun h => pt_not_inf hM q c 0 (h ▸ q.hY_lInf))

private lemma Y_mem_vertL (hM : IsMoufangIn G) (q : Quad P L) (c : CoordR q) :
    q.Y ∈ vertL hM q c := (join_ax L _).2

private lemma pt_mem_vertL (hM : IsMoufangIn G) (q : Quad P L) (x y c : CoordR q) :
    pt hM q x y ∈ vertL hM q c ↔ x = c := by
  letI := coordAddCommGroup hM q
  constructor
  · intro h
    have htx_eq : vertL hM q c = tx c • q.lY := by
      symm
      apply smul_line_eq_of_mem (tx c) q.hOY q.hO_lY q.hY_lY
      · have h0 : tx c • q.O = pt hM q c 0 := by unfold pt; rw [ty_zero hM q, mul_one]
        rw [h0]; exact (join_ax L _).1
      · rw [(tx_elation c).1.2 q.Y q.hY_lInf]; exact Y_mem_vertL hM q c
    rw [htx_eq] at h
    have h1 : (tx c)⁻¹ • pt hM q x y ∈ q.lY := by
      have : (tx c)⁻¹ • pt hM q x y ∈ (tx c)⁻¹ • (tx c • q.lY) := (mem_smul_iff _ _ _).mpr h
      simpa using this
    rw [← tx_neg hM q c, tx_smul_pt hM q (-c) x y, pt_mem_lY hM q] at h1
    exact (eq_of_neg_add_eq_zero h1).symm
  · rintro rfl
    have h0 : pt hM q x y = ty hM q y • pt hM q x 0 := by
      rw [ty_smul_pt hM q y x 0, add_zero]
    rw [h0, ← (ty_elation hM q y).1.1 (vertL hM q x) (Y_mem_vertL hM q x), mem_smul_iff]
    exact (join_ax L _).1

private lemma vertL_ne_lInf (hM : IsMoufangIn G) (q : Quad P L) (c : CoordR q) :
    vertL hM q c ≠ q.lInf := by
  letI := coordAddCommGroup hM q
  intro h
  have h1 : pt hM q c 0 ∈ vertL hM q c := (pt_mem_vertL hM q c 0 c).mpr rfl
  rw [h] at h1
  exact pt_not_inf hM q c 0 h1

/-- Line through `O` and `(1, m)`. -/
private noncomputable def lSlope (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) : L :=
  join L (show q.O ≠ pt hM q (oneR hM q) m from by
    letI := coordAddCommGroup hM q
    intro h
    rw [← pt_zero_zero hM q, pt_eq_iff] at h
    exact zero_ne_oneR hM q h.1)

private lemma O_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    q.O ∈ lSlope hM q m := (join_ax L _).1

private lemma pt_one_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    pt hM q (oneR hM q) m ∈ lSlope hM q m := (join_ax L _).2

private lemma lSlope_ne_lInf (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    lSlope hM q m ≠ q.lInf := fun h => q.hO_not_lInf (by rw [← h]; exact O_mem_lSlope hM q m)

private noncomputable def slopePt (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) : P :=
  meet P (lSlope_ne_lInf hM q m)

private lemma slopePt_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    slopePt hM q m ∈ lSlope hM q m := (meet_ax P _).1

private lemma slopePt_mem_lInf (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    slopePt hM q m ∈ q.lInf := (meet_ax P _).2

private lemma slopePt_ne_Y (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    slopePt hM q m ≠ q.Y := by
  letI := coordAddCommGroup hM q
  intro h
  have hY : q.Y ∈ lSlope hM q m := h ▸ slopePt_mem_lSlope hM q m
  have hl : lSlope hM q m = q.lY := (join_eq_of_mem q.hOY (O_mem_lSlope hM q m) hY).symm
  have h1 : pt hM q (oneR hM q) m ∈ q.lY := hl ▸ pt_one_mem_lSlope hM q m
  exact zero_ne_oneR hM q ((pt_mem_lY hM q _ _).mp h1).symm

private lemma Y_not_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    q.Y ∉ lSlope hM q m := fun h =>
  slopePt_ne_Y hM q m ((eq_or_eq (slopePt_mem_lSlope hM q m) h (slopePt_mem_lInf hM q m) q.hY_lInf).resolve_right (lSlope_ne_lInf hM q m))

private lemma slopePt_inj (hM : IsMoufangIn G) (q : Quad P L) :
    Function.Injective (slopePt hM q) := by
  intro m₁ m₂ h
  have h1 : lSlope hM q m₁ = lSlope hM q m₂ := by
    have hO_ne : q.O ≠ slopePt hM q m₁ := fun e => q.hO_inf (e ▸ slopePt_mem_lInf hM q m₁)
    exact (join_eq_of_mem hO_ne (O_mem_lSlope hM q m₁) (slopePt_mem_lSlope hM q m₁)).symm.trans
      (join_eq_of_mem hO_ne (O_mem_lSlope hM q m₂) (h ▸ slopePt_mem_lSlope hM q m₂))
  have hm : pt hM q (oneR hM q) m₁ ∈ lSlope hM q m₂ := h1 ▸ pt_one_mem_lSlope hM q m₁
  have hv1 : pt hM q (oneR hM q) m₁ ∈ vertL hM q (oneR hM q) := (pt_mem_vertL hM q _ _ _).mpr rfl
  have hv2 : pt hM q (oneR hM q) m₂ ∈ vertL hM q (oneR hM q) := (pt_mem_vertL hM q _ _ _).mpr rfl
  have hne : vertL hM q (oneR hM q) ≠ lSlope hM q m₂ := fun e =>
    Y_not_mem_lSlope hM q m₂ (e ▸ Y_mem_vertL hM q (oneR hM q))
  have hpeq : pt hM q (oneR hM q) m₁ = pt hM q (oneR hM q) m₂ :=
    (eq_or_eq hv1 hv2 hm (pt_one_mem_lSlope hM q m₂)).resolve_right hne
  exact ((pt_eq_iff hM q _ _ _ _).mp hpeq).2

private lemma slopePt_surj (hM : IsMoufangIn G) (q : Quad P L) {M : P}
    (hM_inf : M ∈ q.lInf) (hM_ne_Y : M ≠ q.Y) : ∃ m : CoordR q, slopePt hM q m = M := by
  have hOM : q.O ≠ M := fun h => q.hO_inf (h ▸ hM_inf)
  have hv_ne : vertL hM q (oneR hM q) ≠ join L hOM := fun h => by
    have hY : q.Y ∈ join L hOM := h ▸ Y_mem_vertL hM q (oneR hM q)
    have hl : join L hOM = q.lInf := (join_eq_of_mem hM_ne_Y (join_ax L hOM).2 hY).symm.trans
      (join_eq_of_mem hM_ne_Y hM_inf q.hY_lInf)
    exact q.hO_not_lInf (by rw [← hl]; exact (join_ax L hOM).1)
  let p := meet P hv_ne
  have hp_not_inf : p ∉ q.lInf := by
    intro h
    have hne1 : vertL hM q (oneR hM q) ≠ q.lInf := vertL_ne_lInf hM q (oneR hM q)
    have hpY : p = q.Y := (eq_or_eq (meet_ax P hv_ne).1 (Y_mem_vertL hM q _) h q.hY_lInf).resolve_right hne1
    have hY_OM : q.Y ∈ join L hOM := hpY ▸ (meet_ax P hv_ne).2
    have hOM_ne : join L hOM ≠ q.lInf := fun e => q.hO_not_lInf (by rw [← e]; exact (join_ax L hOM).1)
    exact hM_ne_Y ((eq_or_eq (join_ax L hOM).2 hY_OM hM_inf q.hY_lInf).resolve_right hOM_ne)
  obtain ⟨x, m, hxm⟩ := pt_surj hM q hp_not_inf
  have hx1 : x = oneR hM q := (pt_mem_vertL hM q x m (oneR hM q)).mp (hxm.symm ▸ (meet_ax P hv_ne).1)
  subst hx1
  refine ⟨m, ?_⟩
  have hl_eq : lSlope hM q m = join L hOM := by
    apply join_eq_of_mem
    · exact (join_ax L hOM).1
    · rw [hxm]; exact (meet_ax P hv_ne).2
  have hM_sl : M ∈ lSlope hM q m := hl_eq ▸ (join_ax L hOM).2
  exact (eq_or_eq (slopePt_mem_lSlope hM q m) hM_sl (slopePt_mem_lInf hM q m) hM_inf).resolve_right
    (lSlope_ne_lInf hM q m)

/-- Multiplication `mulR m x`: the unique `y` such that `(x, y) ∈ lSlope m`. -/
private lemma exists_mulR (hM : IsMoufangIn G) (q : Quad P L) (m x : CoordR q) :
    ∃ y : CoordR q, pt hM q x y ∈ lSlope hM q m := by
  have hne : vertL hM q x ≠ lSlope hM q m := fun h =>
    Y_not_mem_lSlope hM q m (h ▸ Y_mem_vertL hM q x)
  let p := meet P hne
  have hp_not_inf : p ∉ q.lInf := by
    intro h
    have hp_sl : p = slopePt hM q m :=
      (eq_or_eq (meet_ax P hne).2 (slopePt_mem_lSlope hM q m) h (slopePt_mem_lInf hM q m)).resolve_right
        (lSlope_ne_lInf hM q m)
    have hne2 : vertL hM q x ≠ q.lInf := vertL_ne_lInf hM q x
    have hp_Y : p = q.Y :=
      (eq_or_eq (meet_ax P hne).1 (Y_mem_vertL hM q x) h q.hY_lInf).resolve_right hne2
    exact slopePt_ne_Y hM q m (hp_sl.symm.trans hp_Y)
  obtain ⟨x', y, hxy⟩ := pt_surj hM q hp_not_inf
  have hxx : x' = x := (pt_mem_vertL hM q x' y x).mp (hxy.symm ▸ (meet_ax P hne).1)
  subst hxx
  exact ⟨y, hxy.symm ▸ (meet_ax P hne).2⟩

private noncomputable def mulR (hM : IsMoufangIn G) (q : Quad P L) (m x : CoordR q) : CoordR q :=
  Classical.choose (exists_mulR hM q m x)

private lemma pt_mulR_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m x : CoordR q) :
    pt hM q x (mulR hM q m x) ∈ lSlope hM q m :=
  Classical.choose_spec (exists_mulR hM q m x)

private lemma pt_mem_lSlope (hM : IsMoufangIn G) (q : Quad P L) (m x y : CoordR q) :
    pt hM q x y ∈ lSlope hM q m ↔ y = mulR hM q m x := by
  constructor
  · intro h
    have hv1 : pt hM q x y ∈ vertL hM q x := (pt_mem_vertL hM q x y x).mpr rfl
    have hv2 : pt hM q x (mulR hM q m x) ∈ vertL hM q x := (pt_mem_vertL hM q x _ x).mpr rfl
    have hne : vertL hM q x ≠ lSlope hM q m := fun e =>
      Y_not_mem_lSlope hM q m (e ▸ Y_mem_vertL hM q x)
    have heq := (eq_or_eq hv1 hv2 h (pt_mulR_mem_lSlope hM q m x)).resolve_right hne
    exact ((pt_eq_iff hM q _ _ _ _).mp heq).2
  · rintro rfl; exact pt_mulR_mem_lSlope hM q m x

private lemma mulR_one (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    mulR hM q m (oneR hM q) = m :=
  ((pt_mem_lSlope hM q m (oneR hM q) m).mp (pt_one_mem_lSlope hM q m)).symm

private lemma one_mulR (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    mulR hM q (oneR hM q) x = x := by
  have hl : lSlope hM q (oneR hM q) = q.l1 := by
    apply join_eq_of_mem
    · exact q.hO_l1
    · rw [pt_oneR_oneR hM q]; exact q.hI_l1
  exact ((pt_mem_lSlope hM q (oneR hM q) x x).mp (hl.symm ▸ (pt_mem_l1 hM q x x).mpr rfl)).symm

private lemma zero_mulR (hM : IsMoufangIn G) (q : Quad P L) (x : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q 0 x = 0 := by
  letI := coordAddCommGroup hM q
  have hl : lSlope hM q 0 = q.lX := by
    apply join_eq_of_mem
    · exact q.hO_lX
    · exact (pt_mem_lX hM q (oneR hM q) 0).mpr rfl
  exact ((pt_mem_lSlope hM q 0 x 0).mp (hl.symm ▸ (pt_mem_lX hM q x 0).mpr rfl)).symm

private lemma mulR_zero (hM : IsMoufangIn G) (q : Quad P L) (m : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q m 0 = 0 := by
  letI := coordAddCommGroup hM q
  exact ((pt_mem_lSlope hM q m 0 0).mp (by rw [pt_zero_zero hM q]; exact O_mem_lSlope hM q m)).symm

private lemma left_distribR (hM : IsMoufangIn G) (q : Quad P L) (m x₁ x₂ : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q m (x₁ + x₂) = mulR hM q m x₁ + mulR hM q m x₂ := by
  letI := coordAddCommGroup hM q
  let t1 := tx x₁ * ty hM q (mulR hM q m x₁)
  let t2 := tx x₂ * ty hM q (mulR hM q m x₂)
  have ht1 : IsElation t1 (slopePt hM q m) q.lInf :=
    axisElation_center_of_line (slopePt_mem_lInf hM q m) (slopePt_mem_lSlope hM q m)
      q.hO_inf (O_mem_lSlope hM q m)
      ((axisElations q.lInf).mul_mem (tx_mem_T x₁) (ty_mem_T hM q _))
      (pt_mulR_mem_lSlope hM q m x₁)
  have ht2 : IsElation t2 (slopePt hM q m) q.lInf :=
    axisElation_center_of_line (slopePt_mem_lInf hM q m) (slopePt_mem_lSlope hM q m)
      q.hO_inf (O_mem_lSlope hM q m)
      ((axisElations q.lInf).mul_mem (tx_mem_T x₂) (ty_mem_T hM q _))
      (pt_mulR_mem_lSlope hM q m x₂)
  have hprod : IsElation (t1 * t2) (slopePt hM q m) q.lInf :=
    (centerAxisElations (slopePt hM q m) q.lInf (slopePt_mem_lInf hM q m)).mul_mem ht1 ht2
  have hprod_eq : t1 * t2 = tx (x₁ + x₂) * ty hM q (mulR hM q m x₁ + mulR hM q m x₂) := by
    rw [tx_add hM q, ty_add hM q]
    calc (tx x₁ * ty hM q (mulR hM q m x₁)) * (tx x₂ * ty hM q (mulR hM q m x₂))
        = tx x₁ * (ty hM q (mulR hM q m x₁) * tx x₂) * ty hM q (mulR hM q m x₂) := by group
      _ = tx x₁ * (tx x₂ * ty hM q (mulR hM q m x₁)) * ty hM q (mulR hM q m x₂) := by
          rw [← tx_comm_ty hM q x₂ (mulR hM q m x₁)]
      _ = (tx x₁ * tx x₂) * (ty hM q (mulR hM q m x₁) * ty hM q (mulR hM q m x₂)) := by group
  have hmem : pt hM q (x₁ + x₂) (mulR hM q m x₁ + mulR hM q m x₂) ∈ lSlope hM q m := by
    unfold pt; rw [← hprod_eq, ← hprod.1.1 (lSlope hM q m) (slopePt_mem_lSlope hM q m), mem_smul_iff]
    exact O_mem_lSlope hM q m
  exact ((pt_mem_lSlope hM q m (x₁ + x₂) _).mp hmem).symm

/-- Non-vertical affine line `y = m * x + b`. -/
private noncomputable def affLine (hM : IsMoufangIn G) (q : Quad P L) (m b : CoordR q) : L :=
  ty hM q b • lSlope hM q m

private lemma pt_mem_affLine (hM : IsMoufangIn G) (q : Quad P L) (x y m b : CoordR q) :
    letI := coordAddCommGroup hM q
    pt hM q x y ∈ affLine hM q m b ↔ y = mulR hM q m x + b := by
  letI := coordAddCommGroup hM q
  unfold affLine
  rw [← mem_smul_iff (ty hM q (-b))]
  have h1 : ty hM q (-b) • (ty hM q b • lSlope hM q m) = lSlope hM q m := by
    rw [ty_neg hM q, inv_smul_smul]
  rw [h1, ty_smul_pt hM q (-b) x y, pt_mem_lSlope hM q]
  constructor
  · intro h; calc y = b + (-b + y) := by abel
      _ = b + mulR hM q m x := by rw [h]
      _ = mulR hM q m x + b := add_comm _ _
  · intro h; rw [h]; abel

private lemma slopePt_mem_affLine (hM : IsMoufangIn G) (q : Quad P L) (m' m b : CoordR q) :
    slopePt hM q m' ∈ affLine hM q m b ↔ m' = m := by
  unfold affLine
  have hfix : ty hM q b • slopePt hM q m' = slopePt hM q m' :=
    (ty_elation hM q b).1.2 (slopePt hM q m') (slopePt_mem_lInf hM q m')
  rw [← hfix, mem_smul_iff]
  constructor
  · intro h
    have h1 : slopePt hM q m' = slopePt hM q m :=
      (eq_or_eq h (slopePt_mem_lSlope hM q m) (slopePt_mem_lInf hM q m') (slopePt_mem_lInf hM q m)).resolve_right
        (lSlope_ne_lInf hM q m)
    exact slopePt_inj hM q h1
  · rintro rfl; exact slopePt_mem_lSlope hM q m'

private lemma Y_not_mem_affLine (hM : IsMoufangIn G) (q : Quad P L) (m b : CoordR q) :
    q.Y ∉ affLine hM q m b := by
  unfold affLine
  have hfix : ty hM q b • q.Y = q.Y := (ty_elation hM q b).1.2 q.Y q.hY_lInf
  rw [← hfix, mem_smul_iff]
  exact Y_not_mem_lSlope hM q m

private lemma affLine_ne_lInf (hM : IsMoufangIn G) (q : Quad P L) (m b : CoordR q) :
    affLine hM q m b ≠ q.lInf := by
  letI := coordAddCommGroup hM q
  intro h
  have h1 : pt hM q 0 b ∈ affLine hM q m b := (pt_mem_affLine hM q 0 b m b).mpr (by rw [mulR_zero hM q, zero_add])
  rw [h] at h1
  exact pt_not_inf hM q 0 b h1

private lemma slopePt_not_mem_vertL (hM : IsMoufangIn G) (q : Quad P L) (m c : CoordR q) :
    slopePt hM q m ∉ vertL hM q c := by
  letI := coordAddCommGroup hM q
  intro h
  have hne : vertL hM q c ≠ q.lInf := vertL_ne_lInf hM q c
  exact slopePt_ne_Y hM q m
    ((eq_or_eq h (Y_mem_vertL hM q c) (slopePt_mem_lInf hM q m) q.hY_lInf).resolve_right hne)

private lemma line_cases (hM : IsMoufangIn G) (q : Quad P L) (l : L) :
    l = q.lInf ∨ (∃ c : CoordR q, l = vertL hM q c) ∨ (∃ m b : CoordR q, l = affLine hM q m b) := by
  letI := coordAddCommGroup hM q
  by_cases hinf : l = q.lInf
  · exact Or.inl hinf
  · by_cases hY : q.Y ∈ l
    · right; left
      have hne : l ≠ q.lX := fun h => q.hY_not_lX (h ▸ hY)
      let px := meet P hne
      have hpx_not_inf : px ∉ q.lInf := fun h =>
        q.hY_not_lX ((eq_or_eq (meet_ax P hne).1 hY h q.hY_lInf).resolve_right hinf ▸ (meet_ax P hne).2)
      obtain ⟨c, y, hcy⟩ := pt_surj hM q hpx_not_inf
      have hy0 : y = 0 := (pt_mem_lX hM q c y).mp (hcy.symm ▸ (meet_ax P hne).2)
      subst hy0
      refine ⟨c, ?_⟩
      exact (join_eq_of_mem (show pt hM q c 0 ≠ q.Y from fun e => pt_not_inf hM q c 0 (e ▸ q.hY_lInf))
        (hcy.symm ▸ (meet_ax P hne).1) hY).symm
    · right; right
      let M := meet P hinf
      have hM_ne_Y : M ≠ q.Y := fun h => hY (h ▸ (meet_ax P hinf).1)
      obtain ⟨m, hm⟩ := slopePt_surj hM q (meet_ax P hinf).2 hM_ne_Y
      have hneY : l ≠ q.lY := fun h => hY (h ▸ q.hY_lY)
      let py := meet P hneY
      have hpy_not_inf : py ∉ q.lInf := fun h =>
        hY ((eq_or_eq (meet_ax P hneY).2 q.hY_lY h q.hY_lInf).resolve_right q.hlY_ne_lInf ▸ (meet_ax P hneY).1)
      obtain ⟨x, b, hxb⟩ := pt_surj hM q hpy_not_inf
      have hx0 : x = 0 := (pt_mem_lY hM q x b).mp (hxb.symm ▸ (meet_ax P hneY).2)
      subst hx0
      refine ⟨m, b, ?_⟩
      have h1 : pt hM q 0 b ∈ affLine hM q m b := by
        rw [pt_mem_affLine hM q, mulR_zero hM q, zero_add]
      have h2 : slopePt hM q m ∈ affLine hM q m b := (slopePt_mem_affLine hM q m m b).mpr rfl
      have hne_pt : pt hM q 0 b ≠ slopePt hM q m := fun e => pt_not_inf hM q 0 b (e ▸ slopePt_mem_lInf hM q m)
      exact (eq_or_eq (hxb.symm ▸ (meet_ax P hneY).1) (hm.symm ▸ (meet_ax P hinf).1) h1 h2).resolve_left hne_pt

/-- Step 5.2: Shears with center `Y` and axis `lY` prove `right_distribR`. -/
private lemma right_distribR (hM : IsMoufangIn G) (q : Quad P L) (m s x : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q (m + s) x = mulR hM q m x + mulR hM q s x := by
  letI := coordAddCommGroup hM q
  have hv1_ne : vertL hM q (oneR hM q) ≠ q.lY := fun h =>
    zero_ne_oneR hM q ((pt_mem_lY hM q (oneR hM q) 0).mp (h ▸ (pt_mem_vertL hM q (oneR hM q) 0 _).mpr rfl)).symm
  have hp10_ne_Y : pt hM q (oneR hM q) 0 ≠ q.Y := fun h => pt_not_inf hM q _ _ (h ▸ q.hY_lInf)
  have hp1s_ne_Y : pt hM q (oneR hM q) s ≠ q.Y := fun h => pt_not_inf hM q _ _ (h ▸ q.hY_lInf)
  obtain ⟨σ, -, hσ, hσ_map⟩ := hM q.lY q.Y q.hY_lY (vertL hM q (oneR hM q))
    (Y_mem_vertL hM q (oneR hM q)) hv1_ne (pt hM q (oneR hM q) 0) (pt hM q (oneR hM q) s)
    ((pt_mem_vertL hM q _ _ _).mpr rfl) ((pt_mem_vertL hM q _ _ _).mpr rfl) hp10_ne_Y hp1s_ne_Y
  have hσ_O : σ • q.O = q.O := hσ.1.2 q.O q.hO_lY
  have hσ_lInf : σ • q.lInf = q.lInf := hσ.1.1 q.lInf q.hY_lInf
  -- σ commutes with every ty b!
  have hσ_comm_ty : ∀ b : CoordR q, σ * ty hM q b = ty hM q b * σ := by
    intro b
    have hconj : IsElation (σ * ty hM q b * σ⁻¹) (σ • q.Y) (σ • q.lInf) :=
      elation_conj (k := σ) (ty_elation hM q b)
    rw [hσ.1.2 q.Y q.hY_lY, hσ_lInf] at hconj
    have heq_O : (σ * ty hM q b * σ⁻¹) • q.O = ty hM q b • q.O := by
      have h1 : ty hM q b • q.O ∈ q.lY := by
        rw [← (ty_elation hM q b).1.1 q.lY q.hY_lY, mem_smul_iff]; exact q.hO_lY
      have hinvO : σ⁻¹ • q.O = q.O := by rw [inv_smul_eq_iff]; exact hσ_O.symm
      calc (σ * ty hM q b * σ⁻¹) • q.O = σ • (ty hM q b • (σ⁻¹ • q.O)) := by simp [mul_smul]
        _ = σ • (ty hM q b • q.O) := by rw [hinvO]
        _ = ty hM q b • q.O := hσ.1.2 _ h1
    have hEq := axisElations_eq_of_map_eq (Or.inr ⟨q.Y, q.hY_lInf, hconj⟩)
      (ty_mem_T hM q b) q.hO_inf heq_O
    calc σ * ty hM q b = (σ * ty hM q b * σ⁻¹) * σ := by group
      _ = ty hM q b * σ := by rw [hEq]
  -- σ • lX = lSlope s!
  have hσ_lX : σ • q.lX = lSlope hM q s :=
    smul_line_eq_of_mem σ (show q.O ≠ pt hM q (oneR hM q) 0 from by
      intro h; rw [← pt_zero_zero hM q, pt_eq_iff] at h; exact zero_ne_oneR hM q h.1)
      q.hO_lX ((pt_mem_lX hM q _ _).mpr rfl)
      (by rw [hσ_O]; exact O_mem_lSlope hM q s)
      (by rw [hσ_map]; exact pt_one_mem_lSlope hM q s)
  -- σ • pt u 0 = pt u (mulR s u)!
  have hσ_pt0 : ∀ u : CoordR q, σ • pt hM q u 0 = pt hM q u (mulR hM q s u) := by
    intro u
    have hv : σ • pt hM q u 0 ∈ vertL hM q u := by
      rw [← hσ.1.1 (vertL hM q u) (Y_mem_vertL hM q u), mem_smul_iff]
      exact (pt_mem_vertL hM q u 0 u).mpr rfl
    have hsl : σ • pt hM q u 0 ∈ lSlope hM q s := by
      rw [← hσ_lX, mem_smul_iff]; exact (pt_mem_lX hM q u 0).mpr rfl
    have hne : vertL hM q u ≠ lSlope hM q s := fun e => Y_not_mem_lSlope hM q s (e ▸ Y_mem_vertL hM q u)
    exact (eq_or_eq hv ((pt_mem_vertL hM q u _ u).mpr rfl) hsl (pt_mulR_mem_lSlope hM q s u)).resolve_right hne
  -- σ • pt u v = pt u (v + mulR s u)!
  have hσ_pt : ∀ u v : CoordR q, σ • pt hM q u v = pt hM q u (v + mulR hM q s u) := by
    intro u v
    have h1 : pt hM q u v = ty hM q v • pt hM q u 0 := by rw [ty_smul_pt hM q, add_zero]
    rw [h1, ← mul_smul, hσ_comm_ty v, mul_smul, hσ_pt0 u, ty_smul_pt hM q]
  -- σ • lSlope m = lSlope (m + s)!
  have hσ_lSlope : σ • lSlope hM q m = lSlope hM q (m + s) :=
    smul_line_eq_of_mem σ (show q.O ≠ pt hM q (oneR hM q) m from by
      intro h; rw [← pt_zero_zero hM q, pt_eq_iff] at h; exact zero_ne_oneR hM q h.1)
      (O_mem_lSlope hM q m) (pt_one_mem_lSlope hM q m)
      (by rw [hσ_O]; exact O_mem_lSlope hM q (m + s))
      (by rw [hσ_pt (oneR hM q) m, mulR_one hM q]; exact pt_one_mem_lSlope hM q (m + s))
  -- Apply to pt x (mulR m x) ∈ lSlope m!
  have hmem : pt hM q x (mulR hM q m x + mulR hM q s x) ∈ lSlope hM q (m + s) := by
    rw [← hσ_pt x (mulR hM q m x), ← hσ_lSlope, mem_smul_iff]
    exact pt_mulR_mem_lSlope hM q m x
  exact ((pt_mem_lSlope hM q (m + s) x _).mp hmem).symm

private lemma mulR_neg (hM : IsMoufangIn G) (q : Quad P L) (a b : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q a (-b) = -mulR hM q a b := by
  letI := coordAddCommGroup hM q
  apply eq_neg_of_add_eq_zero_left
  rw [← left_distribR hM q, neg_add_cancel, mulR_zero hM q]

private lemma neg_mulR (hM : IsMoufangIn G) (q : Quad P L) (a b : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q (-a) b = -mulR hM q a b := by
  letI := coordAddCommGroup hM q
  apply eq_neg_of_add_eq_zero_left
  rw [← right_distribR hM q, neg_add_cancel, zero_mulR hM q]

private lemma mulR_sub (hM : IsMoufangIn G) (q : Quad P L) (a b c : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q a (b - c) = mulR hM q a b - mulR hM q a c := by
  letI := coordAddCommGroup hM q
  rw [sub_eq_add_neg, left_distribR hM q, mulR_neg hM q, ← sub_eq_add_neg]

private lemma sub_mulR (hM : IsMoufangIn G) (q : Quad P L) (a b c : CoordR q) :
    letI := coordAddCommGroup hM q
    mulR hM q (a - b) c = mulR hM q a c - mulR hM q b c := by
  letI := coordAddCommGroup hM q
  rw [sub_eq_add_neg, right_distribR hM q, neg_mulR hM q, ← sub_eq_add_neg]

/-- Step 5.3a: Elation `τ ∈ T(O, lY)` sending `(1, 0) ↦ X` gives right inverse property! -/
private lemma exists_right_inv_prop (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    ∀ u : CoordR q, u ≠ 0 → ∃ v : CoordR q, ∀ m : CoordR q, mulR hM q (mulR hM q m u) v = m := by
  letI := coordAddCommGroup hM q
  have hp10_ne_O : pt hM q (oneR hM q) 0 ≠ q.O := by
    intro h; rw [← pt_zero_zero hM q, pt_eq_iff] at h; exact zero_ne_oneR hM q h.1.symm
  obtain ⟨τ, -, hτ, hτ_map⟩ := hM q.lY q.O q.hO_lY q.lX q.hO_lX q.hlX_ne_lY
    (pt hM q (oneR hM q) 0) q.X ((pt_mem_lX hM q _ _).mpr rfl) q.hX_lX hp10_ne_O q.hOX.symm
  have hτ_Y : τ • q.Y = q.Y := hτ.1.2 q.Y q.hY_lY
  have hτ_v1 : τ • vertL hM q (oneR hM q) = q.lInf :=
    smul_line_eq_of_mem τ (show pt hM q (oneR hM q) 0 ≠ q.Y from fun h => pt_not_inf hM q _ _ (h ▸ q.hY_lInf))
      ((pt_mem_vertL hM q _ _ _).mpr rfl) (Y_mem_vertL hM q _)
      (by rw [hτ_map]; exact q.hX_lInf) (by rw [hτ_Y]; exact q.hY_lInf)
  have hτ_pt1 : ∀ m : CoordR q, τ • pt hM q (oneR hM q) m = slopePt hM q m := by
    intro m
    have h1 : τ • pt hM q (oneR hM q) m ∈ q.lInf := by
      rw [← hτ_v1, mem_smul_iff]; exact (pt_mem_vertL hM q _ _ _).mpr rfl
    have h2 : τ • pt hM q (oneR hM q) m ∈ lSlope hM q m := by
      rw [← hτ.1.1 (lSlope hM q m) (O_mem_lSlope hM q m), mem_smul_iff]
      exact pt_one_mem_lSlope hM q m
    exact (eq_or_eq h2 (slopePt_mem_lSlope hM q m) h1 (slopePt_mem_lInf hM q m)).resolve_right
      (lSlope_ne_lInf hM q m)
  have hτ_horiz : ∀ v : CoordR q, τ • affLine hM q 0 v = affLine hM q v v := by
    intro v
    have hne : pt hM q 0 v ≠ pt hM q (oneR hM q) v := fun h =>
      zero_ne_oneR hM q ((pt_eq_iff hM q _ _ _ _).mp h).1
    apply smul_line_eq_of_mem τ hne
    · rw [pt_mem_affLine hM q, zero_mulR hM q, zero_add]
    · rw [pt_mem_affLine hM q, zero_mulR hM q, zero_add]
    · rw [hτ.1.2 (pt hM q 0 v) ((pt_mem_lY hM q 0 v).mpr rfl), pt_mem_affLine hM q, mulR_zero hM q, zero_add]
    · rw [hτ_pt1 v]; exact (slopePt_mem_affLine hM q v v v).mpr rfl
  intro u hu
  let a := oneR hM q - u
  have ha_ne_1 : a ≠ oneR hM q := fun h => hu (sub_eq_self.mp h)
  have hva_ne_v1 : vertL hM q a ≠ vertL hM q (oneR hM q) := fun h =>
    ha_ne_1 ((pt_mem_vertL hM q a 0 (oneR hM q)).mp (h ▸ (pt_mem_vertL hM q a 0 a).mpr rfl))
  have hτva_ne_inf : τ • vertL hM q a ≠ q.lInf := by
    rw [← hτ_v1]; exact τ.toL.injective.ne hva_ne_v1
  have hY_τva : q.Y ∈ τ • vertL hM q a := by
    rw [← hτ_Y, mem_smul_iff]; exact Y_mem_vertL hM q a
  obtain ⟨fa, hfa⟩ : ∃ fa : CoordR q, τ • vertL hM q a = vertL hM q fa := by
    rcases line_cases hM q (τ • vertL hM q a) with hinf | ⟨fa, hfa⟩ | ⟨m', b', hmb⟩
    · exact absurd hinf hτva_ne_inf
    · exact ⟨fa, hfa⟩
    · exact absurd (hmb ▸ hY_τva) (Y_not_mem_affLine hM q m' b')
  refine ⟨fa + oneR hM q, fun m => ?_⟩
  -- Apply τ to pt a (mulR m a)!
  have hp_not_inf : τ • pt hM q a (mulR hM q m a) ∉ q.lInf := by
    intro h
    have hne : vertL hM q fa ≠ q.lInf := vertL_ne_lInf hM q fa
    have h1 : τ • pt hM q a (mulR hM q m a) ∈ vertL hM q fa := by
      rw [← hfa, mem_smul_iff]; exact (pt_mem_vertL hM q a _ a).mpr rfl
    have hYeq : τ • pt hM q a (mulR hM q m a) = q.Y :=
      (eq_or_eq h1 (Y_mem_vertL hM q fa) h q.hY_lInf).resolve_right hne
    have hpeq : pt hM q a (mulR hM q m a) = q.Y := τ.toP.injective (hYeq.trans hτ_Y.symm)
    exact pt_not_inf hM q a (mulR hM q m a) (hpeq ▸ q.hY_lInf)
  obtain ⟨x', y', hxy'⟩ := pt_surj hM q hp_not_inf
  have hx' : x' = fa := by
    have h1 : pt hM q x' y' ∈ vertL hM q fa := by
      rw [hxy', ← hfa, mem_smul_iff]; exact (pt_mem_vertL hM q a _ a).mpr rfl
    exact (pt_mem_vertL hM q x' y' fa).mp h1
  rw [hx'] at hxy'
  have hy1 : y' = mulR hM q m fa := by
    have h1 : pt hM q fa y' ∈ lSlope hM q m := by
      rw [hxy', ← hτ.1.1 (lSlope hM q m) (O_mem_lSlope hM q m), mem_smul_iff]
      exact pt_mulR_mem_lSlope hM q m a
    exact (pt_mem_lSlope hM q m fa y').mp h1
  have hy2 : y' = mulR hM q (mulR hM q m a) fa + mulR hM q m a := by
    have h1 : pt hM q fa y' ∈ affLine hM q (mulR hM q m a) (mulR hM q m a) := by
      rw [hxy', ← hτ_horiz (mulR hM q m a), mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
    exact (pt_mem_affLine hM q fa y' _ _).mp h1
  have hkey : mulR hM q m fa = mulR hM q (mulR hM q m a) fa + mulR hM q m a := hy1.symm.trans hy2
  have hua : u = oneR hM q - a := by show u = oneR hM q - (oneR hM q - u); abel
  calc mulR hM q (mulR hM q m u) (fa + oneR hM q)
      = mulR hM q (mulR hM q m (oneR hM q - a)) (fa + oneR hM q) := by rw [← hua]
    _ = mulR hM q (m - mulR hM q m a) (fa + oneR hM q) := by rw [mulR_sub hM q, mulR_one hM q]
    _ = mulR hM q (m - mulR hM q m a) fa + mulR hM q (m - mulR hM q m a) (oneR hM q) := left_distribR hM q _ _ _
    _ = (mulR hM q m fa - mulR hM q (mulR hM q m a) fa) + (m - mulR hM q m a) := by
        rw [sub_mulR hM q, mulR_one hM q]
    _ = m := by rw [hkey]; abel

private noncomputable def invR (hM : IsMoufangIn G) (q : Quad P L) (u : CoordR q) : CoordR q :=
  letI := coordAddCommGroup hM q
  open Classical in if hu : u = 0 then 0 else Classical.choose (exists_right_inv_prop hM q u hu)

private lemma right_inv_propR (hM : IsMoufangIn G) (q : Quad P L) (u : CoordR q) :
    letI := coordAddCommGroup hM q
    u ≠ 0 → ∀ m : CoordR q, mulR hM q (mulR hM q m u) (invR hM q u) = m := by
  letI := coordAddCommGroup hM q
  intro hu m
  unfold invR
  rw [dif_neg hu]
  exact Classical.choose_spec (exists_right_inv_prop hM q u hu) m

private lemma mul_invR_self (hM : IsMoufangIn G) (q : Quad P L) (u : CoordR q) :
    letI := coordAddCommGroup hM q
    u ≠ 0 → mulR hM q u (invR hM q u) = oneR hM q := by
  letI := coordAddCommGroup hM q
  intro hu
  have := right_inv_propR hM q u hu (oneR hM q)
  rwa [one_mulR hM q] at this

private lemma invR_ne_zero (hM : IsMoufangIn G) (q : Quad P L) (u : CoordR q) :
    letI := coordAddCommGroup hM q
    u ≠ 0 → invR hM q u ≠ 0 := by
  letI := coordAddCommGroup hM q
  intro hu h0
  have h1 := mul_invR_self hM q u hu
  rw [h0, mulR_zero hM q] at h1
  exact zero_ne_oneR hM q h1

private lemma invR_invR (hM : IsMoufangIn G) (q : Quad P L) (u : CoordR q) :
    letI := coordAddCommGroup hM q
    u ≠ 0 → invR hM q (invR hM q u) = u := by
  letI := coordAddCommGroup hM q
  intro hu
  have h1 := right_inv_propR hM q (invR hM q u) (invR_ne_zero hM q u hu) u
  rw [mul_invR_self hM q u hu, one_mulR hM q] at h1
  exact h1

private lemma mulR_left_inj (hM : IsMoufangIn G) (q : Quad P L) {u x₁ x₂ : CoordR q} :
    letI := coordAddCommGroup hM q
    u ≠ 0 → mulR hM q u x₁ = mulR hM q u x₂ → x₁ = x₂ := by
  letI := coordAddCommGroup hM q
  intro hu heq
  have hsub : mulR hM q u (x₁ - x₂) = 0 := by rw [mulR_sub hM q, heq, sub_self]
  by_contra hne
  have hne' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have := right_inv_propR hM q (x₁ - x₂) hne' u
  rw [hsub, zero_mulR hM q] at this
  exact hu this.symm

/-- Step 5.3b: Elation `τ' ∈ T(O, lX)` sending `(0, 1) ↦ Y` gives left inverse property! -/
private lemma left_inv_propR (hM : IsMoufangIn G) (q : Quad P L) :
    letI := coordAddCommGroup hM q
    ∀ a : CoordR q, a ≠ 0 → ∀ y : CoordR q, mulR hM q (invR hM q a) (mulR hM q a y) = y := by
  letI := coordAddCommGroup hM q
  have hp01_ne_O : pt hM q 0 (oneR hM q) ≠ q.O := by
    intro h; rw [← pt_zero_zero hM q, pt_eq_iff] at h; exact zero_ne_oneR hM q h.2.symm
  obtain ⟨τ', -, hτ', hτ'_map⟩ := hM q.lX q.O q.hO_lX q.lY q.hO_lY q.hlX_ne_lY.symm
    (pt hM q 0 (oneR hM q)) q.Y ((pt_mem_lY hM q _ _).mpr rfl) q.hY_lY hp01_ne_O q.hOY.symm
  have hτ'_X : τ' • q.X = q.X := hτ'.1.2 q.X q.hX_lX
  have hX_eq_sl0 : slopePt hM q 0 = q.X := by
    have hl0 : lSlope hM q 0 = q.lX :=
      join_eq_of_mem _ q.hO_lX ((pt_mem_lX hM q (oneR hM q) 0).mpr rfl)
    exact (eq_or_eq (hl0 ▸ slopePt_mem_lSlope hM q 0) q.hX_lX (slopePt_mem_lInf hM q 0) q.hX_lInf).resolve_right q.hlX_ne_lInf
  have hX_mem_aff0 : ∀ v : CoordR q, q.X ∈ affLine hM q 0 v := fun v => by
    have h0 := (slopePt_mem_affLine hM q 0 0 v).mpr rfl
    rwa [hX_eq_sl0] at h0
  have hX_not_vert : ∀ c : CoordR q, q.X ∉ vertL hM q c := fun c => by
    have h0 := slopePt_not_mem_vertL hM q 0 c
    rwa [hX_eq_sl0] at h0
  have hτ'_h1 : τ' • affLine hM q 0 (oneR hM q) = q.lInf :=
    smul_line_eq_of_mem τ' (show pt hM q 0 (oneR hM q) ≠ q.X from fun h => pt_not_inf hM q _ _ (h ▸ q.hX_lInf))
      (by rw [pt_mem_affLine hM q, mulR_zero hM q, zero_add])
      (hX_mem_aff0 (oneR hM q))
      (by rw [hτ'_map]; exact q.hY_lInf) (by rw [hτ'_X]; exact q.hX_lInf)
  -- For any u ≠ 0, τ' • pt (invR u) 1 = slopePt u, and τ' • vertL (invR u) = affLine u (-1)!
  have hτ'_pt_inv : ∀ u : CoordR q, u ≠ 0 → τ' • pt hM q (invR hM q u) (oneR hM q) = slopePt hM q u := by
    intro u hu
    have h1 : τ' • pt hM q (invR hM q u) (oneR hM q) ∈ q.lInf := by
      rw [← hτ'_h1, mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
    have h2 : τ' • pt hM q (invR hM q u) (oneR hM q) ∈ lSlope hM q u := by
      rw [← hτ'.1.1 (lSlope hM q u) (O_mem_lSlope hM q u), mem_smul_iff, pt_mem_lSlope hM q]
      exact (mul_invR_self hM q u hu).symm
    exact (eq_or_eq h2 (slopePt_mem_lSlope hM q u) h1 (slopePt_mem_lInf hM q u)).resolve_right
      (lSlope_ne_lInf hM q u)
  have hτ'_vert : ∀ u : CoordR q, u ≠ 0 → τ' • vertL hM q (invR hM q u) = affLine hM q u (-(oneR hM q)) := by
    intro u hu
    have hne : pt hM q (invR hM q u) 0 ≠ pt hM q (invR hM q u) (oneR hM q) := fun h =>
      zero_ne_oneR hM q ((pt_eq_iff hM q _ _ _ _).mp h).2
    apply smul_line_eq_of_mem τ' hne
    · exact (pt_mem_vertL hM q _ _ _).mpr rfl
    · exact (pt_mem_vertL hM q _ _ _).mpr rfl
    · rw [hτ'.1.2 _ ((pt_mem_lX hM q _ _).mpr rfl), pt_mem_affLine hM q, mul_invR_self hM q u hu, add_neg_cancel]
    · rw [hτ'_pt_inv u hu]; exact (slopePt_mem_affLine hM q u u _).mpr rfl
  -- Prove a * (invR a * y) = y for all a ≠ 0 and y!
  have hmain : ∀ a : CoordR q, a ≠ 0 → ∀ y : CoordR q, mulR hM q a (mulR hM q (invR hM q a) y) = y := by
    intro a ha y
    by_cases hy : y = 0
    · rw [hy, mulR_zero hM q, mulR_zero hM q]
    · let b := oneR hM q - a
      have hb_ne_1 : b ≠ oneR hM q := fun h => ha (sub_eq_self.mp h)
      have hhb_ne_h1 : affLine hM q 0 b ≠ affLine hM q 0 (oneR hM q) := fun h => by
        have h1 : pt hM q 0 b ∈ affLine hM q 0 (oneR hM q) :=
          h ▸ (pt_mem_affLine hM q 0 b 0 b).mpr (by rw [mulR_zero hM q, zero_add])
        rw [pt_mem_affLine hM q, mulR_zero hM q, zero_add] at h1
        exact hb_ne_1 h1
      have hτhb_ne_inf : τ' • affLine hM q 0 b ≠ q.lInf := fun h =>
        hhb_ne_h1 (τ'.toL.injective (h.trans hτ'_h1.symm))
      have hX_τhb : q.X ∈ τ' • affLine hM q 0 b := by
        have h0 := (mem_smul_iff τ' q.X (affLine hM q 0 b)).mpr (hX_mem_aff0 b)
        rwa [hτ'_X] at h0
      obtain ⟨d, hd⟩ : ∃ d : CoordR q, τ' • affLine hM q 0 b = affLine hM q 0 d := by
        rcases line_cases hM q (τ' • affLine hM q 0 b) with hinf | ⟨c, hc⟩ | ⟨m', d, hmd⟩
        · exact absurd hinf hτhb_ne_inf
        · exact absurd (hc ▸ hX_τhb) (hX_not_vert c)
        · have hX_aff : slopePt hM q 0 ∈ affLine hM q m' d := by rw [hX_eq_sl0]; exact hmd ▸ hX_τhb
          have hm0 : m' = 0 := ((slopePt_mem_affLine hM q 0 m' d).mp hX_aff).symm
          exact ⟨d, hm0 ▸ hmd⟩
      -- Find d: apply τ' to pt 1 b!
      have h1_inv : invR hM q (oneR hM q) = oneR hM q := by
        have := mul_invR_self hM q (oneR hM q) (zero_ne_oneR hM q).symm
        rwa [one_mulR hM q] at this
      have hd_val : d + oneR hM q = invR hM q a := by
        have hp_not_inf : τ' • pt hM q (oneR hM q) b ∉ q.lInf := by
          intro h
          have h1 : τ' • pt hM q (oneR hM q) b ∈ affLine hM q 0 d := by
            rw [← hd, mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
          have hne : affLine hM q 0 d ≠ q.lInf := affLine_ne_lInf hM q 0 d
          have hXeq : τ' • pt hM q (oneR hM q) b = q.X :=
            (eq_or_eq h1 (hX_mem_aff0 d) h q.hX_lInf).resolve_right hne
          exact pt_not_inf hM q (oneR hM q) b (τ'.toP.injective (hXeq.trans hτ'_X.symm) ▸ q.hX_lInf)
        obtain ⟨x₁, y₁, hxy₁⟩ := pt_surj hM q hp_not_inf
        have hy₁ : y₁ = d := by
          have h1 : pt hM q x₁ y₁ ∈ affLine hM q 0 d := by
            rw [hxy₁, ← hd, mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
          simpa [pt_mem_affLine hM q, zero_mulR hM q] using h1
        rw [hy₁] at hxy₁
        have hx₁_eq : d = x₁ + -(oneR hM q) := by
          have h1 : pt hM q x₁ d ∈ affLine hM q (oneR hM q) (-(oneR hM q)) := by
            rw [hxy₁, ← hτ'_vert (oneR hM q) (zero_ne_oneR hM q).symm, h1_inv, mem_smul_iff]
            exact (pt_mem_vertL hM q _ _ _).mpr rfl
          simpa [pt_mem_affLine hM q, one_mulR hM q] using h1
        have hx₁ : x₁ = d + oneR hM q := by rw [hx₁_eq]; abel
        have hbx : d = mulR hM q b x₁ := by
          have h1 : pt hM q x₁ d ∈ lSlope hM q b := by
            rw [hxy₁, ← hτ'.1.1 (lSlope hM q b) (O_mem_lSlope hM q b), mem_smul_iff]
            exact pt_one_mem_lSlope hM q b
          exact (pt_mem_lSlope hM q b x₁ d).mp h1
        have had1 : mulR hM q a (d + oneR hM q) = oneR hM q := by
          have h2 : mulR hM q (oneR hM q - a) (d + oneR hM q) = d := by rw [← hx₁]; exact hbx.symm
          rw [sub_mulR hM q, one_mulR hM q] at h2
          calc mulR hM q a (d + oneR hM q) = (d + oneR hM q) - (d + oneR hM q - mulR hM q a (d + oneR hM q)) := by abel
            _ = (d + oneR hM q) - d := by rw [h2]
            _ = oneR hM q := by abel
        have hd1_ne : d + oneR hM q ≠ 0 := fun h0 => by
          rw [h0, mulR_zero hM q] at had1; exact zero_ne_oneR hM q had1
        have ha_eq : a = invR hM q (d + oneR hM q) := by
          have := right_inv_propR hM q (d + oneR hM q) hd1_ne a
          rw [had1, one_mulR hM q] at this; exact this.symm
        rw [ha_eq, invR_invR hM q _ hd1_ne]
      -- Now apply τ' to pt c b where u = invR a * y and c = invR u!
      let w := invR hM q y
      have hw_ne : w ≠ 0 := invR_ne_zero hM q y hy
      have hinvw : invR hM q w = y := invR_invR hM q y hy
      let u := mulR hM q (invR hM q a) y
      have huw : mulR hM q u w = invR hM q a := right_inv_propR hM q y hy (invR hM q a)
      have hu_ne : u ≠ 0 := fun h0 => by
        rw [h0, zero_mulR hM q] at huw; exact invR_ne_zero hM q a ha huw.symm
      let c := invR hM q u
      have hpc_not_inf : τ' • pt hM q c b ∉ q.lInf := by
        intro h
        have h1 : τ' • pt hM q c b ∈ affLine hM q 0 d := by
          rw [← hd, mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
        have hne : affLine hM q 0 d ≠ q.lInf := affLine_ne_lInf hM q 0 d
        have hXeq : τ' • pt hM q c b = q.X :=
          (eq_or_eq h1 (hX_mem_aff0 d) h q.hX_lInf).resolve_right hne
        exact pt_not_inf hM q c b (τ'.toP.injective (hXeq.trans hτ'_X.symm) ▸ q.hX_lInf)
      obtain ⟨x', y', hxy'⟩ := pt_surj hM q hpc_not_inf
      have hy' : y' = d := by
        have h1 : pt hM q x' y' ∈ affLine hM q 0 d := by
          rw [hxy', ← hd, mem_smul_iff, pt_mem_affLine hM q, zero_mulR hM q, zero_add]
        simpa [pt_mem_affLine hM q, zero_mulR hM q] using h1
      rw [hy'] at hxy'
      have hux' : mulR hM q u x' = invR hM q a := by
        have h1 : pt hM q x' d ∈ affLine hM q u (-(oneR hM q)) := by
          rw [hxy', ← hτ'_vert u hu_ne, mem_smul_iff]; exact (pt_mem_vertL hM q c b c).mpr rfl
        rw [pt_mem_affLine hM q] at h1
        calc mulR hM q u x' = (mulR hM q u x' + -(oneR hM q)) + oneR hM q := by abel
          _ = d + oneR hM q := by rw [← h1]
          _ = invR hM q a := hd_val
      have hx'_eq : x' = w := mulR_left_inj hM q hu_ne (hux'.trans huw.symm)
      subst hx'_eq
      have hmem_sl : pt hM q c b ∈ lSlope hM q (mulR hM q b u) := by
        rw [pt_mem_lSlope hM q]; exact (right_inv_propR hM q u hu_ne b).symm
      have hbuw : mulR hM q (mulR hM q b u) w = d := by
        have h1 : pt hM q w d ∈ lSlope hM q (mulR hM q b u) := by
          rw [hxy', ← hτ'.1.1 _ (O_mem_lSlope hM q _), mem_smul_iff]; exact hmem_sl
        exact ((pt_mem_lSlope hM q _ w d).mp h1).symm
      have hauw : mulR hM q (mulR hM q a u) w = oneR hM q := by
        have h1 : mulR hM q (mulR hM q (oneR hM q - a) u) w = d := hbuw
        rw [sub_mulR hM q, one_mulR hM q, sub_mulR hM q, huw] at h1
        calc mulR hM q (mulR hM q a u) w
            = invR hM q a - (invR hM q a - mulR hM q (mulR hM q a u) w) := by abel
          _ = invR hM q a - d := by rw [h1]
          _ = (d + oneR hM q) - d := by rw [hd_val]
          _ = oneR hM q := by abel
      have hres := right_inv_propR hM q w hw_ne (mulR hM q a u)
      rw [hauw, one_mulR hM q, hinvw] at hres
      exact hres.symm
  intro a ha y
  have h1 := hmain (invR hM q a) (invR_ne_zero hM q a ha) y
  rwa [invR_invR hM q a ha] at h1

/-- Bundle the coordinate ring `CoordR q` into a `FinAltDivRing`. -/
private noncomputable def coordRing (hM : IsMoufangIn G) (q : Quad P L) : FinAltDivRing (CoordR q) :=
  letI := coordAddCommGroup hM q
  { coordAddCommGroup hM q with
    one := oneR hM q
    mul := mulR hM q
    inv := invR hM q
    zero_ne_one := zero_ne_oneR hM q
    one_mul := one_mulR hM q
    mul_one := mulR_one hM q
    left_distrib := left_distribR hM q
    right_distrib := right_distribR hM q
    left_inv_prop := left_inv_propR hM q
    right_inv_prop := fun a ha b => right_inv_propR hM q a ha b }

/-- Module 7: Given a Moufang plane and Artin–Zorn (`hArtin`), construct an isomorphism to `PG(2, F)`. -/
theorem moufang_imp_desarguesian {G : Subgroup (Collin P L)} (hM : IsMoufangIn G)
    (hArtin : ∀ (R : Type u) (A : FinAltDivRing R) [Finite R],
      letI := A.toAddCommGroup
      ∃ (F : Type) (_ : Field F), Finite F ∧
        ∃ (e : R ≃ F), e 0 = 0 ∧ e A.one = 1 ∧
          (∀ x y, e (x + y) = e x + e y) ∧ (∀ x y, e (A.mul x y) = e x * e y)) :
    ∃ (F : Type) (_ : Field F), Finite F ∧
      ∃ (e : P ≃ Projectivization F (Fin 3 → F)) (f : L ≃ Projectivization F (Fin 3 → F)),
        ∀ p l, p ∈ l ↔ Projectivization.orthogonal (e p) (f l) := by
  classical
  have q : Quad P L := Classical.choice exists_quad
  haveI : Finite (Collin P L) := finite_collin_local (P := P)
  haveI : Finite (CoordR q) := inferInstance
  let A := coordRing hM q
  letI := coordAddCommGroup hM q
  obtain ⟨F, instF, hFinF, eR, he0, he1, heAdd, heMul⟩ := hArtin (CoordR q) A
  letI := instF
  -- Helper lemmas for nonzero vectors in Fin 3 → F
  have hvec_aff : ∀ a b : F, (![a, b, 1] : Fin 3 → F) ≠ 0 := fun a b h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 2)
  have hvec_sl : ∀ m : F, (![1, m, 0] : Fin 3 → F) ≠ 0 := fun m h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 0)
  have hvec_Y : (![0, 1, 0] : Fin 3 → F) ≠ 0 := fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 1)
  have hvec_line : ∀ m b : F, (![m, -1, b] : Fin 3 → F) ≠ 0 := fun m b h =>
    neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 1)
  have hvec_vert : ∀ c : F, (![1, 0, -c] : Fin 3 → F) ≠ 0 := fun c h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 0)
  have hvec_inf : (![0, 0, 1] : Fin 3 → F) ≠ 0 := fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 2)
  -- Define point map `toPG_P : P → ℙ F (Fin 3 → F)`
  let toPG_P : P → Projectivization F (Fin 3 → F) := fun p =>
    if hp : p ∉ q.lInf then
      let x := Classical.choose (pt_surj hM q hp)
      let y := Classical.choose (Classical.choose_spec (pt_surj hM q hp))
      Projectivization.mk F ![eR x, eR y, 1] (hvec_aff _ _)
    else if hpY : p = q.Y then
      Projectivization.mk F ![0, 1, 0] hvec_Y
    else
      let m := Classical.choose (slopePt_surj hM q (not_not.mp hp) hpY)
      Projectivization.mk F ![1, eR m, 0] (hvec_sl _)
  -- Compute toPG_P on the 3 kinds of points
  have hP_aff : ∀ x y : CoordR q,
      toPG_P (pt hM q x y) = Projectivization.mk F ![eR x, eR y, 1] (hvec_aff _ _) := by
    intro x y
    have hp := pt_not_inf hM q x y
    simp only [toPG_P, dif_pos hp]
    have hsp := Classical.choose_spec (Classical.choose_spec (pt_surj hM q hp))
    obtain ⟨hx, hy⟩ := (pt_eq_iff hM q _ _ _ _).mp hsp
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i
    · simp only [one_smul, Matrix.cons_val_zero]; exact congrArg eR hx.symm
    · simp only [one_smul, Matrix.cons_val_one]; exact congrArg eR hy.symm
    · simp
  have hP_Y : toPG_P q.Y = Projectivization.mk F ![0, 1, 0] hvec_Y := by
    simp [toPG_P, q.hY_lInf]
  have hP_sl : ∀ m : CoordR q,
      toPG_P (slopePt hM q m) = Projectivization.mk F ![1, eR m, 0] (hvec_sl _) := by
    intro m
    have h1 := slopePt_mem_lInf hM q m
    have h2 := slopePt_ne_Y hM q m
    simp only [toPG_P, dif_neg (not_not.mpr h1), dif_neg h2]
    have hsp := Classical.choose_spec (slopePt_surj hM q h1 h2)
    rw [slopePt_inj hM q hsp]
  have hex_vert : ∀ l : L, l ≠ q.lInf → q.Y ∈ l → ∃ c : CoordR q, l = vertL hM q c := by
    intro l hl hlY
    rcases line_cases hM q l with hinf | ⟨c, hc⟩ | ⟨m, b, hmb⟩
    · exact absurd hinf hl
    · exact ⟨c, hc⟩
    · exact absurd (hmb ▸ hlY) (Y_not_mem_affLine hM q m b)
  have hex_aff : ∀ l : L, l ≠ q.lInf → q.Y ∉ l → ∃ m b : CoordR q, l = affLine hM q m b := by
    intro l hl hlY
    rcases line_cases hM q l with hinf | ⟨c, hc⟩ | ⟨m, b, hmb⟩
    · exact absurd hinf hl
    · exact absurd (hc.symm ▸ Y_mem_vertL hM q c) hlY
    · exact ⟨m, b, hmb⟩
  -- Define line map `toPG_L : L → ℙ F (Fin 3 → F)`
  let toPG_L : L → Projectivization F (Fin 3 → F) := fun l =>
    if hl : l = q.lInf then
      Projectivization.mk F ![0, 0, 1] hvec_inf
    else if hlY : q.Y ∈ l then
      Projectivization.mk F ![1, 0, -eR (Classical.choose (hex_vert l hl hlY))] (hvec_vert _)
    else
      let m := Classical.choose (hex_aff l hl hlY)
      let b := Classical.choose (Classical.choose_spec (hex_aff l hl hlY))
      Projectivization.mk F ![eR m, -1, eR b] (hvec_line _ _)
  have hL_inf : toPG_L q.lInf = Projectivization.mk F ![0, 0, 1] hvec_inf := by
    simp only [toPG_L, dif_pos rfl]
  have hL_vert : ∀ c : CoordR q,
      toPG_L (vertL hM q c) = Projectivization.mk F ![1, 0, -eR c] (hvec_vert _) := by
    intro c
    have hne : vertL hM q c ≠ q.lInf := vertL_ne_lInf hM q c
    have hY := Y_mem_vertL hM q c
    simp only [toPG_L, dif_neg hne, dif_pos hY]
    have hsp := Classical.choose_spec (hex_vert (vertL hM q c) hne hY)
    have hc_eq : c = Classical.choose (hex_vert (vertL hM q c) hne hY) :=
      (pt_mem_vertL hM q c 0 _).mp (hsp ▸ (pt_mem_vertL hM q c 0 c).mpr rfl)
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i
    · simp
    · simp
    · simp only [one_smul, Matrix.cons_val]; exact congrArg (fun z => -eR z) hc_eq
  have hL_aff : ∀ m b : CoordR q,
      toPG_L (affLine hM q m b) = Projectivization.mk F ![eR m, -1, eR b] (hvec_line _ _) := by
    intro m b
    have hne : affLine hM q m b ≠ q.lInf := affLine_ne_lInf hM q m b
    have hY := Y_not_mem_affLine hM q m b
    simp only [toPG_L, dif_neg hne, dif_neg hY]
    have hsp := Classical.choose_spec (Classical.choose_spec (hex_aff (affLine hM q m b) hne hY))
    have hm_eq : m = Classical.choose (hex_aff (affLine hM q m b) hne hY) :=
      (slopePt_mem_affLine hM q m _ _).mp (hsp ▸ (slopePt_mem_affLine hM q m m b).mpr rfl)
    have hb_eq : b = Classical.choose (Classical.choose_spec (hex_aff (affLine hM q m b) hne hY)) := by
      have h0 : pt hM q 0 b ∈ affLine hM q (Classical.choose (hex_aff (affLine hM q m b) hne hY))
          (Classical.choose (Classical.choose_spec (hex_aff (affLine hM q m b) hne hY))) :=
        hsp ▸ (pt_mem_affLine hM q 0 b m b).mpr (by rw [mulR_zero hM q, zero_add])
      simpa [pt_mem_affLine hM q, mulR_zero hM q] using h0
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i
    · simp only [one_smul]; exact congrArg eR hm_eq
    · simp
    · simp only [one_smul]; exact congrArg eR hb_eq
  -- Prove toPG_P is bijective
  have hP_inj : Function.Injective toPG_P := by
    intro p₁ p₂ heq
    have hcases : ∀ p : P, (∃ x y, p = pt hM q x y) ∨ p = q.Y ∨ (∃ m, p = slopePt hM q m) := by
      intro p
      by_cases hp : p ∉ q.lInf
      · obtain ⟨x, y, hxy⟩ := pt_surj hM q hp; exact Or.inl ⟨x, y, hxy.symm⟩
      · by_cases hY : p = q.Y
        · exact Or.inr (Or.inl hY)
        · obtain ⟨m, hm⟩ := slopePt_surj hM q (not_not.mp hp) hY; exact Or.inr (Or.inr ⟨m, hm.symm⟩)
    rcases hcases p₁ with ⟨x₁, y₁, rfl⟩ | rfl | ⟨m₁, rfl⟩ <;>
    rcases hcases p₂ with ⟨x₂, y₂, rfl⟩ | rfl | ⟨m₂, rfl⟩
    · rw [hP_aff, hP_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc1 : c = 1 := by simpa using congrFun hc 2
      subst hc1
      have hx : eR x₁ = eR x₂ := (by simpa using congrFun hc 0 : eR x₂ = eR x₁).symm
      have hy : eR y₁ = eR y₂ := (by simpa using congrFun hc 1 : eR y₂ = eR y₁).symm
      rw [eR.injective hx, eR.injective hy]
    · rw [hP_aff, hP_Y, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 2 : (0 : F) = 1) zero_ne_one
    · rw [hP_aff, hP_sl, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 2 : (0 : F) = 1) zero_ne_one
    · rw [hP_Y, hP_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 2
      subst hc0
      exact absurd (by simpa using congrFun hc 1 : (0 : F) = 1) zero_ne_one
    · rfl
    · rw [hP_Y, hP_sl, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 0
      subst hc0
      exact absurd (by simpa using congrFun hc 1 : (0 : F) = 1) zero_ne_one
    · rw [hP_sl, hP_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 2
      subst hc0
      exact absurd (by simpa using congrFun hc 0 : (0 : F) = 1) zero_ne_one
    · rw [hP_sl, hP_Y, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 0 : (0 : F) = 1) zero_ne_one
    · rw [hP_sl, hP_sl, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc1 : c = 1 := by simpa using congrFun hc 0
      subst hc1
      have hm : eR m₁ = eR m₂ := (by simpa using congrFun hc 1 : eR m₂ = eR m₁).symm
      rw [eR.injective hm]
  have hP_surj : Function.Surjective toPG_P := by
    intro v
    induction v using Projectivization.ind with | h w hw =>
    by_cases hw2 : w 2 ≠ 0
    · refine ⟨pt hM q (eR.symm (w 0 / w 2)) (eR.symm (w 1 / w 2)), ?_⟩
      rw [hP_aff, eR.apply_symm_apply, eR.apply_symm_apply, Projectivization.mk_eq_mk_iff']
      refine ⟨(w 2)⁻¹, ?_⟩
      ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hw2]
    · push Not at hw2
      by_cases hw0 : w 0 ≠ 0
      · refine ⟨slopePt hM q (eR.symm (w 1 / w 0)), ?_⟩
        rw [hP_sl, eR.apply_symm_apply, Projectivization.mk_eq_mk_iff']
        refine ⟨(w 0)⁻¹, ?_⟩
        ext i; fin_cases i <;> simp [hw2, div_eq_inv_mul, inv_mul_cancel₀ hw0]
      · push Not at hw0
        have hw1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> assumption)
        refine ⟨q.Y, ?_⟩
        rw [hP_Y, Projectivization.mk_eq_mk_iff']
        refine ⟨(w 1)⁻¹, ?_⟩
        ext i; fin_cases i <;> simp [hw0, hw2, inv_mul_cancel₀ hw1]
  -- Prove toPG_L is bijective
  have hL_inj : Function.Injective toPG_L := by
    intro l₁ l₂ heq
    rcases line_cases hM q l₁ with rfl | ⟨c₁, rfl⟩ | ⟨m₁, b₁, rfl⟩ <;>
    rcases line_cases hM q l₂ with rfl | ⟨c₂, rfl⟩ | ⟨m₂, b₂, rfl⟩
    · rfl
    · rw [hL_inf, hL_vert, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 0
      subst hc0; exact absurd (by simpa using congrFun hc 2 : (0 : F) = 1) zero_ne_one
    · rw [hL_inf, hL_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 1
      subst hc0; exact absurd (by simpa using congrFun hc 2 : (0 : F) = 1) zero_ne_one
    · rw [hL_vert, hL_inf, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 0 : (0 : F) = 1) zero_ne_one
    · rw [hL_vert, hL_vert, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc1 : c = 1 := by simpa using congrFun hc 0
      subst hc1
      have hce : eR c₁ = eR c₂ := neg_inj.mp (by simpa using congrFun hc 2 : -eR c₂ = -eR c₁).symm
      rw [eR.injective hce]
    · rw [hL_vert, hL_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc0 : c = 0 := by simpa using congrFun hc 1
      subst hc0; exact absurd (by simpa using congrFun hc 0 : (0 : F) = 1) zero_ne_one
    · rw [hL_aff, hL_inf, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 1 : (0 : F) = -1) (neg_ne_zero.mpr one_ne_zero).symm
    · rw [hL_aff, hL_vert, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      exact absurd (by simpa using congrFun hc 1 : (0 : F) = -1) (neg_ne_zero.mpr one_ne_zero).symm
    · rw [hL_aff, hL_aff, Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨c, hc⟩ := heq
      have hc1 : c = 1 := by
        have := congrFun hc 1; simp at this; exact this
      subst hc1
      have hm : eR m₁ = eR m₂ := (by simpa using congrFun hc 0 : eR m₂ = eR m₁).symm
      have hb : eR b₁ = eR b₂ := (by simpa using congrFun hc 2 : eR b₂ = eR b₁).symm
      rw [eR.injective hm, eR.injective hb]
  have hL_surj : Function.Surjective toPG_L := by
    intro v
    induction v using Projectivization.ind with | h w hw =>
    by_cases hw1 : w 1 ≠ 0
    · refine ⟨affLine hM q (eR.symm (-(w 0 / w 1))) (eR.symm (-(w 2 / w 1))), ?_⟩
      rw [hL_aff, eR.apply_symm_apply, eR.apply_symm_apply, Projectivization.mk_eq_mk_iff']
      refine ⟨-(w 1)⁻¹, ?_⟩
      ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hw1]
    · push Not at hw1
      by_cases hw0 : w 0 ≠ 0
      · refine ⟨vertL hM q (eR.symm (-(w 2 / w 0))), ?_⟩
        rw [hL_vert, eR.apply_symm_apply, Projectivization.mk_eq_mk_iff']
        refine ⟨(w 0)⁻¹, ?_⟩
        ext i; fin_cases i <;> simp [hw1, div_eq_inv_mul, inv_mul_cancel₀ hw0]
      · push Not at hw0
        have hw2 : w 2 ≠ 0 := fun h2 => hw (by ext i; fin_cases i <;> assumption)
        refine ⟨q.lInf, ?_⟩
        rw [hL_inf, Projectivization.mk_eq_mk_iff']
        refine ⟨(w 2)⁻¹, ?_⟩
        ext i; fin_cases i <;> simp [hw0, hw1, inv_mul_cancel₀ hw2]
  -- Assemble the equivalences and verify incidence in all 9 cases!
  refine ⟨F, instF, hFinF, Equiv.ofBijective toPG_P ⟨hP_inj, hP_surj⟩,
    Equiv.ofBijective toPG_L ⟨hL_inj, hL_surj⟩, fun p l => ?_⟩
  change p ∈ l ↔ Projectivization.orthogonal (toPG_P p) (toPG_L l)
  have hcases : (∃ x y, p = pt hM q x y) ∨ p = q.Y ∨ (∃ m, p = slopePt hM q m) := by
    by_cases hp : p ∉ q.lInf
    · obtain ⟨x, y, hxy⟩ := pt_surj hM q hp; exact Or.inl ⟨x, y, hxy.symm⟩
    · by_cases hY : p = q.Y
      · exact Or.inr (Or.inl hY)
      · obtain ⟨m, hm⟩ := slopePt_surj hM q (not_not.mp hp) hY; exact Or.inr (Or.inr ⟨m, hm.symm⟩)
  rcases hcases with ⟨x, y, rfl⟩ | rfl | ⟨m, rfl⟩ <;>
  rcases line_cases hM q l with rfl | ⟨c, rfl⟩ | ⟨m', b, rfl⟩
  · -- (x, y) vs lInf
    rw [hP_aff, hL_inf, Projectivization.orthogonal_mk]
    simp [pt_not_inf hM q x y]
  · -- (x, y) vs vertL c
    rw [hP_aff, hL_vert, Projectivization.orthogonal_mk, pt_mem_vertL hM q]
    simp [add_neg_eq_zero, eR.injective.eq_iff]
  · -- (x, y) vs affLine m' b
    rw [hP_aff, hL_aff, Projectivization.orthogonal_mk, pt_mem_affLine hM q]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hadd : ∀ u v : CoordR q, eR (u + v) = eR u + eR v := heAdd
    have hmul : ∀ u v : CoordR q, eR (mulR hM q u v) = eR u * eR v := heMul
    constructor
    · intro hy; rw [hy, hadd, hmul]; ring
    · intro h0
      apply eR.injective
      rw [hadd, hmul]
      linear_combination -h0
  · -- Y vs lInf
    rw [hP_Y, hL_inf, Projectivization.orthogonal_mk]
    simp [q.hY_lInf]
  · -- Y vs vertL c
    rw [hP_Y, hL_vert, Projectivization.orthogonal_mk]
    simp [Y_mem_vertL hM q c]
  · -- Y vs affLine m' b
    rw [hP_Y, hL_aff, Projectivization.orthogonal_mk]
    simp [Y_not_mem_affLine hM q m' b]
  · -- slopePt m vs lInf
    rw [hP_sl, hL_inf, Projectivization.orthogonal_mk]
    simp [slopePt_mem_lInf hM q m]
  · -- slopePt m vs vertL c
    rw [hP_sl, hL_vert, Projectivization.orthogonal_mk]
    simp [slopePt_not_mem_vertL hM q m c]
  · -- slopePt m vs affLine m' b
    rw [hP_sl, hL_aff, Projectivization.orthogonal_mk, slopePt_mem_affLine hM q]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro rfl; ring
    · intro h0; apply eR.injective; linear_combination -h0

end CoordCore

end MoufangCoord

end Mo416881

theorem OMA.solution : type_of% @OMA.S_mo_416881.main := by
  intro P L _ _ _ hAF
  have hG : Mo416881.IsAntiFlagTrans (⊤ : Subgroup (Mo416881.Collin P L)) := by
    intro p l p' l' hpl hpl'
    obtain ⟨σ, τ, hinc, hp, hl⟩ := hAF p l p' l' hpl hpl'
    exact ⟨⟨σ, τ, hinc⟩, Subgroup.mem_top _, hp, hl⟩
  have hM : Mo416881.IsMoufangIn (⊤ : Subgroup (Mo416881.Collin P L)) :=
    Mo416881.antiFlagTrans_imp_isMoufangIn ⊤ hG
      (@Mo416881.figureC_persp_imp_primePow)
      (Mo416881.elation_const_order_eq_order ⊤)
  exact Mo416881.MoufangCoord.moufang_imp_desarguesian hM
    (fun R A _ => Mo416881.FinAltDivRing.exists_field_type0 A)
