import OMAStatements.S_mo_445898

open OMA.S_mo_445898 MvPolynomial

namespace ShearProof

variable {K : Type} [Field K] {n m : ℕ}

private def offset (g : Shear K n m) (x : Fin n → K) (y : Fin m → K) : K :=
  Sum.elim x y g.u * Sum.elim x y g.v * g.a + g.b

private def forward (g : Shear K n m) (x : Fin n → K) (y : Fin m → K) :=
  Function.update x g.dst (x g.dst + offset g x y)

private def backward (g : Shear K n m) (x : Fin n → K) (y : Fin m → K) :=
  Function.update x g.dst (x g.dst - offset g x y)

private lemma offset_update (g : Shear K n m) (x : Fin n → K) (y : Fin m → K) (t : K) :
    offset g (Function.update x g.dst t) y = offset g x y := by
  have h (j : Fin n ⊕ Fin m) (hj : j ≠ Sum.inl g.dst) :
      Sum.elim (Function.update x g.dst t) y j = Sum.elim x y j := by
    cases j with
    | inl i => exact Function.update_of_ne (fun hi => hj (congrArg Sum.inl hi)) _ _
    | inr _ => rfl
  unfold offset
  rw [h g.u g.hu, h g.v g.hv]

private lemma backward_eq_iff (g : Shear K n m) (x z : Fin n → K) (y : Fin m → K) :
    backward g x y = z ↔ x = forward g z y := by
  constructor
  · rintro rfl
    simp [backward, forward, offset_update]
  · rintro rfl
    simp [backward, forward, offset_update]

private noncomputable def value (key : List (Shear K n m)) (x : Fin n → K) (y : Fin m → K) :=
  fun i => eval (Sum.elim x y) (equations key i)

private lemma value_cons (g : Shear K n m) (gs : List (Shear K n m))
    (x : Fin n → K) (y : Fin m → K) :
    value (g :: gs) x y = backward g (value gs x y) y := by
  have h (j : Fin n ⊕ Fin m) :
      eval (Sum.elim x y) (Sum.elim (equations gs) (fun k => X (.inr k)) j) =
        Sum.elim (value gs x y) y j := by
    cases j with
    | inl _ => rfl
    | inr k => simp only [Sum.elim_inr, eval_X]
  funext i
  change eval (Sum.elim x y) (equations (g :: gs) i) = _
  rw [equations, backward]
  by_cases hi : i = g.dst
  · subst i
    simp only [Function.update_self, eval_sub, eval_add, eval_mul, eval_C, h, offset]
    rfl
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rfl

private def block (g : Shear K n m) : List (Instr K n m) :=
  [.mul none (.wire g.u) (.wire g.v),
   .mul none .tmp (.lit g.a),
   .add none .tmp (.lit g.b),
   .add (some g.dst) (.wire (.inl g.dst)) .tmp]

private lemma block_correct (g : Shear K n m) (y : Fin m → K) (s : (Fin n → K) × K) :
    ((block g).foldl (step y) s).1 = forward g s.1 y := by
  rfl

-- 初始向量可以任取，因而归纳假设可用于第一段指令执行后的状态。
private lemma program (key : List (Shear K n m)) :
    ∃ prog : List (Instr K n m), prog.length ≤ 4 * key.length ∧
      ∀ (y : Fin m → K) (x : Fin n → K) (s : (Fin n → K) × K),
        value key x y = s.1 ↔ x = (prog.foldl (step y) s).1 := by
  induction key with
  | nil =>
    refine ⟨[], by simp, fun y x s => ?_⟩
    have he : value [] x y = x := by
      funext i
      simp only [value, equations, eval_X, Sum.elim_inl]
    rw [he, List.foldl_nil]
  | cons g gs ih =>
    obtain ⟨p, hp, h⟩ := ih
    refine ⟨block g ++ p, ?_, fun y x s => ?_⟩
    · simp only [List.length_append, block, List.length_cons, List.length_nil]
      omega
    · rw [List.foldl_append, ← h, block_correct, value_cons, backward_eq_iff]

private lemma degree_bound (key : List (Shear K n m)) :
    ∀ i, (equations key i).totalDegree ≤ 2 ^ key.length := by
  induction key with
  | nil => simp [equations]
  | cons g gs ih =>
    have hw (j : Fin n ⊕ Fin m) :
        (Sum.elim (equations gs) (fun k => X (.inr k)) j).totalDegree ≤ 2 ^ gs.length := by
      cases j with
      | inl i => exact ih i
      | inr k =>
        simp only [Sum.elim_inr, totalDegree_X]
        exact Nat.one_le_pow _ _ (by decide)
    intro i
    rw [equations, List.length_cons, pow_succ]
    by_cases hi : i = g.dst
    · subst i
      rw [Function.update_self]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · have := ih g.dst
        omega
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, add_zero, Nat.mul_two]
          exact (totalDegree_mul _ _).trans (Nat.add_le_add (hw g.u) (hw g.v))
        · simp
    · rw [Function.update_of_ne hi]
      have := ih i
      omega

end ShearProof

open ShearProof

theorem OMA.solution : type_of% @OMA.S_mo_445898.main := by
  intro K inst n m key
  obtain ⟨p, hp, h⟩ := program key
  refine ⟨degree_bound key, p, hp, fun y x => ?_⟩
  rw [← h y x (0, 0)]
  exact funext_iff.symm
