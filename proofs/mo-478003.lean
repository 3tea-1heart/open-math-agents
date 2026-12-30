import OMAStatements.S_mo_478003

open Module OMA.S_mo_478003
open scoped TensorProduct

section
variable {K C : Type} [Field K] [AddCommGroup C] [Module K C]

private lemma eval_map (f g : C →ₗ[K] C) (x y : Dual K C) (t : C ⊗[K] C) :
    TensorProduct.dualDistrib K C C (x ⊗ₜ[K] y) (TensorProduct.map f g t) =
      TensorProduct.dualDistrib K C C (f.dualMap x ⊗ₜ[K] g.dualMap y) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp only [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
      LinearMap.dualMap_apply]
  | add t u ht hu => rw [map_add, map_add, ht, hu, map_add]

private lemma derived_formula (Δ : C →ₗ[K] C ⊗[K] C) (P D : C →ₗ[K] C)
    (x y : Dual K C) :
    dualOp (cobracket Δ P D) x y =
      D.dualMap (dualOp Δ (P.dualMap x) y) -
        dualOp Δ (D.dualMap (P.dualMap x)) y - dualOp Δ x (D.dualMap y) := by
  ext c
  change TensorProduct.dualDistrib K C C (x ⊗ₜ[K] y) (cobracket Δ P D c) = _
  simp only [cobracket, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, eval_map]
  rfl

end

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {m b : V →ₗ[K] V →ₗ[K] V} {s d : V →ₗ[K] V}

private lemma odd_apply (hsd : ∀ x, s (d x) = -d (s x))
    {p : Bool} {x : V} (hx : s x = signed p x) :
    s (d x) = signed (!p) (d x) := by
  rw [hsd, hx]
  cases p <;> simp [signed]

private lemma bracket_odd
    (hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y))
    (hsd : ∀ x, s (d x) = -d (s x))
    (hsm : ∀ x y, s (m x y) = m (s x) (s y)) (x y : V) :
    s (b x y) = -b (s x) (s y) := by
  simp only [hb, map_sub, hsd, hsm, map_neg, LinearMap.neg_apply]
  abel

private lemma bracket_skew
    (hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y))
    (hsd : ∀ x, s (d x) = -d (s x))
    (hc : ∀ (p q : Bool) x y, s x = signed p x → s y = signed q y →
      m x y = signed (p && q) (m y x))
    {p q : Bool} {x y : V} (hx : s x = signed p x) (hy : s y = signed q y) :
    b x y = -signed (!p && !q) (b y x) := by
  have h₁ := hc p q x y hx hy
  have h₂ := hc (!p) q (d x) y (odd_apply hsd hx) hy
  have h₃ := hc p (!q) x (d y) hx (odd_apply hsd hy)
  rw [hb x y, hb y x, hx, hy]
  cases p <;> cases q <;> simp [signed] at h₁ h₂ h₃ ⊢
  all_goals
    simp only [h₁, h₂, h₃, map_neg]
    abel

private lemma signed_zero (p : Bool) (x : V) : signed p x = 0 ↔ x = 0 := by
  cases p <;> simp [signed]

-- 七项公式与 Leibniz 律的两边之差只相差第一个变量的奇偶符号。
private lemma seven_iff
    (hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y))
    (hsd : ∀ x, s (d x) = -d (s x))
    (ha : ∀ x y z, m (m x y) z = m x (m y z))
    (hc : ∀ (p q : Bool) x y, s x = signed p x → s y = signed q y →
      m x y = signed (p && q) (m y x))
    {p q : Bool} {x y : V} (hx : s x = signed p x) (hy : s y = signed q y) (z : V) :
    d (m x (m y z)) =
      m (d (m x y)) z + signed p (m x (d (m y z))) +
      signed (!p && q) (m y (d (m x z))) -
      m (m (d x) y) z - signed p (m (m x (d y)) z) -
      signed (p != q) (m (m x y) (d z)) ↔
    b x (m y z) = m (b x y) z + signed (!p && q) (m y (b x z)) := by
  have hyx := hc q p y x hy hx
  have hyd := hc q (!p) y (d x) hy (odd_apply hsd hx)
  rw [← sub_eq_zero (a := d (m x (m y z))), ← sub_eq_zero (a := b x (m y z)),
    ← signed_zero p (d (m x (m y z)) - _)]
  apply iff_of_eq
  apply congrArg (fun t : V => t = 0)
  rw [hb x (m y z), hb x y, hb x z, hx]
  cases p <;> cases q <;> simp [signed, ← ha] at hyx hyd ⊢
  all_goals
    simp only [hyx, hyd, map_neg, LinearMap.neg_apply]
    abel

-- 平方为零使 d 本身也成为移位括号的导子。
private lemma bracket_differential
    (hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y))
    (hss : ∀ x, s (s x) = x) (hdd : ∀ x, d (d x) = 0)
    (hsd : ∀ x, s (d x) = -d (s x)) (x y : V) :
    d (b x y) = b (d x) y - b (s x) (d y) := by
  simp [hb, hsd, hss, hdd]

-- 将内层括号展开，把 d 移过外层括号，再分别对 x、d x 应用 Leibniz 律。
private lemma bracket_jacobi
    (hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y))
    (hsd : ∀ x, s (d x) = -d (s x))
    (ho : ∀ x y, s (b x y) = -b (s x) (s y))
    (hd : ∀ x y, d (b x y) = b (d x) y - b (s x) (d y))
    (hl : ∀ (p q : Bool) x y z, s x = signed p x → s y = signed q y →
      b x (m y z) = m (b x y) z + signed (!p && q) (m y (b x z)))
    {p q : Bool} {x y : V} (hx : s x = signed p x) (hy : s y = signed q y) (z : V) :
    b x (b y z) = b (b x y) z + signed (!p && !q) (b y (b x z)) := by
  have move : b x (d (m y z)) = signed p (b (d x) (m y z) - d (b x (m y z))) := by
    rw [hd, hx]
    cases p <;> simp [signed]
  have l₁ := hl p q x y z hx hy
  have l₂ := hl (!p) q (d x) y z (odd_apply hsd hx) hy
  have l₃ := hl p (!q) x (d y) z hx (odd_apply hsd hy)
  have l₄ := hl p q x y (d z) hx hy
  have d₁ := hd x y
  have d₂ := hd x z
  rw [hx] at d₁ d₂
  rw [hb y z, hb (b x y) z, hb y (b x z), ho x y, hx, hy]
  cases p <;> cases q <;> simp [signed] at move l₁ l₂ l₃ l₄ d₁ d₂ ⊢
  all_goals
    simp [move, l₁, l₂, l₃, l₄, d₁, d₂]
    abel

end

theorem OMA.solution : type_of% @OMA.S_mo_478003.main := by
  intro K C _ _ _ _ Δ P D m s d b hss hdd hsd hsm ha hc
  have hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y) :=
    derived_formula Δ P D
  have ho := bracket_odd hb hsd hsm
  have hd := bracket_differential hb hss hdd hsd
  constructor
  · intro hseven
    have hl : ∀ (p q : Bool) x y z, s x = signed p x → s y = signed q y →
        b x (m y z) = m (b x y) z + signed (!p && q) (m y (b x z)) := by
      intro p q x y z hx hy
      exact (seven_iff hb hsd ha hc hx hy z).mp (hseven p q x y z hx hy)
    refine ⟨hb, ho, ?_⟩
    intro p q x y z hx hy
    exact ⟨bracket_skew hb hsd hc hx hy, hl p q x y z hx hy,
      bracket_jacobi hb hsd ho hd hl hx hy z⟩
  · rintro ⟨_, _, h⟩ p q x y z hx hy
    exact (seven_iff hb hsd ha hc hx hy z).mpr (h p q x y z hx hy).2.1
