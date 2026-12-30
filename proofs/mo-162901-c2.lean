import OMAStatements.S_mo_162901_c2

namespace OMA.P_mo_162901_c2
open OMA.S_mo_162901_c2

/-- The cone over the face `v i = 1` of the cube. -/
def K (i : Fin 3) (v : Fin 3 → ℝ) : Prop := ∀ j, |v j| ≤ v i

lemma K_add {i : Fin 3} {x y z : Fin 3 → ℝ} (h : K i (y - x)) (h' : K i (z - y)) :
    K i (z - x) := by
  intro j
  have h1 := abs_le.1 (h j)
  have h2 := abs_le.1 (h' j)
  simp only [Pi.sub_apply] at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma dInf_symm (x y : Fin 3 → ℝ) : dInf x y = dInf y x := by
  simp only [dInf, abs_sub_comm]

lemma dInf_K {i : Fin 3} {x y : Fin 3 → ℝ} (h : K i (y - x)) : dInf x y = y i - x i := by
  have hi : |y i - x i| = y i - x i :=
    abs_of_nonneg (le_trans (abs_nonneg _) (h i))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Pi.sub_apply] at h0 h1 h2
  rw [dInf_symm]
  apply le_antisymm
  · exact max_le h0 (max_le h1 h2)
  · rw [← hi]
    unfold dInf
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

section
variable {d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}

lemma additive (hd : IsMetric d) (h : Related d dInf) {i : Fin 3} {x y z : Fin 3 → ℝ}
    (h1 : K i (y - x)) (h2 : K i (z - y)) : d x z = d x y + d y z := by
  obtain ⟨α, β, -, -, hr⟩ := h
  have h3 := (hr x y z).2
  have h0 : defect dInf x y z = 0 := by
    unfold defect
    rw [dInf_K h1, dInf_K h2, dInf_K (K_add h1 h2)]
    ring
  rw [h0, mul_zero] at h3
  have h4 := hd.2.2 x y z
  unfold defect at h3
  linarith

/-- An upper bound of `0` and `x` for the order given by the cone `K i`. -/
def top (i : Fin 3) (r : ℝ) : Fin 3 → ℝ := fun j => if j = i then r else 0

lemma K_top (i : Fin 3) (x : Fin 3 → ℝ) (r : ℝ) (hr : 2 * (|x 0| + |x 1| + |x 2|) ≤ r) :
    K i (top i r - x) := by
  have a0 := abs_nonneg (x 0)
  have a1 := abs_nonneg (x 1)
  have a2 := abs_nonneg (x 2)
  have key : ∀ l, |x l| ≤ |x 0| + |x 1| + |x 2| := by
    intro l
    fin_cases l <;> simp <;> linarith
  intro j
  have hj := abs_le.1 (key j)
  have hi := abs_le.1 (key i)
  simp only [Pi.sub_apply, top, if_true]
  split_ifs with h
  · subst h
    exact abs_le.2 ⟨by linarith, le_refl _⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

lemma potential (hd : IsMetric d) (h : Related d dInf) (i : Fin 3) :
    ∃ F : (Fin 3 → ℝ) → ℝ, ∀ x y, K i (y - x) → d x y = F y - F x := by
  let N : (Fin 3 → ℝ) → ℝ := fun x => 2 * (|x 0| + |x 1| + |x 2|)
  have hN : ∀ x, 0 ≤ N x := fun x => by positivity
  have h00 : 2 * (|(0 : Fin 3 → ℝ) 0| + |(0 : Fin 3 → ℝ) 1| + |(0 : Fin 3 → ℝ) 2|) = 0 := by simp
  -- the value does not depend on the upper bound
  have ind : ∀ x z z', K i (z - 0) → K i (z - x) → K i (z' - 0) → K i (z' - x) →
      d 0 z - d x z = d 0 z' - d x z' := by
    intro x z z' h1 h2 h3 h4
    have hw := K_top i z (N z + N z') (by linarith [hN z'])
    have hw' := K_top i z' (N z + N z') (by linarith [hN z])
    have e1 := additive hd h h1 hw
    have e2 := additive hd h h2 hw
    have e3 := additive hd h h3 hw'
    have e4 := additive hd h h4 hw'
    linarith
  have up0 : ∀ x, K i (top i (N x) - 0) := fun x => K_top i 0 _ (by rw [h00]; exact hN x)
  have up : ∀ x, K i (top i (N x) - x) := fun x => K_top i x _ le_rfl
  refine ⟨fun x => d 0 (top i (N x)) - d x (top i (N x)), fun x y hxy => ?_⟩
  have e1 := ind x _ _ (up0 x) (up x) (up0 y) (K_add hxy (up y))
  have e2 := additive hd h hxy (up y)
  simp only
  linarith

lemma third (i k : Fin 3) (h : k ≠ i) :
    ∃ j, j ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  revert i k
  decide

variable {F : Fin 3 → (Fin 3 → ℝ) → ℝ}

lemma shift (hd : IsMetric d) (hF : ∀ i x y, K i (y - x) → d x y = F i y - F i x)
    {i k : Fin 3} (hki : k ≠ i) {x q : Fin 3 → ℝ} (hq : ∀ l, l ≠ k → q l = x l) :
    F i q = F i x := by
  obtain ⟨j, hji, hjk, hall⟩ := third i k hki
  set s := |q k - x k| with hs
  have hs0 : 0 ≤ s := abs_nonneg _
  let p : Fin 3 → ℝ := fun l => if l = k then q k else x l + s
  let r : Fin 3 → ℝ := fun l => if l = k then q k else if l = i then x l + s else x l - s
  have pk : p k = q k := by simp [p]
  have pi : p i = x i + s := by simp [p, hki.symm]
  have pj : p j = x j + s := by simp [p, hjk]
  have rk : r k = q k := by simp [r]
  have ri : r i = x i + s := by simp [r, hki.symm]
  have rj : r j = x j - s := by simp [r, hjk, hji]
  have qi := hq i hki.symm
  have qj := hq j hjk
  have c1 : K i (p - x) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c2 : K j (p - x) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c3 : K i (p - q) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c4 : K j (p - q) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c5 : K i (r - x) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c6 : K j (x - r) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg, abs_sub_comm]
  have c7 : K i (r - q) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have c8 : K j (q - r) := by
    intro l
    rcases hall l with rfl | rfl | rfl <;> simp [*, abs_of_nonneg]
  have e1 := hF _ _ _ c1
  have e2 := hF _ _ _ c2
  have e3 := hF _ _ _ c3
  have e4 := hF _ _ _ c4
  have e5 := hF _ _ _ c5
  have e6 := hF _ _ _ c6
  have e7 := hF _ _ _ c7
  have e8 := hF _ _ _ c8
  have s1 := hd.2.1 x r
  have s2 := hd.2.1 q r
  linarith

lemma dep (hd : IsMetric d) (hF : ∀ i x y, K i (y - x) → d x y = F i y - F i x)
    {i : Fin 3} {x y : Fin 3 → ℝ} (h : x i = y i) : F i x = F i y := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := exists_ne i
  obtain ⟨j, hji, hjk, hall⟩ := third i k hk
  have e1 : F i (Function.update x k (y k)) = F i x :=
    shift hd hF hk fun l hl => Function.update_of_ne hl _ _
  have e2 : F i y = F i (Function.update x k (y k)) := by
    refine shift hd hF hji fun l hl => ?_
    rcases hall l with rfl | rfl | rfl
    · rw [Function.update_of_ne hk.symm, h]
    · exact absurd rfl hl
    · rw [Function.update_self]
  rw [e2, e1]

lemma forward (hd : IsMetric d) (h : Related d dInf) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, d x y = c * dInf x y := by
  choose F hF using potential hd h
  have Kc : ∀ (i : Fin 3) (a b : ℝ), a ≤ b → K i ((fun _ => b) - fun _ => a) := by
    intro i a b hab j
    simp [abs_of_nonneg, hab]
  let f : ℝ → ℝ := fun a => F 0 (fun _ => a) - F 0 (fun _ => 0)
  -- every value of `d` on a cone is an increment of `f`
  have inc : ∀ i x y, K i (y - x) → d x y = f (y i) - f (x i) := by
    intro i x y hxy
    have hle : x i ≤ y i := by
      have := le_trans (abs_nonneg _) (hxy i)
      simpa using this
    have e0 := hF i x y hxy
    have e1 : F i x = F i (fun _ => x i) := dep hd hF rfl
    have e2 : F i y = F i (fun _ => y i) := dep hd hF rfl
    have e3 := hF i _ _ (Kc i _ _ hle)
    have e4 := hF 0 _ _ (Kc 0 _ _ hle)
    simp only [f]
    linarith
  have trans : ∀ a b s : ℝ, 0 ≤ s → f (a + s) - f a = f (b + s) - f b := by
    intro a b s hs
    let x : Fin 3 → ℝ := ![a, b, 0]
    let y : Fin 3 → ℝ := ![a + s, b + s, 0]
    have k0 : K 0 (y - x) := by
      intro j
      fin_cases j <;> simp [x, y, abs_of_nonneg, hs]
    have k1 : K 1 (y - x) := by
      intro j
      fin_cases j <;> simp [x, y, abs_of_nonneg, hs]
    have e0 := inc 0 x y k0
    have e1 := inc 1 x y k1
    simp [x, y] at e0 e1
    linarith
  have f0 : f 0 = 0 := by simp [f]
  have fadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    rcases le_total 0 b with hb | hb
    · have := trans a 0 b hb
      rw [zero_add, f0] at this
      linarith
    · have := trans (a + b) b (-b) (by linarith)
      rw [add_neg_cancel_right, add_neg_cancel, f0] at this
      linarith
  have dself : ∀ x, d x x = 0 := fun x => (hd.1 x x).2 rfl
  have dnn : ∀ x y, 0 ≤ d x y := by
    intro x y
    have h1 := hd.2.2 x y x
    rw [dself, hd.2.1 y x] at h1
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, ∀ x y, d x y ≤ β * dInf x y := by
    obtain ⟨α, β, -, -, hr⟩ := h
    refine ⟨β, fun x y => ?_⟩
    have h1 := (hr x y x).2
    have h2 : dInf x x = 0 := by simp [dInf]
    unfold defect at h1
    rw [dself, hd.2.1 y x, h2, dInf_symm y x] at h1
    linarith
  have fpos : ∀ s, 0 ≤ s → f s = d (fun _ => 0) (fun _ => s) := by
    intro s hs
    rw [inc 0 _ _ (Kc 0 0 s hs), f0, sub_zero]
  have bd : ∀ s, 0 ≤ s → ‖f s‖ ≤ β * ‖s‖ := by
    intro s hs
    have h1 := hβ (fun _ => 0) (fun _ => s)
    rw [dInf_K (Kc 0 0 s hs), sub_zero, ← fpos s hs] at h1
    have h2 : 0 ≤ f s := by rw [fpos s hs]; exact dnn _ _
    rwa [Real.norm_of_nonneg h2, Real.norm_of_nonneg hs]
  have fneg : ∀ s, f (-s) = - f s := by
    intro s
    have := fadd s (-s)
    rw [add_neg_cancel, f0] at this
    linarith
  let g : ℝ →+ ℝ := AddMonoidHom.mk' f fadd
  have gc : Continuous g := by
    refine AddMonoidHomClass.continuous_of_bound g β fun s => ?_
    change ‖f s‖ ≤ β * ‖s‖
    rcases le_total 0 s with hs | hs
    · exact bd s hs
    · have := bd (-s) (by linarith)
      rwa [fneg, norm_neg, norm_neg] at this
  have lin : ∀ s, f s = f 1 * s := by
    intro s
    have := map_real_smul g gc s 1
    simp only [smul_eq_mul, mul_one] at this
    change f s = s * f 1 at this
    rw [this, mul_comm]
  have main : ∀ i x y, K i (y - x) → d x y = f 1 * dInf x y := by
    intro i x y hxy
    rw [inc i x y hxy, dInf_K hxy, lin (y i), lin (x i)]
    ring
  refine ⟨f 1, ?_, fun x y => ?_⟩
  · rw [fpos 1 zero_le_one]
    refine lt_of_le_of_ne (dnn _ _) fun h0 => ?_
    have h1 := congrFun ((hd.1 _ _).1 h0.symm) 0
    exact zero_ne_one h1
  · obtain ⟨i, hi⟩ := Finite.exists_max fun j => |(y - x) j|
    rcases le_total 0 ((y - x) i) with h0 | h0
    · exact main i x y fun j => by rw [← abs_of_nonneg h0]; exact hi j
    · rw [hd.2.1, dInf_symm]
      refine main i y x fun j => ?_
      have h1 := hi j
      simp only [Pi.sub_apply] at h0 h1 ⊢
      rw [abs_sub_comm, abs_of_nonpos h0] at h1
      linarith

end

end OMA.P_mo_162901_c2

theorem OMA.solution : type_of% @OMA.S_mo_162901_c2.main := by
  intro d hd
  refine ⟨OMA.P_mo_162901_c2.forward hd, ?_⟩
  rintro ⟨c, hc, h⟩
  refine ⟨c, c, hc, le_rfl, fun x y z => ?_⟩
  have e : OMA.S_mo_162901_c2.defect d x y z
      = c * OMA.S_mo_162901_c2.defect OMA.S_mo_162901_c2.dInf x y z := by
    unfold OMA.S_mo_162901_c2.defect
    rw [h, h, h]
    ring
  exact ⟨e.ge, e.le⟩
