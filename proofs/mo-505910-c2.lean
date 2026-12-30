import OMAStatements.S_mo_505910_c2

open OMA.S_mo_505910_c2

namespace OMA.P_mo_505910_c2

lemma D_add (s : Fin 2) (f g : Conv) : D s (f + g) = D s f + D s g :=
  Subtype.ext (map_add (MvPowerSeries.pderiv ℂ s) f.1 g.1)

lemma D_mul (s : Fin 2) (f g : Conv) : D s (f * g) = f * D s g + g * D s f :=
  Subtype.ext ((MvPowerSeries.pderiv ℂ s).leibniz f.1 g.1)

lemma D_zero (s : Fin 2) : D s 0 = 0 :=
  Subtype.ext (map_zero (MvPowerSeries.pderiv ℂ s))

lemma isConv_X (s : Fin 2) : IsConv (MvPowerSeries.X s) := by
  refine ⟨1, 1, fun n => ?_⟩
  rw [MvPowerSeries.coeff_X]
  split_ifs <;> simp

/-- The variables as convergent power series. -/
noncomputable def V (s : Fin 2) : Conv := ⟨MvPowerSeries.X s, isConv_X s⟩

lemma D_V_self (s : Fin 2) : D s (V s) = 1 := Subtype.ext MvPowerSeries.pderiv_X_self

lemma D_V_ne {s t : Fin 2} (h : t ≠ s) : D s (V t) = 0 :=
  Subtype.ext (MvPowerSeries.pderiv_X_of_ne h)

/-- The Jacobian minor. -/
noncomputable def mn (f g : Conv) : Conv := D 0 f * D 1 g - D 1 f * D 0 g

lemma mn_mem_Jac {k : ℕ} (f : Fin k → Conv) (i j : Fin k) : mn (f i) (f j) ∈ Jac f := by
  rcases lt_trichotomy i j with h | h | h
  · exact Ideal.subset_span ⟨i, j, h, rfl⟩
  · subst h
    have : mn (f i) (f i) = 0 := by unfold mn; ring
    rw [this]; exact Ideal.zero_mem _
  · have h1 : mn (f j) (f i) ∈ Jac f := Ideal.subset_span ⟨j, i, h, rfl⟩
    have : mn (f i) (f j) = - mn (f j) (f i) := by unfold mn; ring
    rw [this]; exact (Jac f).neg_mem h1

section upper

variable {k : ℕ} {f : Fin k → Conv} {M : Ideal Conv}

lemma mul_mem_of (h1 : ∀ i j, f i * f j ∈ M) (h2 : ∀ s i j, f i * D s (f j) ∈ M)
    {g h : Conv} (hg : g ∈ Ideal.span (Set.range f)) (hh : h ∈ Ideal.span (Set.range f)) :
    g * h ∈ M ∧ ∀ s, g * D s h ∈ M := by
  have key : ∀ i, f i * h ∈ M ∧ ∀ s, f i * D s h ∈ M := by
    intro i
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨h1 i j, fun s => h2 s i j⟩
    | zero => simp [D_zero]
    | add x y _ _ hx hy =>
      refine ⟨by rw [mul_add]; exact M.add_mem hx.1 hy.1, fun s => ?_⟩
      rw [D_add, mul_add]; exact M.add_mem (hx.2 s) (hy.2 s)
    | smul a x _ hx =>
      rw [smul_eq_mul]
      refine ⟨by rw [mul_left_comm]; exact M.mul_mem_left a hx.1, fun s => ?_⟩
      have : f i * D s (a * x) = a * (f i * D s x) + D s a * (f i * x) := by rw [D_mul]; ring
      rw [this]
      exact M.add_mem (M.mul_mem_left _ (hx.2 s)) (M.mul_mem_left _ hx.1)
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact key j
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨by rw [add_mul]; exact M.add_mem hx.1 hy.1, fun s => ?_⟩
    rw [add_mul]; exact M.add_mem (hx.2 s) (hy.2 s)
  | smul a x _ hx =>
    rw [smul_eq_mul]
    refine ⟨by rw [mul_assoc]; exact M.mul_mem_left a hx.1, fun s => ?_⟩
    rw [mul_assoc]; exact M.mul_mem_left a (hx.2 s)

lemma mn_mem_of (h0 : ∀ i j, mn (f i) (f j) ∈ M)
    (h1 : ∀ i j, f i * f j ∈ M) (h2 : ∀ s i j, f i * D s (f j) ∈ M)
    {g h : Conv} (hg : g ∈ Ideal.span (Set.range f)) (hh : h ∈ Ideal.span (Set.range f)) :
    mn g h ∈ M := by
  have key : ∀ i, mn (f i) h ∈ M := by
    intro i
    have hi : f i ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨i, rfl⟩
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h0 i j
    | zero => simp [mn, D_zero]
    | add x y _ _ hx hy =>
      have : mn (f i) (x + y) = mn (f i) x + mn (f i) y := by
        simp only [mn, D_add]; ring
      rw [this]; exact M.add_mem hx hy
    | smul a x hxI hx =>
      have : mn (f i) (a * x) =
          a * mn (f i) x + D 1 a * (x * D 0 (f i)) - D 0 a * (x * D 1 (f i)) := by
        simp only [mn, D_mul]; ring
      rw [smul_eq_mul, this]
      have h3 := (mul_mem_of h1 h2 hxI hi).2
      exact M.sub_mem (M.add_mem (M.mul_mem_left _ hx) (M.mul_mem_left _ (h3 0)))
        (M.mul_mem_left _ (h3 1))
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact key j
  | zero => simp [mn, D_zero]
  | add x y _ _ hx hy =>
    have : mn (x + y) h = mn x h + mn y h := by
      simp only [mn, D_add]; ring
    rw [this]; exact M.add_mem hx hy
  | smul a x hxI hx =>
    have : mn (a * x) h = a * mn x h + D 0 a * (x * D 1 h) - D 1 a * (x * D 0 h) := by
      simp only [mn, D_mul]; ring
    rw [smul_eq_mul, this]
    have h3 := (mul_mem_of h1 h2 hxI hh).2
    exact M.sub_mem (M.add_mem (M.mul_mem_left _ hx) (M.mul_mem_left _ (h3 1)))
      (M.mul_mem_left _ (h3 0))

lemma Jac_le_of (h0 : ∀ i j, mn (f i) (f j) ∈ M)
    (h1 : ∀ i j, f i * f j ∈ M) (h2 : ∀ s i j, f i * D s (f j) ∈ M)
    {l : ℕ} (g : Fin l → Conv) (hg : Ideal.span (Set.range g) = Ideal.span (Set.range f)) :
    Jac g ≤ M := by
  refine Ideal.span_le.2 ?_
  rintro p ⟨i, j, -, rfl⟩
  exact mn_mem_of h0 h1 h2 (hg ▸ Ideal.subset_span ⟨i, rfl⟩) (hg ▸ Ideal.subset_span ⟨j, rfl⟩)

end upper

/-- The multipliers `1, x, y`. -/
noncomputable def c : Fin 3 → Conv := ![1, V 0, V 1]

/-- The system `f_i, x f_i, y f_i`. -/
noncomputable def ext {k : ℕ} (f : Fin k → Conv) (m : Fin (3 * k)) : Conv :=
  c (finProdFinEquiv.symm m).1 * f (finProdFinEquiv.symm m).2

lemma ext_apply {k : ℕ} (f : Fin k → Conv) (a : Fin 3) (i : Fin k) :
    ext f (finProdFinEquiv (a, i)) = c a * f i := by simp [ext]

lemma span_ext {k : ℕ} (f : Fin k → Conv) :
    Ideal.span (Set.range (ext f)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨m, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨finProdFinEquiv (0, i), ?_⟩
    rw [ext_apply]; simp [c]

lemma mem_ext {k : ℕ} (f : Fin k → Conv) (i j : Fin k) :
    mn (f i) (f j) ∈ Jac (ext f) ∧ f i * f j ∈ Jac (ext f) ∧
      f i * D 0 (f j) ∈ Jac (ext f) ∧ f i * D 1 (f j) ∈ Jac (ext f) := by
  have H : ∀ (a b : Fin 3) (i j : Fin k), mn (c a * f i) (c b * f j) ∈ Jac (ext f) := by
    intro a b i j
    rw [← ext_apply, ← ext_apply]; exact mn_mem_Jac _ _ _
  have x0 : D 0 (V 0) = 1 := D_V_self 0
  have x1 : D 1 (V 0) = 0 := D_V_ne (by decide)
  have y0 : D 0 (V 1) = 0 := D_V_ne (by decide)
  have y1 : D 1 (V 1) = 1 := D_V_self 1
  have A : ∀ i j, mn (f i) (f j) ∈ Jac (ext f) := fun i j => by simpa [c] using H 0 0 i j
  have B : ∀ i j, f i * D 1 (f j) ∈ Jac (ext f) := fun i j => by
    have h : mn (V 0 * f i) (f j) ∈ Jac (ext f) := by simpa [c] using H 1 0 i j
    have e : f i * D 1 (f j) = mn (V 0 * f i) (f j) - V 0 * mn (f i) (f j) := by
      simp only [mn, D_mul, x0, x1]; ring
    rw [e]; exact Ideal.sub_mem _ h (Ideal.mul_mem_left _ _ (A i j))
  have C : ∀ i j, f i * D 0 (f j) ∈ Jac (ext f) := fun i j => by
    have h : mn (V 1 * f i) (f j) ∈ Jac (ext f) := by simpa [c] using H 2 0 i j
    have e : f i * D 0 (f j) = V 1 * mn (f i) (f j) - mn (V 1 * f i) (f j) := by
      simp only [mn, D_mul, y0, y1]; ring
    rw [e]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (A i j)) h
  refine ⟨A i j, ?_, C i j, B i j⟩
  have h : mn (V 0 * f i) (V 1 * f j) ∈ Jac (ext f) := by simpa [c] using H 1 2 i j
  have e : f i * f j = mn (V 0 * f i) (V 1 * f j) - V 0 * V 1 * mn (f i) (f j)
      - V 0 * (f j * D 0 (f i)) - V 1 * (f i * D 1 (f j)) := by
    simp only [mn, D_mul, x0, x1, y0, y1]; ring
  rw [e]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ h (Ideal.mul_mem_left _ _ (A i j)))
    (Ideal.mul_mem_left _ _ (C j i))) (Ideal.mul_mem_left _ _ (B i j))

lemma Jac_le_ext {k : ℕ} (f : Fin k → Conv) {l : ℕ} (g : Fin l → Conv)
    (hg : Ideal.span (Set.range g) = Ideal.span (Set.range f)) : Jac g ≤ Jac (ext f) :=
  Jac_le_of (fun i j => (mem_ext f i j).1) (fun i j => (mem_ext f i j).2.1)
    (fun s i j => by
      fin_cases s
      · exact (mem_ext f i j).2.2.1
      · exact (mem_ext f i j).2.2.2) g hg

end OMA.P_mo_505910_c2

open OMA.P_mo_505910_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_505910_c2.main := by
  rintro I k f rfl
  refine ⟨⟨fun hmax i j => ?_, fun hcrit l g hg hle => ?_⟩, 3 * k, ext f, span_ext f,
    fun l' g' hg' => Jac_le_ext f g' hg'⟩
  · rw [← hmax _ (ext f) (span_ext f) (Jac_le_ext f f rfl)]
    exact (mem_ext f i j).2
  · refine le_antisymm (Jac_le_of (mn_mem_Jac f) (fun i j => (hcrit i j).1) (fun s i j => ?_) g hg)
      hle
    fin_cases s
    · exact (hcrit i j).2.1
    · exact (hcrit i j).2.2
