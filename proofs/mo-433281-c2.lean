import OMAStatements.S_mo_433281_c2

namespace OMA.P_mo_433281_c2
open Module OMA.S_mo_433281_c2

universe u v w

theorem frob {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (τ : A →ₗ[k] k) (hs : ∀ x y, τ (x * y) = τ (y * x)) (hn : ∀ x, (∀ y, τ (y * x) = 0) → x = 0)
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    ∃ e : Dual k M ≃ₗ[k] (M →ₗ[A] A), (∀ (φ : Dual k M) (m : M), τ (e φ m) = φ m) ∧
      ∀ (φ : Dual k M) (g : A), e (φ ∘ₗ Algebra.lsmul k k M g) = MulOpposite.op g • e φ := by
  classical
  let T : A →ₗ[k] Dual k A :=
    { toFun := fun x => τ ∘ₗ LinearMap.mulRight k x
      map_add' := by intro x y; ext z; simp [mul_add]
      map_smul' := by intro c x; ext z; simp }
  have hT : ∀ x y, T x y = τ (y * x) := fun x y => rfl
  have hTi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hn x fun y => by rw [← hT, hx]; rfl
  have hTs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hTi
  let P : (M →ₗ[A] A) →ₗ[k] Dual k M :=
    { toFun := fun ψ => τ ∘ₗ ψ.restrictScalars k
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro c x; ext z; simp }
  have hP : ∀ ψ m, P ψ m = τ (ψ m) := fun x y => rfl
  have hPi : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    ext m
    refine hn _ fun y => ?_
    rw [← smul_eq_mul, ← map_smul, ← hP, hψ]; rfl
  have hPs : Function.Surjective P := by
    intro φ
    choose f hf using hTs
    have key : ∀ m y, τ (y * f (φ ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars k)) = φ (y • m) := by
      intro m y
      rw [← hT, hf]; simp
    have uniq : ∀ a b : A, (∀ y, τ (y * a) = τ (y * b)) → a = b := by
      intro a b h
      refine sub_eq_zero.1 (hn _ fun y => ?_)
      rw [mul_sub, map_sub, h, sub_self]
    refine ⟨{ toFun := fun m => f (φ ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars k)
              map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro x y
      apply uniq
      intro z
      rw [mul_add, map_add, key, key, key, smul_add, map_add]
    · intro c x
      apply uniq
      intro z
      rw [key, RingHom.id_apply, smul_eq_mul, ← mul_assoc, key, smul_smul]
    · ext m
      rw [hP]
      have := key m 1
      rw [one_mul, one_smul] at this
      exact this
  let e := (LinearEquiv.ofBijective P ⟨hPi, hPs⟩).symm
  have he : ∀ φ, P (e φ) = φ := fun φ => (LinearEquiv.ofBijective P ⟨hPi, hPs⟩).apply_symm_apply φ
  have he' : ∀ (φ : Dual k M) (m : M), τ (e φ m) = φ m := fun φ m => by rw [← hP, he]
  refine ⟨e, he', fun φ g => hPi ?_⟩
  rw [he]
  ext m
  rw [hP]
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  rw [hs, ← smul_eq_mul, ← map_smul, he']

section
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V] (Q : QuadraticForm k V)
open CliffordAlgebra

theorem exEquiv : Nonempty (CliffordAlgebra Q ≃ₗ[k] ExteriorAlgebra k V) := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (R := k) (M := V) (N := k) (0 - Q)
  exact ⟨changeFormEquiv hB⟩

variable [FiniteDimensional k V]

theorem fin : FiniteDimensional k (CliffordAlgebra Q) := by
  obtain ⟨e⟩ := exEquiv Q
  have := Module.Finite.of_basis (finBasis k V).ExteriorAlgebra
  exact Module.Finite.equiv e.symm

theorem finrank_cl : finrank k (CliffordAlgebra Q) = 2 ^ finrank k V := by
  obtain ⟨e⟩ := exEquiv Q
  rw [e.finrank_eq, finrank_eq_card_basis (finBasis k V).ExteriorAlgebra]
  simp

theorem ntriv : Nontrivial (CliffordAlgebra Q) := by
  have := fin Q
  apply Module.nontrivial_of_finrank_pos (R := k)
  rw [finrank_cl]; positivity

omit [FiniteDimensional k V] in
theorem sp_apply (x : CliffordAlgebra Q) : scalarPart Q x =
    ((2 : k) ^ finrank k V)⁻¹ * LinearMap.trace k _ (LinearMap.mulLeft k x) := rfl

theorem sp_one (h2 : (2 : k) ≠ 0) : scalarPart Q 1 = 1 := by
  have := fin Q
  rw [sp_apply, LinearMap.mulLeft_one, LinearMap.trace_id, finrank_cl]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero _ h2)

theorem sp_comm (x y : CliffordAlgebra Q) : scalarPart Q (x * y) = scalarPart Q (y * x) := by
  rw [sp_apply, sp_apply, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  congr 1
  exact LinearMap.trace_mul_comm k _ _

theorem sp_invol (x : CliffordAlgebra Q) : scalarPart Q (involute x) = scalarPart Q x := by
  rw [sp_apply, sp_apply, ← LinearMap.trace_conj' (LinearMap.mulLeft k x) (involuteEquiv (Q := Q)).toLinearEquiv]
  congr 2
  ext y
  simp [LinearEquiv.conj_apply]

theorem sp_odd (h2 : (2 : k) ≠ 0) (x : CliffordAlgebra Q) (h : involute x = -x) : scalarPart Q x = 0 := by
  have := sp_invol Q x
  rw [h, map_neg] at this
  have h3 : (2 : k) * scalarPart Q x = 0 := by linear_combination -this
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem sp_anti (h2 : (2 : k) ≠ 0) (x u v : CliffordAlgebra Q) (h1 : v * u = 1) (h1' : u * v = 1) (h : u * x = -(x * u)) :
    scalarPart Q x = 0 := by
  have h4 : scalarPart Q (v * (u * x)) = scalarPart Q x := by rw [← mul_assoc, h1, one_mul]
  have h5 : scalarPart Q (v * (u * x)) = -scalarPart Q x := by
    rw [h, mul_neg, map_neg, ← mul_assoc, sp_comm, ← mul_assoc, h1', one_mul]
  have h3 : (2 : k) * scalarPart Q x = 0 := by linear_combination h5 - h4
  exact (mul_eq_zero.1 h3).resolve_left h2

variable {n : ℕ} (b : Basis (Fin n) k V)

/-- list product -/
noncomputable def W (l : List (Fin n)) : CliffordAlgebra Q := (l.map fun i => ι Q (b i)).prod

omit [FiniteDimensional k V] in
theorem W_cons (i : Fin n) (l) : W Q b (i :: l) = ι Q (b i) * W Q b l := by simp [W]

omit [FiniteDimensional k V] in
theorem W_comm (hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) (i : Fin n) (l : List (Fin n)) :
    ι Q (b i) * W Q b l = (-1 : k) ^ (l.countP (· ≠ i)) • (W Q b l * ι Q (b i)) := by
  induction l with
  | nil => simp [W]
  | cons j l ih =>
    rw [W_cons]
    by_cases h : j = i
    · subst h
      rw [List.countP_cons_of_neg (by simp), mul_assoc, ih, mul_smul_comm]
    · rw [List.countP_cons_of_pos (by simpa using h), ← mul_assoc,
        ι_mul_ι_comm_of_isOrtho (a := b i) (b := b j) (by
          exact QuadraticMap.isOrtho_polarBilin.1 (hb i j (Ne.symm h))), neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]

omit [FiniteDimensional k V] in
theorem W_inv (l : List (Fin n)) : involute (W Q b l) = (-1 : k) ^ l.length • W Q b l := by
  induction l with
  | nil => simp [W]
  | cons j l ih => rw [W_cons, map_mul, ih, involute_ι, List.length_cons, pow_succ]; simp

omit [FiniteDimensional k V] in
theorem Q_ne (hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (i : Fin n) : Q (b i) ≠ 0 := by
  intro h
  apply b.ne_zero i
  apply hQ.1
  intro y
  have : (QuadraticMap.polarBilin Q) (b i) = 0 := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst hij; simp [h]
    · simpa using hb i j hij
  rw [this]; rfl

omit [FiniteDimensional k V] in
theorem W_unit (h : ∀ i, Q (b i) ≠ 0) (l : List (Fin n)) : IsUnit (W Q b l) := by
  induction l with
  | nil => simp [W]
  | cons j l ih =>
    rw [W_cons]
    refine IsUnit.mul ?_ ih
    refine ⟨⟨ι Q (b j), (Q (b j))⁻¹ • ι Q (b j), ?_, ?_⟩, rfl⟩ <;>
    simp [ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, h j]

theorem flip_aux {A : Type*} [Ring A] [Algebra k A] (c : k) (hc : c * c = 1) (u e r : A) (h1 : r * e = 1)
    (h2 : e * r = 1) (h : u * e = c • (e * u)) : u * r = c • (r * u) := by
  have : r * (u * e) * r = c • (u * r) := by
    rw [h, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h1, one_mul]
  rw [mul_assoc, mul_assoc, h2, mul_one] at this
  rw [this, smul_smul, hc, one_smul]

theorem sp_orth (h2 : (2 : k) ≠ 0) (hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
    (hq : ∀ i, Q (b i) ≠ 0) (l l' : List (Fin n)) (hl : l.Nodup) (hl' : l'.Nodup) (r : CliffordAlgebra Q)
    (h1 : r * W Q b l = 1) (h3 : W Q b l * r = 1) (i : Fin n) (hi : ¬ (i ∈ l ↔ i ∈ l')) :
    scalarPart Q (r * W Q b l') = 0 := by
  have sq : ∀ m : ℕ, (-1 : k) ^ m * (-1 : k) ^ m = 1 := fun m => by rw [← mul_pow]; simp
  have hr : involute r = (-1 : k) ^ l.length • r := by
    have h4 : involute r * involute (W Q b l) = 1 := by rw [← map_mul, h1, map_one]
    have h5 : involute r * (involute (W Q b l) * r) = r := by rw [← mul_assoc, h4, one_mul]
    rw [W_inv, smul_mul_assoc, h3, mul_smul_comm, mul_one] at h5
    rw [← h5, smul_smul, h5, sq, one_smul]
  rcases Nat.even_or_odd (l.length + l'.length) with hp | hp
  · have hu : ι Q (b i) * ((Q (b i))⁻¹ • ι Q (b i)) = 1 := by
      simp [ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, hq i]
    have hu' : ((Q (b i))⁻¹ • ι Q (b i)) * ι Q (b i) = 1 := by
      simp [ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, hq i]
    refine sp_anti Q h2 _ (ι Q (b i)) _ hu' hu ?_
    rw [← mul_assoc, flip_aux _ (sq _) _ _ _ h1 h3 (W_comm Q b hb i l), smul_mul_assoc, mul_assoc, W_comm Q b hb i l',
      mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc]
    have ho : Odd (l.countP (· ≠ i) + l'.countP (· ≠ i)) := by
      have e1 := List.length_eq_countP_add_countP (fun j => decide (j ≠ i)) (l := l)
      have e2 := List.length_eq_countP_add_countP (fun j => decide (j ≠ i)) (l := l')
      have c1 : l.countP (fun j => ¬ (decide (j ≠ i)) = true) = l.count i := by
        simp [List.count, BEq.beq]
      have c2 : l'.countP (fun j => ¬ (decide (j ≠ i)) = true) = l'.count i := by
        simp [List.count, BEq.beq]
      rw [c1, hl.count] at e1
      rw [c2, hl'.count] at e2
      grind
    rw [ho.neg_one_pow, neg_one_smul]
  · refine sp_odd Q h2 _ ?_
    rw [map_mul, hr, W_inv, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hp.neg_one_pow, neg_one_smul]

theorem sp_dual (h2 : (2 : k) ≠ 0) (hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
    (hq : ∀ i, Q (b i) ≠ 0) (s t : Finset (Fin n)) :
    scalarPart Q (Ring.inverse (basisProd Q b s) * basisProd Q b t) = if s = t then 1 else 0 := by
  have hs := W_unit Q b hq (s.sort (· ≤ ·))
  split_ifs with h
  · subst h
    have h5 : Ring.inverse (basisProd Q b s) * basisProd Q b s = 1 := Ring.inverse_mul_cancel _ hs
    rw [h5, sp_one Q h2]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    exact sp_orth Q b h2 hb hq _ _ (Finset.sort_nodup _ _) (Finset.sort_nodup _ _) _
      (Ring.inverse_mul_cancel _ hs) (Ring.mul_inverse_cancel _ hs) i (by simpa using hi)

theorem expand (h2 : (2 : k) ≠ 0) (hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
    (hq : ∀ i, Q (b i) ≠ 0) (x : CliffordAlgebra Q) :
    x = ∑ s, scalarPart Q (Ring.inverse (basisProd Q b s) * x) • basisProd Q b s := by
  have co : ∀ (c : Finset (Fin n) → k) t,
      scalarPart Q (Ring.inverse (basisProd Q b t) * ∑ s, c s • basisProd Q b s) = c t := by
    intro c t
    simp [Finset.mul_sum, sp_dual Q b h2 hb hq]
  have li : LinearIndependent k (basisProd Q b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    rw [← co g t, hg]; simp
  let B := basisOfLinearIndependentOfCardEqFinrank li (by
    rw [finrank_cl, finrank_eq_card_basis b]; simp)
  have hx := B.sum_repr x
  simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank] at hx
  conv_lhs => rw [← hx]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  conv_rhs => rw [← hx]
  rw [co]

/-- iterated span -/
noncomputable def P : List (Fin n) → Submodule k (CliffordAlgebra Q)
  | [] => Submodule.span k {1}
  | i :: l => P l ⊔ (P l).map (LinearMap.mulLeft k (ι Q (b i)))

/-- fewer than m vectors -/
def G (m : ℕ) : Submodule k (CliffordAlgebra Q) :=
  Submodule.span k {x | ∃ l : List V, l.length < m ∧ x = (l.map (ι Q)).prod}

omit [FiniteDimensional k V] in
theorem mem_P (i l x) : x ∈ P Q b (i :: l) ↔ ∃ y ∈ P Q b l, ∃ z ∈ P Q b l, y + ι Q (b i) * z = x := by
  rw [P, Submodule.mem_sup]
  simp

omit [FiniteDimensional k V] in
theorem one_P (l) : 1 ∈ P Q b l := by
  induction l with
  | nil => exact Submodule.subset_span rfl
  | cons i l ih => exact Submodule.mem_sup_left ih

omit [FiniteDimensional k V] in
theorem W_P (l) : W Q b l ∈ P Q b l := by
  induction l with
  | nil => exact Submodule.subset_span (by simp [W])
  | cons i l ih => rw [mem_P]; exact ⟨0, zero_mem _, _, ih, by rw [zero_add, W_cons]⟩

omit [FiniteDimensional k V] in
theorem P_mul (l) : ∀ u ∈ l, ∀ x ∈ P Q b l, ι Q (b u) * x ∈ P Q b l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro u hu x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_P Q b _ _ _).1 hx
    by_cases h : u = i
    · subst h
      refine (mem_P Q b _ _ _).2 ⟨Q (b u) • z, Submodule.smul_mem _ _ hz, y, hy, ?_⟩
      rw [mul_add, ← mul_assoc, ι_sq_scalar, Algebra.smul_def, add_comm]
    · have hu : u ∈ l := by simpa [h] using hu
      refine (mem_P Q b _ _ _).2 ⟨ι Q (b u) * y + QuadraticMap.polar Q (b u) (b i) • z,
        add_mem (ih u hu y hy) (Submodule.smul_mem _ _ hz), -(ι Q (b u) * z), neg_mem (ih u hu z hz), ?_⟩
      rw [mul_add, ← mul_assoc, ι_mul_ι_comm, sub_mul, Algebra.smul_def, mul_neg, mul_assoc]
      abel

omit [FiniteDimensional k V] in
theorem P_top : P Q b (List.finRange n) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (one_P Q b _)
  | add x y hx hy => exact add_mem hx hy
  | ι_mul x m hx =>
    rw [← b.sum_repr m, map_sum, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (P_mul Q b _ i (List.mem_finRange i) x hx)

omit [FiniteDimensional k V] in
theorem G_mono {m m' : ℕ} (h : m ≤ m') : G Q m ≤ G Q m' :=
  Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.trans_le h, hx⟩

omit [FiniteDimensional k V] in
theorem G_mul {m : ℕ} (v : V) (x) (hx : x ∈ G Q m) : ι Q v * x ∈ G Q (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨l, hl, rfl⟩ := h; exact Submodule.subset_span ⟨v :: l, by simpa using hl, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

omit [FiniteDimensional k V] in
theorem P_G (l) : P Q b l ≤ G Q (l.length + 1) := by
  induction l with
  | nil =>
    rw [P, Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨[], by simp, by simp⟩
  | cons i l ih =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_P Q b _ _ _).1 hx
    exact add_mem (G_mono Q (by simp) (ih hy)) (G_mul Q _ _ (ih hz))

omit [FiniteDimensional k V] in
theorem D_G (d : Dual k V) {m : ℕ} (x) (hx : x ∈ G Q (m + 1)) : contractLeft d x ∈ G Q m := by
  have key : ∀ l : List V, contractLeft d (l.map (ι Q)).prod ∈ G Q l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons, contractLeft_ι_mul]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by simp, rfl⟩)) (G_mul Q _ _ ih)
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨l, hl, rfl⟩ := h; exact G_mono Q (by omega) (key l)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [FiniteDimensional k V] in
theorem D_P (i : Fin n) (l) (hi : i ∉ l) : ∀ x ∈ P Q b l, contractLeft (b.coord i) x = 0 := by
  induction l with
  | nil =>
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp
  | cons j l ih =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := (mem_P Q b _ _ _).1 hx
    have hl : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    have hj : j ≠ i := fun h => hi (by simp [h])
    rw [map_add, contractLeft_ι_mul, ih hl y hy, ih hl z hz]
    simp [Finsupp.single_apply, hj]

theorem W_not_G (l : List (Fin n)) (hl : l.Nodup) : W Q b l ∉ G Q l.length := by
  have := ntriv Q
  induction l with
  | nil => simp [W, G]
  | cons i l ih =>
    intro h
    rw [List.nodup_cons] at hl
    apply ih hl.2
    have := D_G Q (b.coord i) _ h
    rwa [W_cons, contractLeft_ι_mul, D_P Q b i l hl.1 _ (W_P Q b l), mul_zero, sub_zero, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, one_smul] at this

theorem ex_top : ∃ τ : CliffordAlgebra Q →ₗ[k] k, τ ≠ 0 ∧
    ∀ l : List V, l.length < finrank k V → τ (l.map (ι Q)).prod = 0 := by
  have h := W_not_G Q (finBasis k V) (List.finRange _) (List.nodup_finRange _)
  rw [List.length_finRange] at h
  obtain ⟨f, hf, hG⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨f, fun h0 => hf (by rw [h0]; rfl), fun l hl => hG (Submodule.subset_span ⟨l, hl, rfl⟩)⟩

omit [FiniteDimensional k V] in
theorem D_mul (d : Dual k V) (x y : CliffordAlgebra Q) :
    contractLeft d (x * y) = contractLeft d x * y + involute x * contractLeft d y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contractLeft_algebraMap_mul, contractLeft_algebraMap]
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]; abel
  | ι_mul x m hx =>
    rw [mul_assoc, contractLeft_ι_mul, hx, contractLeft_ι_mul, map_mul, involute_ι]
    simp only [mul_add, sub_mul, smul_mul_assoc, neg_mul, mul_assoc]; abel

section top
variable (τ : CliffordAlgebra Q →ₗ[k] k)
  (hτ : ∀ l : List V, l.length < finrank k V → τ (l.map (ι Q)).prod = 0)
include hτ

theorem tau_D (d : Dual k V) (x) : τ (contractLeft d x) = 0 := by
  have h : G Q (finrank k V) ≤ LinearMap.ker τ := by
    rw [G, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact hτ l hl
  apply h
  apply D_G
  have := P_G Q (finBasis k V) (List.finRange _)
  rw [P_top, List.length_finRange] at this
  exact this trivial

theorem tau_symm (h2 : (2 : k) = 0) (x y) : τ (x * y) = τ (y * x) := by
  have h22 : ∀ z : CliffordAlgebra Q, z + z = 0 := fun z => by rw [← two_smul k z, h2, zero_smul]
  have h23 : ∀ z : CliffordAlgebra Q, -z = z := fun z => neg_eq_of_add_eq_zero_left (h22 z)
  have hv : ∀ (v : V) w, ι Q v * w + w * ι Q v = contractLeft (QuadraticMap.polarBilin Q v) w := by
    intro v w
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r => rw [Algebra.commutes, h22, contractLeft_algebraMap]
    | add x z hx hz => rw [map_add, ← hx, ← hz, mul_add, add_mul]; abel
    | ι_mul x m hx =>
      rw [contractLeft_ι_mul, ← hx, ← mul_assoc, ι_mul_ι_comm, sub_mul, ← Algebra.smul_def, mul_add,
        QuadraticMap.polarBilin_apply_apply, sub_eq_add_neg, sub_eq_add_neg, h23, h23]
      simp only [mul_assoc]; abel_nf
  have hv' : ∀ (v : V) w, τ (ι Q v * w) = τ (w * ι Q v) := by
    intro v w
    have h := tau_D Q τ hτ (QuadraticMap.polarBilin Q v) w
    rw [← hv, map_add] at h
    linear_combination h - (h2 * τ (w * ι Q v))
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap r => rw [Algebra.commutes]
  | add x z hx hz => rw [add_mul, mul_add, map_add, map_add, hx, hz]
  | ι_mul x m hx => rw [mul_assoc, hv', mul_assoc, hx, mul_assoc]

theorem tau_nondeg (h0 : τ ≠ 0) (x) (hx : ∀ y, τ (y * x) = 0) : x = 0 := by
  have hD : ∀ (d : Dual k V) x, (∀ y, τ (y * x) = 0) → ∀ y, τ (y * contractLeft d x) = 0 := by
    intro d x hx y
    have h := tau_D Q τ hτ d (involute y * x)
    rwa [D_mul, map_add, hx, zero_add, involute_involute] at h
  have key : ∀ l : List (Fin (finrank k V)), l.Nodup → ∀ x ∈ P Q (finBasis k V) l,
      (∀ y, τ (y * x) = 0) → x = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ x hx h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      by_contra hc
      have hc : c ≠ 0 := fun h => hc (by rw [h, zero_smul])
      apply h0
      ext y
      have := h y
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hc
    | cons i l ih =>
      intro hl x hx h
      rw [List.nodup_cons] at hl
      obtain ⟨y, hy, z, hz, rfl⟩ := (mem_P Q _ _ _ _).1 hx
      have h1 : contractLeft ((finBasis k V).coord i) (y + ι Q (finBasis k V i) * z) = z := by
        rw [map_add, contractLeft_ι_mul, D_P Q _ i l hl.1 y hy, D_P Q _ i l hl.1 z hz]
        simp
      have hz0 : z = 0 := by
        apply ih hl.2 z hz
        have := hD ((finBasis k V).coord i) _ h
        rwa [h1] at this
      subst hz0
      rw [mul_zero, add_zero] at h ⊢
      exact ih hl.2 y hy h
  exact key _ (List.nodup_finRange _) x (by rw [P_top]; trivial) hx
end top
end
end OMA.P_mo_433281_c2

open OMA.P_mo_433281_c2 OMA.S_mo_433281_c2 Module in
theorem OMA.solution : type_of% @OMA.S_mo_433281_c2.main := by
  intro k V _ _ _ _ Q
  have hfin := fin Q
  refine ⟨fun h2 hQ => ⟨fun n b hb => ⟨sp_one Q h2, fun s hs => ?_⟩, ?_⟩, fun h2 => ⟨ex_top Q, ?_⟩⟩
  · have := sp_dual Q b h2 hb (Q_ne Q b hb hQ) ∅ s
    rw [if_neg (Ne.symm hs)] at this
    simpa [basisProd] using this
  · intro M _ _ _ _
    have hn : ∀ x, (∀ y, scalarPart Q (y * x) = 0) → x = 0 := by
      let _ : Invertible (2 : k) := invertibleOfNonzero h2
      obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := QuadraticMap.polarBilin Q)
        ⟨fun x y => by simp [QuadraticMap.polar_comm]⟩
      have hb : ∀ i j, i ≠ j → QuadraticMap.polar Q (v i) (v j) = 0 := fun i j hij => hv hij
      intro x hx
      rw [expand Q v h2 hb (Q_ne Q v hb hQ) x]
      simp [hx]
    obtain ⟨e, he, he'⟩ := frob (scalarPart Q) (sp_comm Q) hn M
    refine ⟨e, he, he', fun n b hb φ m => ?_⟩
    rw [expand Q b h2 hb (Q_ne Q b hb hQ) (e φ m)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_eq_mul, ← map_smul, he]
  · intro τ h0 hτ M _ _ _ _
    exact frob τ (tau_symm Q τ hτ h2) (tau_nondeg Q τ hτ h0) M
