import OMAStatements.S_mo_417741_c2
import Mathlib

namespace OMA.P_mo_417741_c2
open Matrix

/-- The defining relations, as a predicate on five elements of a group. -/
def Rel {G : Type*} [Group G] (u s t d e : G) : Prop :=
  d * u * d⁻¹ = u ^ 2 ∧ e * u * e⁻¹ = u ^ 3 ∧ u * (s * u * s⁻¹) = (s * u * s⁻¹) * u ∧
  u * (t * u * t⁻¹) = (t * u * t⁻¹) * u ∧
  (s ^ 4 * u * (s ^ 4)⁻¹) * (t ^ 2 * u * (t ^ 2)⁻¹) = u

lemma Rel_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (hφ : Function.Injective φ)
    (u s t d e : G) : Rel (φ u) (φ s) (φ t) (φ d) (φ e) ↔ Rel u s t d e := by
  unfold Rel
  simp only [← map_mul, ← map_inv, ← map_pow, hφ.eq_iff]

abbrev gen (i : Fin 5) : FreeGroup (Fin 5) := FreeGroup.of i

/-- The relators. -/
def rels : Set (FreeGroup (Fin 5)) :=
  {gen 3 * gen 0 * (gen 3)⁻¹ * (gen 0 ^ 2)⁻¹,
   gen 4 * gen 0 * (gen 4)⁻¹ * (gen 0 ^ 3)⁻¹,
   gen 0 * (gen 1 * gen 0 * (gen 1)⁻¹) * ((gen 1 * gen 0 * (gen 1)⁻¹) * gen 0)⁻¹,
   gen 0 * (gen 2 * gen 0 * (gen 2)⁻¹) * ((gen 2 * gen 0 * (gen 2)⁻¹) * gen 0)⁻¹,
   (gen 1 ^ 4 * gen 0 * (gen 1 ^ 4)⁻¹) * (gen 2 ^ 2 * gen 0 * (gen 2 ^ 2)⁻¹) * (gen 0)⁻¹}

abbrev Gam : Type := PresentedGroup rels

lemma lift_rels {G : Type*} [Group G] (f : Fin 5 → G) :
    (∀ r ∈ rels, FreeGroup.lift f r = 1) ↔ Rel (f 0) (f 1) (f 2) (f 3) (f 4) := by
  unfold rels Rel
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_mul,
    map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]

noncomputable def homEquiv (G : Type*) [Group G] :
    (Gam →* G) ≃ {f : Fin 5 → G // Rel (f 0) (f 1) (f 2) (f 3) (f 4)} where
  toFun φ := ⟨fun i => φ (PresentedGroup.of i), by
    refine (lift_rels (fun i => φ (PresentedGroup.of i))).1 ?_
    intro r hr
    have h : FreeGroup.lift (fun i => φ (PresentedGroup.of i)) =
        φ.comp (PresentedGroup.mk rels) := by
      ext i; simp [PresentedGroup.of]
    rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
  invFun f := PresentedGroup.toGroup (f := f.1) ((lift_rels f.1).2 f.2)
  left_inv φ := by
    ext i; simp
  right_inv f := by
    ext i; simp

abbrev XG (G : Type*) [Group G] : Type _ :=
  {f : Fin 5 → G // Rel (f 0) (f 1) (f 2) (f 3) (f 4) ∧ f 0 ≠ 1}

lemma card_hom (G : Type*) [Group G] [Finite G] :
    Nat.card (Gam →* G) = Nat.card G ^ 4 + Nat.card (XG G) := by
  classical
  rw [Nat.card_congr (homEquiv G)]
  have e1 : {f : Fin 5 → G // Rel (f 0) (f 1) (f 2) (f 3) (f 4)} ≃
      {f : Fin 5 → G // f 0 = 1} ⊕ XG G :=
    { toFun := fun f => if h : f.1 0 = 1 then Sum.inl ⟨f.1, h⟩ else Sum.inr ⟨f.1, f.2, h⟩
      invFun := fun f => match f with
        | Sum.inl f => ⟨f.1, by rw [f.2]; simp [Rel]⟩
        | Sum.inr f => ⟨f.1, f.2.1⟩
      left_inv := by intro f; dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (f | f)
        · simp [f.2]
        · simp [f.2.2] }
  have e2 : {f : Fin 5 → G // f 0 = 1} ≃ (Fin 4 → G) :=
    { toFun := fun f i => f.1 i.succ
      invFun := fun f => ⟨Fin.cons 1 f, rfl⟩
      left_inv := by
        intro f; ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp [f.2]
        · simp
      right_inv := by intro f; ext i; simp }
  rw [Nat.card_congr e1, Nat.card_sum, Nat.card_congr e2, Nat.card_fun]
  simp

/-- Double counting along the conjugacy class of `w`. -/
lemma card_X (G : Type*) [Group G] [Finite G] (w : G) (hw : w ≠ 1)
    (hconj : ∀ f : XG G, ∃ g : G, g * w * g⁻¹ = f.1 0) :
    Nat.card (XG G) * Nat.card {g : G // g * w * g⁻¹ = w} =
      Nat.card G * Nat.card {f : Fin 4 → G // Rel w (f 0) (f 1) (f 2) (f 3)} := by
  classical
  have e : G × {f : Fin 4 → G // Rel w (f 0) (f 1) (f 2) (f 3)} ≃
      Σ x : XG G, {g : G // g * w * g⁻¹ = x.1 0} :=
    { toFun := fun p => ⟨⟨fun i => MulAut.conj p.1 ((Fin.cons w p.2.1 : Fin 5 → G) i),
          (Rel_map (MulAut.conj p.1).toMonoidHom (MulAut.conj p.1).injective _ _ _ _ _).2 p.2.2,
          by
            intro h
            exact hw ((MulAut.conj p.1).injective (h.trans (map_one _).symm))⟩,
          ⟨p.1, by simp⟩⟩
      invFun := fun y => ⟨y.2.1, ⟨fun i => MulAut.conj (y.2.1)⁻¹ (y.1.1 i.succ), by
          have h := (Rel_map (MulAut.conj (y.2.1)⁻¹).toMonoidHom
            (MulAut.conj (y.2.1)⁻¹).injective _ _ _ _ _).2 y.1.2.1
          have h0 : (MulAut.conj (y.2.1)⁻¹).toMonoidHom (y.1.1 0) = w := by
            have h1 := y.2.2
            change MulAut.conj (y.2.1)⁻¹ (y.1.1 0) = w
            refine (congrArg (MulAut.conj (y.2.1)⁻¹) h1.symm).trans ?_
            simp [mul_assoc]
          rw [h0] at h
          exact h⟩⟩
      left_inv := by
        rintro ⟨g, f, hf⟩
        refine Prod.ext rfl (Subtype.ext ?_)
        funext i
        simp [mul_assoc]
      right_inv := by
        rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
        have : (fun i => MulAut.conj g ((Fin.cons w (fun i : Fin 4 =>
            MulAut.conj g⁻¹ (f i.succ)) : Fin 5 → G) i)) = f := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hg
          · simp [mul_assoc]
        refine Sigma.ext (Subtype.ext this) ?_
        refine (Subtype.heq_iff_coe_eq ?_).2 rfl
        intro x
        exact iff_of_eq (congrArg (fun z => x * w * x⁻¹ = z) (congrFun this 0)) }
  have := Fintype.ofFinite (XG G)
  rw [← Nat.card_prod G, Nat.card_congr e, Nat.card_sigma]
  have : ∀ x : XG G, Nat.card {g : G // g * w * g⁻¹ = x.1 0} =
      Nat.card {g : G // g * w * g⁻¹ = w} := by
    intro x
    obtain ⟨g0, h0⟩ := hconj x
    refine Nat.card_congr ((Equiv.mulLeft g0⁻¹).subtypeEquiv ?_)
    intro g
    rw [← h0]
    simp only [Equiv.coe_mulLeft]
    constructor
    · intro h
      calc g0⁻¹ * g * w * (g0⁻¹ * g)⁻¹ = g0⁻¹ * (g * w * g⁻¹) * g0 := by group
        _ = w := by rw [h]; group
    · intro h
      calc g * w * g⁻¹ = g0 * (g0⁻¹ * g * w * (g0⁻¹ * g)⁻¹) * g0⁻¹ := by group
        _ = _ := by rw [h]
  simp only [this]
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

section GL2
variable {F : Type*} [Field F]

/-- The upper unitriangular matrix. -/
noncomputable def T (b : F) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, b; 0, 1] (by simp)

lemma T_val (b : F) : ((T b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, b; 0, 1] := rfl

lemma T_mul (a b : F) : T a * T b = T (a + b) := by
  apply Units.ext
  rw [Units.val_mul, T_val, T_val, T_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma T_inj {a b : F} (h : T a = T b) : a = b := by
  have := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 1) h
  simpa [T_val] using this

lemma T_zero : T (0 : F) = 1 := by
  apply Units.ext
  rw [T_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma T_ne : T (1 : F) ≠ 1 := by
  rw [← T_zero]; intro h; exact one_ne_zero (T_inj h)

/-- `g` is upper triangular with ratio `x` of the diagonal entries. -/
def Bor (x : F) (g : GL (Fin 2) F) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) F) 0 0 = x * (g : Matrix (Fin 2) (Fin 2) F) 1 1

lemma Bor_ne {x : F} {g : GL (Fin 2) F} (h : Bor x g) :
    x ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have hd : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two, h.1, h.2] at hd
  constructor <;> rintro h0 <;> simp [h0] at hd

lemma Bor_conj {x : F} {g : GL (Fin 2) F} (h : Bor x g) (b : F) : g * T b * g⁻¹ = T (x * b) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, T_val, T_val]
  obtain ⟨h1, h2⟩ := h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;> ring

lemma Bor_of_conj {x : F} {g : GL (Fin 2) F} (h : g * T 1 * g⁻¹ = T x) : Bor x g := by
  rw [mul_inv_eq_iff_eq_mul] at h
  have h' := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) h
  simp only [Units.val_mul, T_val] at h'
  have h1 := congrFun (congrFun h' 0) 1
  have h2 := congrFun (congrFun h' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  refine ⟨h2, ?_⟩
  linear_combination h1

lemma Bor_iff {x : F} {g : GL (Fin 2) F} : g * T 1 * g⁻¹ = T x ↔ Bor x g :=
  ⟨Bor_of_conj, fun h => by simpa using Bor_conj h 1⟩

lemma Bor_of_comm {g : GL (Fin 2) F} (h : T 1 * (g * T 1 * g⁻¹) = (g * T 1 * g⁻¹) * T 1) :
    ∃ x, Bor x g := by
  obtain ⟨M, hM⟩ : ∃ M, M = g * T 1 * g⁻¹ := ⟨_, rfl⟩
  rw [← hM] at h
  rw [eq_mul_inv_iff_mul_eq] at hM
  have h1 := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) h
  have h2 := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) hM
  simp only [Units.val_mul, T_val] at h1 h2
  have a1 := congrFun (congrFun h1 0) 0
  have a2 := congrFun (congrFun h1 0) 1
  have b1 := congrFun (congrFun h2 0) 0
  have b2 := congrFun (congrFun h2 0) 1
  have b3 := congrFun (congrFun h2 1) 0
  have b4 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 b1 b2 b3 b4
  have hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    by_contra hc
    rw [a1, zero_mul, zero_add] at b3 b4
    have : (M : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
      apply mul_right_cancel₀ hc; rw [b3, one_mul]
    rw [this, one_mul] at b4
    exact hc (by linear_combination -b4)
  refine ⟨(M : Matrix (Fin 2) (Fin 2) F) 0 1, hc, ?_⟩
  have hd : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two, hc] at hd
  have ha : (g : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
    intro h0; simp [h0] at hd
  rw [hc, mul_zero, add_zero] at b1
  have : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
    apply mul_right_cancel₀ ha; rw [b1, one_mul]
  rw [this] at b2
  linear_combination -b2

noncomputable def borEquiv (x : F) (hx : x ≠ 0) : {g : GL (Fin 2) F // Bor x g} ≃ Fˣ × F where
  toFun g := (Units.mk0 _ (Bor_ne g.2).2, (g.1 : Matrix (Fin 2) (Fin 2) F) 0 1)
  invFun p := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x * p.1, p.2; 0, (p.1 : F)]
    (by simp [hx]), by constructor <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩
  left_inv g := by
    obtain ⟨h1, h2⟩ := g.2
    apply Subtype.ext
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, h1, h2]
  right_inv p := by
    ext <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma card_Bor [Finite F] (x : F) (hx : x ≠ 0) :
    Nat.card {g : GL (Fin 2) F // Bor x g} = (Nat.card F - 1) * Nat.card F := by
  rw [Nat.card_congr (borEquiv x hx), Nat.card_prod, Nat.card_units]

/-- The affine points with nonzero coordinates. -/
abbrev Ecu (F : Type*) [Field F] : Type _ :=
  {z : F × F // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ^ 4 + z.2 ^ 2 = 1}

lemma Bor_mul {x y : F} {g h : GL (Fin 2) F} (hg : Bor x g) (hh : Bor y h) :
    Bor (x * y) (g * h) := by
  rw [← Bor_iff]
  have := Bor_conj hg (y * 1)
  rw [← Bor_conj hh, ← mul_assoc] at this
  rw [_root_.mul_inv_rev]
  simpa [mul_assoc] using this

lemma Bor_pow {x : F} {g : GL (Fin 2) F} (hg : Bor x g) (n : ℕ) : Bor (x ^ n) (g ^ n) := by
  induction n with
  | zero => simp [Bor]
  | succ n ih => rw [pow_succ, pow_succ]; exact Bor_mul ih hg

lemma T_pow (b : F) (n : ℕ) : (T b) ^ n = T (n * b) := by
  induction n with
  | zero => simp [T_zero]
  | succ n ih => rw [pow_succ, ih, T_mul]; congr 1; push_cast; ring

lemma Rel_T_iff (s t d e : GL (Fin 2) F) : Rel (T 1) s t d e ↔
    Bor 2 d ∧ Bor 3 e ∧ ∃ x y, Bor x s ∧ Bor y t ∧ x ^ 4 + y ^ 2 = 1 := by
  unfold Rel
  rw [T_pow, T_pow, Bor_iff, Bor_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨x, hx⟩ := Bor_of_comm h3
    obtain ⟨y, hy⟩ := Bor_of_comm h4
    refine ⟨by simpa using h1, by simpa using h2, x, y, hx, hy, ?_⟩
    rw [Bor_conj (Bor_pow hx 4), Bor_conj (Bor_pow hy 2), T_mul] at h5
    simpa using T_inj h5
  · rintro ⟨h1, h2, x, y, hx, hy, h⟩
    refine ⟨by simpa using h1, by simpa using h2, ?_, ?_, ?_⟩
    · rw [Bor_conj hx, T_mul, T_mul, add_comm]
    · rw [Bor_conj hy, T_mul, T_mul, add_comm]
    · rw [Bor_conj (Bor_pow hx 4), Bor_conj (Bor_pow hy 2), T_mul]
      simp [h]

lemma Bor_unique {x y : F} {g : GL (Fin 2) F} (h : Bor x g) (h' : Bor y g) : x = y :=
  mul_right_cancel₀ (Bor_ne h).2 (h.2.symm.trans h'.2)

lemma card_fiber [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card {f : Fin 4 → GL (Fin 2) F // Rel (T 1) (f 0) (f 1) (f 2) (f 3)} =
      Nat.card (Ecu F) * ((Nat.card F - 1) * Nat.card F) ^ 4 := by
  classical
  have e : (Σ z : Ecu F, ({g : GL (Fin 2) F // Bor z.1.1 g} × {g : GL (Fin 2) F // Bor z.1.2 g}) ×
        ({g : GL (Fin 2) F // Bor 2 g} × {g : GL (Fin 2) F // Bor 3 g})) ≃
      {f : Fin 4 → GL (Fin 2) F // Rel (T 1) (f 0) (f 1) (f 2) (f 3)} := by
    refine Equiv.ofBijective (fun w => ⟨![w.2.1.1.1, w.2.1.2.1, w.2.2.1.1, w.2.2.2.1],
      (Rel_T_iff _ _ _ _).2 ⟨w.2.2.1.2, w.2.2.2.2, w.1.1.1, w.1.1.2, w.2.1.1.2, w.2.1.2.2,
        w.1.2.2.2⟩⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, hz⟩, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩, ⟨d, hd⟩, ⟨e, he⟩⟩
        ⟨⟨⟨x', y'⟩, hz'⟩, ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩, ⟨d', hd'⟩, ⟨e', he'⟩⟩ h
      have h := congrArg Subtype.val h
      have a0 := congrFun h 0
      have a1 := congrFun h 1
      have a2 := congrFun h 2
      have a3 := congrFun h 3
      simp at a0 a1 a2 a3
      subst a0 a1 a2 a3
      obtain rfl := Bor_unique hs hs'
      obtain rfl := Bor_unique ht ht'
      rfl
    · rintro ⟨f, hf⟩
      obtain ⟨hd, he, x, y, hx, hy, h⟩ := (Rel_T_iff _ _ _ _).1 hf
      refine ⟨⟨⟨(x, y), (Bor_ne hx).1, (Bor_ne hy).1, h⟩, ⟨⟨f 0, hx⟩, ⟨f 1, hy⟩⟩,
        ⟨f 2, hd⟩, ⟨f 3, he⟩⟩, ?_⟩
      apply Subtype.ext
      funext i; fin_cases i <;> rfl
  have := Fintype.ofFinite (Ecu F)
  rw [← Nat.card_congr e, Nat.card_sigma]
  have : ∀ z : Ecu F, Nat.card (({g : GL (Fin 2) F // Bor z.1.1 g} ×
      {g : GL (Fin 2) F // Bor z.1.2 g}) ×
        ({g : GL (Fin 2) F // Bor 2 g} × {g : GL (Fin 2) F // Bor 3 g})) =
      ((Nat.card F - 1) * Nat.card F) ^ 4 := by
    intro z
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_Bor _ z.2.1, card_Bor _ z.2.2.1,
      card_Bor _ h2, card_Bor _ h3]
    ring
  simp only [this]
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

/-- A nontrivial element which is conjugate to its square and to its cube is conjugate
to `T 1`. -/
lemma conj_T {u d e : GL (Fin 2) F}
    (hd : d * u * d⁻¹ = u ^ 2) (he : e * u * e⁻¹ = u ^ 3) (hu : u ≠ 1) :
    ∃ g : GL (Fin 2) F, g * T 1 * g⁻¹ = u := by
  obtain ⟨A, hA⟩ : ∃ A, A = (u : Matrix (Fin 2) (Fin 2) F) := ⟨_, rfl⟩
  have hdet : A.det ≠ 0 := hA ▸ Matrix.GeneralLinearGroup.det_ne_zero u
  have t2 : (A ^ 2).trace = A.trace := by
    rw [hA, ← Units.val_pow_eq_pow_val, ← hd, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  have t3 : (A ^ 3).trace = A.trace := by
    rw [hA, ← Units.val_pow_eq_pow_val, ← he, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  have d2 : (A ^ 2).det = A.det := by
    rw [hA, ← Units.val_pow_eq_pow_val, ← hd, Units.val_mul, Units.val_mul, Matrix.det_mul_comm,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  have hdet1 : A.det = 1 := by
    rw [Matrix.det_pow] at d2
    apply mul_right_cancel₀ hdet; rw [one_mul, ← sq, d2]
  have hA1 : A ≠ 1 := by
    intro h; apply hu; apply Units.ext; rw [← hA, h]; rfl
  obtain ⟨a, b, c, d', rfl⟩ : ∃ a b c d', A = !![a, b; c, d'] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, pow_succ, Matrix.mul_apply,
    Fin.sum_univ_two] at t2 t3 hdet1
  have q2 : (a + d') ^ 2 - 2 = a + d' := by linear_combination t2 + 2 * hdet1
  have q3 : (a + d') ^ 3 - 3 * (a + d') = a + d' := by
    linear_combination t3 + 3 * (a + d') * hdet1
  have tr : a + d' = 2 := by linear_combination (a + d' + 1) * q2 - q3
  obtain rfl : d' = 2 - a := by linear_combination tr
  have key : ∀ P : Matrix (Fin 2) (Fin 2) F, P.det ≠ 0 →
      P * !![1, 1; 0, 1] = !![a, b; c, 2 - a] * P → ∃ g : GL (Fin 2) F, g * T 1 * g⁻¹ = u := by
    intro P hP h
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hP, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← hA, T_val]
    exact h
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · exfalso; apply hA1
      subst hc hb
      have : (a - 1) ^ 2 = 0 := by linear_combination -hdet1
      have : a = 1 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
      subst this
      ext i j; fin_cases i <;> fin_cases j <;> simp
      norm_num
    · refine key !![b, 0; 1 - a, 1] (by simp [hb]) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hdet1 | linear_combination -hdet1
  · refine key !![a - 1, 1; c, 0] (by simp [hc]) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hdet1 | linear_combination -hdet1

lemma card_X_GL [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (XG (GL (Fin 2) F)) * ((Nat.card F - 1) * Nat.card F) =
      Nat.card (GL (Fin 2) F) * (Nat.card (Ecu F) * ((Nat.card F - 1) * Nat.card F) ^ 4) := by
  have h := card_X (GL (Fin 2) F) (T 1) T_ne
    (fun f => conj_T f.2.1.1 f.2.1.2.1 f.2.2)
  rw [card_fiber h2 h3] at h
  simp only [Bor_iff] at h
  rwa [card_Bor _ one_ne_zero] at h

end GL2
section Count
variable {F : Type} [Field F] [Fintype F]

lemma card_roots {χ : MulChar F ℂ} {n : ℕ} (hn : 0 < n) (hχ : orderOf χ = n)
    (hdvd : n ∣ Fintype.card F - 1) (a : F) :
    (Nat.card {x : F // x ≠ 0 ∧ x ^ n = a} : ℂ) = ∑ j ∈ Finset.range n, (χ ^ j) a := by
  classical
  by_cases ha : a = 0
  · subst ha
    have : IsEmpty {x : F // x ≠ 0 ∧ x ^ n = 0} :=
      ⟨fun x => x.2.1 (pow_eq_zero_iff hn.ne' |>.1 x.2.2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun j _ => (χ ^ j).map_nonunit (by simp)).symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpow : ∀ m : ℕ, χ (g : F) ^ m = 1 ↔ n ∣ m := by
    intro m
    rw [← hχ, orderOf_dvd_iff_pow_eq_one, MulChar.eq_iff hg]
    simp [MulChar.pow_apply_coe]
  obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = a := ⟨Units.mk0 a ha, rfl⟩
  obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff.1 (hg u))
  obtain ⟨k, rfl⟩ : ∃ m : ℕ, g ^ m = u := by
    have := (mem_powers_iff_mem_zpowers (x := g) (y := u)).2 (hg u)
    exact this
  have hsum : ∀ j, (χ ^ j) ((g ^ k : Fˣ) : F) = (χ (g : F) ^ k) ^ j := by
    intro j; rw [MulChar.pow_apply_coe, Units.val_pow_eq_pow_val, map_pow]
  simp only [hsum]
  by_cases hnk : n ∣ k
  · rw [(hpow k).2 hnk]
    obtain ⟨m, rfl⟩ := hnk
    have e : {x : F // x ≠ 0 ∧ x ^ n = ((g ^ (n * m) : Fˣ) : F)} ≃ {x : Fˣ // x ^ n = 1} :=
      { toFun := fun x => ⟨Units.mk0 x.1 x.2.1 * (g ^ m)⁻¹, by
          apply Units.ext
          have := x.2.2
          rw [mul_pow, inv_pow, ← pow_mul, mul_comm m n, mul_inv_eq_one.2]
          apply Units.ext; simpa using this⟩
        invFun := fun y => ⟨((y.1 * g ^ m : Fˣ) : F), Units.ne_zero _, by
          rw [← Units.val_pow_eq_pow_val, mul_pow, y.2, one_mul, ← pow_mul, mul_comm m n]⟩
        left_inv := by intro x; apply Subtype.ext; simp
        right_inv := by intro y; apply Subtype.ext; apply Units.ext; simp }
    have hc : Nat.card {x : Fˣ // x ^ n = 1} = n := by
      have : NeZero n := ⟨hn.ne'⟩
      have ho : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
      obtain ⟨m, hm⟩ := hdvd
      have hprim : IsPrimitiveRoot (g ^ m) n := by
        refine (IsPrimitiveRoot.orderOf g).pow (orderOf_pos g) ?_
        rw [ho, hm, mul_comm]
      have h := (IsPrimitiveRoot.coe_units_iff.2 hprim).card_rootsOfUnity
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun x =>
        (mem_rootsOfUnity n x).symm)).trans h
    rw [Nat.card_congr e, hc]; simp
  · have h1 : χ (g : F) ^ k ≠ 1 := fun h => hnk ((hpow k).1 h)
    have : IsEmpty {x : F // x ≠ 0 ∧ x ^ n = ((g ^ k : Fˣ) : F)} := by
      refine ⟨fun x => ?_⟩
      apply h1
      have h := congrArg χ x.2.2
      have h2 : (χ x.1) ^ n = 1 := by
        obtain ⟨v, hv⟩ : ∃ v : Fˣ, (v : F) = x.1 := ⟨Units.mk0 x.1 x.2.1, rfl⟩
        rw [← hv, ← MulChar.pow_apply_coe, ← hχ, pow_orderOf_eq_one]; simp
      rw [map_pow, h2] at h
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← h]
    rw [Nat.card_of_isEmpty, Nat.cast_zero, geom_sum_eq h1, ← pow_mul, mul_comm k n, pow_mul,
      (hpow n).2 dvd_rfl]
    simp

lemma card_Ecu (h4 : 4 ∣ Fintype.card F - 1) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = Fintype.card F ∧
      (Nat.card (Ecu F) : ℤ) = Fintype.card F - 7 + 2 * a := by
  classical
  have hI : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
    intro l h0 h1
    interval_cases l <;> decide
  obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_mulChar_orderOf F h4 hI
  have hinj : Function.Injective GaussianInt.toComplex := by
    intro x y h
    have := GaussianInt.toComplex_eq_zero (x := x - y)
    rw [map_sub, h, sub_self] at this
    exact sub_eq_zero.1 (this.1 rfl)
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = χ₀.ringHomComp GaussianInt.toComplex := ⟨_, rfl⟩
  have hpowc : ∀ m, χ ^ m = (χ₀ ^ m).ringHomComp GaussianInt.toComplex := by
    intro m; rw [hχdef, MulChar.ringHomComp_pow]
  have hone : ∀ m, χ ^ m = 1 ↔ 4 ∣ m := by
    intro m
    rw [← hχ₀, orderOf_dvd_iff_pow_eq_one, hpowc, MulChar.ringHomComp_eq_one_iff hinj]
  have hχ : orderOf χ = 4 := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one ((hone 4).2 dvd_rfl)
    · exact (hone _).1 (pow_orderOf_eq_one χ)
  have hρ : orderOf (χ ^ 2) = 2 := by
    rw [orderOf_pow, hχ]; norm_num
  have h2 : 2 ∣ Fintype.card F - 1 := dvd_trans (by norm_num) h4
  have n1 : χ ≠ 1 := by intro h; have := (hone 1).1 (by simpa using h); omega
  have n2 : χ ^ 2 ≠ 1 := by intro h; have := (hone 2).1 h; omega
  have n3 : χ ^ 3 ≠ 1 := by intro h; have := (hone 3).1 h; omega
  have p4 : χ ^ 4 = 1 := (hone 4).2 dvd_rfl
  have i2 : (χ ^ 2)⁻¹ = χ ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact p4
  have i1 : χ⁻¹ = χ ^ 3 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact p4
  -- the Jacobi sum
  obtain ⟨z, hz⟩ : ∃ z : GaussianInt, GaussianInt.toComplex z = jacobiSum χ (χ ^ 2) :=
    ⟨jacobiSum χ₀ (χ₀ ^ 2), by rw [hpowc 2, hχdef, jacobiSum_ringHomComp]⟩
  have hstar : jacobiSum (χ ^ 3) (χ ^ 2) = (starRingEnd ℂ) (jacobiSum χ (χ ^ 2)) := by
    rw [← i1]
    nth_rewrite 1 [← i2]
    rw [← MulChar.star_eq_inv, ← MulChar.star_eq_inv]
    simp only [jacobiSum, MulChar.star_apply, map_sum, map_mul]
    rfl
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  have hnorm := jacobiSum_mul_jacobiSum_inv hchar n1 n2 (by rw [← pow_succ']; exact n3)
  rw [i1, i2, hstar, ← hz, ← GaussianInt.toComplex_star, ← map_mul, ← Zsqrtd.norm_eq_mul_conj]
    at hnorm
  refine ⟨z.re, z.im, ?_, ?_⟩
  · have : (Zsqrtd.norm z : ℂ) = ((Fintype.card F : ℤ) : ℂ) := by simpa using hnorm
    have := Int.cast_injective this
    rw [← this, Zsqrtd.norm]; ring
  · have e : Ecu F ≃ Σ a : F, {x : F // x ≠ 0 ∧ x ^ 4 = a} × {y : F // y ≠ 0 ∧ y ^ 2 = 1 - a} :=
      { toFun := fun w => ⟨w.1.1 ^ 4, ⟨w.1.1, w.2.1, rfl⟩, ⟨w.1.2, w.2.2.1, by
          linear_combination w.2.2.2⟩⟩
        invFun := fun w => ⟨(w.2.1.1, w.2.2.1), w.2.1.2.1, w.2.2.2.1, by
          rw [w.2.1.2.2, w.2.2.2.2]; ring⟩
        left_inv := by intro w; rfl
        right_inv := by rintro ⟨a, ⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩; rfl }
    have key : (Nat.card (Ecu F) : ℂ) = ((Fintype.card F - 7 + 2 * z.re : ℤ) : ℂ) := by
      rw [Nat.card_congr e, Nat.card_sigma]
      push_cast
      simp only [Nat.card_prod, Nat.cast_mul, card_roots (by norm_num) hχ h4,
        card_roots (by norm_num) hρ h2]
      have hJ : ∑ a : F, (∑ j ∈ Finset.range 4, (χ ^ j) a) *
          (∑ j ∈ Finset.range 2, ((χ ^ 2) ^ j) (1 - a)) =
          jacobiSum (1 : MulChar F ℂ) 1 + jacobiSum 1 (χ ^ 2) + (jacobiSum χ 1 + jacobiSum χ (χ ^ 2)) +
          (jacobiSum (χ ^ 2) 1 + jacobiSum (χ ^ 2) (χ ^ 2)) +
          (jacobiSum (χ ^ 3) 1 + jacobiSum (χ ^ 3) (χ ^ 2)) := by
        simp only [jacobiSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      have hm : (χ ^ 2) (-1) = 1 := by
        have : (χ ^ 2) (-1 : F) = χ (((-1 : Fˣ)) : F) ^ 2 := by
          rw [← MulChar.pow_apply_coe]; simp
        rw [this, ← map_pow]; simp
      have j22 : jacobiSum (χ ^ 2) (χ ^ 2) = -1 := by
        have := jacobiSum_nontrivial_inv n2
        rwa [i2, hm] at this
      rw [hJ, jacobiSum_one_one (F := F) (R := ℂ), jacobiSum_comm χ 1, jacobiSum_comm (χ ^ 2) 1,
        jacobiSum_comm (χ ^ 3) 1, jacobiSum_one_nontrivial n1, jacobiSum_one_nontrivial n2,
        jacobiSum_one_nontrivial n3, j22, hstar, ← hz]
      have : GaussianInt.toComplex z + (starRingEnd ℂ) (GaussianInt.toComplex z) = 2 * (z.re : ℂ) := by
        have h : (GaussianInt.toComplex z).re = (z.re : ℝ) := by
          rw [GaussianInt.toComplex_def]; simp
        rw [Complex.add_conj, h]; push_cast; rfl
      linear_combination this
    exact_mod_cast key

end Count
section Analysis
open Polynomial Filter Topology

/-- The number of elements of `GL_2`, as a polynomial. -/
noncomputable def polG : ℝ[X] := (X ^ 2 - 1) * (X ^ 2 - X)
noncomputable def polW : ℝ[X] := (X ^ 2 - 1) * (X ^ 2 - X) ^ 4

lemma polW_eval (x : ℝ) : polW.eval x = (x ^ 2 - 1) * (x ^ 2 - x) ^ 4 := by simp [polW]
lemma polW_pos {x : ℝ} (hx : 1 < x) : 0 < polW.eval x := by
  rw [polW_eval]
  have h1 : 0 < x ^ 2 - 1 := by nlinarith
  have h2 : 0 < x ^ 2 - x := by nlinarith
  positivity

lemma polW_ne : polW ≠ 0 := by
  intro h
  have := polW_pos (x := 2) (by norm_num)
  rw [h] at this; simp at this

lemma eventually_const (Q : ℝ[X]) (A : Set ℕ)
    (hA : ∀ p ∈ A, ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧
      Q.eval (p : ℝ) = (polG.eval (p : ℝ)) ^ 4 + polW.eval (p : ℝ) * (p - 7 + 2 * a)) :
    ∃ (M : ℕ) (C : ℤ), ∀ p ∈ A, M ≤ p → ∃ b : ℤ, C ^ 2 + b ^ 2 = (p : ℤ) := by
  by_cases hinf : ∀ M : ℕ, ∃ p ∈ A, M ≤ p
  swap
  · push Not at hinf
    obtain ⟨M, hM⟩ := hinf
    exact ⟨M, 0, fun p hp h => absurd (hM p hp) (not_lt.2 h)⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ[X], R = Q - polG ^ 4 - polW * (X - 7) := ⟨_, rfl⟩
  have hA' : ∀ p ∈ A, 2 ≤ p → ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧
      R.eval (p : ℝ) / polW.eval (p : ℝ) = 2 * a := by
    intro p hp h2
    obtain ⟨a, b, hab, h⟩ := hA p hp
    refine ⟨a, b, hab, ?_⟩
    have : (1 : ℝ) < p := by exact_mod_cast h2
    rw [div_eq_iff (polW_pos this).ne', hR]
    simp [h]; ring
  by_cases hdeg : polW.degree < R.degree
  · exfalso
    have hR0 : R ≠ 0 := by rintro rfl; simp at hdeg
    have hd : (X * polW ^ 2).degree < (R ^ 2).degree := by
      rw [degree_eq_natDegree polW_ne, degree_eq_natDegree hR0] at hdeg
      have hdeg : polW.natDegree < R.natDegree := by exact_mod_cast hdeg
      have h1 : X * polW ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero _ polW_ne)
      rw [degree_eq_natDegree h1, degree_eq_natDegree (pow_ne_zero _ hR0),
        natDegree_mul X_ne_zero (pow_ne_zero _ polW_ne), natDegree_pow, natDegree_pow, natDegree_X]
      exact_mod_cast (by omega)
    have ht := (abs_div_tendsto_atTop_atTop_of_degree_gt (R ^ 2) (X * polW ^ 2) hd
      (mul_ne_zero X_ne_zero (pow_ne_zero _ polW_ne))).comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_gt_atTop 4)
    obtain ⟨p, hp, hpM⟩ := hinf (max M 2)
    have h1 := hM p (le_trans (le_max_left _ _) hpM)
    have h2 : 2 ≤ p := le_trans (le_max_right _ _) hpM
    obtain ⟨a, b, hab, h⟩ := hA' p hp h2
    have hp0 : (0 : ℝ) < p := by positivity
    have e : (R ^ 2).eval (p : ℝ) / (X * polW ^ 2).eval (p : ℝ) = (2 * a) ^ 2 / p := by
      rw [← h]; simp only [eval_mul, eval_pow, eval_X]; rw [div_pow, div_div, mul_comm (p : ℝ)]
    simp only [Function.comp] at h1
    rw [e, abs_of_nonneg (by positivity), lt_div_iff₀ hp0] at h1
    have hab' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = p := by exact_mod_cast hab
    nlinarith [sq_nonneg (b : ℝ)]
  · have hlim : ∃ L : ℝ, Tendsto (fun x => R.eval x / polW.eval x) atTop (𝓝 L) := by
      rcases lt_or_eq_of_le (not_lt.1 hdeg) with h | h
      · exact ⟨0, div_tendsto_atTop_zero_of_degree_lt _ _ h⟩
      · exact ⟨_, div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ _ h⟩
    obtain ⟨L, hL⟩ := hlim
    have ht := hL.comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (1 / 2) (by norm_num))
    obtain ⟨p₀, hp₀, hpM₀⟩ := hinf (max M 2)
    obtain ⟨C, b₀, -, h₀⟩ := hA' p₀ hp₀ (le_trans (le_max_right _ _) hpM₀)
    refine ⟨max M 2, C, fun p hp hpM => ?_⟩
    obtain ⟨a, b, hab, h⟩ := hA' p hp (le_trans (le_max_right _ _) hpM)
    have d₀ := hM p₀ (le_trans (le_max_left _ _) hpM₀)
    have d := hM p (le_trans (le_max_left _ _) hpM)
    simp only [Function.comp, h, h₀, Real.dist_eq, abs_lt] at d d₀
    have h1 : (a : ℝ) < C + 1 := by linarith [d.1, d.2, d₀.1, d₀.2]
    have h2 : (C : ℝ) < a + 1 := by linarith [d.1, d.2, d₀.1, d₀.2]
    have h1 : a < C + 1 := by exact_mod_cast h1
    have h2 : C < a + 1 := by exact_mod_cast h2
    obtain rfl : a = C := by omega
    exact ⟨b, hab⟩

lemma sparse (m : ℕ) (hm : 0 < m) (M : ℕ) (C : ℤ)
    (h : ∀ p : ℕ, p.Prime → p % m = 1 % m → M ≤ p → ∃ b : ℤ, C ^ 2 + b ^ 2 = (p : ℤ)) :
    False := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
    (q := m) (a := 1) isUnit_one ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n => (if Nat.Prime n then
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod m) n else 0) / (n : ℝ) := ⟨_, rfl⟩
  rw [← hf]
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n; rw [hf]; dsimp only
    split_ifs
    · refine div_nonneg (Set.indicator_nonneg (fun _ _ => ?_) _) (Nat.cast_nonneg _)
      exact ArithmeticFunction.vonMangoldt_nonneg
    · simp
  have hfle : ∀ n, f n ≤ Real.log n / n := by
    intro n; rw [hf]; dsimp only
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    split_ifs
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_le_log
      · exact hlog
    · rw [zero_div]; positivity
  have hfs : ∀ n, f n ≠ 0 → n.Prime ∧ n % m = 1 % m := by
    intro n hn
    rw [hf] at hn; dsimp only at hn
    split_ifs at hn with hp
    · refine ⟨hp, ?_⟩
      by_contra hne
      apply hn
      rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem, zero_div]
      intro hmem
      apply hne
      have : ((n : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hmem
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
    · simp at hn
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, φ = fun b => C.natAbs ^ 2 + b ^ 2 := ⟨_, rfl⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    rw [hφ] at hxy
    have : x ^ 2 = y ^ 2 := by simpa using hxy
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) this
  obtain ⟨f', hf'⟩ : ∃ f' : ℕ → ℝ, f' = fun n => if M ≤ n then f n else 0 := ⟨_, rfl⟩
  have hcof : f =ᶠ[cofinite] f' := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [hf']; simp [hn]
  rw [summable_congr_cofinite hcof, ← hinj.summable_iff]
  · refine Summable.of_norm_bounded_eventually_nat (g := fun b : ℕ => 4 * (b : ℝ) ^ (-(3 / 2) : ℝ))
      ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 4) ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : ‖(f' ∘ φ) b‖ ≤ Real.log (φ b) / (φ b) := by
      rw [hf']; simp only [Function.comp]
      split_ifs
      · rw [Real.norm_of_nonneg (hf0 _)]; exact hfle _
      · rw [norm_zero]; exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    refine h1.trans ?_
    have hφb : (b : ℝ) ^ 2 ≤ (φ b : ℝ) := by
      rw [hφ]; push_cast; nlinarith [sq_nonneg ((C.natAbs : ℕ) : ℝ)]
    have hpos : (0 : ℝ) < φ b := lt_of_lt_of_le (by positivity) hφb
    have h2 := Real.log_le_rpow_div hpos.le (ε := 1 / 4) (by norm_num)
    calc Real.log (φ b) / (φ b) ≤ ((φ b : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) / (φ b) := by gcongr
      _ = 4 * (φ b : ℝ) ^ (-(3 / 4) : ℝ) := by
        rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one]; ring
      _ ≤ 4 * ((b : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
        gcongr 4 * ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hφb (by norm_num)
      _ = 4 * (b : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  · intro n hn
    rw [hf']; dsimp only
    split_ifs with hM
    · by_contra h0
      obtain ⟨hp, hmod⟩ := hfs n h0
      obtain ⟨b, hb⟩ := h n hp hmod hM
      apply hn
      refine ⟨b.natAbs, ?_⟩
      rw [hφ]; zify; simpa using hb
    · rfl

end Analysis
section Final
open Polynomial OMA.S_mo_417741_c2

lemma fg_Gam : Group.FG Gam := by
  have : Function.Surjective (PresentedGroup.mk rels) := QuotientGroup.mk'_surjective _
  exact Group.fg_of_surjective this

lemma count (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (h4 : p % 4 = 1) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧
      (homCount Gam 2 p 1 : ℝ) =
        (polG.eval (p : ℝ)) ^ 4 + polW.eval (p : ℝ) * (p - 7 + 2 * a) := by
  have := Fintype.ofFinite (GaloisField p 1)
  have hq : Nat.card (GaloisField p 1) = p := by rw [GaloisField.card p 1 one_ne_zero, pow_one]
  have hq' : Fintype.card (GaloisField p 1) = p := by rw [← Nat.card_eq_fintype_card, hq]
  have hne : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : GaloisField p 1) ≠ 0 := by
    intro m h0 hm h
    rw [CharP.cast_eq_zero_iff (GaloisField p 1) p] at h
    exact absurd (Nat.le_of_dvd h0 h) (not_le.2 hm)
  have h2 : (2 : GaloisField p 1) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3' : (3 : GaloisField p 1) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by omega)
  obtain ⟨a, b, hab, hE⟩ := card_Ecu (F := GaloisField p 1) (by rw [hq']; omega)
  rw [hq'] at hab hE
  refine ⟨a, b, hab, ?_⟩
  have hX := card_X_GL h2 h3'
  have hG : (Nat.card (GL (Fin 2) (GaloisField p 1)) : ℝ) = polG.eval (p : ℝ) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, hq']
    have e1 : p ^ (((0 : Fin 2) : ℕ)) ≤ p ^ 2 := Nat.pow_le_pow_right (by omega) (by simp)
    have e2 : p ^ (((1 : Fin 2) : ℕ)) ≤ p ^ 2 := Nat.pow_le_pow_right (by omega) (by simp)
    rw [Nat.cast_mul, Nat.cast_sub e1, Nat.cast_sub e2]
    simp [polG]
  have hE' : (Nat.card (Ecu (GaloisField p 1)) : ℝ) = p - 7 + 2 * a := by
    have : ((Nat.card (Ecu (GaloisField p 1)) : ℤ) : ℝ) = (((p : ℤ) - 7 + 2 * a : ℤ) : ℝ) := by
      rw [hE]
    push_cast at this; exact this
  rw [hq] at hX
  have hX' := congrArg (Nat.cast : ℕ → ℝ) hX
  have hp1 : 1 ≤ p := by omega
  push_cast [Nat.cast_sub hp1] at hX'
  rw [hG, hE'] at hX'
  have hpR : (3 : ℝ) < p := by exact_mod_cast h3
  have hpos : ((p : ℝ) - 1) * p ≠ 0 := by
    apply mul_ne_zero <;> linarith
  rw [homCount, card_hom]
  push_cast
  rw [hG]
  congr 1
  apply mul_right_cancel₀ hpos
  rw [hX', polW_eval]
  simp [polG]; ring

end Final

end OMA.P_mo_417741_c2

open OMA.P_mo_417741_c2 OMA.S_mo_417741_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417741_c2.main) := by
  intro H
  obtain ⟨S, N, P, hN, h⟩ := H Gam fg_Gam 2 (by norm_num)
  obtain ⟨M, C, hMC⟩ := eventually_const ((P (1 % N)).map (algebraMap ℚ ℝ))
    {p | p.Prime ∧ p ∉ S ∧ 3 < p ∧ p % (4 * N) = 1 % (4 * N)} (by
      rintro p ⟨hp, hpS, h3, hmod⟩
      have : Fact p.Prime := ⟨hp⟩
      have h4 : p % 4 = 1 := by
        have := congrArg (· % 4) hmod
        simpa [Nat.mod_mul_right_mod] using this
      have hN' : p % N = 1 % N := by
        have := congrArg (· % N) hmod
        simpa [Nat.mod_mul_left_mod] using this
      obtain ⟨a, b, hab, hc⟩ := count p h3 h4
      refine ⟨a, b, hab, ?_⟩
      rw [← hc]
      have h1 := h p 1 hpS one_pos
      rw [pow_one, hN'] at h1
      have h2 := congrArg (algebraMap ℚ ℝ) h1
      rw [Polynomial.eval_map_algebraMap]
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h2
      simpa using h2.symm)
  refine sparse (4 * N) (by omega) (max M (S.sup id + 4)) C fun p hp hmod hM => ?_
  refine hMC p ⟨hp, ?_, ?_, hmod⟩ (le_trans (le_max_left _ _) hM)
  · intro hpS
    have h1 : p ≤ S.sup id := Finset.le_sup (f := id) hpS
    have h2 := le_trans (le_max_right _ _) hM
    omega
  · have h2 := le_trans (le_max_right _ _) hM
    omega
