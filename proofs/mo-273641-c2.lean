import OMAStatements.S_mo_273641_c2
import Mathlib

open scoped lp ENNReal

namespace OMA.P_mo_273641_c2

open OMA.S_mo_273641_c2

universe u

theorem bd {B : Type u} [CStarAlgebra B] (x y : B) (h : IsPair x y) : ‖x‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  have hx := h.1.star_eq
  have hy := h.2.star_eq
  have h0 : star (x*y-y*x) = -(x*y-y*x) := by simp [hx, hy]
  have h1 : star x * x ≤ 1 := by
    have e : (1:B) - star x * x = star y * y + star (x*y-y*x) * (x*y-y*x) := by
      rw [h0, hx, hy]; have := h.3
      have e1 : (1:B) = x^2+y^2-(x*y-y*x)^2 := by rw [this]; abel
      rw [e1]; noncomm_ring
    rw [← sub_nonneg, e]
    exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
  have h2 := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg x) h1
  rw [CStarRing.norm_star_mul_self] at h2
  have h3 : ‖(1:B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with h | h
    · rw [Subsingleton.elim (1:B) 0]; simp
    · simp
  nlinarith [norm_nonneg x]

theorem pair_symm {B : Type u} [CStarAlgebra B] {x y : B} (h : IsPair x y) : IsPair y x := by
  refine ⟨h.2, h.1, ?_⟩
  have := h.3
  rw [add_comm, this]; congr 1; noncomm_ring

/-- evaluation of noncommutative polynomials -/
noncomputable def ev {B : Type u} [CStarAlgebra B] (x y : B) : FreeAlgebra ℂ Bool →ₐ[ℂ] B :=
  FreeAlgebra.lift ℂ (fun b => cond b x y)

theorem ev_prod {B C : Type u} [CStarAlgebra B] [CStarAlgebra C] (x y : B) (x' y' : C)
    (a : FreeAlgebra ℂ Bool) : ev (x, x') (y, y') a = (ev x y a, ev x' y' a) := by
  have : ev (x, x') (y, y') = (ev x y).prod (ev x' y') := by
    apply FreeAlgebra.hom_ext
    funext b
    cases b <;> simp [ev]
  rw [this]; rfl

theorem mem_ev {B : Type u} [CStarAlgebra B] {x y : B} (hx : IsSelfAdjoint x)
    (hy : IsSelfAdjoint y) {b : B} (hb : b ∈ StarAlgebra.adjoin ℂ {x, y}) :
    ∃ a, ev x y a = b := by
  have h1 : b ∈ (StarAlgebra.adjoin ℂ {x, y}).toSubalgebra := hb
  rw [StarAlgebra.adjoin_toSubalgebra] at h1
  have h2 : ({x, y} ∪ star {x, y} : Set B) = {x, y} := by
    ext z
    simp only [Set.mem_union, Set.mem_star, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← star_inj (x := star z), ← star_inj (x := star z) (y := y), star_star,
      hx.star_eq, hy.star_eq, or_self]
  rw [h2] at h1
  have h3 : Algebra.adjoin ℂ {x, y} ≤ (ev x y).range := by
    apply Algebra.adjoin_le
    rintro z (rfl | rfl)
    · exact ⟨FreeAlgebra.ι ℂ true, by simp [ev]⟩
    · exact ⟨FreeAlgebra.ι ℂ false, by simp [ev]⟩
  exact h3 h1

theorem uniq {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {x y : A}
    (ht : (StarAlgebra.adjoin ℂ {x, y}).topologicalClosure = ⊤) (φ ψ : A →⋆ₐ[ℂ] B)
    (h1 : φ x = ψ x) (h2 : φ y = ψ y) : φ = ψ := by
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 (fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ a)
  have hd : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 (fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le ψ a)
  have h : StarAlgebra.adjoin ℂ {x, y} ≤ StarAlgHom.equalizer φ ψ := by
    apply StarAlgebra.adjoin_le
    rintro z (rfl | rfl)
    · exact h1
    · exact h2
  have h3 := StarSubalgebra.topologicalClosure_minimal h (isClosed_eq hc hd)
  rw [ht] at h3
  ext a
  exact h3 (show a ∈ (⊤ : StarSubalgebra ℂ A) from trivial)

/-- A dominating pair maps onto a dominated one. -/
theorem lift_exists {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {x y : A} {x' y' : B}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hx' : IsSelfAdjoint x') (hy' : IsSelfAdjoint y')
    (ht : (StarAlgebra.adjoin ℂ {x, y}).topologicalClosure = ⊤)
    (hle : ∀ a, ‖ev x' y' a‖ ≤ ‖ev x y a‖) : ∃ φ : A →⋆ₐ[ℂ] B, φ x = x' ∧ φ y = y' := by
  let S := (StarAlgebra.adjoin ℂ {((x, x') : A × B), (y, y')}).topologicalClosure
  have hcl : IsClosed (S : Set (A × B)) := StarSubalgebra.isClosed_topologicalClosure _
  have hS : ∀ p ∈ S, ‖p.2‖ ≤ ‖p.1‖ := by
    intro p hp
    have : (S : Set (A × B)) ⊆ {p | ‖p.2‖ ≤ ‖p.1‖} := by
      refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
      intro q hq
      obtain ⟨a, rfl⟩ := mem_ev (B := A × B) (x := (x, x')) (y := (y, y'))
        (Prod.ext hx hx') (Prod.ext hy hy') hq
      simpa [ev_prod] using hle a
    exact this hp
  have mx : ((x, x') : A × B) ∈ S :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have my : ((y, y') : A × B) ∈ S :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  let f : S →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A B).comp S.subtype
  have hf : Isometry f := by
    apply AddMonoidHomClass.isometry_of_norm f
    intro p
    have := hS p.1 p.2
    show ‖p.1.1‖ = max ‖p.1.1‖ ‖p.1.2‖
    exact (max_eq_left this).symm
  have hr : f.range = ⊤ := by
    rw [eq_top_iff, ← ht]
    apply StarSubalgebra.topologicalClosure_minimal
    · apply StarAlgebra.adjoin_le
      rintro z (rfl | rfl)
      · exact ⟨⟨_, mx⟩, rfl⟩
      · exact ⟨⟨_, my⟩, rfl⟩
    · have : IsClosed (Set.range f) := hf.isClosedEmbedding.isClosed_range
      exact this
  have hs : Function.Surjective f := fun a => by
    have : a ∈ f.range := by rw [hr]; trivial
    exact this
  let e : S ≃⋆ₐ[ℂ] A := StarAlgEquiv.ofBijective f ⟨hf.injective, hs⟩
  refine ⟨((StarAlgHom.snd ℂ A B).comp S.subtype).comp (e.symm : A →⋆ₐ[ℂ] S), ?_, ?_⟩
  · have : e.symm x = ⟨_, mx⟩ := by rw [StarAlgEquiv.symm_apply_eq]; rfl
    show (e.symm x).1.2 = x'
    rw [this]
  · have : e.symm y = ⟨_, my⟩ := by rw [StarAlgEquiv.symm_apply_eq]; rfl
    show (e.symm y).1.2 = y'
    rw [this]

/-- The bounded product of unital C*-algebras. -/
noncomputable abbrev prodCStar {I : Type} (B : I → Type u) [∀ i, CStarAlgebra (B i)]
    [∀ i, Nontrivial (B i)] : CStarAlgebra (lp B ∞) where
  __ := (inferInstance : NonUnitalCStarAlgebra (lp B ∞))
  __ := (inferInstance : NormedRing (lp B ∞))
  __ := (inferInstance : NormedAlgebra ℂ (lp B ∞))

theorem ev_map {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (h : A →⋆ₐ[ℂ] B) (x y : A)
    (a : FreeAlgebra ℂ Bool) : ev (h x) (h y) a = h (ev x y a) := by
  have : ev (h x) (h y) = (h : A →ₐ[ℂ] B).comp (ev x y) := by
    apply FreeAlgebra.hom_ext
    funext b
    cases b <;> simp [ev]
  rw [this]; rfl

theorem ev_norm_le {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (h : A →⋆ₐ[ℂ] B) (x y : A)
    (a : FreeAlgebra ℂ Bool) : ‖ev (h x) (h y) a‖ ≤ ‖ev x y a‖ := by
  rw [ev_map]; exact NonUnitalStarAlgHom.norm_apply_le h _

theorem prod_exists {I : Type} (B : I → Type u) [∀ i, CStarAlgebra (B i)]
    [∀ i, Nontrivial (B i)] (x y : ∀ i, B i) (h : ∀ i, IsPair (x i) (y i)) :
    ∃ (P : Type u) (_ : CStarAlgebra P) (X Y : P), IsPair X Y ∧
      ∀ i, ∃ e : P →⋆ₐ[ℂ] B i, e X = x i ∧ e Y = y i := by
  let cP := prodCStar B
  have hX : Memℓp x ∞ := memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact bd _ _ (h i)⟩
  have hY : Memℓp y ∞ := memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact bd _ _ (pair_symm (h i))⟩
  let X : lp B ∞ := ⟨x, hX⟩
  let Y : lp B ∞ := ⟨y, hY⟩
  let e : ∀ i, lp B ∞ →⋆ₐ[ℂ] B i := fun i =>
    { toFun := fun f => f i
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  have hinj : ∀ f g : lp B ∞, (∀ i, e i f = e i g) → f = g := fun f g hfg =>
    lp.ext (funext hfg)
  have eX : ∀ i, e i X = x i := fun _ => rfl
  have eY : ∀ i, e i Y = y i := fun _ => rfl
  refine ⟨lp B ∞, cP, X, Y, ⟨?_, ?_, ?_⟩, fun i => ⟨e i, eX i, eY i⟩⟩
  · apply hinj; intro i; rw [map_star, eX]; exact (h i).1
  · apply hinj; intro i; rw [map_star, eY]; exact (h i).2
  · apply hinj; intro i
    simp only [map_add, map_sub, map_mul, map_pow, map_one, eX, eY]
    exact (h i).3

theorem gen_exists {P : Type u} [CStarAlgebra P] {X Y : P} (h : IsPair X Y) :
    ∃ (A : Type u) (_ : CStarAlgebra A) (x y : A), IsPair x y ∧
      (StarAlgebra.adjoin ℂ {x, y}).topologicalClosure = ⊤ ∧
      ∃ e : A →⋆ₐ[ℂ] P, e x = X ∧ e y = Y := by
  let S := (StarAlgebra.adjoin ℂ {X, Y}).topologicalClosure
  have hcl : IsClosed (S : Set P) := StarSubalgebra.isClosed_topologicalClosure _
  have mx : X ∈ S :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have my : Y ∈ S :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))
  refine ⟨S, inferInstance, ⟨X, mx⟩, ⟨Y, my⟩, ⟨Subtype.ext h.1, Subtype.ext h.2, Subtype.ext h.3⟩,
    ?_, S.subtype, rfl, rfl⟩
  set T := StarAlgebra.adjoin ℂ {(⟨X, mx⟩ : S), ⟨Y, my⟩}
  have hle : StarAlgebra.adjoin ℂ {X, Y} ≤ T.map S.subtype := by
    apply StarAlgebra.adjoin_le
    rintro z (rfl | rfl)
    · exact ⟨⟨_, mx⟩, StarAlgebra.subset_adjoin ℂ _ (by simp), rfl⟩
    · exact ⟨⟨_, my⟩, StarAlgebra.subset_adjoin ℂ _ (by simp), rfl⟩
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  show (⟨z, hz⟩ : S) ∈ closure (T : Set S)
  rw [closure_subtype]
  exact closure_mono hle hz

/-- The norm functions on noncommutative polynomials that come from pairs. -/
def Idx : Type := {p : FreeAlgebra ℂ Bool → ℝ // ∃ (B : Type u) (_ : CStarAlgebra B)
  (_ : Nontrivial B) (x y : B), IsPair x y ∧ ∀ a, p a = ‖ev x y a‖}

end OMA.P_mo_273641_c2

open OMA.S_mo_273641_c2 OMA.P_mo_273641_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_273641_c2.main := by
  choose B c n x y h hn using fun i : Idx => i.2
  obtain ⟨P, _, X, Y, hP, he⟩ := prod_exists B x y h
  obtain ⟨A, iA, X', Y', hA, ht, e, e1, e2⟩ := gen_exists hP
  refine ⟨A, iA, X', Y', hA, ht, ?_⟩
  intro C _ x' y' h'
  have key : ∃ φ : A →⋆ₐ[ℂ] C, φ X' = x' ∧ φ Y' = y' := by
    rcases subsingleton_or_nontrivial C with hC | hC
    · exact ⟨{ toFun := fun _ => 0
               map_one' := Subsingleton.elim _ _
               map_mul' := fun _ _ => Subsingleton.elim _ _
               map_zero' := rfl
               map_add' := fun _ _ => Subsingleton.elim _ _
               commutes' := fun _ => Subsingleton.elim _ _
               map_star' := fun _ => Subsingleton.elim _ _ },
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · let i : Idx := ⟨fun a => ‖ev x' y' a‖, C, _, hC, x', y', h', fun _ => rfl⟩
      obtain ⟨f, f1, f2⟩ := he i
      refine lift_exists hA.1 hA.2 h'.1 h'.2 ht (fun a => ?_)
      calc ‖ev x' y' a‖ = ‖ev (x i) (y i) a‖ := hn i a
        _ ≤ ‖ev X Y a‖ := by rw [← f1, ← f2]; exact ev_norm_le f X Y a
        _ ≤ ‖ev X' Y' a‖ := by rw [← e1, ← e2]; exact ev_norm_le e X' Y' a
  obtain ⟨φ, h1, h2⟩ := key
  exact ⟨φ, ⟨h1, h2⟩, fun ψ hψ => uniq ht ψ φ (hψ.1.trans h1.symm) (hψ.2.trans h2.symm)⟩
