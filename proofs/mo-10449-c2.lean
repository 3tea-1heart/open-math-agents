import OMAStatements.S_mo_10449_c2

namespace OMA.P_mo_10449_c2

universe u

/-- An algebraically closed field is totally integrally closed. -/
lemma lift_field {k C D : Type u} [Field k] [IsAlgClosed k] [CommRing C] [CommRing D]
    (i : C →+* D) (hi : Function.Injective i) (hint : i.IsIntegral) (f : C →+* k) :
    ∃ g : D →+* k, g.comp i = f := by
  let := i.toAlgebra
  have : Algebra.IsIntegral C D := ⟨hint⟩
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := D)
    (RingHom.ker f) (⊥ : Ideal D) (by
      intro x hx
      have h0 : i x = 0 := by simpa [i.algebraMap_toAlgebra] using (show algebraMap C D x = 0 by simpa using hx)
      have : x = 0 := hi (by simpa using h0)
      simp [this])
  -- `k` as an algebra over `C ⧸ ker f`
  let P := RingHom.ker f
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let fb : C ⧸ P →+* k := RingHom.kerLift f
  let : Algebra (C ⧸ P) k := fb.toAlgebra
  have hfb : Function.Injective fb := RingHom.kerLift_injective f
  have : FaithfulSMul (C ⧸ P) k := (faithfulSMul_iff_algebraMap_injective _ _).2 hfb
  have : IsDomain (C ⧸ P) := Ideal.Quotient.isDomain P
  have : IsDomain (D ⧸ Q) := Ideal.Quotient.isDomain Q
  have : Module.IsTorsionFree (C ⧸ P) k := inferInstance
  have hCD : Function.Injective (algebraMap (C ⧸ P) (D ⧸ Q)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk Q (algebraMap C D c) = 0 := hx
    have h2 : c ∈ Ideal.comap (algebraMap C D) Q := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).1 h1
    rw [hQP] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  have : FaithfulSMul (C ⧸ P) (D ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hCD
  have : Module.IsTorsionFree (C ⧸ P) (D ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have : Algebra.IsIntegral (C ⧸ P) (D ⧸ Q) := inferInstance
  let g : D ⧸ Q →ₐ[C ⧸ P] k := IsAlgClosed.lift
  refine ⟨(g : D ⧸ Q →+* k).comp (Ideal.Quotient.mk Q), ?_⟩
  ext x
  have h := g.commutes (Ideal.Quotient.mk P x)
  exact h

abbrev F : Type u := AlgebraicClosure (ULift.{u} (ZMod 2))

lemma two_F : (1 : F.{u}) + 1 = 0 := by
  have h : (1 : ULift.{u} (ZMod 2)) + 1 = 0 := by
    apply ULift.down_injective
    change (1 : ZMod 2) + 1 = 0
    decide
  have := congrArg (algebraMap (ULift.{u} (ZMod 2)) F.{u}) h
  simpa using this

/-- Pairs of sequences. -/
abbrev K : Type u := (ℕ → F.{u}) × (ℕ → F.{u})

/-- Pairs of sequences that agree for all but finitely many indices. -/
def L : Subring K.{u} where
  carrier := {x | ∀ᶠ n in Filter.atTop, x.1 n = x.2 n}
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with n h1
    simp [h1]

lemma mem_L (x : K.{u}) : x ∈ L ↔ ∀ᶠ n in Filter.atTop, x.1 n = x.2 n := Iff.rfl

lemma closed_K : OMA.S_mo_10449_c2.IsTotallyIntegrallyClosed K.{u} := by
  intro C D _ _ i hi hint f
  have h1 : ∀ n : ℕ, ∃ g : D →+* F.{u}, g.comp i =
      ((Pi.evalRingHom (fun _ : ℕ => F.{u}) n).comp (RingHom.fst _ _)).comp f :=
    fun n => lift_field i hi hint _
  have h2 : ∀ n : ℕ, ∃ g : D →+* F.{u}, g.comp i =
      ((Pi.evalRingHom (fun _ : ℕ => F.{u}) n).comp (RingHom.snd _ _)).comp f :=
    fun n => lift_field i hi hint _
  choose g1 hg1 using h1
  choose g2 hg2 using h2
  refine ⟨(RingHom.pi g1).prod (RingHom.pi g2), ?_⟩
  ext x n
  · exact congrArg (fun h : C →+* F.{u} => h x) (hg1 n)
  · exact congrArg (fun h : C →+* F.{u} => h x) (hg2 n)

noncomputable instance algLK : Algebra L.{u} K.{u} := L.{u}.subtype.toAlgebra

noncomputable instance modLK : Module L.{u} K.{u} := algLK.toModule

noncomputable instance smulLK : SMul L.{u} K.{u} := algLK.toSMul

lemma smul_eq (x : L.{u}) (y : K.{u}) : x • y = (x : K.{u}) * y := rfl

lemma reduced_L : IsReduced L.{u} := isReduced_of_injective L.{u}.subtype Subtype.val_injective

lemma finite_K : Module.Finite L.{u} K.{u} := by
  refine ⟨Submodule.fg_def.2 ⟨({((1, 0) : K.{u}), ((0, 1) : K.{u})} : Set K.{u}), by simp, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have ha : ((a, a) : K.{u}) ∈ L := by simp [mem_L]
  have hb : ((b, b) : K.{u}) ∈ L := by simp [mem_L]
  have : ((a, b) : K.{u}) = (⟨_, ha⟩ : L.{u}) • ((1, 0) : K.{u})
      + (⟨_, hb⟩ : L.{u}) • ((0, 1) : K.{u}) := by
    rw [smul_eq, smul_eq]
    ext n <;> simp
  rw [this]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;> simp

lemma single_mem (x : K.{u}) (n : ℕ) :
    x * (Pi.single n 1, Pi.single n 1) ∈ L.{u} := by
  rw [mem_L]
  filter_upwards [Filter.eventually_gt_atTop n] with m hm
  simp [hm.ne']

lemma tight_K (I : Ideal K.{u}) (hI : I ≠ ⊥) : I.comap (algebraMap L.{u} K.{u}) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  intro h
  apply hx0
  have key : ∀ n, x * (Pi.single n 1, Pi.single n 1) = 0 := by
    intro n
    have hm : (⟨_, single_mem x n⟩ : L.{u}) ∈ I.comap (algebraMap L.{u} K.{u}) :=
      I.mul_mem_right _ hx
    rw [h] at hm
    exact congrArg Subtype.val ((Submodule.mem_bot _).1 hm)
  ext n
  · simpa using congrFun (congrArg Prod.fst (key n)) n
  · simpa using congrFun (congrArg Prod.snd (key n)) n

lemma tic : OMA.S_mo_10449_c2.IsTotalIntegralClosure L.{u} K.{u} where
  injective := Subtype.val_injective
  integral := have := finite_K.{u}; inferInstance
  tight := tight_K
  closed := closed_K

lemma not_surj : ¬ Function.Surjective (algebraMap L.{u} K.{u}) := by
  intro h
  obtain ⟨y, hy⟩ := h (1, 0)
  have := y.2
  have hy' : (y : K.{u}) = (1, 0) := hy
  rw [hy', mem_L] at this
  obtain ⟨n, hn⟩ := this.exists
  simp at hn

lemma two_L : (1 : L.{u}) + 1 = 0 := by
  apply Subtype.val_injective
  change (1 : K.{u}) + 1 = 0
  ext n
  · exact two_F
  · exact two_F

end OMA.P_mo_10449_c2

open OMA.P_mo_10449_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_10449_c2.main := by
  have := reduced_L
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hr := h L K tic finite_K not_surj
    have hs : IsSumSq (1 : L) := by simp
    have hn : IsSumSq (-1 : L) := by rwa [← eq_neg_of_add_eq_zero_left two_L]
    exact one_ne_zero (hr.eq_zero_of_isSumSq_of_neg_isSumSq hs hn)
  · have := h L K tic finite_K not_surj
    have h2 : ((2 : ℕ) : L) = 0 := by
      have h3 := two_L
      rw [one_add_one_eq_two] at h3
      exact_mod_cast h3
    exact two_ne_zero (Nat.cast_eq_zero.1 h2)
