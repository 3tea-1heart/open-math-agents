import OMAStatements.S_mo_101248_c2

open TensorProduct OMA.S_mo_101248_c2

namespace OMA.P_mo_101248_c2

universe u

section general
variable {K S B : Type u} [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [HopfAlgebra K B]

theorem act_one (H : SplitHopfAlgebroid K S B) (s : S) :
    act H (1 : WithConv (B →ₐ[K] K)).ofConv s = s := H.counit s

theorem act_mul (H : SplitHopfAlgebroid K S B) (α β : WithConv (B →ₐ[K] K)) (s : S) :
    act H (α * β).ofConv s = act H α.ofConv (act H β.ofConv s) := by
  let Φ : S ⊗[K] (B ⊗[K] B) →ₐ[K] S := Algebra.TensorProduct.lift (AlgHom.id K S)
    ((Algebra.ofId K S).comp (Algebra.TensorProduct.lift α.ofConv β.ofConv
      (fun _ _ => Commute.all _ _))) (fun _ _ => Commute.all _ _)
  have h1 : (Algebra.TensorProduct.rid K K S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K S) (α * β).ofConv) =
      Φ.comp (Algebra.TensorProduct.map (AlgHom.id K S) (Bialgebra.comulAlgHom K B)) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [Φ]
    · ext b
      simp only [Φ, AlgHom.convMul_def]
      simp [Algebra.smul_def, Algebra.ofId_apply]
      congr 1
      have h0 : (Algebra.TensorProduct.lmul' K).comp (Algebra.TensorProduct.map α.ofConv β.ofConv) =
          Algebra.TensorProduct.lift α.ofConv β.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext
        · ext u; simp
        · ext u; simp
      exact DFunLike.congr_fun h0 _
  have h2 : (act H α.ofConv).comp ((Algebra.TensorProduct.rid K K S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K S) β.ofConv)) =
      (Φ.comp (Algebra.TensorProduct.assoc K K K S B B).toAlgHom).comp
        (Algebra.TensorProduct.map H.etaR (AlgHom.id K B)) := by
    have h3 : (Φ.comp (Algebra.TensorProduct.assoc K K K S B B).toAlgHom).comp
        Algebra.TensorProduct.includeLeft = (Algebra.TensorProduct.rid K K S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K S) α.ofConv) := by
      apply Algebra.TensorProduct.ext
      · ext u; simp [Φ, Algebra.TensorProduct.one_def]
      · ext b; simp [Φ, Algebra.smul_def, Algebra.ofId_apply]
    apply Algebra.TensorProduct.ext
    · ext u
      have := DFunLike.congr_fun h3 (H.etaR u)
      simp at this
      simp [act, this]
    · ext b; simp [Φ, Algebra.smul_def, Algebra.ofId_apply, Algebra.TensorProduct.one_def]
  have e1 := DFunLike.congr_fun h1 (H.etaR s)
  have e2 := DFunLike.congr_fun h2 (H.etaR s)
  have e3 := congrArg Φ (H.coassoc s)
  exact e1.trans (e3.symm.trans e2.symm)

noncomputable def rho (H : SplitHopfAlgebroid K S B) : WithConv (B →ₐ[K] K) →* (S ≃ₐ[K] S) where
  toFun α := AlgEquiv.ofAlgHom (act H α.ofConv) (act H (α⁻¹).ofConv)
    (by ext s; simp [← act_mul, act_one]) (by ext s; simp [← act_mul, act_one])
  map_one' := by ext s; exact act_one H s
  map_mul' α β := by ext s; exact act_mul H α β s

theorem part1 (H : SplitHopfAlgebroid K S B) :
    ∃ ρ : WithConv (B →ₐ[K] K) →* (S ≃ₐ[K] S),
        (∀ (α : B →ₐ[K] K) (s : S), ρ (WithConv.toConv α) s = act H α s) ∧
        (∀ (x : S →ₐ[K] K) (α : B →ₐ[K] K) (s : S), x (ρ (WithConv.toConv α) s) =
          Algebra.TensorProduct.lift x α (fun _ _ => Commute.all _ _) (H.etaR s)) := by
  refine ⟨rho H, fun α s => rfl, fun x α s => ?_⟩
  have h : x.comp ((Algebra.TensorProduct.rid K K S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K S) α)) =
      Algebra.TensorProduct.lift x α (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp
    · ext b; simp
  exact DFunLike.congr_fun h (H.etaR s)

theorem map_extend {R R' : Type u} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    (f : R →ₐ[K] R') (J : Ideal S) (z : S ⊗[K] R) (hz : z ∈ extend (K := K) R J) :
    Algebra.TensorProduct.map (AlgHom.id K S) f z ∈ extend (K := K) R' J := by
  have : extend (K := K) R J ≤ (extend (K := K) R' J).comap
      (Algebra.TensorProduct.map (AlgHom.id K S) f) := by
    unfold extend
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, Ideal.mem_comap]
    simpa using Ideal.mem_map_of_mem (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] R') hs
  exact this hz

theorem part2 (H : SplitHopfAlgebroid K S B) (J : Ideal S) :
    FunctoriallyInvariant H J ↔ RightUnitCondition H J := by
  constructor
  · intro h s hs
    have := h B (AlgHom.id K B) (s ⊗ₜ 1)
      (Ideal.mem_map_of_mem (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] B) hs)
    simpa [actBase, ← Algebra.TensorProduct.one_def] using this
  · intro h R _ _ α z hz
    have : extend (K := K) R J ≤ (extend (K := K) R J).comap (actBase H R α) := by
      conv_lhs => unfold extend
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap, Ideal.mem_comap]
      simpa [actBase, ← Algebra.TensorProduct.one_def] using map_extend α J _ (h s hs)
    exact this hz

theorem right_imp_inv (H : SplitHopfAlgebroid K S B) (J : Ideal S)
    (h : RightUnitCondition H J) : Invariant H J := by
  intro α s hs
  have h1 := map_extend α J _ (h s hs)
  have h2 : extend (K := K) K J ≤ J.comap (Algebra.TensorProduct.rid K K S).toAlgHom := by
    unfold extend
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, Ideal.mem_comap]
    simpa using hs
  exact h2 h1

theorem extend_eq_ker (J : Ideal S) : extend (K := K) B J =
    RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K J) (AlgHom.id K B)) := by
  rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective K J)]
  have : RingHom.ker (Ideal.Quotient.mkₐ K J) = J := by
    ext x; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [this]
  rfl

theorem inv_imp_right (H : SplitHopfAlgebroid K S B) (J : Ideal S)
    (hd : ∀ z : (S ⧸ J) ⊗[K] B,
        (∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K (S ⧸ J)) α z = 0) → z = 0)
    (h : Invariant H J) : RightUnitCondition H J := by
  intro s hs
  rw [extend_eq_ker, RingHom.mem_ker]
  apply hd
  intro α
  apply (Algebra.TensorProduct.rid K K (S ⧸ J)).injective
  rw [map_zero]
  have e : (Algebra.TensorProduct.rid K K (S ⧸ J)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id K (S ⧸ J)) α).comp
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K J) (AlgHom.id K B))) =
      (Ideal.Quotient.mkₐ K J).comp ((Algebra.TensorProduct.rid K K S).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K S) α)) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp
    · ext b
      have h5 := (map_smul (Ideal.Quotient.mkₐ K J) (α b) 1).symm
      rw [map_one] at h5
      simp
      exact h5
  exact (DFunLike.congr_fun e (H.etaR s)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (h α s hs))

end general

section cofree
variable (K A B : Type u) [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [HopfAlgebra K B]

noncomputable def cofreeEta : A ⊗[K] B →ₐ[K] (A ⊗[K] B) ⊗[K] B :=
  (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.comulAlgHom K B))

theorem cofree_coassoc (z : A ⊗[K] B) : Algebra.TensorProduct.assoc K K K (A ⊗[K] B) B B
      (Algebra.TensorProduct.map (cofreeEta K A B) (AlgHom.id K B) (cofreeEta K A B z)) =
    Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) (Bialgebra.comulAlgHom K B)
      (cofreeEta K A B z) := by
  let Θ : B ⊗[K] (B ⊗[K] B) →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] B) :=
    Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K _)
  let as := (Algebra.TensorProduct.assoc K K K (A ⊗[K] B) B B).toAlgHom
  let sy := (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom
  let D := Bialgebra.comulAlgHom K B
  have a0 : (as.comp Algebra.TensorProduct.includeLeft).comp
      (sy.comp Algebra.TensorProduct.includeRight) =
      (Θ.comp (Algebra.TensorProduct.assoc K K K B B B).toAlgHom).comp
        Algebra.TensorProduct.includeLeft := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [as, sy, Θ, Algebra.TensorProduct.one_def]
    · ext u; simp [as, sy, Θ, Algebra.TensorProduct.one_def]
  have a1 : (as.comp (Algebra.TensorProduct.map (cofreeEta K A B) (AlgHom.id K B))).comp
      (sy.comp Algebra.TensorProduct.includeRight) =
      (Θ.comp (Algebra.TensorProduct.assoc K K K B B B).toAlgHom).comp
        (Algebra.TensorProduct.map D (AlgHom.id K B)) := by
    apply Algebra.TensorProduct.ext
    · ext u
      have := DFunLike.congr_fun a0 (D u)
      simp [as, sy, Θ, D] at this
      simp [as, sy, Θ, D, cofreeEta, this]
    · ext u
      have h1 : cofreeEta K A B (1 ⊗ₜ[K] 1) = (1 ⊗ₜ[K] 1) ⊗ₜ[K] 1 := map_one (cofreeEta K A B)
      simp [as, sy, Θ, Algebra.TensorProduct.one_def, h1]
  have a2 : (Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) D).comp
      (sy.comp Algebra.TensorProduct.includeRight) =
      Θ.comp (Algebra.TensorProduct.map (AlgHom.id K B) D) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [sy, Θ, Algebra.TensorProduct.one_def]
    · ext u; simp [sy, Θ, Algebra.TensorProduct.one_def]
  have a3 : (as.comp (Algebra.TensorProduct.map (cofreeEta K A B) (AlgHom.id K B))).comp
      (cofreeEta K A B) =
      (Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) D).comp (cofreeEta K A B) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [as, cofreeEta, Algebra.TensorProduct.one_def]
    · ext b
      have e1 := DFunLike.congr_fun a1 (D b)
      have e2 := DFunLike.congr_fun a2 (D b)
      have e3 : (Algebra.TensorProduct.assoc K K K B B B)
          (Algebra.TensorProduct.map D (AlgHom.id K B) (D b)) =
          Algebra.TensorProduct.map (AlgHom.id K B) D (D b) := Coalgebra.coassoc_apply b
      have e4 := e1.trans ((congrArg Θ e3).trans e2.symm)
      simpa [cofreeEta, sy, D] using e4
  exact DFunLike.congr_fun a3 z

theorem cofree_counit (z : A ⊗[K] B) : Algebra.TensorProduct.rid K K (A ⊗[K] B)
      (Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) (Bialgebra.counitAlgHom K B)
        (cofreeEta K A B z)) = z := by
  let f := (Algebra.TensorProduct.rid K K (A ⊗[K] B)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) (Bialgebra.counitAlgHom K B))
  let sy := (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom
  have a1 : f.comp (sy.comp Algebra.TensorProduct.includeRight) =
      Algebra.TensorProduct.includeRight.comp
        ((Algebra.TensorProduct.rid K K B).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id K B) (Bialgebra.counitAlgHom K B))) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, sy, Algebra.TensorProduct.one_def]
    · ext u; simp [f, sy, Algebra.TensorProduct.one_def]
  have a2 : f.comp (cofreeEta K A B) = AlgHom.id K _ := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, cofreeEta, Algebra.TensorProduct.one_def]
    · ext b
      have e1 := DFunLike.congr_fun a1 (Bialgebra.comulAlgHom K B b)
      have e2 : Algebra.TensorProduct.map (AlgHom.id K B) (Bialgebra.counitAlgHom K B)
          (Bialgebra.comulAlgHom K B b) = b ⊗ₜ 1 := Coalgebra.lTensor_counit_comul b
      simp only [AlgHom.comp_apply, e2] at e1
      simpa [cofreeEta, sy] using e1
  exact DFunLike.congr_fun a2 z

noncomputable def cofree : SplitHopfAlgebroid K (A ⊗[K] B) B where
  etaR := cofreeEta K A B
  coassoc := cofree_coassoc K A B
  counit := cofree_counit K A B

/-- `(1 ⊗ ε ⊗ 1) ∘ η_R = 1` for the cofree coaction. -/
theorem cofree_left (z : A ⊗[K] B) :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.rid K K A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K B))) (AlgHom.id K B)
      ((cofree K A B).etaR z) = z := by
  let f := Algebra.TensorProduct.map ((Algebra.TensorProduct.rid K K A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K B))) (AlgHom.id K B)
  let sy := (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom
  have a1 : f.comp (sy.comp Algebra.TensorProduct.includeRight) =
      Algebra.TensorProduct.includeRight.comp
        ((Algebra.TensorProduct.lid K B).toAlgHom.comp
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K B) (AlgHom.id K B))) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, sy, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul]
    · ext u; simp [f, sy, Algebra.TensorProduct.one_def]
  have a2 : f.comp (cofreeEta K A B) = AlgHom.id K _ := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, cofreeEta, Algebra.TensorProduct.one_def]
    · ext b
      have e1 := DFunLike.congr_fun a1 (Bialgebra.comulAlgHom K B b)
      have e2 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom K B) (AlgHom.id K B)
          (Bialgebra.comulAlgHom K B b) = 1 ⊗ₜ b := Coalgebra.rTensor_counit_comul b
      simp only [AlgHom.comp_apply, e2] at e1
      simpa [cofreeEta, sy] using e1
  exact DFunLike.congr_fun a2 z

theorem cofree_act (α β : B →ₐ[K] K) (z : A ⊗[K] B) :
    Algebra.TensorProduct.map (AlgHom.id K A) β (act (cofree K A B) α z) =
    Algebra.TensorProduct.map (AlgHom.id K A)
      (WithConv.toConv β * WithConv.toConv α).ofConv z := by
  let f := (Algebra.TensorProduct.map (AlgHom.id K A) β).comp
    ((Algebra.TensorProduct.rid K K (A ⊗[K] B)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (A ⊗[K] B)) α))
  let sy := (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom
  have a1 : f.comp (sy.comp Algebra.TensorProduct.includeRight) =
      Algebra.TensorProduct.includeRight.comp
        ((Algebra.TensorProduct.lmul' K).comp (Algebra.TensorProduct.map β α)) := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, sy, Algebra.TensorProduct.one_def]
    · ext u
      simp [f, sy]
      rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  have a2 : f.comp (cofreeEta K A B) = Algebra.TensorProduct.map (AlgHom.id K A)
      (WithConv.toConv β * WithConv.toConv α).ofConv := by
    apply Algebra.TensorProduct.ext
    · ext u; simp [f, cofreeEta, Algebra.TensorProduct.one_def]
    · ext b
      have e1 := DFunLike.congr_fun a1 (Bialgebra.comulAlgHom K B b)
      simpa [cofreeEta, sy, AlgHom.convMul_def] using e1
  exact DFunLike.congr_fun a2 z

theorem dense_of (h : ∀ (H : SplitHopfAlgebroid K (A ⊗[K] B) B) (J : Ideal (A ⊗[K] B)),
      Invariant H J → RightUnitCondition H J) (z : A ⊗[K] B)
    (hz : ∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K A) α z = 0) : z = 0 := by
  let J : Ideal (A ⊗[K] B) := ⨅ α : B →ₐ[K] K,
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K A) α)
  have hJ : ∀ w, w ∈ J ↔ ∀ α : B →ₐ[K] K,
      Algebra.TensorProduct.map (AlgHom.id K A) α w = 0 := by
    intro w; simp [J, RingHom.mem_ker]
  have h1 := h (cofree K A B) J (by
    intro α w hw
    rw [hJ] at hw ⊢
    intro β
    rw [cofree_act]
    exact hw _) z ((hJ z).2 hz)
  rw [← cofree_left K A B z]
  let q := (Algebra.TensorProduct.rid K K A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K B))
  have h2 : extend (K := K) B J ≤
      RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id K B)) := by
    unfold extend
    rw [Ideal.map_le_iff_le_comap]
    intro w hw
    have : q w = 0 := by
      have := (hJ w).1 hw (Bialgebra.counitAlgHom K B)
      simp only [q, AlgHom.comp_apply, this, map_zero]
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp [this]
  exact h2 h1

end cofree

theorem part3 (K B : Type u) [CommRing K] [CommRing B] [HopfAlgebra K B] :
      (∀ (S : Type u) [CommRing S] [Algebra K S] (H : SplitHopfAlgebroid K S B) (J : Ideal S),
        Invariant H J ↔ RightUnitCondition H J) ↔
      (∀ (A : Type u) [CommRing A] [Algebra K A] (z : A ⊗[K] B),
        (∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K A) α z = 0) → z = 0) := by
  constructor
  · intro h A _ _ z hz
    exact dense_of K A B (fun H J => (h _ H J).1) z hz
  · intro h S _ _ H J
    exact ⟨inv_imp_right H J (h (S ⧸ J)), right_imp_inv H J⟩

theorem part4 : ¬ (∀ (K S B : Type) [CommRing K] [CommRing S] [Algebra K S] [CommRing B]
      [HopfAlgebra K B] (H : SplitHopfAlgebroid K S B) (J : Ideal S),
      Invariant H J ↔ RightUnitCondition H J) := by
  intro h
  have h1 := (part3 (ZMod 2) (LaurentPolynomial (ZMod 2))).1 (fun S _ _ H J => h _ _ _ H J)
    (ZMod 2) ((1 : ZMod 2) ⊗ₜ (LaurentPolynomial.T 1 - 1)) (by
      intro α
      have hu : α (LaurentPolynomial.T 1) * α (LaurentPolynomial.T (-1)) = 1 := by
        rw [← map_mul, ← LaurentPolynomial.T_add]; simp
      have h2 : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide
      simp [h2 _ _ hu])
  have h2 := congrArg (Algebra.TensorProduct.lid (ZMod 2) (LaurentPolynomial (ZMod 2))) h1
  simp only [Algebra.TensorProduct.lid_tmul, one_smul, map_zero, sub_eq_zero] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [LaurentPolynomial.degree_T, ← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T] at h3
  exact absurd h3 (by decide)

end OMA.P_mo_101248_c2

theorem OMA.solution : type_of% @OMA.S_mo_101248_c2.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_101248_c2.part4⟩
  · intro K S B _ _ _ _ _ H; exact OMA.P_mo_101248_c2.part1 H
  · intro K S B _ _ _ _ _ H J; exact OMA.P_mo_101248_c2.part2 H J
  · intro K B _ _ _; exact OMA.P_mo_101248_c2.part3 K B
