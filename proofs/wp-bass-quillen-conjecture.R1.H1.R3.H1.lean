import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R3

-- Credit: @ordinarybob

open IsLocalRing Polynomial TensorProduct
open scoped Pointwise

namespace OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1

private def Resolved (A : Type) [CommRing A] :
    ℕ → ∀ (N : Type) [AddCommGroup N] [Module A N], Prop
  | 0, N, _, _ => Module.Finite A N ∧ Module.Free A N
  | d + 1, N, _, _ => ∃ (k : ℕ) (f : (Fin k → A) →ₗ[A] N),
      Function.Surjective f ∧ Resolved A d (LinearMap.ker f)

private def HasFFR (A : Type) [CommRing A] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], ∃ d : ℕ, Resolved A d M

/-! ### Part 1: General properties of `Resolved` -/

private lemma resolved_of_linearEquiv {A : Type} [CommRing A] :
    ∀ {d : ℕ} {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
      (M ≃ₗ[A] N) → Resolved A d M → Resolved A d N
  | 0, _, _, _, _, _, _, e, ⟨hfin, hfree⟩ =>
    ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | d + 1, _, _, _, _, _, _, e, ⟨k, f, hsurj, hker⟩ => by
    refine ⟨k, e.toLinearMap.comp f, e.surjective.comp hsurj, ?_⟩
    have hkeq : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x
      simp [LinearMap.mem_ker]
    exact resolved_of_linearEquiv (LinearEquiv.ofEq _ _ hkeq.symm) hker

private lemma exists_fin_linearEquiv_of_finite_free {A M : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Free A M] :
    ∃ k : ℕ, Nonempty ((Fin k → A) ≃ₗ[A] M) := by
  by_cases hnt : Nontrivial A
  · let b := Module.Free.chooseBasis A M
    have hfin : Finite (Module.Free.ChooseBasisIndex A M) :=
      Module.Finite.finite_basis b
    letI : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
    let eI : Fin (Fintype.card (Module.Free.ChooseBasisIndex A M)) ≃
        Module.Free.ChooseBasisIndex A M := (Fintype.equivFin _).symm
    let b' : Module.Basis (Fin (Fintype.card (Module.Free.ChooseBasisIndex A M))) A M :=
      b.reindex eI.symm
    exact ⟨_, ⟨(b'.equivFun).symm⟩⟩
  · have hsubA : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    have hsubM : Subsingleton M := Module.subsingleton A M
    refine ⟨0, ⟨{
      toFun := fun _ => 0
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
    }⟩⟩

private lemma resolved_subsingleton {A M : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Subsingleton M] : Resolved A 0 M :=
  ⟨⟨⟨∅, by rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩,
    Module.Free.of_subsingleton A M⟩

private lemma resolved_succ_of_resolved {A : Type} [CommRing A] :
    ∀ {d : ℕ} {M : Type} [AddCommGroup M] [Module A M],
      Resolved A d M → Resolved A (d + 1) M
  | 0, M, _, _, ⟨hfin, hfree⟩ => by
    letI : Module.Finite A M := hfin
    letI : Module.Free A M := hfree
    obtain ⟨k, ⟨e⟩⟩ := exists_fin_linearEquiv_of_finite_free (A := A) (M := M)
    refine ⟨k, e.toLinearMap, e.surjective, ?_⟩
    have hsub : Subsingleton (LinearMap.ker e.toLinearMap) := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      simp only [LinearMap.mem_ker, LinearEquiv.coe_coe] at hx hy
      exact e.injective (hx.trans hy.symm)
    exact resolved_subsingleton
  | d + 1, M, _, _, ⟨k, f, hsurj, hker⟩ =>
    ⟨k, f, hsurj, resolved_succ_of_resolved hker⟩

private lemma resolved_le {A : Type} [CommRing A] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {M : Type} [AddCommGroup M] [Module A M] (h : Resolved A d₁ M) : Resolved A d₂ M := by
  induction hle with
  | refl => exact h
  | step _ ih => exact resolved_succ_of_resolved ih

private lemma hasFFR_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (hA : HasFFR A) : HasFFR B := by
  intro M _ _ _
  letI : Algebra A B := RingHom.toAlgebra e.toRingHom
  letI : Module A M := Module.compHom M e.toRingHom
  haveI : IsScalarTower A B M := ⟨fun a b m => by
    change (e a * b) • m = e a • (b • m)
    rw [mul_smul]⟩
  have hfinA : Module.Finite A M := by
    classical
    obtain ⟨nB, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := M)
    refine ⟨⟨Finset.univ.image s, ?_⟩⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span B (Set.range s) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy) (fun b x _ hx => ?_) hm
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (by simp)
    · have : b • x = e.symm b • x := by
        change b • x = e (e.symm b) • x
        rw [e.apply_symm_apply]
      rw [this]
      exact Submodule.smul_mem _ _ hx
  obtain ⟨d, hd⟩ := hA M
  refine ⟨d, ?_⟩
  have transfer : ∀ {d : ℕ} {N : Type} [AddCommGroup N] [Module B N],
      @Resolved A _ d N _ (Module.compHom N e.toRingHom) → Resolved B d N := by
    intro d
    induction d with
    | zero =>
      intro N _ _ h0
      letI : Module A N := Module.compHom N e.toRingHom
      letI : Module.Finite A N := h0.1
      letI : Module.Free A N := h0.2
      obtain ⟨k, ⟨eqA⟩⟩ := exists_fin_linearEquiv_of_finite_free (A := A) (M := N)
      let eqB : (Fin k → B) ≃ₗ[B] N := {
        toFun := fun v => eqA (fun i => e.symm (v i))
        map_add' := fun u v => by
          have : (fun i => e.symm ((u + v) i)) = (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by
            ext i; simp [map_add]
          rw [this, map_add]
        map_smul' := fun b v => by
          dsimp only [RingHom.id_apply]
          have h1 : (fun i => e.symm ((b • v) i)) = e.symm b • (fun i => e.symm (v i)) := by
            ext i; simp [map_mul]
          rw [h1, eqA.map_smul]
          change e (e.symm b) • eqA (fun i => e.symm (v i)) = b • eqA (fun i => e.symm (v i))
          rw [e.apply_symm_apply]
        invFun := fun x i => e (eqA.symm x i)
        left_inv := fun v => by
          ext i
          simp [eqA.symm_apply_apply]
        right_inv := fun x => by
          have h1 : (fun i => e.symm (e (eqA.symm x i))) = eqA.symm x := by
            ext i; simp
          show eqA (fun i => e.symm (e (eqA.symm x i))) = x
          rw [h1, eqA.apply_symm_apply]
      }
      exact ⟨Module.Finite.equiv eqB, Module.Free.of_equiv eqB⟩
    | succ d ih =>
      intro N _ _ hsucc
      letI : Module A N := Module.compHom N e.toRingHom
      obtain ⟨k, f, hsurj, hker⟩ := hsucc
      let fB : (Fin k → B) →ₗ[B] N := {
        toFun := fun v => f (fun i => e.symm (v i))
        map_add' := fun u v => by
          have : (fun i => e.symm ((u + v) i)) = (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by
            ext i; simp [map_add]
          rw [this, map_add]
        map_smul' := fun b v => by
          dsimp only [RingHom.id_apply]
          have h1 : (fun i => e.symm ((b • v) i)) = e.symm b • (fun i => e.symm (v i)) := by
            ext i; simp [map_mul]
          rw [h1, f.map_smul]
          change e (e.symm b) • f (fun i => e.symm (v i)) = b • f (fun i => e.symm (v i))
          rw [e.apply_symm_apply]
      }
      have hsurjB : Function.Surjective fB := by
        intro y
        obtain ⟨u, rfl⟩ := hsurj y
        refine ⟨fun i => e (u i), ?_⟩
        change f (fun i => e.symm (e (u i))) = f u
        simp
      refine ⟨k, fB, hsurjB, ih (N := LinearMap.ker fB) ?_⟩
      letI : Module A (LinearMap.ker fB) := Module.compHom (LinearMap.ker fB) e.toRingHom
      let eker : LinearMap.ker f ≃ₗ[A] LinearMap.ker fB := {
        toFun := fun ⟨u, hu⟩ => ⟨fun i => e (u i), by
          change f (fun i => e.symm (e (u i))) = 0
          simpa using hu⟩
        map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => by ext i; simp [map_add]
        map_smul' := fun a ⟨u, _⟩ => by ext i; change e (a * u i) = e a * e (u i); rw [map_mul]
        invFun := fun ⟨v, hv⟩ => ⟨fun i => e.symm (v i), hv⟩
        left_inv := fun ⟨u, _⟩ => by ext i; simp
        right_inv := fun ⟨v, _⟩ => by ext i; simp
      }
      exact resolved_of_linearEquiv eker hker
  exact transfer hd

/-! ### Horseshoe / short-exact lemmas for `Resolved` -/

private noncomputable def finAddEquiv (A : Type) [CommRing A] (k₁ k₂ : ℕ) :
    ((Fin k₁ → A) × (Fin k₂ → A)) ≃ₗ[A] (Fin (k₁ + k₂) → A) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin k₁) (Fin k₂) A A).symm).trans
    (LinearEquiv.piCongrLeft A (fun _ => A) finSumFinEquiv)

private lemma resolved_of_shortExact_mid {A : Type} [CommRing A] :
    ∀ {d : ℕ} {X Y Z : Type} [AddCommGroup X] [Module A X]
      [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
      (i : X →ₗ[A] Y) (p : Y →ₗ[A] Z),
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      Resolved A d X → Resolved A d Z → Resolved A d Y
  | 0, X, Y, Z, _, _, _, _, _, _, i, p, hi, hp, hex, ⟨hfinX, hfreeX⟩, ⟨hfinZ, hfreeZ⟩ => by
    letI : Module.Finite A X := hfinX
    letI : Module.Free A X := hfreeX
    letI : Module.Finite A Z := hfinZ
    letI : Module.Free A Z := hfreeZ
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hps : ∀ z : Z, p (s z) = z := fun z => by
      have := LinearMap.congr_fun hs z
      simpa using this
    have hmem_range : ∀ y : Y, y - s (p y) ∈ LinearMap.range i := fun y => by
      rw [hex, LinearMap.mem_ker, map_sub, hps, sub_self]
    let eq : (X × Z) ≃ₗ[A] Y := {
      toFun := fun xz => i xz.1 + s xz.2
      map_add' := fun a b => by simp [map_add]; abel
      map_smul' := fun r a => by simp [map_smul, smul_add]
      invFun := fun y => (Classical.choose (hmem_range y), p y)
      left_inv := fun ⟨x, z⟩ => by
        have hpz : p (i x + s z) = z := by
          rw [map_add, hps]
          have : p (i x) = 0 := by
            rw [← LinearMap.mem_ker, ← hex]
            exact ⟨x, rfl⟩
          rw [this, zero_add]
        have hch : i (Classical.choose (hmem_range (i x + s z))) = i x :=
          (Classical.choose_spec (hmem_range (i x + s z))).trans (by rw [hpz, add_sub_cancel_right])
        exact Prod.ext (hi hch) hpz
      right_inv := fun y => by
        have hsp : i (Classical.choose (hmem_range y)) = y - s (p y) :=
          Classical.choose_spec (hmem_range y)
        change i (Classical.choose (hmem_range y)) + s (p y) = y
        rw [hsp, sub_add_cancel]
    }
    exact ⟨Module.Finite.equiv eq, Module.Free.of_equiv eq⟩
  | d + 1, X, Y, Z, _, _, _, _, _, _, i, p, hi, hp, hex,
      ⟨k₁, f₁, hf₁, hker₁⟩, ⟨k₂, f₂, hf₂, hker₂⟩ => by
    -- Lift f₂ along p
    have hlift : ∀ j : Fin k₂, ∃ y : Y, p y = f₂ (Pi.single j 1) :=
      fun j => hp (f₂ (Pi.single j 1))
    let g₂ : (Fin k₂ → A) →ₗ[A] Y := {
      toFun := fun v => ∑ j : Fin k₂, v j • Classical.choose (hlift j)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul]
    }
    have hpg₂ : p.comp g₂ = f₂ := by
      apply LinearMap.ext
      intro v
      have hv : v = ∑ j : Fin k₂, v j • Pi.single j (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.comp_apply]
      change p (∑ j : Fin k₂, v j • Classical.choose (hlift j)) = f₂ v
      rw [map_sum]
      conv_rhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, Classical.choose_spec (hlift j)]
    let Fprod : ((Fin k₁ → A) × (Fin k₂ → A)) →ₗ[A] Y :=
      (i.comp f₁).coprod g₂
    have hFsurj : Function.Surjective Fprod := by
      intro y
      obtain ⟨v, hv⟩ := hf₂ (p y)
      have hsub : y - g₂ v ∈ LinearMap.range i := by
        rw [hex, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hpg₂, hv, sub_self]
      obtain ⟨x, hx⟩ := hsub
      obtain ⟨u, rfl⟩ := hf₁ x
      refine ⟨(u, v), ?_⟩
      change i (f₁ u) + g₂ v = y
      rw [hx, sub_add_cancel]
    -- Short exact sequence 0 → ker f₁ → ker Fprod → ker f₂ → 0
    let ιK : LinearMap.ker f₁ →ₗ[A] LinearMap.ker Fprod := {
      toFun := fun ⟨u, hu⟩ => ⟨(u, 0), by
        change i (f₁ u) + g₂ 0 = 0
        rw [LinearMap.mem_ker.mp hu, map_zero, map_zero, add_zero]⟩
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp
    }
    let πK : LinearMap.ker Fprod →ₗ[A] LinearMap.ker f₂ := {
      toFun := fun ⟨⟨u, v⟩, huv⟩ => ⟨v, by
        rw [LinearMap.mem_ker]
        have h1 : i (f₁ u) + g₂ v = 0 := huv
        have h2 := congrArg p h1
        rw [map_add, map_zero] at h2
        have h3 : p (i (f₁ u)) = 0 := by
          rw [← LinearMap.mem_ker, ← hex]; exact ⟨f₁ u, rfl⟩
        rw [h3, zero_add] at h2
        simpa [← LinearMap.comp_apply, hpg₂] using h2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
    }
    have hιK : Function.Injective ιK := by
      intro ⟨u₁, _⟩ ⟨u₂, _⟩ h
      exact Subtype.ext (congrArg (fun z : LinearMap.ker Fprod => z.1.1) h)
    have hπK : Function.Surjective πK := by
      intro ⟨v, hv⟩
      have hgv : -g₂ v ∈ LinearMap.range i := by
        rw [hex, LinearMap.mem_ker, map_neg, ← LinearMap.comp_apply, hpg₂, LinearMap.mem_ker.mp hv, neg_zero]
      obtain ⟨x, hx⟩ := hgv
      obtain ⟨u, rfl⟩ := hf₁ x
      refine ⟨⟨(u, v), ?_⟩, rfl⟩
      change i (f₁ u) + g₂ v = 0
      rw [hx, neg_add_cancel]
    have hexK : LinearMap.range ιK = LinearMap.ker πK := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
      constructor
      · rintro ⟨⟨u', _⟩, h⟩
        have hv0 : v = 0 := (congrArg Prod.snd h).symm
        exact hv0
      · intro hv0
        have hv0' : v = 0 := hv0
        have h1 : i (f₁ u) + g₂ v = 0 := huv
        rw [hv0', map_zero, add_zero] at h1
        have hu : f₁ u = 0 := hi (by rwa [map_zero])
        refine ⟨⟨u, hu⟩, ?_⟩
        exact Prod.ext rfl hv0'.symm
    have hkerFprod : Resolved A d (LinearMap.ker Fprod) :=
      resolved_of_shortExact_mid ιK πK hιK hπK hexK hker₁ hker₂
    let e := finAddEquiv A k₁ k₂
    let F : (Fin (k₁ + k₂) → A) →ₗ[A] Y := Fprod.comp e.symm.toLinearMap
    refine ⟨k₁ + k₂, F, hFsurj.comp e.symm.surjective, ?_⟩
    let eK : LinearMap.ker Fprod ≃ₗ[A] LinearMap.ker F := {
      toFun := fun ⟨z, hz⟩ => ⟨e z, by
        change Fprod (e.symm (e z)) = 0
        simpa using hz⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, hw⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (e.symm_apply_apply z)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
    }
    exact resolved_of_linearEquiv eK hkerFprod

private lemma resolved_of_shortExact_right {A : Type} [CommRing A]
    {d₁ d₂ : ℕ} {K E Q : Type} [AddCommGroup K] [Module A K]
    [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    (i : K →ₗ[A] E) (p : E →ₗ[A] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : LinearMap.range i = LinearMap.ker p)
    (hK : Resolved A d₁ K) (hE : Resolved A d₂ E) :
    ∃ d : ℕ, Resolved A d Q := by
  cases d₂ with
  | zero =>
    letI : Module.Finite A E := hE.1
    letI : Module.Free A E := hE.2
    obtain ⟨k, ⟨e⟩⟩ := exists_fin_linearEquiv_of_finite_free (A := A) (M := E)
    refine ⟨d₁ + 1, k, p.comp e.toLinearMap, hp.comp e.surjective, ?_⟩
    have hmem_e : ∀ u : LinearMap.ker (p.comp e.toLinearMap), e u.1 ∈ LinearMap.range i :=
      fun ⟨u, hu⟩ => by rw [hex, LinearMap.mem_ker]; exact hu
    let eK : K ≃ₗ[A] LinearMap.ker (p.comp e.toLinearMap) := {
      toFun := fun x => ⟨e.symm (i x), by
        change p (e (e.symm (i x))) = 0
        rw [e.apply_symm_apply, ← LinearMap.mem_ker, ← hex]
        exact ⟨x, rfl⟩⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
      invFun := fun u => Classical.choose (hmem_e u)
      left_inv := fun x => by
        let u : LinearMap.ker (p.comp e.toLinearMap) := ⟨e.symm (i x), by
          change p (e (e.symm (i x))) = 0
          rw [e.apply_symm_apply, ← LinearMap.mem_ker, ← hex]; exact ⟨x, rfl⟩⟩
        exact hi ((Classical.choose_spec (hmem_e u)).trans (e.apply_symm_apply (i x)))
      right_inv := fun u => by
        apply Subtype.ext
        have hsp : i (Classical.choose (hmem_e u)) = e u.1 := Classical.choose_spec (hmem_e u)
        change e.symm (i (Classical.choose (hmem_e u))) = u.1
        rw [hsp, e.symm_apply_apply]
    }
    exact resolved_of_linearEquiv eK hK
  | succ d₂' =>
    obtain ⟨k, f, hf, hkerf⟩ := hE
    -- 0 → ker f → ker (p ∘ f) → K → 0
    let ι : LinearMap.ker f →ₗ[A] LinearMap.ker (p.comp f) := {
      toFun := fun ⟨u, hu⟩ => ⟨u, by
        change p (f u) = 0
        rw [LinearMap.mem_ker.mp hu, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hliftK : ∀ u : LinearMap.ker (p.comp f), f u.1 ∈ LinearMap.range i :=
      fun ⟨u, hu⟩ => by rw [hex, LinearMap.mem_ker]; exact LinearMap.mem_ker.mp hu
    let π : LinearMap.ker (p.comp f) →ₗ[A] K := {
      toFun := fun u => Classical.choose (hliftK u)
      map_add' := fun u₁ u₂ => by
        apply hi
        calc i (Classical.choose (hliftK (u₁ + u₂)))
            = f (u₁ + u₂).1 := Classical.choose_spec (hliftK (u₁ + u₂))
          _ = f u₁.1 + f u₂.1 := map_add f u₁.1 u₂.1
          _ = i (Classical.choose (hliftK u₁)) + i (Classical.choose (hliftK u₂)) := by
              rw [Classical.choose_spec (hliftK u₁), Classical.choose_spec (hliftK u₂)]
          _ = i (Classical.choose (hliftK u₁) + Classical.choose (hliftK u₂)) := (map_add i _ _).symm
      map_smul' := fun r u => by
        apply hi
        dsimp only [RingHom.id_apply]
        calc i (Classical.choose (hliftK (r • u)))
            = f (r • u).1 := Classical.choose_spec (hliftK (r • u))
          _ = r • f u.1 := map_smul f r u.1
          _ = r • i (Classical.choose (hliftK u)) := by rw [Classical.choose_spec (hliftK u)]
          _ = i (r • Classical.choose (hliftK u)) := (map_smul i _ _).symm
    }
    have hπ_spec : ∀ u : LinearMap.ker (p.comp f), i (π u) = f u.1 :=
      fun u => Classical.choose_spec (hliftK u)
    have hι : Function.Injective ι := fun u₁ u₂ h =>
      Subtype.ext (congrArg (Subtype.val : LinearMap.ker (p.comp f) → Fin k → A) h)
    have hπ : Function.Surjective π := by
      intro x
      obtain ⟨u, hu⟩ := hf (i x)
      have hpu : p (f u) = 0 := by
        rw [hu, ← LinearMap.mem_ker, ← hex]; exact ⟨x, rfl⟩
      refine ⟨⟨u, hpu⟩, ?_⟩
      apply hi
      rw [hπ_spec ⟨u, hpu⟩, hu]
    have hex' : LinearMap.range ι = LinearMap.ker π := by
      ext u
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨u', hu'⟩, heq⟩
        have huu : u' = u.1 := congrArg Subtype.val heq
        apply hi
        rw [hπ_spec u, map_zero, ← huu]
        exact LinearMap.mem_ker.mp hu'
      · intro hπu
        have hfu : f u.1 = 0 := by
          have := hπ_spec u
          rw [hπu, map_zero] at this
          exact this.symm
        exact ⟨⟨u.1, hfu⟩, Subtype.ext rfl⟩
    let m := max d₂' d₁
    have hmid : Resolved A m (LinearMap.ker (p.comp f)) :=
      resolved_of_shortExact_mid ι π hι hπ hex'
        (resolved_le (le_max_left _ _) hkerf)
        (resolved_le (le_max_right _ _) hK)
    exact ⟨m + 1, k, p.comp f, hp.comp hf, hmid⟩

/-! ### Part 2: Polynomial Syzygy Induction (`HasFFR A → HasFFR A[X]`) -/

private lemma poly_sum_single_apply {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (p : A[X]) (x : N) (j : ℕ) :
    (p.sum (fun k c => Finsupp.single k (c • x))) j = p.coeff j • x := by
  simp only [Polynomial.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact (h hj).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
    · intro k hk; simp [show k ≠ j from fun h => hj (h ▸ hk)]

private noncomputable def polyTensorToFun (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] :
    (A[X] ⊗[A] N) →ₗ[A] (ℕ →₀ N) :=
  TensorProduct.lift {
    toFun := fun p => {
      toFun := fun x => p.sum (fun j a => Finsupp.single j (a • x))
      map_add' := fun x y => by
        simp only [Polynomial.sum, smul_add, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        ext j
        simp only [RingHom.id_apply, poly_sum_single_apply, Finsupp.coe_smul, Pi.smul_apply]
        exact smul_comm (p.coeff j) a x }
    map_add' := fun p q => by
      apply LinearMap.ext; intro x; ext j
      change ((p + q).sum (fun k c => Finsupp.single k (c • x))) j =
        (p.sum (fun k c => Finsupp.single k (c • x))) j +
        (q.sum (fun k c => Finsupp.single k (c • x))) j
      rw [poly_sum_single_apply, poly_sum_single_apply, poly_sum_single_apply,
        Polynomial.coeff_add, add_smul]
    map_smul' := fun a p => by
      apply LinearMap.ext; intro x; ext j
      change ((a • p).sum (fun k c => Finsupp.single k (c • x))) j =
        a • (p.sum (fun k c => Finsupp.single k (c • x))) j
      rw [poly_sum_single_apply, poly_sum_single_apply, Polynomial.coeff_smul,
        smul_eq_mul, mul_smul]
  }

private lemma polyTensorToFun_tmul {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (p : A[X]) (x : N) (j : ℕ) :
    polyTensorToFun A N (p ⊗ₜ[A] x) j = p.coeff j • x := by
  change (p.sum (fun k c => Finsupp.single k (c • x))) j = p.coeff j • x
  exact poly_sum_single_apply p x j

private noncomputable def polyTensorInvFun (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] :
    (ℕ →₀ N) →ₗ[A] (A[X] ⊗[A] N) := {
  toFun := fun u => u.sum (fun j x => (Polynomial.monomial j (1 : A)) ⊗ₜ[A] x)
  map_add' := fun u v =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [TensorProduct.tmul_add])
  map_smul' := fun a u => by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.smul_sum]
    have hsupp : (a • u).support ⊆ u.support := Finsupp.support_smul
    rw [Finset.sum_subset hsupp (fun j _ hj => by
      rw [Finsupp.notMem_support_iff.mp hj, TensorProduct.tmul_zero])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_apply, TensorProduct.tmul_smul]
}

private noncomputable def polyTensorEquiv (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] :
    (A[X] ⊗[A] N) ≃ₗ[A] (ℕ →₀ N) :=
  LinearEquiv.ofLinearMap (polyTensorToFun A N) (polyTensorInvFun A N)
    (by
      apply LinearMap.ext; intro u
      refine Finsupp.induction_linear u ?_ ?_ ?_
      · simp
      · intro f g hf hg
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hf hg ⊢
        rw [hf, hg]
      · intro j x
        ext k
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        have h1 : polyTensorInvFun A N (Finsupp.single j x) =
            (Polynomial.monomial j (1 : A)) ⊗ₜ[A] x := by
          change (Finsupp.single j x).sum (fun i y => (Polynomial.monomial i (1 : A)) ⊗ₜ[A] y) = _
          exact Finsupp.sum_single_index (by simp)
        rw [h1, polyTensorToFun_tmul, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases h : j = k
        · subst h; simp
        · simp [h])
    (by
      apply TensorProduct.ext'
      intro p x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      change (polyTensorToFun A N (p ⊗ₜ[A] x)).sum
        (fun j y => (Polynomial.monomial j (1 : A)) ⊗ₜ[A] y) = p ⊗ₜ[A] x
      have hsupp : (polyTensorToFun A N (p ⊗ₜ[A] x)).support ⊆ p.support := by
        intro j hj
        rw [Finsupp.mem_support_iff, polyTensorToFun_tmul] at hj
        rw [Polynomial.mem_support_iff]
        intro hc; exact hj (by simp [hc])
      rw [Finsupp.sum, Finset.sum_subset hsupp (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, TensorProduct.tmul_zero])]
      conv_rhs => rw [Polynomial.as_sum_support p, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polyTensorToFun_tmul, ← TensorProduct.smul_tmul, Polynomial.smul_monomial,
        smul_eq_mul, mul_one])

private lemma polyTensorEquiv_tmul {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (p : A[X]) (x : N) (j : ℕ) :
    polyTensorEquiv A N (p ⊗ₜ[A] x) j = p.coeff j • x :=
  polyTensorToFun_tmul p x j

private lemma polyTensorEquiv_symm_single {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (j : ℕ) (x : N) :
    (polyTensorEquiv A N).symm (Finsupp.single j x) = (Polynomial.monomial j (1 : A)) ⊗ₜ[A] x := by
  apply (polyTensorEquiv A N).injective
  ext i
  rw [(polyTensorEquiv A N).apply_symm_apply, polyTensorEquiv_tmul, Polynomial.coeff_monomial]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma resolved_baseChange_polynomial {A : Type} [CommRing A] :
    ∀ {d : ℕ} {N : Type} [AddCommGroup N] [Module A N],
      Resolved A d N → Resolved A[X] d (A[X] ⊗[A] N)
  | 0, N, _, _, ⟨hfin, hfree⟩ => by
    letI : Module.Finite A N := hfin
    letI : Module.Free A N := hfree
    exact ⟨inferInstance, inferInstance⟩
  | d + 1, N, _, _, ⟨k, f, hf, hker⟩ => by
    let evalCoord : Fin k → (A[X] ⊗[A] (Fin k → A)) →ₗ[A] A[X] := fun i =>
      TensorProduct.lift {
        toFun := fun p => {
          toFun := fun u => p * Polynomial.C (u i)
          map_add' := fun u₁ u₂ => by simp [mul_add]
          map_smul' := fun a u => by
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul,
              Polynomial.smul_eq_C_mul]
            ring }
        map_add' := fun p₁ p₂ => by
          apply LinearMap.ext; intro u; simp [add_mul]
        map_smul' := fun a p => by
          apply LinearMap.ext; intro u
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Polynomial.smul_eq_C_mul]
          ring
      }
    have hevalCoord : ∀ (i : Fin k) (p : A[X]) (u : Fin k → A),
        evalCoord i (p ⊗ₜ[A] u) = p * Polynomial.C (u i) := fun i p u => by
      simp [evalCoord]
    let eFin : (Fin k → A[X]) ≃ₗ[A[X]] (A[X] ⊗[A] (Fin k → A)) :=
      { toFun := fun v => ∑ i : Fin k, (v i) ⊗ₜ[A] (Pi.single i (1 : A))
        map_add' := fun u v => by
          simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun p v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (TensorProduct.smul_tmul' p (v i) _).symm
        invFun := fun z i => evalCoord i z
        left_inv := fun v => by
          funext i
          dsimp only
          rw [map_sum, Finset.sum_eq_single i]
          · rw [hevalCoord]
            simp [Pi.single_eq_same]
          · intro j _ hji
            rw [hevalCoord]
            simp [Pi.single_eq_of_ne (Ne.symm hji)]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        right_inv := fun z => by
          refine TensorProduct.induction_on z ?_ ?_ ?_
          · dsimp only
            simp
          · intro p u
            dsimp only
            have hu : u = ∑ i : Fin k, u i • Pi.single i (1 : A) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hu, TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hev : evalCoord i (p ⊗ₜ[A] u) = u i • p := by
              rw [hevalCoord, mul_comm, Polynomial.smul_eq_C_mul]
            rw [hev, TensorProduct.smul_tmul]
          · intro x y hx hy
            dsimp only at hx hy ⊢
            simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) hx hy }
    let F : (Fin k → A[X]) →ₗ[A[X]] (A[X] ⊗[A] N) := (f.baseChange A[X]).comp eFin.toLinearMap
    have hFsurj : Function.Surjective F :=
      (LinearMap.lTensor_surjective A[X] hf).comp eFin.surjective
    -- Show ker (f.baseChange A[X]) ≃ₗ[A[X]] A[X] ⊗[A] ker f
    let ιK : (A[X] ⊗[A] LinearMap.ker f) →ₗ[A[X]] LinearMap.ker (f.baseChange A[X]) := {
      toFun := fun z => ⟨(LinearMap.ker f).subtype.baseChange A[X] z, by
        rw [LinearMap.mem_ker]
        refine TensorProduct.induction_on z ?_ ?_ ?_
        · simp
        · intro p ⟨u, hu⟩
          simp [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hu]
        · intro x y hx hy
          simp [map_add, hx, hy]⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
    }
    have hbase_coord : ∀ (z : A[X] ⊗[A] (Fin k → A)) (j : ℕ),
        polyTensorEquiv A N (f.baseChange A[X] z) j = f (polyTensorEquiv A (Fin k → A) z j) := by
      intro z j
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro p u
        simp [LinearMap.baseChange_tmul, polyTensorEquiv_tmul, map_smul]
      · intro x y hx hy
        simp [map_add, hx, hy]
    have hsub_coord : ∀ (z : A[X] ⊗[A] LinearMap.ker f) (j : ℕ),
        polyTensorEquiv A (Fin k → A) ((LinearMap.ker f).subtype.baseChange A[X] z) j =
          (polyTensorEquiv A (LinearMap.ker f) z j).1 := by
      intro z j
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro p ⟨u, hu⟩
        simp [LinearMap.baseChange_tmul, polyTensorEquiv_tmul]
      · intro x y hx hy
        simp [map_add, hx, hy]
    have hιK_inj : Function.Injective ιK := by
      intro z₁ z₂ heq
      apply (polyTensorEquiv A (LinearMap.ker f)).injective
      refine Finsupp.ext fun j => Subtype.ext ?_
      have h1 : (LinearMap.ker f).subtype.baseChange A[X] z₁ =
          (LinearMap.ker f).subtype.baseChange A[X] z₂ := congrArg Subtype.val heq
      have h2 := congrArg (fun w => polyTensorEquiv A (Fin k → A) w j) h1
      rw [hsub_coord, hsub_coord] at h2
      exact h2
    have hιK_surj : Function.Surjective ιK := by
      intro ⟨z, hz⟩
      let u : ℕ →₀ (Fin k → A) := polyTensorEquiv A (Fin k → A) z
      have hu : ∀ j, f (u j) = 0 := fun j => by
        have := hbase_coord z j
        rw [LinearMap.mem_ker.mp hz, map_zero] at this
        exact this.symm
      let uK : ℕ →₀ LinearMap.ker f := {
        support := u.support
        toFun := fun j => ⟨u j, hu j⟩
        mem_support_toFun := fun j => by
          simp [Finsupp.mem_support_iff, Subtype.ext_iff]
      }
      refine ⟨(polyTensorEquiv A (LinearMap.ker f)).symm uK, Subtype.ext ?_⟩
      apply (polyTensorEquiv A (Fin k → A)).injective
      refine Finsupp.ext fun j => ?_
      dsimp only [ιK, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsub_coord, (polyTensorEquiv A (LinearMap.ker f)).apply_symm_apply]
      rfl
    let eKer1 : (A[X] ⊗[A] LinearMap.ker f) ≃ₗ[A[X]] LinearMap.ker (f.baseChange A[X]) :=
      LinearEquiv.ofBijective ιK ⟨hιK_inj, hιK_surj⟩
    let eKer2 : LinearMap.ker (f.baseChange A[X]) ≃ₗ[A[X]] LinearMap.ker F := {
      toFun := fun ⟨z, hz⟩ => ⟨eFin.symm z, by
        change (f.baseChange A[X]) (eFin (eFin.symm z)) = 0
        simpa using hz⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
      invFun := fun ⟨w, hw⟩ => ⟨eFin w, hw⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (eFin.apply_symm_apply z)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (eFin.symm_apply_apply w)
    }
    exact ⟨k, F, hFsurj, resolved_of_linearEquiv (eKer1.trans eKer2)
      (resolved_baseChange_polynomial hker)⟩

private lemma natDegree_le_of_X_pow_mul_natDegree_le {A : Type} [CommRing A]
    (t d : ℕ) (p : A[X]) (h : ((Polynomial.X : A[X]) ^ t * p).natDegree ≤ t + d) :
    p.natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have h1 : ((Polynomial.X : A[X]) ^ t * p).coeff (t + j) = 0 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at h
    exact h (t + j) (by omega)
  rw [Polynomial.coeff_X_pow_mul'] at h1
  simpa using h1

private lemma natDegree_finset_sum_le_of_le {A ι : Type} [CommRing A] [DecidableEq ι]
    (s : Finset ι) (f : ι → A[X]) (k : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ k) :
    (∑ i ∈ s, f i).natDegree ≤ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

set_option maxHeartbeats 800000 in
private lemma hasFFR_polynomial {A : Type} [CommRing A] [IsNoetherianRing A]
    (hA : HasFFR A) : HasFFR A[X] := by
  intro M _ _ _
  letI : Module A M := Module.compHom M Polynomial.C
  have : IsScalarTower A A[X] M := ⟨fun a p m => by
    rw [Polynomial.smul_eq_C_mul, mul_smul]
    rfl⟩
  -- Present M as quotient of Fin r → A[X]
  obtain ⟨r, π, hπ⟩ : ∃ (r : ℕ) (π : (Fin r → A[X]) →ₗ[A[X]] M), Function.Surjective π := by
    obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := A[X]) (M := M)
    let π : (Fin r → A[X]) →ₗ[A[X]] M := {
      toFun := fun p => ∑ i : Fin r, p i • s i
      map_add' := fun p q => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c p => by simp [Finset.smul_sum, mul_smul]
    }
    refine ⟨r, π, ?_⟩
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : A[X]), ?_⟩
    dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hfgL : (LinearMap.ker π).FG := IsNoetherian.noetherian (LinearMap.ker π)
  obtain ⟨S, hS⟩ := hfgL
  let d : ℕ := S.sup (fun g => Finset.univ.sup (fun i : Fin r => (g i).natDegree))
  have hSdeg : ∀ g ∈ S, ∀ i : Fin r, (g i).natDegree ≤ d := fun g hg i =>
    le_trans (Finset.le_sup (f := fun i : Fin r => (g i).natDegree) (Finset.mem_univ i))
      (Finset.le_sup (f := fun g => Finset.univ.sup (fun i : Fin r => (g i).natDegree)) hg)
  let F : ℕ → Submodule A (Fin r → A[X]) := fun k => {
    carrier := {p | ∀ i : Fin r, (p i).natDegree ≤ k}
    add_mem' := fun ha hb i => (Polynomial.natDegree_add_le _ _).trans (max_le (ha i) (hb i))
    zero_mem' := fun i => by simp
    smul_mem' := fun a p hp i => by
      change (a • p i).natDegree ≤ k
      exact (Polynomial.natDegree_smul_le a (p i)).trans (hp i)
  }
  have hFfin : ∀ k : ℕ, Module.Finite A (F k) := fun k => by
    let e : (Fin r × Fin (k + 1) → A) →ₗ[A] F k := {
      toFun := fun c => ⟨fun i => ∑ j : Fin (k + 1), Polynomial.monomial j.1 (c (i, j)), fun i =>
        natDegree_finset_sum_le_of_le Finset.univ _ k (fun j _ =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.2))⟩
      map_add' := fun c₁ c₂ => by
        ext i; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext i; simp [Finset.smul_sum, Polynomial.smul_monomial]
    }
    have hesurj : Function.Surjective e := by
      rintro ⟨p, hp⟩
      refine ⟨fun ij => (p ij.1).coeff ij.2.1, Subtype.ext ?_⟩
      ext i m
      simp only [e, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      by_cases hm : m < k + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ m from fun h => hj (Fin.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp i) (by omega))).symm
        · intro j _; simp [show j.1 ≠ m by omega]
    exact Module.Finite.of_surjective e hesurj
  let Md : Submodule A M := (F d).map (π.restrictScalars A)
  let Md1 : Submodule A M := (F (d + 1)).map (π.restrictScalars A)
  have hMapFin : ∀ k : ℕ, Module.Finite A ((F k).map (π.restrictScalars A)) := fun k => by
    have : Module.Finite A (F k) := hFfin k
    let g : F k →ₗ[A] (F k).map (π.restrictScalars A) := {
      toFun := fun ⟨p, hp⟩ => ⟨π p, ⟨p, hp, rfl⟩⟩
      map_add' := fun ⟨p, _⟩ ⟨q, _⟩ => Subtype.ext (map_add π p q)
      map_smul' := fun a ⟨p, _⟩ => Subtype.ext ((π.restrictScalars A).map_smul a p)
    }
    exact Module.Finite.of_surjective g (by
      rintro ⟨_, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩)
  have : Module.Finite A Md := hMapFin d
  have : Module.Finite A Md1 := hMapFin (d + 1)
  have hMd_le : Md ≤ Md1 :=
    Submodule.map_mono (show F d ≤ F (d + 1) from fun p hp i => (hp i).trans (Nat.le_succ d))
  have hX_mem : ∀ m ∈ Md, (Polynomial.X : A[X]) • m ∈ Md1 := by
    rintro m ⟨p, hp, rfl⟩
    refine ⟨(Polynomial.X : A[X]) • p, ?_, ?_⟩
    · intro i
      change (Polynomial.X * p i).natDegree ≤ d + 1
      exact (Polynomial.natDegree_mul_le).trans
        ((add_le_add Polynomial.natDegree_X_le (hp i)).trans (by omega))
    · exact π.map_smul Polynomial.X p
  -- Define φ : A[X] ⊗[A] Md →ₗ[A[X]] A[X] ⊗[A] Md1 and ψ : A[X] ⊗[A] Md1 →ₗ[A[X]] M
  let inc : Md →ₗ[A] Md1 := Submodule.inclusion hMd_le
  let mulX : Md →ₗ[A] Md1 := {
    toFun := fun ⟨m, hm⟩ => ⟨(Polynomial.X : A[X]) • m, hX_mem m hm⟩
    map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
    map_smul' := fun a ⟨m, _⟩ => Subtype.ext (by
      change (Polynomial.X : A[X]) • (Polynomial.C a • m) = Polynomial.C a • ((Polynomial.X : A[X]) • m)
      rw [smul_comm])
  }
  let φ : (A[X] ⊗[A] Md) →ₗ[A[X]] (A[X] ⊗[A] Md1) :=
    (Polynomial.X : A[X]) • (inc.baseChange A[X]) - mulX.baseChange A[X]
  let ψ : (A[X] ⊗[A] Md1) →ₗ[A[X]] M :=
    TensorProduct.AlgebraTensorModule.lift {
      toFun := fun p => {
        toFun := fun m => p • (m : M)
        map_add' := fun x y => smul_add p (x : M) (y : M)
        map_smul' := fun a x => by
          change p • (Polynomial.C a • (x : M)) = Polynomial.C a • (p • (x : M))
          rw [smul_comm] }
      map_add' := fun p q => by ext x; exact add_smul p q (x : M)
      map_smul' := fun p q => by ext x; exact mul_smul p q (x : M)
    }
  have hφ_tmul : ∀ (p : A[X]) (m : Md),
      φ (p ⊗ₜ[A] m) = (Polynomial.X * p) ⊗ₜ[A] inc m - p ⊗ₜ[A] mulX m := fun p m => by
    simp [φ, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']
  have hψ_tmul : ∀ (p : A[X]) (m : Md1), ψ (p ⊗ₜ[A] m) = p • (m : M) := fun _ _ => rfl
  -- Coordinate action of φ under polyTensorEquiv
  have hφ_coord : ∀ (z : A[X] ⊗[A] Md) (j : ℕ),
      polyTensorEquiv A Md1 (φ z) j =
        (match j with
        | 0 => -(mulX (polyTensorEquiv A Md z 0))
        | j' + 1 => inc (polyTensorEquiv A Md z j') - mulX (polyTensorEquiv A Md z (j' + 1))) := by
    intro z j
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · cases j <;> simp
    · intro p m
      rw [hφ_tmul, map_sub, Finsupp.coe_sub, Pi.sub_apply, polyTensorEquiv_tmul, polyTensorEquiv_tmul]
      cases j with
      | zero =>
        simp [Polynomial.coeff_X_mul_zero, polyTensorEquiv_tmul]
      | succ j' =>
        simp [Polynomial.coeff_X_mul, polyTensorEquiv_tmul, map_smul]
    · intro x y hx hy
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
      cases j <;> simp [map_add] <;> abel
  -- Coordinate action of ψ under polyTensorEquiv
  have hψ_coord : ∀ (w : A[X] ⊗[A] Md1),
      ψ w = (polyTensorEquiv A Md1 w).sum (fun j m => (Polynomial.X : A[X]) ^ j • (m : M)) := by
    intro w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro p m
      rw [hψ_tmul, Finsupp.sum]
      have hsupp : (polyTensorEquiv A Md1 (p ⊗ₜ[A] m)).support ⊆ p.support := by
        intro j hj
        rw [Finsupp.mem_support_iff, polyTensorEquiv_tmul] at hj
        rw [Polynomial.mem_support_iff]
        intro hc
        exact hj (by simp [hc])
      rw [Finset.sum_subset hsupp (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj]; simp)]
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polyTensorEquiv_tmul, mul_comm, mul_smul]
      rfl
    · intro x y hx hy
      rw [map_add, hx, hy, map_add]
      exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [smul_add])).symm
  -- 1. φ is injective
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    let u := polyTensorEquiv A Md z
    have hu_ne : u ≠ 0 := fun h => hne ((polyTensorEquiv A Md).injective (by simpa [u] using h))
    have hsupp : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu_ne
    let t := u.support.max' hsupp
    have ht_mem : t ∈ u.support := Finset.max'_mem _ hsupp
    have ht1_zero : u (t + 1) = 0 := by
      by_contra h
      have hle : t + 1 ≤ t := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
      omega
    have h0 := hφ_coord z (t + 1)
    rw [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    dsimp only at h0
    rw [show polyTensorEquiv A Md z (t + 1) = 0 from ht1_zero, map_zero, sub_zero] at h0
    have hut : u t = 0 := Subtype.ext (congrArg (Subtype.val : Md1 → M) h0.symm)
    exact (Finsupp.mem_support_iff.mp ht_mem) hut
  -- 2. ψ is surjective
  have hψ_surj : Function.Surjective ψ := by
    intro m
    obtain ⟨p, rfl⟩ := hπ m
    have heq : p = ∑ i : Fin r, (p i) • Pi.single i (1 : A[X]) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmem : ∀ i : Fin r, π (Pi.single i (1 : A[X])) ∈ Md1 := fun i =>
      ⟨Pi.single i (1 : A[X]), fun j => by
        by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hji], rfl⟩
    refine ⟨∑ i : Fin r, (p i) ⊗ₜ[A] ⟨π (Pi.single i (1 : A[X])), hmem i⟩, ?_⟩
    simp only [map_sum, hψ_tmul]
    conv_rhs => rw [heq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (π.map_smul (p i) _).symm
  -- 3. range φ = ker ψ
  have hex : LinearMap.range φ = LinearMap.ker ψ := by
    ext w
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro p ⟨m, hm⟩
        rw [hφ_tmul, map_sub, hψ_tmul, hψ_tmul]
        change (Polynomial.X * p) • m - p • ((Polynomial.X : A[X]) • m) = 0
        rw [mul_comm, mul_smul, sub_self]
      · intro x y hx hy
        rw [map_add, map_add, hx, hy, add_zero]
    · intro hψw
      let v : ℕ →₀ Md1 := polyTensorEquiv A Md1 w
      have hv_sum : v.sum (fun j m => (Polynomial.X : A[X]) ^ j • (m : M)) = 0 := by
        rw [← hψ_coord w]; exact hψw
      -- Lift each v j to P j ∈ F (d + 1)
      have hlift : ∀ j : ℕ, ∃ p : Fin r → A[X],
          (∀ i, (p i).natDegree ≤ d + 1) ∧ π p = (v j : M) ∧ (v j = 0 → p = 0) := by
        intro j
        by_cases hvj : v j = 0
        · exact ⟨0, fun i => by simp, by simp [hvj], fun _ => rfl⟩
        · obtain ⟨p, hp, hπp⟩ := (v j).2
          exact ⟨p, hp, hπp, fun h => (hvj h).elim⟩
      let P : ℕ → (Fin r → A[X]) := fun j => Classical.choose (hlift j)
      have hPdeg : ∀ j i, (P j i).natDegree ≤ d + 1 := fun j => (Classical.choose_spec (hlift j)).1
      have hPπ : ∀ j, π (P j) = (v j : M) := fun j => (Classical.choose_spec (hlift j)).2.1
      have hP0 : ∀ j, v j = 0 → P j = 0 := fun j => (Classical.choose_spec (hlift j)).2.2
      have hsum_ker : (∑ j ∈ v.support, (Polynomial.X : A[X]) ^ j • P j) ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sum]
        calc ∑ j ∈ v.support, π ((Polynomial.X : A[X]) ^ j • P j)
            = ∑ j ∈ v.support, (Polynomial.X : A[X]) ^ j • (v j : M) :=
              Finset.sum_congr rfl fun j _ => by rw [map_smul, hPπ j]
          _ = 0 := hv_sum
      -- Express sum as A[X]-linear combination of S ⊆ F d ∩ ker π
      rw [← hS, Submodule.mem_span_finset] at hsum_ker
      obtain ⟨c, hc⟩ := hsum_ker
      let Q : ℕ → (Fin r → A[X]) := fun j =>
        ∑ g ∈ S, (c g).coeff j • g
      have hQker : ∀ j, π (Q j) = 0 := fun j => by
        rw [map_sum]
        refine Finset.sum_eq_zero fun g hg => ?_
        have hgker : g ∈ LinearMap.ker π := by
          rw [← hS]; exact Submodule.subset_span hg
        change (π.restrictScalars A) ((c g).coeff j • g) = 0
        rw [map_smul, show (π.restrictScalars A) g = 0 from LinearMap.mem_ker.mp hgker, smul_zero]
      have hQdeg : ∀ j i, (Q j i).natDegree ≤ d := fun j i => by
        classical
        have h1 : Q j i = ∑ g ∈ S, ((c g).coeff j) • g i := by
          simp [Q, Finset.sum_apply]
        rw [h1]
        exact natDegree_finset_sum_le_of_le S _ d (fun g hg =>
          (Polynomial.natDegree_smul_le _ _).trans (hSdeg g hg i))
      let N : ℕ := max (v.support.sup id + 1) (S.sup (fun g => (c g).natDegree) + 1)
      have hP_ge : ∀ j ≥ N, P j = 0 := fun j hj => by
        apply hP0
        by_contra hne
        have hle : j ≤ v.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        have : v.support.sup id + 1 ≤ N := le_max_left _ _
        omega
      have hQ_ge : ∀ j ≥ N, Q j = 0 := fun j hj => by
        dsimp only [Q]
        refine Finset.sum_eq_zero fun g hg => ?_
        have hle : (c g).natDegree ≤ S.sup (fun g => (c g).natDegree) :=
          Finset.le_sup (f := fun g => (c g).natDegree) hg
        have : S.sup (fun g => (c g).natDegree) + 1 ≤ N := le_max_right _ _
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
      have hsumQ : ∑ j ∈ Finset.range N, (Polynomial.X : A[X]) ^ j • Q j =
          ∑ g ∈ S, c g • g := by
        simp only [Q, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hcg : c g = ∑ j ∈ Finset.range N, Polynomial.C ((c g).coeff j) * Polynomial.X ^ j := by
          ext m
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hm : m < N
          · rw [Finset.sum_eq_single m]
            · simp
            · intro j _ hjm; simp [Ne.symm hjm]
            · intro h; exact (h (Finset.mem_range.mpr hm)).elim
          · rw [Finset.sum_eq_zero]
            · have hle : (c g).natDegree ≤ S.sup (fun g => (c g).natDegree) :=
                Finset.le_sup (f := fun g => (c g).natDegree) hg
              have : S.sup (fun g => (c g).natDegree) + 1 ≤ N := le_max_right _ _
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro j hj; have := Finset.mem_range.mp hj; simp [show m ≠ j by omega]
        conv_rhs => rw [hcg, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_smul]
        congr 1
        ext i
        simp [Polynomial.smul_eq_C_mul]
      have hsumP : ∑ j ∈ Finset.range N, (Polynomial.X : A[X]) ^ j • P j =
          ∑ j ∈ v.support, (Polynomial.X : A[X]) ^ j • P j := by
        symm
        refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
        · rw [Finset.mem_range]
          have hle : j ≤ v.support.sup id := Finset.le_sup (f := id) hj
          have : v.support.sup id + 1 ≤ N := le_max_left _ _
          omega
        · rw [hP0 j (Finsupp.notMem_support_iff.mp hj), smul_zero]
      let H : ℕ → (Fin r → A[X]) := fun j => P j - Q j
      have hHsum : ∑ j ∈ Finset.range N, (Polynomial.X : A[X]) ^ j • H j = 0 := by
        simp only [H, smul_sub, Finset.sum_sub_distrib, hsumP, hsumQ, hc, sub_self]
      have hHge : ∀ j ≥ N, H j = 0 := fun j hj => by
        simp [H, hP_ge j hj, hQ_ge j hj]
      have hHdeg : ∀ j i, (H j i).natDegree ≤ d + 1 := fun j i =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hPdeg j i) ((hQdeg j i).trans (Nat.le_succ d)))
      have hHπ : ∀ j, π (H j) = (v j : M) := fun j => by
        rw [map_sub, hPπ j, hQker j, sub_zero]
      -- Explicit preimage U t = ∑_{m < N} X^m • H (t + 1 + m)
      let U : ℕ → (Fin r → A[X]) := fun t =>
        ∑ m ∈ Finset.range N, (Polynomial.X : A[X]) ^ m • H (t + 1 + m)
      have hUge : ∀ t ≥ N, U t = 0 := fun t ht => by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hHge (t + 1 + m) (by omega), smul_zero]
      have hNne : N ≠ 0 := by
        have : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
        omega
      have hU0 : -(Polynomial.X : A[X]) • U 0 = H 0 := by
        have hstep : H 0 + (Polynomial.X : A[X]) • U 0 = 0 := by
          have h1 : (Polynomial.X : A[X]) • U 0 =
              ∑ m ∈ Finset.range N, (Polynomial.X : A[X]) ^ (m + 1) • H (m + 1) := by
            simp only [U, Finset.smul_sum, zero_add]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← mul_smul, pow_succ', show 1 + m = m + 1 by omega]
          rw [h1]
          obtain ⟨N', hN⟩ := Nat.exists_eq_succ_of_ne_zero hNne
          have h2 := hHsum
          rw [hN, Finset.sum_range_succ'] at h2
          rw [hN, Finset.sum_range_succ, hHge (N' + 1) (by omega), smul_zero, add_zero]
          simpa [pow_zero, one_smul, add_comm] using h2
        rw [neg_smul]
        have : (Polynomial.X : A[X]) • U 0 = -H 0 := eq_neg_of_add_eq_zero_right hstep
        rw [this, neg_neg]
      have hUsucc : ∀ j : ℕ, U j - (Polynomial.X : A[X]) • U (j + 1) = H (j + 1) := by
        intro j
        have h1 : (Polynomial.X : A[X]) • U (j + 1) =
            ∑ m ∈ Finset.range N, (Polynomial.X : A[X]) ^ (m + 1) • H (j + 1 + (m + 1)) := by
          simp only [U, Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_smul, pow_succ', show j + 1 + 1 + m = j + 1 + (m + 1) by omega]
        rw [h1]
        obtain ⟨N', hN⟩ := Nat.exists_eq_succ_of_ne_zero hNne
        dsimp only [U]
        rw [hN, Finset.sum_range_succ' (f := fun m => (Polynomial.X : A[X]) ^ m • H (j + 1 + m)),
          Finset.sum_range_succ (f := fun m => (Polynomial.X : A[X]) ^ (m + 1) • H (j + 1 + (m + 1))),
          hHge (j + 1 + (N' + 1)) (by omega), smul_zero, add_zero]
        simp only [pow_zero, one_smul, add_zero, add_sub_cancel_left]
      -- Degree bound: U t ∈ F d for every t
      have hUdeg : ∀ t i, (U t i).natDegree ≤ d := by
        intro t i
        by_cases ht : N ≤ t
        · rw [hUge t ht]; simp
        · apply natDegree_le_of_X_pow_mul_natDegree_le (t + 1) d (U t i)
          have hmul : (Polynomial.X : A[X]) ^ (t + 1) • U t =
              - ∑ j ∈ Finset.range (t + 1), (Polynomial.X : A[X]) ^ j • H j := by
            have hshift : (Polynomial.X : A[X]) ^ (t + 1) • U t =
                ∑ j ∈ Finset.Ico (t + 1) N, (Polynomial.X : A[X]) ^ j • H j := by
              rw [Finset.sum_Ico_eq_sum_range]
              dsimp only [U]
              rw [Finset.smul_sum]
              have h1 : ∀ m, (Polynomial.X : A[X]) ^ (t + 1) • ((Polynomial.X : A[X]) ^ m • H (t + 1 + m)) =
                  (Polynomial.X : A[X]) ^ (t + 1 + m) • H (t + 1 + m) := fun m => by
                rw [← mul_smul, ← pow_add]
              simp_rw [h1]
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega : N - (t + 1) ≤ N)) (fun m _ hm => ?_)
              rw [Finset.mem_range] at hm
              rw [hHge (t + 1 + m) (by omega), smul_zero]
            have htot : (∑ j ∈ Finset.range (t + 1), (Polynomial.X : A[X]) ^ j • H j) +
                (∑ j ∈ Finset.Ico (t + 1) N, (Polynomial.X : A[X]) ^ j • H j) = 0 := by
              rw [Finset.sum_range_add_sum_Ico _ (by omega : t + 1 ≤ N)]
              exact hHsum
            rw [hshift]
            exact eq_neg_of_add_eq_zero_right htot
          have hmuli : (Polynomial.X : A[X]) ^ (t + 1) * U t i =
              - ∑ j ∈ Finset.range (t + 1), (Polynomial.X : A[X]) ^ j * H j i := by
            have := congrFun hmul i
            simpa [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using this
          rw [hmuli, Polynomial.natDegree_neg]
          refine natDegree_finset_sum_le_of_le (Finset.range (t + 1)) _ (t + 1 + d) fun j hj => ?_
          have hj' : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          calc ((Polynomial.X : A[X]) ^ j * H j i).natDegree
              ≤ ((Polynomial.X : A[X]) ^ j).natDegree + (H j i).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ j + (d + 1) := add_le_add (Polynomial.natDegree_X_pow_le j) (hHdeg j i)
            _ ≤ t + 1 + d := by omega
      -- Build u : ℕ →₀ Md supported in range N
      let uFun : ℕ → Md := fun t => ⟨π (U t), ⟨U t, hUdeg t, rfl⟩⟩
      let u : ℕ →₀ Md := Finsupp.onFinset (Finset.range N) uFun (fun t ht => by
        rw [Finset.mem_range]
        by_contra h
        exact ht (Subtype.ext (by change π (U t) = 0; rw [hUge t (by omega), map_zero])))
      let z : A[X] ⊗[A] Md := (polyTensorEquiv A Md).symm u
      refine ⟨z, ?_⟩
      apply (polyTensorEquiv A Md1).injective
      refine Finsupp.ext fun j => ?_
      rw [hφ_coord z j]
      have hz : polyTensorEquiv A Md z = u := (polyTensorEquiv A Md).apply_symm_apply u
      rw [hz]
      cases j with
      | zero =>
        apply Subtype.ext
        simp only [u, Finsupp.onFinset_apply, uFun]
        change -((Polynomial.X : A[X]) • π (U 0)) = (v 0 : M)
        rw [← map_smul, ← map_neg, ← neg_smul, hU0, hHπ 0]
      | succ j' =>
        apply Subtype.ext
        simp only [u, Finsupp.onFinset_apply, uFun]
        change π (U j') - (Polynomial.X : A[X]) • π (U (j' + 1)) = (v (j' + 1) : M)
        rw [← map_smul, ← map_sub, hUsucc j', hHπ (j' + 1)]
  -- Apply HasFFR A to Md and Md1, base change to A[X], and use resolved_of_shortExact_right
  obtain ⟨d₁, hd₁⟩ := hA Md
  obtain ⟨d₂, hd₂⟩ := hA Md1
  exact resolved_of_shortExact_right φ ψ hφ_inj hψ_surj hex
    (resolved_baseChange_polynomial hd₁) (resolved_baseChange_polynomial hd₂)

private lemma hasFFR_mvPolynomial {R : Type} [CommRing R] [IsNoetherianRing R]
    (hR : HasFFR R) (n : ℕ) : HasFFR (MvPolynomial (Fin n) R) := by
  induction n with
  | zero =>
    exact hasFFR_of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm hR
  | succ n ih =>
    haveI : IsNoetherianRing (MvPolynomial (Fin n) R) := inferInstance
    have hpoly : HasFFR (MvPolynomial (Fin n) R)[X] := hasFFR_polynomial ih
    let e1 : MvPolynomial (Option (Fin n)) R ≃+* (MvPolynomial (Fin n) R)[X] :=
      (MvPolynomial.optionEquivLeft R (Fin n)).toRingEquiv
    let e2 : MvPolynomial (Fin (n + 1)) R ≃+* MvPolynomial (Option (Fin n)) R :=
      (MvPolynomial.renameEquiv R (finSuccEquiv n)).toRingEquiv
    exact hasFFR_of_ringEquiv (e1.symm.trans e2.symm) hpoly

/-! ### Part 3: Regular Local Ring Base Case (`IsRegularLocalRing R → IsDomain R ∧ HasFFR R`) -/

private lemma quot_maximalIdeal_eq {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) :
    letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    letI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  letI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hIle : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  symm
  apply IsLocalRing.eq_maximalIdeal
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hcomap : (1 : R) ∈ ((maximalIdeal R).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := by
      rw [Ideal.mem_comap, map_one]
      exact h1
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
    change (1 : R) ∈ maximalIdeal R ⊔ RingHom.ker (Ideal.Quotient.mk I) at hcomap
    rw [Ideal.mk_ker, sup_eq_left.mpr hIle] at hcomap
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hcomap)
  · intro J y hle hy hyJ
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hr : r ∉ maximalIdeal R := fun hrm => hy (Ideal.mem_map_of_mem _ hrm)
    have hru : IsUnit r := not_not.mp (by rwa [mem_maximalIdeal, mem_nonunits_iff] at hr)
    exact (Ideal.eq_top_iff_one J).mp (Ideal.eq_top_of_isUnit_mem J hyJ (hru.map (Ideal.Quotient.mk I)))

private lemma exists_regular_param {R : Type} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let s : Finset (Ideal R) := hfin.toFinset
  have hnot_sub : ¬ ((maximalIdeal R : Set R) ⊆
      (((maximalIdeal R) ^ 2 : Ideal R) : Set R) ∪ ((⊥ : Ideal R) : Set R) ∪
      ⋃ p ∈ (↑s : Set (Ideal R)), (p : Set R)) := by
    intro hsub
    have hp_prime : ∀ p ∈ s, p.IsPrime := fun p hp => (hfin.mem_toFinset.mp hp).1.1
    let ι := Option (Option (Ideal R))
    let f : ι → Ideal R
      | none => (maximalIdeal R) ^ 2
      | some none => ⊥
      | some (some p) => p
    let s' : Finset ι := s.image (fun p => some (some p))
    have hsub' : ((maximalIdeal R : Set R) ⊆
        (f none : Set R) ∪ (f (some none) : Set R) ∪
        ⋃ i ∈ (↑s' : Set ι), (f i : Set R)) := by
      intro x hx
      have hmem := hsub hx
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe] at hmem ⊢
      rcases hmem with (h1 | h2) | ⟨p, hp, hxp⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨some (some p), Finset.mem_image_of_mem _ hp, hxp⟩
    have hp' : ∀ i ∈ s', (f i).IsPrime := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact hp_prime p hp
    rcases (Ideal.subset_union_prime' (f := f) (a := none) (b := some none) hp').mp hsub' with
        hle | hle | ⟨i, hi, hle⟩
    · have hlt := IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hdim
      exact not_le_of_gt hlt hle
    · have hm : maximalIdeal R = ⊥ := le_bot_iff.mp hle
      exact hdim (ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      have hmin : p ∈ minimalPrimes R := hfin.mem_toFinset.mp hp
      have : p.IsPrime := hmin.1.1
      have hpeq : p = maximalIdeal R :=
        le_antisymm (IsLocalRing.le_maximalIdeal hmin.1.1.ne_top) hle
      have hht0 : (maximalIdeal R).height = 0 := by
        rw [← hpeq]
        exact Ideal.height_eq_zero_iff.mpr hmin
      have hdim0 : ringKrullDim R = 0 := by
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hht0]
        rfl
      exact hdim hdim0
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hx, hxn⟩ := hnot_sub
  refine ⟨x, hx, ?_, ?_⟩
  · intro hx2
    apply hxn
    simp only [Set.mem_union]
    exact Or.inl (Or.inl hx2)
  · intro p hp hxp
    apply hxn
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, s, Set.Finite.mem_toFinset]
    exact Or.inr ⟨p, hp, hxp⟩

private lemma spanFinrank_quot_le_pred {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} (hsp : (maximalIdeal R).spanFinrank = d + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ (maximalIdeal R) ^ 2) :
    letI : Nontrivial (R ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        intro htop
        exact (maximalIdeal.isMaximal R).ne_top
          (eq_top_iff.mpr (by rw [← htop, Ideal.span_singleton_le_iff_mem]; exact hx)))
    letI : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ d := by
  have hI : Ideal.span {x} ≠ ⊤ := by
    intro htop
    exact (maximalIdeal.isMaximal R).ne_top
      (eq_top_iff.mpr (by rw [← htop, Ideal.span_singleton_le_iff_mem]; exact hx))
  letI : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hI
  letI : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let κ := ResidueField R
  let V := CotangentSpace R
  have hfinrank : Module.finrank κ V = d + 1 := by
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hsp]
  let v₀ : V := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    exact hx2 ((Ideal.toCotangent_eq_zero _ ⟨x, hx⟩).mp h0)
  let L : Submodule κ V := Submodule.span κ {v₀}
  have hLdim : Module.finrank κ L = 1 := finrank_span_singleton hv₀
  let Q := V ⧸ L
  have hQdim : Module.finrank κ Q = d := by
    have hadd := Submodule.finrank_quotient_add_finrank L
    change Module.finrank κ (V ⧸ L) = d
    omega
  let bQ := Module.finBasisOfFinrankEq κ Q hQdim
  have hliftQ : ∀ i : Fin d, ∃ y : maximalIdeal R, L.mkQ ((maximalIdeal R).toCotangent y) = bQ i := by
    intro i
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (bQ i)
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal R) w
    exact ⟨y, hw⟩
  let ys : Fin d → maximalIdeal R := fun i => Classical.choose (hliftQ i)
  have hys : ∀ i, L.mkQ ((maximalIdeal R).toCotangent (ys i)) = bQ i :=
    fun i => Classical.choose_spec (hliftQ i)
  -- {⟨x, hx⟩} ∪ range ys spans maximalIdeal R via CotangentSpace
  let s : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range ys)
  have hspanV : Submodule.span κ ((maximalIdeal R).toCotangent '' s) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hwQ : L.mkQ w ∈ Submodule.span κ (Set.range bQ) := by
      rw [bQ.span_eq]; trivial
    have hcomb : L.mkQ w = ∑ i : Fin d, bQ.repr (L.mkQ w) i • bQ i :=
      (bQ.sum_repr (L.mkQ w)).symm
    let w' : V := ∑ i : Fin d, bQ.repr (L.mkQ w) i • (maximalIdeal R).toCotangent (ys i)
    have hw'mem : w' ∈ Submodule.span κ ((maximalIdeal R).toCotangent '' s) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨ys i, Or.inr ⟨i, rfl⟩, rfl⟩
    have hdiff : w - w' ∈ L := by
      rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, hys, ← hcomb, sub_self]
    have hLsub : L ≤ Submodule.span κ ((maximalIdeal R).toCotangent '' s) := by
      rw [Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span ⟨⟨x, hx⟩, Or.inl rfl, rfl⟩
    have := Submodule.add_mem _ (hLsub hdiff) hw'mem
    rwa [sub_add_cancel] at this
  have hspanM : Submodule.span R s = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff (s := s)).mp hspanV
  -- Push generators down to R ⧸ Ideal.span {x}
  let mk := Ideal.Quotient.mk (Ideal.span {x})
  let t : Set (R ⧸ Ideal.span {x}) := Set.range (fun i : Fin d => mk (ys i).1)
  have hmax_eq : maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span t := by
    rw [quot_maximalIdeal_eq (Ideal.span {x}) hI]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hrm : (⟨r, hr⟩ : maximalIdeal R) ∈ Submodule.span R s := by
        rw [hspanM]; trivial
      have hmap : r ∈ Ideal.span (Subtype.val '' s) := by
        have := Submodule.mem_map_of_mem (f := (maximalIdeal R).subtype) hrm
        rwa [Submodule.map_span] at this
      have hle : Ideal.span (Subtype.val '' s) ≤ (Ideal.span t).comap mk := by
        rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | ⟨i, rfl⟩
        · change mk x ∈ Ideal.span t
          have hx0 : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hx0]
          exact Submodule.zero_mem _
        · exact Ideal.subset_span ⟨i, rfl⟩
      exact hle hmap
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (ys i).2
  rw [hmax_eq]
  classical
  have hfin_t : t.Finite := Set.finite_range _
  have ht_eq : t = (Finset.univ.image (fun i : Fin d => mk (ys i).1) : Set _) := by
    ext y; simp [t]
  have hcard : t.ncard ≤ d := by
    rw [ht_eq, Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans (by simp)
  exact (Submodule.spanFinrank_span_le_ncard_of_finite hfin_t).trans hcard

private lemma resolved_lift_quotSMulTop {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hregR : IsSMulRegular R x) :
    ∀ (e : ℕ) (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N],
      IsSMulRegular N x →
      Resolved (R ⧸ Ideal.span {x}) e (QuotSMulTop x N) →
      Resolved R e N
  | 0, N, _, _, hfinN, hregN, ⟨_, hfreeQ⟩ => by
    have : Module.Finite R N := hfinN
    have : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
    have : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x N) := hfreeQ
    have hmem : x ∈ (⊥ : Ideal R).jacobson :=
      IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R) hx
    exact ⟨hfinN, (Module.free_quotSMulTop_iff_free R N hmem hregN).mp hfreeQ⟩
  | e + 1, N, _, _, hfinN, hregN, ⟨k, fbar, hsurjbar, hkerbar⟩ => by
    have : Module.Finite R N := hfinN
    let mk := Ideal.Quotient.mk (Ideal.span {x})
    have hmkx : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    let mkN : N →ₗ[R] QuotSMulTop x N := Submodule.mkQ (x • (⊤ : Submodule R N))
    have hlift : ∀ j : Fin k, ∃ v : N, mkN v = fbar (Pi.single j 1) :=
      fun j => Submodule.mkQ_surjective _ (fbar (Pi.single j 1))
    let f : (Fin k → R) →ₗ[R] N := {
      toFun := fun u => ∑ j : Fin k, u j • Classical.choose (hlift j)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, mul_smul]
    }
    have hcomm : ∀ u : Fin k → R, mkN (f u) = fbar (fun j => mk (u j)) := by
      intro u
      change mkN (∑ j : Fin k, u j • Classical.choose (hlift j)) = fbar (fun j => mk (u j))
      rw [map_sum]
      have hbar : (fun j => mk (u j)) = ∑ j : Fin k, mk (u j) • Pi.single j (1 : R ⧸ Ideal.span {x}) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hbar, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, Classical.choose_spec (hlift j)]
      exact (algebraMap_smul (R ⧸ Ideal.span {x}) (u j) (fbar (Pi.single j 1))).symm
    have hsurj_comp : Function.Surjective (mkN.comp f) := by
      intro q
      obtain ⟨ubar, rfl⟩ := hsurjbar q
      have hlu : ∀ j : Fin k, ∃ r : R, mk r = ubar j := fun j => Ideal.Quotient.mk_surjective (ubar j)
      refine ⟨fun j => Classical.choose (hlu j), ?_⟩
      change mkN (f _) = fbar ubar
      rw [hcomm]
      congr 1
      ext j
      exact Classical.choose_spec (hlu j)
    have hlejac : Ideal.span {x} ≤ (⊥ : Ideal R).jacobson := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R) hx
    have hfsurj : Function.Surjective f := by
      apply f.surjective_of_surjective_comp_mkQ (Ideal.span {x}) hlejac
      rw [Submodule.ideal_span_singleton_smul]
      exact hsurj_comp
    have hregK : IsSMulRegular (LinearMap.ker f) x := by
      intro ⟨u₁, _⟩ ⟨u₂, _⟩ h
      apply Subtype.ext
      ext j
      have hj := congrFun (congrArg Subtype.val h) j
      exact hregR hj
    -- Construct R̄-linear equiv QuotSMulTop x (ker f) ≃ₗ[R̄] ker fbar
    let ψ : LinearMap.ker f →ₗ[R] LinearMap.ker fbar := {
      toFun := fun ⟨u, hu⟩ => ⟨fun j => mk (u j), by
        rw [LinearMap.mem_ker, ← hcomm u, LinearMap.mem_ker.mp hu, map_zero]⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext j; simp [map_add]
      map_smul' := fun r ⟨u, _⟩ => by ext j; change mk (r * u j) = mk r * mk (u j); rw [map_mul]
    }
    have hψ_surj : Function.Surjective ψ := by
      intro ⟨ubar, hubar⟩
      have hlu : ∀ j : Fin k, ∃ r : R, mk r = ubar j := fun j => Ideal.Quotient.mk_surjective (ubar j)
      let u : Fin k → R := fun j => Classical.choose (hlu j)
      have hmu : (fun j => mk (u j)) = ubar := by ext j; exact Classical.choose_spec (hlu j)
      have hfu_mem : f u ∈ x • (⊤ : Submodule R N) := by
        rw [← Submodule.ker_mkQ (x • (⊤ : Submodule R N)), LinearMap.mem_ker]
        change mkN (f u) = 0
        rw [hcomm u, hmu]
        exact LinearMap.mem_ker.mp hubar
      rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hfu_mem with ⟨w, _, hw⟩
      obtain ⟨u', hu'⟩ := hfsurj w
      refine ⟨⟨u - x • u', ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, map_smul, hu', hw, sub_self]
      · apply Subtype.ext
        ext j
        change mk (u j - x * u' j) = ubar j
        rw [map_sub, map_mul, hmkx, zero_mul, sub_zero]
        exact Classical.choose_spec (hlu j)
    have hψ_ker : LinearMap.ker ψ = x • (⊤ : Submodule R (LinearMap.ker f)) := by
      ext ⟨u, hu⟩
      rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · intro h0
        have hdiv : ∀ j : Fin k, ∃ r : R, x * r = u j := by
          intro j
          have hj : mk (u j) = 0 := congrFun (congrArg Subtype.val h0) j
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hj
          obtain ⟨r, hr⟩ := hj
          exact ⟨r, hr.symm⟩
        let u' : Fin k → R := fun j => Classical.choose (hdiv j)
        have hu'eq : x • u' = u := by ext j; exact Classical.choose_spec (hdiv j)
        have hfu' : f u' = 0 := by
          apply hregN
          change x • f u' = x • 0
          rw [smul_zero, ← map_smul, hu'eq]
          exact LinearMap.mem_ker.mp hu
        exact ⟨⟨u', hfu'⟩, trivial, Subtype.ext hu'eq⟩
      · rintro ⟨⟨u', _⟩, _, hxeq⟩
        apply Subtype.ext
        ext j
        have hj : x * u' j = u j := congrFun (congrArg Subtype.val hxeq) j
        change mk (u j) = 0
        rw [← hj, map_mul, hmkx, zero_mul]
    let eR : QuotSMulTop x (LinearMap.ker f) ≃ₗ[R] LinearMap.ker fbar :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective hψ_surj)
    let eRbar : QuotSMulTop x (LinearMap.ker f) ≃ₗ[R ⧸ Ideal.span {x}] LinearMap.ker fbar := {
      toFun := eR
      map_add' := eR.map_add
      map_smul' := fun rbar q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        dsimp only [RingHom.id_apply]
        have h1 : Ideal.Quotient.mk (Ideal.span {x}) r • q = r • q :=
          algebraMap_smul (R ⧸ Ideal.span {x}) r q
        have h2 : Ideal.Quotient.mk (Ideal.span {x}) r • eR q = r • eR q :=
          algebraMap_smul (R ⧸ Ideal.span {x}) r (eR q)
        rw [h1, h2, eR.map_smul]
      invFun := eR.symm
      left_inv := eR.left_inv
      right_inv := eR.right_inv
    }
    have : Module.Finite R (LinearMap.ker f) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker f))
    have hkerQ : Resolved (R ⧸ Ideal.span {x}) e (QuotSMulTop x (LinearMap.ker f)) :=
      resolved_of_linearEquiv eRbar.symm hkerbar
    exact ⟨k, f, hfsurj, resolved_lift_quotSMulTop hx hregR e (LinearMap.ker f) hregK hkerQ⟩

private lemma isDomain_and_hasFFR_of_isRegularLocalRing :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R ∧ HasFFR R
  | 0, R, _, _, h0 => by
    have hdim0 : ringKrullDim R = 0 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, h0]; rfl
    have hmax_bot : maximalIdeal R = ⊥ := by
      have := (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R).symm.trans h0
      have hsub : Subsingleton (CotangentSpace R) := Module.finrank_zero_iff.mp this
      have hidemp : IsIdempotentElem (maximalIdeal R) := by
        rwa [← Ideal.cotangent_subsingleton_iff]
      exact (Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing _).mp hidemp |>.resolve_right
        (maximalIdeal.isMaximal R).ne_top
    have hf : IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_bot
    letI : Field R := hf.toField
    refine ⟨inferInstance, ?_⟩
    intro M _ _ _
    exact ⟨0, inferInstance, Module.Free.of_divisionRing R M⟩
  | d + 1, R, _, _, hsp => by
    have hdim_eq : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hsp]
    have hdim_ne : ringKrullDim R ≠ 0 := by
      rw [hdim_eq]
      exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨x, hx, hx2, hxmin⟩ := exists_regular_param hdim_ne
    have hI : Ideal.span {x} ≠ ⊤ := by
      intro htop
      exact (maximalIdeal.isMaximal R).ne_top
        (eq_top_iff.mpr (by rw [← htop, Ideal.span_singleton_le_iff_mem]; exact hx))
    letI : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hI
    letI : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    -- Krull dimension of R ⧸ (x) is d
    have hqdim_succ : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
      have h1 : Ideal.span {x} = x • (⊤ : Ideal R) := by
        ext y
        simp only [Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists,
          Submodule.mem_top, true_and, smul_eq_mul, dvd_def]
        exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
      rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R h1).toRingEquiv,
        ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
      apply Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal _ hx
      intro p hp
      rw [Module.annihilator_eq_bot.mpr inferInstance] at hp
      exact hxmin p hp
    have hqdim : ringKrullDim (R ⧸ Ideal.span {x}) = (d : WithBot ℕ∞) := by
      rw [hdim_eq] at hqdim_succ
      cases hq : ringKrullDim (R ⧸ Ideal.span {x}) with
      | bot =>
        rw [hq, WithBot.bot_add] at hqdim_succ
        exact (WithBot.bot_ne_coe (a := ((d + 1 : ℕ) : ℕ∞)) hqdim_succ).elim
      | coe a =>
        rw [hq] at hqdim_succ
        cases a with
        | top =>
          have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
            rw [← WithBot.coe_add, top_add]
          have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) = (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
            calc ((⊤ : ℕ∞) : WithBot ℕ∞)
                = ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 := h1.symm
              _ = ((d + 1 : ℕ) : WithBot ℕ∞) := hqdim_succ
          exact (ENat.top_ne_natCast (d + 1) (WithBot.coe_injective h2)).elim
        | coe n =>
          have hn : n + 1 = d + 1 := by exact_mod_cast hqdim_succ
          have : n = d := by omega
          subst this
          rfl
    have hqsp_le : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ d :=
      spanFinrank_quot_le_pred hsp hx hx2
    have hregQ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ Ideal.span {x}) (by
        rw [hqdim]; exact_mod_cast hqsp_le)
    have hqsp : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x})
      rw [hqdim] at h
      exact_mod_cast h
    obtain ⟨hdomQ, hffrQ⟩ := isDomain_and_hasFFR_of_isRegularLocalRing d (R ⧸ Ideal.span {x}) hqsp
    -- Deduce IsDomain R from IsDomain (R ⧸ Ideal.span {x})
    have hprime_x : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp hdomQ
    obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Ideal.span {x}) bot_le
    have hqle_xq : q ≤ maximalIdeal R • q := by
      intro y hy
      have hyx : y ∈ Ideal.span {x} := hqle hy
      rw [Ideal.mem_span_singleton] at hyx
      obtain ⟨r, rfl⟩ := hyx
      have hrq : r ∈ q := (hqmin.1.1.mem_or_mem hy).resolve_left (hxmin q hqmin)
      exact Submodule.smul_mem_smul hx hrq
    have hqbot : q = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) q
        (IsNoetherian.noetherian q) hqle_xq (IsLocalRing.maximalIdeal_le_jacobson _)
    have hbot_prime : (⊥ : Ideal R).IsPrime := hqbot ▸ hqmin.1.1
    have hdomR : IsDomain R := by
      have : Nontrivial R := inferInstance
      have : NoZeroDivisors R := ⟨fun {a b} hab => by
        have hab' : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
        exact (hbot_prime.mem_or_mem hab').imp Ideal.mem_bot.mp Ideal.mem_bot.mp⟩
      exact NoZeroDivisors.to_isDomain R
    -- Deduce HasFFR R from HasFFR (R ⧸ Ideal.span {x})
    have hx_ne : x ≠ 0 := fun h0 => hx2 (by rw [h0]; exact Submodule.zero_mem _)
    have hregR : IsSMulRegular R x := IsRegular.left (IsRegular.of_ne_zero hx_ne)
    refine ⟨hdomR, ?_⟩
    intro M _ _ _
    obtain ⟨k₀, f₀, hf₀⟩ : ∃ (k₀ : ℕ) (f₀ : (Fin k₀ → R) →ₗ[R] M), Function.Surjective f₀ := by
      obtain ⟨k₀, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
      let f₀ : (Fin k₀ → R) →ₗ[R] M := {
        toFun := fun u => ∑ i : Fin k₀, u i • s i
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u => by simp [Finset.smul_sum, mul_smul]
      }
      refine ⟨k₀, f₀, ?_⟩
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : R), ?_⟩
      dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have : Module.Finite R (LinearMap.ker f₀) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker f₀))
    have hregK₀ : IsSMulRegular (LinearMap.ker f₀) x := by
      intro ⟨u₁, _⟩ ⟨u₂, _⟩ h
      apply Subtype.ext
      ext j
      exact hregR (congrFun (congrArg Subtype.val h) j)
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f₀)) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) _
    obtain ⟨e, he⟩ := hffrQ (QuotSMulTop x (LinearMap.ker f₀))
    exact ⟨e + 1, k₀, f₀, hf₀, resolved_lift_quotSMulTop hx hregR e (LinearMap.ker f₀) hregK₀ he⟩

private lemma resolved_eq_natRec (A : Type) [CommRing A] :
    ∀ (d : ℕ) (N : Type) [AddCommGroup N] [Module A N],
      Resolved A d N →
      Nat.rec
        (motive := fun _ => ∀ (N : Type) [AddCommGroup N] [Module A N], Prop)
        (fun N _ _ => Module.Finite A N ∧ Module.Free A N)
        (fun _ prev N _ _ => ∃ (k : ℕ) (f : (Fin k → A) →ₗ[A] N),
          Function.Surjective f ∧ prev (LinearMap.ker f))
        d N
  | 0, _, _, _, h => h
  | d + 1, _, _, _, ⟨k, f, hf, hker⟩ => ⟨k, f, hf, resolved_eq_natRec A d _ hker⟩

end OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R3.H1 := by
  intro R _ _ n M _ _ _
  have hR : OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1.HasFFR R :=
    (OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1.isDomain_and_hasFFR_of_isRegularLocalRing
      (IsLocalRing.maximalIdeal R).spanFinrank R rfl).2
  have hA : OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1.HasFFR (MvPolynomial (Fin n) R) :=
    OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1.hasFFR_mvPolynomial hR n
  obtain ⟨d, hd⟩ := hA M
  exact ⟨d, OMA.Proof_wp_bass_quillen_conjecture_R1_H1_R3_H1.resolved_eq_natRec _ d M hd⟩
