import OMAStatements.S_mo_436248
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.Mo436248Bridge

section Essential

variable {C : Type*} [Category C]

def IsEssentialMono {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f ∧ ∀ {Z : C} (g : Y ⟶ Z), Mono (f ≫ g) → Mono g

lemma isEssentialMono_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsEssentialMono f) (hg : IsEssentialMono g) :
    IsEssentialMono (f ≫ g) := by
  have := hf.1
  have := hg.1
  refine ⟨mono_comp f g, fun h hh => ?_⟩
  exact hg.2 h (hf.2 (g ≫ h) (by simpa [Category.assoc] using hh))

lemma isEssentialMono_of_iso {X Y : C} (e : X ≅ Y) : IsEssentialMono e.hom :=
  ⟨inferInstance, fun g hg => by
    have : g = e.inv ≫ (e.hom ≫ g) := by simp
    rw [this]; exact mono_comp _ _⟩

lemma isEssentialMono_iso_comp {X Y Z : C} (e : X ≅ Y) {g : Y ⟶ Z} (hg : IsEssentialMono g) :
    IsEssentialMono (e.hom ≫ g) :=
  isEssentialMono_comp (isEssentialMono_of_iso e) hg

def IsMinimalInjectiveResolution [Abelian C] {Z : C} (I : InjectiveResolution Z) : Prop :=
  IsEssentialMono (I.ι.f 0) ∧
    ∀ n : ℕ, IsEssentialMono (kernel.ι (I.cocomplex.d n (n + 1)))

end Essential

section ModuleCatHull

universe u

variable {R : Type u} [Ring R]

theorem exists_injectiveHull [EnoughInjectives (ModuleCat.{u} R)] (S : ModuleCat.{u} R) :
    ∃ (E : ModuleCat.{u} R) (ι : S ⟶ E), Injective E ∧ IsEssentialMono ι := by
  obtain ⟨J, hJinj, j, hjmono⟩ := EnoughInjectives.presentation S
  let M : Submodule R J := LinearMap.range j.hom
  let EssPoset : Set (Submodule R J) :=
    {E | M ≤ E ∧ ∀ K : Submodule R J, K ≤ E → K ⊓ M = ⊥ → K = ⊥}
  have hMmem : M ∈ EssPoset := ⟨le_rfl, fun K hKM hbot => by
    rw [inf_eq_left.mpr hKM] at hbot; exact hbot⟩
  have hchain : ∀ c ⊆ EssPoset, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ EssPoset, ∀ E ∈ c, E ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    let ub : Submodule R J := sSup c
    refine ⟨ub, ⟨?_, ?_⟩, fun E hE => le_sSup hE⟩
    · exact le_trans (hc hy).1 (le_sSup hy)
    · intro K hKub hKM
      rw [Submodule.eq_bot_iff]
      intro x hxK
      have hxub : x ∈ ub := hKub hxK
      obtain ⟨E, hE, hxE⟩ := (Submodule.mem_sSup_of_directed hne
        (hch.directedOn)).mp hxub
      have hinf : (K ⊓ E) ⊓ M = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z ⟨⟨hzK, _⟩, hzM⟩
        have : z ∈ K ⊓ M := ⟨hzK, hzM⟩
        rwa [hKM] at this
      have hbot := (hc hE).2 (K ⊓ E) inf_le_right hinf
      have : x ∈ K ⊓ E := ⟨hxK, hxE⟩
      rwa [hbot] at this
  obtain ⟨E₀, _, hmax⟩ := zorn_le_nonempty₀ EssPoset hchain M hMmem
  have hE₀_mem : E₀ ∈ EssPoset := hmax.1
  -- Find a complement N ≤ J maximal among submodules disjoint from E₀.
  let DisjPoset : Set (Submodule R J) := {N | N ⊓ E₀ = ⊥}
  have hbot_mem : (⊥ : Submodule R J) ∈ DisjPoset := bot_inf_eq _
  have hchain_N : ∀ c ⊆ DisjPoset, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ DisjPoset, ∀ N ∈ c, N ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun N hN => le_sSup hN⟩
    show sSup c ⊓ E₀ = ⊥
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxc, hxE⟩
    obtain ⟨N, hN, hxN⟩ := (Submodule.mem_sSup_of_directed hne hch.directedOn).mp hxc
    have : x ∈ N ⊓ E₀ := ⟨hxN, hxE⟩
    rwa [hc hN] at this
  obtain ⟨N, _, hNmax⟩ := zorn_le_nonempty₀ DisjPoset hchain_N ⊥ hbot_mem
  have hN_disj : N ⊓ E₀ = ⊥ := hNmax.1
  -- The composite q : E₀ ↪ J → J/N is an essential monomorphism.
  let q : ModuleCat.of R E₀ ⟶ ModuleCat.of R (J ⧸ N) :=
    ModuleCat.ofHom (N.mkQ.comp E₀.subtype)
  have hq_ess : IsEssentialMono q := by
    have hq_inj : Function.Injective (N.mkQ.comp E₀.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hxN : (x : J) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hx
      have : (x : J) ∈ N ⊓ E₀ := ⟨hxN, x.2⟩
      rw [hN_disj] at this
      exact Subtype.ext this
    refine ⟨(ModuleCat.mono_iff_injective _).mpr hq_inj, fun {Z} g hg => ?_⟩
    rw [ModuleCat.mono_iff_injective] at hg ⊢
    rw [← LinearMap.ker_eq_bot]
    let K : Submodule R J := (LinearMap.ker g.hom).comap N.mkQ
    have hNK : N ≤ K := fun x hx => by
      change g.hom (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
    have hKE : K ⊓ E₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxK, hxE⟩
      have hx0 : (q ≫ g).hom ⟨x, hxE⟩ = 0 := hxK
      have : (⟨x, hxE⟩ : E₀) = 0 := hg (by simpa using hx0)
      exact congr_arg Subtype.val this
    have hKN : K = N := le_antisymm (hNmax.2 (show K ∈ DisjPoset from hKE) hNK) hNK
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    have hxK : x ∈ K := hy
    rw [hKN] at hxK
    exact (Submodule.Quotient.mk_eq_zero N).mpr hxK
  -- Extend E₀ ↪ J along the mono q : E₀ → J/N using injectivity of J.
  have : Mono q := hq_ess.1
  let φ : ModuleCat.of R (J ⧸ N) ⟶ J :=
    Injective.factorThru (ModuleCat.ofHom E₀.subtype) q
  have hqφ : q ≫ φ = ModuleCat.ofHom E₀.subtype := Injective.comp_factorThru _ _
  have : Mono (ModuleCat.ofHom E₀.subtype) := (ModuleCat.mono_iff_injective _).mpr E₀.subtype_injective
  have : Mono φ := hq_ess.2 φ (by rwa [hqφ])
  let E₁ : Submodule R J := LinearMap.range φ.hom
  have hE₀_le_E₁ : E₀ ≤ E₁ := fun x hx => ⟨q.hom ⟨x, hx⟩, by
    have := congr_arg (fun f : ModuleCat.of R E₀ ⟶ J => f ⟨x, hx⟩) hqφ
    simpa using this⟩
  have hE₁_mem : E₁ ∈ EssPoset := by
    refine ⟨le_trans hE₀_mem.1 hE₀_le_E₁, fun K hKE₁ hKM => ?_⟩
    have hE₀E₁ : ∀ L : Submodule R J, L ≤ E₁ → L ⊓ E₀ = ⊥ → L = ⊥ := by
      intro L hLE₁ hLE₀
      let L' : Submodule R (J ⧸ N) := L.comap φ.hom
      have hL' : L' = ⊥ := by
        have hcomp : Mono (q ≫ ModuleCat.ofHom L'.mkQ) := by
          rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
          intro x hx
          have hxL' : q.hom x ∈ L' := (Submodule.Quotient.mk_eq_zero L').mp hx
          have hxL : φ.hom (q.hom x) ∈ L := hxL'
          have hxq : φ.hom (q.hom x) = (x : J) := by
            have := congr_arg (fun f : ModuleCat.of R E₀ ⟶ J => f x) hqφ
            simpa using this
          rw [hxq] at hxL
          have : (x : J) ∈ L ⊓ E₀ := ⟨hxL, x.2⟩
          rw [hLE₀] at this
          exact Subtype.ext this
        have hmonoL' : Mono (ModuleCat.ofHom L'.mkQ) := hq_ess.2 _ hcomp
        have hinjL' : Function.Injective L'.mkQ := (ModuleCat.mono_iff_injective _).mp hmonoL'
        rw [Submodule.eq_bot_iff]
        intro y hy
        exact hinjL' (by simp [(Submodule.Quotient.mk_eq_zero L').mpr hy])
      rw [Submodule.eq_bot_iff]
      intro x hxL
      obtain ⟨y, rfl⟩ := hLE₁ hxL
      have hy : y ∈ L' := hxL
      rw [hL'] at hy
      simp [show y = 0 from hy]
    have hinf_E₀ : (K ⊓ E₀) ⊓ M = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y ⟨⟨hyK, _⟩, hyM⟩
      have : y ∈ K ⊓ M := ⟨hyK, hyM⟩
      rwa [hKM] at this
    have hKE₀ : K ⊓ E₀ = ⊥ := hE₀_mem.2 (K ⊓ E₀) inf_le_right hinf_E₀
    exact hE₀E₁ K hKE₁ hKE₀
  have hE₁_eq : E₁ = E₀ := le_antisymm (hmax.2 hE₁_mem hE₀_le_E₁) hE₀_le_E₁
  have hq_surj : Function.Surjective q.hom := by
    intro y
    have hy : φ.hom y ∈ E₀ := by rw [← hE₁_eq]; exact ⟨y, rfl⟩
    refine ⟨⟨φ.hom y, hy⟩, ?_⟩
    apply (ModuleCat.mono_iff_injective φ).mp inferInstance
    have := congr_arg (fun f : ModuleCat.of R E₀ ⟶ J => f ⟨φ.hom y, hy⟩) hqφ
    simpa using this
  have hq_iso : IsIso q := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(ModuleCat.mono_iff_injective q).mp hq_ess.1, hq_surj⟩
  let r : J ⟶ ModuleCat.of R E₀ := ModuleCat.ofHom N.mkQ ≫ inv q
  have hsr : ModuleCat.ofHom E₀.subtype ≫ r = 𝟙 (ModuleCat.of R E₀) := by
    change ModuleCat.ofHom E₀.subtype ≫ ModuleCat.ofHom N.mkQ ≫ inv q = 𝟙 _
    have : ModuleCat.ofHom E₀.subtype ≫ ModuleCat.ofHom N.mkQ = q := rfl
    rw [← Category.assoc, this, IsIso.hom_inv_id]
  have hE₀_inj : Injective (ModuleCat.of R E₀) := by
    refine ⟨fun {X Y} g f hf => ?_⟩
    refine ⟨Injective.factorThru (g ≫ ModuleCat.ofHom E₀.subtype) f ≫ r, ?_⟩
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, hsr, Category.comp_id]
  let ιLin : S →ₗ[R] E₀ :=
    { toFun := fun x => ⟨j.hom x, hE₀_mem.1 ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun a x => Subtype.ext (map_smul _ _ _) }
  let ι : S ⟶ ModuleCat.of R E₀ := ModuleCat.ofHom ιLin
  have hι_ess : IsEssentialMono ι := by
    have hinj : Function.Injective ι.hom := fun x y hxy =>
      (ModuleCat.mono_iff_injective j).mp hjmono (by exact congr_arg Subtype.val hxy)
    refine ⟨(ModuleCat.mono_iff_injective _).mpr hinj, fun {Z} g hg => ?_⟩
    rw [ModuleCat.mono_iff_injective] at hg ⊢
    rw [← LinearMap.ker_eq_bot]
    let K : Submodule R J := (LinearMap.ker g.hom).map E₀.subtype
    have hKE₀ : K ≤ E₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hKM : K ⊓ M = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨⟨x, hxker, rfl⟩, ⟨s, hs⟩⟩
      have hxs : ι.hom s = x := Subtype.ext (by exact hs)
      have h0 : g.hom (ι.hom s) = 0 := by rwa [hxs]
      have hs0 : s = 0 := hg (by simpa using h0)
      simpa [hs0] using hs.symm
    have hKbot : K = ⊥ := hE₀_mem.2 K hKE₀ hKM
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxK : (x : J) ∈ K := ⟨x, hx, rfl⟩
    rw [hKbot] at hxK
    exact Subtype.ext hxK
  exact ⟨ModuleCat.of R E₀, ι, hE₀_inj, hι_ess⟩

theorem exists_minimalInjectiveResolution [EnoughInjectives (ModuleCat.{u} R)]
    (Z : ModuleCat.{u} R) :
    ∃ (I : InjectiveResolution Z), IsMinimalInjectiveResolution I := by
  classical
  let hullOf : ∀ X : ModuleCat.{u} R,
      Σ (E : ModuleCat.{u} R), { f : X ⟶ E // Injective E ∧ IsEssentialMono f } :=
    fun X =>
      let h := exists_injectiveHull X
      ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩
  let build : ℕ → Σ (X Y : ModuleCat.{u} R), (X ⟶ Y) := fun n =>
    Nat.rec
      ⟨Z, (hullOf Z).1, (hullOf Z).2.1⟩
      (fun _ p =>
        ⟨p.2.1, (hullOf (cokernel p.2.2)).1, cokernel.π p.2.2 ≫ (hullOf (cokernel p.2.2)).2.1⟩)
      n
  let X : ℕ → ModuleCat.{u} R := fun n => (build n).2.1
  let d : ∀ n : ℕ, X n ⟶ X (n + 1) := fun n => (build (n + 1)).2.2
  have hX_inj : ∀ n : ℕ, Injective (X n) := fun n => by
    cases n with
    | zero => exact (hullOf Z).2.2.1
    | succ k => exact (hullOf (cokernel (build k).2.2)).2.2.1
  have hι_ess : IsEssentialMono (build 0).2.2 := (hullOf Z).2.2.2
  have hcomp_zero : ∀ n : ℕ, d n ≫ d (n + 1) = 0 := fun n => by
    change (cokernel.π (build n).2.2 ≫ (hullOf _).2.1) ≫
      (cokernel.π (build (n + 1)).2.2 ≫ (hullOf _).2.1) = 0
    have h0 : (build (n + 1)).2.2 ≫ cokernel.π (build (n + 1)).2.2 = 0 := cokernel.condition _
    rw [← Category.assoc,
      show (cokernel.π (build n).2.2 ≫ (hullOf _).2.1) = (build (n + 1)).2.2 from rfl,
      h0, zero_comp]
  have hι_d0 : (build 0).2.2 ≫ d 0 = 0 := by
    change (build 0).2.2 ≫ (cokernel.π (build 0).2.2 ≫ (hullOf _).2.1) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  -- Helper: if g : B ⟶ C is a cokernel of f : A ⟶ B and h : C ⟶ D is mono,
  -- then ShortComplex.mk f (g ≫ h) is exact.
  have coker_exact_mono : ∀ {A B D : ModuleCat.{u} R} (f : A ⟶ B) (h : cokernel f ⟶ D)
      (_ : Mono h) (hz : f ≫ (cokernel.π f ≫ h) = 0),
      (ShortComplex.mk f (cokernel.π f ≫ h) hz).Exact := by
    intro A B D f h hh hz
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
    rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
    intro x hx
    exact hS x ((ModuleCat.mono_iff_injective h).mp hh (by simpa using hx))
  have hexact_0 : (ShortComplex.mk (build 0).2.2 (d 0) hι_d0).Exact :=
    coker_exact_mono (build 0).2.2 (hullOf _).2.1 (hullOf _).2.2.2.1 hι_d0
  have hexact_succ : ∀ n : ℕ, (ShortComplex.mk (d n) (d (n + 1)) (hcomp_zero n)).Exact := fun n =>
    coker_exact_mono (build (n + 1)).2.2 (hullOf _).2.1 (hullOf _).2.2.2.1 (hcomp_zero n)
  -- Helper: kernel.ι (cokernel.π f ≫ h) is isomorphic to the essential mono h' when f = π' ≫ h'
  -- (or to f itself when f is mono).
  have hker_ess_mono : ∀ {A B D : ModuleCat.{u} R} (f : A ⟶ B) (hf : IsEssentialMono f)
      (h : cokernel f ⟶ D) (hh : Mono h),
      IsEssentialMono (kernel.ι (cokernel.π f ≫ h)) := by
    intro A B D f hf h hh
    have hfac : f ≫ (cokernel.π f ≫ h) = 0 := by
      rw [← Category.assoc, cokernel.condition, zero_comp]
    have hS : (ShortComplex.mk f (cokernel.π f ≫ h) hfac).Exact :=
      coker_exact_mono f h hh hfac
    let u : A ⟶ kernel (cokernel.π f ≫ h) := kernel.lift _ f hfac
    have hu_iso : IsIso u := by
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro x y hxy
        have h1 : (kernel.ι (cokernel.π f ≫ h)).hom (u.hom x) =
            (kernel.ι (cokernel.π f ≫ h)).hom (u.hom y) := congr_arg _ hxy
        have hιu : u ≫ kernel.ι (cokernel.π f ≫ h) = f := kernel.lift_ι _ _ _
        have h2 : f.hom x = f.hom y := by
          simpa [← hιu] using h1
        exact (ModuleCat.mono_iff_injective f).mp hf.1 h2
      · intro k
        have hk0 : (cokernel.π f ≫ h).hom ((kernel.ι (cokernel.π f ≫ h)).hom k) = 0 := by
          have := congr_arg (fun φ : kernel (cokernel.π f ≫ h) ⟶ D => φ k)
            (kernel.condition (cokernel.π f ≫ h))
          exact this
        obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS _ hk0
        refine ⟨a, (ModuleCat.mono_iff_injective (kernel.ι _)).mp inferInstance ?_⟩
        have hιu : u ≫ kernel.ι (cokernel.π f ≫ h) = f := kernel.lift_ι _ _ _
        have h1 : (kernel.ι (cokernel.π f ≫ h)).hom (u.hom a) = f.hom a :=
          congr_arg (fun φ : A ⟶ B => φ a) hιu
        exact h1.trans ha
    have := hu_iso
    have heq : kernel.ι (cokernel.π f ≫ h) = inv u ≫ f := by
      rw [IsIso.eq_inv_comp, kernel.lift_ι]
    rw [heq]
    exact isEssentialMono_iso_comp (asIso (inv u)) hf
  have hker_ess_epi : ∀ {A B C D : ModuleCat.{u} R} (p : A ⟶ B) (_ : Epi p)
      (f' : B ⟶ C) (hf' : IsEssentialMono f')
      (h : cokernel (p ≫ f') ⟶ D) (hh : Mono h),
      IsEssentialMono (kernel.ι (cokernel.π (p ≫ f') ≫ h)) := by
    intro A B C D p hp f' hf' h hh
    have hfac : f' ≫ (cokernel.π (p ≫ f') ≫ h) = 0 := by
      have h1 : p ≫ (f' ≫ cokernel.π (p ≫ f')) = 0 := by
        rw [← Category.assoc, cokernel.condition]
      have h2 : f' ≫ cokernel.π (p ≫ f') = 0 := (cancel_epi p).mp (by simpa using h1)
      rw [← Category.assoc, h2, zero_comp]
    let u : B ⟶ kernel (cokernel.π (p ≫ f') ≫ h) := kernel.lift _ f' hfac
    have hS : (ShortComplex.mk (p ≫ f') (cokernel.π (p ≫ f')) (cokernel.condition _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    have hu_iso : IsIso u := by
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro x y hxy
        have h1 : (kernel.ι (cokernel.π (p ≫ f') ≫ h)).hom (u.hom x) =
            (kernel.ι (cokernel.π (p ≫ f') ≫ h)).hom (u.hom y) := congr_arg _ hxy
        have hιu : u ≫ kernel.ι (cokernel.π (p ≫ f') ≫ h) = f' := kernel.lift_ι _ _ _
        have h2 : f'.hom x = f'.hom y := by
          simpa [← hιu] using h1
        exact (ModuleCat.mono_iff_injective f').mp hf'.1 h2
      · intro k
        have hk0 : (cokernel.π (p ≫ f') ≫ h).hom
            ((kernel.ι (cokernel.π (p ≫ f') ≫ h)).hom k) = 0 := by
          have := congr_arg (fun φ : kernel (cokernel.π (p ≫ f') ≫ h) ⟶ D => φ k)
            (kernel.condition (cokernel.π (p ≫ f') ≫ h))
          exact this
        have hπ0 : (cokernel.π (p ≫ f')).hom ((kernel.ι (cokernel.π (p ≫ f') ≫ h)).hom k) = 0 :=
          (ModuleCat.mono_iff_injective h).mp hh (by simpa using hk0)
        obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS _ hπ0
        refine ⟨p.hom a, (ModuleCat.mono_iff_injective (kernel.ι _)).mp inferInstance ?_⟩
        have hιu : u ≫ kernel.ι (cokernel.π (p ≫ f') ≫ h) = f' := kernel.lift_ι _ _ _
        have h1 : (kernel.ι (cokernel.π (p ≫ f') ≫ h)).hom (u.hom (p.hom a)) =
            f'.hom (p.hom a) :=
          congr_arg (fun φ : B ⟶ C => φ (p.hom a)) hιu
        exact h1.trans ha
    have := hu_iso
    have heq : kernel.ι (cokernel.π (p ≫ f') ≫ h) = inv u ≫ f' := by
      rw [IsIso.eq_inv_comp, kernel.lift_ι]
    rw [heq]
    exact isEssentialMono_iso_comp (asIso (inv u)) hf'
  have hker_ess : ∀ n : ℕ, IsEssentialMono (kernel.ι (d n)) := fun n => by
    cases n with
    | zero => exact hker_ess_mono (build 0).2.2 hι_ess (hullOf _).2.1 (hullOf _).2.2.2.1
    | succ k =>
      exact hker_ess_epi (cokernel.π (build k).2.2) inferInstance
        (hullOf (cokernel (build k).2.2)).2.1 (hullOf (cokernel (build k).2.2)).2.2.2
        (hullOf _).2.1 (hullOf _).2.2.2.1
  let cpx : CochainComplex (ModuleCat.{u} R) ℕ :=
    CochainComplex.of X d hcomp_zero
  have hcpx_d : ∀ n : ℕ, cpx.d n (n + 1) = d n := fun n => by
    change CochainComplex.of.d X d n (n + 1) = d n
    simp [CochainComplex.of.d]
  let ι : (CochainComplex.single₀ (ModuleCat.{u} R)).obj Z ⟶ cpx :=
    (CochainComplex.fromSingle₀Equiv cpx Z).symm ⟨(build 0).2.2, by
      change (build 0).2.2 ≫ cpx.d 0 (0 + 1) = 0
      rw [hcpx_d 0]
      exact hι_d0⟩
  have hι_f0 : ι.f 0 = (build 0).2.2 := by
    change ((CochainComplex.fromSingle₀Equiv cpx Z).symm ⟨(build 0).2.2, _⟩).f 0 = _
    simp
  have hquasi : QuasiIso ι := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hexact_0, hι_ess.1⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · simp [hι_f0]; rfl
        · simp [hcpx_d]; show 𝟙 (X 0) ≫ d 0 = d 0 ≫ 𝟙 (X 1); simp
      all_goals rfl
    | succ k =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ k (k + 1) (k + 2) (by simp) (by simp)]
        have hS := hexact_succ k
        have hiso : cpx.sc' k (k + 1) (k + 2) ≅ ShortComplex.mk (d k) (d (k + 1)) (hcomp_zero k) := by
          refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
          · simp [hcpx_d]; show 𝟙 (X k) ≫ d k = d k ≫ 𝟙 (X (k + 1)); simp
          · simp [hcpx_d]; show 𝟙 (X (k + 1)) ≫ d (k + 1) = d (k + 1) ≫ 𝟙 (X (k + 2)); simp
        exact (ShortComplex.exact_iff_of_iso hiso).2 hS
      · apply CochainComplex.exactAt_succ_single_obj⟩
  let I : InjectiveResolution Z :=
    { cocomplex := cpx
      ι := ι
      injective := fun n => by simpa [cpx] using hX_inj n
      quasiIso := hquasi }
  refine ⟨I, ?_, ?_⟩
  · simpa [I, hι_f0] using hι_ess
  · intro n
    have hd : I.cocomplex.d n (n + 1) = d n := hcpx_d n
    exact (by
      have h := hker_ess n
      let hker_iso : kernel (I.cocomplex.d n (n + 1)) ≅ kernel (d n) :=
        kernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simp [hd])
      have hcomm : kernel.ι (I.cocomplex.d n (n + 1)) = hker_iso.hom ≫ kernel.ι (d n) := by
        simp [hker_iso]
      rw [hcomm]
      exact isEssentialMono_iso_comp hker_iso h)

end ModuleCatHull

section ExtHelpers
variable {C : Type*} [Category C] [Abelian C]
def IsSimpleObj (S : C) : Prop :=
  ¬ IsZero S ∧
  (∀ {Y : C} (f : S ⟶ Y), f ≠ 0 → Mono f) ∧
  (∀ {T : C} (g : T ⟶ S), Mono g → g ≠ 0 → IsIso g)

lemma factors_through_of_isEssentialMono {S K Y : C} (hS : IsSimpleObj S)
    {k : K ⟶ Y} (hk : IsEssentialMono k) (f : S ⟶ Y) :
    ∃ g : S ⟶ K, g ≫ k = f := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  have : Mono f := hS.2.1 f hf
  have : Mono k := hk.1
  let π : Y ⟶ cokernel f := cokernel.π f
  have hker_nz : ¬ IsZero (pullback k f) := by
    intro hP
    have hmono : Mono (k ≫ π) := by
      refine Preadditive.mono_of_cancel_zero _ (fun w hw => ?_)
      have hwf : (w ≫ k) ≫ π = 0 := by simpa [Category.assoc] using hw
      let u : _ ⟶ S := Abelian.monoLift f (w ≫ k) hwf
      have hu : u ≫ f = w ≫ k := Abelian.monoLift_comp f (w ≫ k) hwf
      let t : _ ⟶ pullback k f := pullback.lift w u hu.symm
      have ht : t ≫ pullback.fst k f = w := pullback.lift_fst w u hu.symm
      rw [← ht, hP.eq_of_tgt t 0, Limits.zero_comp]
    have : Mono π := hk.2 π hmono
    have : Epi π := inferInstance
    have : IsIso π := isIso_of_mono_of_epi π
    exact hf ((cancel_mono π).mp (by simp [π]))
  have : Mono (pullback.snd k f) := pullback.snd_of_mono
  have hne : pullback.snd k f ≠ 0 := by
    intro h0
    apply hker_nz
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (pullback.snd k f)).mp (by simp [h0])
  have : IsIso (pullback.snd k f) := hS.2.2 (pullback.snd k f) inferInstance hne
  refine ⟨inv (pullback.snd k f) ≫ pullback.fst k f, ?_⟩
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem subsingleton_hom_minimalInjectiveResolution
    {Y S : C} [HasExt C]
    (I : InjectiveResolution Y) (hI : IsMinimalInjectiveResolution I)
    (hS : IsSimpleObj S)
    (hExt : ∀ n : ℕ, Subsingleton (Abelian.Ext S Y n)) :
    ∀ n : ℕ, Subsingleton (S ⟶ I.cocomplex.X n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun f₁ f₂ => ?_⟩
    have hzero : ∀ f : S ⟶ I.cocomplex.X 0, f = 0 := fun f => by
      obtain ⟨g, hg⟩ := factors_through_of_isEssentialMono hS hI.1 f
      have := hExt 0
      have hg0 : g = 0 :=
        (Abelian.Ext.homEquiv₀ (X := S) (Y := Y)).symm.injective (Subsingleton.elim _ _)
      rw [← hg, hg0, Limits.zero_comp]
    rw [hzero f₁, hzero f₂]
  | succ p ih =>
    refine ⟨fun f₁ f₂ => ?_⟩
    have hzero : ∀ f : S ⟶ I.cocomplex.X (p + 1), f = 0 := fun f => by
      obtain ⟨g, hg⟩ := factors_through_of_isEssentialMono hS (hI.2 (p + 1)) f
      have hcoc : f ≫ I.cocomplex.d (p + 1) (p + 2) = 0 := by
        rw [← hg, Category.assoc, kernel.condition, Limits.comp_zero]
      have := hExt (p + 1)
      have heq0 : I.extMk f (p + 2) rfl hcoc = 0 := Subsingleton.elim _ _
      obtain ⟨h, hh⟩ := (I.extMk_eq_zero_iff f (p + 2) rfl hcoc p rfl).mp heq0
      have hh0 : h = 0 := @Subsingleton.elim _ ih h 0
      rw [← hh, hh0, Limits.zero_comp]
    rw [hzero f₁, hzero f₂]

theorem indecomposable_of_isEssentialMono_simple
    {S E : C} (hS : IsSimpleObj S) {ι : S ⟶ E} (hι : IsEssentialMono ι) :
    Indecomposable E := by
  have : Mono ι := hι.1
  constructor
  · intro hE
    apply hS.1
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono ι).mp (by simp [hE.eq_of_tgt ι 0])
  · intro Y Z e
    have : Mono (ι ≫ e.hom) := mono_comp _ _
    by_cases h1 : ι ≫ e.hom ≫ biprod.fst = 0
    · left
      have h2 : ι ≫ e.hom ≫ biprod.snd ≠ 0 := by
        intro h20
        have hcomp : ι ≫ e.hom = 0 := biprod.hom_ext _ _ (by simpa [Category.assoc] using h1)
          (by simpa [Category.assoc] using h20)
        apply hS.1
        rw [IsZero.iff_id_eq_zero]
        exact (cancel_mono (ι ≫ e.hom)).mp (by simp [hcomp])
      have : Mono (ι ≫ e.hom ≫ biprod.snd) := hS.2.1 _ h2
      have : Mono (e.hom ≫ biprod.snd) := hι.2 (e.hom ≫ biprod.snd) inferInstance
      rw [IsZero.iff_id_eq_zero]
      have h0 : biprod.inl ≫ e.inv = 0 := (cancel_mono (e.hom ≫ biprod.snd)).mp (by
        simp [Category.assoc])
      exact (cancel_mono (biprod.inl : Y ⟶ Y ⊞ Z)).mp (by
        simpa [Category.assoc] using (cancel_mono e.inv).mp (by simpa using h0))
    · right
      have : Mono (ι ≫ e.hom ≫ biprod.fst) := hS.2.1 _ h1
      have : Mono (e.hom ≫ biprod.fst) := hι.2 (e.hom ≫ biprod.fst) inferInstance
      rw [IsZero.iff_id_eq_zero]
      have h0 : biprod.inr ≫ e.inv = 0 := (cancel_mono (e.hom ≫ biprod.fst)).mp (by
        simp [Category.assoc])
      exact (cancel_mono (biprod.inr : Z ⟶ Y ⊞ Z)).mp (by
        simpa [Category.assoc] using (cancel_mono e.inv).mp (by simpa using h0))

theorem not_exists_splitMono_minimalInjectiveResolution
    {Y S E : C} (I : InjectiveResolution Y)
    (hS : IsSimpleObj S) {ι : S ⟶ E} [Mono ι]
    (hSub : ∀ n : ℕ, Subsingleton (S ⟶ I.cocomplex.X n)) :
    ¬ ∃ (n : ℕ) (f : E ⟶ I.cocomplex.X n), IsSplitMono f := by
  rintro ⟨n, f, hf⟩
  have : Mono f := hf.mono
  have : Mono (ι ≫ f) := mono_comp _ _
  have h0 : ι ≫ f = 0 := @Subsingleton.elim _ (hSub n) (ι ≫ f) 0
  apply hS.1
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_mono (ι ≫ f)).mp (by simp [h0])

end ExtHelpers
end OMA.Mo436248Bridge

namespace OMA.Mo436248Bridge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u

-- 若简单右模 S 满足所有 Extⁿ(S,R) = 0，则其内射包不会是任一项的直和因子。
-- 下文用投射解消的短正合列逐次降维，延拓条件处理 Ext¹。
section Shift
variable {C : Type*} [Category C] [Abelian C] [HasExt C]

theorem shiftStep {X P Y Z : C} (f : X ⟶ P) (g : P ⟶ Y) (w : f ≫ g = 0)
    (ex : (ShortComplex.mk f g w).ShortExact) (hp : Projective P)
    (lift : ∀ h : X ⟶ Z, ∃ k : P ⟶ Z, f ≫ k = h) (n : ℕ)
    (ih : n ≠ 0 → ∀ z : Ext X Z n, z = 0) (z : Ext Y Z (n+1)) : z = 0 := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ ex Z z
    (Ext.eq_zero_of_projective (P := P) _) (n₀ := n) (by omega)
  rw [← hy]
  change Ext X Z n at y
  cases n with
  | succ n => rw [ih (by omega) y, Ext.comp_zero]
  | zero =>
    obtain ⟨l, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    obtain ⟨k, rfl⟩ := lift l
    change ex.extClass.comp (Ext.mk₀ (f ≫ k)) _ = 0
    rw [← Ext.mk₀_comp_mk₀]
    exact ex.extClass_comp_assoc (Ext.mk₀ k)

end Shift

theorem exclusion (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (S : ModuleCat.{u} Rᵐᵒᵖ) [Simple S]
    (h : ∀ [HasExt.{u} (ModuleCat.{u} Rᵐᵒᵖ)] (n : ℕ),
       Subsingleton (Ext S (ModuleCat.of Rᵐᵒᵖ R) n)) :
    ¬ (type_of% @OMA.S_mo_436248.main.{u}) := by
  intro H
  have hS : IsSimpleObj S :=
    ⟨Simple.not_isZero _, fun f hf => mono_of_nonzero_from_simple hf,
      fun g hg hn => isIso_of_mono_of_nonzero hn⟩
  have : HasExt.{u} (ModuleCat.{u} Rᵐᵒᵖ) := hasExt_of_enoughInjectives _
  obtain ⟨I, m⟩ := exists_minimalInjectiveResolution (ModuleCat.of Rᵐᵒᵖ R)
  obtain ⟨E, j, hj, ej⟩ := exists_injectiveHull S
  have : Mono j := ej.1
  exact not_exists_splitMono_minimalInjectiveResolution I hS (ι := j)
    (subsingleton_hom_minimalInjectiveResolution I m hS h)
    (H R I m E hj (indecomposable_of_isEssentialMono_simple hS ej))

end OMA.Mo436248Bridge

namespace OMA.Mo436248Bridge
open CategoryTheory CategoryTheory.Abelian
universe u

theorem criterion (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (S : ModuleCat.{u} Rᵐᵒᵖ) [Simple S]
    (h0 : ∀ g : S ⟶ ModuleCat.of Rᵐᵒᵖ R, g = 0)
    (D : ModuleCat.{u} Rᵐᵒᵖ → Prop) (hD : D S)
    (step : ∀ Y, D Y → ∃ X P : ModuleCat.{u} Rᵐᵒᵖ, ∃ (f : X ⟶ P) (g : P ⟶ Y)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧ Projective P ∧
      (∀ h : X ⟶ ModuleCat.of Rᵐᵒᵖ R, ∃ k : P ⟶ ModuleCat.of Rᵐᵒᵖ R, f ≫ k = h) ∧ D X) :
    ¬ (type_of% @OMA.S_mo_436248.main.{u}) := by
  apply exclusion R S
  intro inst n
  let Z := ModuleCat.of Rᵐᵒᵖ R
  refine subsingleton_of_forall_eq 0 ?_
  cases n with
  | zero =>
    intro e
    obtain ⟨l, rfl⟩ := Ext.addEquiv₀.symm.surjective e
    rw [h0 l, map_zero]
  | succ n =>
    suffices ∀ Y, D Y → ∀ e : Ext Y Z (n+1), e = 0 from this S hD
    induction n with
    | zero =>
      intro Y hY
      obtain ⟨X,P,f,g,w,ex,hp,hl,_⟩ := step Y hY
      exact shiftStep f g w ex hp hl 0 (fun h => (h rfl).elim)
    | succ n ih =>
      intro Y hY
      obtain ⟨X,P,f,g,w,ex,hp,hl,hX⟩ := step Y hY
      exact shiftStep f g w ex hp hl _ (fun _ => ih X hX)

end OMA.Mo436248Bridge

noncomputable section
namespace Orbit
universe u
variable {D : Type u} [Ring D]

-- 写作 a + εb，其中 ε² = 0，aε = εs(a)。
structure Pair (s : D ≃+* D) where
  a : D
  b : D

namespace Pair
variable {s : D ≃+* D}

def eqv : Pair s ≃ D × D where
  toFun x := (x.a,x.b)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma ext {x y : Pair s} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  eqv.injective (Prod.ext ha hb)

instance : AddCommGroup (Pair s) := eqv.addCommGroup
instance : One (Pair s) := ⟨⟨1,0⟩⟩
instance : Mul (Pair s) := ⟨fun x y => ⟨x.a*y.a,x.b*y.a + s x.a*y.b⟩⟩

@[simp] lemma a_zero : (0 : Pair s).a = 0 := rfl
@[simp] lemma b_zero : (0 : Pair s).b = 0 := rfl
@[simp] lemma a_one : (1 : Pair s).a = 1 := rfl
@[simp] lemma b_one : (1 : Pair s).b = 0 := rfl
@[simp] lemma a_add (x y : Pair s) : (x+y).a = x.a+y.a := rfl
@[simp] lemma b_add (x y : Pair s) : (x+y).b = x.b+y.b := rfl
@[simp] lemma a_neg (x : Pair s) : (-x).a = -x.a := rfl
@[simp] lemma b_neg (x : Pair s) : (-x).b = -x.b := rfl
@[simp] lemma a_mul (x y : Pair s) : (x*y).a = x.a*y.a := rfl
@[simp] lemma b_mul (x y : Pair s) : (x*y).b = x.b*y.a + s x.a*y.b := rfl

instance : Ring (Pair s) where
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  mul_assoc x y z := by apply ext <;> simp [mul_assoc, mul_add, add_mul, add_assoc]
  left_distrib x y z := by apply ext <;> simp [mul_add]; abel
  right_distrib x y z := by apply ext <;> simp [add_mul]; abel
  mul_zero x := by apply ext <;> simp
  zero_mul x := by apply ext <;> simp

def c (s : D ≃+* D) : D →+* Pair s where
  toFun d := ⟨d,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := ext rfl (zero_add _).symm
  map_mul' _ _ := by apply ext <;> simp

def d (s : D ≃+* D) : Pair s := ⟨0,1⟩

@[simp] lemma ca (x : D) : (c s x).a = x := rfl
@[simp] lemma cb (x : D) : (c s x).b = 0 := rfl
@[simp] lemma da : (d s).a = 0 := rfl
@[simp] lemma db : (d s).b = 1 := rfl
lemma dec (x : Pair s) : x = c s x.a + d s * c s x.b := by apply ext <;> simp

end Pair

section Mat
variable {B : Type u} [Ring B]
abbrev Row (B : Type u) := Bool → B
abbrev Mat (B : Type u) := Matrix Bool Bool B

-- 反例环由保持两列格子的 2 × 2 矩阵组成。以行向量右乘矩阵来表示右模。
def tab (f : Bool → AddSubgroup B) : Subring (Mat B) where
  carrier r := ∀ i j, ∀ x ∈ f j, r i j * x ∈ f i
  add_mem' := by
    intro a b ha hb i j x hx
    rw [Matrix.add_apply,add_mul]
    exact (f i).add_mem (ha i j x hx) (hb i j x hx)
  neg_mem' := by
    intro a ha i j x hx
    rw [Matrix.neg_apply, neg_mul]
    exact (f i).neg_mem (ha i j x hx)
  zero_mem' := by intro i j x hx; simp
  one_mem' := by
    intro i j x hx
    by_cases h : i = j
    · subst j; simpa
    · simp [Matrix.one_apply_ne h]
  mul_mem' := by
    intro a b ha hb i j x hx
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact (f i).sum_mem fun k _ => by rw [mul_assoc]; exact ha i k _ (hb k j x hx)

variable (f : Bool → AddSubgroup B)
abbrev E := (tab f)ᵐᵒᵖ
open MulOpposite Matrix

def rowSpace (L : AddSubgroup B) : AddSubgroup (Row B) where
  carrier r := ∀ i, ∀ x ∈ f i, r i * x ∈ L
  add_mem' := by
    intro a b ha hb i x hx
    rw [Pi.add_apply,add_mul]
    exact L.add_mem (ha i x hx) (hb i x hx)
  neg_mem' := by
    intro a ha i x hx
    rw [Pi.neg_apply,neg_mul]
    exact L.neg_mem (ha i x hx)
  zero_mem' := by intro i x hx; simp

abbrev H (L : AddSubgroup B) := ↥(rowSpace f L)
variable {f} {L M N : AddSubgroup B}

instance rowMod : Module (E f) (H f L) where
  smul a x := ⟨vecMul x.val a.unop.val, by
    intro i y hy
    rw [vecMul, dotProduct, Finset.sum_mul]
    exact L.sum_mem fun k _ => by rw [mul_assoc]; exact x.property k _ (a.unop.property k i y hy)⟩
  one_smul x := Subtype.ext (vecMul_one _)
  mul_smul a b x := Subtype.ext (vecMul_vecMul x.val b.unop.val a.unop.val).symm
  smul_zero a := Subtype.ext (zero_vecMul a.unop.val)
  smul_add a x y := Subtype.ext (add_vecMul a.unop.val x.val y.val)
  add_smul a b x := Subtype.ext (vecMul_add a.unop.val b.unop.val x.val)
  zero_smul x := Subtype.ext (vecMul_zero x.val)

lemma smul_coe (a : E f) (x : H f L) (i : Bool) :
    (a • x).val i = ∑ k, x.val k * a.unop.val k i := rfl

def post (f : Bool → AddSubgroup B) (b : B) (h : ∀ x ∈ L, b * x ∈ M) :
    H f L →ₗ[E f] H f M where
  toFun x := ⟨fun i => b * x.val i, fun i y hy => by rw [mul_assoc]; exact h _ (x.property i y hy)⟩
  map_add' x y := Subtype.ext (funext fun i => mul_add b (x.val i) (y.val i))
  map_smul' a x := by
    apply Subtype.ext
    funext i
    change b * (a • x).val i = ∑ k, b * x.val k * a.unop.val k i
    rw [smul_coe,Finset.mul_sum]
    simp [mul_assoc]

def pick (f : Bool → AddSubgroup B) (i : Bool) : tab f →ₗ[E f] H f (f i) where
  toFun a := ⟨fun j => a.val i j, a.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pushRow (f : Bool → AddSubgroup B) (i : Bool) (L : AddSubgroup B)
    (h : L ≤ f i) : H f L →ₗ[E f] tab f where
  toFun x := ⟨Matrix.of fun j k => if j = i then x.val k else 0, by
    intro j k y hy
    by_cases e : j = i
    · subst j; simpa using h (x.property k y hy)
    · simp [e]⟩
  map_add' x y := by
    apply Subtype.ext; ext j k
    by_cases e : j = i <;> simp [e]
  map_smul' a x := by
    apply Subtype.ext; ext j k
    change (if j = i then (a • x).val k else 0) =
      ∑ l, (if j = i then x.val l else 0) * a.unop.val l k
    by_cases e : j = i <;> simp [e,smul_coe]

lemma projective_row (i : Bool) : Module.Projective (E f) (H f (f i)) := by
  have : Module.Projective (E f) (tab f) :=
    Module.Projective.of_equiv (MulOpposite.opLinearEquiv (tab f)ᵐᵒᵖ).symm
  apply Module.Projective.of_split (pushRow f i (f i) le_rfl) (pick f i)
  ext x j
  exact if_pos rfl

def atCol (f : Bool → AddSubgroup B) (j : Bool) (b : B)
    (h : ∀ x ∈ f j, b*x ∈ L) : H f L :=
  ⟨fun i => if j = i then b else 0, by
    intro i x hx
    by_cases e : j = i
    · subst i; simpa using h x hx
    · simp [e]⟩

lemma row_nat (g : H f L →ₗ[E f] H f M) (x : H f L) (i : Bool)
    (b : B) (h : ∀ z ∈ f false, b*z ∈ f i) :
    (g (atCol f false (x.val i*b)
      (fun z hz => by rw [mul_assoc]; exact x.property i _ (h z hz)))).val false =
      (g x).val i * b := by
  let a : E f := op (pushRow f i _ le_rfl (atCol f false b h))
  have hs (Z : AddSubgroup B) (z : H f Z) (k : Bool) :
      (a • z).val k = if false = k then z.val i*b else 0 := by
    rw [smul_coe]
    change (∑ l, z.val l * (if l = i then (if false = k then b else 0) else 0)) = _
    cases k <;> simp
  have he : atCol f false (x.val i*b)
      (fun z hz => by rw [mul_assoc]; exact x.property i _ (h z hz)) = a • x :=
    Subtype.ext (funext fun k => (hs _ x k).symm)
  rw [he, map_smul, hs]; simp

theorem represented (g : H f L →ₗ[E f] H f M)
    (h1 : (1 : B) ∈ f false)
    (hr : ∀ z ∈ L, ∀ b ∈ f false, z*b ∈ L)
    (t : Bˣ) (ht : (t : B) ∈ L)
    (clear : ∀ i, ∀ y : B, ∃ b : Bˣ, (∀ z ∈ f false, (b:B)*z ∈ f i) ∧
        ∀ z ∈ f false, y*(b:B)*z ∈ f false) :
    ∃ a : B, (∀ z ∈ L, a*z ∈ M) ∧ ∀ x i, (g x).val i = a * x.val i := by
  let w := atCol f false (t:B) (hr _ ht)
  let a := (g w).val false * ↑t⁻¹
  have hx (x : H f L) (i : Bool) : (g x).val i = a * x.val i := by
    obtain ⟨b,hb,hzb⟩ := clear i (↑t⁻¹ * x.val i)
    have hcol : w.val false * (↑t⁻¹ * x.val i * b) = x.val i * b := by
      change (t:B) * _ = _
      simp [← mul_assoc]
    apply (IsUnit.mul_left_inj b.isUnit).mp
    rw [← row_nat g x i _ hb]
    have e := row_nat g w false _ hzb
    have eq : atCol f false (w.val false * (↑t⁻¹ * x.val i * b))
        (fun z hz => by rw [mul_assoc]; exact w.property false _ (hzb z hz)) =
        atCol f false (x.val i*b)
          (fun z hz => by rw [mul_assoc]; exact x.property i _ (hb z hz)) := by
      apply Subtype.ext; funext k
      simp [atCol,hcol]
    rw [eq] at e
    rw [e]; simp [a, mul_assoc]
  refine ⟨a, ?_, hx⟩
  intro z hz
  let x := atCol f false z (hr _ hz)
  have hh := (g x).property false _ h1
  rw [hx, mul_one] at hh
  exact hh

def pack (g : ∀ i : Bool, H f L →ₗ[E f] H f (f i)) : H f L →ₗ[E f] tab f where
  toFun x := ⟨Matrix.of fun i => (g i x).val, fun i => (g i x).property⟩
  map_add' x y := by apply Subtype.ext; ext i j; simp
  map_smul' a x := by
    apply Subtype.ext; ext i j
    change (g i (a • x)).val j = ∑ k, (g i x).val k * a.unop.val k j
    rw [map_smul,smul_coe]

lemma row_ext_to {X : Type u} [AddCommGroup X] [Module (E f) X]
    {g g' : X →ₗ[E f] tab f} (h : ∀ i x j, (pick f i (g x)).val j = (pick f i (g' x)).val j) :
    g = g' := by
  apply LinearMap.ext; intro x; apply Subtype.ext; ext i j; exact h i x j

lemma proj_frame {L : AddSubgroup B} (u v a b : B)
    (hu : ∀ x ∈ f false, u*x ∈ L) (hv : ∀ x ∈ f false, v*x ∈ L)
    (ha : ∀ x ∈ L, a*x ∈ f false) (hb : ∀ x ∈ L, b*x ∈ f false)
    (hid : u*a + v*b = 1) : Module.Projective (E f) (H f L) := by
  have : Module.Projective (E f) (H f (f false)) := projective_row _
  apply Module.Projective.of_split ((post f a ha).prod (post f b hb))
    ((post f u hu).coprod (post f v hv))
  apply LinearMap.ext; intro x; apply Subtype.ext; funext j
  change u * (a * x.val j) + v * (b * x.val j) = x.val j
  rw [← mul_assoc, ← mul_assoc, ← add_mul, hid, one_mul]

end Mat

section Ladder
open CategoryTheory
variable {B : Type u} [Ring B] {f : Bool → AddSubgroup B}

def Acts (b : B) (X Y : AddSubgroup B) := ∀ x ∈ X, b*x ∈ Y

structure Lattice (f : Bool → AddSubgroup B) (X : AddSubgroup B) : Prop where
  right : ∀ z ∈ X, Acts z (f false) X
  den : ∃ z : Bˣ, (z:B) ∈ X

-- 令 Xₙ = H(Lₙ)，Tₙ = H(Pₙ) ⊕ H(f false)。解消的主体是
-- Xₙ₊₁ → Tₙ → Xₙ，映射分别为 x ↦ (-dx,x) 和 (p,y) ↦ p+dy。
-- 在 n = 0 处保留余核 S。lift 保证向正则模的映射可以延拓。
structure Ladder (f : Bool → AddSubgroup B) where
  d : B
  L : ℕ → AddSubgroup B
  P : ℕ → AddSubgroup B
  init : L 0 = f true
  one : (1 : B) ∈ f false
  clear : ∀ i, ∀ y : B, ∃ b : Bˣ, Acts (b:B) (f false) (f i) ∧ Acts (y*b) (f false) (f false)
  lat : ∀ n, Lattice f (L n)
  lp : ∀ n, Lattice f (P n)
  reg : Lattice f (f false)
  le : ∀ n, P n ≤ L n
  sm : ∀ n, Acts d (f false) (L n)
  le' : ∀ n, L (n+1) ≤ f false
  sm' : ∀ n, Acts d (L (n+1)) (P n)
  ker : ∀ n x, x ∈ f false → d*x ∈ P n → x ∈ L (n+1)
  gen : ∀ n x, x ∈ L n → ∃ p ∈ P n, ∃ y ∈ f false, x = p + d*y
  surj : ∀ n j x, Acts x (f j) (L (n+1)) →
    ∃ p, Acts p (f j) (P (n+1)) ∧ ∃ y, Acts y (f j) (f false) ∧ x = p + d*y
  lift : ∀ n i x, Acts x (L (n+1)) (f i) →
    ∃ a, Acts a (P n) (f i) ∧ ∃ b, Acts b (f false) (f i) ∧ x = -(a*d)+b
  proj : ∀ n, Module.Projective (E f) (H f (P n))

namespace Ladder
variable (w : Ladder f)

abbrev X (n : ℕ) := H f (w.L n)
abbrev T (n : ℕ) := H f (w.P n) × H f (f false)

def fac (n : ℕ) : w.T n →ₗ[E f] w.X n :=
  (post f 1 (L := w.P n) (M := w.L n) (fun x hx => by rw [one_mul]; exact w.le n hx)).coprod
    (post f w.d (w.sm n))

def inc (n : ℕ) : w.X (n+1) →ₗ[E f] w.T n :=
  (-(post f w.d (w.sm' n))).prod
    (post f 1 (L := w.L (n+1)) (M := f false) (fun x hx => by rw [one_mul]; exact w.le' n hx))

lemma fac_val (n : ℕ) (x : w.T n) (j : Bool) :
    (w.fac n x).val j = x.1.val j + w.d * x.2.val j := by
  change 1 * x.1.val j + w.d * x.2.val j = _
  rw [one_mul]

lemma inc_fst (n : ℕ) (x : w.X (n+1)) (j : Bool) :
    (w.inc n x).1.val j = -(w.d * x.val j) := rfl

lemma inc_snd (n : ℕ) (x : w.X (n+1)) (j : Bool) :
    (w.inc n x).2.val j = x.val j := one_mul _

lemma inc_mono (n : ℕ) : Function.Injective (w.inc n) := by
  intro x y h
  apply Subtype.ext; funext j
  rw [← inc_snd w n x j, h, inc_snd]

lemma exactness (n : ℕ) : Function.Exact (w.inc n) (w.fac n) := by
  intro x
  constructor
  · intro h
    have hx (j : Bool) : -(w.d * x.2.val j) = x.1.val j := by
      have e := w.fac_val n x j
      rw [h] at e
      exact (eq_neg_of_add_eq_zero_left e.symm).symm
    let y : w.X (n+1) := ⟨x.2.val, fun j z hz => w.ker n _ (x.2.property j z hz) (by
      rw [← mul_assoc, ← neg_neg (w.d * x.2.val j), hx,neg_mul]
      exact (w.P n).neg_mem (x.1.property j z hz))⟩
    exact ⟨y, Prod.ext (Subtype.ext (funext hx)) (Subtype.ext (funext (w.inc_snd n y)))⟩
  · rintro ⟨y,rfl⟩
    apply Subtype.ext; funext j
    rw [fac_val,inc_fst,inc_snd,neg_add_cancel]; rfl

lemma onto (n : ℕ) : Function.Surjective (w.fac (n+1)) := by
  intro x
  choose a ha b hb he using fun j => w.surj n j _ (x.property j)
  refine ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext (funext fun j => ?_)⟩
  rw [fac_val]; exact (he j).symm

include w in
lemma rep {Z : AddSubgroup B} (hZ : Lattice f Z) (i : Bool)
    (g : H f Z →ₗ[E f] tab f) :
    ∃ a : B, Acts a Z (f i) ∧ ∀ x j, (pick f i (g x)).val j = a * x.val j := by
  obtain ⟨t,ht⟩ := hZ.den
  exact represented ((pick f i).comp g) w.one hZ.right t ht w.clear

lemma extend (n : ℕ) (g : w.X (n+1) →ₗ[E f] tab f) :
    ∃ k : w.T n →ₗ[E f] tab f, k.comp (w.inc n) = g := by
  choose x hx e using fun i => w.rep (w.lat (n+1)) i g
  choose a ha b hb eq using fun i => w.lift n i (x i) (hx i)
  refine ⟨(pack fun i => post f _ (ha i)).coprod (pack fun i => post f _ (hb i)), ?_⟩
  apply row_ext_to
  intro i y j
  rw [e,eq]
  change a i * (w.inc n y).1.val j + b i * (w.inc n y).2.val j = _
  rw [inc_fst,inc_snd,add_mul,neg_mul,mul_assoc,mul_neg]

abbrev K := LinearMap.range (w.fac 0)
abbrev S := w.X 0 ⧸ w.K

lemma extend0 (g : w.K →ₗ[E f] tab f) :
    ∃ k : w.X 0 →ₗ[E f] tab f, k.comp w.K.subtype = g := by
  let h := g.comp (w.fac 0).rangeRestrict
  let u := h.comp (LinearMap.inl (E f) (H f (w.P 0)) (H f (f false)))
  let v := h.comp (LinearMap.inr (E f) (H f (w.P 0)) (H f (f false)))
  choose a ha ea using fun i => w.rep (w.lp 0) i u
  choose b hb eb using fun i => w.rep w.reg i v
  have hv (x : w.T 0) (i j : Bool) :
      (pick f i (h x)).val j = a i * x.1.val j + b i * x.2.val j := by
    have he : h x = u x.1 + v x.2 := by
      dsimp [u,v]; rw [← map_add]; congr 1; ext <;> simp
    rw [he,map_add,← ea,← eb]; rfl
  have hba (i : Bool) : b i = a i * w.d := by
    obtain ⟨t,ht⟩ := (w.lat 1).den
    let y : w.X 1 := atCol f false (t:B) ((w.lat 1).right _ ht)
    have hz : h (w.inc 0 y) = 0 := by
      have : (w.fac 0).rangeRestrict (w.inc 0 y) = 0 :=
        Subtype.ext (((w.exactness 0) _).mpr ⟨y,rfl⟩)
      exact (congrArg g this).trans (map_zero _)
    have e := hv (w.inc 0 y) i false
    rw [hz,map_zero,inc_fst,inc_snd,mul_neg,← mul_assoc] at e
    apply (IsUnit.mul_left_inj t.isUnit).mp
    exact (neg_add_eq_zero.mp e.symm).symm
  have ha' (i : Bool) : Acts (a i) (w.L 0) (f i) := by
    intro x hx
    obtain ⟨p,hp,z,hz,rfl⟩ := w.gen 0 x hx
    rw [mul_add,← mul_assoc,← hba]
    exact (f i).add_mem (ha i _ hp) (hb i _ hz)
  refine ⟨pack fun i => post f _ (ha' i), ?_⟩
  apply row_ext_to
  rintro i ⟨_,x,rfl⟩ j
  change a i * (w.fac 0 x).val j = (pick f i (h x)).val j
  rw [hv,fac_val,hba,mul_add,mul_assoc]

lemma annih (g : w.S →ₗ[E f] tab f) : g = 0 := by
  choose a ha e using fun i => w.rep (w.lat 0) i (g.comp w.K.mkQ)
  obtain ⟨t,ht⟩ := (w.lp 0).den
  let z := atCol f false (t:B) ((w.lp 0).right _ ht)
  have ha0 (i : Bool) : a i = 0 := by
    have h := e i (w.fac 0 (z,0)) false
    rw [LinearMap.comp_apply,show w.K.mkQ (w.fac 0 (z,0)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩,map_zero,map_zero,fac_val] at h
    change (0:B) = a i * ((t:B)+w.d*0) at h
    rw [mul_zero,add_zero] at h
    exact (IsUnit.mul_left_inj t.isUnit).mp (by rw [zero_mul,h])
  apply row_ext_to
  intro i x j
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective w.K x
  change (pick f i ((g.comp w.K.mkQ) y)).val j = _
  rw [e,ha0,zero_mul]; simp

open OMA.Mo436248Bridge

def Admits (R : Type u) [Ring R] (U : ModuleCat.{u} Rᵐᵒᵖ → Prop) (Y : ModuleCat.{u} Rᵐᵒᵖ) :=
    ∃ X P : ModuleCat.{u} Rᵐᵒᵖ, ∃ (f : X ⟶ P) (g : P ⟶ Y)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧ Projective P ∧
      (∀ h : X ⟶ ModuleCat.of Rᵐᵒᵖ R, ∃ k : P ⟶ ModuleCat.of Rᵐᵒᵖ R, f ≫ k = h) ∧ U X

lemma admitsOf {R : Type u} [Ring R] {U : ModuleCat.{u} Rᵐᵒᵖ → Prop}
    {X P Y : Type u} [AddCommGroup X] [AddCommGroup P] [AddCommGroup Y]
    [Module Rᵐᵒᵖ X] [Module Rᵐᵒᵖ P] [Module Rᵐᵒᵖ Y]
    (a : X →ₗ[Rᵐᵒᵖ] P) (b : P →ₗ[Rᵐᵒᵖ] Y)
    (ha : Function.Injective a) (hb : Function.Surjective b) (ex : Function.Exact a b)
    (hp : Module.Projective Rᵐᵒᵖ P)
    (he : ∀ g : X →ₗ[Rᵐᵒᵖ] R, ∃ k : P →ₗ[Rᵐᵒᵖ] R, k.comp a = g)
    (hu : U (ModuleCat.of Rᵐᵒᵖ X)) : Admits R U (ModuleCat.of Rᵐᵒᵖ Y) := by
  have : Mono (ModuleCat.ofHom a) := (ModuleCat.mono_iff_injective _).mpr ha
  have : Epi (ModuleCat.ofHom b) := (ModuleCat.epi_iff_surjective _).mpr hb
  refine ⟨_,_,ModuleCat.ofHom a,ModuleCat.ofHom b,ModuleCat.hom_ext ex.linearMap_comp_eq_zero,
    ⟨(ShortComplex.moduleCat_exact_iff _).mpr fun x => (ex x).mp⟩,
    ModuleCat.projective_of_categoryTheory_projective _,?_,hu⟩
  intro h
  obtain ⟨k,hk⟩ := he h.hom
  exact ⟨ModuleCat.ofHom k,ModuleCat.hom_ext hk⟩

theorem refute [IsNoetherianRing (E f)] (hs : IsSimpleModule (E f) w.S) :
    ¬ (type_of% @OMA.S_mo_436248.main.{u}) := by
  let U : ModuleCat.{u} (E f) → Prop := fun Y => Y = ModuleCat.of (E f) w.S ∨
    Y = ModuleCat.of (E f) w.K ∨ ∃ n, Y = ModuleCat.of (E f) (w.X (n+1))
  apply criterion (tab f) (ModuleCat.of (E f) w.S) _ U (Or.inl rfl)
  · have hp (n : ℕ) : Module.Projective (E f) (w.T n) := by
      have := w.proj n
      have : Module.Projective (E f) (H f (f false)) := projective_row _
      infer_instance
    intro Y hy
    change Admits (tab f) U Y
    rcases hy with rfl | rfl | ⟨n,rfl⟩
    · have hX : Module.Projective (E f) (w.X 0) := by
        unfold X; rw [w.init]; exact projective_row _
      apply admitsOf w.K.subtype w.K.mkQ Subtype.val_injective w.K.mkQ_surjective _ hX
        w.extend0 (Or.inr (Or.inl rfl))
      intro x
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.2⟩
    · apply admitsOf (w.inc 0) (w.fac 0).rangeRestrict (w.inc_mono 0)
        (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩) _ (hp 0) (w.extend 0)
        (Or.inr (Or.inr ⟨0,rfl⟩))
      intro x
      exact (Subtype.ext_iff.trans (w.exactness 0 x))
    · exact admitsOf (w.inc (n+1)) (w.fac (n+1)) (w.inc_mono _) (w.onto _)
        (w.exactness _) (hp _) (w.extend _) (Or.inr (Or.inr ⟨n+1,rfl⟩))
  · exact fun g => ModuleCat.hom_ext (w.annih g.hom)
end Ladder
end Ladder

open Pair

-- 在较大的环 D 中计算分母。s 逐个移动理想 Jₙ，J₀ 与后续各项互素。
structure OrderData (D : Type u) [Ring D] where
  A : Subring D
  s : D ≃+* D
  stable : ∀ z, s z ∈ A ↔ z ∈ A
  J : ℕ → AddSubgroup D
  sub : ∀ n, J n ≤ A.toAddSubgroup
  right : ∀ n z, z ∈ J n → Acts z A.toAddSubgroup (J n)
  left : ∀ n z, z ∈ A → Acts z (J n) (J n)
  shift : ∀ n x, s x ∈ J (n+1) ↔ x ∈ J n
  sep : ∀ n, ∃ a ∈ J 0, 1-a ∈ J (n+1) ∧ ∀ z, a*z=z*a
  idem : ∀ x, Acts x (J 0) A.toAddSubgroup → Acts x (J 0) (J 0)
  proper : 1 ∉ J 0
  simple : ∀ x ∈ A, x ∉ J 0 → ∃ y ∈ A, 1-x*y ∈ J 0
  frame : ∀ n, ∃ u ∈ J n, ∃ v ∈ J n, ∃ a b, Acts a (J n) A.toAddSubgroup ∧
    Acts b (J n) A.toAddSubgroup ∧ u*a + v*b = 1
  cent : ∃ t : Dˣ, (t:D) ∈ J 0 ∧ ∀ x : D, (t:D)*x = x*t
  unit : ∀ n, ∃ t : Dˣ, (t:D) ∈ J n
  clear : ∀ x y : D, ∃ t : Dˣ, (t:D) ∈ J 0 ∧ x*t ∈ A ∧ y*t ∈ A

namespace OrderData
variable (o : OrderData D)
abbrev B := Pair o.s
abbrev base := o.A.toAddSubgroup
def box (I J : AddSubgroup D) : AddSubgroup o.B where
  carrier x := x.a ∈ I ∧ x.b ∈ J
  add_mem' := fun h k => ⟨I.add_mem h.1 k.1,J.add_mem h.2 k.2⟩
  zero_mem' := ⟨I.zero_mem,J.zero_mem⟩
  neg_mem' := fun h => ⟨I.neg_mem h.1,J.neg_mem h.2⟩
abbrev F := o.box o.base o.base
abbrev L (n : ℕ) := o.box (o.J n) o.base
abbrev P (n : ℕ) := o.box (o.J n) (o.J (n+1))
def f : Bool → AddSubgroup o.B := fun i => if i then o.L 0 else o.F

lemma base_s (x : D) : o.s x ∈ o.base ↔ x ∈ o.base := o.stable _
lemma one : (1 : o.B) ∈ o.F := ⟨o.A.one_mem,o.A.zero_mem⟩
lemma fm (i : Bool) {x : o.B} (h : x ∈ o.f i) :
    x.a ∈ o.A ∧ x.b ∈ o.A := by
  cases i
  · exact h
  · change x ∈ o.L 0 at h
    exact ⟨o.sub 0 h.1, h.2⟩

lemma base_mul {x : D} (hx : x ∈ o.base) : Acts x o.base o.base :=
  fun _ hy => o.A.mul_mem hx hy

lemma lat_box {I J : AddSubgroup D} (hI : ∀ x ∈ I, Acts x o.base I)
    (hJ : ∀ x ∈ J, Acts x o.base J) (hs : ∀ x ∈ I, o.s x ∈ J)
    (ht : ∃ t : Dˣ, (t:D) ∈ I) : Lattice o.f (o.box I J) := by
  constructor
  · intro x hx z hz
    change z ∈ o.F at hz
    exact ⟨hI _ hx.1 _ hz.1,J.add_mem (hJ _ hx.2 _ hz.1) (hJ _ (hs _ hx.1) _ hz.2)⟩
  · obtain ⟨t,ht⟩ := ht
    exact ⟨Units.map (c o.s).toMonoidHom t, ht, J.zero_mem⟩

lemma regular : Lattice o.f (o.f false) :=
  o.lat_box (I := o.base) (J := o.base) (fun _ h => o.base_mul h)
    (fun _ h => o.base_mul h) (fun x => (o.base_s x).mpr) ⟨1,o.A.one_mem⟩
lemma lat (n : ℕ) : Lattice o.f (o.L n) :=
  o.lat_box (o.right n) (fun _ h => o.base_mul h)
    (fun x h => (o.base_s x).mpr (o.sub n h)) (o.unit n)
lemma lp (n : ℕ) : Lattice o.f (o.P n) :=
  o.lat_box (o.right n) (o.right _) (fun x => (o.shift n x).mpr) (o.unit n)

lemma clearB (i : Bool) (x : o.B) :
    ∃ b : o.Bˣ, Acts (b:o.B) (o.f false) (o.f i) ∧ Acts (x*b) (o.f false) (o.f false) := by
  obtain ⟨t,ht,ha,hb⟩ := o.clear x.a x.b
  refine ⟨Units.map (c o.s).toMonoidHom t, ?_, o.regular.right _ ?_⟩
  · cases i
    · exact o.regular.right _ ⟨o.sub 0 ht,o.A.zero_mem⟩
    · exact (o.lat 0).right _ ⟨ht,o.A.zero_mem⟩
  · change x * c o.s t ∈ o.F
    exact ⟨ha,by simpa using hb⟩

lemma proj (n : ℕ) : Module.Projective (E o.f) (H o.f (o.P n)) := by
  obtain ⟨u,hu,v,hv,a,b,ha,hb,e⟩ := o.frame n
  have hc (z : D) (hz : Acts z (o.J n) o.base) :
      Acts (c o.s z) (o.P n) o.F := by
    intro x hx
    refine ⟨hz _ hx.1, ?_⟩
    have h : o.s.symm x.b ∈ o.J n := (o.shift n _).mp (by simpa using hx.2)
    have v := (o.base_s _).mpr (hz _ h)
    simpa using v
  apply proj_frame (c o.s u) (c o.s v) (c o.s a) (c o.s b)
    ((o.lp n).right _ ⟨hu,o.J _ |>.zero_mem⟩) ((o.lp n).right _ ⟨hv,o.J _ |>.zero_mem⟩)
    (hc a ha) (hc b hb)
  rw [← map_mul, ← map_mul, ← map_add,e,map_one]

lemma apart (n : ℕ) {z : D} (hz : z ∈ o.A) (h : Acts z (o.J 0) (o.J (n+1))) :
    z ∈ o.J (n+1) := by
  obtain ⟨a,ha,hb,haC⟩ := o.sep n
  simpa [mul_sub] using (o.J (n+1)).add_mem (o.left _ _ hz _ hb) (h _ ha)

lemma splitB (n : ℕ) (j : Bool) (z : D)
    (h : ∀ a, c o.s a ∈ o.f j → z*a ∈ o.A) :
    ∃ b ∈ o.base, ∀ x ∈ o.f j, (z-b)*x.a ∈ o.J (n+1) := by
  cases j with
  | false =>
    refine ⟨z, ?_, by intro x hx; simp⟩
    simpa using h 1 ⟨o.A.one_mem,o.A.zero_mem⟩
  | true =>
    obtain ⟨a,ha,hb,haC⟩ := o.sep n
    refine ⟨a*z,?_,?_⟩
    · rw [haC]; exact h a ⟨ha,o.A.zero_mem⟩
    · intro x hx
      change x ∈ o.L 0 at hx
      have e := o.right (n+1) _ hb _ (h x.a ⟨hx.1,o.A.zero_mem⟩)
      simpa [sub_mul,mul_assoc] using e

lemma onto (n : ℕ) (j : Bool) (x : o.B) (h : Acts x (o.f j) (o.L (n+1))) :
    ∃ p, Acts p (o.f j) (o.P (n+1)) ∧
      ∃ y, Acts y (o.f j) o.F ∧ x = p + d o.s*y := by
  have hd : d o.s ∈ o.f j := by
    cases j
    · exact ⟨o.A.zero_mem,o.A.one_mem⟩
    · exact ⟨(o.J _).zero_mem,o.A.one_mem⟩
  have ha : x.a ∈ o.A := (o.stable _).mp (by simpa using (h _ hd).2)
  have hg : x.a ∈ o.J (n+1) := by
    cases j
    · simpa using (h 1 o.one).1
    · exact o.apart n ha fun z hz => (h (c o.s z) ⟨hz,o.A.zero_mem⟩).1
  obtain ⟨b,hb,he⟩ := o.splitB (n+1) j x.b (fun a ha => by simpa using (h _ ha).2)
  refine ⟨⟨x.a,x.b-b⟩, ?_, c o.s b, ?_, ?_⟩
  · intro z hz
    exact ⟨(h z hz).1,(o.J _).add_mem (he z hz)
      (o.right _ _ ((o.shift _ _).mpr hg) _ (o.fm j hz).2)⟩
  · intro z hz
    exact o.regular.right _ ⟨hb,o.A.zero_mem⟩ z (o.fm j hz)
  · apply Pair.ext <;> simp

lemma apart' (n : ℕ) {z : D} (hz : z ∈ o.A) (h : Acts z (o.J (n+1)) (o.J 0)) :
    z ∈ o.J 0 := by
  obtain ⟨a,ha,hb,_⟩ := o.sep n
  simpa [mul_sub] using (o.J 0).add_mem (h _ hb) (o.left _ _ hz _ ha)

lemma liftB (n : ℕ) (b : D) (hb : Acts b (o.J n) o.base) :
    ∃ a, Acts a (o.J n) (o.J 0) ∧ b-a ∈ o.A := by
  cases n with
  | zero => exact ⟨b,o.idem b hb,by simp⟩
  | succ n =>
    obtain ⟨u,hu,hv,hc⟩ := o.sep n
    refine ⟨u*b,fun z hz => by rw [mul_assoc]; exact o.right _ _ hu _ (hb _ hz),?_⟩
    rw [← one_sub_mul,show (1-u)*b=b*(1-u) by simp [sub_mul,mul_sub,hc]]
    exact hb _ hv

lemma lift (n : ℕ) (i : Bool) (x : o.B) (hx : Acts x (o.L (n+1)) (o.f i)) :
    ∃ a, Acts a (o.P n) (o.f i) ∧ ∃ b, Acts b o.F (o.f i) ∧ x = -(a*d o.s)+b := by
  have hd := (o.fm i (hx (d o.s) ⟨(o.J _).zero_mem,o.A.one_mem⟩)).2
  have ha : x.a ∈ o.A := (o.stable _).mp (by simpa using hd)
  have hb : Acts (o.s.symm x.b) (o.J n) o.base := by
    intro z hz
    apply (o.stable _).mp
    have := (o.fm i (hx (c o.s (o.s z)) ⟨(o.shift _ _).mpr hz,o.A.zero_mem⟩)).2
    simpa using this
  obtain ⟨a,ha',he⟩ := o.liftB n _ hb
  have ht : x.a ∈ o.J 0 ∨ i = false := by
    cases i
    · exact Or.inr rfl
    · exact Or.inl (o.apart' n ha fun z hz =>
        (show x*c o.s z ∈ o.L 0 from hx _ ⟨hz,o.A.zero_mem⟩).1)
  have hf : Acts (c o.s a) (o.P n) (o.L 0) := by
    intro z hz
    refine ⟨ha' z.a hz.1, ?_⟩
    have hv := (o.shift n (o.s.symm z.b)).mp (by simpa using hz.2)
    have := (o.stable _).mpr (o.sub 0 (ha' _ hv))
    simpa using this
  have hsub {z : o.B} (hz : z ∈ o.L 0) : z ∈ o.f i := by
    cases i
    · exact ⟨o.sub _ hz.1,hz.2⟩
    · exact hz
  have hba : x.b-o.s a ∈ o.A := by simpa using (o.stable _).mpr he
  refine ⟨-c o.s a,fun z hz => by rw [neg_mul]; exact (o.f i).neg_mem (hsub (hf _ hz)),
    ⟨x.a,x.b-o.s a⟩,?_,?_⟩
  · rcases ht with ht | rfl
    · exact fun z hz => hsub ((o.lat 0).right ⟨x.a,x.b-o.s a⟩ ⟨ht,hba⟩ z hz)
    · exact o.regular.right ⟨x.a,x.b-o.s a⟩ ⟨ha,hba⟩
  · apply Pair.ext <;> simp

def ladder : Ladder o.f where
  d := d o.s
  L := o.L
  P := o.P
  init := rfl
  one := o.one
  clear := o.clearB
  lat := o.lat
  lp := o.lp
  reg := o.regular
  le n _ h := ⟨h.1,o.sub _ h.2⟩
  sm n x hx := ⟨by simp,by simpa using hx.1⟩
  le' n _ h := ⟨o.sub _ h.1,h.2⟩
  sm' n x hx := ⟨by simp,by simpa using hx.1⟩
  ker n x hx h := ⟨by simpa using h.2,hx.2⟩
  gen n x hx := ⟨c o.s x.a,⟨hx.1,(o.J _).zero_mem⟩, c o.s x.b,
    ⟨hx.2,o.A.zero_mem⟩,dec x⟩
  surj := o.onto
  lift := o.lift
  proj := o.proj

lemma memK (x : o.ladder.X 0) :
    x ∈ o.ladder.K ↔ (x.val true).a ∈ o.J 0 := by
  constructor
  · rintro ⟨⟨p,y⟩,rfl⟩
    rw [Ladder.fac_val]
    change (p.val true + d o.s * y.val true).a ∈ o.J 0
    have h := p.property true (d o.s) (show d o.s ∈ o.L 0 from ⟨(o.J _).zero_mem,o.A.one_mem⟩)
    change p.val true * d o.s ∈ o.P 0 at h
    apply (o.shift 0 _).mp
    simpa using h.2
  · intro hx
    have hp (j : Bool) : (x.val j).a ∈ o.J 0 := by
      cases j
      · simpa using (show x.val false * 1 ∈ o.L 0 from x.property false _ o.one).1
      · exact hx
    have hex (j : Bool) : ∃ p, Acts p (o.f j) (o.P 0) ∧
        ∃ y, Acts y (o.f j) o.F ∧ x.val j = p + d o.s*y := by
      have h : Acts (x.val j) (o.f j) (o.L 0) := x.property j
      obtain ⟨b,hb,he⟩ := o.splitB 0 j (x.val j).b (fun a ha => by simpa using (h _ ha).2)
      refine ⟨⟨(x.val j).a,(x.val j).b-b⟩,?_,c o.s b,?_,?_⟩
      · intro z hz
        exact ⟨(h z hz).1,(o.J _).add_mem (he z hz)
          (o.right _ _ ((o.shift _ _).mpr (hp j)) _ (o.fm j hz).2)⟩
      · exact fun z hz => o.regular.right _ ⟨hb,o.A.zero_mem⟩ z (o.fm j hz)
      · apply Pair.ext <;> simp
    choose p hp' y hy h using hex
    refine ⟨(⟨p,hp'⟩,⟨y,hy⟩),Subtype.ext (funext fun j => ?_)⟩
    rw [Ladder.fac_val]; exact (h j).symm

lemma simpleS : IsSimpleModule (E o.f) o.ladder.S := by
  let u : o.ladder.X 0 := atCol o.f true 1 (fun z hz => by rw [one_mul]; exact hz)
  have hu : (u.val true).a = 1 := rfl
  apply isSimpleModule_iff_isCoatom.mpr
  constructor
  · intro h
    exact o.proper (hu ▸ (o.memK u).mp (by rw [h]; exact Submodule.mem_top))
  intro U h
  obtain ⟨x,hx,hk⟩ := SetLike.exists_of_lt h
  have hxa : (x.val true).a ∈ o.A := by
    apply (o.stable _).mp
    have e := x.property true (d o.s)
      (show d o.s ∈ o.L 0 from ⟨(o.J _).zero_mem,o.A.one_mem⟩)
    change x.val true * d o.s ∈ o.L 0 at e
    simpa using e.2
  obtain ⟨b,hb,he⟩ := o.simple _ hxa (mt (o.memK x).mpr hk)
  have hbc : Acts (c o.s b) (o.f true) (o.f true) := by
    intro z hz
    change z ∈ o.L 0 at hz
    change c o.s b * z ∈ o.L 0
    exact ⟨o.left _ _ hb _ hz.1, by simpa using o.A.mul_mem ((o.stable _).mpr hb) hz.2⟩
  let a := MulOpposite.op (pushRow o.f true _ le_rfl (atCol o.f true _ hbc))
  have hum : u ∈ U := by
    have hu' : u - a • x ∈ o.ladder.K := by
      rw [o.memK,sub_eq_add_neg]
      change ((u.val true) + -((a • x).val true)).a ∈ o.J 0
      rw [Pair.a_add,hu,Pair.a_neg,smul_coe]
      simpa [a,pushRow,atCol,Fintype.sum_bool,sub_eq_add_neg] using he
    exact (U.sub_mem_iff_left (U.smul_mem a hx)).mp (h.le hu')
  apply top_unique
  intro y _
  let r := MulOpposite.op (pushRow o.f true _ le_rfl y)
  have er : r • u = y := by
    apply Subtype.ext; funext j
    rw [smul_coe]
    simp [r,pushRow,u,atCol]
  exact er ▸ U.smul_mem r hum

open Matrix MulOpposite
def diagonal : o.A →+* tab o.f :=
  (((Matrix.scalar Bool).comp (c o.s)).comp o.A.subtype).codRestrict (tab o.f) (by
    intro x i j z hz
    change Matrix.diagonal (fun _ => c o.s x) i j * z ∈ o.f i
    by_cases e : i = j
    · subst j; rw [Matrix.diagonal_apply_eq]
      cases i
      · exact o.regular.right _ ⟨x.2,o.A.zero_mem⟩ z hz
      · change z ∈ o.L 0 at hz
        change c o.s x * z ∈ o.L 0
        exact ⟨o.left _ _ x.2 _ hz.1,by simpa using o.A.mul_mem ((o.stable _).mpr x.2) hz.2⟩
    · simp [e])

lemma noeth [IsNoetherianRing o.Aᵐᵒᵖ] : IsNoetherianRing (E o.f) := by
  let : Module o.Aᵐᵒᵖ (E o.f) := Module.compHom _ o.diagonal.op
  have : IsScalarTower o.Aᵐᵒᵖ (E o.f) (E o.f) :=
    ⟨fun a b c => mul_assoc (o.diagonal.op a) b c⟩
  obtain ⟨t,ht,hc⟩ := o.cent
  have ht' (j : Bool) : c o.s t ∈ o.f j := by
    cases j
    · exact ⟨o.sub 0 ht,o.A.zero_mem⟩
    · exact ⟨ht,o.A.zero_mem⟩
  have hm (x : E o.f) (i j : Bool) :
      (t:D)*(x.unop.val i j).a ∈ o.A ∧ (t:D)*(x.unop.val i j).b ∈ o.A := by
    rw [hc,hc (x.unop.val i j).b]
    simpa using o.fm i (x.unop.property i j _ (ht' j))
  have hs (a : o.Aᵐᵒᵖ) (x : E o.f) (i j : Bool) :
      (a • x).unop.val i j = x.unop.val i j * c o.s a.unop := by
    exact Matrix.mul_diagonal _ _ i j
  let g : E o.f →ₗ[o.Aᵐᵒᵖ] (Bool → Bool → o.Aᵐᵒᵖ × o.Aᵐᵒᵖ) :=
    { toFun := fun x i j => (op ⟨_,(hm x i j).1⟩,op ⟨_,(hm x i j).2⟩)
      map_add' := by
        intro x y; funext i j; apply Prod.ext <;> apply unop_injective <;> apply Subtype.ext
        · exact mul_add (t:D) (x.unop.val i j).a (y.unop.val i j).a
        · exact mul_add (t:D) (x.unop.val i j).b (y.unop.val i j).b
      map_smul' := by
        intro a x; funext i j; apply Prod.ext <;> apply unop_injective <;> apply Subtype.ext
        · change (t:D)*((a • x).unop.val i j).a = (t:D)*(x.unop.val i j).a*a.unop.val
          rw [hs,Pair.a_mul,ca,mul_assoc]
        · change (t:D)*((a • x).unop.val i j).b = (t:D)*(x.unop.val i j).b*a.unop.val
          rw [hs,Pair.b_mul,ca,cb,mul_zero,add_zero,mul_assoc] }
  apply isNoetherian_of_tower o.Aᵐᵒᵖ
  apply isNoetherian_of_injective g
  intro x y h
  apply unop_injective; apply Subtype.ext; ext i j
  have hh := congrFun (congrFun h i) j
  apply Pair.ext
  · exact (IsUnit.mul_right_inj t.isUnit).mp
      (congrArg (fun z : o.Aᵐᵒᵖ × o.Aᵐᵒᵖ => z.1.unop.val) hh)
  · exact (IsUnit.mul_right_inj t.isUnit).mp
      (congrArg (fun z : o.Aᵐᵒᵖ × o.Aᵐᵒᵖ => z.2.unop.val) hh)

theorem refute [IsNoetherianRing o.Aᵐᵒᵖ] :
    ¬ (type_of% @OMA.S_mo_436248.main.{u}) := by
  have := o.noeth
  exact o.ladder.refute o.simpleS

end OrderData
end Orbit
end

noncomputable section
namespace CliffordOrder
open scoped symmDiff
open Finset

-- 每个整数 i 对应一对生成元，满足 xᵢ² = 1+tᵢ，yᵢ² = tᵢzᵢ，xᵢyᵢ = -yᵢxᵢ。
-- 不同下标的生成元交换。W 的两个有限集分别记录基单项式中的 x 和 y。
abbrev I := ℤ
abbrev W := Finset I × Finset I
@[simp] lemma sd0 (a : Finset I) : a ∆ ∅ = a := by ext; simp [Finset.mem_symmDiff]
@[simp] lemma sd1 (a : Finset I) : ∅ ∆ a = a := by ext; simp [Finset.mem_symmDiff]

def join (p q : W) : W := (p.1 ∆ q.1,p.2 ∆ q.2)
def nil : W := (∅,∅)

variable {R : Type} [CommRing R]

def scalar (t z : I → R) (p q : W) : R :=
  (∏ _i ∈ p.2 ∩ q.1, (-1:R)) * (∏ i ∈ p.1 ∩ q.1, (1+t i)) *
    (∏ i ∈ p.2 ∩ q.2, (t i * z i))

lemma coc (a b c : Finset I) (f : I → R) :
    (∏ i ∈ a ∩ b, f i) * (∏ i ∈ (a ∆ b) ∩ c, f i) =
    (∏ i ∈ b ∩ c, f i) * (∏ i ∈ a ∩ (b ∆ c), f i) := by
  rw [← prod_union_inter,← prod_union_inter (s₁ := b ∩ c)]
  have h : a ∩ b ∪ (a ∆ b) ∩ c = b ∩ c ∪ a ∩ (b ∆ c) := by
    ext i; simp [Finset.mem_symmDiff]; tauto
  have k : (a ∩ b) ∩ ((a ∆ b) ∩ c) = (b ∩ c) ∩ (a ∩ (b ∆ c)) := by
    ext i; simp [Finset.mem_symmDiff]; tauto
  rw [h,k]

lemma sign2 (a b c : Finset I) :
    (∏ _i ∈ (a ∆ b) ∩ c, (-1:R)) =
    (∏ _i ∈ a ∩ c, (-1:R)) * (∏ _i ∈ b ∩ c, (-1:R)) := by
  have h : (a ∆ b) ∩ c ∪ (a ∩ c ∩ (b ∩ c)) = a ∩ c ∪ b ∩ c := by
    ext; simp [Finset.mem_symmDiff]; tauto
  have k : (a ∆ b) ∩ c ∩ (a ∩ c ∩ (b ∩ c)) = ∅ := by
    ext; simp [Finset.mem_symmDiff]; tauto
  rw [← prod_union_inter,← h,← mul_one (∏ _i ∈ (a ∆ b) ∩ c, (-1:R))]
  have u := prod_union_inter (s₁ := (a ∆ b) ∩ c) (s₂ := a ∩ c ∩ (b ∩ c)) (f := fun _ => (-1:R))
  rw [k,prod_empty,mul_one] at u
  rw [u,mul_assoc,← prod_mul_distrib]
  simp

lemma assoc_s (t z : I → R) (p q r : W) :
    scalar t z p q * scalar t z (join p q) r = scalar t z q r * scalar t z p (join q r) := by
  unfold scalar join
  dsimp
  rw [sign2,inter_comm p.2 (q.1 ∆ r.1),sign2,inter_comm q.1 p.2,inter_comm r.1 p.2]
  have hx := coc p.1 q.1 r.1 (fun i => 1+t i)
  have hy := coc p.2 q.2 r.2 (fun i => t i*z i)
  apply Eq.trans (b := ((∏ _i ∈ p.2 ∩ q.1, (-1:R)) * (∏ _i ∈ p.2 ∩ r.1, (-1:R)) *
    (∏ _i ∈ q.2 ∩ r.1, (-1:R))) *
    ((∏ i ∈ p.1 ∩ q.1, (1+t i)) * (∏ i ∈ (p.1 ∆ q.1) ∩ r.1, (1+t i))) *
    ((∏ i ∈ p.2 ∩ q.2, t i*z i) * (∏ i ∈ (p.2 ∆ q.2) ∩ r.2, t i*z i)))
  · ac_rfl
  · rw [hx,hy]; ac_rfl

structure Tw (t z : I → R) where
  val : W →₀ R

namespace Tw
variable {t z : I → R}

def equiv : Tw t z ≃ (W →₀ R) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Tw t z) := equiv.addCommGroup
lemma ext {x y : Tw t z} (h : ∀ p, x.val p = y.val p) : x = y :=
  equiv.injective (Finsupp.ext h)
@[simp] lemma val_zero : (0 : Tw t z).val = 0 := rfl
@[simp] lemma val_add (x y : Tw t z) : (x+y).val = x.val + y.val := rfl
@[simp] lemma val_neg (x : Tw t z) : (-x).val = -x.val := rfl
def el (p : W) (x : R) : Tw t z := ⟨Finsupp.single p x⟩
@[simp] lemma val_el (p : W) (x : R) : (el p x : Tw t z).val = Finsupp.single p x := rfl
@[simp] lemma el_zero (p : W) : (el p 0 : Tw t z) = 0 := by apply ext; simp
lemma el_add (p : W) (x y : R) : (el p (x+y) : Tw t z) = el p x + el p y := by
  apply ext; simp
lemma ind {P : Tw t z → Prop} (x : Tw t z) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (sing : ∀ p r, P (el p r)) : P x := by
  obtain ⟨v⟩ := x
  induction v using Finsupp.induction with
  | zero => exact zero
  | single_add p r v _ _ ih => exact add _ _ (sing p r) ih

instance : One (Tw t z) := ⟨el nil 1⟩
instance : Mul (Tw t z) := ⟨fun x y => x.val.sum fun p a =>
  y.val.sum fun q b => el (join p q) (a*b*scalar t z p q)⟩
lemma prod_def (x y : Tw t z) : x*y = x.val.sum fun p a =>
    y.val.sum fun q b => el (join p q) (a*b*scalar t z p q) := rfl

@[simp] lemma el_mul (p q : W) (a b : R) : (el p a : Tw t z) * el q b =
    el (join p q) (a*b*scalar t z p q) := by
  simp [prod_def, Finsupp.sum_single_index]

instance : NonUnitalNonAssocRing (Tw t z) where
  zero_mul a := by simp [prod_def]
  mul_zero a := by simp [prod_def]
  left_distrib x y z := by
    simp only [prod_def,val_add,← Finsupp.sum_add]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [mul_add,add_mul,el_add])]
  right_distrib x y z := by
    simp only [prod_def,val_add]
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp only [add_mul,el_add,Finsupp.sum_add])]

instance : Ring (Tw t z) where
  one_mul x := by
    induction x using ind with
    | zero => exact mul_zero _
    | add _ _ h k => rw [mul_add,h,k]
    | sing p a =>
      change el nil 1 * el p a = _
      simp [scalar,join,nil]
  mul_one x := by
    induction x using ind with
    | zero => exact zero_mul _
    | add _ _ h k => rw [add_mul,h,k]
    | sing p a =>
      change el p a * el nil 1 = _
      simp [scalar,join,nil]
  mul_assoc x y z := by
    induction x using ind with
    | zero => simp
    | add _ _ h k => rw [add_mul,add_mul,add_mul,h,k]
    | sing p a =>
      induction y using ind with
      | zero => simp
      | add _ _ h k => rw [mul_add,add_mul,add_mul,mul_add,h,k]
      | sing q b =>
        induction z using ind with
        | zero => simp
        | add _ _ h k => rw [mul_add,mul_add,mul_add,h,k]
        | sing r c =>
          rw [el_mul,el_mul,el_mul,el_mul]
          have h : join (join p q) r = join p (join q r) := by simp [join,symmDiff_assoc]
          rw [h]
          congr 1
          linear_combination a*b*c * assoc_s t _ p q r

def entry (p : W) : Tw t z →+ R where
  toFun x := x.val p
  map_zero' := rfl
  map_add' _ _ := rfl

def C : R →+* Tw t z where
  toFun := el nil
  map_zero' := el_zero _
  map_one' := rfl
  map_add' := el_add _
  map_mul' x y := by simp [join,scalar,nil]

@[simp] lemma C_el (r : R) (p : W) (a : R) :
    (C r : Tw t z) * el p a = el p (r*a) := by
  change el nil r * el p a = _
  simp [scalar,join,nil]
@[simp] lemma el_C (r : R) (p : W) (a : R) :
    (el p a : Tw t z) * C r = el p (a*r) := by
  change el p a * el nil r = _
  simp [scalar,join,nil]
lemma C_comm (r : R) (x : Tw t z) : C r * x = x * C r := by
  induction x using ind with
  | zero => simp
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]
  | sing p a => simp [mul_comm r a]

lemma val_C (r : R) (p : W) :
    (C r : Tw t z).val p = if nil = p then r else 0 := Finsupp.single_apply

instance : Algebra R (Tw t z) := RingHom.toAlgebra' C C_comm

lemma expand (x : Tw t z) : x = ∑ p ∈ x.val.support, el p (x.val p) := by
  apply ext; intro q
  change x.val q = entry q _
  rw [map_sum]
  have h (p : W) : entry q (el p (x.val p) : Tw t z) = if p = q then x.val p else 0 :=
    Finsupp.single_apply
  simp only [h,Finset.sum_ite_eq',Finsupp.mem_support_iff]
  split <;> simp_all

end Tw

abbrev V := I × Bool
abbrev Pol := MvPolynomial V ℚ
def T (i : I) : Pol := MvPolynomial.X (i,false)
def Z (i : I) : Pol := MvPolynomial.X (i,true)
abbrev Alg := Tw T Z

open Tw
abbrev Pow := V →₀ ℕ
def ex (i : I) : Pow := Finsupp.single (i,false) 1
def ey (i : I) : Pow := ex i + Finsupp.single (i,true) 1
def wt (p : W) := (∑ i ∈ p.1, ex i) + (∑ i ∈ p.2, ey i)
lemma evX (p : W) (i : I) : wt p (i,false) =
    (if i ∈ p.1 then 1 else 0) + (if i ∈ p.2 then 1 else 0) := by
  simp [wt,ex,ey,Finsupp.single_apply]
lemma evY (p : W) (i : I) : wt p (i,true) = (if i ∈ p.2 then 1 else 0) := by
  simp [wt,ex,ey,Finsupp.single_apply]

lemma injWt {p q : W} {a b : Pow} (e : a+a+wt p=b+b+wt q) : p = q := by
  apply Prod.ext <;> ext i <;>
    have h := DFunLike.congr_fun e (i,true) <;>
    have k := DFunLike.congr_fun e (i,false) <;>
    simp only [Finsupp.add_apply,evY,evX] at h k <;> split_ifs at h k <;> first | omega | tauto

lemma wt_inter (p q : W) :
    ((∑ i ∈ p.1 ∩ q.1, ex i) + (∑ i ∈ p.2 ∩ q.2, ey i)) +
    ((∑ i ∈ p.1 ∩ q.1, ex i) + (∑ i ∈ p.2 ∩ q.2, ey i)) + wt (join p q) =
    wt p + wt q := by
  change wt (p.1 ∩ q.1,p.2 ∩ q.2) + wt (p.1 ∩ q.1,p.2 ∩ q.2) + _ = _
  ext ⟨i,j⟩; cases j <;>
    simp only [Finsupp.add_apply,evY,evX,join,mem_inter,Finset.mem_symmDiff] <;>
    by_cases h : i ∈ p.1 <;> by_cases k : i ∈ p.2 <;> by_cases u : i ∈ q.1 <;>
    by_cases v : i ∈ q.2 <;> simp [h,k,u,v]

lemma neX (i : I) : (1:Pol)+T i ≠ 0 := by
  intro h
  have := congrArg MvPolynomial.constantCoeff h
  simp [T] at this
lemma neY (i : I) : T i*Z i ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

lemma sc_ne (p q : W) : scalar T Z p q ≠ 0 := by
  unfold scalar
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => neg_ne_zero.mpr one_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun i _ => neX i)) (Finset.prod_ne_zero_iff.mpr fun i _ => neY i)

section Degree
variable (m : MonomialOrder V)
lemma deg_prod (s : Finset I) (f : I → Pol) (hf : ∀ i, f i ≠ 0) :
    m.degree (∏ i ∈ s, f i) = ∑ i ∈ s, m.degree (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [m.degree_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,m.degree_mul (hf i) (prod_ne_zero_iff.mpr fun j _ => hf j),ih]

lemma deg_sc (p q : W) : m.degree (scalar T Z p q) =
    (∑ i ∈ p.1 ∩ q.1, ex i) + (∑ i ∈ p.2 ∩ q.2, ey i) := by
  have h (i : I) : m.degree (1+T i) = ex i := by
    rw [add_comm,show (1:Pol) = MvPolynomial.C 1 from (map_one _).symm]
    exact m.degree_X_add_C ..
  have k (i : I) : m.degree (T i*Z i) = ey i := by
    rw [m.degree_mul (show T i ≠ 0 from MvPolynomial.X_ne_zero _) (show Z i ≠ 0 from MvPolynomial.X_ne_zero _)]
    simp [T,Z,ey,ex,m.degree_X]
  unfold scalar
  have ns (i : I) : (-1:Pol) ≠ 0 := by simp
  have h1 : (∏ _i ∈ p.2 ∩ q.1, (-1:Pol)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => ns i)
  have h2 : (∏ i ∈ p.1 ∩ q.1, (1+T i)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => neX i)
  have h3 : (∏ i ∈ p.2 ∩ q.2, T i*Z i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => neY i)
  rw [m.degree_mul (mul_ne_zero h1 h2) h3,m.degree_mul h1 h2,
    deg_prod m _ _ ns,deg_prod m _ _ neX,deg_prod m _ _ neY]
  simp [h,k]

-- 系数的首项次数乘二，再加上基单项式的权重。各分量的奇偶性可恢复整个基下标，
-- 因而乘积的最高权重项只由一对项贡献。
def wtTerm (p : W) (r : Pol) := m.toSyn (m.degree r + m.degree r + wt p)

lemma maxTerm (x : Alg) (hx : x ≠ 0) :
    ∃ p ∈ x.val.support, ∀ q ∈ x.val.support, q ≠ p →
      wtTerm m q (x.val q) < wtTerm m p (x.val p) := by
  have hn : x.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hx (Tw.ext fun i => by rw [h,val_zero]))
  obtain ⟨p,hp,h⟩ := x.val.support.exists_max_image (fun q => wtTerm m q (x.val q)) hn
  exact ⟨p,hp,fun q hq e => lt_of_le_of_ne (h q hq)
    fun hh => e (injWt (m.toSyn.injective hh))⟩

lemma weight_mul (p q : W) (a b : Pol) (ha : a ≠ 0) (hb : b ≠ 0) :
    wtTerm m (join p q) (a*b*scalar T Z p q) = wtTerm m p a + wtTerm m q b := by
  unfold wtTerm
  rw [m.degree_mul (mul_ne_zero ha hb) (sc_ne p q),m.degree_mul ha hb,deg_sc,
    ← map_add]
  congr 1
  generalize hw : ((∑ i ∈ p.1 ∩ q.1, ex i) + (∑ i ∈ p.2 ∩ q.2, ey i)) = v
  have h := wt_inter p q
  rw [hw] at h
  calc
    _ = (m.degree a + m.degree b) + (m.degree a + m.degree b) +
        (v + v + wt (join p q)) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

include m in
lemma domain (x y : Alg) (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨p,hp,h⟩ := maxTerm m x hx
  obtain ⟨q,hq,k⟩ := maxTerm m y hy
  let r := x.val p * y.val q * scalar T Z p q
  have hp' := Finsupp.mem_support_iff.mp hp
  have hq' := Finsupp.mem_support_iff.mp hq
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero hp' hq') (sc_ne p q)
  let e : Alg →+ ℚ := (MvPolynomial.lcoeff ℚ (m.degree r) : Pol →ₗ[ℚ] ℚ).toAddMonoidHom.comp
    (entry (join p q))
  have vanish (i j : W) (hi : i ∈ x.val.support) (hj : j ∈ y.val.support)
      (hne : i ≠ p ∨ j ≠ q) :
      e (el (join i j) (x.val i*y.val j*scalar T Z i j)) = 0 := by
    change MvPolynomial.coeff (m.degree r) (Finsupp.single (join i j)
      (x.val i*y.val j*scalar T Z i j) (join p q)) = _
    rw [Finsupp.single_apply]
    split
    · rename_i he
      have hi' := Finsupp.mem_support_iff.mp hi
      have hj' := Finsupp.mem_support_iff.mp hj
      have lt : wtTerm m (join i j) (x.val i*y.val j*scalar T Z i j) <
          wtTerm m (join p q) r := by
        unfold r
        rw [weight_mul _ _ _ _ _ hi' hj',weight_mul _ _ _ _ _ hp' hq']
        by_cases a : i = p
        · subst i; exact add_lt_add_right (k _ hj (hne.resolve_left (not_not.mpr rfl))) _
        by_cases b : j = q
        · subst j; exact add_lt_add_left (h _ hi a) _
        exact add_lt_add (h _ hi a) (k _ hj b)
      apply m.coeff_eq_zero_of_lt
      unfold wtTerm at lt
      rw [he] at lt
      simp only [map_add,add_lt_add_iff_right] at lt
      exact lt_of_not_ge fun u => (not_le_of_gt lt) (add_le_add u u)
    · simp
  intro hzero
  have hh := congrArg e hzero
  rw [map_zero,prod_def,Finsupp.sum,map_sum,Finset.sum_eq_single_of_mem p hp] at hh
  · rw [Finsupp.sum,map_sum,Finset.sum_eq_single_of_mem q hq] at hh
    · change MvPolynomial.coeff (m.degree r) (Finsupp.single (join p q) r (join p q)) = 0 at hh
      rw [Finsupp.single_eq_same] at hh
      exact (m.coeff_degree_ne_zero_iff.mpr hr) hh
    · exact fun j hj hne => vanish p j hp hj (.inr hne)
  · intro i hi hne
    rw [Finsupp.sum,map_sum]
    exact Finset.sum_eq_zero fun j hj => vanish i j hi hj (.inl hne)
end Degree

instance : NoZeroDivisors Alg where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    cases exists_wellFoundedGT V
    exact or_iff_not_imp_left.mpr fun hx => Classical.byContradiction fun hy =>
      domain MonomialOrder.degLex x y hx hy h

lemma elspan {t z : I → Pol} (p : W) (a : Pol) :
    (el p a : Tw t z) = a • el p 1 := by
  rw [Algebra.smul_def]
  change _ = Tw.C a * _
  simp

def bits (S : Finset I) := S.powerset ×ˢ S.powerset
lemma bitsJoin {S : Finset I} {p q : W} (hp : p ∈ bits S) (hq : q ∈ bits S) :
    join p q ∈ bits S := by
  simp only [bits,mem_product,mem_powerset] at hp hq ⊢
  constructor <;> intro i hi <;> simp [join,Finset.mem_symmDiff] at hi
  · exact hi.elim (fun h => hp.1 h.1) (fun h => hq.1 h.1)
  · exact hi.elim (fun h => hp.2 h.1) (fun h => hq.2 h.1)

def block (S : Finset I) : Subalgebra Pol Alg where
  carrier x := ∀ p, x.val p ≠ 0 → p ∈ bits S
  add_mem' := by
    intro x y hx hy p h
    by_contra hn
    simp [not_ne_iff.mp (mt (hx p) hn),not_ne_iff.mp (mt (hy p) hn)] at h
  zero_mem' := by intro p hp; simp at hp
  one_mem' := by
    intro p h
    change Finsupp.single nil (1:Pol) p ≠ 0 at h
    by_cases e : nil = p
    · subst p; simp [nil,bits]
    · simp [e] at h
  mul_mem' := by
    intro x y hx hy p h
    by_contra hn
    apply h
    change Tw.entry p (x*y) = 0
    rw [prod_def,Finsupp.sum,map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finsupp.sum,map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have he : join i j ≠ p := fun e => hn (e ▸ bitsJoin (hx _ (Finsupp.mem_support_iff.mp hi))
      (hy _ (Finsupp.mem_support_iff.mp hj)))
    exact Finsupp.single_eq_of_ne (Ne.symm he)
  algebraMap_mem' a p h := by
    change (Tw.C a : Alg).val p ≠ 0 at h
    by_cases e : nil = p
    · subst p; simp [nil,bits]
    · simp [val_C,e] at h

-- 每个元素只涉及有限多个生成元，落在中心多项式环上的有限模代数中。
lemma integral (x : Alg) : IsIntegral Pol x := by
  classical
  let S := x.val.support.biUnion fun p => p.1 ∪ p.2
  apply IsIntegral.of_mem_of_fg (block S)
  · let v : W → Alg := fun p => el p 1
    refine ⟨(bits S).image v, le_antisymm ?_ ?_⟩
    · apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      change ∀ q, (v p).val q ≠ 0 → q ∈ bits S
      intro q h
      by_cases e : p = q
      · rwa [← e]
      · simp [v,e] at h
    · intro y hy
      rw [Tw.expand y]
      apply Submodule.sum_mem
      intro p hp
      rw [elspan]
      apply Submodule.smul_mem
      exact Submodule.subset_span (Finset.mem_image_of_mem v (hy p (Finsupp.mem_support_iff.mp hp)))
  · intro p hp
    simp only [bits,mem_product,mem_powerset]
    have k : p.1 ∪ p.2 ⊆ S := subset_biUnion_of_mem (fun p : W => p.1 ∪ p.2) (Finsupp.mem_support_iff.mpr hp)
    exact ⟨subset_union_left.trans k,subset_union_right.trans k⟩

lemma centralRel (x : Alg) (g : Alg →+* Alg) (hx : g x ≠ 0) :
    ∃ r : Pol, g (Tw.C r) ≠ 0 ∧ ∃ y : Alg, g (x*y) = g (Tw.C r) := by
  obtain ⟨p,hp,he⟩ := integral x
  have hn : (1:Alg) ≠ 0 := by
    intro h
    have e := congrArg (fun x : Alg => x.val nil) h
    change Finsupp.single nil (1:Pol) nil = 0 at e
    simp at e
  have hmin : ∀ n : ℕ, ∀ q : Polynomial Pol, q.Monic → q.natDegree = n →
      g (Polynomial.aeval x q) = 0 →
      ∃ r : Pol, g (Tw.C r) ≠ 0 ∧ ∃ y : Alg, g (x*y) = g (Tw.C r) := by
    intro n
    induction n with
    | zero =>
      intro q hq hd h
      rw [hq.natDegree_eq_zero.mp hd,map_one,map_one] at h
      exact (hn h).elim
    | succ n ih =>
      intro q hq hd h
      have e := congrArg (fun p : Polynomial Pol => g (Polynomial.aeval x p)) q.X_mul_divX_add
      simp only [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,h] at e
      change g x * g (Polynomial.aeval x q.divX) + g (Tw.C (q.coeff 0)) = 0 at e
      by_cases h0 : g (Tw.C (q.coeff 0)) = 0
      · rw [h0,add_zero] at e
        apply ih q.divX _ _ ((mul_eq_zero.mp e).resolve_left hx)
        · rw [Polynomial.Monic,Polynomial.leadingCoeff,Polynomial.natDegree_divX_eq_natDegree_tsub_one,hd,
            Polynomial.coeff_divX]
          simpa [Polynomial.Monic,Polynomial.leadingCoeff,hd] using hq
        · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one,hd]; rfl
      · refine ⟨_,h0,-Polynomial.aeval x q.divX,?_⟩
        rw [map_mul,map_neg,mul_neg,neg_eq_iff_eq_neg]
        exact eq_neg_of_add_eq_zero_left e
  change Polynomial.aeval x p = 0 at he
  exact hmin _ p hp rfl (by rw [he,map_zero])

def cut (i : I) : Pol →+* Pol :=
  (MvPolynomial.aeval fun v => if v = (i,false) then (0:Pol) else MvPolynomial.X v).toRingHom

@[simp] lemma cutT (i j : I) : cut i (T j) = if j = i then 0 else T j := by
  simp [cut,T]
@[simp] lemma cutZ (i j : I) : cut i (Z j) = Z j := by
  simp [cut,Z]

lemma cut_dvd (i : I) (r : Pol) : T i ∣ r - cut i r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [cut]
  | add a b ha hb =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a v ha =>
    rw [map_mul]
    by_cases h : v = (i,false)
    · subst v
      change T i ∣ a*T i-cut i a * cut i (T i)
      simp [dvd_mul_left]
    · have e : cut i (MvPolynomial.X v) = MvPolynomial.X v := by simp [cut,h]
      rw [e,← sub_mul]; exact dvd_mul_of_dvd_left ha _

-- 局部化只允许在每个 tᵢ = 0 的截面上均非零的中心分母。
def Good (r : Pol) := ∀ i, cut i r ≠ 0
lemma good1 : Good 1 := fun i => by simp
lemma goodMul {r s : Pol} (hr : Good r) (hs : Good s) : Good (r*s) :=
  fun i => by rw [map_mul]; exact mul_ne_zero (hr i) (hs i)
lemma goodZ (i : I) : Good (Z i) := fun j => by rw [cutZ]; exact MvPolynomial.X_ne_zero _
lemma good_ne {r : Pol} (hr : Good r) : r ≠ 0 := fun h => hr 0 (by rw [h,map_zero])
lemma cutSelf (i : I) (r : Pol) : cut i (cut i r) = cut i r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [cut]
  | add a b ha hb => simp [ha,hb]
  | mul_X a v ha =>
    by_cases h : v = (i,false)
    · subst v; change cut i (cut i (a*T i)) = cut i (a*T i); simp
    · have e : cut i (MvPolynomial.X v) = MvPolynomial.X v := by simp [cut,h]
      simp [e,ha]
lemma cutComm (i j : I) (r : Pol) : cut i (cut j r) = cut j (cut i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [cut]
  | add a b ha hb => simp [ha,hb]
  | mul_X a v ha =>
    have e : cut i (cut j (MvPolynomial.X v)) = cut j (cut i (MvPolynomial.X v)) := by
      obtain ⟨k,b⟩ := v
      cases b
      · change cut i (cut j (T k)) = cut j (cut i (T k))
        simp only [cutT]; split_ifs <;> simp_all
      · change cut i (cut j (Z k)) = cut j (cut i (Z k)); simp
    simp only [map_mul,ha,e]

lemma good_mod (i : I) {r : Pol} (h : cut i r ≠ 0) :
    ∃ b : Pol, Good b ∧ cut i b = cut i r := by
  refine ⟨cut i r + T i, ?_, by simp [cutSelf]⟩
  intro j
  by_cases hj : i = j
  · subst j; simpa [cutSelf]
  rw [map_add,cutT,if_neg hj,cutComm j i]
  intro e
  have z := congrArg (cut i) e
  simp [cutSelf] at z
  rw [z,zero_add] at e
  exact MvPolynomial.X_ne_zero _ e

lemma sep_good (i j : I) (h : i ≠ j) : Good (T i+T j) := by
  intro k
  by_cases e : i = k
  · subst k; simp [h.symm]; exact MvPolynomial.X_ne_zero _
  by_cases f : j = k
  · subst k; simp [h]; exact MvPolynomial.X_ne_zero _
  rw [map_add,cutT,cutT,if_neg e,if_neg f]
  intro hz
  have hh := congrArg (cut i) hz
  simp [h.symm] at hh
  exact MvPolynomial.X_ne_zero _ hh

lemma wf_factor (r : Pol) (hr : r ≠ 0) (P : Pol → Prop)
    (hg : ∀ x, Good x → P x) (hm : ∀ i x, P x → P (T i * x)) : P r := by
  induction r using (measure MvPolynomial.totalDegree).wf.induction with
  | h r ih =>
    by_cases e : Good r
    · exact hg _ e
    unfold Good at e
    push Not at e
    obtain ⟨i,hi⟩ := e
    obtain ⟨x,hx⟩ := cut_dvd i r
    rw [hi,sub_zero] at hx
    subst r
    apply hm
    have hn := right_ne_zero_of_mul hr
    apply ih x _ hn
    change x.totalDegree < (T i*x).totalDegree
    rw [MvPolynomial.totalDegree_mul_of_isDomain (show T i ≠ 0 from MvPolynomial.X_ne_zero _) hn]
    simp [T]

namespace Tw
variable {t z : I → R} {S : Type} [Ring S]
def fold (g : W → R → S) (h0 : ∀ p, g p 0 = 0)
    (ha : ∀ p a b, g p (a+b) = g p a + g p b) : Tw t z →+ S where
  toFun x := x.val.sum g
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' h0 ha

lemma fold_el (g : W → R → S) (h0 ha) (p a) :
    fold g h0 ha (el p a : Tw t z) = g p a := Finsupp.sum_single_index (h0 p)

def build (g : W → R → S) (h0 : ∀ p, g p 0 = 0)
    (ha : ∀ p a b, g p (a+b) = g p a + g p b)
    (hu : g nil 1 = 1) (hm : ∀ p q a b, g (join p q) (a*b*scalar t z p q) = g p a*g q b) :
    Tw t z →+* S where
  __ := fold g h0 ha
  map_one' := (fold_el g h0 ha nil 1).trans hu
  map_mul' x y := by
    change fold g h0 ha (x*y) = fold g h0 ha x * fold g h0 ha y
    induction x using ind with
    | zero => simp
    | add _ _ h k => rw [add_mul,map_add,h,k,map_add,add_mul]
    | sing p a =>
      induction y using ind with
      | zero => simp
      | add _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
      | sing q b => rw [el_mul,fold_el,fold_el,fold_el,hm]

lemma build_el (g : W → R → S) (h0 ha hu hm) (p a) :
    build g h0 ha hu hm (el p a : Tw t z) = g p a := fold_el (t := t) (z := z) g h0 ha p a
end Tw

def eraseX (i : I) (p : W) : W := (p.1.erase i,p.2)
def resEl (i : I) (p : W) (r : Pol) : Alg :=
  if i ∈ p.2 then 0 else el (eraseX i p) (cut i r)

lemma cut_scalar (i : I) (p q : W) (hp : i ∉ p.2) (hq : i ∉ q.2) :
    cut i (scalar T Z p q) = scalar T Z (eraseX i p) (eraseX i q) := by
  have e : p.2 ∩ q.1.erase i = p.2 ∩ q.1 := by
    ext j; by_cases h : j = i <;> simp [h,hp]
  have f : p.1.erase i ∩ q.1.erase i = (p.1 ∩ q.1).erase i := by
    ext j; simp; tauto
  simp only [scalar,eraseX,map_mul,map_prod,map_neg,map_one,e,f]
  congr 1
  · congr 1
    rw [← Finset.prod_erase (s := p.1 ∩ q.1) (a := i)
      (f := fun j => cut i (1+T j)) (by simp)]
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  · apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := by rintro rfl; exact hq (Finset.mem_inter.mp hj).2
    simp [this]

lemma resMul (i : I) (p q : W) (a b : Pol) :
    resEl i (join p q) (a*b*scalar T Z p q) = resEl i p a * resEl i q b := by
  by_cases hp : i ∈ p.2
  · by_cases hq : i ∈ q.2
    · have h : cut i (scalar T Z p q) = 0 := by
        unfold scalar
        rw [map_mul,map_prod,Finset.prod_eq_zero (i := i) (f := fun j => cut i (T j * Z j)) (mem_inter.mpr ⟨hp,hq⟩)
          (by simp),mul_zero]
      simp [resEl,hp,hq,h]
    · simp [resEl,hp,join,Finset.mem_symmDiff,hq]
  by_cases hq : i ∈ q.2
  · simp [resEl,hp,join,Finset.mem_symmDiff,hq]
  have he : eraseX i (join p q) = join (eraseX i p) (eraseX i q) := by
    apply Prod.ext
    · ext; simp [eraseX,join,Finset.mem_symmDiff]; tauto
    · rfl
  have h : i ∉ (join p q).2 := by simp [join,Finset.mem_symmDiff,hp,hq]
  simp [resEl,h,hp,hq,cut_scalar i p q hp hq,he]

-- 特化 tᵢ ↦ 0，xᵢ ↦ 1，yᵢ ↦ 0。它的核给出局部化后的理想 Jᵢ。
def res (i : I) : Alg →+* Alg := build (resEl i) (by intro p; simp [resEl])
  (by intro p a b; by_cases e : i ∈ p.2 <;> simp [resEl,e,el_add])
  (by change _ = el nil 1; simp [resEl,eraseX,nil]) (resMul i)

lemma res_el (i : I) (p : W) (a : Pol) : res i (el p a) = resEl i p a :=
  build_el _ _ _ _ _ _ _
lemma res_C (i : I) (a : Pol) : res i (Tw.C a) = Tw.C (cut i a) := by
  change res i (el nil a) = el nil _
  simp [res_el,resEl,eraseX,nil]

def Xg (i : I) : Alg := el ({i},∅) 1
def Yg (i : I) : Alg := el (∅,{i}) 1

lemma Xsq (i : I) : Xg i * Xg i = Tw.C (1+T i) := by
  change _ = el nil _
  simp [Xg,scalar,join,nil]
lemma Ysq (i : I) : Yg i * Yg i = Tw.C (T i * Z i) := by
  change _ = el nil _
  simp [Yg,scalar,join,nil]
lemma XY (i : I) : Xg i * Yg i = -(Yg i * Xg i) := by
  apply Tw.ext
  simp [Xg,Yg,scalar,join]
@[simp] lemma res_X (i : I) : res i (Xg i) = 1 := by
  change _ = el nil 1
  simp [res_el,Xg,resEl,eraseX,nil]
@[simp] lemma res_Y (i : I) : res i (Yg i) = 0 := by simp [res_el,Yg,resEl]

def re (e : Equiv.Perm I) (p : W) : W :=
  (p.1.map e.toEmbedding,p.2.map e.toEmbedding)

lemma re_join (e : Equiv.Perm I) (p q : W) :
    re e (join p q) = join (re e p) (re e q) := by
  apply Prod.ext <;> ext i <;> obtain ⟨i,rfl⟩ := e.surjective i <;>
    simp [re,join,Finset.mem_symmDiff]

section Rename
variable {S : Type} [CommRing S] {t z : I → R} {u v : I → S}
  (e : Equiv.Perm I) (h : R →+* S) (ht : ∀ i, h (t i) = u (e i))
  (hz : ∀ i, h (z i) = v (e i))

include ht hz in
lemma map_scalar (p q : W) : h (scalar t z p q) = scalar u v (re e p) (re e q) := by
  simp only [scalar,map_mul,map_prod,map_neg,map_one,map_add,re,← Finset.map_inter,
    Finset.prod_map,Equiv.toEmbedding_apply,ht,hz]

def ren (ht : ∀ i, h (t i) = u (e i)) (hz : ∀ i, h (z i) = v (e i)) :
    Tw t z →+* Tw u v :=
  build (fun p a => el (re e p) (h a)) (by simp) (by simp [el_add])
    (by change _ = el nil 1; simp [nil,re])
    (by intros; rw [el_mul,re_join,map_mul,map_mul,map_scalar e h ht hz])

lemma ren_el (p : W) (a : R) : ren e h ht hz (el p a) = el (re e p) (h a) :=
  build_el _ _ _ _ _ _ _
lemma ren_C (a : R) : ren e h ht hz (Tw.C a) = Tw.C (h a) := by
  change ren e h ht hz (el nil a) = el nil _
  rw [ren_el]; simp [re,nil]
end Rename

def perm (e : Equiv.Perm I) : Pol ≃+* Pol :=
  (MvPolynomial.renameEquiv ℚ (Equiv.prodCongr e (Equiv.refl Bool))).toRingEquiv
@[simp] lemma permT (e : Equiv.Perm I) (i : I) : perm e (T i) = T (e i) := by simp [perm,T]
@[simp] lemma permZ (e : Equiv.Perm I) (i : I) : perm e (Z i) = Z (e i) := by simp [perm,Z]

def permA (e : Equiv.Perm I) : Alg →+* Alg :=
  ren e (perm e).toRingHom (permT e) (permZ e)

lemma perm_el (e : Equiv.Perm I) (p : W) (r : Pol) :
    permA e (el p r) = el (re e p) (perm e r) := ren_el ..
lemma perCut (e : Equiv.Perm I) (i : I) (r : Pol) :
    cut (e i) (perm e r) = perm e (cut i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [perm,cut]
  | add _ _ ha hb => simp [ha,hb]
  | mul_X a v ha =>
    obtain ⟨j,b⟩ := v
    cases b
    · change cut _ (perm _ (a*T j)) = perm _ (cut _ (a*T j))
      by_cases h : j = i <;> simp [ha,h]
    · change cut _ (perm _ (a*Z j)) = perm _ (cut _ (a*Z j))
      simp [ha]
lemma goodPerm (e : Equiv.Perm I) {r : Pol} (h : Good r) : Good (perm e r) := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [perCut]; exact (map_ne_zero_iff _ (perm e).injective).mpr (h i)
lemma permRes (e : Equiv.Perm I) (i : I) (x : Alg) :
    res (e i) (permA e x) = permA e (res i x) := by
  induction x using Tw.ind with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | sing p a =>
    have hx : eraseX (e i) (re e p) = re e (eraseX i p) := by
      apply Prod.ext
      · ext j; obtain ⟨j,rfl⟩ := e.surjective j; simp [eraseX,re]
      · rfl
    have hh : e i ∈ (re e p).2 ↔ i ∈ p.2 := by simp [re]
    by_cases h : i ∈ p.2 <;> simp [perm_el,res_el,resEl,hx,hh,h,perCut]

abbrev K := FractionRing Pol
abbrev κ := algebraMap Pol K
abbrev D := Tw (κ ∘ T) (κ ∘ Z)
def emb : Alg →+* D := ren (Equiv.refl _) κ (fun _ => rfl) (fun _ => rfl)
lemma emb_el (p : W) (a : Pol) : emb (el p a) = el p (κ a) := by
  have e : re (Equiv.refl I) p = p := by simp [re]
  exact (ren_el (u := κ ∘ T) (v := κ ∘ Z) (t := T) (z := Z) (Equiv.refl I) κ
    (fun _ => rfl) (fun _ => rfl) p a).trans (by rw [e])
lemma emb_C (a : Pol) : emb (Tw.C a) = Tw.C (κ a) := ren_C ..
lemma emb_val (x : Alg) (p : W) : (emb x).val p = κ (x.val p) := by
  induction x using Tw.ind with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | sing q a => simp [emb_el,Finsupp.single_apply,apply_ite κ]
lemma emb_inj : Function.Injective emb := by
  intro x y h
  apply Tw.ext; intro p
  apply IsFractionRing.injective Pol K
  rw [← emb_val,h,emb_val]

def permK (e : Equiv.Perm I) : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv (perm e)
lemma permκ (e : Equiv.Perm I) (a : Pol) : permK e (κ a) = κ (perm e a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

def permD (e : Equiv.Perm I) : D →+* D :=
  ren e (permK e).toRingHom (fun i => by simpa using permκ e (T i))
    (fun i => by simpa using permκ e (Z i))
lemma permD_el (e : Equiv.Perm I) (p : W) (a : K) :
    permD e (el p a) = el (re e p) (permK e a) := ren_el ..
lemma permD_emb (e : Equiv.Perm I) (x : Alg) : permD e (emb x) = emb (permA e x) := by
  induction x using Tw.ind with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | sing q a => rw [emb_el,permD_el,permκ,perm_el,emb_el]

lemma permD_inv (e : Equiv.Perm I) (x : D) : permD e.symm (permD e x) = x := by
  induction x using Tw.ind with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | sing q a =>
    rw [permD_el, permD_el,show permK e.symm = (permK e).symm by rfl,
      RingEquiv.symm_apply_apply]
    simp [re,Finset.map_map]
def act (e : Equiv.Perm I) : D ≃+* D where
  __ := permD e
  invFun := permD e.symm
  left_inv := permD_inv e
  right_inv := permD_inv e.symm

abbrev sc (a : Pol) := (Tw.C (κ a) : D)
abbrev iv (a : Pol) := (Tw.C (κ a)⁻¹ : D)
lemma κnz {a : Pol} (ha : a ≠ 0) : κ a ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective Pol K)).mpr ha
lemma sciv {a : Pol} (ha : a ≠ 0) : sc a*iv a = 1 := by
  unfold sc iv; rw [← map_mul,mul_inv_cancel₀ (κnz ha),map_one]
lemma ivsc {a : Pol} (ha : a ≠ 0) : iv a*sc a = 1 := by
  rw [C_comm,sciv ha]
lemma scUnit {a : Pol} (ha : a ≠ 0) : IsUnit (sc a) :=
  ⟨⟨_,_,sciv ha,ivsc ha⟩,rfl⟩
lemma sc_mul (a b : Pol) : sc (a*b) = sc a * sc b := by simp [sc]
lemma sc_add (a b : Pol) : sc (a+b) = sc a + sc b := by simp [sc]
lemma emb_sc (x : Alg) (r : Pol) : emb (Tw.C r*x) = sc r*emb x := by
  rw [map_mul,emb_C]

def fract (x : Alg) (r : Pol) := iv r * emb x
lemma unfract (x : Alg) {r : Pol} (hr : r ≠ 0) : sc r * fract x r = emb x := by
  rw [fract,← mul_assoc,sciv hr,one_mul]
lemma fract1 (x : Alg) : fract x 1 = emb x := by simp [fract,iv]
lemma fract_mul (x y : Alg) (r s : Pol) :
    fract x r * fract y s = fract (x*y) (r*s) := by
  have e : iv (r*s) = iv r * iv s := by unfold iv; rw [map_mul,mul_inv, map_mul]
  unfold fract
  rw [e,map_mul,mul_assoc,← mul_assoc (emb x),← C_comm,mul_assoc,mul_assoc]
lemma fract_add (x y : Alg) {r s : Pol} (hr : r ≠ 0) (hs : s ≠ 0) :
    fract x r + fract y s = fract (Tw.C s * x + Tw.C r * y) (r*s) := by
  apply (IsUnit.mul_right_inj (scUnit (mul_ne_zero hr hs))).mp
  rw [unfract _ (mul_ne_zero hr hs),mul_add,map_add,emb_sc,emb_sc,sc_mul,
    mul_assoc _ _ (fract y s),unfract y hs,C_comm (κ r) (sc s),mul_assoc,unfract x hr]
lemma existsFract (x : D) : ∃ r : Pol, r ≠ 0 ∧ ∃ a : Alg, x = fract a r := by
  induction x using Tw.ind with
  | zero => exact ⟨1,one_ne_zero,0,by simp [fract]⟩
  | add x y hx hy =>
    obtain ⟨r,hr,a,rfl⟩ := hx
    obtain ⟨s,hs,b,rfl⟩ := hy
    exact ⟨_,mul_ne_zero hr hs,_,fract_add a b hr hs⟩
  | sing p k =>
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective Pol k
    exact ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp hb,el p a,by
      rw [fract,emb_el,C_el,div_eq_mul_inv,mul_comm]⟩

def A : Subring D where
  carrier x := ∃ r : Pol, Good r ∧ ∃ a : Alg, x = fract a r
  one_mem' := ⟨1,good1,1,by rw [fract1,map_one]⟩
  zero_mem' := ⟨1,good1,0,by rw [fract1,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨r,hr,a,rfl⟩ ⟨s,hs,b,rfl⟩
    exact ⟨_,goodMul hr hs,_,fract_add a b (good_ne hr) (good_ne hs)⟩
  mul_mem' := by
    rintro _ _ ⟨r,hr,a,rfl⟩ ⟨s,hs,b,rfl⟩
    exact ⟨_,goodMul hr hs,_,fract_mul a b _ _⟩
  neg_mem' := by
    rintro _ ⟨r,hr,a,rfl⟩
    exact ⟨r,hr,-a,by simp [fract]⟩

lemma embA (x : Alg) : emb x ∈ A := ⟨1,good1,x,(fract1 x).symm⟩
lemma scA (r : Pol) : sc r ∈ A := by unfold sc; rw [← emb_C]; exact embA _
lemma ivA {r : Pol} (h : Good r) : iv r ∈ A := ⟨r,h,1,by simp [fract]⟩

def J (i : I) : AddSubgroup D where
  carrier x := ∃ r : Pol, Good r ∧ ∃ a : Alg, res i a = 0 ∧ x = fract a r
  zero_mem' := ⟨1,good1,0,map_zero _,by rw [fract1,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨r,hr,a,ha,rfl⟩ ⟨s,hs,b,hb,rfl⟩
    exact ⟨_,goodMul hr hs,_,by simp [ha,hb],fract_add a b (good_ne hr) (good_ne hs)⟩
  neg_mem' := by
    rintro _ ⟨r,hr,a,ha,rfl⟩
    exact ⟨r,hr,-a,by simp [ha],by simp [fract]⟩

open Orbit
lemma subJ (i : I) : J i ≤ A.toAddSubgroup := by
  rintro _ ⟨r,h,a,_,e⟩; exact ⟨r,h,a,e⟩
lemma rightJ (i : I) (x : D) (hx : x ∈ J i) : Acts x A.toAddSubgroup (J i) := by
  obtain ⟨r,hr,a,ha,rfl⟩ := hx
  rintro _ ⟨s,hs,b,rfl⟩
  exact ⟨_,goodMul hr hs,_,by rw [map_mul,ha,zero_mul],fract_mul a b _ _⟩
lemma leftJ (i : I) (x : D) (hx : x ∈ A) : Acts x (J i) (J i) := by
  obtain ⟨r,hr,a,rfl⟩ := hx
  rintro _ ⟨s,hs,b,hb,rfl⟩
  exact ⟨_,goodMul hr hs,_,by rw [map_mul,hb,mul_zero],fract_mul a b _ _⟩
lemma embJ {i : I} {x : Alg} (hx : res i x = 0) : emb x ∈ J i :=
  ⟨1,good1,x,hx,(fract1 x).symm⟩
lemma scJ {i : I} {r : Pol} (hr : cut i r = 0) : sc r ∈ J i := by
  unfold sc; rw [← emb_C]; exact embJ (by rw [res_C,hr,map_zero])
lemma tJ (i : I) : sc (T i) ∈ J i := scJ (by simp)
lemma CJnz {a : Pol} (ha : a ≠ 0) : (Tw.C a : Alg) ≠ 0 := by
  intro h
  have he := congrArg (fun z : Alg => z.val nil) h
  apply ha; simpa [val_C] using he
lemma properJ (i : I) : (1:D) ∉ J i := by
  rintro ⟨r,hr,a,ha,h⟩
  have e : sc r = emb a := by simpa [← h] using unfract a (good_ne hr)
  have he := emb_inj ((emb_C r).trans e)
  rw [← he,res_C] at ha
  exact CJnz (hr i) ha

lemma simpleJ (i : I) (x : D) (hx : x ∈ A) (h : x ∉ J i) :
    ∃ y ∈ A, 1-x*y ∈ J i := by
  obtain ⟨r,hr,a,rfl⟩ := hx
  have hn : res i a ≠ 0 := fun e => h ⟨r,hr,a,e,rfl⟩
  obtain ⟨s,hs,b,e⟩ := centralRel a (res i) hn
  rw [res_C] at hs e
  obtain ⟨t,ht,et⟩ := good_mod i (r := s) (fun h0 => hs (by rw [h0,map_zero]))
  refine ⟨sc r * fract b t,A.mul_mem (scA _) ⟨t,ht,b,rfl⟩,t,ht,Tw.C t-a*b,?_,?_⟩
  · rw [map_sub,res_C,e,et,sub_self]
  rw [← mul_assoc,← C_comm (κ r),unfract _ (good_ne hr)]
  unfold fract
  rw [map_sub,emb_C,map_mul,mul_sub,ivsc (good_ne ht),← mul_assoc (iv t), C_comm (κ t)⁻¹ (emb a),mul_assoc]

lemma permD_sc (e : Equiv.Perm I) (a : Pol) : permD e (sc a) = sc (perm e a) := by
  have h : permA e (Tw.C a) = Tw.C (perm e a) := by
    change permA e (el nil a) = el nil _
    rw [perm_el]; simp [re,nil]
  unfold sc; rw [← emb_C,permD_emb,h,emb_C]
lemma permD_fract (e : Equiv.Perm I) (a : Alg) {r : Pol} (hr : Good r) :
    permD e (fract a r) = fract (permA e a) (perm e r) := by
  have h := good_ne (goodPerm e hr)
  apply (IsUnit.mul_right_inj (scUnit h)).mp
  rw [unfract _ h,← permD_sc,← map_mul,unfract _ (good_ne hr),permD_emb]
lemma perm_mem (e : Equiv.Perm I) (x : D) (hx : x ∈ A) : permD e x ∈ A := by
  obtain ⟨r,hr,a,rfl⟩ := hx
  exact ⟨_,goodPerm e hr,_,permD_fract e a hr⟩
lemma perm_memJ (e : Equiv.Perm I) (i : I) (x : D) (hx : x ∈ J i) :
    permD e x ∈ J (e i) := by
  obtain ⟨r,hr,a,ha,rfl⟩ := hx
  exact ⟨_,goodPerm e hr,permA e a,by rw [permRes,ha,map_zero],permD_fract e a hr⟩
lemma act_mem (e : Equiv.Perm I) (x : D) : act e x ∈ A ↔ x ∈ A := by
  change permD e x ∈ A ↔ _
  refine ⟨fun h => ?_,perm_mem e x⟩
  simpa only [permD_inv] using perm_mem e.symm _ h
lemma act_memJ (e : Equiv.Perm I) (i : I) (x : D) : act e x ∈ J (e i) ↔ x ∈ J i := by
  change permD e x ∈ J (e i) ↔ _
  refine ⟨fun h => ?_,perm_memJ e i x⟩
  simpa only [permD_inv,Equiv.symm_apply_apply] using perm_memJ e.symm _ _ h

lemma separate (i j : I) (h : i ≠ j) :
    ∃ a ∈ J i, 1-a ∈ J j ∧ ∀ x : D, a*x = x*a := by
  have hg := sep_good i j h
  refine ⟨sc (T i)*iv (T i+T j),rightJ i _ (tJ i) _ (ivA hg),?_,?_⟩
  · have e := sciv (good_ne hg)
    rw [sc_add,add_mul] at e
    rw [← e,add_sub_cancel_left]
    exact rightJ j _ (tJ j) _ (ivA hg)
  · intro x
    unfold sc iv; rw [← map_mul,C_comm]

lemma clear2 (x y : D) : ∃ t : Dˣ, (t:D) ∈ J 0 ∧ x*t ∈ A ∧ y*t ∈ A := by
  obtain ⟨r,hr,a,rfl⟩ := existsFract x
  obtain ⟨s,hs,b,rfl⟩ := existsFract y
  have hu := scUnit (mul_ne_zero (mul_ne_zero hr hs) (show T 0 ≠ 0 from MvPolynomial.X_ne_zero _))
  refine ⟨hu.unit,?_,?_,?_⟩
  · change sc _ ∈ _
    rw [sc_mul]; exact leftJ _ _ (scA _) _ (tJ _)
  · change _ * sc (r*s*T 0) ∈ A
    rw [sc_mul,sc_mul,← mul_assoc,← mul_assoc,← C_comm (κ r),unfract _ hr]
    exact A.mul_mem (A.mul_mem (embA _) (scA _)) (scA _)
  · change _ * sc (r*s*T 0) ∈ A
    rw [mul_comm r,sc_mul,sc_mul,← mul_assoc,← mul_assoc,← C_comm (κ s),unfract _ hs]
    exact A.mul_mem (A.mul_mem (embA _) (scA _)) (scA _)

lemma symm_erase {s : Finset I} {i : I} (h : i ∈ s) : ({i} : Finset I) ∆ s.erase i = s := by
  ext j
  by_cases e : j = i
  · subst j; simp [Finset.mem_symmDiff,h]
  · simp [Finset.mem_symmDiff,e]

lemma rmY (i : I) (p : W) (r : Pol) (h : i ∈ p.2) :
    ∃ c : Alg, el p r = Yg i * c := by
  have hh : ({i} : Finset I) ∩ p.2.erase i = ∅ := singleton_inter_of_notMem (notMem_erase _ _)
  by_cases e : i ∈ p.1
  · exact ⟨el (p.1,p.2.erase i) (-r), by
      simp [Yg,scalar,join,hh,singleton_inter_of_mem e,symm_erase h]⟩
  · exact ⟨el (p.1,p.2.erase i) r, by
      simp [Yg,scalar,join,hh,singleton_inter_of_notMem e,symm_erase h]⟩

lemma rmX (i : I) (p : W) (r : Pol) :
    ∃ b : Alg, el p r - el (eraseX i p) r = (1-Xg i)*b := by
  by_cases h : i ∈ p.1
  · have hh : ({i} : Finset I) ∩ p.1.erase i = ∅ := singleton_inter_of_notMem (notMem_erase _ _)
    have e : Xg i * el (eraseX i p) r = el p r := by
      simp [Xg,eraseX,scalar,join,hh,symm_erase h]
    exact ⟨-el (eraseX i p) r,by rw [mul_neg,sub_mul,one_mul,e,neg_sub]⟩
  · exact ⟨0,by simp [eraseX,erase_eq_of_notMem h]⟩

lemma qqAlg (i : I) : (1-Xg i)*(1+Xg i) = -Tw.C (T i) := by
  rw [sub_mul,one_mul,mul_add,mul_one,Xsq,map_add,map_one]; abel

lemma rep (i : I) (a : Alg) :
    ∃ b c : Alg, a - res i a = (1-Xg i)*b+Yg i*c := by
  induction a using Tw.ind with
  | zero => exact ⟨0,0,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,v,h⟩ := ha
    obtain ⟨s,t,k⟩ := hb
    exact ⟨u+s,v+t,by rw [map_add,add_sub_add_comm,h,k,mul_add,mul_add]; abel⟩
  | sing p r =>
    rw [res_el,resEl]
    split
    next h =>
      obtain ⟨c,hc⟩ := rmY i p r h
      exact ⟨0,c,by rw [hc,sub_zero,mul_zero,zero_add]⟩
    next =>
      obtain ⟨b,hb⟩ := rmX i p r
      obtain ⟨s,hs⟩ := cut_dvd i r
      refine ⟨b-(1+Xg i)*el (eraseX i p) s,0,?_⟩
      rw [mul_zero,add_zero,mul_sub,← mul_assoc,qqAlg,neg_mul,sub_neg_eq_add,← hb,
        C_el,← hs,sub_eq_add_neg r,el_add]
      have e : (el (eraseX i p) (-cut i r) : Alg) = -el (eraseX i p) (cut i r) := by
        apply Tw.ext; simp
      rw [e]; abel

def gX (i : I) := emb (Xg i)
def gY (i : I) := emb (Yg i)
def q (i : I) := 1-gX i
def q' (i : I) := 1+gX i
lemma qJ (i : I) : q i ∈ J i := by
  have h := embJ (i := i) (x := 1-Xg i) (by simp)
  simpa [q,gX] using h
lemma yJ (i : I) : gY i ∈ J i := embJ (res_Y _)
lemma qA (i : I) : q i ∈ A := subJ i (qJ i)
lemma yA (i : I) : gY i ∈ A := embA _
lemma yy (i : I) : gY i*gY i = sc (T i)*sc (Z i) := by
  unfold gY; rw [← map_mul,Ysq,emb_C,← sc_mul]
lemma qq (i : I) : q i*q' i = -sc (T i) := by
  simpa only [q,q',gX,sc,map_mul,map_sub,map_add,map_one,map_neg,emb_C] using congrArg emb (qqAlg i)
lemma qp (i : I) : q' i*q i = -sc (T i) := by
  rw [← qq]; unfold q q'; noncomm_ring
lemma xy (i : I) : gX i*gY i = -(gY i*gX i) := by
  unfold gX gY; rw [← map_mul,XY,map_neg,map_mul]
lemma qy (i : I) : q i*gY i = gY i*q' i := by
  unfold q q'; rw [sub_mul,one_mul,xy,sub_neg_eq_add,mul_add,mul_one]
lemma py (i : I) : q' i*gY i = gY i*q i := by
  unfold q q'; rw [add_mul,one_mul,xy,← sub_eq_add_neg,mul_sub,mul_one]

lemma decompJ (i : I) (x : D) (hx : x ∈ J i) :
    ∃ b ∈ A, ∃ c ∈ A, x = q i*b + gY i*c := by
  obtain ⟨r,hr,a,ha,rfl⟩ := hx
  obtain ⟨b,c,e⟩ := rep i a
  rw [ha,sub_zero] at e
  refine ⟨fract b r,⟨r,hr,b,rfl⟩,fract c r,⟨r,hr,c,rfl⟩,?_⟩
  rw [e,fract,map_add,map_mul,map_mul,map_sub,map_one,mul_add]
  change iv r * (q i * emb b) + iv r * (gY i * emb c) = _
  rw [← mul_assoc,← mul_assoc,C_comm (κ r)⁻¹ (q i),C_comm (κ r)⁻¹ (gY i),
    mul_assoc,mul_assoc (gY i)]
  rfl

def yi (i : I) : D := iv (T i * Z i)*gY i
lemma tne (i : I) : T i ≠ 0 := MvPolynomial.X_ne_zero _
lemma yyi (i : I) : gY i * yi i = 1 := by
  rw [yi,← mul_assoc,← C_comm (κ (T i * Z i))⁻¹,mul_assoc,yy,← sc_mul]
  exact ivsc (mul_ne_zero (tne _) (good_ne (goodZ i)))
lemma yiy (i : I) : yi i * gY i = 1 := by
  rw [yi,mul_assoc,yy,← sc_mul]
  exact ivsc (mul_ne_zero (tne _) (good_ne (goodZ i)))
lemma yunit (i : I) : IsUnit (gY i) := ⟨⟨_,_,yyi i,yiy i⟩,rfl⟩

lemma yiT (i : I) : yi i * sc (T i) = gY i * iv (Z i) := by
  apply (IsUnit.mul_right_inj (yunit i)).mp
  rw [← mul_assoc,yyi,one_mul,← mul_assoc,yy,mul_assoc,sciv (good_ne (goodZ i)),mul_one]

lemma actInv (i : I) : Acts (yi i*q' i) (J i) (J i) := by
  have h : yi i * q' i * q i ∈ J i := by
    rw [mul_assoc,qp,mul_neg,yiT]
    exact (J i).neg_mem (rightJ i _ (yJ i) _ (ivA (goodZ _)))
  have k : yi i * q' i * gY i ∈ J i := by
    rw [mul_assoc,py,← mul_assoc,yiy,one_mul]
    exact qJ i
  intro z hz
  obtain ⟨b,hb,c,hc,rfl⟩ := decompJ i z hz
  rw [mul_add,← mul_assoc,← mul_assoc _ (gY i)]
  exact (J i).add_mem (rightJ i _ h _ hb) (rightJ i _ k _ hc)

lemma frameJ (i : I) : ∃ u ∈ J i, ∃ v ∈ J i, ∃ a b,
    Acts a (J i) (J i) ∧ Acts b (J i) (J i) ∧ u*a + v*b = 1 := by
  have h : Good (1 + 1) := fun i => by simp
  let a := iv (1+1)
  have ha : a ∈ A := ivA h
  refine ⟨q i,qJ i,gY i,yJ i,a,yi i*q' i*a,leftJ _ _ ha,?_,?_⟩
  · intro z hz
    rw [mul_assoc]; exact actInv i _ (leftJ _ _ ha _ hz)
  · have e : q i+q' i = sc (1+1) := by
      rw [q,q',sc_add]; simp [sc]
    rw [← mul_assoc (gY i),← mul_assoc (gY i),yyi,one_mul,← add_mul,e]
    exact sciv (good_ne h)

lemma idemJ (i : I) (x : D) (hx : Acts x (J i) A.toAddSubgroup) : Acts x (J i) (J i) := by
  obtain ⟨u,hu,v,hv,a,b,ha,hb,e⟩ := frameJ i
  intro z hz
  have h : x*z = x*u*(a*z)+x*v*(b*z) := by
    rw [mul_assoc x u,mul_assoc x v,← mul_assoc u,← mul_assoc v,← mul_add,← add_mul,e,one_mul]
  rw [h]
  exact (J i).add_mem (leftJ i _ (hx _ hu) _ (ha _ hz)) (leftJ i _ (hx _ hv) _ (hb _ hz))

def data : OrderData D where
  A := A
  s := act (Equiv.addRight (1:I))
  stable := act_mem _
  J n := J n
  sub n := subJ n
  right n := rightJ n
  left n := leftJ n
  shift n x := by
    rw [Nat.cast_add,Nat.cast_one]
    exact act_memJ (Equiv.addRight (1:I)) n x
  sep n := separate 0 ((n+1:ℕ):I) (by change (0:ℤ) ≠ ↑(n+1:ℕ); omega)
  idem := idemJ 0
  proper := properJ 0
  simple := simpleJ 0
  frame n := by
    obtain ⟨u,hu,v,hv,a,b,ha,hb,e⟩ := frameJ n
    exact ⟨u,hu,v,hv,a,b,fun z hz => subJ _ (ha z hz),fun z hz => subJ _ (hb z hz),e⟩
  cent := ⟨(scUnit (tne 0)).unit,tJ 0,C_comm _⟩
  unit n := ⟨(scUnit (tne n)).unit,tJ n⟩
  clear := clear2

-- yᵢ 使 xᵢ 改变符号，把两种特化互换。由此可处理 Jᵢ / yᵢA。
lemma normalAlg (i : I) (a : Alg) :
    ∃ b : Alg, a*Yg i = Yg i*b ∧ Yg i*a = b*Yg i := by
  induction a using Tw.ind with
  | zero => exact ⟨0,by simp⟩
  | add a b h k =>
    obtain ⟨c,hc,hc'⟩ := h
    obtain ⟨d,hd,hd'⟩ := k
    exact ⟨c+d,by simp [mul_add,add_mul,hc,hd,hc',hd']⟩
  | sing p r =>
    have e : join p (∅,{i}) = join (∅,{i}) p := by
      simp [join,symmDiff_comm]
    by_cases h : i ∈ p.1
    · have f : Yg i * el p r = -(el p r * Yg i) := by
        apply Tw.ext
        simp [Yg,e,scalar,singleton_inter_of_mem h,inter_comm p.2 {i}]
      exact ⟨-el p r,by rw [mul_neg,neg_mul,f,neg_neg]; exact ⟨rfl,rfl⟩⟩
    · have f : Yg i * el p r = el p r * Yg i := by
        simp [Yg,e,scalar,singleton_inter_of_notMem h,inter_comm p.2 {i}]
      exact ⟨el p r,f.symm,f⟩

lemma normalY (i : I) (x : D) (hx : x ∈ A) :
    ∃ b ∈ A, x*gY i = gY i*b ∧ gY i*x = b*gY i := by
  obtain ⟨r,hr,a,rfl⟩ := hx
  obtain ⟨b,h,k⟩ := normalAlg i a
  refine ⟨fract b r,⟨r,hr,b,rfl⟩,?_,?_⟩
  · unfold fract gY
    rw [mul_assoc,← map_mul,h,map_mul,← mul_assoc, C_comm (κ r)⁻¹,mul_assoc]
  · unfold fract gY
    rw [← mul_assoc,← C_comm (κ r)⁻¹,mul_assoc,← map_mul,k,map_mul,mul_assoc]

def Y (i : I) : AddSubgroup D where
  carrier x := ∃ a ∈ A, x = gY i*a
  zero_mem' := ⟨0,A.zero_mem,(mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,A.add_mem ha hb,(mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,A.neg_mem ha,(mul_neg _ _).symm⟩

lemma rightY (i : I) (x : D) (hx : x ∈ Y i) : Acts x A.toAddSubgroup (Y i) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact fun b hb => ⟨a*b,A.mul_mem ha hb,mul_assoc _ _ _⟩

lemma flipJ (i : I) (x z : D) (h : x ∈ J i) (e : x*gY i = gY i*z) :
    q i*z ∈ Y i := by
  obtain ⟨a,ha,b,hb,rfl⟩ := decompJ i x h
  obtain ⟨c,hc,hac,_⟩ := normalY i a ha
  have he : z = q' i*c + b*gY i := by
    apply (IsUnit.mul_right_inj (yunit i)).mp
    rw [← e,add_mul,mul_assoc,hac,← mul_assoc,qy,mul_add,mul_assoc,mul_assoc]
  rw [he,mul_add,← mul_assoc,qq,← mul_assoc (q i)]
  obtain ⟨d,hd,he',_⟩ := normalY i _ (A.mul_mem (qA i) hb)
  apply (Y i).add_mem
  · refine ⟨-(gY i*iv (Z i)*c),A.neg_mem (A.mul_mem
      (A.mul_mem (yA i) (ivA (goodZ i))) hc),?_⟩
    rw [mul_neg,← mul_assoc,← mul_assoc,yy,mul_assoc (sc (T i)),sciv (good_ne (goodZ i)),mul_one,neg_mul]
  · exact ⟨d,hd,he'⟩

lemma stepJ (i : I) (z : D) (hz : z ∈ J i) (hn : z ∉ Y i) :
    ∃ a ∈ A, q i-z*a ∈ Y i := by
  obtain ⟨u,hu,v,hv,rfl⟩ := decompJ i z hz
  obtain ⟨w,hw,_,e⟩ := normalY i u hu
  have hw' : w ∉ J i := fun h =>
    hn ((Y i).add_mem (flipJ i w u h e.symm) ⟨v,hv,rfl⟩)
  obtain ⟨b,hb,k⟩ := simpleJ i w hw hw'
  obtain ⟨a,ha,f,_⟩ := normalY i b hb
  have g : (1-w*b)*gY i = gY i*(1-u*a) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,mul_assoc,f,← mul_assoc,← e,mul_assoc]
  have hh := flipJ i _ _ k g
  rw [mul_sub,mul_one,← mul_assoc] at hh
  refine ⟨a,ha,?_⟩
  rw [add_mul,← sub_sub]
  exact (Y i).sub_mem hh (rightY i _ ⟨v,hv,rfl⟩ _ ha)

-- 非零右理想含非零中心多项式。剥去可逆因子后，只剩有限个 tᵢ。
-- 每个 tᵢA = yᵢ²A，利用 yᵢA ⊆ Jᵢ ⊆ A 的两个简单因子逐层传递升链稳定性。
structure Chain where
  F : ℕ → AddSubgroup D
  mono : Monotone F
  mul : ∀ n z, z ∈ F n → Acts z A.toAddSubgroup (F n)

namespace Chain
variable (c : Chain)
def fixed (p : D) (L : AddSubgroup D) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, ∀ z ∈ L, p*z ∈ c.F m → p*z ∈ c.F n
abbrev holds (p : D) := c.fixed p A.toAddSubgroup

lemma extend (p : D) (L H : AddSubgroup D) (d : D)
    (hl : ∀ z ∈ L, Acts z A.toAddSubgroup L)
    (hd : ∀ z ∈ H, ∃ b ∈ A, z-d*b ∈ L)
    (hs : ∀ z ∈ H, z ∉ L → ∃ a ∈ A, d-z*a ∈ L)
    (hf : c.fixed p L) : c.fixed p H := by
  obtain ⟨n,hn⟩ := hf
  by_cases h : ∃ k, ∃ z ∈ H, z ∉ L ∧ p*z ∈ c.F k
  · obtain ⟨k,z,hz,hz',hk⟩ := h
    obtain ⟨a,ha,ea⟩ := hs _ hz hz'
    refine ⟨max n k,fun m hm x hx hxm => ?_⟩
    obtain ⟨b,hb,eb⟩ := hd _ hx
    have ex : x-z*a*b ∈ L := by
      have he := L.add_mem eb (hl _ ea _ hb)
      rw [sub_mul,sub_add_sub_cancel] at he
      exact he
    have ey : p*(z*a*b) ∈ c.F (max n k) := by
      rw [← mul_assoc,← mul_assoc]
      exact c.mono (le_max_right n k) (c.mul k _ (c.mul k _ hk _ ha) _ hb)
    have ew := (c.F m).sub_mem hxm (c.mono hm ey)
    rw [← mul_sub] at ew
    have eu := c.mono (le_max_left n k) (hn m (le_trans (le_max_left n k) hm) _ ex ew)
    rw [mul_sub] at eu
    simpa only [sub_add_cancel] using (c.F _).add_mem eu ey
  · refine ⟨n,fun m hm z hz hzm => hn m hm z ?_ hzm⟩
    by_contra he
    exact h ⟨m,z,hz,he,hzm⟩

lemma raiseY (i : I) (p : D) (h : c.holds (p*gY i)) : c.holds p := by
  apply c.extend p (J i) _ 1 (rightJ i) _ (simpleJ i)
  · apply c.extend p (Y i) _ (q i) (rightY i) _ (stepJ i)
    · obtain ⟨n,hn⟩ := h
      refine ⟨n,?_⟩
      rintro m hm _ ⟨a,ha,rfl⟩
      rw [← mul_assoc]; exact hn _ hm a ha
    · intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := decompJ _ _ hz
      exact ⟨_,ha,b,hb,add_sub_cancel_left _ _⟩
  · intro z hz
    exact ⟨z,hz,by simp⟩

lemma raiseT (i : I) (p : D) (h : c.holds (p*sc (T i))) : c.holds p := by
  apply c.raiseY i
  apply c.raiseY i
  rw [mul_assoc,yy,← mul_assoc]
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun m hm z hz => ?_⟩
  rw [mul_assoc]
  exact hn m hm _ (A.mul_mem (scA _) hz)

lemma raisePol {r : Pol} (hr : r ≠ 0) (p : D) (h : c.holds (p*sc r)) : c.holds p := by
  refine wf_factor r hr (fun a => ∀ p, c.holds (p*sc a) → c.holds p) ?_ ?_ p h
  · intro a ha z hz
    obtain ⟨n,hn⟩ := hz
    refine ⟨n,fun m hm x hx => ?_⟩
    have e := hn m hm _ (A.mul_mem (ivA ha) hx)
    rw [← mul_assoc,mul_assoc z,sciv (good_ne ha),mul_one] at e
    exact e
  · intro i a ih z hh
    rw [sc_mul,← mul_assoc] at hh
    exact c.raiseT i z (ih _ hh)

lemma fin (hc : ∀ n, c.F n ≤ A.toAddSubgroup) : c.holds 1 := by
  by_cases h : ∃ n, ∃ x ∈ c.F n, x ≠ 0
  · obtain ⟨n,x,hx,hn⟩ := h
    obtain ⟨r,hr,a,e⟩ := hc _ hx
    subst x
    have ha : a ≠ 0 := by rintro rfl; simp [fract] at hn
    obtain ⟨s,hs,b,hb⟩ := centralRel a (RingHom.id Alg) ha
    change a*b = Tw.C s at hb
    change (Tw.C s : Alg) ≠ 0 at hs
    have hs' : s ≠ 0 := fun h0 => hs (by rw [h0,map_zero])
    have he := c.mul n _ hx _ (scA r)
    rw [← C_comm (κ r),unfract a (good_ne hr)] at he
    have hf := c.mul n _ he _ (embA b)
    rw [← map_mul,hb,emb_C] at hf
    apply c.raisePol hs'
    rw [one_mul]
    exact ⟨n,fun _ _ z hz _ => c.mul n _ hf _ hz⟩
  · refine ⟨0,fun m _ z _ hz => ?_⟩
    have e : 1*z = 0 := by by_contra hn; exact h ⟨m,_,hz,hn⟩
    rw [e]; exact (c.F 0).zero_mem
end Chain

open MulOpposite

lemma noethA : IsNoetherianRing Aᵐᵒᵖ := by
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  let G : ℕ → AddSubgroup D := fun n =>
    { carrier := fun x => ∃ a : A, op a ∈ f n ∧ a.val = x
      zero_mem' := ⟨0,(f n).zero_mem,rfl⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,(f n).add_mem ha hb,rfl⟩
      neg_mem' := by
        rintro _ ⟨a,ha,rfl⟩
        exact ⟨-a,(f n).neg_mem ha,rfl⟩ }
  let c : Chain :=
    { F := G
      mono := by
        rintro i j h _ ⟨a,ha,rfl⟩
        exact ⟨a,f.monotone h ha,rfl⟩
      mul := by
        rintro n _ ⟨a,ha,rfl⟩ b hb
        let b' : A := ⟨b,hb⟩
        exact ⟨a*b',(f n).smul_mem (op b') ha,rfl⟩ }
  have hc : ∀ n, c.F n ≤ A.toAddSubgroup := by
    rintro n _ ⟨a,_,rfl⟩
    exact a.property
  obtain ⟨n,hn⟩ := c.fin hc
  refine ⟨n,fun m hm => le_antisymm (f.monotone hm) ?_⟩
  intro x hx
  have h := hn m hm _ x.unop.property
  rw [one_mul] at h
  obtain ⟨a,ha,he⟩ := h ⟨x.unop,hx,rfl⟩
  have : a = x.unop := Subtype.ext he
  subst a
  exact ha
end CliffordOrder

namespace Orbit.OrderData
universe u
variable {D : Type} [Ring D] (o : OrderData D)

def upUnit (t : Dˣ) : (ULift.{u} D)ˣ :=
  ⟨⟨(t : D)⟩,⟨((↑(t⁻¹)) : D)⟩,congrArg ULift.up t.val_inv,congrArg ULift.up t.inv_val⟩

def upOrder : OrderData (ULift.{u} D) where
  A := o.A.comap (ULift.ringEquiv : ULift.{u} D ≃+* D).toRingHom
  s := ((ULift.ringEquiv : ULift.{u} D ≃+* D).trans o.s).trans (ULift.ringEquiv : ULift.{u} D ≃+* D).symm
  J n := (o.J n).comap (ULift.ringEquiv : ULift.{u} D ≃+* D).toRingHom.toAddMonoidHom
  stable z := o.stable z.down
  sub n := fun {z} hz => o.sub n (show z.down ∈ o.J n from hz)
  right n z hz a ha := o.right n z.down hz a.down ha
  left n z hz a ha := o.left n z.down hz a.down ha
  shift n x := o.shift n x.down
  sep n := by
    obtain ⟨a,ha,hb,hc⟩ := o.sep n
    exact ⟨⟨a⟩,ha,hb,fun z => congrArg ULift.up (hc z.down)⟩
  idem x hx a ha := o.idem x.down (fun z hz => hx ⟨z⟩ hz) a.down ha
  proper := o.proper
  simple x hx hn := by
    obtain ⟨y,hy,h⟩ := o.simple x.down hx hn
    exact ⟨⟨y⟩,hy,h⟩
  frame n := by
    obtain ⟨w,hw,v,hv,a,b,ha,hb,e⟩ := o.frame n
    exact ⟨⟨w⟩,hw,⟨v⟩,hv,⟨a⟩,⟨b⟩,fun z hz => ha z.down hz,
      fun z hz => hb z.down hz,congrArg ULift.up e⟩
  cent := by
    obtain ⟨t,ht,hc⟩ := o.cent
    exact ⟨upUnit.{u} t,ht,fun x => congrArg ULift.up (hc x.down)⟩
  unit n := by
    obtain ⟨t,ht⟩ := o.unit n
    exact ⟨upUnit.{u} t,ht⟩
  clear x y := by
    obtain ⟨t,ht,hx,hy⟩ := o.clear x.down y.down
    exact ⟨upUnit.{u} t,ht,hx,hy⟩

def liftEquiv : o.A ≃+* (upOrder.{u} o).A where
  toFun a := ⟨⟨a.val⟩,a.property⟩
  invFun a := ⟨a.val.down,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem refuteAll [IsNoetherianRing o.Aᵐᵒᵖ] :
    ¬ (type_of% @OMA.S_mo_436248.main.{u}) := by
  have : IsNoetherianRing (upOrder.{u} o).Aᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv _ (RingEquiv.op (liftEquiv.{u} o))
  exact (upOrder.{u} o).refute
end Orbit.OrderData
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436248.main) := by
  have : IsNoetherianRing CliffordOrder.data.Aᵐᵒᵖ := CliffordOrder.noethA
  exact Orbit.OrderData.refuteAll CliffordOrder.data
