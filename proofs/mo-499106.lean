import OMAStatements.S_mo_499106
import Mathlib

-- Problem: mo-499106
-- Upstream: https://mathoverflow.net/questions/499106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_499106
open OMA.S_mo_499106 MvPolynomial
universe u
variable {k : Type u} [Field k] {n : ℕ}

private abbrev R (k : Type u) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
private abbrev H (k : Type u) [Field k] (n j : ℕ) := homogeneousSubmodule (Fin n) k j
private abbrev Q (I : Ideal (R k n)) (j : ℕ) := H k n j ⧸ idealDegreePart I j

private theorem regular_exists [Infinite k] (I : Ideal (R k n)) (hs : IsSaturated I) :
    ∃ L : R k n, L.IsHomogeneous 1 ∧ ∀ f : R k n, L * f ∈ I → f ∈ I := by
  have := (associatedPrimes.finite (R k n) (R k n ⧸ I)).to_subtype
  obtain ⟨L, hL⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : associatedPrimes (R k n) (R k n ⧸ I) => (p.1.restrictScalars k).comap (H k n 1).subtype)
    fun p h => by
      obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp p.2
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf : f ∈ I := hs f fun i => by
        have hh : X i ∈ p.1 := (h ▸ trivial : (⟨X i, isHomogeneous_X k i⟩ : H k n 1) ∈
          (p.1.restrictScalars k).comap (H k n 1).subtype)
        rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hh
        exact ⟨1, by simpa [smul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mp hh⟩
      apply hp.ne_top
      rw [hx, Ideal.Quotient.eq_zero_iff_mem.mpr hf, Submodule.colon_singleton_zero]
  refine ⟨L.1, L.2, fun f hf => by_contra fun hn => ?_⟩
  have hz : L.1 ∈ ⋃ p ∈ associatedPrimes (R k n) (R k n ⧸ I), (p : Set (R k n)) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨Ideal.Quotient.mk I f, fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h),
      Ideal.Quotient.eq_zero_iff_mem.mpr hf⟩
  obtain ⟨p, hp, hLp⟩ := Set.mem_iUnion₂.mp hz
  exact hL ⟨p, hp⟩ hLp

private noncomputable def multH (L : R k n) (hL : L.IsHomogeneous 1) (j : ℕ) :
    H k n j →ₗ[k] H k n (j + 1) :=
  (LinearMap.mulLeft k L).restrict fun _ hf => by simpa [Nat.add_comm] using hL.mul hf

private noncomputable def multQ (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) : Q I j →ₗ[k] Q I (j + 1) :=
  (idealDegreePart I j).mapQ (idealDegreePart I (j + 1)) (multH L hL j) fun _ hf => I.mul_mem_left L hf

private theorem multQ_inj (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (hreg : ∀ f, L * f ∈ I → f ∈ I) (j : ℕ) :
    Function.Injective (multQ I L hL j) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hreg _ ((Submodule.Quotient.mk_eq_zero (idealDegreePart I (j+1))).mp hy))

private theorem multQ_surj_iff (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) :
    Function.Surjective (multQ I L hL j) ↔
      ∀ f ∈ H k n (j+1), ∃ g ∈ H k n j, f - L * g ∈ I := by
  constructor
  · intro hs f hf
    obtain ⟨y, hy⟩ := hs (Submodule.Quotient.mk ⟨f,hf⟩)
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have := (Submodule.Quotient.eq _).mp hy.symm
    exact ⟨g, g.2, this⟩
  · intro hs y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g,hg,hfg⟩ := hs f f.2
    exact ⟨Submodule.Quotient.mk ⟨g,hg⟩, ((Submodule.Quotient.eq (idealDegreePart I (j+1))).mpr hfg).symm⟩

private theorem surj_next (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) (hs : Function.Surjective (multQ I L hL j)) :
    Function.Surjective (multQ I L hL (j+1)) := by
  rw [multQ_surj_iff] at hs ⊢
  intro f hf
  change f ∈ homogeneousSubmodule (Fin n) k (j+1+1) at hf
  rw [← homogeneousSubmodule_one_pow, pow_succ, homogeneousSubmodule_one_pow] at hf
  refine Submodule.mul_induction_on hf (fun f hf x hx => ?_) ?_
  · obtain ⟨g,hg,hfg⟩ := hs f hf
    refine ⟨g*x, homogeneousSubmodule_mul j 1 (Submodule.mul_mem_mul hg hx), ?_⟩
    convert I.mul_mem_left x hfg using 1
    ring
  · rintro f g ⟨a,ha,hfa⟩ ⟨b,hb,hgb⟩
    refine ⟨a+b, add_mem ha hb, ?_⟩
    convert I.add_mem hfa hgb using 1
    ring

private theorem first_part [Infinite k] (I : Ideal (R k n)) (c : ℕ)
    (hc : 1 ≤ c) (hs : IsSaturated I) (he : HasConstantHilbertPoly I c) :
    (∀ j : ℕ, hilbertFunction I j ≤ hilbertFunction I (j+1)) ∧
    (∀ j : ℕ, hilbertFunction I j = hilbertFunction I (j+1) →
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j) ∧
    (∀ j ≥ c-1, hilbertFunction I j = c) := by
  have (j : ℕ) : Module.Finite k (H k n j) := .of_fg (homogeneousSubmodule_fg _ _ _)
  obtain ⟨L,hL,hreg⟩ := regular_exists I hs
  have hinj := multQ_inj I L hL hreg
  have hm (j : ℕ) : hilbertFunction I j ≤ hilbertFunction I (j+1) :=
    LinearMap.finrank_le_finrank_of_injective (hinj j)
  have hp (j : ℕ) (hj : hilbertFunction I j = hilbertFunction I (j+1)) (m : ℕ) (hm' : m ≥ j) :
      hilbertFunction I m = hilbertFunction I j := by
    have hall (m : ℕ) (hm : j ≤ m) : Function.Surjective (multQ I L hL m) := by
      induction m, hm using Nat.le_induction with
      | base => exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hj).mp (hinj j)
      | succ m _ ih => exact surj_next I L hL m ih
    induction m, hm' using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      exact (le_antisymm (LinearMap.finrank_le_finrank_of_surjective (hall m h)) (hm m)).trans ih
  refine ⟨hm,hp,fun j hj => ?_⟩
  obtain ⟨N,hN⟩ := he
  have hle (j : ℕ) : hilbertFunction I j ≤ c :=
    (monotone_nat_of_le_succ hm (le_max_left j N)).trans_eq (hN _ (le_max_right _ _))
  have hzero : hilbertFunction I 0 ≠ 0 := by
    intro hz
    have : Subsingleton (Q I 0) := Module.finrank_zero_iff.mp hz
    have h1 := (Submodule.Quotient.mk_eq_zero _).mp
      (Subsingleton.elim ((idealDegreePart I 0).mkQ ⟨1,isHomogeneous_one _ _⟩) 0)
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
    have : Subsingleton (Q I N) := Submodule.Quotient.subsingleton_iff.mpr
      (by simp [idealDegreePart, htop])
    have := hN N le_rfl
    rw [hilbertFunction, Module.finrank_zero_of_subsingleton] at this
    omega
  have hbound (j : ℕ) : hilbertFunction I j = c ∨ j+1 ≤ hilbertFunction I j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := hm j
      have := hle (j+1)
      have := hN _ (le_max_right j N)
      have := fun h => hp j h _ (le_max_left j N)
      omega
  have := hbound j
  have := hle j
  omega

private noncomputable def monIdeal (B : Set (Fin n →₀ ℕ)) : Ideal (R k n) :=
  Ideal.span ((fun e => monomial e (1 : k)) '' B)

private theorem mon_mem (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) (f : R k n) :
    f ∈ monIdeal B ↔ ∀ e ∈ f.support, e ∈ B := by
  rw [monIdeal, mem_ideal_span_monomial_image]
  exact ⟨fun h e he => let ⟨_,ha,hle⟩ := h e he; hB hle ha, fun h e he => ⟨e,h e he,le_rfl⟩⟩

private theorem mon_hom (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) :
    IsHomogeneousIdeal (monIdeal (k := k) B) := by
  intro f hf j
  rw [mon_mem B hB] at hf ⊢
  exact fun e he => hf e
    (Finset.mem_filter.mp (by simpa only [support_homogeneousComponent] using he)).1

private theorem mon_hf (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) (j : ℕ) :
    hilbertFunction (monIdeal (k := k) B) j =
      {e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B}.ncard := by
  let : Fintype {e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B} :=
    ((Finsupp.finite_of_degree_eq j).subset fun _ he => he.1).fintype
  let F : H k n j →ₗ[k] ({e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B} → k) :=
    LinearMap.pi fun e => lcoeff k e.1 ∘ₗ (H k n j).subtype
  have hker : LinearMap.ker F = idealDegreePart (monIdeal (k := k) B) j := by
    ext f
    refine LinearMap.mem_ker.trans <| funext_iff.trans <| Iff.trans ?_ (mon_mem B hB f.1).symm
    exact ⟨fun h e he => by_contra fun hn => mem_support_iff.mp he
        (h ⟨e, (f.2.degree_eq_sum_deg_support he).symm, hn⟩),
      fun h e => by_contra fun hn => e.2.2 (h _ (mem_support_iff.mpr hn))⟩
  have hsur : Function.Surjective F := fun v =>
    ⟨⟨∑ e, monomial e.1 (v e), IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.2.1⟩,
      funext fun e => by simp [F, Subtype.val_inj]⟩
  rw [hilbertFunction, ← hker, (F.quotKerEquivOfSurjective hsur).finrank_eq,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq _

private theorem two_upper (a b : Fin n) (P : ℕ → ℕ → Prop)
    (hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y') :
    IsUpperSet { e : Fin n →₀ ℕ | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)) } :=
  fun _ _ hef he hf => he ⟨fun i hia hib => Nat.le_zero.mp (hf.1 i hia hib ▸ hef i),
    hP _ _ _ _ (hef a) (hef b) hf.2⟩

private theorem two_hf (a b : Fin n) (hab : a ≠ b) (P : ℕ → ℕ → Prop)
    (hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y') (j m : ℕ)
    (h : ∀ x, x ≤ j ∧ P x (j-x) ↔ x < m) :
    hilbertFunction (monIdeal (k := k)
      { e : Fin n →₀ ℕ | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)) }) j = m := by
  have key : {e : Fin n →₀ ℕ | e.degree = j ∧ (∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)} =
      (fun x => Finsupp.single a x + Finsupp.single b (j-x)) '' Set.Iio m := by
    ext e
    constructor
    · rintro ⟨hd, h0, hp⟩
      have he : e = .single a (e a) + .single b (e b) := by
        conv_lhs => rw [← Finsupp.univ_sum_single e]
        exact Fintype.sum_eq_add a b hab fun i hi => by simp [h0 i hi.1 hi.2]
      have hs := congrArg Finsupp.degree he
      simp at hs
      have hb : j - e a = e b := by omega
      exact ⟨e a, (h _).mp ⟨by omega, hb ▸ hp⟩, by rw [he]; simp [hab, hb]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxj, hp⟩ := (h x).mpr hx
      exact ⟨by simp only [map_add, Finsupp.degree_single]; omega, fun i hia hib => by simp [Finsupp.single_eq_of_ne hia,
        Finsupp.single_eq_of_ne hib], by simpa [hab, hab.symm] using hp⟩
  rw [mon_hf _ (two_upper a b P hP)]
  simp only [Set.mem_ofPred_eq, not_not]
  rw [key, Set.ncard_image_of_injective _ fun x y hxy => by
    simpa [hab] using DFunLike.congr_fun hxy a, Set.ncard_Iio_nat]

private theorem second_part (n c : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ IsSaturated I ∧ HasConstantHilbertPoly I c ∧
      (∀ j < c-1, hilbertFunction I j = j+1) ∧
      (∀ j ≥ c-1, hilbertFunction I j = c) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
  let P (x _y : ℕ) : Prop := x < c
  have hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y' := fun _ _ _ _ h _ => h.trans_lt
  have hB := two_upper a b P hP
  have hfun (j : ℕ) := two_hf (k := k) a b hab P hP j (min (j+1) c) fun x => by simp only [P]; omega
  have hlarge (j : ℕ) (hj : j ≥ c-1) := (hfun j).trans (by omega : min (j+1) c = c)
  refine ⟨_, mon_hom _ hB, fun f hf => ?_, ⟨c-1, hlarge⟩, fun j hj => (hfun j).trans (by omega), hlarge⟩
  obtain ⟨N,hN⟩ := hf b
  rw [X_pow_eq_monomial, mon_mem _ hB] at hN
  rw [mon_mem _ hB]
  intro e he hgood
  exact hN (Finsupp.single b N + e) (by simpa [coeff_monomial_mul] using he)
    ⟨fun i hia hib => by simp [Finsupp.single_eq_of_ne hib, hgood.1 i hia hib],
      by simpa [Finsupp.single_eq_of_ne hab, P] using hgood.2⟩

private theorem third_part (n d : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ IsGeneratedInDegLe I d ∧ HasConstantHilbertPoly I 0 ∧
      hilbertFunction I (n*(d-1)) = 1 ∧ (∀ j > n*(d-1), hilbertFunction I j = 0) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let B : Set (Fin n →₀ ℕ) := {e | ∃ i, d < e i}
  have hB : IsUpperSet B := fun e f hef ⟨i,hi⟩ => ⟨i,hi.trans_le (hef i)⟩
  have hgen : IsGeneratedInDegLe (monIdeal (k := k) B) (d+1) := by
    refine ⟨Set.range (fun i : Fin n => X i ^ (d+1)), Ideal.ext fun f => ?_,
      Set.forall_mem_range.mpr fun i => ⟨_,le_rfl,isHomogeneous_X_pow i _⟩⟩
    simp_rw [X_pow_eq_monomial]
    rw [Set.range_comp' (monomial · (1:k)), mem_ideal_span_monomial_image, mon_mem B hB]
    simp only [Set.exists_range_iff, Finsupp.single_le_iff]
    rfl
  have hfun (j : ℕ) : hilbertFunction (monIdeal (k := k) B) j =
      {e : Fin n →₀ ℕ | e.degree = j ∧ ∀ i, e i ≤ d}.ncard := by
    simp [mon_hf B hB, B]
  have hlarge (j : ℕ) (hj : j > n*d) : hilbertFunction (monIdeal (k := k) B) j = 0 := by
    rw [hfun]
    refine (congrArg _ (Set.eq_empty_of_forall_notMem fun e he => ?_)).trans (Set.ncard_empty _)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => he.2 i
    rw [← Finsupp.degree_eq_sum, he.1] at this
    simp at this
    omega
  refine ⟨_,mon_hom B hB,hgen,⟨n*d+1,fun j hj => hlarge j (by omega)⟩,?_,hlarge⟩
  rw [hfun, Set.ncard_eq_one]
  refine ⟨Finsupp.equivFunOnFinite.symm fun _ => d, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨by simp [Finsupp.degree_eq_sum], fun _ => le_rfl⟩, fun f hf => Finsupp.ext fun i => ?_⟩⟩
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hf.2 i).mp
    (by rw [← Finsupp.degree_eq_sum, hf.1]; simp) i (Finset.mem_univ _)

private theorem fourth_part (n c M : ℕ) (hn : 2 ≤ n) (_hc : 1 ≤ c) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ HasConstantHilbertPoly I c ∧ hilbertFunction I (c+M) = c+1 ∧
      (∀ j ≥ c+M+1, hilbertFunction I j = c) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
  let P (x y : ℕ) : Prop := x < c ∨ x = c ∧ y ≤ M
  have hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y' := fun _ _ _ _ _ _ h => by
    simp only [P] at h ⊢; omega
  have hfun (j m : ℕ) := two_hf (k := k) a b hab P hP j m
  have hlarge (j : ℕ) (hj : j ≥ c+M+1) := hfun j c fun x => by simp only [P]; omega
  exact ⟨_, mon_hom _ (two_upper a b P hP), ⟨c+M+1, hlarge⟩,
    hfun _ _ fun x => by simp only [P]; omega, hlarge⟩

end OMA.Aux_mo_499106

theorem OMA.solution : type_of% @OMA.S_mo_499106.main := by
  intro k _
  exact ⟨fun _ I c _ hc _ hs he => OMA.Aux_mo_499106.first_part I c hc hs he,
    OMA.Aux_mo_499106.second_part, OMA.Aux_mo_499106.third_part, OMA.Aux_mo_499106.fourth_part⟩
