import OMAStatements.S_mo_158088
import Mathlib

open MvPolynomial OMA.S_mo_158088

namespace Aux158088

variable {k : Type} [Field k] {n : ℕ}

theorem smul_mk (K : Ideal (MvPolynomial (Fin (n + 1)) k)) (c b : MvPolynomial (Fin (n + 1)) k) :
    c • Ideal.Quotient.mk K b = Ideal.Quotient.mk K (c * b) := rfl

theorem ann {K : Ideal (MvPolynomial (Fin (n + 1)) k)} {u} (hu : u ∈ K) (w : MvPolynomial (Fin (n + 1)) k ⧸ K) :
    u • w = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact Ideal.Quotient.eq_zero_iff_mem.2 (K.mul_mem_right c hu)

/-- components of a multiple of a homogeneous element -/
theorem comp_mul (a : MvPolynomial (Fin (n + 1)) k) (e d : ℕ) :
    ∃ r, ∀ u : MvPolynomial (Fin (n + 1)) k, u.IsHomogeneous e → homogeneousComponent d (a * u) = r * u := by
  letI := @gradedAlgebra (Fin (n + 1)) k _
  refine ⟨if e ≤ d then homogeneousComponent (d - e) a else 0, fun u hu => ?_⟩
  rw [ite_mul, zero_mul, ← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule (Fin (n + 1)) k) d hu

/-- extension of a map on I to I + (u), with value zero on u -/
theorem extend {I K : Ideal (MvPolynomial (Fin (n + 1)) k)} (hI : Homog I) {u : MvPolynomial (Fin (n + 1)) k} {e : ℕ}
    (hu : u.IsHomogeneous e) (hreg : ∀ a, a * u ∈ I → a ∈ I) (huK : u ∈ K) (g : NormalSection I K) :
    ∃ ψ : NormalSection (I ⊔ Ideal.span {u}) K, ∀ (x : I) (y : Ideal.span {u}) (z : ↥(I ⊔ Ideal.span {u})),
      x.1 + y.1 = z.1 → ψ.1 z = g.1 x := by
  let F := LinearPMap.sup ⟨I, g.1⟩ ⟨Ideal.span {u}, 0⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain rfl : x = r * u := hxy
    show g.1 ⟨r * u, hx⟩ = 0
    rw [show (⟨r * u, hx⟩ : I) = u • ⟨r, hreg r hx⟩ from Subtype.ext (mul_comm r u), map_smul]
    exact ann huK _
  have hF : ∀ (x : I) (y : Ideal.span {u}) (z : ↥(I ⊔ Ideal.span {u})),
      x.1 + y.1 = z.1 → F.toFun z = g.1 x := fun x y z h =>
    (LinearPMap.sup_apply (f := ⟨I, g.1⟩) (g := ⟨_, 0⟩) _ x y z h).trans (add_zero _)
  refine ⟨⟨F.toFun, ?_⟩, hF⟩
  rintro d ⟨z, hz⟩ hd
  obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨r', hr'⟩ := comp_mul r e d
  obtain ⟨b, hb, hgb⟩ := g.2 d ⟨_, hI a ha d⟩ (homogeneousComponent_isHomogeneous d a)
  refine ⟨b, hb, (hF _ ⟨r' * u, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self u)⟩ _ ?_).trans hgb⟩
  show homogeneousComponent d a + r' * u = a + r * u
  rw [← hr' u hu, ← map_add]
  exact homogeneousComponent_eq_self hd

theorem mk_le {K K' : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : K ≤ K') {b b' : MvPolynomial (Fin (n + 1)) k}
    (hb : Ideal.Quotient.mk K b = Ideal.Quotient.mk K b') : Ideal.Quotient.mk K' b = Ideal.Quotient.mk K' b' :=
  Ideal.Quotient.eq.2 (h (Ideal.Quotient.eq.1 hb))

/-- restriction of a normal section to a smaller subscheme -/
theorem push {I K K' : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : K ≤ K') (g : NormalSection I K) :
    ∃ g' : NormalSection I K', RestrictsTo g g' := by
  have h1 : ∀ (a : I) b, g.1 a = Ideal.Quotient.mk K b →
      (Submodule.factor h).comp g.1 a = Ideal.Quotient.mk K' b := by
    intro a b hb
    rw [LinearMap.comp_apply, hb]
    rfl
  refine ⟨⟨(Submodule.factor h).comp g.1, ?_⟩, h1⟩
  intro d a ha
  obtain ⟨b, hb, hgb⟩ := g.2 d a ha
  exact ⟨b, hb, h1 a b hgb⟩

/-- restriction of a map from a larger ideal -/
noncomputable def res {I J K : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : I ≤ J) (φ : NormalSection J K) : NormalSection I K :=
  ⟨φ.1.comp (Submodule.inclusion h), fun d a ha => φ.2 d ⟨a.1, h a.2⟩ ha⟩

theorem thick_le (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) {m : ℕ} (hm : 1 ≤ m) :
    thick I h m ≤ thick I h 1 := by
  apply sup_le_sup_left
  rw [Ideal.span_le, Set.singleton_subset_iff, pow_one]
  exact Ideal.mem_span_singleton.2 (dvd_pow_self h (by omega))

theorem reg_pow {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h : MvPolynomial (Fin (n + 1)) k}
    (hreg : ∀ a, a * h ∈ I → a ∈ I) (m : ℕ) : ∀ a, a * h ^ m ∈ I → a ∈ I := by
  induction m with
  | zero => intro a ha; simpa using ha
  | succ m ih =>
    intro a ha
    apply ih
    apply hreg
    rwa [mul_assoc, ← pow_succ]

theorem pow_mem_thick (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) (m : ℕ) :
    h ^ m ∈ thick I h m := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem h_mem_thick (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) :
    h ∈ thick I h 1 := by simpa using pow_mem_thick I h 1

/-- a deformation of Z kills multiples of h^m, m at least 2 -/
theorem kill {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h y : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) (hy : y ∈ Ideal.span {h ^ m}) (hy1 : y ∈ thick I h 1) : φ.1 ⟨y, hy1⟩ = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  rw [show (⟨r * h ^ (l + 2), hy1⟩ : thick I h 1) = (r * h ^ (l + 1)) • ⟨h, h_mem_thick I h⟩ from
    Subtype.ext (by change r * h ^ (l + 2) = r * h ^ (l + 1) * h; ring), map_smul]
  exact ann (Ideal.mul_mem_left _ r (Ideal.pow_mem_of_mem _ (h_mem_thick I h) _ l.succ_pos)) _

section

variable {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h : MvPolynomial (Fin (n + 1)) k}

theorem lift_of (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I) {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) (g₀ : NormalSection I (thick I h 1)) (hg₀ : IsRestrictionToX φ g₀)
    (g : NormalSection I (thick I h m)) (hg : RestrictsTo g g₀) : ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ := by
  obtain ⟨ψ, hψ⟩ := extend hI (hh.pow m) (reg_pow hreg m) (pow_mem_thick I h m) g
  refine ⟨ψ, fun a ha ha' b hb => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha'
  have hx1 : x ∈ thick I h 1 := Ideal.mem_sup_left hx
  have hy1 : y ∈ thick I h 1 := thick_le I h (by omega) (Ideal.mem_sup_right hy)
  rw [show (⟨x + y, ha⟩ : thick I h 1) = ⟨x, hx1⟩ + ⟨y, hy1⟩ from rfl, map_add, kill hm φ hy hy1, add_zero,
    ← hg₀ x hx hx1]
  exact hg _ _ ((hψ ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, ha'⟩ rfl).symm.trans hb)

theorem of_lift {m : ℕ} (hm : 2 ≤ m) (φ : Deformation (thick I h 1)) (g₀ : NormalSection I (thick I h 1))
    (hg₀ : IsRestrictionToX φ g₀) (ψ : Deformation (thick I h m)) (hψ : LiftsTo φ ψ) :
    ∃ g : NormalSection I (thick I h m), RestrictsTo g g₀ := by
  refine ⟨res le_sup_left ψ, ?_⟩
  rintro ⟨a, ha⟩ b hb
  rw [hg₀ a ha (Ideal.mem_sup_left ha)]
  exact hψ a _ (Ideal.mem_sup_left ha) b hb

theorem extend_one (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I)
    (g₀ : NormalSection I (thick I h 1)) : ∃ φ : Deformation (thick I h 1), IsRestrictionToX φ g₀ := by
  obtain ⟨φ, hφ⟩ := extend hI (hh.pow 1) (reg_pow hreg 1) (pow_mem_thick I h 1) g₀
  exact ⟨φ, fun a ha ha' => (hφ ⟨a, ha⟩ 0 ⟨a, ha'⟩ (add_zero a)).symm⟩

theorem all_lift (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I)
    (hs : ∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀) {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) : ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ := by
  obtain ⟨g, hg⟩ := hs (res le_sup_left φ)
  obtain ⟨g', hg'⟩ := push (le_sup_left : I ≤ thick I h m) g
  refine lift_of hI hh hreg hm φ (res le_sup_left φ) (fun a ha ha' => rfl) g' ?_
  intro a b hb
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (g.1 a)
  rw [hg a b' hb'.symm]
  exact mk_le (thick_le I h (by omega)) ((hg' a b' hb'.symm).symm.trans hb)

end

/-- the coefficients of a relation between the members of a regular sequence lie in the ideal -/
theorem syz (R : Type) [CommRing R] (c : ℕ) : ∀ (f : Fin c → R),
    (∀ (i : Fin c) (a : R), a * f i ∈ Ideal.span (f '' Set.Iio i) → a ∈ Ideal.span (f '' Set.Iio i)) →
    ∀ a : Fin c → R, ∑ i, a i * f i = 0 → ∀ i, a i ∈ Ideal.span (Set.range f) := by
  induction c with
  | zero => intro f _ a _ i; exact i.elim0
  | succ c ih =>
    intro f hf a ha
    have hlast : f '' Set.Iio (Fin.last c) = Set.range fun i : Fin c => f i.castSucc :=
      Set.ext fun x => ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ => ⟨j.castSucc, j.2, h⟩⟩
    have hsub : Ideal.span (Set.range fun i : Fin c => f i.castSucc) ≤ Ideal.span (Set.range f) :=
      Ideal.span_mono (Set.range_comp_subset_range _ _)
    rw [Fin.sum_univ_castSucc] at ha
    have h1 : a (Fin.last c) ∈ Ideal.span (Set.range fun i : Fin c => f i.castSucc) := by
      rw [← hlast]
      apply hf
      rw [hlast, eq_neg_of_add_eq_zero_right ha]
      exact neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    have h3 : ∑ i : Fin c, (a i.castSucc + b i * f (Fin.last c)) * f i.castSucc = 0 := by
      rw [← ha, ← hb, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 := ih _ (fun i => by rw [← Set.image_image, Fin.image_castSucc_Iio]; exact hf _) _ h3
    intro i
    refine Fin.lastCases (hsub h1) (fun i => ?_) i
    refine (Ideal.add_mem_iff_left _ ?_).1 (hsub (h4 i))
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

theorem ci {I K : Ideal (MvPolynomial (Fin (n + 1)) k)} (hIK : I ≤ K) (c : ℕ)
    (f : Fin c → MvPolynomial (Fin (n + 1)) k) (e : Fin c → ℕ) (hIf : I = Ideal.span (Set.range f))
    (hf : ∀ i, (f i).IsHomogeneous (e i))
    (hreg : ∀ (i : Fin c) (a : MvPolynomial (Fin (n + 1)) k),
      a * f i ∈ Ideal.span (f '' {j | j < i}) → a ∈ Ideal.span (f '' {j | j < i}))
    (g₀ : NormalSection I K) : ∃ g : NormalSection I I, RestrictsTo g g₀ := by
  subst hIf
  have hfI : ∀ i, f i ∈ Ideal.span (Set.range f) := fun i => Ideal.subset_span ⟨i, rfl⟩
  choose b hb hgb using fun i => g₀.2 (e i) ⟨f i, hfI i⟩ (hf i)
  let π := (Fintype.linearCombination _ f).codRestrict (Ideal.span (Set.range f)) fun q => by
    rw [Fintype.linearCombination_apply]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfI i)
  let Γ := (Ideal.span (Set.range f)).mkQ ∘ₗ Fintype.linearCombination _ b
  have hπ : Function.Surjective π := fun ⟨z, hz⟩ =>
    (Ideal.mem_span_range_iff_exists_fun.1 hz).imp fun a => Subtype.ext
  have hker : LinearMap.ker π ≤ LinearMap.ker Γ := fun a ha => LinearMap.mem_ker.2 <|
    Ideal.Quotient.eq_zero_iff_mem.2 <| by
      rw [Fintype.linearCombination_apply]; simp only [smul_eq_mul]
      exact Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_right _ _ (syz _ c f hreg a (congrArg Subtype.val (LinearMap.mem_ker.1 ha)) i)
  let ψ := ((LinearMap.ker π).liftQ Γ hker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hψ : ∀ q, ψ (π q) = Γ q := fun q => by simp [ψ]
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · rintro d ⟨z, hz⟩ hd
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
    choose r hr using fun i => comp_mul (a i) (e i) d
    have hz2 : π r = ⟨_, hz⟩ := Subtype.ext <| by
      change ∑ i, r i * f i = _
      rw [← homogeneousComponent_eq_self hd, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hr i _ (hf i)).symm
    exact ⟨∑ i, r i * b i, IsHomogeneous.sum _ _ _ fun i _ => hr i _ (hb i) ▸ homogeneousComponent_isHomogeneous _ _,
      (congrArg ψ hz2).symm.trans (hψ r)⟩
  · intro a x hx
    obtain ⟨q, rfl⟩ := hπ a
    have h1 : π q = ∑ i, q i • (⟨f i, hfI i⟩ : Ideal.span (Set.range f)) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [h1, map_sum]
    simp only [map_smul, hgb, smul_mk, ← map_sum]
    exact mk_le hIK ((hψ q).symm.trans hx)

end Aux158088

open Aux158088 in
theorem OMA.solution : type_of% @OMA.S_mo_158088.main := by
  intro k _ n I h hI hh hreg
  refine ⟨fun m hm => ⟨?_, ?_⟩, fun hs m hm φ => all_lift hI hh hreg hs hm φ, ?_⟩
  · intro φ
    refine ⟨res le_sup_left φ, fun a ha ha' => rfl, ?_, ?_⟩
    · rintro ⟨ψ, hψ⟩
      exact of_lift hm φ _ (fun a ha ha' => rfl) ψ hψ
    · rintro ⟨g, hg⟩
      exact lift_of hI hh hreg hm φ _ (fun a ha ha' => rfl) g hg
  · constructor
    · intro H g₀
      obtain ⟨φ, hφ⟩ := extend_one hI hh hreg g₀
      obtain ⟨ψ, hψ⟩ := H φ
      exact of_lift hm φ g₀ hφ ψ hψ
    · intro H φ
      obtain ⟨g, hg⟩ := H (res le_sup_left φ)
      exact lift_of hI hh hreg hm φ _ (fun a ha ha' => rfl) g hg
  · intro c f e hIf hf hr
    have hs : ∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀ :=
      fun g₀ => ci le_sup_left c f e hIf hf hr g₀
    exact ⟨hs, fun m hm φ => all_lift hI hh hreg hs hm φ⟩
