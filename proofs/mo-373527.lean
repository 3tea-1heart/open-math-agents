import OMAStatements.S_mo_373527
import Mathlib

namespace OMA.W2543
open OMA.S_mo_373527 TensorProduct

section Gr
variable {k : Type*} [Field k] (M : GradedSpace k)

noncomputable def dec : M.total ≃ₗ[k] DirectSum ℤ (fun n => M.grade n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grade) M.directSum).symm

lemma dec_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    dec M x = DirectSum.lof k ℤ (fun n => M.grade n) n ⟨x, hx⟩ :=
  (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof _ n ⟨x, hx⟩).symm

lemma ext_gr {N : Type*} [AddCommGroup N] [Module k N] {f g : M.total →ₗ[k] N}
    (h : ∀ n, ∀ x ∈ M.grade n, f x = g x) (x : M.total) : f x = g x :=
  (iSup_le h : _ ≤ LinearMap.eqLocus f g) (M.directSum.submodule_iSup_eq_top ▸ trivial)

lemma odd_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    M.oddProjection x = if Even n then 0 else x := by
  show DirectSum.toModule k ℤ _ _ (dec M x) = _
  rw [dec_of M hx, DirectSum.toModule_lof]
  split_ifs <;> rfl

noncomputable def eps : M.total →ₗ[k] M.total := LinearMap.id - (2 : k) • M.oddProjection

lemma eps_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    eps M x = if Even n then x else -x := by
  simp [eps, odd_of M hx]
  split_ifs <;> module

lemma eps_eps (x : M.total) : eps M (eps M x) = x :=
  ext_gr M (f := eps M ∘ₗ eps M) (g := LinearMap.id) (fun n x hx => by
    simp [eps_of M hx]
    split_ifs with h <;> simp [eps_of M hx, h]) x

lemma eps_anti (f : M.total →ₗ[k] M.total) {m : ℤ} (hm : ¬Even m)
    (hf : ∀ n x, x ∈ M.grade n → f x ∈ M.grade (n + m)) (x : M.total) :
    f (eps M x) = -eps M (f x) :=
  ext_gr M (f := f ∘ₗ eps M) (g := -(eps M ∘ₗ f)) (fun n x hx => by
    simp [eps_of M hx, eps_of M (hf n x hx), Int.even_add, hm]
    split_ifs <;> simp_all [← Int.not_even_iff_odd]) x

lemma side (d : M.total →ₗ[k] M.total) (hdg : ∀ p x, x ∈ M.grade p → d x ∈ M.grade (p + 1))
    (hdd : ∀ x, d (d x) = 0) :
    ∃ (Z : M.total →ₗ[k] LinearMap.ker d) (h : M.total →ₗ[k] M.total),
      (∀ x, Z (d x) = 0) ∧ (∀ x : LinearMap.ker d, cycleClass d (Z x) = cycleClass d x) ∧
      (∀ n x, x ∈ M.grade n → (Z x).1 ∈ M.grade n) ∧ (∀ x, h (d x) = x - (Z x).1 - d (h x)) ∧
      (∀ x, h (eps M x) = -eps M (h x)) ∧ ∀ x, eps M (Z (eps M x)).1 = (Z x).1 := by
  choose r hr using fun n => (d ∘ₗ (M.grade n).subtype).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  choose s hs using fun n => (r n).exists_extend
  let h : M.total →ₗ[k] M.total := DirectSum.toModule k ℤ M.total
    (fun n => (M.grade (n + -1)).subtype ∘ₗ s (n + -1) ∘ₗ (M.grade n).subtype) ∘ₗ (dec M).toLinearMap
  have hg : ∀ n x, x ∈ M.grade n → h x ∈ M.grade (n + -1) := fun n x hx => by simp [h, dec_of M hx]
  have hdhd : ∀ x, d (h (d x)) = d x := ext_gr M (f := d ∘ₗ h ∘ₗ d) (g := d) fun n x hx => by
    simp [h, dec_of M (hdg n x hx)]
    have y := LinearMap.congr_fun (hs n) ⟨_, ⟨x, hx⟩, rfl⟩
    rw [add_neg_cancel_right, show s n (d x) = _ from y]
    exact congrArg Subtype.val (LinearMap.congr_fun (hr n) _)
  have ed := eps_anti M d (m := 1) (by decide) hdg
  have eh := eps_anti M h (m := -1) (by decide) hg
  refine ⟨LinearMap.codRestrict _ (LinearMap.id - d ∘ₗ h - h ∘ₗ d) (fun x => by simp [hdd, hdhd]), h,
    fun x => by ext; simp [hdd, hdhd], fun x => (Submodule.Quotient.eq _).2 ⟨-h x, by simp⟩,
    fun n x hx => sub_mem (sub_mem hx (by simpa using hdg _ _ (hg n x hx)))
      (by simpa using hg _ _ (hdg n x hx)),
    fun x => by simp; abel, eh, fun x => by simp [ed, eh, eps_eps]⟩

end Gr

lemma kun {k : Type*} [Field k] (M : GradedSpace k) (N : GradedSpace k)
    (d : M.total →ₗ[k] M.total) (d' : N.total →ₗ[k] N.total)
    (hdg : ∀ p x, x ∈ M.grade p → d x ∈ M.grade (p + 1))
    (hdg' : ∀ p x, x ∈ N.grade p → d' x ∈ N.grade (p + 1))
    (hdd : ∀ x, d (d x) = 0) (hdd' : ∀ x, d' (d' x) = 0) :
    ∃ e : Cohomology d ⊗[k] Cohomology d' ≃ₗ[k] Cohomology (tensorDiff d d'),
      (∀ (c : k) x y, Represents (tensorDiff d d') (c • x.1 ⊗ₜ y.1)
        (e (c • cycleClass d x ⊗ₜ cycleClass d' y))) ∧
      ∀ n, (tensorGrade (fun p => cohomologyGrade d (M.grade p))
          (fun q => cohomologyGrade d' (N.grade q)) n).map e.toLinearMap =
        cohomologyGrade (tensorDiff d d') (tensorGrade M.grade N.grade n) := by
  obtain ⟨Z, h, Zd, Zc, Zg, hZ, eh, eZe⟩ := side M d hdg hdd
  obtain ⟨Z', h', Zd', Zc', Zg', hZ', -⟩ := side N d' hdg' hdd'
  have ed := eps_anti M d (m := 1) (by decide) hdg
  have Dt (x y) : tensorDiff d d' (x ⊗ₜ y) = d x ⊗ₜ y + eps M x ⊗ₜ d' y := rfl
  let K : M.total ⊗[k] N.total →ₗ[k] M.total ⊗[k] N.total :=
    TensorProduct.map h LinearMap.id + TensorProduct.map (eps M ∘ₗ (LinearMap.ker d).subtype ∘ₗ Z) h'
  have H : tensorDiff d d' ∘ₗ K + K ∘ₗ tensorDiff d d' = LinearMap.id -
      TensorProduct.map ((LinearMap.ker d).subtype ∘ₗ Z) ((LinearMap.ker d').subtype ∘ₗ Z') :=
    TensorProduct.ext' fun x y => by
      simp [K, Dt, Zd, hZ, hZ', ed, eh, eZe, eps_eps, sub_tmul, tmul_sub, neg_tmul]
      abel
  let j : LinearMap.ker d ⊗[k] LinearMap.ker d' →ₗ[k] LinearMap.ker (tensorDiff d d') :=
    LinearMap.codRestrict _ (TensorProduct.map (LinearMap.ker d).subtype (LinearMap.ker d').subtype)
      (LinearMap.congr_fun (show tensorDiff d d' ∘ₗ TensorProduct.map (LinearMap.ker d).subtype
        (LinearMap.ker d').subtype = 0 from TensorProduct.ext' fun x y => by simp [Dt]))
  let F : Cohomology (tensorDiff d d') →ₗ[k] Cohomology d ⊗[k] Cohomology d' :=
    Submodule.liftQ _ (TensorProduct.map (cycleClass d ∘ₗ Z) (cycleClass d' ∘ₗ Z') ∘ₗ
      (LinearMap.ker _).subtype) ((Submodule.comap_mono (LinearMap.range_le_ker_iff.2 (show
      TensorProduct.map (cycleClass d ∘ₗ Z) (cycleClass d' ∘ₗ Z') ∘ₗ tensorDiff d d' = 0 from
        TensorProduct.ext' fun x y => by simp [Dt, Zd, Zd']))).trans_eq (LinearMap.ker_comp _ _).symm)
  let G : Cohomology d ⊗[k] Cohomology d' →ₗ[k] Cohomology (tensorDiff d d') :=
    TensorProduct.lift (LinearMap.liftQ₂ _ _ ((TensorProduct.mk k _ _).compr₂ (cycleClass _ ∘ₗ j))
      (by
        rintro x ⟨w, hw⟩
        refine LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2 ⟨w ⊗ₜ y.1, ?_⟩
        simp [Dt, hw]; rfl)
      (by
        rintro y ⟨w, hw⟩
        refine LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨eps M x.1 ⊗ₜ w, ?_⟩
        simp [Dt, hw, ed, eps_eps]; rfl))
  have h1 (z : LinearMap.ker (tensorDiff d d')) : G (F (cycleClass _ z)) = cycleClass _ z := by
    change G (TensorProduct.map (cycleClass d ∘ₗ Z) (cycleClass d' ∘ₗ Z') z.1) = _
    rw [TensorProduct.map_comp]
    have : G ∘ₗ TensorProduct.map (cycleClass d) (cycleClass d') = cycleClass _ ∘ₗ j :=
      TensorProduct.ext' fun _ _ => rfl
    refine (LinearMap.congr_fun this _).trans ((Submodule.Quotient.eq _).2 ⟨-K z.1, ?_⟩)
    have := LinearMap.congr_fun H z.1
    simp at this
    simp [this]
    exact (map_map _ _ _ _ _).symm
  refine ⟨LinearEquiv.ofLinearMap G F (Submodule.linearMap_qext _ (LinearMap.ext h1))
    (TensorProduct.ext' fun a b => ?_), fun c x y => ⟨(c • j (x ⊗ₜ[k] y)).2, rfl⟩,
    fun n => le_antisymm ?_ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    exact congrArg₂ (· ⊗ₜ[k] ·) (Zc x) (Zc' y)
  · refine (Submodule.map_span_le _ _ _).2 ?_
    rintro _ ⟨p, q, _, _, hpq, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨j (x ⊗ₜ y), Submodule.subset_span ⟨p, q, _, _, hpq, hx, hy, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨TensorProduct.map (cycleClass d ∘ₗ Z) (cycleClass d' ∘ₗ Z') z.1, ?_, h1 z⟩
    refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hz)
    rintro _ ⟨p, q, x, y, hpq, hx, hy, rfl⟩
    exact Submodule.subset_span ⟨p, q, _, _, hpq, ⟨_, Zg p x hx, rfl⟩, ⟨_, Zg' q y hy, rfl⟩, rfl⟩

end OMA.W2543

open OMA.S_mo_373527 OMA.W2543 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_373527.main := by
  intro k _ _ A B
  choose e he hg using fun X Y : A.Obj × B.Obj => kun (A.Hom X.1 Y.1) (B.Hom X.2 Y.2) A.d B.d
    (fun _ _ => A.d_grade) (fun _ _ => B.d_grade) A.d_squared B.d_squared
  refine ⟨e, fun X Y f g => by simpa only [one_smul] using he X Y 1 f g, hg, fun X Y Z p q r s g h f j _ hh hf _ => ?_⟩
  rw [show tensorComp A.comp B.comp (g.1 ⊗ₜ h.1) (f.1 ⊗ₜ j.1) =
      koszulSign k (q * r) • (A.comp g.1 f.1 ⊗ₜ[k] B.comp h.1 j.1) by
    simp [tensorComp, odd_of _ hh, odd_of _ hf, koszulSign, Int.even_mul]
    by_cases a : Even q <;> by_cases b : Even r <;> simp [a, b] <;> module]
  unfold DGCategory.compClass
  exact he X Z _ ⟨_, _⟩ ⟨_, _⟩
