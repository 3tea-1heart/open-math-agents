import OMAStatements.S_mo_172613

namespace OMA
section
open S_mo_172613
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]

noncomputable instance {n : ℕ} (x : Fin n → T) : Module A (CechSpace x) :=
  Module.compHom _ (algebraMap A T)

section
variable (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G]
variable (V : Bool) (m : ℤ)

lemma trans_add (a b : ℤ × ℤ) : transverse V (a + b) = transverse V a + transverse V b := by
  cases V <;> rfl

noncomputable def numeratorProj : T →ₗ[A] T :=
  (DirectSum.toModule A (ℤ × ℤ) T fun j => if transverse V j = m then (G j).subtype else 0) ∘ₗ
    (DirectSum.decomposeLinearEquiv G).toLinearMap

lemma numeratorProj_hom {j : ℤ × ℤ} {u : T} (hu : u ∈ G j) :
    numeratorProj G V m u = if transverse V j = m then u else 0 := by
  rw [numeratorProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem G hu,
    ← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
  split <;> rfl

lemma numeratorProj_mul {b : ℤ × ℤ} {v : T} (hv : v ∈ G b) (hb : transverse V b = 0)
    (u : T) : numeratorProj G V m (v * u) = v * numeratorProj G V m u := by
  induction u using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | homogeneous u =>
    rw [numeratorProj_hom G V m (SetLike.mul_mem_graded hv u.2), numeratorProj_hom G V m u.2,
      trans_add, hb, zero_add, mul_ite, mul_zero]
  | add _ _ h h' => rw [mul_add, map_add, map_add, h, h', mul_add]

variable {S : Submonoid T}

lemma locProj_wd (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u u' : T} {v v' : S} (h : Localization.r S (u,v) (u',v')) :
    Localization.mk (numeratorProj G V m u) v = Localization.mk (numeratorProj G V m u') v' := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  obtain ⟨d, hd, hcG⟩ := hS c
  obtain ⟨b, hb, hvG⟩ := hS v
  obtain ⟨b', hb', hv'G⟩ := hS v'
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨c, ?_⟩)
  simpa only [numeratorProj_mul G V m hcG hd, numeratorProj_mul G V m hvG hb,
    numeratorProj_mul G V m hv'G hb'] using congrArg (numeratorProj G V m) hc

noncomputable def locProj (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b) :
    Localization S →+ Localization S :=
  AddMonoidHom.mk' (fun z => Localization.liftOn z
    (fun u v => Localization.mk (numeratorProj G V m u) v) (locProj_wd G V m hS))
    fun z z' => Localization.induction_on₂ z z' fun ⟨u,v⟩ ⟨u',v'⟩ => by
      obtain ⟨b, hb, hv⟩ := hS v
      obtain ⟨b', hb', hv'⟩ := hS v'
      simp only [Localization.add_mk, Localization.liftOn_mk, map_add,
        numeratorProj_mul G V m hv hb, numeratorProj_mul G V m hv' hb']

@[simp] lemma locProj_mk (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    (u : T) (v : S) : locProj G V m hS (Localization.mk u v) =
      Localization.mk (numeratorProj G V m u) v := rfl

lemma frac_degree (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u : T} {v : S} {b : ℤ × ℤ} (hv : (v : T) ∈ G b) :
    transverse V b = 0 ∨ Localization.mk u v = 0 := by
  obtain ⟨c, hc, hv'⟩ := hS v
  by_cases e : (v : T) = 0
  · have := IsLocalization.subsingleton (S := Localization S) (e ▸ v.2)
    exact Or.inr (Subsingleton.elim _ _)
  · exact Or.inl (DirectSum.degree_eq_of_mem_mem G hv' hv e ▸ hc)

lemma locProj_frac (hS : ∀ v : S, ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b)
    {u : T} {v : S} {a b : ℤ × ℤ} (hu : u ∈ G (a+b)) (hv : (v : T) ∈ G b) :
    locProj G V m hS (Localization.mk u v) =
      if transverse V a = m then Localization.mk u v else 0 := by
  rcases frac_degree G V hS (u := u) hv with hb | hz
  · rw [locProj_mk, numeratorProj_hom G V m hu, trans_add, hb, add_zero]
    split <;> simp [Localization.mk_zero]
  · simp [hz]

variable {n : ℕ} {x : Fin n → T}

lemma cechDenom_hom (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b) (s : Finset (Fin n))
    (v : cechDenoms x s) : ∃ b, transverse V b = 0 ∧ (v : T) ∈ G b := by
  rcases v with ⟨v,hv⟩
  induction hv using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨j, -, rfl⟩ := hz
    exact hx j
  | one => exact ⟨0, by cases V <;> rfl, SetLike.one_mem_graded G⟩
  | mul y z hy hz ihy ihz =>
    obtain ⟨b, hb, hby⟩ := ihy
    obtain ⟨c, hc, hcz⟩ := ihz
    exact ⟨b+c, by rw [trans_add, hb, hc, add_zero], SetLike.mul_mem_graded hby hcz⟩

variable (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)

noncomputable def cechProj : CechSpace x →ₗ[A] CechSpace x where
  toFun z s := locProj G V m (cechDenom_hom G V hx s) (z s)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a z := funext fun s => by
    change locProj G V m _ (algebraMap A T a • z s) = algebraMap A T a • locProj G V m _ (z s)
    induction z s using Localization.induction_on
    simp only [Localization.smul_mk, locProj_mk, smul_eq_mul, ← Algebra.smul_def, map_smul]

lemma cechProj_single (s : Finset (Fin n)) (w : Localization (cechDenoms x s)) :
    cechProj G V m hx (Pi.single s w) = Pi.single s (locProj G V m (cechDenom_hom G V hx s) w) :=
  funext (Pi.apply_single (fun t => locProj G V m (cechDenom_hom G V hx t)) (fun _ => map_zero _) s w)

lemma locProj_restrict {s t : Finset (Fin n)} (h : s ⊆ t) (w : Localization (cechDenoms x s)) :
    locProj G V m (cechDenom_hom G V hx t) (cechRestriction x s t h w) =
      cechRestriction x s t h (locProj G V m (cechDenom_hom G V hx s) w) :=
  Localization.induction_on w fun ⟨u,v⟩ => by
    have e (a : T) : cechRestriction x s t h (Localization.mk a v) =
        Localization.mk a ⟨v, Submonoid.closure_mono (Set.image_mono h) v.2⟩ := by
      simp only [Localization.mk_eq_mk']
      change (cechRestriction x s t h).toRingHom _ = _
      unfold cechRestriction
      dsimp only
      rw [IsLocalization.map_mk']
      rfl
    simp only [e, locProj_mk]
    rfl

lemma cechProj_comm (z : CechSpace x) :
    cechProj G V m hx (cechDifferential x z) = cechDifferential x (cechProj G V m hx z) := by
  funext s
  simp only [cechProj, cechDifferential, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases neg_one_pow_eq_or T (s.filter fun k => k < j).card with h | h <;>
    simp [h, locProj_restrict G V m hx]

noncomputable def degreePiece (x : Fin n → T) (j : ℕ) (P : ℤ × ℤ → Prop) :
    Submodule A (CechSpace x) :=
  Submodule.span A {c | ∃ (s : Finset (Fin n)) (u : T) (v : cechDenoms x s) (a b : ℤ × ℤ),
    s.card = j ∧ u ∈ G (a+b) ∧ (v : T) ∈ G b ∧ P a ∧ c = Pi.single s (Localization.mk u v)}

noncomputable def fullPiece (x : Fin n → T) (j : ℕ) : Submodule A (CechSpace x) :=
  Submodule.span A {c | ∃ (s : Finset (Fin n)) (w : Localization (cechDenoms x s)),
    s.card = j ∧ c = Pi.single s w}

lemma degreePiece_mono (j : ℕ) (P Q : ℤ × ℤ → Prop) (h : ∀ a, P a → Q a) :
    degreePiece G x j P ≤ degreePiece G x j Q :=
  Submodule.span_mono fun _ ⟨s,u,v,a,b,hs,hu,hv,ha,e⟩ => ⟨s,u,v,a,b,hs,hu,hv,h a ha,e⟩

lemma full_le_all (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)
    (j : ℕ) : fullPiece (A := A) x j ≤ degreePiece G x j (fun _ => True) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s,w,hs,rfl⟩
  refine Localization.induction_on w fun ⟨u,v⟩ => ?_
  obtain ⟨b,hb,hv⟩ := cechDenom_hom G V hx s v
  dsimp only
  induction u using DirectSum.Decomposition.inductionOn G with
  | zero => simp [Localization.mk_zero]
  | @homogeneous a u => exact Submodule.subset_span ⟨s,u,v,a-b,b,hs,by simp,hv,trivial,rfl⟩
  | add _ _ h h' =>
    rw [← Localization.add_mk_self, Pi.single_add]
    exact add_mem h h'

lemma project_into (j : ℕ) (P Q : ℤ × ℤ → Prop)
    (h : ∀ a, P a → transverse V a = m → Q a) {z : CechSpace x}
    (hz : z ∈ degreePiece G x j P) : cechProj G V m hx z ∈ degreePiece G x j Q := by
  refine (Submodule.span_le (p := (degreePiece G x j Q).comap (cechProj G V m hx))).mpr ?_ hz
  rintro _ ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, cechProj_single, locProj_frac G V m _ hu hv]
  split
  · exact Submodule.subset_span ⟨s,u,v,a,b,hs,hu,hv,h a ha ‹_›,rfl⟩
  · simp

lemma project_fixed (j : ℕ) {z : CechSpace x}
    (hz : z ∈ degreePiece G x j fun a => transverse V a = m) : cechProj G V m hx z = z := by
  refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hz
  rintro _ ⟨s,u,v,a,b,hs,hu,hv,ha,rfl⟩
  rw [cechProj_single, locProj_frac G V m _ hu hv, if_pos ha]
  rfl

end

lemma compareAxis (G : ℤ × ℤ → Submodule A T) [GradedAlgebra G]
    (hneg : ∀ p q : ℤ, p < 0 ∨ q < 0 → G (p,q) = ⊥)
    (V : Bool) {n : ℕ} (x : Fin n → T) (hx : ∀ j, ∃ b, transverse V b = 0 ∧ x j ∈ G b)
    (i : ℕ) (k : ℤ × ℤ) : axisComparison G V x i k := by
  unfold axisComparison
  intro d full piece slice along Z Zs B Bs L R
  have fix (j : ℕ) {z : CechSpace x} (hz : z ∈ slice j) :
      cechProj G V (transverse V k) hx z = z := project_fixed G V _ hx j hz
  have hle (j : ℕ) : piece j (fun a => a = k) ≤ slice j :=
    degreePiece_mono G j _ _ (fun a h => congrArg (transverse V) h)
  have hZ : Zs = Z := le_antisymm (fun z hz => ⟨fix i hz.1.1 ▸ project_into G V _ hx i _
      (fun a => a = k) (fun a ha hm => by cases V <;> exact Prod.ext ‹_› ‹_›) hz.1.2, hz.2⟩)
    fun z hz => ⟨⟨hle i hz.1, degreePiece_mono G i _ _
      (fun a h => congrArg (transverse (!V)) h) hz.1⟩, hz.2⟩
  constructor
  · have hB (z : Z) : (z : CechSpace x) ∈ Bs ↔ (z : CechSpace x) ∈ B := by
      by_cases hi : i = 0
      · simp [Bs, B, hi]
      simp only [Bs, B, if_neg hi]
      refine ⟨fun h => Submodule.map_mono (Submodule.span_mono ?_) h, ?_⟩
      · rintro _ ⟨s,_,_,_,_,hs,_,_,_,h⟩
        exact ⟨s,_,hs,h⟩
      rintro ⟨w,hw,e⟩
      refine ⟨cechProj G V (transverse V k) hx w,
        project_into G V _ hx _ (fun _ => True) _ (fun _ _ h => h) (full_le_all G V hx _ hw), ?_⟩
      change cechDifferential x (cechProj G V (transverse V k) hx w) = (z : CechSpace x)
      rw [← cechProj_comm G V _ hx, show cechDifferential x w = (z : CechSpace x) from e,
        fix i (hle i z.2.1)]
    clear_value Zs
    subst hZ
    exact ⟨Submodule.quotEquivOfEq _ _ (SetLike.ext hB), fun z => ⟨z,rfl,rfl⟩⟩
  · intro hk
    have : Subsingleton Z := subsingleton_of_forall_eq 0 fun z => by
      have h : degreePiece G x i (fun a => a = k) ≤ ⊥ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s,u,v,a,b,hs,hu,hv,rfl,rfl⟩
        have e : Localization.mk u v = 0 := by
          rcases frac_degree G V (cechDenom_hom G V hx s) (u := u) hv with hb | hz
          · have hkb : transverse V (a+b) < 0 := by rwa [trans_add, hb, add_zero]
            rw [hneg (a+b).1 (a+b).2 (by cases V; exacts [.inr hkb, .inl hkb]),
              Submodule.mem_bot] at hu
            rw [hu, Localization.mk_zero]
          · exact hz
        simp [e]
      exact Subtype.ext (h z.2.1)
    exact (Submodule.Quotient.mk_surjective L).subsingleton

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_172613.main := by
  intro A T _ _ _ _ _ _ G _ _ _ hneg _ n₁ n₂ x₁ x₂ h₁ h₂ p q i
  exact ⟨OMA.compareAxis G hneg false x₁ h₁.1 i (p,q),
    OMA.compareAxis G hneg true x₂ h₂.1 i (p,q)⟩
