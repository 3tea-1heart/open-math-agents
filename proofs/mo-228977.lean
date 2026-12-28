import OMAStatements.S_mo_228977

namespace OMA.P228977

open OMA.S_mo_228977 CategoryTheory Opposite TopologicalSpace

noncomputable section

/-! ### The embedding -/

instance embed_full : embed.Full where
  map_surjective {M N} φ := by
    choose f hf using φ.2
    have hc (h : Hol N) (u) : (φ.1 h).1 u = h.1 (f u) := AlgHom.congr_fun (hf u) h
    refine ⟨⟨f, fun i => ?_⟩, Subtype.ext (AlgHom.ext fun h => Subtype.ext (funext fun u => (hc h u).symm))⟩
    exact (funext fun u => (hc (coord N i) u).symm :
      (fun u => (f u).1 i) = (φ.1 (coord N i)).1) ▸ (φ.1 (coord N i)).2

instance embed_faithful : embed.Faithful where
  map_injective {M N} f g h := Subtype.ext <| funext fun u => Subtype.ext <| funext fun i =>
    congrFun (congrArg Subtype.val (AlgHom.congr_fun (congrArg Subtype.val h) (coord N i))) u

/-! ### Entire functions -/

abbrev E : Type := Hol plane

def zz : E := coord plane (0 : Fin 1)

def pnt (t : ℂ) : plane.U := ⟨fun _ => t, trivial⟩

def one (g : E) (t : ℂ) : ℂ := g.1 (pnt t)

theorem one_diff (g : E) : Differentiable ℂ (one g) := by
  obtain ⟨G, hG, hg⟩ := g.2
  rw [show one g = fun t => G fun _ => t from funext fun t => (hg (pnt t)).symm]
  exact (differentiableOn_univ.1 hG).comp (differentiable_pi.2 fun _ => differentiable_id)

theorem one_inj {g h : E} (H : ∀ t, one g t = one h t) : g = h := by
  refine Subtype.ext (funext fun u => ?_)
  rw [show u = pnt (u.1 (0 : Fin 1)) from
    Subtype.ext (funext fun i => congrArg u.1 (Subsingleton.elim (α := Fin 1) i 0))]
  exact H _

def mkE (f : ℂ → ℂ) (hf : Differentiable ℂ f) : E :=
  ⟨fun u => f (u.1 (0 : Fin 1)), fun z => f (z (0 : Fin 1)),
    (hf.comp (differentiable_apply _)).differentiableOn, fun _ => rfl⟩

theorem hadamard (g : E) (c : ℂ) :
    ∃ h : E, g = algebraMap ℂ E (one g c) + (zz - algebraMap ℂ E c) * h := by
  refine ⟨mkE (dslope (one g) c) <| differentiableOn_univ.1 <|
    (Complex.differentiableOn_dslope Filter.univ_mem).2 (one_diff g).differentiableOn,
    one_inj fun t => ?_⟩
  show _ = one g c + (t - c) • dslope (one g) c t
  rw [sub_smul_dslope, add_sub_cancel]

def dd (g : E) : E := mkE _ (one_diff g).deriv

theorem dd_add (g h : E) : dd (g + h) = dd g + dd h :=
  one_inj fun t => deriv_add (one_diff g t) (one_diff h t)

theorem dd_mul (g h : E) : dd (g * h) = dd g * h + g * dd h :=
  one_inj fun t => deriv_mul (one_diff g t) (one_diff h t)

theorem dd_const (r : ℂ) : dd (algebraMap ℂ E r) = 0 :=
  one_inj fun t => deriv_const t r

theorem dd_zz : dd zz = 1 := one_inj fun t => deriv_id t

/-! ### Separation and functional calculus -/

def Sep (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∀ a x : A, (∀ (c : ℂ) (m : ℕ), (a - algebraMap ℂ A c) ^ m ∣ x) → x = 0

def Calc (A : Type) [CommRing A] [Algebra ℂ A] : Prop := ∀ a : A, ∃ Φ : E →ₐ[ℂ] A, Φ zz = a

theorem sep_step {A : Type} [CommRing A] [Algebra ℂ A] (h : Sep A) : Sep (DualNumber A) := by
  intro a x hx
  refine TrivSqZeroExt.ext (h a.fst _ fun c m => ?_) (h a.fst _ fun c m => ?_)
  · obtain ⟨y, rfl⟩ := hx c m
    exact ⟨y.fst, rfl⟩
  · obtain ⟨y, rfl⟩ := hx c (m + 1)
    rw [DualNumber.snd_mul, TrivSqZeroExt.snd_pow]
    exact dvd_add ((pow_dvd_pow _ m.le_succ).mul_right _)
      ((dvd_nsmul_of_dvd _ (dvd_mul_right _ _)).mul_right _)

theorem sep_fn (M : Dom) : ∀ k, Sep (functions M k).carrier
  | 0 => fun a x hx => by
    refine Subtype.ext (funext fun u => ?_)
    obtain ⟨y, hy⟩ := hx ((functions M 0).ev u a) 1
    exact (congrArg ((functions M 0).ev u) hy).trans (by simp; rfl)
  | k + 1 => sep_step (sep_fn M k)

theorem hom_unique {A : Type} [CommRing A] [Algebra ℂ A] (hA : Sep A) (Φ Ψ : E →ₐ[ℂ] A)
    (h : Φ zz = Ψ zz) : Φ = Ψ := by
  have key : ∀ (c : ℂ) (m : ℕ) (g : E), (Φ zz - algebraMap ℂ A c) ^ m ∣ Φ g - Ψ g := by
    intro c m
    induction m with
    | zero => simp
    | succ m ih =>
      intro g
      obtain ⟨k, hk⟩ := hadamard g c
      rw [pow_succ']
      convert mul_dvd_mul_left (Φ zz - algebraMap ℂ A c) (ih k) using 1
      rw [hk]; simp [h]; ring
  exact AlgHom.ext fun g => sub_eq_zero.1 (hA (Φ zz) _ fun c m => key c m g)

theorem calc_step {A : Type} [CommRing A] [Algebra ℂ A] (h : Calc A) : Calc (DualNumber A) := by
  intro a
  obtain ⟨Φ, hΦ⟩ := h a.fst
  let F : E → DualNumber A := fun g => (Φ g, a.snd * Φ (dd g))
  have hr (r : ℂ) : F (algebraMap ℂ E r) = algebraMap ℂ (DualNumber A) r :=
    TrivSqZeroExt.ext (Φ.commutes r)
      (show a.snd * Φ (dd _) = 0 by rw [dd_const, map_zero, mul_zero])
  refine ⟨⟨RingHom.mk' ⟨⟨F, by simpa using hr 1⟩, fun g k => ?_⟩ fun g k => ?_, hr⟩, ?_⟩
  · exact TrivSqZeroExt.ext (map_mul Φ g k) (show a.snd * Φ (dd (g * k)) =
      Φ g * (a.snd * Φ (dd k)) + a.snd * Φ (dd g) * Φ k by
        rw [dd_mul, map_add, map_mul, map_mul]; ring)
  · exact TrivSqZeroExt.ext (map_add Φ g k) (show a.snd * Φ (dd (g + k)) =
      a.snd * Φ (dd g) + a.snd * Φ (dd k) by rw [dd_add, map_add, mul_add])
  · exact TrivSqZeroExt.ext hΦ (show a.snd * Φ (dd zz) = a.snd by rw [dd_zz, map_one, mul_one])

theorem calc_fn (M : Dom) : ∀ k, Calc (functions M k).carrier
  | 0 => fun a => ⟨pull (M := M) (N := plane) ⟨fun u => pnt (a.1 u), fun _ => a.2⟩, rfl⟩
  | k + 1 => calc_step (calc_fn M k)

theorem plane_bij (Y : Thick) :
    Function.Bijective (fun φ : Y ⟶ embed.obj plane => (φ.1 zz : Y.fn.carrier)) := by
  refine ⟨fun φ ψ h => Subtype.ext (hom_unique (sep_fn _ _) _ _ h), fun a => ?_⟩
  obtain ⟨Φ, hΦ⟩ := calc_fn Y.base Y.order a
  exact ⟨⟨Φ, fun u => ⟨pnt (Y.fn.ev u (Φ zz)),
    hom_unique (fun a x h => by simpa using h a 1) _ _ rfl⟩⟩, hΦ⟩

/-! ### The infinitesimal line -/

/-- The product of `X` with the infinitesimal line. -/
abbrev suc (X : Thick) : Thick := ⟨X.base, X.order + 1⟩

def proj (X : Thick) : suc X ⟶ X :=
  ⟨TrivSqZeroExt.inlAlgHom ℂ X.fn.carrier X.fn.carrier, fun u => ⟨u, rfl⟩⟩

def gen (X : Thick) : infinitesimals.obj (op (suc X)) :=
  ⟨(DualNumber.eps : DualNumber X.fn.carrier), DualNumber.eps_mul_eps⟩

def liftHom {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) : Y ⟶ suc X :=
  ⟨DualNumber.lift (R := ℂ) (A := X.fn.carrier) (B := Y.fn.carrier)
      ⟨(f.1, d.1), d.2, fun _ => Commute.all _ _⟩, fun u => by
    obtain ⟨v, hv⟩ := f.2 u
    refine ⟨v, AlgHom.ext fun x => ?_⟩
    have hd : Y.fn.ev u d.1 = 0 := mul_self_eq_zero.1 (by rw [← map_mul, d.2, map_zero])
    show Y.fn.ev u (f.1 x.fst + f.1 x.snd * d.1) = X.fn.ev v x.fst
    rw [map_add, map_mul, hd, mul_zero, add_zero]
    exact AlgHom.congr_fun hv _⟩

theorem liftHom_proj {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) :
    liftHom f d ≫ proj X = f :=
  Subtype.ext (AlgHom.ext fun x => DualNumber.lift_apply_inl _ x)

theorem liftHom_gen {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) :
    infinitesimals.map (liftHom f d).op (gen X) = d :=
  Subtype.ext (DualNumber.lift_apply_eps _)

def prodIso (X : Thick) :
    yoneda.obj (suc X) ≅ FunctorToTypes.prod (yoneda.obj X) infinitesimals :=
  NatIso.ofComponents (fun Y => Equiv.toIso
    { toFun := fun F => (F ≫ proj X, infinitesimals.map F.op (gen X))
      invFun := fun q => liftHom q.1 q.2
      left_inv := fun F => Subtype.ext (DualNumber.lift.apply_symm_apply F.1)
      right_inv := fun q => Prod.ext (liftHom_proj _ _) (liftHom_gen _ _) }) fun _ => rfl

theorem kock_lawvere (X : Thick)
    (τ : FunctorToTypes.prod (yoneda.obj X) infinitesimals ⟶ line) :
    ∃! p : X.fn.carrier × X.fn.carrier,
      ∀ (Y : Thick) (f : Y ⟶ X) (d : infinitesimals.obj (op Y)),
        τ.app (op Y) (f, d) = f.1 p.1 + f.1 p.2 * d.1 := by
  let q : (FunctorToTypes.prod (yoneda.obj X) infinitesimals).obj (op (suc X)) := (proj X, gen X)
  let t : DualNumber X.fn.carrier := τ.app (op (suc X)) q
  refine ⟨(t.fst, t.snd), fun Y f d => ?_, fun ⟨a, b⟩ h => ?_⟩
  · have h1 := NatTrans.naturality_apply τ (liftHom f d).op q
    rwa [show (FunctorToTypes.prod (yoneda.obj X) infinitesimals).map (liftHom f d).op q = (f, d) from
      congrArg₂ Prod.mk (liftHom_proj f d) (liftHom_gen f d)] at h1
  · have h1 : t = TrivSqZeroExt.inl a + TrivSqZeroExt.inl b * DualNumber.eps :=
      h (suc X) (proj X) (gen X)
    refine Prod.ext ?_ ?_ <;> simp [h1]

end

end OMA.P228977

open OMA.P228977 in
theorem OMA.solution : type_of% @OMA.S_mo_228977.main := by
  exact ⟨inferInstance, inferInstance, ⟨CategoryTheory.NatIso.ofComponents
    (fun Y => (Equiv.ofBijective _ (plane_bij Y.unop)).toIso) fun _ => rfl⟩,
    fun M k => ⟨prodIso ⟨M, k⟩⟩, kock_lawvere⟩
