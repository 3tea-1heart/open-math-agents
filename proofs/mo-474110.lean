import OMAStatements.S_mo_474110
import Mathlib

section

open CategoryTheory Limits Triangulated Pretriangulated OMA.S_mo_474110 Filter

namespace Aux474110

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

/-- all maps from X to Y vanish -/
def Z (X Y : C) : Prop := ∀ f : X ⟶ Y, f = 0

theorem Z_iso {X X' Y : C} (e : X ≅ X') (h : Z X Y) : Z X' Y :=
  fun _ => (cancel_epi e.hom).1 ((h _).trans comp_zero.symm)

theorem Z_map (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] {X Y : C} : Z (F.obj X) (F.obj Y) ↔ Z X Y :=
  F.map_surjective.forall.trans (forall_congr' fun _ => F.map_eq_zero_iff)

variable (𝒮 : SerreFunctor k C) (𝒮' : SerreFunctor k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k]

theorem serre_comm : Nonempty (𝒮.S ⋙ F ≅ F ⋙ 𝒮'.S) := by
  have ex (X : C) : ∃ θ : F.obj (𝒮.S.obj X) ⟶ 𝒮'.S.obj (F.obj X),
      ∀ u : X ⟶ 𝒮.S.obj X, 𝒮'.tr (F.obj X) (F.map u ≫ θ) = 𝒮.tr X u := by
    obtain ⟨g, hg⟩ := (F.mapLinearMap k (X := X) (Y := 𝒮.S.obj X)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 F.map_injective)
    obtain ⟨θ, h⟩ := (𝒮'.perfect (F.obj X) _).2 (𝒮.tr X ∘ₗ g)
    exact ⟨θ, fun u => (LinearMap.congr_fun h _).trans (congrArg _ (LinearMap.congr_fun hg u))⟩
  choose θ hθ using ex
  have (X : C) : IsIso (θ X) := by
    let e := F.objObjPreimageIso (𝒮'.S.obj (F.obj X))
    obtain ⟨f, hf⟩ := (𝒮.perfect X _).2 (𝒮'.tr (F.obj X) ∘ₗ Linear.rightComp k _ e.hom ∘ₗ F.mapLinearMap k)
    refine ⟨e.inv ≫ F.map f, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := F.map_surjective (θ X ≫ e.inv)
      rw [← Category.assoc, ← hy, ← F.map_comp, ← F.map_id]
      congr 1
      exact (𝒮.perfect _ _).1 (LinearMap.ext fun u => by simpa [hy, hθ] using LinearMap.congr_fun hf (u ≫ y))
    · refine (𝒮'.perfect _ _).1 (LinearMap.ext fun v => ?_)
      obtain ⟨u, rfl⟩ : ∃ u, v = F.map u ≫ e.hom := ⟨F.preimage (v ≫ e.inv), by simp⟩
      simpa [← F.map_comp_assoc, -Functor.map_comp, hθ] using LinearMap.congr_fun hf u
  refine ⟨NatIso.ofComponents (fun X => asIso (θ X)) fun u => ?_⟩
  refine (𝒮'.perfect _ _).1 (LinearMap.ext fun h => ?_)
  dsimp [Linear.rightComp]
  obtain ⟨h, rfl⟩ := F.map_surjective h
  rw [← F.map_comp_assoc, hθ, ← 𝒮.tr_comm, ← Category.assoc, ← 𝒮'.tr_comm, ← F.map_comp_assoc, hθ]

variable [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- maps from X[j] to Y[q] are maps from X[j-q] to Y -/
theorem Z_move {X Y : C} {i j q : ℤ} (h : i + q = j) : Z (X⟦j⟧) (Y⟦q⟧) ↔ Z (X⟦i⟧) Y := by
  rw [← Z_map (shiftFunctor C q) (X := X⟦i⟧)]
  let e := (shiftFunctorAdd' C i q j h).app X
  exact ⟨Z_iso e, Z_iso e.symm⟩

variable [HasZeroObject C] [Pretriangulated C] [IsTriangulated C] (t : TStructure C) {U : C ⥤ C} {E : C}
  (hA : IsAmple t U E)

theorem heart_shift (q : ℤ) (H : C) [t.IsLE H q] [t.IsGE H q] : t.heart (H⟦q⟧) :=
  (t.mem_heart_iff _).2 ⟨t.isLE_shift H q q 0, t.isGE_shift H q q 0⟩

include hA

theorem le_tw (a : ℕ) (j n : ℤ) (h : j + n = 0) : t.IsLE ((twist U E a)⟦j⟧) n :=
  have := ((t.mem_heart_iff _).1 (hA.mem_heart a)).1
  t.isLE_shift _ 0 j n

theorem pos (M : C) (p j : ℤ) [t.IsGE M p] (h : 0 < p + j) (a : ℕ) : Z ((twist U E a)⟦j⟧) M := fun f =>
  have := le_tw t hA a j (-j) (by omega)
  t.zero f (-j) p

theorem single (q : ℤ) (H : C) [t.IsLE H q] [t.IsGE H q] : ∀ᶠ a in atTop, ∀ j < -q, Z ((twist U E a)⟦j⟧) H := by
  filter_upwards [eventually_atTop.2 (hA.vanishing _ (heart_shift t q H))] with a h j hj
  exact (Z_move rfl).1 (h (j + q) (by omega))

theorem vanish (p : ℤ) : ∀ (N : ℕ) (q : ℤ) (M : C) [t.IsGE M p] [t.IsLE M q], q < p + N →
    ∀ᶠ a in atTop, ∀ j < -q, Z ((twist U E a)⟦j⟧) M
  | 0, q, M, _, _, _ => .of_forall fun _ _ _ _ => (t.isZero M q p).eq_of_tgt _ _
  | N + 1, q, M, _, _, _ => by
    filter_upwards [vanish p N (q - 1) ((t.truncLT q).obj M) (by omega), single t hA q ((t.truncGE q).obj M)]
      with a h1 h2 j hj f
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (t.triangleLTGE_distinguished q M) f (h2 j hj _)
    rw [h1 j (by omega) g]
    exact zero_comp

/-- like an object of the heart: no maps from shifts of high twists -/
def SL (U : C ⥤ C) (E M : C) : Prop := ∀ᶠ a in atTop, ∀ j : ℤ, j ≠ 0 → Z ((twist U E a)⟦j⟧) M

theorem not_all (q : ℤ) (H : C) [t.IsLE H q] [t.IsGE H q] (h : ∀ᶠ a in atTop, Z ((twist U E a)⟦-q⟧) H) :
    IsZero H := by
  by_contra hne
  obtain ⟨a, ⟨f, hf⟩, h⟩ := ((frequently_atTop.2 (hA.detecting _ (heart_shift t q H) fun hz => hne <|
    ((shiftFunctor C (-q)).map_isZero hz).of_iso (shiftShiftNeg H q).symm)).and_eventually h).exists
  exact hf (Z_iso ((shiftFunctorZero C ℤ).app _) ((Z_move (neg_add_cancel q)).2 h) f)

theorem upper (p : ℤ) (M : C) [t.IsGE M p] (hs : SL U E M) (n : ℕ) : t.IsLE M n → t.IsLE M 0 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro (_ : t.IsLE M (n + 1))
    apply ih
    rw [t.isLE_iff_isZero_truncGE_obj n _ rfl]
    refine not_all t hA (n + 1) _ ?_
    filter_upwards [hs, vanish t hA p (n + 1 - p : ℤ).toNat n ((t.truncLT (n + 1)).obj M) (by omega)] with a h1 h2 f
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ (t.triangleLTGE_distinguished _ M) f
      ((Z_move (sub_add_cancel _ 1)).2 (h2 _ (by omega)) _)
    rw [h1 _ (by omega) g]
    exact zero_comp

theorem lower (M : C) (hs : SL U E M) (p : ℤ) (hp : p ≤ 0) : t.IsGE M p → t.IsGE M 0 := by
  induction p, hp using Int.leInductionDown with
  | base => exact id
  | pred p hp ih =>
    intro _
    apply ih
    rw [t.isGE_iff_isZero_truncLT_obj]
    refine not_all t hA (p - 1) _ ?_
    filter_upwards [hs] with a h f
    have := le_tw t hA a (-(p - 1)) (p - 1) (by omega)
    apply t.to_truncLT_obj_ext
    rw [zero_comp]
    exact h _ (by omega) _

theorem heart_iff (M : C) (hb : t.bounded M) : t.heart M ↔ SL U E M := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb
  rw [t.mem_heart_iff]
  refine ⟨fun ⟨_, _⟩ => ?_, fun hs => ⟨upper t hA p M hs q.toNat (t.isLE_of_le M q _),
    lower t hA M hs (min p 0) (min_le_right _ _) (t.isGE_of_ge M _ p)⟩⟩
  filter_upwards [single t hA 0 M] with a h j hj
  rcases hj.lt_or_gt with h1 | h1
  exacts [h j (by omega), pos t hA M 0 j (by omega) a]

end Aux474110

open Aux474110 in
theorem OMA.solution : type_of% @OMA.S_mo_474110.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ _ 𝒮 𝒮' F _ _ _
  refine ⟨serre_comm 𝒮 𝒮' F, ?_⟩
  intro _ t t' hb hb' n n' U U' hU E E' hE hE' s e ⟨M₀, hM₀, hne⟩
  have key (V : C ⥤ C) (V' : D ⥤ D) : Nonempty (V ≅ 𝒮.canonical n) → Nonempty (V' ≅ 𝒮'.canonical n') →
      (∀ X, Nonempty (F.obj (V.obj X) ≅ (V'.obj (F.obj X))⟦n' - n⟧)) ∧
        ∀ (Y : D) (j : ℤ), Nonempty (V'.obj (Y⟦j⟧) ≅ (V'.obj Y)⟦j⟧) := fun ⟨u⟩ ⟨u'⟩ => by
    obtain ⟨c⟩ := serre_comm 𝒮 𝒮' F
    refine ⟨fun X => ?_, fun Y j => ?_⟩
    · exact ⟨F.mapIso (u.app X) ≪≫ (F.commShiftIso _).app _ ≪≫ (shiftFunctor D _).mapIso (c.app X) ≪≫
        (shiftFunctorAdd' D (-n') (n' - n) _ (by omega)).app _ ≪≫ (shiftFunctor D _).mapIso (u'.app _).symm⟩
    · obtain ⟨c'⟩ := serre_comm 𝒮' 𝒮' (shiftFunctor D j)
      exact ⟨u'.app _ ≪≫ (shiftFunctor D _).mapIso (c'.app Y).symm ≪≫ (shiftFunctorComm D _ _).app _ ≪≫
        (shiftFunctor D _).mapIso (u'.app Y).symm⟩
  obtain ⟨d, hd, h1, h2⟩ : ∃ d : ℤ, (d = 0 ↔ n = n') ∧
      (∀ X, Nonempty (F.obj (U.functor.obj X) ≅ (U'.functor.obj (F.obj X))⟦d⟧)) ∧
        ∀ (Y : D) (j : ℤ), Nonempty (U'.functor.obj (Y⟦j⟧) ≅ (U'.functor.obj Y)⟦j⟧) := by
    rcases hU with ⟨u, u'⟩ | ⟨u, u'⟩
    · exact ⟨n' - n, by omega, key _ _ u u'⟩
    · obtain ⟨h1, h2⟩ := key _ _ u u'
      refine ⟨n - n', by omega, fun X => ?_, fun Y j => ?_⟩
      · obtain ⟨c⟩ := h1 (U.functor.obj X)
        obtain ⟨c'⟩ := h2 (F.obj (U.functor.obj X)) (n' - n)
        have i := U'.inverse.preimageIso (c' ≪≫ c.symm ≪≫ F.mapIso (U.unitIso.app X).symm ≪≫ U'.unitIso.app _)
        exact ⟨(shiftFunctorCompIsoId D (n' - n) (n - n') (by omega)).symm.app _ ≪≫ (shiftFunctor D _).mapIso i⟩
      · obtain ⟨c⟩ := h2 (U'.functor.obj Y) j
        exact ⟨U'.inverse.preimageIso
          ((U'.unitIso.app _).symm ≪≫ (shiftFunctor D j).mapIso (U'.unitIso.app Y) ≪≫ c.symm)⟩
  have htw (a : ℕ) : Nonempty (F.obj (twist U.functor E a) ≅ (twist U'.functor E' a)⟦s + a * d⟧) := by
    induction a with
    | zero => simpa [twist] using e
    | succ a ih =>
      obtain ⟨e1⟩ := ih
      obtain ⟨e2⟩ := h1 (twist U.functor E a)
      obtain ⟨e3⟩ := h2 (twist U'.functor E' a) (s + a * d)
      exact ⟨e2 ≪≫ (shiftFunctor D d).mapIso (U'.functor.mapIso e1 ≪≫ e3) ≪≫
        (shiftFunctorAdd' D _ d _ (by push_cast; ring)).symm.app _⟩
  obtain rfl : d = 0 := by
    by_contra h0
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb' (F.obj M₀)
    obtain ⟨a, ⟨f, hf⟩, ha, hv⟩ := ((frequently_atTop.2 (hE.detecting M₀ hM₀ hne)).and_eventually
      ((eventually_gt_atTop ((s + q).natAbs + (s + p).natAbs)).and
        (vanish t' hE' p (q - p + 1).toNat q (F.obj M₀) (by omega)))).exists
    obtain ⟨i⟩ := htw a
    refine hf ((Z_map F).1 (Z_iso i.symm ?_) f)
    rcases lt_or_gt_of_ne h0 with h | h
    · have : (a : ℤ) * d ≤ -a := by nlinarith
      exact hv _ (by omega)
    · have : (a : ℤ) ≤ a * d := by nlinarith
      exact pos t' hE' _ p _ (by omega) a
  have hZ (M : C) (a : ℕ) (j : ℤ) : Z ((twist U.functor E a)⟦j⟧) M ↔
      Z ((twist U'.functor E' a)⟦j⟧) ((F.obj M)⟦-s⟧) := by
    obtain ⟨i⟩ := htw a
    let c := (F.commShiftIso j).app _ ≪≫ (shiftFunctor D j).mapIso i ≪≫
      (shiftFunctorAdd' D (s + a * 0) j (j + s) (by omega)).symm.app _
    rw [← Z_map F, Z_move (add_neg_cancel_right j s)]
    exact ⟨Z_iso c, Z_iso c.symm⟩
  have hheart (M : C) : t.heart M ↔ t'.heart ((F.obj M)⟦-s⟧) := by
    rw [heart_iff t hE M (hb M), heart_iff t' hE' _ (hb' _)]
    simp only [SL, hZ]
  exact ⟨hd.1 rfl, hheart, ⟨(F.asEquivalence.trans (shiftEquiv D (-s))).congrFullSubcategory
    (by ext M; exact (hheart M).symm)⟩⟩

end
