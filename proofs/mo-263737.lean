import OMAStatements.S_mo_263737

namespace OMA.S_mo_263737_Proof

open OMA.S_mo_263737

variable {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C} {τ : GrothendieckTopology C}

private lemma cov_pb {c x : C.Obj} {f : C.hHom x c} {T : Sieve C c} (hf : T.mem f) :
    τ.IsCovering x (pullbackSieve f T) := by
  rw [show pullbackSieve f T = maximalSieve C x by
    simp only [pullbackSieve, maximalSieve, Sieve.mk.injEq]
    funext y g
    exact eq_true (T.closed g hf)]
  exact τ.covering_max x

private lemma covering_mono {c : C.Obj} {R T : Sieve C c}
    (hR : τ.IsCovering c R) (hsub : ∀ {x : C.Obj} (f : C.hHom x c), R.mem f → T.mem f) :
    τ.IsCovering c T :=
  τ.covering_trans R T hR fun _ f hf => cov_pb (hsub f hf)

variable {PC : PShCat S C} {PD : PShCat S i.D}

private lemma part2 (K : KanTriple i PC PD) (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hC1 : IsCoveringDense i τ) (hC2 : IsLocallyKanDense K τ) :
    SheafEquivalence K τ τD := by
  have hepsAll := K.epsBang_local_of_yoneda τ hC2
  have hunit : ∀ F, IsSheaf PC τ F → PShEquiv PC (K.etaLower F) := fun F hF =>
    PC.yoneda_detects_equiv _ fun c =>
      S.equiv_of_comp_left (K.mate_identity _ _ ▸ S.equiv_comp (hC2 c F hF) (K.adjBang_equiv _ _))
        (K.adjLower_equiv _ _)
  refine ⟨fun F hF d R hR => ?_, fun G hG c R hR => ?_, hunit, fun G _ => K.epsLower_equiv G,
    fun F1 F2 _ hF2 => K.iStarMapSpace_eq F1 F2 ▸ S.equiv_comp (hunit F2 hF2 F1).2 (K.adjLower_equiv _ _),
    fun G1 G2 _ _ => S.equiv_of_comp_left (K.iLowerMapSpace_eq G1 G2 ▸ (K.epsLower_equiv G1 G2).1)
      (K.adjLower_equiv _ _)⟩
  · have hsf : IsLocalEquiv PC τ (K.sieveFactor R) := fun F' hF' => by
      refine S.equiv_of_comp_left ?_ (hepsAll _ F' hF')
      rw [← PC.precomp_comp, K.epsBang_nat, PC.precomp_comp]
      exact S.equiv_comp (hepsAll _ F' hF') (S.equiv_of_comp_left
        (K.adjBang_nat_left _ F' ▸ S.equiv_comp (K.adjBang_equiv _ F') (K.sieveFactor_iStar_equiv R _).1)
        (K.adjBang_equiv _ _))
    have h1 := S.equiv_comp (hF _ _ ((hτD d R).mp hR)) (hsf F hF)
    rw [← PC.precomp_comp, K.sieveFactor_comm, PC.precomp_comp] at h1
    exact S.equiv_of_comp_right (K.adjBang_nat_left _ F ▸ S.equiv_comp
      (S.equiv_of_comp_right h1 (K.yonedaComp_equiv d F).1) (K.adjBang_equiv _ _)) (K.adjBang_equiv _ _)
  · refine S.equiv_of_comp_left (K.adjLower_nat_left _ G ▸ S.equiv_comp (K.adjLower_equiv _ G)
      (K.sieve_pullback_descent c R G fun d f => hG d _ ((hτD d _).mpr ?_))) (K.adjLower_equiv _ G)
    refine τ.covering_trans _ _ (τ.covering_pullback f R hR) fun x h hh =>
      τ.covering_trans _ _ (hC1 x) fun y _ ⟨d0, k1, k2, e⟩ => e ▸ cov_pb (T := pullbackSieve h _)
        ⟨d0, k1, i.preimageH (C.hcomp h k2),
          by show (pullbackSieve f R).mem (i.mapH _); rw [i.mapH_preimageH]; exact Sieve.closed _ k2 hh,
          by rw [i.mapH_preimageH, C.hassoc]⟩

private def S0 : SpaceCat := by
  refine ⟨PUnit, fun _ _ => Unit, ?_, ?_, fun _ => True, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact ⟨⟩

private def triv (α : Type) : InftyCat S0 := by
  refine ⟨α, fun _ _ => Unit, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | exact ⟨⟩ | rfl

private def P (C : InftyCat S0) : PShCat S0 C := by
  apply PShCat.mk PUnit fun _ _ => Unit
  repeat any_goals first | exact ⟨⟩ | rfl | constructor | intro

end OMA.S_mo_263737_Proof

open OMA.S_mo_263737 OMA.S_mo_263737_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_263737.main := by
  refine ⟨fun S C i τ hC1 => ⟨⟨InducedCovering i τ, fun d => ?_, fun f R hR => ?_, fun R T hR hT => ?_⟩,
      fun _ _ => Iff.rfl⟩, fun _ _ _ _ _ _ => part2,
    fun S _ _ _ _ _ K _ h c F hF => S.equiv_of_comp_left
      (K.mate_identity _ _ ▸ S.equiv_comp (h.unit_equiv F hF _).2 (K.adjLower_equiv _ _))
      (K.adjBang_equiv _ _),
    fun S _ _ τ _ PD K τD hτD hC1 h => ?_, ?_⟩
  · exact covering_mono (τ.covering_max _) fun f _ => ⟨d, f, i.D.hid d, trivial, by rw [i.mapH_id, C.hid_left]⟩
  · refine τ.covering_trans _ _ (τ.covering_pullback (i.mapH f) _ hR) fun x h ⟨d'', g, r, hr, e⟩ =>
      τ.covering_trans _ _ (hC1 x) fun y _ ⟨d0, k1, k2, ek⟩ => ek ▸ cov_pb (T := pullbackSieve h _) ?_
    have huv : i.D.hcomp f (i.preimageH (C.hcomp h k2)) = i.D.hcomp r (i.preimageH (C.hcomp g k2)) :=
      Function.LeftInverse.injective i.preimageH_mapH
        (by simp only [i.mapH_comp, i.mapH_preimageH, C.hassoc, e])
    exact ⟨d0, k1, i.preimageH (C.hcomp h k2), show R.mem (i.D.hcomp f _) from huv ▸ R.closed _ hr,
      by rw [i.mapH_preimageH, C.hassoc]⟩
  · exact τ.covering_trans _ _ hR fun x h ⟨d', g, r, hr, e⟩ => e ▸
      covering_mono (τ.covering_pullback g _ (hT d' r hr))
        fun k ⟨d'', m, u, hu, hk⟩ =>
          ⟨d'', m, i.D.hcomp r u, hu, by rw [i.mapH_comp, ← C.hassoc, hk, C.hassoc]⟩
  · have hC2 : IsLocallyKanDense K τ := fun c => h _ fun Z =>
      ⟨S.equiv_of_comp_left (by rw [← PD.precomp_comp, K.triangle_bang, PD.precomp_id]; exact S.equiv_id _)
          (K.etaBang_equiv _ Z).1,
        S.equiv_of_comp_right (by rw [← PD.postcomp_comp, K.triangle_bang, PD.postcomp_id]; exact S.equiv_id _)
          (K.etaBang_equiv _ Z).2⟩
    exact ⟨hC2, part2 K τD hτD hC1 hC2⟩
  · refine ⟨S0, triv Unit, ⟨triv Empty, nofun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun _ _ => True, ?_, ?_, ?_⟩,
      P _, P _, ?_, ⟨(), nofun⟩, ?_, ?_⟩
    repeat any_goals first | exact ⟨⟩ | rfl | constructor | intro
