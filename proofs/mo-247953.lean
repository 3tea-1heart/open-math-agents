import OMAStatements.S_mo_247953

namespace OMA.P_mo_247953

open OMA.S_mo_247953
open scoped TensorProduct
open TrivSqZeroExt Polynomial

universe u v

abbrev F := ULift.{u} ℚ
abbrev A := ULift.{v} ℚ
abbrev E := TrivSqZeroExt A.{v}[X] A.{v}[X]

instance : CharZero F.{u} := ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩

instance : Algebra F.{u} A.{v} := ULift.algebra' ℚ _

noncomputable abbrev G (S : Type v) [CommRing S] [Algebra F.{u} S] (T : S →ₗ[F.{u}] S)
    (hm : ∀ x y, T (x * y) = T x * y + x * T y) (h2 : ∀ x y, T x * T y = 0)
    (ht : ⨆ i : ℤ, Module.End.eigenspace T (i : F.{u}) = ⊤) : GradedCommAlg.{u,v} F.{u} where
  carrier := S
  grade i := Module.End.eigenspace T (i : F.{u})
  grading :=
    have : SetLike.GradedMonoid (fun i : ℤ => Module.End.eigenspace T (i : F.{u})) :=
      { one_mem := by simpa [Module.End.mem_eigenspace_iff] using hm 1 1
        mul_mem := fun {i j x y} hx hy => by
          simp only [Module.End.mem_eigenspace_iff] at hx hy ⊢
          simp [hm, hx, hy, add_smul] }
    DirectSum.IsInternal.gradedAlgebra <|
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(Module.End.eigenspaces_iSupIndep T).comp Int.cast_injective, ht⟩
  gradedComm i j x y hx hy := by
    have h := h2 x y
    rw [Module.End.mem_eigenspace_iff.1 hx, Module.End.mem_eigenspace_iff.1 hy, smul_mul_smul_comm,
      smul_eq_zero, mul_eq_zero, Int.cast_eq_zero, Int.cast_eq_zero] at h
    obtain (rfl | rfl) | h := h <;> simp [mul_comm, *]

variable {R : Type v} [CommRing R] [Algebra F.{u} R]

noncomputable def T : TrivSqZeroExt R R →ₗ[F.{u}] TrivSqZeroExt R R where
  toFun x := -inr x.snd
  map_add' x y := by simp only [snd_add, inr_add, neg_add]
  map_smul' r x := by simp

noncomputable def d (p : R) : TrivSqZeroExt R R →ₗ[F.{u}] TrivSqZeroExt R R where
  toFun x := inl (p * x.snd)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [Algebra.mul_smul_comm]

lemma key {i : ℤ} {x : TrivSqZeroExt R R} (h : T.{u} x = (i : F.{u}) • x) :
    (i = 0 ∨ x.fst = 0) ∧ (i = -1 ∨ x.snd = 0) := by
  have h1 := congrArg fst h
  have h2 := congrArg snd h
  simp [T] at h1 h2
  have : ((i : F.{u}) + 1) • x.snd = 0 := by rw [add_smul, one_smul, ← h2, neg_add_cancel]
  exact ⟨by simpa using smul_eq_zero.1 h1.symm,
    (smul_eq_zero.1 this).imp_left fun h => by exact_mod_cast eq_neg_of_add_eq_zero_left h⟩

lemma hr (b : R) : inr b ∈ Module.End.eigenspace (T.{u} (R := R)) ((-1 : ℤ) : F.{u}) := by
  simp [T]

noncomputable abbrev D (p : R) : CDGA.{u,v} F.{u} where
  graded := G (TrivSqZeroExt R R) T.{u}
    (fun x y => by apply TrivSqZeroExt.ext <;> simp [T] <;> ring)
    (fun x y => by simp [T]) (by
      refine eq_top_iff.2 fun x _ => ?_
      rw [← inl_fst_add_inr_snd_eq x]
      exact add_mem (Submodule.mem_iSup_of_mem 0 (by simp [T]))
        (Submodule.mem_iSup_of_mem (-1) (hr _)))
  d := d p
  d_mem i x hx := by
    have h := (key (Module.End.mem_eigenspace_iff.1 hx)).2
    apply Module.End.mem_eigenspace_iff.2
    obtain rfl | h := h <;> simp [T, d, *]
  d_sq x := by simp [d]
  leibniz i x y hx := by
    change d p (x * y) = d p x * y + (-1 : F.{u}) ^ i • (x * d p y)
    obtain ⟨h0 | h0, h1 | h1⟩ := key (Module.End.mem_eigenspace_iff.1 hx)
    · omega
    all_goals apply TrivSqZeroExt.ext <;> simp [d, h0, h1] <;> ring

noncomputable abbrev Q : CDGA.{u,v} F.{u} where
  graded := G A.{v} 0 (by simp) (by simp) (eq_top_iff.2 <| le_iSup_of_le 0 <| by simp)
  d := 0
  d_mem := by simp
  d_sq := by simp
  leibniz := by simp

noncomputable instance : GradedAlgebra Q.{u,v}.graded.grade := Q.graded.grading

noncomputable instance : GradedAlgebra (D.{u,v} (0 : A.{v}[X])).graded.grade := (D 0).graded.grading

noncomputable def incl : Hom Q.{u,v} (D (1 : A.{v}[X])) :=
  ⟨⟨IsScalarTower.toAlgHom F.{u} A.{v} E.{v}, fun hx => by
    replace hx := Module.End.mem_eigenspace_iff.1 hx
    apply Module.End.mem_eigenspace_iff.2
    obtain h | h := smul_eq_zero.1 hx.symm <;> simp [h, T, algebraMap_eq_inl']
    exacts [(zero_smul F _).symm, (smul_zero _).symm]⟩, fun x => by
     change algebraMap A.{v} E.{v} 0 = d.{u} 1 (algebraMap A.{v} E.{v} x)
     simp [d, algebraMap_eq_inl']⟩

lemma acyc : Acyclic (D.{u,v} (X : A.{v}[X])) := by
  refine ⟨fun x hx _ => ?_, fun r y _ h => ?_, fun i hi x hx hd => ?_⟩
  · have hs := (key (Module.End.mem_eigenspace_iff.1 hx)).2.resolve_left (by decide)
    refine ⟨⟨(x.fst.coeff 0).down⟩, inr x.fst.divX, hr _, ?_⟩
    apply TrivSqZeroExt.ext
    · exact (X_mul_divX_add _).symm.trans (add_comm _ _)
    · exact hs.trans (add_zero 0).symm
  · exact ULift.down_injective (by
      simpa [d, algebraMap_eq_inl'] using congrArg (fun z : E.{v} => z.fst.coeff 0) h)
  · exact ⟨0, zero_mem _, (TrivSqZeroExt.ext ((key (Module.End.mem_eigenspace_iff.1 hx)).1.resolve_left hi)
      ((mul_eq_zero.1 (congrArg fst hd)).resolve_left X_ne_zero)).trans (map_zero _).symm⟩

lemma ltensor : IsGradedTensorInclusion incl.{u,v} (D (X : A.{v}[X])) := by
  have : TensorProduct.CompatibleSMul F.{u} A.{v} A.{v} E.{v} :=
    .of_algebraMap_surjective _ _ fun a => ⟨⟨a.down⟩, rfl⟩
  refine ⟨⟨.id _ _, id⟩, Function.bijective_iff_has_inverse.2
    ⟨fun x : E => (1 : A) ⊗ₜ[F] x, fun t => ?_, fun x => by simp [incl]⟩⟩
  induction t using TensorProduct.induction_on with
  | tmul a x =>
    simp [incl, ← Algebra.smul_def]
    exact (TensorProduct.smul_tmul (a : A) (1 : A) (x : E)).symm.trans
      (congrArg (· ⊗ₜ[F] (x : E)) (mul_one (a : A)))
  | _ => simp_all [TensorProduct.tmul_add]

noncomputable def point : SimplexForms Q.{u,v} 0 where
  obj := Q
  incl := ⟨⟨.id _ _, id⟩, fun _ => rfl⟩
  coord _ := 1
  coord_mem _ := by simp
  sum_coord := by simp
  universal _ g t _ hs := ⟨g, ⟨rfl, fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    simpa using hs.symm⟩, fun f hf => hf.1⟩

end OMA.P_mo_247953

open OMA.P_mo_247953 TrivSqZeroExt in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247953.main) := by
  intro h
  obtain ⟨a, _⟩ := h _ Q Q _ _ incl acyc ltensor 0
    (fun m hm => (Nat.le_zero.1 hm).symm ▸ point) point.incl (fun _ => nofun)
    (fun _ _ => nofun) (fun _ _ _ => nofun)
  exact one_ne_zero (α := A) ((map_one a.val).symm.trans
    ((congrArg a.val (by simp [d])).trans (a.property (inr 1))))
