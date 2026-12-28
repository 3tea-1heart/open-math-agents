import OMAStatements.S_mo_189332

-- Crux. For every pair of universes u and v, let F be ULift.{u} (ZMod 2),
-- and E the lift to universe v of the square-zero extension of ZMod 2 by itself.
-- Give E the grading with scalars in degree 0 and the square-zero ideal in degree
-- -1, and let G be this grading with zero differential. Let c : FreeChains G →ₗ[F] F
-- take a tensor word [a, b] to the product of the square-zero coordinates of a and b,
-- and every word of any other length to zero.
-- Then ∀ w : Words G, c (hochschildBoundary G w) = 0.

namespace OMA
namespace Mo189332

open OMA.S_mo_189332

universe u v

private abbrev F := ULift.{u} (ZMod 2)
private abbrev E := ULift.{v} (TrivSqZeroExt (ZMod 2) (ZMod 2))

private instance : Algebra F.{u} E.{v} := ULift.algebra' _ _

private def fst : E.{v} →ₗ[F.{u}] F.{u} where
  toFun a := ⟨a.down.fst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def snd : E.{v} →ₗ[F.{u}] F.{u} where
  toFun a := ⟨a.down.snd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem snd_one : snd.{u,v} 1 = 0 := rfl

@[simp] private theorem fst_mul (a b : E.{v}) : fst.{u,v} (a * b) = fst a * fst b := rfl

@[simp] private theorem snd_mul (a b : E.{v}) :
    snd.{u,v} (a * b) = fst a * snd b + fst b * snd a :=
  ULift.ext _ _ <| by
    change (a.down * b.down).snd = a.down.fst * b.down.snd + b.down.fst * a.down.snd
    simp [mul_comm]

private theorem E_ext {a b : E.{v}} (h : fst.{u,v} a = fst b) (h' : snd.{u,v} a = snd b) : a = b :=
  ULift.ext _ _ (TrivSqZeroExt.ext (congrArg ULift.down h) (congrArg ULift.down h'))

private abbrev grade (i : ℤ) : Submodule F.{u} E.{v} where
  carrier := {a | (i ≠ 0 → fst.{u,v} a = 0) ∧ (i ≠ -1 → snd.{u,v} a = 0)}
  zero_mem' := by simp
  add_mem' ha hb := by constructor <;> intro h <;> simp [ha.1, ha.2, hb.1, hb.2, h]
  smul_mem' r a ha := by constructor <;> intro h <;> simp [ha.1, ha.2, h]

private def squareZero : GradedOperations F.{u} E.{v} where
  piece := grade.{u,v}
  one_mem := by simp [grade]
  mul_mem {i j _ _} ha hb := by
    constructor <;> intro h <;> by_cases i = 0 <;> by_cases j = 0 <;>
      first | omega | simp (disch := omega) [ha.1, ha.2, hb.1, hb.2]
  d := 0
  d_mem := by simp
  d_one := by simp
  d_squared := by simp
  leibniz := by simp

private theorem squareZero_internal : DirectSum.IsInternal (squareZero.{u,v}).piece := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) (top_unique fun a _ => ?_)
  · refine Submodule.disjoint_def.2 fun a ha h => E_ext.{u,v} ?_ ?_
    · by_cases hi : i = 0
      · exact (iSup₂_le (a := LinearMap.ker fst.{u,v}) fun j hj x (hx : x ∈ grade j) => hx.1 (by omega) : _ ≤ _) h
      · exact ha.1 hi
    · by_cases hi : i = -1
      · exact (iSup₂_le (a := LinearMap.ker snd.{u,v}) fun j hj x (hx : x ∈ grade j) => hx.2 (by omega) : _ ≤ _) h
      · exact ha.2 hi
  · rw [show a = ⟨.inl a.down.fst⟩ + ⟨.inr a.down.snd⟩ from
      ULift.ext _ _ (TrivSqZeroExt.inl_fst_add_inr_snd_eq a.down).symm]
    exact add_mem (Submodule.mem_iSup_of_mem 0 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
      (Submodule.mem_iSup_of_mem (-1) ⟨fun _ => rfl, fun h => absurd rfl h⟩)

private theorem squareZero_positive (n : ℤ) (hn : 0 < n) :
    cycles squareZero.{u,v} n = boundaries squareZero.{u,v} n := by
  have : grade.{u,v} n = ⊥ := (Submodule.eq_bot_iff _).2 fun a ha =>
    E_ext.{u,v} (ha.1 (by omega)) (ha.2 (by omega))
  simp [cycles, boundaries, squareZero, this]

private theorem sign_eq_one (i : ℤ) : koszulSign F.{u} i = 1 := by
  simp [koszulSign, CharTwo.neg_eq]

private theorem word_zero {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (G : GradedOperations K A) (pre post : Words G) (i : ℤ) :
    tensorWord G (pre ++ ⟨i, 0, (G.piece i).zero_mem⟩ :: post) ∈ tensorRelations G := by
  have h : _ ∈ tensorRelations G :=
    Submodule.subset_span (Or.inr (Or.inl ⟨pre, post, i, (0 : G.piece i), (0 : K), rfl⟩))
  simpa using h

private def wordCoeff (w : Words squareZero.{u,v}) : F.{u} :=
  if w.length = 2 then (w.map (snd.{u,v} ·.value)).prod else 0

private noncomputable def detect : FreeChains squareZero.{u,v} →ₗ[F] F.{u} :=
  Finsupp.linearCombination F.{u} wordCoeff

@[simp] private theorem detect_word (w : Words squareZero.{u,v}) :
    detect (tensorWord squareZero.{u,v} w) = wordCoeff w := by
  simp [detect, tensorWord]

private theorem detect_relations : tensorRelations squareZero.{u,v} ≤ LinearMap.ker detect :=
  Submodule.span_le.2 <| by
    rintro z (⟨pre, post, i, a, b, rfl⟩ | ⟨pre, post, i, a, r, rfl⟩ | ⟨pre, post, -, rfl⟩) <;>
      simp [wordCoeff, gradedUnit] <;> split_ifs <;> ring

private theorem detect_hochschild (w : Words squareZero.{u,v}) :
    detect (hochschildBoundary squareZero.{u,v} w) = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  on_goal 5 => simp (disch := (simp at *; omega)) [hochschildBoundary, wordCoeff, if_neg]
  all_goals simp [hochschildBoundary, Finset.sum_range_succ, wordCoeff, sign_eq_one, gradedDiff, gradedMul,
    show ∀ a, squareZero.{u,v}.d a = 0 from fun _ => rfl]
  ring_nf
  simp [CharTwo.two_eq_zero]

private def x : HomogeneousElement squareZero.{u,v} :=
  ⟨-1, ⟨.inr 1⟩, by simp [squareZero, grade]; rfl⟩

private theorem witness_cycle :
    Pi.single 0 (tensorWord squareZero.{u,v} [x, x]) ∈ periodicCycles squareZero.{u,v} (-1) := by
  refine ⟨⟨⟨0, fun j hj => Pi.single_eq_of_ne (by omega) _⟩, fun j _ => ?_⟩, fun j _ => ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · exact Submodule.subset_span ⟨[x, x], ⟨by simp, by simp [internalDegree, x]⟩, by simp⟩
    · simp [hj]
  · simp [periodicBoundary, Pi.single_apply, apply_ite, tensorWord, connesBoundary, hochschildBoundary,
      Finset.sum_range_succ, sign_eq_one, ← Finsupp.single_add, CharTwo.add_self_eq_zero, List.set]
    intro
    have h := word_zero squareZero.{u,v}
    exact add_mem (add_mem (add_mem (h [] [x] _) (h [x] [] _)) (h [] [] _)) (h [] [] _)

private theorem left_nonzero : ∃ c : periodicHomology squareZero.{u,v} (-1), c ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_, witness_cycle.{u,v}⟩, fun h => ?_⟩
  obtain ⟨_, ⟨z, -, rfl⟩, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).mp h))
  have := congrArg (fun c => detect.{u,v} (c 0)) hab
  simp [periodicBoundary, Finsupp.linearCombination_apply, map_finsuppSum, detect_hochschild, connesBoundary,
    LinearMap.mem_ker.1 (detect_relations (hb 0 trivial)), wordCoeff, gradedUnit] at this
  exact one_ne_zero (α := F.{u}) this

private abbrev H := zeroHomology squareZero.{u,v}
private abbrev D : GradedOperations F.{u} H.{u,v} := discreteOperations

private theorem H_scalar (a : H.{u,v}) : ∃ r : F.{u}, a = r • (1 : H.{u,v}) := by
  obtain ⟨y, rfl⟩ := (zeroBoundaries squareZero.{u,v}).ringCon.mk'_surjective a
  refine ⟨fst.{u,v} y, Eq.trans ?_ (Algebra.algebraMap_eq_smul_one _)⟩
  exact congrArg _ (Subtype.ext (E_ext rfl (y.2.1.2 (by decide))))

private theorem oddWord (w : Words D.{u,v})
    (hw : w ≠ [] ∧ (w.length : ℤ) - 1 + internalDegree D.{u,v} w ≠ 0) :
    tensorWord D.{u,v} w ∈ tensorRelations D.{u,v} := by
  have hz (pre post) (a : HomogeneousElement D.{u,v}) (h : a.degree ≠ 0) :
      tensorWord D.{u,v} (pre ++ a :: post) ∈ tensorRelations D.{u,v} := by
    rcases a with ⟨i, v, hv⟩
    obtain rfl : v = 0 := by simpa [D, discreteOperations, discretePiece, h] using hv
    exact word_zero D.{u,v} pre post i
  rcases w with _ | ⟨a, _ | ⟨⟨i, v, hv⟩, rest⟩⟩
  · exact (hw.1 rfl).elim
  · exact hz [] [] a (by simpa [internalDegree] using hw.2)
  · rcases eq_or_ne i 0 with rfl | h
    · obtain ⟨r, rfl⟩ := H_scalar v
      exact (Submodule.sub_mem_iff_left _ ((tensorRelations D).smul_mem r (Submodule.subset_span
        (Or.inr (Or.inr ⟨[a], rest, by simp, rfl⟩))))).mp
        (Submodule.subset_span (Or.inr (Or.inl ⟨[a], rest, 0, ⟨1, D.one_mem⟩, r, rfl⟩)))
    · exact hz [a] rest _ h

private theorem right_zero (c : periodicHomology D.{u,v} (-1)) : c = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
  refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right fun j hj => ?_)
  refine Submodule.span_le.mpr ?_ (z.2.1.2 j hj)
  rintro _ ⟨w, hw, rfl⟩
  exact oddWord w ⟨hw.1, by have := hw.2; omega⟩

end Mo189332
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189332.main) := by
  open OMA.Mo189332 in
  intro h
  obtain ⟨e⟩ := h _ _ squareZero squareZero_internal squareZero_positive (-1)
  obtain ⟨c, hc⟩ := left_nonzero
  exact hc (e.map_eq_zero_iff.1 (right_zero _))
