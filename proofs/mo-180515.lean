import OMAStatements.S_mo_180515
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Algebra.Order.Field.Rat

noncomputable section

open OMA.S_mo_180515

variable {R : Type*} [CommRing R] {n : ℕ}

lemma dm_mul (A V B W : Matrix (Fin n) (Fin n) R) :
    dualMatrix A V * dualMatrix B W = dualMatrix (A * B) (A * W + V * B) := by
  ext i j <;> simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
    Finset.sum_add_distrib, mul_comm]

lemma dm_one : dualMatrix (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j <;> by_cases h : i = j <;> simp [dualMatrix, Matrix.one_apply, h]

lemma dm_fs (A V : Matrix (Fin n) (Fin n) R) :
    dualFst (dualMatrix A V) = A ∧ dualSnd (dualMatrix A V) = V := by
  constructor <;> ext <;> simp [dualFst, dualSnd, dualMatrix]

lemma dm_iff (G : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A V : Matrix (Fin n) (Fin n) R) :
    V ∈ orbitTangentSet G A ↔ ∃ X ∈ lieTangentSet G, X * A = V := by
  constructor
  · rintro ⟨g, hg, hf, hm⟩
    have e : g.1 = dualMatrix 1 (dualSnd g.1) := by
      rw [← hf]; ext <;> simp [dualMatrix, dualFst, dualSnd]
    refine ⟨_, ⟨g, hg, e⟩, ?_⟩
    rw [e, dm_mul] at hm
    simpa [dm_fs] using congrArg dualSnd hm
  · rintro ⟨X, ⟨g, hg, e⟩, rfl⟩
    exact ⟨g, hg, by simp [e, dm_fs], by simp [e, dm_mul]⟩

variable (k : Type*) [Field k]

def augR : AddMonoidAlgebra k NNRat →+* k :=
  (AddMonoidAlgebra.lift k k NNRat
    { toFun := fun x => if x.toAdd = 0 then 1 else 0
      map_one' := by simp
      map_mul' := fun a b => by by_cases a = 1 <;> simp [*] }).toRingHom

lemma augR_single (q : NNRat) : augR k (.single q 1) = if q = 0 then 1 else 0 := by
  simp [augR, AddMonoidAlgebra.lift_single]

instance : (RingHom.ker (augR k)).IsPrime := RingHom.ker_isPrime _

abbrev Loc := Localization.AtPrime (RingHom.ker (augR k))

def x1 : Loc k := algebraMap (AddMonoidAlgebra k NNRat) (Loc k) (.single 1 1)

lemma x1_ne : x1 k ≠ 0 :=
  (map_ne_zero_iff _ (IsLocalization.injective (Loc k)
    (RingHom.ker (augR k)).primeCompl_le_nonZeroDivisors)).2 (by simp)

lemma x1_mem (p : ℕ) : x1 k ∈ IsLocalRing.maximalIdeal (Loc k) ^ (p + 1) := by
  have h : ((p + 1 : ℕ) : NNRat) ≠ 0 := by positivity
  rw [show x1 k = algebraMap (AddMonoidAlgebra k NNRat) (Loc k) (.single ((p + 1 : ℕ) : NNRat)⁻¹ 1) ^
      (p + 1) by rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_inv_cancel₀ h, x1]]
  exact Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Loc k) (RingHom.ker (augR k)) _).2
    (by simp [augR_single])) _

theorem OMA.solution : type_of% @OMA.S_mo_180515.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ n X Y A
    simp [dm_mul, dm_one, add_comm]
  · intro R _ _ _ n G hG A
    let L : Submodule k (Matrix (Fin n) (Fin n) R) :=
      { carrier := lieTangentSet G
        zero_mem' := ⟨1, G.one_mem, dm_one.symm⟩
        add_mem' := by
          rintro X Y ⟨g, hg, h⟩ ⟨g', hg', h'⟩
          exact ⟨_, mul_mem hg hg', by simp [h, h', dm_mul, add_comm]⟩
        smul_mem' := by
          rintro c X ⟨g, hg, h⟩
          obtain ⟨g', hg', e⟩ := hG c g hg
          exact ⟨g', hg', by simp [e, scaleDual, h, dm_fs]⟩ }
    exact ⟨L, L.map (LinearMap.mulRight k A), rfl, Set.ext fun V => (dm_iff G A V).symm,
      fun V => by simp [eq_comm]⟩
  · intro R _ _ _ n G A V hV p
    obtain ⟨X, hX, rfl⟩ := (dm_iff _ _ _).1 hV
    exact ⟨⟨X, hX, map_mul _ X A⟩, rfl⟩
  · intro R _ _ _ n hn
    constructor
    · intro h r hr
      have hV : (Matrix.of fun _ _ => r : Matrix (Fin n) (Fin n) R) ∈ flatMatrixKernel n := fun p => by
        ext; exact Ideal.Quotient.eq_zero_iff_mem.2 (hr p)
      rw [h] at hV
      exact congrFun (congrFun hV ⟨0, hn⟩) ⟨0, hn⟩
    · intro h
      ext V
      refine ⟨fun hV => Matrix.ext fun i j => h _ fun p =>
        Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun (hV p) i) j), ?_⟩
      rintro rfl p
      exact map_zero _
  · intro n hn
    have hu : IsUnit (1 + x1 k) := by
      simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        (neg_mem (by simpa using x1_mem k 0 : x1 k ∈ IsLocalRing.maximalIdeal (Loc k)))
    let V := Matrix.scalar (Fin n) (x1 k)
    have hne : V ≠ 0 := fun h => x1_ne k (by simpa [V] using congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩)
    have hV : ∀ p, jetMatrix p V = 0 := fun p => by
      ext
      simp [jetMatrix, V, Matrix.diagonal_apply, apply_ite,
        Ideal.Quotient.eq_zero_iff_mem.2 (x1_mem k p)]
    have hg : IsUnit (1 + V) := by
      simpa only [map_add, map_one] using hu.map (Matrix.scalar (Fin n))
    refine ⟨Loc k, inferInstance, inferInstance, inferInstance, 1, hg.unit, V,
      (dm_iff _ _ _).2 ⟨V, ⟨⟨dualMatrix 1 V, dualMatrix 1 (-V), by simp [dm_mul, dm_one],
        by simp [dm_mul, dm_one]⟩, trivial, rfl⟩, mul_one V⟩,
      hne, hV, by simp [hne], fun p => by simp [hV]⟩

end
