import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H2

open OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
open OMA.S_sierksma_tverberg_partitions_conjecture
private def size (r : ℕ) := (r - 1) * (2 + 1) + 1
private noncomputable def vec (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1, a.2]

open Set Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 2)
variable {n r : ℕ}

private theorem hull (x : Fin n → E) (b : Finset (Fin n)) (z : E) :
    z ∈ convexHull ℝ (x '' (b : Set (Fin n))) ↔
      ∃ w : stdSimplex ℝ b, ∑ j : b, w.val j • x j = z := by
  classical
  let L : (b → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w => ∑ j : b, w j • x j
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [Finset.smul_sum, mul_smul] }
  have hr : x '' (b : Set (Fin n)) =
      Set.range (L ∘ fun i j : b => if i = j then (1 : ℝ) else 0) := by
    have hb (i : b) : L (fun j : b => if i = j then 1 else 0) = x i := by
      simp [L, ite_smul]
    ext p
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,hb _⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,(hb i).symm⟩
  rw [hr, Set.range_comp, ← LinearMap.image_convexHull, convexHull_basis_eq_stdSimplex]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨⟨w,hw⟩,he⟩
  · rintro ⟨w,he⟩
    exact ⟨w,w.property,he⟩

private theorem closedCenters [Nonempty (Fin r)] (P : Fin r → Finset (Fin n)) :
    IsClosed {x : Fin n → E | ∃ z, ∀ i, z ∈ convexHull ℝ (x '' (P i : Set (Fin n)))} := by
  classical
  let W := ∀ i, stdSimplex ℝ (P i)
  let f : Fin r → ((Fin n → E) × W) → E :=
    fun i p => ∑ j : P i, (p.2 i).val j • p.1 j
  have hf (i : Fin r) : Continuous (f i) := by
    unfold f
    apply continuous_finsetSum
    intro j _
    have hw : Continuous (fun p : (Fin n → E) × W => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hw' : Continuous (fun p : (Fin n → E) × W => (p.2 i).val) := hw.subtype_val
    exact ((continuous_apply j).comp hw').smul ((continuous_apply j.val).comp continuous_fst)
  let a := Classical.arbitrary (Fin r)
  let S := {p : (Fin n → E) × W | ∀ i, f i p = f a p}
  have hc : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (hf i) (hf a)
  have he : {x : Fin n → E | ∃ z, ∀ i, z ∈ convexHull ℝ (x '' (P i : Set (Fin n)))} =
      Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      choose w hw using fun i => (hull x (P i) z).mp (hz i)
      exact ⟨(x,w), fun i => (hw i).trans (hw a).symm, rfl⟩
    · rintro ⟨⟨y,w⟩,hw,rfl⟩
      exact ⟨f a (y,w), fun i => (hull y (P i) _).mpr ⟨w i,hw i⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hc

private theorem closedCount [Nonempty (Fin r)] (k : ℕ) :
    IsClosed {x : Fin n → E | k ≤ Set.ncard (tverbergPartitionSet (r := r) x)} := by
  rw [isClosed_iff_frequently]
  intro x hx
  have ev : ∀ᶠ y in 𝓝 x, ∀ P : Fin r → Finset (Fin n),
      IsTverbergPartition y P → IsTverbergPartition x P := by
    rw [Filter.eventually_all]
    intro P
    by_cases h : ∃ z, ∀ i, z ∈ convexHull ℝ (x '' (P i : Set (Fin n)))
    · exact Eventually.of_forall fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.1,h⟩
    · filter_upwards [(closedCenters P).isOpen_compl.mem_nhds h] with y hy
      exact fun ht => False.elim (hy ht.2.2.2)
  obtain ⟨y,hy,hsub⟩ := (hx.and_eventually ev).exists
  exact le_trans hy (Set.ncard_le_ncard (show tverbergPartitionSet (r := r) y ⊆
    tverbergPartitionSet (r := r) x from fun P hp => hsub P hp))

private theorem vecCont : Continuous vec := by
  unfold vec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun a : ℝ × ℝ => ![a.1, a.2]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H2
open OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro r hr
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  exact (closedCount (r := r) _).preimage
    (show Continuous (fun x : Fin (size r) → ℝ × ℝ =>
      vec ∘ x) from
      continuous_pi fun i => vecCont.comp (continuous_apply i))
