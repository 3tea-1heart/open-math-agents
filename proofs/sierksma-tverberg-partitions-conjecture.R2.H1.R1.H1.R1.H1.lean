import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H1

open OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
open OMA.S_sierksma_tverberg_partitions_conjecture
variable {n : ℕ}

private def det2 {K : Type} [CommRing K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def side {K : Type} [CommRing K] (a b c d u v : K × K) : K :=
  det2 c d b * det2 u v a - det2 c d a * det2 u v b

private def Regular {K : Type} [CommRing K] (x : Fin n → K × K) : Prop :=
  (∀ e : Fin 3 ↪ Fin n, det2 (x (e 0)) (x (e 1)) (x (e 2)) ≠ 0) ∧
  (∀ e : Fin 6 ↪ Fin n,
    side (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) (x (e 4)) (x (e 5)) ≠ 0)

private def liftQ (q : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((q i).1, (q i).2)


open Set Filter Topology

variable {n : ℕ}

private theorem nonzeroDense {ι : Type} [Finite ι]
    (f : ι → (Fin n → ℝ × ℝ) → ℝ)
    (h : ∀ i x, AnalyticAt ℝ (f i) x) (hw : ∀ i, ∃ x, f i x ≠ 0) :
    IsOpen {x | ∀ i, f i x ≠ 0} ∧ Dense {x | ∀ i, f i x ≠ 0} := by
  have ho : ∀ i, IsOpen {x | f i x ≠ 0} := fun i =>
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (h i x).continuousAt)
      continuous_const
  rw [Set.ofPred_forall]
  refine ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho ?_⟩
  intro i
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  by_contra hn
  have he : f i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact by_contra fun hne => hn ⟨y,hy,hne⟩
  have ha : AnalyticOnNhd ℝ (f i) univ := fun z _ => h i z
  obtain ⟨w,hw'⟩ := hw i
  exact hw' (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) w)

private theorem ana (i j k : Fin n) (x : Fin n → ℝ × ℝ) :
    AnalyticAt ℝ (fun y : Fin n → ℝ × ℝ => det2 (y i) (y j) (y k)) x := by
  have hp (a : Fin n) : AnalyticAt ℝ (fun y : Fin n → ℝ × ℝ => y a) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ × ℝ) a).analyticAt x
  have h1 (a : Fin n) := analyticAt_fst.comp (hp a)
  have h2 (a : Fin n) := analyticAt_snd.comp (hp a)
  exact (((h1 j).sub (h1 i)).mul ((h2 k).sub (h2 i))).sub
    (((h2 j).sub (h2 i)).mul ((h1 k).sub (h1 i)))

private theorem regularDense (m : ℕ) :
    IsOpen {x : Fin m → ℝ × ℝ | Regular x} ∧ Dense {x : Fin m → ℝ × ℝ | Regular x} := by
  have d3 := nonzeroDense
    (fun (e : Fin 3 ↪ Fin m) (x : Fin m → ℝ × ℝ) => det2 (x (e 0)) (x (e 1)) (x (e 2)))
    (fun e => ana _ _ _) (by
      intro e
      refine ⟨Function.extend e ![(0,0),(1,0),(0,1)] (fun _ => (0,0)), ?_⟩
      simp only [e.injective.extend_apply]
      change det2 ((0,0) : ℝ × ℝ) (1,0) (0,1) ≠ 0
      norm_num [det2])
  have d6 := nonzeroDense
    (fun (e : Fin 6 ↪ Fin m) (x : Fin m → ℝ × ℝ) =>
      side (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) (x (e 4)) (x (e 5)))
    (by
      intro e x
      exact ((ana (e 2) (e 3) (e 1) x).mul (ana (e 4) (e 5) (e 0) x)).sub
        ((ana (e 2) (e 3) (e 0) x).mul (ana (e 4) (e 5) (e 1) x)))
    (by
      intro e
      refine ⟨Function.extend e ![(0,0),(1,0),(0,0),(0,1),(0,1),(1,1)] (fun _ => (0,0)), ?_⟩
      simp only [e.injective.extend_apply]
      change side ((0,0) : ℝ × ℝ) (1,0) (0,0) (0,1) (0,1) (1,1) ≠ 0
      norm_num [side, det2])
  exact ⟨d3.1.inter d6.1, d3.2.inter_of_isOpen_left d6.2 d3.1⟩

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H1
open OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H1

open OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro n
  change Dense (liftQ '' {q : Fin n → ℚ × ℚ | Regular q})
  have hr : DenseRange (liftQ (n := n)) :=
    DenseRange.piMap (f := fun _ : Fin n => Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))
      (fun _ => Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  obtain ⟨ho,hd⟩ := regularDense n
  apply Dense.mono _ (hd.inter_of_isOpen_left hr ho)
  rintro _ ⟨h, q, rfl⟩
  refine ⟨q, ?_, rfl⟩
  change Regular (liftQ q) at h
  change Regular q
  simp only [Regular, side, det2, liftQ] at h ⊢
  exact_mod_cast h
