import OMAReductions.R_mo_242896_R1

-- Reduction mo-242896.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_242896_R1_H2_R1

open Filter OMA.S_mo_242896
open scoped Topology

/-- A uniform family of finite tests. Each test only constrains finitely
many values, and no compatibility is asked of maps on different tests. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] [Group.FG G] [Group.ResiduallyFinite G],
    Countable G ∧ ∃ (S : Finset G) (l u : ℕ → ℝ),
      Subgroup.closure (S : Set G) = ⊤ ∧ Tendsto l atTop atTop ∧ (∀ n, 0 ≤ u n) ∧
      ∀ T : Finset G, ∃ f : G → lp (fun _ : ℕ => ℝ) 2,
        ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ∈ Set.Icc (l (wordDist S x y)) (u (wordDist S x y))

/-- Pointwise sequential closedness of Hilbert distance kernels on a
countable set. There is no group or word metric in this question. -/
def H2 : Prop :=
  ∀ (X : Type) [Countable X] (f : ℕ → X → lp (fun _ : ℕ => ℝ) 2) (d : X × X → ℝ),
    (∀ x y, Tendsto (fun n => ‖f n x - f n y‖) atTop (𝓝 (d (x,y)))) →
    ∃ F : X → lp (fun _ : ℕ => ℝ) 2, ∀ x y, ‖F x - F y‖ = d (x,y)

private lemma escape (a : ℕ → ℕ) (b l u : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (h : ∀ n, b n ∈ Set.Icc (l (a n)) (u (a n))) :
    Tendsto b atTop atTop ↔ Tendsto a atTop atTop := by
  constructor
  · intro hb
    refine tendsto_atTop.mpr fun k => ?_
    obtain ⟨C, hC⟩ := ((Finset.range k).finite_toSet.image u).bddAbove
    filter_upwards [hb.eventually (eventually_gt_atTop C)] with n hn
    by_contra! hlt
    exact (hn.not_ge ((h n).2.trans (hC (Set.mem_image_of_mem u (Finset.mem_range.mpr hlt)))))
  · intro ha
    exact tendsto_atTop_mono (fun n => (h n).1) (hl.comp ha)

theorem main : H1 → H2 → OMA.R_mo_242896_R1.H2 := by
  classical
  intro tests realize G _ _ _ _
  obtain ⟨cnt, S, l, u, gen, hl, hu, finiteTest⟩ := tests G
  letI : Countable G := cnt
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let T (n : ℕ) := (Finset.range n).image e
  have covers (x : G) : ∀ᶠ n in atTop, x ∈ T n := by
    obtain ⟨m, rfl⟩ := he x
    filter_upwards [eventually_gt_atTop m] with n hn
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hn)
  choose f hf using fun n => finiteTest (T n)
  let U (p : G × G) := u (wordDist S p.1 p.2)
  let C := Set.pi Set.univ (fun p : G × G => Set.Icc 0 (U p))
  have compact : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  let k (n : ℕ) (p : G × G) := min ‖f n p.1 - f n p.2‖ (U p)
  have inside (n) : k n ∈ C := fun p _ =>
    ⟨le_min (norm_nonneg _) (hu _), min_le_right _ _⟩
  obtain ⟨d, _, φ, mono, lim⟩ := compact.tendsto_subseq (x := k) inside
  have bounds (x y : G) : ∀ᶠ n in atTop,
      ‖f (φ n) x - f (φ n) y‖ ∈ Set.Icc (l (wordDist S x y)) (u (wordDist S x y)) := by
    filter_upwards [mono.tendsto_atTop.eventually (covers x),
      mono.tendsto_atTop.eventually (covers y)] with n hx hy
    exact hf _ x hx y hy
  have conv (x y : G) :
      Tendsto (fun n => ‖f (φ n) x - f (φ n) y‖) atTop (𝓝 (d (x,y))) := by
    apply (tendsto_pi_nhds.mp lim (x,y)).congr'
    filter_upwards [bounds x y] with n hn
    exact min_eq_left hn.2
  obtain ⟨F, hF⟩ := realize G (fun n => f (φ n)) d conv
  refine ⟨S, F, gen, fun g h => escape _ _ l u hl ?_⟩
  intro n
  change ‖F (g n) - F (h n)‖ ∈ Set.Icc (l (wordDist S (g n) (h n))) (u (wordDist S (g n) (h n)))
  rw [hF]
  exact isClosed_Icc.mem_of_tendsto (conv _ _) (bounds _ _)

end OMA.R_mo_242896_R1_H2_R1
