import OMAReductions.R_mo_346293_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H2

open TopologicalSpace Metric Set
open OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1

private def polydisc {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) : Opens (Fin N → ℂ) :=
  ⟨{z | ∀ j, ‖z j - c j‖ < r j}, by
    have : {z : Fin N → ℂ | ∀ j, ‖z j - c j‖ < r j} = ⋂ j, {z | ‖z j - c j‖ < r j} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const⟩

private def embed {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) :
    (Fin d → ℂ) → (Fin (d + m) → ℂ) :=
  fun z => Fin.addCases z (fun j => L j z)

private lemma continuous_embed {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) :
    Continuous (embed L) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa [embed] using continuous_apply i
  · simpa [embed] using (L j).continuous

private def discPolytope {d m : ℕ} (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
    (c : Fin (d + m) → ℂ) (r : Fin (d + m) → ℝ) : Opens (Fin d → ℂ) :=
  ⟨embed L ⁻¹' (polydisc c r : Set (Fin (d + m) → ℂ)),
    (polydisc c r).isOpen.preimage (continuous_embed L)⟩

private def innerSet {d : ℕ} (Ω : Set (Fin d → ℂ)) (ε : ℝ) : Set (Fin d → ℂ) :=
  {z | ball z ε ⊆ Ω}

private lemma isClosed_innerSet {d : ℕ} (Ω : Set (Fin d → ℂ)) (ε : ℝ) :
    IsClosed (innerSet Ω ε) := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro z hz
  simp only [Set.mem_compl_iff, innerSet, Set.mem_ofPred_eq, Set.not_subset] at hz
  obtain ⟨w, hw, hwΩ⟩ := hz
  have hδ : 0 < ε - dist w z := sub_pos.mpr (mem_ball.mp hw)
  refine ⟨ε - dist w z, hδ, fun z' hz' => ?_⟩
  simp only [Set.mem_compl_iff, innerSet, Set.mem_ofPred_eq, Set.not_subset]
  refine ⟨w, mem_ball.mpr ?_, hwΩ⟩
  have h1 := dist_triangle w z z'
  have h2 : dist z z' = dist z' z := dist_comm z z'
  have h3 : dist z' z < ε - dist w z := mem_ball.mp hz'
  linarith

private lemma convex_innerSet {d : ℕ} {Ω : Set (Fin d → ℂ)} (hΩ : Convex ℝ Ω) (ε : ℝ) :
    Convex ℝ (innerSet Ω ε) := by
  intro x hx y hy a b ha hb hab w hw
  set v := w - (a • x + b • y)
  have hv : ‖v‖ < ε := by simpa [v, dist_eq_norm] using mem_ball.mp hw
  have hxv : x + v ∈ Ω := hx (by simpa [dist_eq_norm] using hv)
  have hyv : y + v ∈ Ω := hy (by simpa [dist_eq_norm] using hv)
  have hw_eq : w = a • (x + v) + b • (y + v) := by
    simp only [smul_add, v]
    have h1 : a • (w - (a • x + b • y)) + b • (w - (a • x + b • y)) =
        (a + b) • (w - (a • x + b • y)) := (add_smul a b _).symm
    calc w = (a • x + b • y) + (w - (a • x + b • y)) := (add_sub_cancel _ _).symm
      _ = (a • x + b • y) + (a + b) • (w - (a • x + b • y)) := by rw [hab, one_smul]
      _ = (a • x + b • y) + (a • (w - (a • x + b • y)) + b • (w - (a • x + b • y))) := by rw [h1]
      _ = (a • x + a • (w - (a • x + b • y))) + (b • y + b • (w - (a • x + b • y))) := by abel
  rw [hw_eq]
  exact hΩ hxv hyv ha hb hab

private lemma innerSet_subset {d : ℕ} {Ω : Set (Fin d → ℂ)} {ε : ℝ} (hε : 0 < ε) :
    innerSet Ω ε ⊆ Ω :=
  fun z hz => hz (mem_ball_self hε)

private lemma disc_separate {d : ℕ} {K : Set (Fin d → ℂ)}
    (hKc : Convex ℝ K) (hKcomp : IsCompact K) (hKne : K.Nonempty)
    {p : Fin d → ℂ} (hp : p ∉ K) :
    ∃ (L : (Fin d → ℂ) →L[ℂ] ℂ) (a : ℂ) (M : ℝ) (v : ℝ),
      0 < M ∧
      (∀ z ∈ K, ‖L z - a‖ < M) ∧
      v < (L p).re ∧
      (∀ q : Fin d → ℂ, v < (L q).re → M < ‖L q - a‖) := by
  obtain ⟨L, u, v, hKu, huv, hvp⟩ :=
    RCLike.geometric_hahn_banach_compact_closed (𝕜 := ℂ) hKc hKcomp
      (convex_singleton p) isClosed_singleton (Set.disjoint_singleton_right.mpr hp)
  have hvp' : v < (L p).re := hvp p (Set.mem_singleton p)
  have hcont1 : ContinuousOn (fun z => u - (L z).re) K :=
    (continuous_const.sub (Complex.continuous_re.comp L.continuous)).continuousOn
  obtain ⟨z₁, hz₁K, hz₁min⟩ := hKcomp.exists_isMinOn hKne hcont1
  set δ := u - (L z₁).re
  have hδ : 0 < δ := sub_pos.mpr (hKu z₁ hz₁K)
  have hcont2 : ContinuousOn (fun z => (u - (L z).re) ^ 2 + (L z).im ^ 2) K :=
    (((continuous_const.sub (Complex.continuous_re.comp L.continuous)).pow 2).add
      ((Complex.continuous_im.comp L.continuous).pow 2)).continuousOn
  obtain ⟨z₂, hz₂K, hz₂max⟩ := hKcomp.exists_isMaxOn hKne hcont2
  set B := (u - (L z₂).re) ^ 2 + (L z₂).im ^ 2
  have hB : 0 ≤ B := add_nonneg (sq_nonneg _) (sq_nonneg _)
  set M := B / δ + 1
  have hM : 0 < M := by positivity
  set a : ℂ := ((u - M : ℝ) : ℂ)
  refine ⟨L, a, M, v, hM, ?_, hvp', ?_⟩
  · intro z hz
    have hδz : δ ≤ u - (L z).re := hz₁min hz
    have hBz : (u - (L z).re) ^ 2 + (L z).im ^ 2 ≤ B := hz₂max hz
    have hsq : ‖L z - a‖ ^ 2 < M ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (L z - a).re = M - (u - (L z).re) := by simp [a]; ring
      have him : (L z - a).im = (L z).im := by simp [a]
      rw [hre, him]
      have h2Mδ : B < 2 * M * (u - (L z).re) := by
        have h1 : B / δ < M := by simp [M]
        have h2 : B < M * δ := (div_lt_iff₀ hδ).mp h1
        have h3 : M * δ ≤ M * (u - (L z).re) := mul_le_mul_of_nonneg_left hδz hM.le
        have h4 : 0 < M * (u - (L z).re) := mul_pos hM (lt_of_lt_of_le hδ hδz)
        linarith
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hM.le hsq
  · intro q hq
    have hre : M < (L q - a).re := by simp [a]; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm (L q - a))

private lemma exists_discPolytope_between {d : ℕ} (Ω : Opens (Fin d → ℂ))
    {z₀ : Fin d → ℂ} {K : Set (Fin d → ℂ)}
    (hKc : Convex ℝ K) (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ (Ω : Set (Fin d → ℂ))) :
    ∃ (m : ℕ) (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ)
      (c : Fin (d + m) → ℂ) (r : Fin (d + m) → ℝ),
      (∀ j, 0 < r j) ∧
      K ⊆ (discPolytope L c r : Set (Fin d → ℂ)) ∧
      closure (discPolytope L c r : Set (Fin d → ℂ)) ⊆ (Ω : Set (Fin d → ℂ)) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hKcomp.isBounded.subset_ball z₀
  set R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : K ⊆ ball z₀ R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  set C : Set (Fin d → ℂ) := closedBall z₀ (R + 1) \ (Ω : Set (Fin d → ℂ))
  have hCcomp : IsCompact C := (isCompact_closedBall z₀ (R + 1)).diff Ω.isOpen
  have hsep : ∀ p ∈ C, ∃ (L : (Fin d → ℂ) →L[ℂ] ℂ) (a : ℂ) (M : ℝ) (v : ℝ),
      0 < M ∧ (∀ z ∈ K, ‖L z - a‖ < M) ∧ v < (L p).re ∧
      (∀ q : Fin d → ℂ, v < (L q).re → M < ‖L q - a‖) :=
    fun p hp => disc_separate hKc hKcomp hKne (fun hpK => hp.2 (hKΩ hpK))
  choose Lp ap Mp vp hMp hKLp hvp hqLp using hsep
  let V : ∀ p : C, Set (Fin d → ℂ) := fun p => {q | vp p.1 p.2 < (Lp p.1 p.2 q).re}
  have hVopen : ∀ p : C, IsOpen (V p) := fun p =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (Lp p.1 p.2).continuous)
  have hCcov : C ⊆ ⋃ p : C, V p := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hvp p hp⟩
  obtain ⟨t, ht⟩ := hCcomp.elim_finite_subcover V hVopen hCcov
  let e : Fin t.card ≃ t := t.equivFin.symm
  let L : Fin t.card → (Fin d → ℂ) →L[ℂ] ℂ := fun j => Lp (e j).1.1 (e j).1.2
  let c : Fin (d + t.card) → ℂ := Fin.addCases z₀ (fun j => ap (e j).1.1 (e j).1.2)
  let r : Fin (d + t.card) → ℝ := Fin.addCases (fun _ => R + 1 / 2) (fun j => Mp (e j).1.1 (e j).1.2)
  have hrpos : ∀ k, 0 < r k := by
    intro k
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) k
    · simp only [r, Fin.addCases_left]; linarith
    · simp only [r, Fin.addCases_right]; exact hMp _ _
  refine ⟨t.card, L, c, r, hrpos, ?_, ?_⟩
  · intro z hz k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [embed, c, r, Fin.addCases_left]
      have hzball : dist z z₀ < R := mem_ball.mp (hKR hz)
      have hcoord : ‖z i - z₀ i‖ ≤ dist z z₀ := by
        rw [dist_eq_norm]
        exact norm_le_pi_norm (z - z₀) i
      linarith
    · simp only [embed, c, r, Fin.addCases_right, L]
      exact hKLp _ _ z hz
  · have hPsub : (discPolytope L c r : Set (Fin d → ℂ)) ⊆
        closedBall z₀ (R + 1 / 2) ∩ ⋂ j : Fin t.card, {q | ‖L j q - ap (e j).1.1 (e j).1.2‖ ≤ Mp (e j).1.1 (e j).1.2} := by
      intro z hz
      refine ⟨mem_closedBall.mpr ?_, Set.mem_iInter.mpr fun j => ?_⟩
      · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith)]
        intro i
        have hi := hz (Fin.castAdd t.card i)
        simp only [embed, c, r, Fin.addCases_left] at hi
        exact hi.le
      · have hj := hz (Fin.natAdd d j)
        simp only [embed, c, r, Fin.addCases_right, L] at hj
        exact hj.le
    have hcl_closed : IsClosed (closedBall z₀ (R + 1 / 2) ∩
        ⋂ j : Fin t.card, {q | ‖L j q - ap (e j).1.1 (e j).1.2‖ ≤ Mp (e j).1.1 (e j).1.2}) :=
      isClosed_closedBall.inter (isClosed_iInter fun j =>
        isClosed_le ((L j).continuous.sub continuous_const).norm continuous_const)
    refine (closure_minimal hPsub hcl_closed).trans ?_
    intro q ⟨hqball, hqL⟩
    by_contra hqΩ
    have hqC : q ∈ C := ⟨closedBall_subset_closedBall (by linarith) hqball, hqΩ⟩
    obtain ⟨p, hp_mem, hqVp⟩ := Set.mem_iUnion₂.mp (ht hqC)
    let j : Fin t.card := e.symm ⟨p, hp_mem⟩
    have hj_eq : e j = ⟨p, hp_mem⟩ := e.apply_symm_apply _
    have hle : ‖L j q - ap (e j).1.1 (e j).1.2‖ ≤ Mp (e j).1.1 (e j).1.2 := Set.mem_iInter.mp hqL j
    have hlt : Mp (e j).1.1 (e j).1.2 < ‖L j q - ap (e j).1.1 (e j).1.2‖ := by
      have hqVp' : vp (e j).1.1 (e j).1.2 < (Lp (e j).1.1 (e j).1.2 q).re := by
        simpa [hj_eq, V] using hqVp
      exact hqLp _ _ q hqVp'
    linarith

private lemma discPolytope_isCompact_closure {d m : ℕ}
    (L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ) (c : Fin (d + m) → ℂ) (r : Fin (d + m) → ℝ) :
    IsCompact (closure (discPolytope L c r : Set (Fin d → ℂ))) := by
  have hbd : Bornology.IsBounded (discPolytope L c r : Set (Fin d → ℂ)) := by
    let R : ℝ := ∑ i : Fin d, (‖c (Fin.castAdd m i)‖ + |r (Fin.castAdd m i)|) + 1
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi := hz (Fin.castAdd m i)
    simp only [embed, Fin.addCases_left] at hi
    have h1 : ‖z i‖ ≤ ‖z i - c (Fin.castAdd m i)‖ + ‖c (Fin.castAdd m i)‖ := by
      simpa [sub_add_cancel] using norm_add_le (z i - c (Fin.castAdd m i)) (c (Fin.castAdd m i))
    have h2 : ‖c (Fin.castAdd m i)‖ + |r (Fin.castAdd m i)| ≤
        ∑ k : Fin d, (‖c (Fin.castAdd m k)‖ + |r (Fin.castAdd m k)|) :=
      Finset.single_le_sum (f := fun k => ‖c (Fin.castAdd m k)‖ + |r (Fin.castAdd m k)|)
        (fun k _ => by positivity) (Finset.mem_univ i)
    have h3 : r (Fin.castAdd m i) ≤ |r (Fin.castAdd m i)| := le_abs_self _
    linarith
  exact isCompact_of_isClosed_isBounded isClosed_closure hbd.closure

private lemma compact_subset_K_set {d : ℕ} (Ω : Opens (Fin d → ℂ))
    {z₀ : Fin d → ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hball₀ : ball z₀ ε₀ ⊆ (Ω : Set (Fin d → ℂ)))
    {A : Set (Fin d → ℂ)} (hAcomp : IsCompact A) (hAΩ : A ⊆ (Ω : Set (Fin d → ℂ))) (n : ℕ) :
    ∃ N : ℕ, n ≤ N ∧ A ⊆ closedBall z₀ (N : ℝ) ∩ innerSet (Ω : Set (Fin d → ℂ)) (min ε₀ (1 / ((N : ℝ) + 1))) := by
  classical
  obtain ⟨R₁, hR₁⟩ := hAcomp.isBounded.subset_closedBall z₀
  have hloc : ∀ a ∈ A, ∃ δ : ℝ, 0 < δ ∧ ball a (2 * δ) ⊆ (Ω : Set (Fin d → ℂ)) := by
    intro a ha
    obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen a (hAΩ ha)
    exact ⟨ρ / 2, half_pos hρ, by simpa [mul_div_cancel₀] using hρΩ⟩
  choose δ hδpos hδΩ using hloc
  have hAcov : A ⊆ ⋃ a : A, ball a.1 (δ a.1 a.2) :=
    fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hδpos a ha)⟩
  obtain ⟨t, ht⟩ := hAcomp.elim_finite_subcover (fun a : A => ball a.1 (δ a.1 a.2))
    (fun _ => isOpen_ball) hAcov
  let δmin : ℝ := (t.image (fun a : A => δ a.1 a.2)).fold min ε₀ id
  have hδmin_pos : 0 < δmin := by
    have haux : ∀ (s : Finset ℝ), (∀ x ∈ s, 0 < x) → 0 < s.fold min ε₀ id := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hε₀
      | @insert x s hx ih =>
        rw [Finset.fold_insert hx]
        exact lt_min (hs x (Finset.mem_insert_self _ _))
          (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))
    exact haux _ (by intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hδpos a.1 a.2)
  have hδmin_le : ∀ a ∈ t, δmin ≤ δ a.1 a.2 := by
    intro a ha
    have haux : ∀ (s : Finset ℝ) (x : ℝ), x ∈ s → s.fold min ε₀ id ≤ x := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ h; simp at h
      | @insert y s hy ih =>
        intro x hx
        rw [Finset.fold_insert hy]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih x hx')
    exact haux _ _ (Finset.mem_image_of_mem _ ha)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt R₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δmin)
  let N := max n (max N₁ N₂)
  refine ⟨N, le_max_left _ _, fun a ha => ⟨?_, ?_⟩⟩
  · have hRN : R₁ ≤ (N : ℝ) := le_trans hN₁.le (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    exact closedBall_subset_closedBall hRN (hR₁ ha)
  · obtain ⟨b, hb_mem, hab⟩ := Set.mem_iUnion₂.mp (ht ha)
    intro w hw
    apply hδΩ b.1 b.2
    have hinv : 1 / ((N : ℝ) + 1) ≤ δmin := by
      have hN₂N : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
      have h1 : 1 / δmin < (N : ℝ) + 1 := by linarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr
        (by rw [mul_comm]; exact le_of_lt ((div_lt_iff₀ hδmin_pos).mp h1))
    have hεle : min ε₀ (1 / ((N : ℝ) + 1)) ≤ δ b.1 b.2 :=
      (min_le_right _ _).trans (hinv.trans (hδmin_le b hb_mem))
    have hw' : dist w a < δ b.1 b.2 := lt_of_lt_of_le (mem_ball.mp hw) hεle
    have hab' : dist a b.1 < δ b.1 b.2 := mem_ball.mp hab
    rw [mem_ball]
    calc dist w b.1 ≤ dist w a + dist a b.1 := dist_triangle w a b.1
      _ < δ b.1 b.2 + δ b.1 b.2 := add_lt_add hw' hab'
      _ = 2 * δ b.1 b.2 := by ring

private structure DPData (d : ℕ) (Ω : Opens (Fin d → ℂ)) where
  m : ℕ
  L : Fin m → (Fin d → ℂ) →L[ℂ] ℂ
  c : Fin (d + m) → ℂ
  r : Fin (d + m) → ℝ
  hr : ∀ j, 0 < r j
  hcl : closure (discPolytope L c r : Set (Fin d → ℂ)) ⊆ (Ω : Set (Fin d → ℂ))

theorem prove_H2 : OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d Ω ⟨z₀, hz₀⟩ hconv
  classical
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀
  have hstep : ∀ (n : ℕ) (A : Set (Fin d → ℂ)), IsCompact A → A ⊆ (Ω : Set (Fin d → ℂ)) →
      ∃ D : DPData d Ω,
        A ⊆ (discPolytope D.L D.c D.r : Set (Fin d → ℂ)) ∧
        closedBall z₀ (n : ℝ) ∩ innerSet (Ω : Set (Fin d → ℂ)) (min ε₀ (1 / ((n : ℝ) + 1))) ⊆
          (discPolytope D.L D.c D.r : Set (Fin d → ℂ)) := by
    intro n A hAcomp hAΩ
    obtain ⟨N, hNn, hAN⟩ := compact_subset_K_set Ω hε₀ hball₀ hAcomp hAΩ n
    let εN := min ε₀ (1 / ((N : ℝ) + 1))
    have hεN : 0 < εN := lt_min hε₀ (by positivity)
    let K := closedBall z₀ (N : ℝ) ∩ innerSet (Ω : Set (Fin d → ℂ)) εN
    have hKc : Convex ℝ K := (convex_closedBall z₀ (N : ℝ)).inter (convex_innerSet hconv εN)
    have hKcomp : IsCompact K := (isCompact_closedBall z₀ (N : ℝ)).inter_right (isClosed_innerSet (Ω : Set (Fin d → ℂ)) εN)
    have hKne : K.Nonempty := ⟨z₀, mem_closedBall_self (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)),
      fun w hw => hball₀ (ball_subset_ball (min_le_left _ _) hw)⟩
    have hKΩ : K ⊆ (Ω : Set (Fin d → ℂ)) := fun z hz => innerSet_subset hεN hz.2
    obtain ⟨m, L, c, r, hr, hKP, hcl⟩ := exists_discPolytope_between Ω (z₀ := z₀) hKc hKcomp hKne hKΩ
    refine ⟨⟨m, L, c, r, hr, hcl⟩, hAN.trans hKP, ?_⟩
    intro z ⟨hz1, hz2⟩
    apply hKP
    refine ⟨closedBall_subset_closedBall (Nat.cast_le (α := ℝ).mpr hNn) hz1, fun w hw => hz2 ?_⟩
    have hle : εN ≤ min ε₀ (1 / ((n : ℝ) + 1)) := by
      apply min_le_min_left
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hNn])
    exact ball_subset_ball hle hw
  have hrec : ∀ n : ℕ, ∃ D : DPData d Ω, True := by
    intro n
    obtain ⟨D, _, _⟩ := hstep n ∅ isCompact_empty (Set.empty_subset _)
    exact ⟨D, trivial⟩
  let next : ℕ → DPData d Ω → DPData d Ω := fun n D =>
    (hstep (n + 1) (closure (discPolytope D.L D.c D.r : Set (Fin d → ℂ)))
      (discPolytope_isCompact_closure D.L D.c D.r) D.hcl).choose
  let D₀ : DPData d Ω := (hstep 0 ∅ isCompact_empty (Set.empty_subset _)).choose
  let seq : ℕ → DPData d Ω := Nat.rec D₀ next
  refine ⟨fun n => (seq n).m, fun n => (seq n).L, fun n => (seq n).c, fun n => (seq n).r,
    fun n => (seq n).hr, ?_, ?_, ?_⟩
  · intro n
    exact (hstep (n + 1) (closure (discPolytope (seq n).L (seq n).c (seq n).r : Set (Fin d → ℂ)))
      (discPolytope_isCompact_closure (seq n).L (seq n).c (seq n).r) (seq n).hcl).choose_spec.1
  · intro n
    exact subset_closure.trans (seq n).hcl
  · refine Set.Subset.antisymm (Set.iUnion_subset fun n => subset_closure.trans (seq n).hcl) ?_
    intro z hzΩ
    obtain ⟨δ, hδpos, hδΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen z hzΩ
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (dist z z₀)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
    let n := max N₁ N₂
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    have hspec := (hstep (n + 1) (closure (discPolytope (seq n).L (seq n).c (seq n).r : Set (Fin d → ℂ)))
      (discPolytope_isCompact_closure (seq n).L (seq n).c (seq n).r) (seq n).hcl).choose_spec.2
    apply hspec
    refine ⟨mem_closedBall.mpr ?_, fun w hw => hδΩ ?_⟩
    · have : (N₁ : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) (Nat.le_succ _))
      linarith
    · have h1 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have h2 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ δ := by
        have hlt : 1 / δ < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)).mpr
          (by rw [mul_comm]; exact le_of_lt ((div_lt_iff₀ hδpos).mp hlt))
      exact ball_subset_ball ((min_le_right _ _).trans h2) hw

end OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H2


theorem OMA.solution : OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H2.prove_H2
