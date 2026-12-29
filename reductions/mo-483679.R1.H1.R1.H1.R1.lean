import OMAReductions.R_mo_483679_R1_H1_R1
import Mathlib

/-!
# Existence and continuation of the Ricci flow

The letters P, N and R have the same meaning as in the parent step. J means joint continuity of
all spatial derivatives of all smooth pullbacks. In H1-H3 we ask explicitly for J and joint
smoothness of every smooth pullback, not only those normal at some time. H4 uses the original F.

The sources below refer to P. Topping, Lectures on the Ricci flow, LMS Lecture Note Series 325
(2006), https://warwick.ac.uk/fac/sci/maths/people/staff/peter_topping/rfnotes/topping_rf_mar06.pdf.

* H1: Short-time existence, Theorem 5.2.1, with a translated time origin. The parabolic input
  for the DeTurck trick can be found in H. Huang, arXiv:1506.05030, Theorem 1.1.
* H2: Spatial limit under a curvature bound on a terminal interval, Lemma 5.3.2 and the proof
  of Theorem 5.3.1, equations (5.3.3)-(5.3.4). Only convergence in space is needed here.
* H3: Smooth gluing along a common spatial limit, as in the proof of Theorem 5.3.1 before
  (5.3.3). In regular coordinates the time derivative is a smooth function of spatial jets
  of order two. Continuity of all spatial jets therefore gives matching time derivatives of
  every order by induction.
* H4: A weak doubling-time estimate, Theorem 3.2.11 and Remark 3.2.12, starting at an interior
  time. Normal second derivatives and curvature are linearly equivalent up to dimensional
  constants, so the growth factor is left unspecified.

The union of a maximal compatible family gives a maximal solution without any uniqueness theorem.
If the curvature bound holds at times approaching a finite endpoint, H4 gives a uniform bound
near that endpoint. H2 supplies a terminal metric, H1 restarts there and H3 glues the pieces.
-/

open Bundle (ContMDiffRiemannianMetric)
open Manifold Set Filter Topology
open scoped ContDiff Laplacian

namespace OMA.R_mo_483679_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let J (G : ℝ → X) (I : Set ℝ) := ∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
      ∀ m : ℕ, ContinuousOn (fun z : ℝ × E ↦ iteratedFDeriv ℝ m (P (G z.1) φ) z.2) (I ×ˢ univ)
    let F (G : ℝ → X) (I : Set ℝ) := J G I ∧
      (∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
        ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ)) ∧
      ∀ t ∈ I, ∀ φ, N (G t) φ →
        HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ (a : ℝ) (g : X), ∃ b > a, ∃ G : ℝ → X, G a = g ∧ F G (Ico a b)

def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let R (m : ℕ) (a : X) (K : ℝ) := ∀ φ, N a φ → ‖iteratedFDeriv ℝ m (P a φ) 0‖ ≤ K
    let J (G : ℝ → X) (I : Set ℝ) := ∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
      ∀ m : ℕ, ContinuousOn (fun z : ℝ × E ↦ iteratedFDeriv ℝ m (P (G z.1) φ) z.2) (I ×ˢ univ)
    let F (G : ℝ → X) (I : Set ℝ) := J G I ∧
      (∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
        ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ)) ∧
      ∀ t ∈ I, ∀ φ, N (G t) φ →
        HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ (G : ℝ → X) (T a K : ℝ), 0 ≤ a → a < T → F G (Ico 0 T) →
      (∀ t ∈ Ioo a T, R 2 (G t) K) →
      ∃ H : ℝ → X, EqOn H G (Ico 0 T) ∧ J H (Icc 0 T)

def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let J (G : ℝ → X) (I : Set ℝ) := ∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
      ∀ m : ℕ, ContinuousOn (fun z : ℝ × E ↦ iteratedFDeriv ℝ m (P (G z.1) φ) z.2) (I ×ˢ univ)
    let F (G : ℝ → X) (I : Set ℝ) := J G I ∧
      (∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
        ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ)) ∧
      ∀ t ∈ I, ∀ φ, N (G t) φ →
        HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ (G : ℝ → X) (T U : ℝ), 0 < T → T < U →
      F G (Ico 0 T) → F G (Ico T U) → J G (Icc 0 T) → F G (Ico 0 U)

def H4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    let X := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    let P (a : X) (φ : E → M) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
      let d : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ u
      (show E →L[ℝ] E →L[ℝ] ℝ from a.inner (φ u)).bilinearComp d d
    let N (a : X) (φ : E → M) := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      ∀ᶠ u in 𝓝 0, ∀ v, P a φ u u v = inner ℝ u v
    let R (m : ℕ) (a : X) (K : ℝ) := ∀ φ, N a φ → ‖iteratedFDeriv ℝ m (P a φ) 0‖ ≤ K
    let F (G : ℝ → X) (I : Set ℝ) := ∀ t ∈ I, ∀ φ, N (G t) φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ) ∧
      HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
    ∀ K : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ (G : ℝ → X) (T c : ℝ), c ∈ Ioo 0 T →
      T - c < δ → F G (Ico 0 T) → R 2 (G c) K → ∀ t ∈ Ioo c T, R 2 (G t) L

theorem maximal_path {X : Type} (g : X) (F : (ℝ → X) → Set ℝ → Prop)
    (h0 : ∃ b > 0, ∃ G : ℝ → X, G 0 = g ∧ F G (Ico 0 b))
    (hF : ∀ (G : ℝ → X) (I : Set ℝ), I ⊆ Ici 0 →
      (∀ t ∈ I, ∃ b > t, ∃ H : ℝ → X, F H (Ico 0 b) ∧ EqOn G H (Ico 0 b)) → F G I) :
    ∃ G : ℝ → X, G 0 = g ∧ (F G (Ici 0) ∨
      ∃ T > 0, F G (Ico 0 T) ∧ ∀ U > T, ∀ H, EqOn H G (Ico 0 T) → ¬ F H (Ico 0 U)) := by
  classical
  let S := {s : Set (ℝ × (ℝ → X)) |
    (∀ p ∈ s, 0 < p.1 ∧ p.2 0 = g ∧ F p.2 (Ico 0 p.1)) ∧
    ∀ p ∈ s, ∀ q ∈ s, EqOn p.2 q.2 (Ico 0 p.1 ∩ Ico 0 q.1)}
  obtain ⟨b, hb, B, hB, hFB⟩ := h0
  have hS : {(b, B)} ∈ S := by
    constructor
    · rintro _ (rfl : _ = _)
      exact ⟨hb, hB, hFB⟩
    · rintro _ (rfl : _ = _) _ (rfl : _ = _)
      exact fun _ _ ↦ rfl
  obtain ⟨s, hbs, ⟨hs, hag⟩, hmax⟩ := zorn_subset_nonempty S (by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hu ↦ subset_sUnion_of_mem hu⟩
    · rintro p ⟨u, hu, hp⟩
      exact (hc hu).1 p hp
    · rintro p ⟨u, hu, hp⟩ q ⟨v, hv, hq⟩
      rcases hchain.total hu hv with huv | hvu
      · exact (hc hv).2 p (huv hp) q hq
      · exact (hc hu).2 p hp q (hvu hq)) _ hS
  have hg (t : ℝ) : ∃ x : X, ∀ p ∈ s, t ∈ Ico 0 p.1 → x = p.2 t := by
    by_cases h : ∃ p ∈ s, t ∈ Ico 0 p.1
    · obtain ⟨q, hq, ht⟩ := h
      exact ⟨q.2 t, fun p hp ht' ↦ hag q hq p hp ⟨ht, ht'⟩⟩
    · exact ⟨g, fun p hp ht ↦ False.elim (h ⟨p, hp, ht⟩)⟩
  choose G hG using hg
  have hb' : (b, B) ∈ s := hbs (mem_singleton _)
  refine ⟨G, (hG 0 (b, B) hb' ⟨le_rfl, hb⟩).trans hB, ?_⟩
  let D := Prod.fst '' s
  have hne : b ∈ D := ⟨(b, B), hb', rfl⟩
  have cover (t : ℝ) (ht : ∃ u ∈ D, t < u) :
      ∃ u > t, ∃ H : ℝ → X, F H (Ico 0 u) ∧ EqOn G H (Ico 0 u) := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hu⟩ := ht
    exact ⟨p.1, hu, p.2, (hs p hp).2.2, fun _ hx ↦ hG _ p hp hx⟩
  by_cases h : BddAbove D
  · right
    have hup (p) (hp : p ∈ s) : p.1 ≤ sSup D := le_csSup h ⟨p, hp, rfl⟩
    have hT : 0 < sSup D := hb.trans_le (le_csSup h hne)
    refine ⟨sSup D, hT, hF _ _ (fun t ht ↦ ht.1)
      (fun t ht ↦ cover t (exists_lt_of_lt_csSup ⟨b, hne⟩ ht.2)), ?_⟩
    intro U hU H he hf
    have heq (p) (hp : p ∈ s) : EqOn H p.2 (Ico 0 p.1) := by
      intro t ht
      exact (he (Ico_subset_Ico_right (hup p hp) ht)).trans (hG t p hp ht)
    have hi : insert (U, H) s ∈ S := by
      constructor
      · rintro p (rfl | hp)
        · exact ⟨hT.trans hU, (he ⟨le_rfl, hT⟩).trans ((hG 0 (b, B) hb' ⟨le_rfl, hb⟩).trans hB), hf⟩
        · exact hs p hp
      · rintro p (rfl | hp) q (rfl | hq)
        · exact fun _ _ ↦ rfl
        · exact (heq q hq).mono inter_subset_right
        · exact (heq p hp).symm.mono inter_subset_left
        · exact hag p hp q hq
    exact hU.not_ge (hup (U, H) (hmax hi (subset_insert _ _) (mem_insert _ _)))
  · left
    exact hF _ _ Subset.rfl fun t _ ↦ cover t (not_bddAbove_iff.mp h t)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_483679_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 E _ _ _ M _ _ _ _ _ _ X P N R F₀ g
  let J (G : ℝ → X) (I : Set ℝ) := ∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
    ∀ m : ℕ, ContinuousOn (fun z : ℝ × E ↦ iteratedFDeriv ℝ m (P (G z.1) φ) z.2) (I ×ˢ univ)
  let F (G : ℝ → X) (I : Set ℝ) := J G I ∧
    (∀ φ : E → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ P (G z.1) φ z.2) (I ×ˢ univ)) ∧
    ∀ t ∈ I, ∀ φ, N (G t) φ →
      HasDerivWithinAt (fun s ↦ P (G s) φ 0) ((3 : ℝ) • Δ (P (G t) φ) 0) I t
  have weak (G : ℝ → X) (I : Set ℝ) (hf : F G I) : F₀ G I :=
    fun t ht φ hn ↦ ⟨hf.2.1 φ hn.1, hf.2.2 t ht φ hn⟩
  have sameJ (G H : ℝ → X) (I : Set ℝ) (hf : J G I) (he : EqOn H G I) : J H I := by
    intro φ hφ m
    exact (hf φ hφ m).congr fun z hz ↦ congrArg
      (fun a ↦ iteratedFDeriv ℝ m (P a φ) z.2) (he hz.1)
  have same (G H : ℝ → X) (I : Set ℝ) (hf : F G I) (he : EqOn H G I) : F H I := by
    refine ⟨sameJ G H I hf.1 he, ?_, ?_⟩
    · intro φ hφ
      exact (hf.2.1 φ hφ).congr fun z hz ↦ congrArg (fun a ↦ P a φ z.2) (he hz.1)
    · intro t ht φ hn
      rw [he ht] at hn ⊢
      exact (hf.2.2 t ht φ hn).congr (fun s hs ↦ congrArg (fun a ↦ P a φ 0) (he hs))
        (congrArg (fun a ↦ P a φ 0) (he ht))
  have localF (G : ℝ → X) (I : Set ℝ) (hi : I ⊆ Ici 0)
      (hc : ∀ t ∈ I, ∃ b > t, ∃ H : ℝ → X, F H (Ico 0 b) ∧ EqOn G H (Ico 0 b)) :
      F G I := by
    have prod (z : ℝ × E) (hz : z ∈ I ×ˢ (univ : Set E)) :
        ∃ b, F G (Ico 0 b) ∧ z ∈ Ico 0 b ×ˢ (univ : Set E) ∧
          Ico 0 b ×ˢ univ ∈ 𝓝[I ×ˢ univ] z := by
      obtain ⟨b, hb, H, hh, he⟩ := hc z.1 hz.1
      refine ⟨b, same H G _ hh he, ⟨⟨hi hz.1, hb⟩, hz.2⟩, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (continuousAt_fst (p := z) (Iio_mem_nhds hb))]
        with y hy hy'
      exact ⟨⟨hi hy.1, hy'⟩, hy.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ m z hz
      obtain ⟨b, hf, hm, hn⟩ := prod z hz
      exact (hf.1 φ hφ m z hm).mono_of_mem_nhdsWithin hn
    · intro φ hφ z hz
      obtain ⟨b, hf, hm, hn⟩ := prod z hz
      exact (hf.2.1 φ hφ z hm).mono_of_mem_nhdsWithin hn
    · intro t ht φ hn
      obtain ⟨b, hb, H, hh, he⟩ := hc t ht
      refine ⟨((same H G _ hh he).2.2 t ⟨hi ht, hb⟩ φ hn).isLittleOTVS.mono
        (Filter.prod_mono (show 𝓝[I] t ≤ 𝓝[Ico 0 b] t from
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)) le_rfl)⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)]
        with s hs hs'
      exact ⟨hi hs, hs'⟩
  obtain ⟨G, hg, hG | ⟨T, hT, hG, hm⟩⟩ := maximal_path g F (h1 E M 0 g) localF
  · exact ⟨G, Ici 0, hg, weak _ _ hG, Or.inl rfl⟩
  refine ⟨G, Ico 0 T, hg, weak _ _ hG, Or.inr ⟨T, hT, rfl, ?_⟩⟩
  intro K
  obtain ⟨δ, hd, L, hL⟩ := h4 E M K
  refine ⟨max 0 (T - δ), max_lt hT (sub_lt_self T hd), ?_⟩
  intro c hc hcK
  have hcp := (le_max_left _ _).trans_lt hc.1
  have hcd : T - c < δ := sub_lt_comm.mp ((le_max_right _ _).trans_lt hc.1)
  obtain ⟨B, hB, hJ⟩ := h2 E M G T c L hcp.le hc.2 hG
    (hL G T c ⟨hcp, hc.2⟩ hcd (weak _ _ hG) hcK)
  obtain ⟨U, hU, D, hD, hF⟩ := h1 E M T (B T)
  let H (t : ℝ) := if t < T then B t else D t
  have he : EqOn H G (Ico 0 T) := fun t ht ↦ (if_pos ht.2).trans (hB ht)
  have he' : EqOn H D (Ico T U) := fun _ ht ↦ if_neg (not_lt.mpr ht.1)
  apply hm U hU H he
  refine h3 E M H T U hT hU (same G H _ hG he) (same D H _ hF he') (sameJ B H _ hJ ?_)
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h
  · exact (if_neg (lt_irrefl _)).trans hD
  · exact if_pos h
end OMA.R_mo_483679_R1_H1_R1_H1_R1
