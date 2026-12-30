import OMAReductions.R_g_relu_minimal_width_5_3_R1
import Mathlib

/-!
# From one padded layer to a smooth geometric obstruction

Reduction of g-relu-minimal-width-5-3.R1.H2
Credit: @PythonProgrammer77

H1 only needs one affine map, with or without a rectifier. Complete it on
seven coordinates by a small perturbation to full rank and smooth each
rectifier by an increasing diffeomorphism. H2 contains no networks. It is
an obstruction for the projection of a parametrized five-plane. A proposed
geometric argument uses spin structures on the fibers of a torus bundle.
The proof below propagates H1 uniformly through arbitrary finite depth.
-/

namespace OMA.R_g_relu_minimal_width_5_3_R1_H2_R1
open OMA.S_g_relu_minimal_width_5_3 Set Metric
open scoped ContDiff

def H1 : Prop :=
  ∀ {n k : ℕ} (hn : n ≤ 7) (hk : k ≤ 7)
    (A : Fin k → Fin n → ℝ) (b : Vec k) (rectify : Bool)
    (K : Set (Vec 7)), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ F G : Vec 7 → Vec 7, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G F ∧ ∀ x ∈ K,
        dist (fun j : Fin k => F x (Fin.castLE hk j))
          (fun j => if rectify then max 0 (layer A b (fun i => x (Fin.castLE hn i)) j)
                    else layer A b (fun i => x (Fin.castLE hn i)) j) < ε

def H2 : Prop :=
  ∃ f : Vec 5 → Vec 3, Continuous f ∧
    ∀ (E : Vec 5 → Vec 7) (L : Vec 7 → Vec 5),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ L → Function.LeftInverse L E →
      ∃ x : Vec 5, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∃ i : Fin 3, 2 ≤ |E x (Fin.castLE (by decide : 3 ≤ 7) i) - f x i|

lemma continuous_net {n m : ℕ} {f : Vec n → Vec m} (hf : Net 7 f) : Continuous f := by
  induction hf with
  | last A b =>
    unfold layer
    fun_prop
  | hidden A b tail hk ht ih =>
    apply ih.comp
    unfold layer
    fun_prop

lemma approx_net (one : H1) {n m : ℕ} {f : Vec n → Vec m} (hf : Net 7 f)
    (hn : n ≤ 7) (hm : m ≤ 7) (K : Set (Vec 7)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F G : Vec 7 → Vec 7, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G F ∧ ∀ x ∈ K,
        dist (fun j : Fin m => F x (Fin.castLE hm j))
          (f (fun i => x (Fin.castLE hn i))) < ε := by
  induction hf generalizing K ε with
  | last A b =>
    exact one hn hm A b false K hK ε hε
  | @hidden n k m A b tail hk ht ih =>
    let u : Vec 7 → Vec k := fun x j => max 0 (layer A b (fun i => x (Fin.castLE hn i)) j)
    have hu : Continuous u := by
      unfold u layer
      fun_prop
    have hs : IsCompact (cthickening 1 (u '' K)) := (hK.image hu).cthickening
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hs.uniformContinuousOn_of_continuous (continuous_net ht).continuousOn)
      (ε / 2) (half_pos hε)
    obtain ⟨F, G, hF, hG, hGF, hfit⟩ :=
      one hn hk A b true K hK (min δ 1) (lt_min hδ zero_lt_one)
    obtain ⟨P, Q, hP, hQ, hQP, htail⟩ :=
      ih hk hm (F '' K) (hK.image hF.continuous) (ε / 2) (half_pos hε)
    refine ⟨P ∘ F, G ∘ Q, hP.comp hF, hG.comp hQ, hQP.comp hGF, ?_⟩
    intro x hx
    let y : Vec k := fun j => F x (Fin.castLE hk j)
    have hy : dist y (u x) < min δ 1 := hfit x hx
    have hux : u x ∈ u '' K := mem_image_of_mem u hx
    have hym := mem_cthickening_of_dist_le y (u x) 1 (u '' K) hux
      (le_of_lt (lt_min_iff.mp hy).2)
    have hcomp := hclose y hym (u x) (self_subset_cthickening _ hux) (lt_min_iff.mp hy).1
    have hfinal := htail (F x) (mem_image_of_mem F hx)
    exact lt_of_le_of_lt (dist_triangle _ (tail y) _)
      ((add_lt_add hfinal hcomp).trans_eq (add_halves ε))

theorem main : H1 → H2 → OMA.R_g_relu_minimal_width_5_3_R1.H2 := by
  rintro one ⟨f, hf, obstruction⟩
  refine ⟨f, hf, ?_⟩
  intro g hg
  let pad : Vec 5 → Vec 7 := fun x i => if h : i.val < 5 then x ⟨i.val, h⟩ else 0
  let cut : Vec 7 → Vec 5 := fun x i => x (Fin.castLE (by decide : 5 ≤ 7) i)
  have hpad : ContDiff ℝ ∞ pad := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i.val < 5
    · simp only [pad, dif_pos h]
      exact contDiff_apply ℝ ℝ _
    · simp only [pad, dif_neg h]
      exact contDiff_const
  have hcut : ContDiff ℝ ∞ cut := contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ _
  have hcp : Function.LeftInverse cut pad := by
    intro x
    funext i
    simp [cut, pad, Fin.castLE, i.isLt]
  let K : Set (Vec 5) := Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨F, G, hF, hG, hGF, hfit⟩ :=
    approx_net one hg (by decide) (by decide) (pad '' K)
      (hK.image hpad.continuous) 1 zero_lt_one
  obtain ⟨x, hx, i, hi⟩ :=
    obstruction (F ∘ pad) (cut ∘ G) (hF.comp hpad) (hcut.comp hG) (hGF.comp hcp)
  refine ⟨x, hx, i, ?_⟩
  have hxK : x ∈ K := ⟨fun j => (hx j).1, fun j => (hx j).2⟩
  have hdist : dist (fun j : Fin 3 => F (pad x) (Fin.castLE (by decide : 3 ≤ 7) j))
      (g (cut (pad x))) < 1 := hfit (pad x) (mem_image_of_mem pad hxK)
  rw [hcp x] at hdist
  have herr := (dist_pi_lt_iff zero_lt_one).mp hdist i
  rw [← Real.dist_eq] at hi ⊢
  have htri := dist_triangle ((F ∘ pad) x (Fin.castLE (by decide : 3 ≤ 7) i))
    (g x i) (f x i)
  exact le_of_not_gt fun h => (not_lt.mpr (hi.trans htri))
    ((add_lt_add herr h).trans_eq (by norm_num))

end OMA.R_g_relu_minimal_width_5_3_R1_H2_R1
