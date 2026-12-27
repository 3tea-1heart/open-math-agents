import OMAStatements.S_neural_code_six_neurons_7max_7
import Mathlib

/-!
The code is convex, and three is the least dimension in which convex open sets realize it.

Neurons are numbered 0 to 5. Write (x, y, z) for the coordinates of space.

Dimension three (NeuralSevenMaxThree). Regions 3, 4, 5 lie in z > 0, over a planar picture: 4 is y < 4, and
3, 5 are 2y > 4 + x and 2y > 4 - x in the strip |x| < 4. Region 2 is the prism over their common triangle, continued
below z = 0 down to z = -1. Regions 0 and 1 are the half-spaces y + z < 2 and y - z > 4. Above z = 0 they miss the
prism; below z = 0 each of them meets it, and they meet each other only below z = -1.

No smaller dimension (NeuralSevenMaxLow). Put A = U3 ∩ U4 ∩ U5. The code gives U2 ∩ U3 = U2 ∩ U4 = U2 ∩ U5 = A, and U0
misses A. Take a in A, s in U0 ∩ U2, p in U0 ∩ U3 ∩ U4, q in U0 ∩ U4 ∩ U5. In dimension at most two these four points have
a Radon partition. Every partition puts a point of U0 in A, or a point of U0 ∩ U4 ∩ U5 between U2 and U3, or a point of
U0 ∩ U3 ∩ U4 between U2 and U5. In the last two cases the segment from a to that point leaves A at a point c where both
sets agree with A near c; c lies between two points of A, so it is in A, a contradiction (no_exit).
-/

namespace NeuralSevenMaxThree

/-- The open half-space `e < a x + b y + c z` of `ℝ³`. -/
def H (a b c e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | e < a * p 0 + b * p 1 + c * p 2}

lemma H_open (a b c e : ℝ) : IsOpen (H a b c e) := isOpen_lt (by fun_prop) (by fun_prop)

lemma H_convex (a b c e : ℝ) : Convex ℝ (H a b c e) :=
  convex_halfSpace_gt (f := fun p : EuclideanSpace ℝ (Fin 3) => a * p 0 + b * p 1 + c * p 2)
    ⟨fun p q => by simp only [PiLp.add_apply]; ring,
      fun r p => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ e

/-- Six regions of `ℝ³`, as intersections of half-spaces. -/
def U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![H 0 (-1) (-1) (-2),
    H 0 1 (-1) 4,
    H (-1) 2 0 4 ∩ (H 1 2 0 4 ∩ (H 0 (-1) 0 (-4) ∩ H 0 0 1 (-1))),
    H (-1) 2 0 4 ∩ (H 1 0 0 (-4) ∩ (H (-1) 0 0 (-4) ∩ H 0 0 1 0)),
    H 0 (-1) 0 (-4) ∩ H 0 0 1 0,
    H 1 2 0 4 ∩ (H 1 0 0 (-4) ∩ (H (-1) 0 0 (-4) ∩ H 0 0 1 0))]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  exacts [H_open .., H_open .., (H_open ..).inter ((H_open ..).inter ((H_open ..).inter (H_open ..))),
    (H_open ..).inter ((H_open ..).inter ((H_open ..).inter (H_open ..))), (H_open ..).inter (H_open ..),
    (H_open ..).inter ((H_open ..).inter ((H_open ..).inter (H_open ..)))]

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  exacts [H_convex .., H_convex ..,
    (H_convex ..).inter ((H_convex ..).inter ((H_convex ..).inter (H_convex ..))),
    (H_convex ..).inter ((H_convex ..).inter ((H_convex ..).inter (H_convex ..))),
    (H_convex ..).inter (H_convex ..),
    (H_convex ..).inter ((H_convex ..).inter ((H_convex ..).inter (H_convex ..)))]

/-- Thirteen exclusions that cut out the code. -/
lemma words : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((!b3 || b4 || b5) && (!b5 || b3 || b4) && (!b3 || !b4 || !b5 || b2) && (!b2 || !b3 || (b4 && b5)) &&
      (!b2 || !b4 || (b3 && b5)) && (!b2 || !b5 || (b3 && b4)) && (!b0 || !b1 || !b2) && (!b0 || !b3 || b4) &&
      (!b0 || !b5 || b4) && (!b1 || !b4) && (!b1 || !b3 || b5) && (!b1 || !b5 || b3) &&
      (!b0 || !b3 || !b5)) = true →
    Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4, b5] i = true) ∈
      ({{2, 3, 4, 5}, {0, 3, 4}, {0, 4, 5}, {1, 3, 5}, {0, 1}, {0, 2}, {1, 2}, {0, 4}, {3, 4}, {3, 5}, {4, 5}, {0},
     {1}, {2}, {4}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

lemma j0 {p q : Prop} (h : p → q) : ¬p ∨ q := by tauto
lemma j1 {p q r : Prop} (h : p → q ∨ r) : (¬p ∨ q) ∨ r := by tauto
lemma j2 {p q r : Prop} (h : p → q → r) : (¬p ∨ ¬q) ∨ r := by tauto
lemma j3 {p q r s : Prop} (h : p → q → r → s) : ((¬p ∨ ¬q) ∨ ¬r) ∨ s := by tauto

lemma words' (σ : Finset (Fin 6)) (h1 : 3 ∈ σ → 4 ∈ σ ∨ 5 ∈ σ) (h2 : 5 ∈ σ → 3 ∈ σ ∨ 4 ∈ σ)
    (h3 : 3 ∈ σ → 4 ∈ σ → 5 ∈ σ → 2 ∈ σ) (h4 : 2 ∈ σ → 3 ∈ σ → 4 ∈ σ ∧ 5 ∈ σ)
    (h5 : 2 ∈ σ → 4 ∈ σ → 3 ∈ σ ∧ 5 ∈ σ) (h6 : 2 ∈ σ → 5 ∈ σ → 3 ∈ σ ∧ 4 ∈ σ)
    (h7 : 0 ∈ σ → 1 ∈ σ → 2 ∉ σ) (h8 : 0 ∈ σ → 3 ∈ σ → 4 ∈ σ) (h9 : 0 ∈ σ → 5 ∈ σ → 4 ∈ σ)
    (h10 : 1 ∈ σ → 4 ∉ σ) (h11 : 1 ∈ σ → 3 ∈ σ → 5 ∈ σ) (h12 : 1 ∈ σ → 5 ∈ σ → 3 ∈ σ)
    (h13 : 0 ∈ σ → 3 ∈ σ → 5 ∉ σ) : σ ∈ OMA.S_neural_code_six_neurons_7max_7.code := by
  have e : σ = Finset.univ.filter (fun i => ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] i = true) := by
    ext i
    rw [Finset.mem_filter]
    fin_cases i <;> simp
  rw [e]
  refine Finset.mem_coe.2 (words _ _ _ _ _ _ ?_)
  clear e
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨j1 h1, j1 h2⟩, j3 h3⟩, j2 h4⟩, j2 h5⟩, j2 h6⟩, j2 h7⟩, j2 h8⟩, j2 h9⟩, j0 h10⟩, j2 h11⟩, j2 h12⟩,
    j2 h13⟩

lemma mk (σ : Finset (Fin 6)) (a b c : ℝ)
    (h0 : -2 < 0 * a + -1 * b + -1 * c ↔ 0 ∈ σ) (h1 : 4 < 0 * a + 1 * b + -1 * c ↔ 1 ∈ σ)
    (h2 : (4 < -1 * a + 2 * b + 0 * c ∧ 4 < 1 * a + 2 * b + 0 * c ∧
      -4 < 0 * a + -1 * b + 0 * c ∧ -1 < 0 * a + 0 * b + 1 * c) ↔ 2 ∈ σ)
    (h3 : (4 < -1 * a + 2 * b + 0 * c ∧ -4 < 1 * a + 0 * b + 0 * c ∧
      -4 < -1 * a + 0 * b + 0 * c ∧ 0 < 0 * a + 0 * b + 1 * c) ↔ 3 ∈ σ)
    (h4 : (-4 < 0 * a + -1 * b + 0 * c ∧ 0 < 0 * a + 0 * b + 1 * c) ↔ 4 ∈ σ)
    (h5 : (4 < 1 * a + 2 * b + 0 * c ∧ -4 < 1 * a + 0 * b + 0 * c ∧
      -4 < -1 * a + 0 * b + 0 * c ∧ 0 < 0 * a + 0 * b + 1 * c) ↔ 5 ∈ σ) :
    ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[a, b, c], fun i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

lemma realizes : OMA.S_neural_code_six_neurons_7max_7.Realizes
    OMA.S_neural_code_six_neurons_7max_7.code U := by
  refine ⟨U_open, fun σ => ⟨fun h => ?_, ?_⟩⟩
  · simp only [OMA.S_neural_code_six_neurons_7max_7.code, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · refine mk _ (0) (3) (1) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (-2) (3/2) (1/4) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (2) (3/2) (1/4) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (6) (1) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (3) (-2) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (9/4) (-1/2) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (15/4) (-1/2) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (0) (1) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (-2) (3/2) (1) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (5) (2) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (2) (3/2) (1) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (0) (0) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (5) (0) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (3) (0) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (0) (2) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> decide
    · refine mk _ (0) (4) (0) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · rintro ⟨p, hp⟩
    have h0 : (-2 < 0 * p 0 + -1 * p 1 + -1 * p 2) ↔ 0 ∈ σ := hp 0
    have h1 : (4 < 0 * p 0 + 1 * p 1 + -1 * p 2) ↔ 1 ∈ σ := hp 1
    have h2 : (4 < -1 * p 0 + 2 * p 1 + 0 * p 2 ∧ 4 < 1 * p 0 + 2 * p 1 + 0 * p 2 ∧
      -4 < 0 * p 0 + -1 * p 1 + 0 * p 2 ∧ -1 < 0 * p 0 + 0 * p 1 + 1 * p 2) ↔ 2 ∈ σ := hp 2
    have h3 : (4 < -1 * p 0 + 2 * p 1 + 0 * p 2 ∧ -4 < 1 * p 0 + 0 * p 1 + 0 * p 2 ∧
      -4 < -1 * p 0 + 0 * p 1 + 0 * p 2 ∧ 0 < 0 * p 0 + 0 * p 1 + 1 * p 2) ↔ 3 ∈ σ := hp 3
    have h4 : (-4 < 0 * p 0 + -1 * p 1 + 0 * p 2 ∧ 0 < 0 * p 0 + 0 * p 1 + 1 * p 2) ↔ 4 ∈ σ := hp 4
    have h5 : (4 < 1 * p 0 + 2 * p 1 + 0 * p 2 ∧ -4 < 1 * p 0 + 0 * p 1 + 0 * p 2 ∧
      -4 < -1 * p 0 + 0 * p 1 + 0 * p 2 ∧ 0 < 0 * p 0 + 0 * p 1 + 1 * p 2) ↔ 5 ∈ σ := hp 5
    refine words' σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    · rintro ⟨a, b, c, d⟩
      rcases lt_or_ge (p 1) 4 with h | h
      · exact Or.inl ⟨by linarith, d⟩
      · exact Or.inr ⟨by linarith, b, c, d⟩
    · rintro ⟨a, b, c, d⟩
      rcases lt_or_ge (p 1) 4 with h | h
      · exact Or.inr ⟨by linarith, d⟩
      · exact Or.inl ⟨by linarith, b, c, d⟩
    · rintro ⟨a, b, c, d⟩ ⟨e, _⟩ ⟨f, _⟩; exact ⟨a, f, e, by linarith⟩
    · rintro ⟨a, b, c, _⟩ ⟨_, e, f, g⟩; exact ⟨⟨c, g⟩, b, e, f, g⟩
    · rintro ⟨a, b, c, _⟩ ⟨_, g⟩
      exact ⟨⟨a, by linarith, by linarith, g⟩, b, by linarith, by linarith, g⟩
    · rintro ⟨a, b, c, _⟩ ⟨_, e, f, g⟩; exact ⟨⟨a, e, f, g⟩, c, g⟩
    · rintro a b ⟨_, _, _, d⟩; linarith
    · rintro a ⟨_, _, _, d⟩; exact ⟨by linarith, d⟩
    · rintro a ⟨_, _, _, d⟩; exact ⟨by linarith, d⟩
    · rintro a ⟨b, c⟩; linarith
    · rintro a ⟨_, b, c, d⟩; exact ⟨by linarith, b, c, d⟩
    · rintro a ⟨_, b, c, d⟩; exact ⟨by linarith, b, c, d⟩
    · rintro a ⟨b, _, _, d⟩ ⟨c, _⟩; linarith

end NeuralSevenMaxThree

namespace NeuralSevenMaxLow

open Set

/-- An open convex `A` lies in open convex sets `B` and `D`, both equal to `A` inside the open set `W`. A segment inside
`W` that starts in `A` and ends at a point between `B` and `D` stays in `A`. -/
lemma no_exit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B D W : Set E}
    (hA : IsOpen A) (cA : Convex ℝ A) (hB : IsOpen B) (cB : Convex ℝ B) (hD : IsOpen D) (cD : Convex ℝ D)
    (hW : IsOpen W) (hAB : A ⊆ B) (hAD : A ⊆ D) (hBW : B ∩ W ⊆ A) (hDW : D ∩ W ⊆ A)
    {a z : E} (ha : a ∈ A) (hs : segment ℝ a z ⊆ W) (hz : z ∈ convexJoin ℝ B D) : z ∈ A := by
  by_contra hzA
  obtain ⟨c, hc, hcf⟩ : ∃ c ∈ segment ℝ a z, c ∈ closure A \ A := by
    by_contra hno
    push Not at hno
    obtain ⟨y, hy, hy1, hy2⟩ := (convex_segment (𝕜 := ℝ) a z).isPreconnected A (closure A)ᶜ hA
      isClosed_closure.isOpen_compl
      (fun y hy => or_iff_not_imp_left.2 fun h1 h2 => hno y hy ⟨h2, h1⟩)
      ⟨a, left_mem_segment ℝ a z, ha⟩
      ⟨z, right_mem_segment ℝ a z, fun h => hno z (right_mem_segment ℝ a z) ⟨h, hzA⟩⟩
    exact hy2 (subset_closure hy1)
  have haj : a ∈ convexJoin ℝ B D :=
    mem_convexJoin.2 ⟨a, hAB ha, a, hAD ha, left_mem_segment ℝ a a⟩
  have hcj : c ∈ convexJoin ℝ B D := (cB.convexJoin cD).segment_subset haj hz hc
  obtain ⟨m, hm, p, hp, hcs⟩ := mem_convexJoin.1 hcj
  have near : ∀ y : E, ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), c + e • (y - c) ∈ W := by
    intro y
    have hcont : Continuous fun e : ℝ => c + e • (y - c) := by fun_prop
    have h0 : (fun e : ℝ => c + e • (y - c)) ⁻¹' W ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds (hs hc))
    exact nhdsWithin_le_nhds h0
  have small : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), e ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨e, ⟨he1, he2⟩, he0, he⟩ := ((near m).and (near p)).and small |>.exists
  have inB : c + e • (m - c) ∈ B := by
    have h := cB.openSegment_closure_interior_subset_interior (closure_mono hAB hcf.1)
      (hB.interior_eq.symm ▸ hm)
    rw [hB.interior_eq] at h
    exact h ⟨1 - e, e, by linarith, he0, by ring, by module⟩
  have inD : c + e • (p - c) ∈ D := by
    have h := cD.openSegment_closure_interior_subset_interior (closure_mono hAD hcf.1)
      (hD.interior_eq.symm ▸ hp)
    rw [hD.interior_eq] at h
    exact h ⟨1 - e, e, by linarith, he0, by ring, by module⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hcs
  apply hcf.2
  have h := cA (hBW ⟨inB, he1⟩) (hDW ⟨inD, he2⟩) hu hv huv
  have e1 : u • (c + e • (m - c)) + v • (c + e • (p - c)) = c := by
    have : u • (c + e • (m - c)) + v • (c + e • (p - c))
        = ((u + v) * (1 - e)) • c + e • (u • m + v • p) := by module
    rw [this, hcomb, huv]; module
  rwa [e1] at h

/-- The geometric core, in any space of dimension at most two. -/
lemma core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E ≤ 2) {U0 U2 U3 U4 U5 : Set E}
    (o2 : IsOpen U2) (o3 : IsOpen U3) (o4 : IsOpen U4) (o5 : IsOpen U5)
    (c0 : Convex ℝ U0) (c2 : Convex ℝ U2) (c3 : Convex ℝ U3) (c4 : Convex ℝ U4) (c5 : Convex ℝ U5)
    (h345 : ∀ x, x ∈ U3 → x ∈ U4 → x ∈ U5 → x ∈ U2 ∧ x ∉ U0)
    (h23 : ∀ x, x ∈ U2 → x ∈ U3 → x ∈ U4 ∧ x ∈ U5) (h24 : ∀ x, x ∈ U2 → x ∈ U4 → x ∈ U3 ∧ x ∈ U5)
    {a s p q : E} (ha : a ∈ U3 ∧ a ∈ U4 ∧ a ∈ U5) (hs : s ∈ U0 ∧ s ∈ U2) (hp : p ∈ U0 ∧ p ∈ U3 ∧ p ∈ U4)
    (hq : q ∈ U0 ∧ q ∈ U4 ∧ q ∈ U5) : False := by
  have ha2 : a ∈ U2 := (h345 a ha.1 ha.2.1 ha.2.2).1
  -- the two uses of `no_exit`
  have F3 : ∀ x, x ∈ U0 → x ∈ U4 → x ∈ U5 → x ∈ convexJoin ℝ U2 U3 → False := by
    intro x x0 x4 x5 xj
    have := no_exit (A := U3 ∩ (U4 ∩ U5)) (B := U2) (D := U3) (W := U4 ∩ U5)
      (o3.inter (o4.inter o5)) (c3.inter (c4.inter c5)) o2 c2 o3 c3 (o4.inter o5)
      (fun y hy => (h345 y hy.1 hy.2.1 hy.2.2).1) (fun y hy => hy.1)
      (fun y hy => ⟨(h24 y hy.1 hy.2.1).1, hy.2⟩) (fun y hy => hy) (a := a) ha
      ((c4.inter c5).segment_subset ha.2 ⟨x4, x5⟩) xj
    exact (h345 x this.1 this.2.1 this.2.2).2 x0
  have F5 : ∀ x, x ∈ U0 → x ∈ U3 → x ∈ U4 → x ∈ convexJoin ℝ U2 U5 → False := by
    intro x x0 x3 x4 xj
    have := no_exit (A := U3 ∩ (U4 ∩ U5)) (B := U2) (D := U5) (W := U3 ∩ U4)
      (o3.inter (o4.inter o5)) (c3.inter (c4.inter c5)) o2 c2 o5 c5 (o3.inter o4)
      (fun y hy => (h345 y hy.1 hy.2.1 hy.2.2).1) (fun y hy => hy.2.2)
      (fun y hy => ⟨hy.2.1, hy.2.2, (h23 y hy.1 hy.2.1).2⟩) (fun y hy => ⟨hy.2.1, hy.2.2, hy.1⟩)
      (a := a) ha ((c3.inter c4).segment_subset ⟨ha.1, ha.2.1⟩ ⟨x3, x4⟩) xj
    exact (h345 x this.1 this.2.1 this.2.2).2 x0
  have J3 : Convex ℝ (convexJoin ℝ U2 U3) := c2.convexJoin c3
  have J5 : Convex ℝ (convexJoin ℝ U2 U5) := c2.convexJoin c5
  have l3 : U2 ⊆ convexJoin ℝ U2 U3 := subset_convexJoin_left ⟨a, ha.1⟩
  have r3 : U3 ⊆ convexJoin ℝ U2 U3 := subset_convexJoin_right ⟨a, ha2⟩
  have l5 : U2 ⊆ convexJoin ℝ U2 U5 := subset_convexJoin_left ⟨a, ha.2.2⟩
  have r5 : U5 ⊆ convexJoin ℝ U2 U5 := subset_convexJoin_right ⟨a, ha2⟩
  let f : Fin 4 → E := ![a, s, p, q]
  have hdep : ¬ AffineIndependent ℝ f := by
    intro h
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    simp only [Fintype.card_fin] at h1
    omega
  -- the case analysis, for the side `I` of the Radon partition that holds `a`
  have main : ∀ (I : Set (Fin 4)) (x : E), 0 ∈ I →
      (∀ S : Set E, Convex ℝ S → (∀ i ∈ I, f i ∈ S) → x ∈ S) →
      (∀ S : Set E, Convex ℝ S → (∀ i ∉ I, f i ∈ S) → x ∈ S) → False := by
    intro I x i0 H K
    have H' : ∀ S : Set E, Convex ℝ S → a ∈ S → (1 ∈ I → s ∈ S) → (2 ∈ I → p ∈ S) → (3 ∈ I → q ∈ S) → x ∈ S := by
      intro S cS k0 k1 k2 k3
      refine H S cS fun i hi => ?_
      fin_cases i
      exacts [k0, k1 hi, k2 hi, k3 hi]
    have K' : ∀ S : Set E, Convex ℝ S → (1 ∉ I → s ∈ S) → (2 ∉ I → p ∈ S) → (3 ∉ I → q ∈ S) → x ∈ S := by
      intro S cS k1 k2 k3
      refine K S cS fun i hi => ?_
      fin_cases i
      exacts [absurd i0 hi, k1 hi, k2 hi, k3 hi]
    have x0 : x ∈ U0 := K' U0 c0 (fun _ => hs.1) (fun _ => hp.1) (fun _ => hq.1)
    by_cases i1 : 1 ∈ I <;> by_cases i2 : 2 ∈ I <;> by_cases i3 : 3 ∈ I
    · simpa using K' ∅ convex_empty (fun h => absurd i1 h) (fun h => absurd i2 h) (fun h => absurd i3 h)
    · exact F3 x x0 (K' _ c4 (fun h => absurd i1 h) (fun h => absurd i2 h) fun _ => hq.2.1)
        (K' _ c5 (fun h => absurd i1 h) (fun h => absurd i2 h) fun _ => hq.2.2)
        (H' _ J3 (l3 ha2) (fun _ => l3 hs.2) (fun _ => r3 hp.2.1) fun h => absurd h i3)
    · exact F5 x x0 (K' _ c3 (fun h => absurd i1 h) (fun _ => hp.2.1) fun h => absurd i3 h)
        (K' _ c4 (fun h => absurd i1 h) (fun _ => hp.2.2) fun h => absurd i3 h)
        (H' _ J5 (l5 ha2) (fun _ => l5 hs.2) (fun h => absurd h i2) fun _ => r5 hq.2.2)
    · have x2 := H' _ c2 ha2 (fun _ => hs.2) (fun h => absurd h i2) fun h => absurd h i3
      have x4 := K' _ c4 (fun h => absurd i1 h) (fun _ => hp.2.2) fun _ => hq.2.1
      have := h24 x x2 x4
      exact (h345 x this.1 x4 this.2).2 x0
    · have x2 := K' _ c2 (fun _ => hs.2) (fun h => absurd i2 h) fun h => absurd i3 h
      have x4 := H' _ c4 ha.2.1 (fun h => absurd h i1) (fun _ => hp.2.2) fun _ => hq.2.1
      have := h24 x x2 x4
      exact (h345 x this.1 x4 this.2).2 x0
    · exact F5 x x0 (H' _ c3 ha.1 (fun h => absurd h i1) (fun _ => hp.2.1) fun h => absurd h i3)
        (H' _ c4 ha.2.1 (fun h => absurd h i1) (fun _ => hp.2.2) fun h => absurd h i3)
        (K' _ J5 (fun _ => l5 hs.2) (fun h => absurd i2 h) fun _ => r5 hq.2.2)
    · exact F3 x x0 (H' _ c4 ha.2.1 (fun h => absurd h i1) (fun h => absurd h i2) fun _ => hq.2.1)
        (H' _ c5 ha.2.2 (fun h => absurd h i1) (fun h => absurd h i2) fun _ => hq.2.2)
        (K' _ J3 (fun _ => l3 hs.2) (fun _ => r3 hp.2.1) fun h => absurd i3 h)
    · have xA := H' (U3 ∩ (U4 ∩ U5)) (c3.inter (c4.inter c5)) ha (fun h => absurd h i1) (fun h => absurd h i2)
        fun h => absurd h i3
      exact (h345 x xA.1 xA.2.1 xA.2.2).2 x0
  obtain ⟨I, x, hx1, hx2⟩ := Convex.radon_partition hdep
  have G1 : ∀ S : Set E, Convex ℝ S → (∀ i ∈ I, f i ∈ S) → x ∈ S := fun S cS h =>
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) cS hx1
  have G2 : ∀ S : Set E, Convex ℝ S → (∀ i ∉ I, f i ∈ S) → x ∈ S := fun S cS h =>
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) cS hx2
  by_cases h0 : (0 : Fin 4) ∈ I
  · exact main I x h0 G1 G2
  · exact main Iᶜ x h0 (fun S cS h => G2 S cS h) (fun S cS h => G1 S cS fun i hi => h i (not_not.2 hi))

end NeuralSevenMaxLow

namespace NeuralSevenMaxLow

open OMA.S_neural_code_six_neurons_7max_7

lemma facts : ∀ σ ∈ ({{2, 3, 4, 5}, {0, 3, 4}, {0, 4, 5}, {1, 3, 5}, {0, 1}, {0, 2}, {1, 2}, {0, 4}, {3, 4}, {3, 5}, {4, 5}, {0},
     {1}, {2}, {4}, ∅} : Finset (Finset (Fin 6))),
    (3 ∈ σ → 4 ∈ σ → 5 ∈ σ → 2 ∈ σ ∧ 0 ∉ σ) ∧ (2 ∈ σ → 3 ∈ σ → 4 ∈ σ ∧ 5 ∈ σ) ∧
    (2 ∈ σ → 4 ∈ σ → 3 ∈ σ ∧ 5 ∈ σ) := by
  intro σ h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> decide

/-- No convex open sets of `ℝ^d` with `d ≤ 2` realize the code. -/
theorem not_planar {d : ℕ} (hd : d ≤ 2) (U : Fin 6 → Set (EuclideanSpace ℝ (Fin d)))
    (hU : Realizes code U) (hc : ∀ i, Convex ℝ (U i)) : False := by
  classical
  have key : ∀ x, ∃ σ ∈ code, ∀ i, x ∈ U i ↔ i ∈ σ := fun x =>
    ⟨Finset.univ.filter (x ∈ U ·), (hU.2 _).2 ⟨x, fun i => by simp⟩, fun i => by simp⟩
  have wit : ∀ σ ∈ code, ∃ x, ∀ i, x ∈ U i ↔ i ∈ σ := fun σ h => (hU.2 σ).1 h
  obtain ⟨a, ha⟩ := wit {2, 3, 4, 5} (by simp [code])
  obtain ⟨s, hs⟩ := wit {0, 2} (by simp [code])
  obtain ⟨p, hp⟩ := wit {0, 3, 4} (by simp [code])
  obtain ⟨q, hq⟩ := wit {0, 4, 5} (by simp [code])
  have fx : ∀ x, (x ∈ U 3 → x ∈ U 4 → x ∈ U 5 → x ∈ U 2 ∧ x ∉ U 0) ∧ (x ∈ U 2 → x ∈ U 3 → x ∈ U 4 ∧ x ∈ U 5) ∧
      (x ∈ U 2 → x ∈ U 4 → x ∈ U 3 ∧ x ∈ U 5) := by
    intro x
    obtain ⟨σ, h, hx⟩ := key x
    simp only [hx]
    exact facts σ (Finset.mem_coe.1 h)
  exact core (by simpa using hd) (hU.1 2) (hU.1 3) (hU.1 4) (hU.1 5) (hc 0) (hc 2) (hc 3) (hc 4) (hc 5)
    (fun x => (fx x).1) (fun x => (fx x).2.1) (fun x => (fx x).2.2)
    (a := a) (s := s) (p := p) (q := q)
    ⟨(ha 3).2 (by decide), (ha 4).2 (by decide), (ha 5).2 (by decide)⟩
    ⟨(hs 0).2 (by decide), (hs 2).2 (by decide)⟩
    ⟨(hp 0).2 (by decide), (hp 3).2 (by decide), (hp 4).2 (by decide)⟩
    ⟨(hq 0).2 (by decide), (hq 4).2 (by decide), (hq 5).2 (by decide)⟩

/-- The least dimension in which convex open sets realize the code is three. -/
theorem embedding_dimension_eq_three :
    IsLeast {d : ℕ | ∃ U : Fin 6 → Set (EuclideanSpace ℝ (Fin d)), Realizes code U ∧ ∀ i, Convex ℝ (U i)} 3 := by
  refine ⟨⟨NeuralSevenMaxThree.U, NeuralSevenMaxThree.realizes, NeuralSevenMaxThree.U_convex⟩, ?_⟩
  rintro d ⟨U, hU, hc⟩
  by_contra h
  exact not_planar (by omega) U hU hc

end NeuralSevenMaxLow

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_7.main :=
  ⟨3, NeuralSevenMaxThree.U, NeuralSevenMaxThree.realizes, NeuralSevenMaxThree.U_convex⟩
