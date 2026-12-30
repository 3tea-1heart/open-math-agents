import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1
import Mathlib

/-!
# Packing via the lower tail of rich-line pencils

Parametrize nonvertical lines by slope and intercept. Starting with all lines,
keep a core E on at most r curves for which a positive proportion of lines
contain at least r core points. Each extension uses a single curve and a small
batch of fresh points. At level k + 1 the line cap forbids every such line.

The open estimate H1 concerns a fixed core and only levels 2 through k.
At level zero every slope works. At level one, all but at most k core points
are visible from each new point along nonvertical lines of multiplicity at most k.
There is no line cap on the union
of the candidate samples. Each is tested separately against the same core.
-/

-- Credit: @kumagi

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R3

open Green68 Finset

/-- Inverse problem for a single core. Only candidate curves carrying many
points with small pencils are counted. The threshold c may depend on both
densities. Each exceptional sample need only obey the cap together with E. -/
def H1 : Prop :=
  ∀ k d : ℕ, ∃ M : ℕ, ∀ η ρ : ℝ, 0 < η → 0 < ρ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ r ≤ k, 2 ≤ r → ∀ E : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k E →
        (∃ T : Finset (MvPolynomial (Fin 2) (ZMod p)), T.card ≤ r ∧
          (∀ F ∈ T, Irreducible F ∧ F.totalDegree ≤ d) ∧
          ∀ x ∈ E, ∃ F ∈ T, MvPolynomial.eval x F = 0) →
        ∀ L : Finset (ZMod p × ZMod p),
          (∀ l, l ∈ L ↔ r ≤ (E.filter (fun x => x 1 = l.1 * x 0 + l.2)).card) →
          η * (p : ℝ) ^ 2 ≤ L.card →
          ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
            (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G => ¬ Associated F G) →
            (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
              ∃ B : Finset (Fin 2 → ZMod p), Disjoint E B ∧ MeetsLinesInAtMost k (E ∪ B) ∧
                ρ * p ≤ (B.card : ℝ) ∧ ∀ x ∈ B, MvPolynomial.eval x F = 0 ∧
                  ((L.filter (fun l => x 1 = l.1 * x 0 + l.2)).card : ℝ) < c * p) →
            S.card ≤ M

/-- Each incidence with a fresh point promotes a line to the next level.
At most k incidences can promote the same line. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k r : ℕ) (E B : Finset (Fin 2 → ZMod p)),
    Disjoint E B → MeetsLinesInAtMost k (E ∪ B) →
    ∀ L U : Finset (ZMod p × ZMod p),
      (∀ l ∈ L, r ≤ (E.filter (fun x => x 1 = l.1 * x 0 + l.2)).card) →
      (∀ l, l ∈ U ↔ r + 1 ≤ ((E ∪ B).filter (fun x => x 1 = l.1 * x 0 + l.2)).card) →
      ∀ h : ℝ, (∀ x ∈ B, h ≤ ((L.filter (fun l => x 1 = l.1 * x 0 + l.2)).card : ℝ)) →
        (B.card : ℝ) * h ≤ U.card * (k : ℝ)

lemma line_cap {p k : ℕ} [Fact p.Prime] {A : Finset (Fin 2 → ZMod p)}
    (hA : MeetsLinesInAtMost k A) (m b : ZMod p) :
    (A.filter (fun x => x 1 = m * x 0 + b)).card ≤ k := by
  by_contra! hc
  obtain ⟨s, hs, hsize⟩ := exists_subset_card_eq hc
  apply hA s (hs.trans (filter_subset _ _)) hsize
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0, b], ![1, m], ?_⟩
  intro x hx
  have he := (mem_filter.mp (hs hx)).2
  refine ⟨x 0, ?_⟩
  funext i
  fin_cases i <;> simp [he, mul_comm]

lemma H2_holds : H2 := by
  classical
  intro p inst k r E B hd cap L U hL hU h hb
  let hit := fun (x : Fin 2 → ZMod p) (l : ZMod p × ZMod p) => x 1 = l.1 * x 0 + l.2
  have hbound (l : ZMod p × ZMod p) (hl : l ∈ L) :
      ((B.filter (fun x => hit x l)).card : ℝ) ≤ if l ∈ U then (k : ℝ) else 0 := by
    have he : ((E ∪ B).filter (fun x => hit x l)).card =
        (E.filter (fun x => hit x l)).card + (B.filter (fun x => hit x l)).card := by
      rw [filter_union, card_union_of_disjoint (Disjoint.mono
        (filter_subset _ _) (filter_subset _ _) hd)]
    have ha : r ≤ (E.filter (fun x => hit x l)).card := hL l hl
    split_ifs with hu
    · have hh : ((E ∪ B).filter (fun x => hit x l)).card ≤ k := line_cap cap _ _
      exact_mod_cast (show (B.filter (fun x => hit x l)).card ≤ k by omega)
    · have hh : ¬ r + 1 ≤ ((E ∪ B).filter (fun x => hit x l)).card := mt (hU l).mpr hu
      exact_mod_cast (show (B.filter (fun x => hit x l)).card ≤ 0 by omega)
  calc (B.card : ℝ) * h = ∑ _x ∈ B, h := by simp
    _ ≤ ∑ x ∈ B, ((L.filter (hit x)).card : ℝ) := sum_le_sum hb
    _ = ∑ l ∈ L, ((B.filter (fun x => hit x l)).card : ℝ) := by
      simp only [← sum_boole]
      rw [sum_comm]
    _ ≤ ∑ l ∈ L, if l ∈ U then (k : ℝ) else 0 := sum_le_sum hbound
    _ ≤ U.card * (k : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (show L.filter (· ∈ U) ⊆ U from fun _ hl => (mem_filter.mp hl).2))) (by positivity)

lemma inherit_cap {p k : ℕ} [Fact p.Prime] {A B : Finset (Fin 2 → ZMod p)}
    (hA : MeetsLinesInAtMost k A) (hB : B ⊆ A) : MeetsLinesInAtMost k B :=
  fun s hs => hA s (hs.trans hB)

/-- Reserve m new points of either type, ignoring the part already in the core. -/
lemma fresh {α : Type} [DecidableEq α] (E D : Finset α) (m : ℕ)
    (h : E.card + 2 * m ≤ D.card) (P : α → Prop) :
    (∃ B ⊆ D, Disjoint E B ∧ B.card = m ∧ ∀ x ∈ B, P x) ∨
    (∃ B ⊆ D, Disjoint E B ∧ B.card = m ∧ ∀ x ∈ B, ¬ P x) := by
  classical
  have hrem : D.card ≤ (D \ E).card + E.card := card_le_card_sdiff_add_card
  have he := card_filter_add_card_filter_not (s := D \ E) P
  by_cases hc : m ≤ ((D \ E).filter P).card
  · obtain ⟨B, hb, hm⟩ := exists_subset_card_eq hc
    have hs : B ⊆ D \ E := hb.trans (filter_subset _ _)
    exact Or.inl ⟨B, hs.trans sdiff_subset, Disjoint.mono_right hs disjoint_sdiff,
      hm, fun _ hx => (mem_filter.mp (hb hx)).2⟩
  · have hl : m ≤ ((D \ E).filter (fun x => ¬ P x)).card := by omega
    obtain ⟨B, hb, hm⟩ := exists_subset_card_eq hl
    have hs : B ⊆ D \ E := hb.trans (filter_subset _ _)
    exact Or.inr ⟨B, hs.trans sdiff_subset, Disjoint.mono_right hs disjoint_sdiff,
      hm, fun _ hx => (mem_filter.mp (hb hx)).2⟩

/-- One integer batch size works at every stage, including the final extension. -/
lemma quota (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      ∃ m : ℕ, ρ * p ≤ (m : ℝ) ∧ ((k + 2 : ℕ) : ℝ) * m ≤ δ * p := by
  let ρ := δ / (2 * ((k : ℝ) + 2))
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ)
  refine ⟨ρ, hr, N, ?_⟩
  intro p hp
  have h1 : 1 ≤ ρ * p := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hN.le.trans (Nat.cast_le.mpr hp))
  refine ⟨⌈ρ * p⌉₊, Nat.le_ceil _, ?_⟩
  have hu : (⌈ρ * p⌉₊ : ℝ) ≤ 2 * (ρ * p) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ρ * p by positivity)]
  push_cast
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k : ℝ) + 2)).trans ?_
  have he : ρ * (2 * ((k : ℝ) + 2)) = δ := div_mul_cancel₀ _ (by positivity)
  rw [← he]
  exact le_of_eq (by ring)

lemma vertical_cap {p k : ℕ} [Fact p.Prime] {A : Finset (Fin 2 → ZMod p)}
    (hA : MeetsLinesInAtMost k A) (a : ZMod p) :
    (A.filter (fun x => x 0 = a)).card ≤ k := by
  by_contra! hc
  obtain ⟨s, hs, hsize⟩ := exists_subset_card_eq hc
  apply hA s (hs.trans (filter_subset _ _)) hsize
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![a, 0], ![0, 1], ?_⟩
  intro x hx
  have he := (mem_filter.mp (hs hx)).2
  refine ⟨x 1, ?_⟩
  funext i
  fin_cases i <;> simp [he]

/-- For levels zero and one no inverse theorem is needed. All slopes work at
level zero. At level one, discard the vertical fibre and charge each remaining
point to the line joining it to x. -/
lemma first_levels {p k r : ℕ} [Fact p.Prime] {E : Finset (Fin 2 → ZMod p)}
    {L : Finset (ZMod p × ZMod p)} (he : MeetsLinesInAtMost k E)
    (hL : ∀ l, l ∈ L ↔ r ≤ (E.filter (fun y => y 1 = l.1 * y 0 + l.2)).card)
    (hr : r < 2) {ρ c : ℝ} (hsize : r = 1 → ρ * p ≤ (E.card : ℝ))
    (hbig : 2 * (k : ℝ) ≤ ρ * p) (hc : c ≤ 1) (hc' : c ≤ ρ / (2 * ((k : ℝ) + 1)))
    (x : Fin 2 → ZMod p) :
    c * p ≤ ((L.filter (fun l => x 1 = l.1 * x 0 + l.2)).card : ℝ) := by
  classical
  let D := L.filter (fun l => x 1 = l.1 * x 0 + l.2)
  change c * p ≤ (D.card : ℝ)
  by_cases hzero : r = 0
  · let g : ZMod p → ZMod p × ZMod p := fun m => (m, x 1 - m * x 0)
    have sub : univ.image g ⊆ D := by
      intro l hl
      obtain ⟨m, _, rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨(hL _).mpr (by simp [hzero]), by simp [g]⟩
    have hinj : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    have h := card_le_card sub
    rw [card_image_of_injective _ hinj, card_univ, ZMod.card] at h
    exact (mul_le_of_le_one_left (by positivity) hc).trans (Nat.cast_le.mpr h)
  have h1 : r = 1 := by omega
  let V := E.filter (fun y => y 0 = x 0)
  let B := fun l : ZMod p × ZMod p => E.filter (fun y => y 1 = l.1 * y 0 + l.2)
  have sub : E ⊆ V ∪ D.biUnion B := by
    intro y hy
    by_cases hv : y 0 = x 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hv⟩)
    let m := (y 1 - x 1) / (y 0 - x 0)
    let l := (m, x 1 - m * x 0)
    have hyline : y ∈ B l := by
      refine mem_filter.mpr ⟨hy, ?_⟩
      change y 1 = m * y 0 + (x 1 - m * x 0)
      have hs : m * (y 0 - x 0) = y 1 - x 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hv)
      linear_combination -hs
    have hmem : l ∈ L := (hL l).mpr (h1.le.trans (card_pos.mpr ⟨y, hyline⟩ : 0 < (B l).card))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨l, mem_filter.mpr ⟨hmem, by simp [l]⟩, hyline⟩)
  have hE : E.card ≤ k + D.card * k := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (vertical_cap he _) (card_biUnion_le.trans ?_)))
    simpa using (sum_le_sum (s := D) (f := fun l => (B l).card) (g := fun _ => k)
      (fun l _ => line_cap he l.1 l.2))
  have hreal : (E.card : ℝ) ≤ k + (D.card : ℝ) * k := by exact_mod_cast hE
  have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hc')
    (Nat.cast_nonneg (α := ℝ) p)
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 * (k + 1 : ℝ))
  linarith [hsize h1, Nat.cast_nonneg (α := ℝ) D.card]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1.H2 := by
  classical
  intro inverse flags k d
  obtain ⟨M, pack⟩ := inverse k d
  refine ⟨M, ?_⟩
  intro δ hδ
  obtain ⟨ρ, hρ, N₀, hquota⟩ := quota k δ hδ
  -- The densities and thresholds are chosen before the field and all samples.
  have grow (r : ℕ) (hr : r ≤ k + 1) :
      ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
        ∀ m : ℕ, ρ * p ≤ (m : ℝ) → ((k + 2 : ℕ) : ℝ) * m ≤ δ * p →
        ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
        ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
          (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G => ¬ Associated F G) →
          (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
            ∃ D ⊆ A, δ * p ≤ (D.card : ℝ) ∧ ∀ x ∈ D, MvPolynomial.eval x F = 0) →
          M < S.card →
          ∃ E ⊆ A, E.card = r * m ∧
            (∃ T : Finset (MvPolynomial (Fin 2) (ZMod p)), T.card ≤ r ∧
              (∀ F ∈ T, Irreducible F ∧ F.totalDegree ≤ d) ∧
              ∀ x ∈ E, ∃ F ∈ T, MvPolynomial.eval x F = 0) ∧
            ∃ L : Finset (ZMod p × ZMod p),
              (∀ l, l ∈ L ↔ r ≤ (E.filter (fun x => x 1 = l.1 * x 0 + l.2)).card) ∧
              η * (p : ℝ) ^ 2 ≤ L.card := by
    induction r with
    | zero =>
      refine ⟨1, one_pos, 0, ?_⟩
      intro p inst _ m _ _ A _ S _ _ _
      refine ⟨∅, empty_subset _, by simp, ⟨∅, by simp, by simp, by simp⟩,
        univ, by simp, ?_⟩
      simp [ZMod.card, pow_two]
    | succ r ih =>
      have hrk : r ≤ k := by omega
      obtain ⟨η, hη, N, hprev⟩ := ih (by omega)
      obtain ⟨c₀, hc₀, P, hpack⟩ := pack η ρ hη hρ
      let c := min c₀ (min 1 (ρ / (2 * ((k : ℝ) + 1))))
      have hc : 0 < c := by unfold c; positivity
      obtain ⟨Q, hQ⟩ := exists_nat_gt (2 * (k : ℝ) / ρ)
      refine ⟨ρ * c / ((k : ℝ) + 1), by positivity, max N (max P Q), ?_⟩
      intro p inst hp m hm hmq A cap S hpair hS hM
      obtain ⟨E, hEA, he, hcover, L, hL, hsize⟩ :=
        hprev p (le_trans (le_max_left _ _) hp) m hm hmq A cap S hpair hS hM
      have hpP : P ≤ p := by omega
      have hbigp : 2 * (k : ℝ) ≤ ρ * p := by
        rw [mul_comm ρ]
        exact (div_le_iff₀ hρ).mp (hQ.le.trans (Nat.cast_le.mpr (show Q ≤ p by omega)))
      let high := fun x : Fin 2 → ZMod p =>
        c * p ≤ ((L.filter (fun l => x 1 = l.1 * x 0 + l.2)).card : ℝ)
      -- If no curve supplies m high-incidence points, every curve has m low ones.
      have step : ∃ F ∈ S, ∃ B ⊆ A, Disjoint E B ∧ B.card = m ∧
          ∀ x ∈ B, MvPolynomial.eval x F = 0 ∧ high x := by
        by_contra hnone
        have bad (F) (hF : F ∈ S) :
            ∃ B : Finset (Fin 2 → ZMod p), Disjoint E B ∧ MeetsLinesInAtMost k (E ∪ B) ∧
              ρ * p ≤ (B.card : ℝ) ∧ ∀ x ∈ B, MvPolynomial.eval x F = 0 ∧ ¬ high x := by
          obtain ⟨_, _, D, hDA, hbig, hz⟩ := hS F hF
          have hD : (k + 2) * m ≤ D.card := by exact_mod_cast hmq.trans hbig
          have hroom : E.card + 2 * m ≤ D.card := by
            have ht := Nat.mul_le_mul_right m hrk
            rw [Nat.add_mul] at hD
            omega
          rcases fresh E D m hroom high with ⟨B, hB, hd, hb, hgood⟩ | ⟨B, hB, hd, hb, hbad⟩
          · exact False.elim (hnone ⟨F, hF, B, hB.trans hDA, hd, hb,
              fun x hx => ⟨hz x (hB hx), hgood x hx⟩⟩)
          · exact ⟨B, hd, inherit_cap cap (union_subset hEA (hB.trans hDA)),
              by rwa [hb], fun x hx => ⟨hz x (hB hx), hbad x hx⟩⟩
        by_cases hr2 : 2 ≤ r
        · apply hM.not_ge
          apply hpack p hpP r hrk hr2 E (inherit_cap cap hEA) hcover L hL hsize S hpair
          intro F hF
          obtain ⟨B, hd, hcap, hcard, hlow⟩ := bad F hF
          refine ⟨(hS F hF).1, (hS F hF).2.1, B, hd, hcap, hcard, ?_⟩
          intro x hx
          exact ⟨(hlow x hx).1, (lt_of_not_ge (hlow x hx).2).trans_le
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩
        · obtain ⟨F, hF⟩ := card_pos.mp (show 0 < S.card by omega)
          obtain ⟨B, _, _, hcard, hlow⟩ := bad F hF
          have hp0 : 0 < p := inst.out.pos
          obtain ⟨x, hx⟩ := card_pos.mp (show 0 < B.card by
            exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ * p) hcard))
          apply (hlow x hx).2
          apply first_levels (inherit_cap cap hEA) hL (by omega) _ hbigp
            ((min_le_right _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_right _ _))
          intro hr1
          simpa [he, hr1] using hm
      obtain ⟨F, hF, B, hBA, hd, hb, hgood⟩ := step
      obtain ⟨T, ht, hdeg, hcov⟩ := hcover
      have hsub := union_subset hEA hBA
      refine ⟨E ∪ B, hsub, ?_, ⟨insert F T, (card_insert_le _ _).trans
        (Nat.succ_le_succ ht), ?_, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd, he, hb, Nat.succ_mul]
      · intro G hg
        rcases mem_insert.mp hg with rfl | hg
        · exact ⟨(hS _ hF).1, (hS _ hF).2.1⟩
        · exact hdeg _ hg
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨G, hG, hz⟩ := hcov x hx
          exact ⟨G, mem_insert_of_mem hG, hz⟩
        · exact ⟨F, mem_insert_self _ _, (hgood x hx).1⟩
      · -- Promote the line density from η to ρ c / (k + 1).
        let U := (univ : Finset (ZMod p × ZMod p)).filter
          (fun l => r + 1 ≤ ((E ∪ B).filter (fun x => x 1 = l.1 * x 0 + l.2)).card)
        have hu : ∀ l, l ∈ U ↔
            r + 1 ≤ ((E ∪ B).filter (fun x => x 1 = l.1 * x 0 + l.2)).card := by
          simp [U]
        refine ⟨U, hu, ?_⟩
        have hflag := flags p k r E B hd (inherit_cap cap hsub) L U
          (fun l hl => (hL l).mp hl) hu (c * p) (fun x hx => (hgood x hx).2)
        rw [hb] at hflag
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc ρ * c * (p : ℝ) ^ 2 = ρ * p * (c * p) := by ring
          _ ≤ m * (c * (p : ℝ)) := mul_le_mul_of_nonneg_right hm (by positivity)
          _ ≤ U.card * (k : ℝ) := hflag
          _ ≤ U.card * ((k : ℝ) + 1) := by gcongr; linarith
  obtain ⟨η, hη, N, hdense⟩ := grow (k + 1) le_rfl
  refine ⟨max N₀ N, ?_⟩
  intro p inst hp A cap S hpair hS
  by_contra! hM
  obtain ⟨m, hm, hmq⟩ := hquota p (le_trans (le_max_left _ _) hp)
  obtain ⟨E, hEA, _, _, L, hL, hlarge⟩ :=
    hdense p (le_trans (le_max_right _ _) hp) m hm hmq A cap S hpair hS hM
  have hp0 : 0 < p := inst.out.pos
  have hpos : (0 : ℝ) < L.card := lt_of_lt_of_le (by positivity) hlarge
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by exact_mod_cast hpos)
  exact (Nat.not_succ_le_self k) (((hL l).mp hl).trans (line_cap (inherit_cap cap hEA) _ _))

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R3
