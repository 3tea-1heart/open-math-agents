import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1_H2_R1
import Mathlib

-- Step opg-chords-of-longest-cycles.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction opg-chords-of-longest-cycles.R2.H2.R1.H2.R1
-- Credit: @bdolan02 (non-cubic single-attachment generalization via `outside_path`)
-- Statement credit: @LAPRAI; reduction R2/R2.H2.R1 credit: @dogaozden, @LAPRAI;
-- reduction R2.H2.R1.H2.R1 credit: @para1lel (PR #251710).
-- Adapted from the merged Thomassen cubic proof pipeline:
--   * `reductions/opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.lean` (bridge-lifting assembly)
--   * `proofs/opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H1.lean` (Credit: @longvvy,
--     independent transversal via Combinatorial Nullstellensatz)
--   * `proofs/opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H2.lean` (Credit: @zepedroc,
--     spanning-cycle path-rotation parity lemma)
-- Mathematical sources: C. Thomassen, *Chords of Longest Cycles in Cubic Graphs*, JCTB 71 (1997),
-- 211-214; H. Fleischner & M. Stiebitz (1992); R. Aharoni, R. Holzman, D. Howard & P. Sprüssel
-- (2007), Theorem 5.1; Li & Liu (arXiv:2406.07942, Lemmas 2.2, 2.4, 2.5).

namespace OMA.P_opg_chords_single_attach

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

/-- A partition of the vertices of a cycle into classes of size at least three has an
independent transversal. The class function is only used on the cycle's support. -/
def TransversalProp : Prop :=
  ∀ (V ι : Type) [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V)
    (u : V) (c : G.Walk u u) (cls : V → ι), c.IsCycle →
    (∀ x ∈ c.support, 3 ≤ (c.support.toFinset.filter fun y => cls y = cls x).card) →
    ∃ A : Finset V, (∀ a ∈ A, a ∈ c.support) ∧
      (∀ x ∈ c.support, ∃! a, a ∈ A ∧ cls a = cls x) ∧
      (∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)

/-- The spanning-cycle path-rotation lemma. If every edge of the graph is on the cycle
or touches the independent set, and every vertex outside that set adjacent to it has odd
degree, then a prescribed cycle edge starting in the set lies on a second spanning cycle. -/
def ParityProp : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (c : G.Walk a a), c.IsCycle → ∀ B : Finset V, a ∈ B →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) →
    (∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) →
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph



end OMA.P_opg_chords_single_attach

section TransversalProof

open scoped BigOperators
open SimpleGraph Finset

namespace OMA.P_opg_chords_H1

/-! ### Part 1: Finite-difference Combinatorial Nullstellensatz for `Fin n → Fin 3` -/

private def fdWeight : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 1

private def fdOneD (k : ℕ) : ℤ :=
  ∑ r : Fin 3, fdWeight r * ((r : ℕ) : ℤ) ^ k

private lemma fdOneD_zero : fdOneD 0 = 0 := by decide
private lemma fdOneD_one : fdOneD 1 = 0 := by decide
private lemma fdOneD_two : fdOneD 2 = 2 := by decide

private lemma fd_monomial {n : ℕ} (e : Fin n → ℕ) (hsum : ∑ v : Fin n, e v = 2 * n) :
    (∑ c : Fin n → Fin 3,
      (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
    if (∀ v : Fin n, e v = 2) then (2 : ℤ) ^ n else 0 := by
  have hfactor :
      (∑ c : Fin n → Fin 3,
        (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
      ∏ v : Fin n, fdOneD (e v) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun v (r : Fin 3) => fdWeight r * ((r : ℕ) : ℤ) ^ e v)).symm
  rw [hfactor]
  by_cases hall : ∀ v : Fin n, e v = 2
  · rw [if_pos hall]
    simp [hall, fdOneD_two]
  · rw [if_neg hall]
    have hex : ∃ v : Fin n, e v < 2 := by
      by_contra hge
      push Not at hge
      apply hall
      by_contra hne
      push Not at hne
      obtain ⟨v₀, hv₀⟩ := hne
      have hgt : 2 < e v₀ := lt_of_le_of_ne (hge v₀) (Ne.symm hv₀)
      have hlt : ∑ v : Fin n, 2 < ∑ v : Fin n, e v :=
        Finset.sum_lt_sum (fun v _ => hge v) ⟨v₀, Finset.mem_univ v₀, hgt⟩
      simp at hlt
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v₀)
    interval_cases h : e v₀
    · exact fdOneD_zero
    · exact fdOneD_one

/-! ### Part 2: 6-regular multigraphs have `4 ∣ #EO` -/

private lemma card_even_of_fixedPointFree_invol {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S'.card + 2 = S.card := by
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS' : Even S'.card := by
        apply ih S'.card (by omega) S'
        · intro y hy
          simp only [S', Finset.mem_erase] at hy ⊢
          refine ⟨?_, ?_, hmem y hy.2.2⟩
          · intro h; apply hy.2.1; have := congrArg f h; rwa [hinv y hy.2.2, hinv x hx] at this
          · intro h; apply hy.1; have := congrArg f h; rwa [hinv y hy.2.2] at this
        · intro y hy; exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy; exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · rfl
      obtain ⟨k, hk⟩ := hS'
      exact ⟨k + 1, by omega⟩
    · rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]
      exact ⟨0, rfl⟩

private def mTail {V E : Type*} (u v : E → V) (O : E → Bool) (e : E) : V :=
  if O e then v e else u e

private def mOutDeg {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (O : E → Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun e : E => mTail u v O e = x).card

private def mCount {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (a : V → ℕ) : ℕ :=
  (Finset.univ.filter fun O : E → Bool => ∀ x : V, mOutDeg u v O x = a x).card

private lemma even_mCount_of_all_odd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (u v : E → V) (a : V → ℕ) (hodd : ∀ x : V, Odd (a x)) :
    Even (mCount u v a) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let c : V → ℕ := Function.update a x₀ (a x₀ - 1)
  let P : Finset ((E → Bool) × E) :=
    Finset.univ.filter fun p =>
      ∀ x : V, mOutDeg u v p.1 x = c x + if mTail u v p.1 p.2 = x then 1 else 0
  -- Fixed-point-free involution on P: flip bit at edge p.2
  have hP_even : Even P.card := by
    let fl : (E → Bool) × E → (E → Bool) × E := fun p => (Function.update p.1 p.2 (!p.1 p.2), p.2)
    apply card_even_of_fixedPointFree_invol P fl
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro x
      have h1 := hp x
      -- Out-degree on E \ {p.2} is unchanged when updating p.1 at p.2
      have hrest : ∀ O : E → Bool,
          mOutDeg u v O x =
            ((Finset.univ.erase p.2).filter fun e => mTail u v O e = x).card +
            if mTail u v O p.2 = x then 1 else 0 := by
        intro O
        unfold mOutDeg
        have hsplit : Finset.univ.filter (fun e => mTail u v O e = x) =
            (Finset.univ.erase p.2).filter (fun e => mTail u v O e = x) ∪
            if mTail u v O p.2 = x then {p.2} else ∅ := by
          ext e
          by_cases he : e = p.2
          · subst he; by_cases ht : mTail u v O p.2 = x <;> simp [ht]
          · by_cases ht : mTail u v O p.2 = x <;> simp [he, ht]
        rw [hsplit, Finset.card_union_of_disjoint]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
      have hsame :
          ((Finset.univ.erase p.2).filter fun e => mTail u v (Function.update p.1 p.2 (!p.1 p.2)) e = x) =
          ((Finset.univ.erase p.2).filter fun e => mTail u v p.1 e = x) := by
        refine Finset.filter_congr fun e he => ?_
        have hne : e ≠ p.2 := (Finset.mem_erase.mp he).1
        simp [mTail, Function.update_of_ne hne]
      have h2 := hrest p.1
      have h3 := hrest (Function.update p.1 p.2 (!p.1 p.2))
      rw [hsame] at h3
      simp only [fl]
      omega
    · intro p _
      rcases p with ⟨O, e₀⟩
      dsimp only [fl]
      refine Prod.ext ?_ rfl
      funext e
      by_cases he : e = e₀
      · subst he; simp
      · simp [Function.update_of_ne he]
    · intro p _ h
      have h1 := congrFun (congrArg Prod.fst h) p.2
      simp [fl] at h1
  -- Group P by x = mTail u v p.1 p.2
  have hP_sum : P.card =
      ∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) := by
    have h1 : P.card = ∑ x : V, (P.filter fun p => mTail u v p.1 p.2 = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hxy ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    let Sx := Finset.univ.filter fun O : E → Bool =>
      ∀ y : V, mOutDeg u v O y = c y + if x = y then 1 else 0
    have hfib : (P.filter fun p => mTail u v p.1 p.2 = x).card =
        ∑ O ∈ Sx, (Finset.univ.filter fun e : E => mTail u v O e = x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [P, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
        refine ⟨fun y => ?_, hp.2⟩
        have hy := hp.1 y
        rw [hp.2] at hy
        exact hy
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨o1, e1⟩
        rcases p₂ with ⟨o2, e2⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · rintro ⟨O, e⟩ hmem
        simp only [Sx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨(O, e), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun y => by rw [hmem.2]; exact hmem.1 y, hmem.2⟩
    rw [hfib]
    have hconst : ∀ O ∈ Sx, (Finset.univ.filter fun e : E => mTail u v O e = x).card = c x + 1 := by
      intro O hO
      have := (Finset.mem_filter.mp hO).2 x
      simpa [mOutDeg] using this
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    simp [mCount, Sx]
  -- Reduce hP_sum mod 2
  have hmod : P.card % 2 = mCount u v a % 2 := by
    rw [hP_sum]
    have hsplit : (∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) =
        (c x₀ + 1) * mCount u v (fun y => c y + if x₀ = y then 1 else 0) +
        ∑ x ∈ Finset.univ.erase x₀,
          (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ x₀)).symm
    rw [hsplit]
    have hrest_even : Even (∑ x ∈ Finset.univ.erase x₀,
        (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) := by
      apply Finset.even_sum
      intro x hx
      have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      have hcx : c x = a x := Function.update_of_ne hne _ _
      obtain ⟨k, hk⟩ := hodd x
      exact Even.mul_right ⟨k + 1, by omega⟩ _
    have hx0_eq : (fun y => c y + if x₀ = y then 1 else 0) = a := by
      funext y
      by_cases hy : y = x₀
      · subst hy
        obtain ⟨k, hk⟩ := hodd y
        simp [c, Function.update_self]; omega
      · simp [c, Function.update_of_ne hy, Ne.symm hy]
    have hcx0 : c x₀ + 1 = a x₀ := by
      obtain ⟨k, hk⟩ := hodd x₀
      simp [c, Function.update_self]; omega
    rw [hx0_eq, hcx0]
    obtain ⟨k, hk⟩ := hodd x₀
    obtain ⟨r, hr⟩ := hrest_even
    rw [hk, hr]
    have heq : (2 * k + 1) * mCount u v a + (r + r) =
        mCount u v a + 2 * (k * mCount u v a + r) := by ring
    rw [heq]
    omega
  obtain ⟨r, hr⟩ := hP_even
  rw [Nat.even_iff]
  omega

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma four_dvd_mCount_three {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (hk : 1 ≤ Fintype.card V)
    (hdeg : ∀ x : V,
      (Finset.univ.filter fun e : E => u e = x).card +
      (Finset.univ.filter fun e : E => v e = x).card = 6) :
    4 ∣ mCount u v (fun _ => 3) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let OddO : Finset (E → Bool) := Finset.univ.filter fun O => ∀ x : V, Odd (mOutDeg u v O x)
  have hEcard : Fintype.card E = 3 * Fintype.card V := by
    have h1 : ∑ x : V, (Finset.univ.filter fun e : E => u e = x).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := u) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have h2 : ∑ x : V, (Finset.univ.filter fun e : E => v e = x).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := v) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hsum : ∑ x : V, ((Finset.univ.filter fun e : E => u e = x).card +
        (Finset.univ.filter fun e : E => v e = x).card) = 6 * Fintype.card V := by
      simp [hdeg]; ring
    rw [Finset.sum_add_distrib, h1, h2] at hsum
    omega
  -- Step 1: 4 ∣ OddO.card
  have hOdd_dvd : 4 ∣ OddO.card := by
    by_cases hne : OddO.Nonempty
    · obtain ⟨O₀, hO₀⟩ := hne
      simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and] at hO₀
      -- Incidence linear map incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)
      let incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
        { toFun := fun f x =>
            (∑ e : E, if u e = x then f e else 0) + (∑ e : E, if v e = x then f e else 0)
          map_add' := fun f g => by
            funext x
            simp only [Pi.add_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then f e + g e else 0) =
                (∑ e : E, if w e = x then f e else 0) + (∑ e : E, if w e = x then g e else 0) := by
              intro w
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring
          map_smul' := fun r f => by
            funext x
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then r * f e else 0) =
                r * (∑ e : E, if w e = x then f e else 0) := by
              intro w
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring }
      -- Bijection between OddO and ker incMap
      have hcard_ker : OddO.card = Fintype.card (LinearMap.ker incMap) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun O hO => ⟨fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0, ?_⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and] at hO
          rw [LinearMap.mem_ker]
          funext x
          have hmod2 : ∀ O : E → Bool,
              ((mOutDeg u v O x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O e = x then (1 : ZMod 2) else 0 := by
            intro O; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              rcases Bool.eq_false_or_eq_true (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x =
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) := by
            rw [hmod2 O, hmod2 O₀, ← Finset.sum_add_distrib]
            change (∑ e : E, if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
                (∑ e : E, if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) = _
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => (hdiff e).symm
          rw [hsum_eq]
          obtain ⟨k1, hk1⟩ := hO x
          obtain ⟨k2, hk2⟩ := hO₀ x
          rw [hk1, hk2]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
          exact (by decide : (1 : ZMod 2) + 1 = 0)
        · intro O₁ _ O₂ _ heq
          have hfn := congrArg Subtype.val heq
          funext e
          have he := congrFun hfn e
          cases h1 : O₁ e <;> cases h2 : O₂ e <;> cases h0 : O₀ e <;>
            simp [h1, h2, h0] at he ⊢
        · rintro ⟨f, hf⟩ _
          let O : E → Bool := fun e => if f e = 1 then !O₀ e else O₀ e
          have hf_eq : (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) = f := by
            funext e
            have hfe : f e = 0 ∨ f e = 1 := zmod2_cases (f e)
            rcases hfe with h0 | h1
            · simp [O, h0]
            · simp [O, h1]
          refine ⟨O, ?_, Subtype.ext hf_eq⟩
          simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x
          have hfx := congrFun (LinearMap.mem_ker.mp hf) x
          rw [← hf_eq] at hfx
          have hmod2 : ∀ O' : E → Bool,
              ((mOutDeg u v O' x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O' e = x then (1 : ZMod 2) else 0 := by
            intro O'; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              rcases Bool.eq_false_or_eq_true (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 0 := by
            rw [hmod2 O, hmod2 O₀, ← Finset.sum_add_distrib]
            have hstep : (∑ e : E, ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
                (if mTail u v O₀ e = x then (1 : ZMod 2) else 0))) =
                incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x := by
              have h1 := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => hdiff e
              rw [h1, Finset.sum_add_distrib]
              rfl
            rw [hstep, hfx]
            rfl
          have hO0_z : ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 1 := by
            obtain ⟨k, hk⟩ := hO₀ x
            rw [hk]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            simp [h2]
          rw [hO0_z] at hsum_eq
          have hO_z : ((mOutDeg u v O x : ℕ) : ZMod 2) = 1 := by
            rcases zmod2_cases ((mOutDeg u v O x : ℕ) : ZMod 2) with h0 | h1
            · rw [h0, zero_add] at hsum_eq; exact absurd hsum_eq (by decide)
            · exact h1
          rw [Nat.odd_iff]
          by_contra hev
          have h0 : mOutDeg u v O x % 2 = 0 := by omega
          have hdiv : 2 ∣ mOutDeg u v O x := Nat.dvd_of_mod_eq_zero h0
          obtain ⟨k, hk⟩ := hdiv
          rw [hk] at hO_z
          push_cast at hO_z
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2] at hO_z
      -- Bound finrank (ker incMap) ≥ 2 via range incMap ≤ ker sumMap
      let sumMap : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun g => ∑ x : V, g x
          map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
          map_smul' := fun r g => by simp [Finset.mul_sum] }
      have hrange_le : LinearMap.range incMap ≤ LinearMap.ker sumMap := by
        rintro _ ⟨f, rfl⟩
        rw [LinearMap.mem_ker]
        change ∑ x : V, ((∑ e : E, if u e = x then f e else 0) +
            (∑ e : E, if v e = x then f e else 0)) = 0
        have hswap : ∀ w : E → V, (∑ x : V, ∑ e : E, if w e = x then f e else 0) = ∑ e : E, f e := by
          intro w; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => by simp
        rw [Finset.sum_add_distrib, hswap u, hswap v, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      have hsurj : LinearMap.range sumMap = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        obtain ⟨x₀⟩ := ‹Nonempty V›
        refine ⟨fun x => if x = x₀ then r else 0, ?_⟩
        change ∑ x : V, (if x = x₀ then r else 0) = r
        simp
      have hker_sum : Module.finrank (ZMod 2) (LinearMap.ker sumMap) + 1 = Fintype.card V := by
        have h := LinearMap.finrank_range_add_finrank_ker sumMap
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at h
        omega
      have hrange_le_rk : Module.finrank (ZMod 2) (LinearMap.range incMap) ≤ Fintype.card V - 1 := by
        have := Submodule.finrank_mono hrange_le
        omega
      have hrk_ker : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        have h := LinearMap.finrank_range_add_finrank_ker incMap
        rw [Module.finrank_pi] at h
        omega
      have hcard_pow : Fintype.card (LinearMap.ker incMap) =
          2 ^ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker incMap)
      rw [hcard_ker, hcard_pow]
      have : 4 = 2 ^ 2 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 2 hrk_ker
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact dvd_zero 4
  -- Step 2: Partition OddO by out-degree sequence a : V → Fin 7
  have hle6 : ∀ (O : E → Bool) (x : V), mOutDeg u v O x ≤ 6 := by
    intro O x
    have hsub : (Finset.univ.filter fun e : E => mTail u v O e = x) ⊆
        (Finset.univ.filter fun e : E => u e = x) ∪ (Finset.univ.filter fun e : E => v e = x) := by
      intro e he
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp only [mTail] at he
      rcases Bool.eq_false_or_eq_true (O e) with h | h <;> simp [h] at he <;> simp [he]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hdeg x
    unfold mOutDeg; omega
  have hrev_deg : ∀ (O : E → Bool) (x : V),
      mOutDeg u v O x + mOutDeg u v (fun e => !O e) x = 6 := by
    intro O x
    have hsplit : ∀ e : E,
        (if mTail u v O e = x then 1 else 0) + (if mTail u v (fun e => !O e) e = x then 1 else 0) =
        (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
      intro e; simp only [mTail]
      rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
        by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp [hOe, hu, hv]
    have hsum : (∑ e : E, ((if mTail u v O e = x then 1 else 0) +
        (if mTail u v (fun e => !O e) e = x then 1 else 0))) =
        ∑ e : E, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0)) :=
      Finset.sum_congr rfl fun e _ => hsplit e
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    have hd := hdeg x
    unfold mOutDeg; omega
  let A : Finset (V → Fin 7) := Finset.univ.filter fun a => ∀ x : V, Odd (a x).val
  let a3 : V → Fin 7 := fun _ => ⟨3, by decide⟩
  have ha3 : a3 ∈ A := by
    simp only [A, a3, Finset.mem_filter, Finset.mem_univ, true_and]
    intro _; exact ⟨1, rfl⟩
  have hOdd_sum : OddO.card = ∑ a ∈ A, mCount u v (fun x => (a x).val) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun O : E → Bool => fun x : V => (⟨mOutDeg u v O x, by have := hle6 O x; omega⟩ : Fin 7))
      (s := OddO) (t := A) (fun O hO => by
        have hO' : O ∈ OddO := hO
        simp only [OddO, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hO' ⊢
        exact fun x => hO' x)
    rw [h]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext O
    simp only [OddO, A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    constructor
    · rintro ⟨_, hEq⟩ x
      exact congrArg Fin.val (congrFun hEq x)
    · intro hEq
      refine ⟨fun x => by rw [hEq x]; exact ha x, ?_⟩
      funext x; exact Fin.ext (hEq x)
  have hnon_euler : 4 ∣ ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := by
    -- Pair each a ∈ A.erase a3 with rev a := fun x => 6 - a x
    let rev : (V → Fin 7) → (V → Fin 7) := fun a x => ⟨6 - (a x).val, by omega⟩
    have hrev_mem : ∀ a ∈ A.erase a3, rev a ∈ A.erase a3 := by
      intro a ha
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨?_, fun x => ?_⟩
      · intro h; apply ha.1; funext x
        have hlt := (a x).isLt
        have hx := congrArg Fin.val (congrFun h x)
        simp only [rev, a3] at hx
        exact Fin.ext (by change (a x).val = 3; omega)
      · have hlt := (a x).isLt
        obtain ⟨k, hk⟩ := ha.2 x
        exact ⟨2 - k, by change 6 - (a x).val = _; omega⟩
    have hrev_inv : ∀ a ∈ A.erase a3, rev (rev a) = a := by
      intro a _; funext x; ext; change 6 - (6 - (a x).val) = (a x).val; omega
    have hrev_ne : ∀ a ∈ A.erase a3, rev a ≠ a := by
      intro a ha h
      apply (Finset.mem_erase.mp ha).1
      funext x
      have hx := congrArg Fin.val (congrFun h x)
      simp only [rev] at hx
      exact Fin.ext (by change (a x).val = 3; omega)
    have hrev_cnt : ∀ a ∈ A.erase a3,
        mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val) := by
      intro a _
      refine Finset.card_bij (fun O _ => fun e => !O e) ?_ ?_ ?_
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = (a x).val
        simp only [rev] at h1
        omega
      · intro O₁ _ O₂ _ h
        funext e
        have := congrFun h e
        cases h1 : O₁ e <;> cases h2 : O₂ e <;> simp_all
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO
        refine ⟨fun e => !O e, ?_, by funext e; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = 6 - (a x).val
        omega
    -- Every term in the sum is even by Louvre Lemma, and pairing with rev gives another factor of 2!
    have h2sum : ∀ S : Finset (V → Fin 7),
        (∀ a ∈ S, rev a ∈ S) → (∀ a ∈ S, rev a ≠ a) →
        (∀ a ∈ S, Even (mCount u v (fun x => (a x).val))) →
        (∀ a ∈ S, mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val)) →
        4 ∣ ∑ a ∈ S, mCount u v (fun x => (a x).val) := by
      intro S
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | h n ih =>
        intro hmem hne hev hcnt
        by_cases hS : S.Nonempty
        · obtain ⟨a, ha⟩ := hS
          let S' := (S.erase a).erase (rev a)
          have hra : rev a ∈ S := hmem a ha
          have hnea : rev a ≠ a := hne a ha
          have hsub : S'.card < n := by
            have h1 : S'.card + 1 = (S.erase a).card :=
              Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hnea, hra⟩)
            have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
            omega
          have hsum_split : (∑ x ∈ S, mCount u v (fun y => (x y).val)) =
              mCount u v (fun y => (a y).val) + mCount u v (fun y => (rev a y).val) +
              ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            rw [← Finset.add_sum_erase _ _ ha,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnea, hra⟩)]
            ring
          rw [hsum_split, hcnt a ha]
          obtain ⟨k, hk⟩ := hev a ha
          have hpair : 4 ∣ mCount u v (fun y => (a y).val) + mCount u v (fun y => (a y).val) := by
            exact ⟨k, by omega⟩
          have hrest : 4 ∣ ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            refine ih S'.card hsub S' rfl ?_ ?_ ?_ ?_
            · intro x hx
              simp only [S', Finset.mem_erase] at hx ⊢
              refine ⟨?_, ?_, hmem x hx.2.2⟩
              · intro h; apply hx.2.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this; exact Fin.ext (by omega)
              · intro h; apply hx.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this
                exact Fin.ext (by change (x z).val = 6 - (a z).val; omega)
            · intro x hx; exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            · intro x hx; exact hev x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            · intro x hx; exact hcnt x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          exact dvd_add hpair hrest
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
          exact dvd_zero 4
    apply h2sum (A.erase a3) hrev_mem hrev_ne _ hrev_cnt
    intro a ha
    exact even_mCount_of_all_odd u v _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
  rw [← Finset.add_sum_erase _ _ ha3] at hOdd_sum
  have h4 : 4 ∣ mCount u v (fun x => (a3 x).val) +
      ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := hOdd_sum ▸ hOdd_dvd
  exact (Nat.dvd_add_left hnon_euler).mp h4

/-! ### Part 3: Cycle-plus-triangles graph `D` has `#EO(D) ≡ 2 (mod 4)` and a proper 3-coloring -/

private def nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩

private def prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma prevFin_nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    prevFin hn (nextFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  by_cases h : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : k.val + 1 + n - 1 = k.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  · have hk : k.val + 1 = n := by omega
    rw [hk, Nat.mod_self]
    have : 0 + n - 1 = k.val := by omega
    rw [this, Nat.mod_eq_of_lt k.isLt]

private lemma nextFin_prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    nextFin hn (prevFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  have hklt := k.isLt
  by_cases h : k.val = 0
  · have h1 : k.val + n - 1 = n - 1 := by omega
    have h2 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, show n - 1 + 1 = n by omega, Nat.mod_self, h]
  · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
    have h2 : (k.val - 1) % n = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right, h2, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt]

private def triEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext
    · change (3 * p.1.val + p.2.val) / 3 = p.1.val; omega
    · change (3 * p.1.val + p.2.val) % 3 = p.2.val; omega
  right_inv k := by
    ext; change 3 * (k.val / 3) + k.val % 3 = k.val; omega

private def T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) : Fin (3 * m) :=
  σ (triEquiv m (i, r))

private def decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) : Fin m × Fin 3 :=
  (triEquiv m).symm (σ.symm v)

private lemma T_decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) :
    T σ (decode σ v).1 (decode σ v).2 = v := by simp [T, decode]

private lemma decode_T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) :
    decode σ (T σ i r) = (i, r) := by simp [T, decode]

private def cptU {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => k
  | .inr (i, r) => T σ i r

private def cptV {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => nextFin (by omega) k
  | .inr (i, r) => T σ i (nextFin (by decide) r)

private lemma cpt_deg {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) (x : Fin (3 * m)) :
    (Finset.univ.filter fun e => cptU σ e = x).card +
    (Finset.univ.filter fun e => cptV hm σ e = x).card = 4 := by
  have hU : (Finset.univ.filter fun e => cptU σ e = x).card = 2 := by
    have hset : (Finset.univ.filter fun e => cptU σ e = x) =
        {Sum.inl x, Sum.inr (decode σ x)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rcases e with k | ⟨i, r⟩
      · simp [cptU]
      · simp only [cptU, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h; rw [← h, decode_T]
        · intro h
          have ht := congrArg (fun p => T σ p.1 p.2) h
          exact ht.trans (T_decode σ x)
    rw [hset, Finset.card_pair (by simp)]
  have hV : (Finset.univ.filter fun e => cptV hm σ e = x).card = 2 := by
    have hset : (Finset.univ.filter fun e => cptV hm σ e = x) =
        {Sum.inl (prevFin (by omega) x),
         Sum.inr ((decode σ x).1, prevFin (by decide) (decode σ x).2)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rcases e with k | ⟨i, r⟩
      · simp only [cptV, Sum.inl.injEq, reduceCtorEq, or_false]
        constructor
        · intro h; rw [← h, prevFin_nextFin]
        · intro h; rw [h, nextFin_prevFin]
      · simp only [cptV, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          rcases Prod.mk.inj hd with ⟨hi, hr⟩
          exact Prod.ext hi (by
            have h1 := congrArg (prevFin (by decide)) hr
            rwa [prevFin_nextFin] at h1)
        · intro h
          rcases Prod.mk.inj h with ⟨hi, hr⟩
          rw [hi, hr, nextFin_prevFin, T_decode]
    rw [hset, Finset.card_pair (by simp)]
  omega

private def cycOut {n : ℕ} (hn : 0 < n) (O : Fin n → Bool) (v : Fin n) : ℕ :=
  (if O v = false then 1 else 0) + (if O (prevFin hn v) = true then 1 else 0)

private lemma tri_ext_count (a b c : Fin 3) :
    (Finset.univ.filter fun t : Fin 3 → Bool =>
      a.val + (if t 0 = false then 1 else 0) + (if t 2 = true then 1 else 0) = 2 ∧
      b.val + (if t 1 = false then 1 else 0) + (if t 0 = true then 1 else 0) = 2 ∧
      c.val + (if t 2 = false then 1 else 0) + (if t 1 = true then 1 else 0) = 2).card =
    (if a.val + b.val + c.val = 3 then 1 else 0) +
    (if a.val = 1 ∧ b.val = 1 ∧ c.val = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma cpt_eo_mod_four {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    mCount (cptU σ) (cptV hm σ) (fun _ => 2) % 4 = 2 := by
  classical
  have hn : 0 < 3 * m := by omega
  -- Split orientation O : Fin (3*m) ⊕ (Fin m × Fin 3) → Bool into (OC, OT)
  have hsplit_eo : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
      ∑ OC : Fin (3 * m) → Bool,
        ∏ i : Fin m,
          ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
            then 1 else 0) +
           (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
            then 1 else 0)) := by
    let Φ : (Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) ≃
        (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) :=
      { toFun := fun O => (fun k => O (.inl k), fun i r => O (.inr (i, r)))
        invFun := fun p e => match e with | .inl k => p.1 k | .inr (i, r) => p.2 i r
        left_inv := fun O => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hdeg_split : ∀ (O : Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) (i : Fin m) (r : Fin 3),
        mOutDeg (cptU σ) (cptV hm σ) O (T σ i r) =
        cycOut hn (Φ O).1 (T σ i r) +
          (if (Φ O).2 i r = false then 1 else 0) +
          (if (Φ O).2 i (prevFin (by decide) r) = true then 1 else 0) := by
      intro O i r
      unfold mOutDeg
      let x := T σ i r
      have hset : (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) =
          ((Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            {Sum.inl x, Sum.inl (prevFin hn x), Sum.inr (i, r),
             Sum.inr (i, prevFin (by decide) r)}) := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun he => ⟨he, ?_⟩, fun h => h.1⟩
        rcases e with k | ⟨j, s⟩
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inl k)
          · simp only [hO, Bool.false_eq_true, ↓reduceIte] at he
            exact Or.inl (congrArg Sum.inl he)
          · simp only [hO, ↓reduceIte] at he
            exact Or.inr (Or.inl (congrArg Sum.inl (by rw [← he, prevFin_nextFin])))
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inr (j, s))
          · simp only [hO, Bool.false_eq_true, ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inl rfl))
          · simp only [hO, ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, hs⟩
            exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Prod.ext rfl (by rw [← hs, prevFin_nextFin])))))
      have hne_c : x ≠ prevFin hn x := by
        intro h
        have h1 : (prevFin hn x).val = (x.val + 3 * m - 1) % (3 * m) := rfl
        have h2 := congrArg Fin.val h
        rw [h1] at h2
        by_cases hx0 : x.val = 0
        · rw [hx0] at h2
          have : 0 + 3 * m - 1 = 3 * m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have : x.val + 3 * m - 1 = (x.val - 1) + 3 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hne_r : r ≠ prevFin (by decide) r := by fin_cases r <;> decide
      -- Count directly across the 4 distinct candidate edges
      let e1 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl x
      let e2 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl (prevFin hn x)
      let e3 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, r)
      let e4 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, prevFin (by decide) r)
      have h4 : (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x).card =
          (if mTail (cptU σ) (cptV hm σ) O e1 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e2 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e3 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e4 = x then 1 else 0) := by
        rw [hset]
        have hsub : ((Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            ({e1, e2, e3, e4} : Finset _)) =
            ({e1, e2, e3, e4} : Finset _).filter (fun e => mTail (cptU σ) (cptV hm σ) O e = x) := by
          ext e; simp [and_comm]
        rw [hsub, Finset.card_filter]
        have d12 : e1 ≠ e2 := fun h => hne_c (Sum.inl.inj h)
        have d13 : e1 ≠ e3 := by simp [e1, e3]
        have d14 : e1 ≠ e4 := by simp [e1, e4]
        have d23 : e2 ≠ e3 := by simp [e2, e3]
        have d24 : e2 ≠ e4 := by simp [e2, e4]
        have d34 : e3 ≠ e4 := fun h => hne_r (Prod.mk.inj (Sum.inr.inj h)).2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, d12, d13, d14, d23, d24, d34, or_self, not_false_eq_true]
        ring
      rw [h4]
      have hm1 : (mTail (cptU σ) (cptV hm σ) O e1 = x) ↔ (Φ O).1 x = false := by
        simp only [mTail, cptU, cptV, e1, Φ, Equiv.coe_fn_mk]
        cases O (.inl x)
        · simp
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
          intro h
          have h1 := congrArg (prevFin hn) h
          rw [prevFin_nextFin] at h1
          exact hne_c h1
      have hm2 : (mTail (cptU σ) (cptV hm σ) O e2 = x) ↔ (Φ O).1 (prevFin hn x) = true := by
        simp only [mTail, cptU, cptV, e2, Φ, Equiv.coe_fn_mk]
        cases O (.inl (prevFin hn x))
        · simp [hne_c.symm]
        · simp [nextFin_prevFin]
      have hm3 : (mTail (cptU σ) (cptV hm σ) O e3 = x) ↔ (Φ O).2 i r = false := by
        simp only [mTail, cptU, cptV, e3, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, r))
        · simp
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          have hrr : nextFin (by decide) r = r := (Prod.mk.inj hd).2
          have h1 := congrArg (prevFin (by decide)) hrr
          rw [prevFin_nextFin] at h1
          exact hne_r h1
      have hm4 : (mTail (cptU σ) (cptV hm σ) O e4 = x) ↔
          (Φ O).2 i (prevFin (by decide) r) = true := by
        simp only [mTail, cptU, cptV, e4, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, prevFin (by decide) r))
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          exact hne_r (Prod.mk.inj hd).2.symm
        · simp [nextFin_prevFin]
      simp only [hm1, hm2, hm3, hm4, cycOut, x]
    -- Now rewrite mCount via Φ and Fintype.prod_sum
    have hcard_Φ : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
        (Finset.univ.filter fun p : (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) =>
          ∀ i : Fin m, ∀ r : Fin 3,
            cycOut hn p.1 (T σ i r) + (if p.2 i r = false then 1 else 0) +
              (if p.2 i (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      unfold mCount
      refine Finset.card_bij (fun O _ => Φ O) ?_ ?_ ?_
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        intro i r
        rw [← hdeg_split O i r]
        exact hO (T σ i r)
      · intro O₁ _ O₂ _ h; exact Φ.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        have h := hdeg_split (Φ.symm p) (decode σ v).1 (decode σ v).2
        rw [T_decode, Φ.apply_symm_apply] at h
        rw [h]
        simpa [T_decode] using hp (decode σ v).1 (decode σ v).2
    rw [hcard_Φ, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun OC _ => ?_
    have hprod_ind :
        (∑ OT : Fin m → Fin 3 → Bool,
          if ∀ i : Fin m, ∀ r : Fin 3,
              cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
                (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
          then (1 : ℕ) else 0) =
        ∏ i : Fin m,
          (Finset.univ.filter fun t : Fin 3 → Bool =>
            ∀ r : Fin 3, cycOut hn OC (T σ i r) + (if t r = false then 1 else 0) +
              (if t (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun OT _ => ?_
      by_cases hall : ∀ i : Fin m, ∀ r : Fin 3,
          cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
            (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
      · rw [if_pos hall]
        simp [hall]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨i₀, r₀, hi₀⟩ := hall
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [if_neg]; push Not; exact ⟨r₀, hi₀⟩
    rw [hprod_ind]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc_le : ∀ r : Fin 3, cycOut hn OC (T σ i r) < 3 := by
      intro r; unfold cycOut; split_ifs <;> omega
    have h3 := tri_ext_count
      ⟨cycOut hn OC (T σ i 0), hc_le 0⟩
      ⟨cycOut hn OC (T σ i 1), hc_le 1⟩
      ⟨cycOut hn OC (T σ i 2), hc_le 2⟩
    convert h3 using 2
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ r; fin_cases r <;> assumption
  rw [hsplit_eo]
  -- Expand ∏ i, (A i + B i) = ∑ I : Finset (Fin m), (∏ i ∈ I, A i) * (∏ i ∉ I, B i)
  have hexp : ∀ OC : Fin (3 * m) → Bool,
      (∏ i : Fin m,
        ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
          then 1 else 0) +
         (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
          then 1 else 0))) =
      ∑ I : Finset (Fin m),
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro OC
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI :
        (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
    · rw [if_pos hI]
      have h1 : ∀ i ∈ I, (if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.1 i hi)
      have h2 : ∀ i ∈ Finset.univ \ I, (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.2 i (Finset.mem_sdiff.mp hi).2)
      rw [Finset.prod_eq_one h1, Finset.prod_eq_one h2, one_mul]
    · rw [if_neg hI]
      rw [not_and_or] at hI
      rcases hI with h1 | h2
      · have hex : ∃ i₀ ∈ I, ¬ (cycOut hn OC (T σ i₀ 0) + cycOut hn OC (T σ i₀ 1) + cycOut hn OC (T σ i₀ 2) = 3) := by
          by_contra hall; apply h1; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [Finset.prod_eq_zero hi₀ (if_neg hne), zero_mul]
      · have hex : ∃ i₀ ∉ I, ¬ (cycOut hn OC (T σ i₀ 0) = 1 ∧ cycOut hn OC (T σ i₀ 1) = 1 ∧ cycOut hn OC (T σ i₀ 2) = 1) := by
          by_contra hall; apply h2; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩) (if_neg hne), mul_zero]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
  -- I = ∅ gives 2
  have hempty :
      (∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun OC : Fin (3 * m) → Bool =>
        (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)) =
        {fun _ => false, fun _ => true} := by
      ext OC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        IsEmpty.forall_iff, not_false_eq_true, forall_true_left, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hall : ∀ v : Fin (3 * m), cycOut hn OC v = 1 := by
          intro v
          have hv := h.2 (decode σ v).1
          have htd := T_decode σ v
          generalize h2 : (decode σ v).2 = r
          rw [h2] at htd
          fin_cases r
          · rw [← htd]; exact hv.1
          · rw [← htd]; exact hv.2.1
          · rw [← htd]; exact hv.2.2
        have hstep : ∀ v : Fin (3 * m), OC v = OC (prevFin hn v) := by
          intro v
          have hv := hall v
          unfold cycOut at hv
          cases h1 : OC v <;> cases h2 : OC (prevFin hn v) <;> simp_all
        have hconst : ∀ j : ℕ, (hj : j < 3 * m) → OC ⟨j, hj⟩ = OC ⟨0, hn⟩ := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            have h1 := hstep ⟨j + 1, hj⟩
            have hp : prevFin hn ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
              ext; simp only [prevFin]
              have : j + 1 + 3 * m - 1 = j + 3 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hp, ih (by omega)] at h1
            exact h1
        cases h0 : OC ⟨0, hn⟩
        · left; funext v; rw [← h0]; exact hconst v.val v.isLt
        · right; funext v; rw [← h0]; exact hconst v.val v.isLt
      · rintro (rfl | rfl) <;> refine ⟨fun _ => trivial, fun i => by simp [cycOut]⟩
    rw [hset, Finset.card_pair]
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  -- Every nonempty I gives a 6-regular multigraph H_I, so 4 divides its count!
  have hnonempty : ∀ I ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      4 ∣ ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro I hI
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    let VI := {i : Fin m // i ∈ I}
    let EI := {v : Fin (3 * m) // (decode σ v).1 ∈ I}
    -- Next vertex in EI walking forward around Fin (3*m)
    have hex_next : ∀ v : Fin (3 * m),
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * m ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I := by
      intro v
      obtain ⟨i₀, hi₀⟩ := hIne
      let w := T σ i₀ 0
      let d := if v.val < w.val then w.val - v.val else 3 * m - v.val + w.val
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hd2 : d ≤ 3 * m := by dsimp [d]; split_ifs <;> omega
      have hiter : ∀ t : ℕ, ((nextFin hn)^[t] v).val = (v.val + t) % (3 * m) := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt v.isLt]
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          change (((nextFin hn)^[t] v).val + 1) % (3 * m) = (v.val + (t + 1)) % (3 * m)
          rw [ih, Nat.mod_add_mod, Nat.add_assoc]
      have hreach : (nextFin hn)^[d] v = w := by
        ext
        rw [hiter]
        dsimp [d]
        split_ifs with hlt
        · have : v.val + (w.val - v.val) = w.val := by omega
          rw [this, Nat.mod_eq_of_lt w.isLt]
        · have : v.val + (3 * m - v.val + w.val) = w.val + 3 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      refine ⟨d, hd1, hd2, ?_⟩
      rw [hreach, decode_T]
      exact hi₀
    let stepDist : Fin (3 * m) → ℕ := fun v =>
      Nat.find (show ∃ d : ℕ, 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I from by
        obtain ⟨d, h1, _, h2⟩ := hex_next v; exact ⟨d, h1, h2⟩)
    have hstep_pos : ∀ v, 1 ≤ stepDist v := fun v => (Nat.find_spec (p := fun d =>
      1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).1
    have hstep_mem : ∀ v, (decode σ ((nextFin hn)^[stepDist v] v)).1 ∈ I := fun v =>
      (Nat.find_spec (p := fun d => 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).2
    have hstep_min : ∀ v d, 1 ≤ d → d < stepDist v → (decode σ ((nextFin hn)^[d] v)).1 ∉ I := by
      intro v d hd1 hlt hm
      exact Nat.find_min _ hlt ⟨hd1, hm⟩
    let nextEI : EI → EI := fun e => ⟨(nextFin hn)^[stepDist e.1] e.1, hstep_mem e.1⟩
    -- nextEI is a bijection on EI!
    have hnext_inj : Function.Injective nextEI := by
      intro e₁ e₂ heq
      have hv : (nextFin hn)^[stepDist e₁.1] e₁.1 = (nextFin hn)^[stepDist e₂.1] e₂.1 :=
        congrArg Subtype.val heq
      have hprev_iter : ∀ t (x y : Fin (3 * m)),
          (nextFin hn)^[t] x = (nextFin hn)^[t] y → x = y := by
        intro t
        induction t with
        | zero => intro x y h; exact h
        | succ t ih =>
          intro x y h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          have h1 : (nextFin hn)^[t] x = (nextFin hn)^[t] y := by
            have := congrArg (prevFin hn) h
            simpa [prevFin_nextFin] using this
          exact ih x y h1
      have hsp1 := hstep_pos e₁.1
      have hsp2 := hstep_pos e₂.1
      rcases lt_trichotomy (stepDist e₁.1) (stepDist e₂.1) with hlt | heq_d | hgt
      · exfalso
        have hsub : stepDist e₂.1 = stepDist e₁.1 + (stepDist e₂.1 - stepDist e₁.1) := by omega
        rw [hsub, Function.iterate_add_apply] at hv
        have hback := hprev_iter (stepDist e₁.1) _ _ hv
        have := hstep_min e₂.1 (stepDist e₂.1 - stepDist e₁.1) (by omega) (by omega)
        rw [← hback] at this
        exact this e₁.2
      · rw [heq_d] at hv
        exact Subtype.ext (hprev_iter _ _ _ hv)
      · exfalso
        have hsub : stepDist e₁.1 = stepDist e₂.1 + (stepDist e₁.1 - stepDist e₂.1) := by omega
        rw [hsub, Function.iterate_add_apply] at hv
        have hback := hprev_iter (stepDist e₂.1) _ _ hv
        have := hstep_min e₁.1 (stepDist e₁.1 - stepDist e₂.1) (by omega) (by omega)
        rw [hback] at this
        exact this e₂.2
    let nextEquiv : EI ≃ EI := Equiv.ofBijective nextEI (Finite.injective_iff_bijective.mp hnext_inj)
    let uI : EI → VI := fun e => ⟨(decode σ e.1).1, e.2⟩
    let vI : EI → VI := fun e => ⟨(decode σ (nextEI e).1).1, (nextEI e).2⟩
    -- Every vertex i ∈ VI has degree 6 in (uI, vI)
    have hdegI : ∀ i : VI,
        (Finset.univ.filter fun e : EI => uI e = i).card +
        (Finset.univ.filter fun e : EI => vI e = i).card = 6 := by
      intro i
      have hU : (Finset.univ.filter fun e : EI => uI e = i).card = 3 := by
        refine Finset.card_bij (fun e _ => (decode σ e.1).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro e₁ he₁ e₂ he₂ hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, uI] at he₁ he₂
          apply Subtype.ext
          have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁
          have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂
          have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
          have := congrArg (fun p => T σ p.1 p.2) hd
          simpa [T_decode] using this
        · intro r _
          refine ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩, ?_, by simp [decode_T]⟩
          simp [uI, decode_T]
      have hV : (Finset.univ.filter fun e : EI => vI e = i).card = 3 := by
        have hbij : (Finset.univ.filter fun e : EI => vI e = i).card =
            (Finset.univ.filter fun e : EI => uI e = i).card := by
          refine Finset.card_bij (fun e _ => nextEquiv e) ?_ ?_ ?_
          · intro e he; simpa [uI, vI, nextEquiv] using he
          · intro e₁ _ e₂ _ h; exact nextEquiv.injective h
          · intro e he
            refine ⟨nextEquiv.symm e, ?_, nextEquiv.apply_symm_apply e⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            have hne : nextEI (nextEquiv.symm e) = e := nextEquiv.apply_symm_apply e
            simpa [vI, uI, hne] using he
        rw [hbij, hU]
      omega
    have hkI : 1 ≤ Fintype.card VI := by
      obtain ⟨i₀, hi₀⟩ := hIne
      exact Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
    have h4I : 4 ∣ mCount uI vI (fun _ => 3) := four_dvd_mCount_three uI vI hkI hdegI
    -- Bijection between valid OC for I and Eulerian orientations of (uI, vI)
    have hcard_eq :
        (∑ OC : Fin (3 * m) → Bool,
          if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
             (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
          then 1 else 0) =
        mCount uI vI (fun _ => 3) := by
      rw [← Finset.card_filter]
      -- For each v : Fin (3*m), define its preceding EI vertex (last EI vertex ≤ v going backwards)
      have hback_ex : ∀ v : Fin (3 * m),
          ∃ d : ℕ, d < 3 * m ∧ (decode σ ((prevFin hn)^[d] v)).1 ∈ I := by
        intro v
        obtain ⟨i₀, hi₀⟩ := hIne
        let w := T σ i₀ 0
        let d := if w.val ≤ v.val then v.val - w.val else v.val + 3 * m - w.val
        have hiter : ∀ t : ℕ, (prevFin hn)^[t] v =
            ⟨(v.val + (3 * m) * t - t) % (3 * m), Nat.mod_lt _ hn⟩ := by
          intro t
          induction t with
          | zero => ext; simp [Nat.mod_eq_of_lt v.isLt]
          | succ t ih =>
            ext
            rw [Function.iterate_succ_apply', prevFin, ih]
            have hmod : ((v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1) % (3 * m) =
                (v.val + 3 * m * (t + 1) - (t + 1)) % (3 * m) := by
              have hle : t ≤ 3 * m * t := by
                have := Nat.mul_le_mul_right t (show 1 ≤ 3 * m by omega); omega
              have h1 : ((v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1)) % (3 * m) =
                  ((v.val + 3 * m * t - t) + (3 * m - 1)) % (3 * m) := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h2 : (v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1 =
                  (v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1) := by omega
              have h3 : (v.val + 3 * m * t - t) + (3 * m - 1) =
                  v.val + 3 * m * (t + 1) - (t + 1) := by
                have hm1 : 1 ≤ 3 * m := by omega
                have hmul : 3 * m * (t + 1) = 3 * m * t + 3 * m := by ring
                omega
              rw [h2, h1, h3]
            exact hmod
        refine ⟨d, by dsimp [d]; split_ifs <;> omega, ?_⟩
        have hreach : (prevFin hn)^[d] v = w := by
          ext
          rw [hiter]
          have hle : d ≤ 3 * m * d := by
            have := Nat.mul_le_mul_right d (show 1 ≤ 3 * m by omega); omega
          dsimp [d] at *
          split_ifs with h1
          · have : v.val + 3 * m * (v.val - w.val) - (v.val - w.val) =
                w.val + 3 * m * (v.val - w.val) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
          · have hpos_d : 1 ≤ v.val + 3 * m - w.val := by omega
            have hmul : 3 * m * (v.val + 3 * m - w.val) =
                3 * m * (v.val + 3 * m - w.val - 1) + 3 * m := by
              have h1 : v.val + 3 * m - w.val = (v.val + 3 * m - w.val - 1) + 1 := by omega
              conv_lhs => rw [h1]
              ring
            have : v.val + 3 * m * (v.val + 3 * m - w.val) - (v.val + 3 * m - w.val) =
                w.val + 3 * m * (v.val + 3 * m - w.val - 1) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
        rw [hreach, decode_T]; exact hi₀
      let backDist : Fin (3 * m) → ℕ := fun v => Nat.find (hback_ex v)
      let owner : Fin (3 * m) → EI := fun v =>
        ⟨(prevFin hn)^[backDist v] v, (Nat.find_spec (hback_ex v)).2⟩
      have howner_self : ∀ e : EI, owner e.1 = e := by
        intro e
        apply Subtype.ext
        have h0 : backDist e.1 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hback_ex e.1) ⟨hn, e.2⟩)
        simp [owner, h0]
      have howner_step : ∀ v : Fin (3 * m), (decode σ v).1 ∉ I → owner v = owner (prevFin hn v) := by
        intro v hv
        apply Subtype.ext
        have hpos : 0 < backDist v := by
          by_contra h0
          have hz : backDist v = 0 := by omega
          have hsp := (Nat.find_spec (hback_ex v)).2
          change (decode σ ((prevFin hn)^[backDist v] v)).1 ∈ I at hsp
          rw [hz] at hsp; exact hv hsp
        have hspec := Nat.find_spec (hback_ex v)
        have hspec_lt : backDist v < 3 * m := hspec.1
        have hbd : backDist (prevFin hn v) = backDist v - 1 := by
          apply le_antisymm
          · apply Nat.find_min'
            refine ⟨by omega, ?_⟩
            have h1 : (prevFin hn)^[backDist v - 1] (prevFin hn v) = (prevFin hn)^[backDist v] v := by
              rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
            rw [h1]; exact hspec.2
          · by_contra hlt
            push Not at hlt
            have hsp := Nat.find_spec (hback_ex (prevFin hn v))
            have hsp_lt : backDist (prevFin hn v) < 3 * m := hsp.1
            have hlt' : backDist (prevFin hn v) + 1 < backDist v := by omega
            apply Nat.find_min (hback_ex v) hlt'
            refine ⟨by omega, ?_⟩
            rw [Function.iterate_succ_apply]; exact hsp.2
        simp only [owner, hbd]
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      have howner_prev_next : ∀ e : EI, owner (prevFin hn (nextEI e).1) = e := by
        intro e
        have haux : ∀ d : ℕ, d < stepDist e.1 → owner ((nextFin hn)^[d] e.1) = e := by
          intro d
          induction d with
          | zero => intro _; exact howner_self e
          | succ d ih =>
            intro hd
            have hnot : (decode σ ((nextFin hn)^[d + 1] e.1)).1 ∉ I :=
              hstep_min e.1 (d + 1) (by omega) hd
            rw [howner_step _ hnot, Function.iterate_succ_apply', prevFin_nextFin]
            exact ih (by omega)
        have hpos := hstep_pos e.1
        have h1 : prevFin hn (nextEI e).1 = (nextFin hn)^[stepDist e.1 - 1] e.1 := by
          change prevFin hn ((nextFin hn)^[stepDist e.1] e.1) = _
          conv_lhs => rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply', prevFin_nextFin]
        rw [h1]
        exact haux (stepDist e.1 - 1) (by omega)
      -- Now give the explicit bijection OC ↦ (fun e : EI => OC e.1)
      refine Finset.card_bij (fun OC _ => fun e : EI => OC e.1) ?_ ?_ ?_
      · intro OC hOC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOC ⊢
        have hOC_const : ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), Function.iterate_succ_apply']
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC.2 _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => Nat.find_min (hback_ex v) ht
            ⟨lt_trans ht (Nat.find_spec (hback_ex v)).1, hmem⟩)
        intro i
        have hi := hOC.1 i.1 i.2
        have hm : mOutDeg uI vI (fun e : EI => OC e.1) i =
            cycOut hn OC (T σ i.1 0) + cycOut hn OC (T σ i.1 1) + cycOut hn OC (T σ i.1 2) := by
          unfold mOutDeg
          have hsum_e : (Finset.univ.filter fun e : EI => mTail uI vI (fun e => OC e.1) e = i).card =
              (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i).card +
              (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i).card := by
            have hdisj : Disjoint
                (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i)
                (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rw [h1.1] at h2; exact absurd h2.1 (by decide)
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (OC e.1) with h | h <;> simp [h]
          rw [hsum_e]
          have hpart1 : (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i).card =
              ∑ r : Fin 3, if OC (T σ i.1 r) = false then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              have hi_eq : (decode σ e.1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode]; exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              apply Subtype.ext
              have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩,
                by simp [uI, decode_T, hr], by simp [decode_T]⟩
          have hpart2 : (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i).card =
              ∑ r : Fin 3, if OC (prevFin hn (T σ i.1 r)) = true then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              have hi_eq : (decode σ (nextEI e).1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode, hOC_const (prevFin hn (nextEI e).1), howner_prev_next e]
              exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              apply hnext_inj
              apply Subtype.ext
              have hi1 : (decode σ (nextEI e₁).1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ (nextEI e₂).1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              let eTarget : EI := ⟨T σ i.1 r, by simp [decode_T, i.2]⟩
              let e := nextEquiv.symm eTarget
              have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
              refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, vI, hne_eq, eTarget,
                decode_T]
              refine ⟨?_, rfl⟩
              have h1 := hOC_const (prevFin hn (nextEI e).1)
              rw [howner_prev_next e, hne_eq] at h1
              exact h1.symm.trans hr
          rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
          unfold cycOut; omega
        rw [hm, hi]
      · intro OC₁ hOC₁ OC₂ hOC₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOC₁ hOC₂
        have hconst : ∀ OC,
            (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1) →
            ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro OC hOC v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), Function.iterate_succ_apply']
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => Nat.find_min (hback_ex v) ht
            ⟨lt_trans ht (Nat.find_spec (hback_ex v)).1, hmem⟩)
        funext v
        rw [hconst OC₁ hOC₁.2 v, hconst OC₂ hOC₂.2 v]
        exact congrFun hEq (owner v)
      · intro OI hOI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOI
        let OC : Fin (3 * m) → Bool := fun v => OI (owner v)
        refine ⟨OC, ?_, by funext e; simp [OC, howner_self]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi
          have hi' := hOI ⟨i, hi⟩
          have hm : mOutDeg uI vI OI ⟨i, hi⟩ =
              cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) := by
            unfold mOutDeg
            have hsum_e : (Finset.univ.filter fun e : EI => mTail uI vI OI e = ⟨i, hi⟩).card =
                (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card +
                (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩)
                  (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩) := by
                rw [Finset.disjoint_left]; intro e h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                rw [h1.1] at h2; exact absurd h2.1 (by decide)
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext e
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [mTail]
              rcases Bool.eq_false_or_eq_true (OI e) with h | h <;> simp [h]
            rw [hsum_e]
            have hpart1 : (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (T σ i r) = false then 1 else 0 := by
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have hi_eq : (decode σ e.1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]; simp [OC, howner_self, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
                apply Subtype.ext
                have hi1 : (decode σ e₁.1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ e₂.1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                let e : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                refine ⟨e, ?_, by simp [e, decode_T]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, Subtype.ext (by simp [uI, e, decode_T])⟩
                have hown : owner e.1 = e := howner_self e
                simpa [OC, e, hown] using hr
            have hpart2 : (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (prevFin hn (T σ i r)) = true then 1 else 0 := by
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have hi_eq : (decode σ (nextEI e).1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]
                simp [OC, howner_prev_next e, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
                apply hnext_inj
                apply Subtype.ext
                have hi1 : (decode σ (nextEI e₁).1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ (nextEI e₂).1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                  Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                let eTarget : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                let e := nextEquiv.symm eTarget
                have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
                refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, Subtype.ext (by simp [vI, hne_eq, eTarget, decode_T])⟩
                have h1 : OC (prevFin hn (nextEI e).1) = OI e := by
                  simp [OC, howner_prev_next e]
                rw [hne_eq] at h1
                exact h1.symm.trans hr
            rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
            unfold cycOut; omega
          rw [← hm, hi']
        · intro i hi
          have h1 : ∀ r : Fin 3, cycOut hn OC (T σ i r) = 1 := by
            intro r
            have hnot : (decode σ (T σ i r)).1 ∉ I := by simp [decode_T, hi]
            have hown := howner_step (T σ i r) hnot
            unfold cycOut
            simp only [OC, hown]
            rcases Bool.eq_false_or_eq_true (OI (owner (prevFin hn (T σ i r)))) with h | h <;> simp [h]
          exact ⟨h1 0, h1 1, h1 2⟩
    rw [hcard_eq]
    exact h4I
  rw [hempty]
  have hsum_dvd : 4 ∣ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 :=
    Finset.dvd_sum hnonempty
  obtain ⟨q, hq⟩ := hsum_dvd
  rw [hq]
  omega

private lemma exists_proper_three_coloring {m : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin (3 * m))) :
    ∃ col : Fin (3 * m) → Fin 3,
      (∀ k : Fin (3 * m), col k ≠ col (nextFin (by omega) k)) ∧
      (∀ i : Fin m, ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → col (T σ i r₁) ≠ col (T σ i r₂)) := by
  classical
  have hn : 0 < 3 * m := by omega
  let E := Fin (3 * m) ⊕ (Fin m × Fin 3)
  let poly : (Fin (3 * m) → Fin 3) → ℤ := fun col =>
    ∏ e : E, (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ))
  -- Expand poly over orientations O : E → Bool
  have hexp : ∀ col : Fin (3 * m) → Fin 3,
      poly col =
      ∑ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
        ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
    intro col
    have hterm : ∀ e : E,
        (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ)) =
        ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) *
          ((col (if b then cptV hm σ e else cptU σ e) : ℕ) : ℤ) := by
      intro e; simp; ring
    simp only [poly]
    simp_rw [hterm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset (Fin (3 * m))))
      (g := mTail (cptU σ) (cptV hm σ) O) (fun _ _ => Finset.mem_univ _)
      (fun e => ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ))
    change (∏ e : E, ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ)) = _
    rw [← hfib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hconst : ∀ e ∈ Finset.univ.filter (fun e => mTail (cptU σ) (cptV hm σ) O e = v),
        ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ) = ((col v : ℕ) : ℤ) := by
      intro e he; rw [(Finset.mem_filter.mp he).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rfl
  -- Apply finite difference operator
  have hfd :
      (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) =
      (2 : ℤ) ^ (3 * m) *
        ∑ O ∈ Finset.univ.filter (fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2),
          ∏ e : E, if O e = true then (-1 : ℤ) else 1 := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ O : E → Bool,
        (∑ col : Fin (3 * m) → Fin 3,
          (∏ v : Fin (3 * m), fdWeight (col v)) *
            ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
              ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
        if (∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2) then
          (2 : ℤ) ^ (3 * m) * (∏ e : E, if O e = true then (-1 : ℤ) else 1)
        else 0 := by
      intro O
      have hrearr :
          (∑ col : Fin (3 * m) → Fin 3,
            (∏ v : Fin (3 * m), fdWeight (col v)) *
              ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
          (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
            ∑ col : Fin (3 * m) → Fin 3,
              (∏ v : Fin (3 * m), fdWeight (col v)) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [hrearr]
      have hsum : ∑ v : Fin (3 * m), mOutDeg (cptU σ) (cptV hm σ) O v = 2 * (3 * m) := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := mTail (cptU σ) (cptV hm σ) O)
          (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset (Fin (3 * m))))
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
        change ∑ v : Fin (3 * m), (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = v).card = _
        omega
      rw [fd_monomial _ hsum]
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Show the signed sum over EO_D is ≡ 2 (mod 4), hence ≠ 0!
  let EO := Finset.univ.filter fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2
  let EO_odd := EO.filter fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1
  have hEO_odd_even : Even EO_odd.card := by
    apply card_even_of_fixedPointFree_invol EO_odd (fun O e => !O e)
    · intro O hO
      simp only [EO_odd, EO, Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
      refine ⟨fun v => ?_, ?_⟩
      · have hrev : mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 4 := by
          have hsp : ∀ e : E,
              (if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0) =
              (if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              by_cases hu : cptU σ e = v <;> by_cases hv : cptV hm σ e = v <;> simp [hOe, hu, hv]
          have hsum : (∑ e : E, ((if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0))) =
              ∑ e : E, ((if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0)) :=
            Finset.sum_congr rfl fun e _ => hsp e
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
          simp only [← Finset.card_filter] at hsum
          have hd := cpt_deg hm σ v
          change mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v =
            (Finset.univ.filter fun e => cptU σ e = v).card +
            (Finset.univ.filter fun e => cptV hm σ e = v).card at hsum
          omega
        have h1 : mOutDeg (cptU σ) (cptV hm σ) O v = 2 := hO.1 v
        change mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 2
        omega
      · have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset E)) (p := fun e => O e = true)
        have hEcard : (Finset.univ : Finset E).card = 6 * m := by
          simp only [Finset.card_univ, E, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          omega
        rw [hEcard] at htot
        have hnot : (Finset.univ.filter fun e : E => (!O e) = true) =
            Finset.univ.filter fun e : E => ¬ O e = true := by
          ext e; cases O e <;> simp
        rw [hnot]; omega
    · intro O _; funext e; simp
    · intro O _ h
      have := congrFun h (Sum.inl ⟨0, hn⟩)
      simp at this
  have hsign_sum :
      (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) =
      (EO.card : ℤ) - 2 * (EO_odd.card : ℤ) := by
    have hprod : ∀ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
        if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then -1 else 1 := by
      intro O
      have h1 : (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
          (-1 : ℤ) ^ (Finset.univ.filter fun e : E => O e = true).card := by
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [h1]
      rcases Nat.even_or_odd (Finset.univ.filter fun e : E => O e = true).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by omega, if_neg (by omega), pow_mul]; norm_num
      · rw [hk, if_pos (by omega), pow_add, pow_mul]; norm_num
    simp_rw [hprod]
    have hpart := (Finset.sum_filter_add_sum_filter_not EO
      (fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)
      (fun O => if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1)).symm
    rw [hpart]
    have h1 : (∑ O ∈ EO_odd, if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        -(EO_odd.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun O hO => if_pos (Finset.mem_filter.mp hO).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : (∑ O ∈ EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1),
        if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        ((EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun O hO => if_neg (Finset.mem_filter.mp hO).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_add := Finset.card_filter_add_card_filter_not
      (s := EO) (p := fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)
    change EO_odd.card + (EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)).card =
      EO.card at hcard_add
    rw [h1, h2]
    omega
  have hsum_ne : (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) ≠ 0 := by
    rw [hsign_sum]
    have hmod : EO.card % 4 = 2 := by simpa [EO, mCount] using cpt_eo_mod_four hm σ
    obtain ⟨k, hk⟩ := hEO_odd_even
    omega
  have hfd_ne : (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) ≠ 0 := by
    rw [hfd]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hsum_ne
  -- Extract a coloring with poly col ≠ 0
  have hex_col : ∃ col : Fin (3 * m) → Fin 3, poly col ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hfd_ne
    simp [hzero]
  obtain ⟨col, hcol⟩ := hex_col
  refine ⟨col, ?_, ?_⟩
  · intro k heq
    apply hcol
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl k))
    simp [cptU, cptV, heq]
  · intro i r₁ r₂ hne heq
    apply hcol
    have hcase : r₂ = nextFin (by decide) r₁ ∨ r₁ = nextFin (by decide) r₂ := by
      revert hne
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    rcases hcase with rfl | rfl
    · apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (i, r₁)))
      simp [cptU, cptV, heq]
    · apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (i, r₂)))
      simp [cptU, cptV, heq]

/-! ### Part 4: Reducing a cycle with classes of size ≥ 3 to `Fin (3 * m)` -/

private def cycAdj {V : Type*} (l : List V) (x y : V) : Prop :=
  ∃ i : Fin l.length, l[i.val] = x ∧ l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y

private lemma cycAdj_filter {V : Type*} (l : List V) (p : V → Bool) {x y : V}
    (hne : x ≠ y) (hxy : cycAdj l x y) (hx : p x = true) (hy : p y = true) :
    cycAdj (l.filter p) x y := by
  obtain ⟨⟨i, hi⟩, hxi, hyi⟩ := hxy
  by_cases hlt : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hlt] at hyi
    have hl : l = l.take i ++ [x, y] ++ l.drop (i + 2) := by
      have h1 := (List.take_append_drop i l).symm
      have hdrop : l.drop i = x :: y :: l.drop (i + 2) := by
        rw [← hxi, ← hyi]
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hlt]
      rw [hdrop] at h1
      simpa [List.append_assoc] using h1
    have hflt : l.filter p = (l.take i).filter p ++ [x, y] ++ (l.drop (i + 2)).filter p := by
      conv_lhs => rw [hl]
      simp [List.filter_append, hx, hy]
    let j := ((l.take i).filter p).length
    have hj1 : j < (l.filter p).length := by rw [hflt]; simp [j]
    have hj2 : j + 1 < (l.filter p).length := by rw [hflt]; simp [j]
    refine ⟨⟨j, hj1⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp [List.append_assoc]
    · simp only [Nat.mod_eq_of_lt hj2]
      simp only [hflt, j]
      simp [List.append_assoc]
  · have hi_last : i + 1 = l.length := by omega
    simp only [hi_last, Nat.mod_self] at hyi
    have hlen2 : 2 ≤ l.length := by
      by_contra hlt2
      have hi0 : i = 0 := by omega
      subst hi0
      exact hne (hxi.symm.trans hyi)
    have hl : l = [y] ++ (l.drop 1).take (l.length - 2) ++ [x] := by
      have h1 : l = l[0] :: l.drop 1 := by
        rw [← List.drop_eq_getElem_cons (by omega)]; simp
      have h2 : l.drop 1 = (l.drop 1).take (l.length - 2) ++ (l.drop 1).drop (l.length - 2) :=
        (List.take_append_drop _ _).symm
      have h3 : (l.drop 1).drop (l.length - 2) = [x] := by
        rw [List.drop_drop, show 1 + (l.length - 2) = i by omega]
        rw [List.drop_eq_getElem_cons hi, hxi]
        have : l.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [h3] at h2
      rw [hyi] at h1
      rw [h1, h2]
      simp
    have hflt : l.filter p = [y] ++ ((l.drop 1).take (l.length - 2)).filter p ++ [x] := by
      conv_lhs => rw [hl]
      simp [List.filter_append, hx, hy]
    let j := (l.filter p).length - 1
    have hflen : 2 ≤ (l.filter p).length := by rw [hflt]; simp
    refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp
    · have hjmod : (j + 1) % (l.filter p).length = 0 := by
        have : j + 1 = (l.filter p).length := by omega
        rw [this, Nat.mod_self]
      have h0 : (l.filter p)[(j + 1) % (l.filter p).length]'(Nat.mod_lt _ (by omega)) =
          (l.filter p)[0]'(by omega) := by
        congr 1
      rw [h0]
      simp [hflt]

private lemma mem_edges_consecutive_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) {x y : V} (h : s(x, y) ∈ w.edges) :
    ∃ l₁ l₂ : List V, w.support = l₁ ++ [x, y] ++ l₂ ∨ w.support = l₁ ++ [y, x] ++ l₂ := by
  induction w with
  | nil => simp at h
  | @cons u v z huv p ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨[], p.support.tail, Or.inl ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
      · refine ⟨[], p.support.tail, Or.inr ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
    · obtain ⟨l₁, l₂, hl⟩ := ih hmem
      refine ⟨u :: l₁, l₂, ?_⟩
      rw [Walk.support_cons]
      rcases hl with hl | hl
      · exact Or.inl (by rw [hl]; rfl)
      · exact Or.inr (by rw [hl]; rfl)

private lemma cycle_adj_imp_cycAdj_tail {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) {x y : V} (h : c.toSubgraph.Adj x y) :
    cycAdj c.support.tail x y ∨ cycAdj c.support.tail y x := by
  have he : s(x, y) ∈ c.edges := Walk.adj_toSubgraph_iff_mem_edges.mp h
  obtain ⟨l₁, l₂, hl⟩ := mem_edges_consecutive_support c he
  have hcons : c.support = u :: c.support.tail := (Walk.cons_tail_support c).symm
  have hne_tail : c.support.tail ≠ [] := by
    intro hnil
    have hlen : c.support.length = c.length + 1 := c.length_support
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [hcons, hnil] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hlast : c.support.tail.getLast hne_tail = u := by
    have h1 := c.getLast_support
    have h2 : c.support.getLast (Walk.support_ne_nil c) = c.support.tail.getLast hne_tail := by
      have hne1 : u :: c.support.tail ≠ [] := List.cons_ne_nil u c.support.tail
      have hgl : (u :: c.support.tail).getLast hne1 = c.support.tail.getLast hne_tail :=
        List.getLast_cons hne_tail
      rw [← hgl]
      congr 1
    rw [← h2, h1]
  have hpair : ∀ a b : V, c.support = l₁ ++ [a, b] ++ l₂ → cycAdj c.support.tail a b := by
    intro a b hab
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append] at hab
      rw [hcons] at hab
      rcases List.cons.inj hab with ⟨rfl, htail⟩
      have hlen : 1 ≤ c.support.tail.length := List.length_pos_of_ne_nil hne_tail
      refine ⟨⟨c.support.tail.length - 1, by omega⟩, ?_, ?_⟩
      · rw [← List.getLast_eq_getElem hne_tail, hlast]
      · have hmod : (c.support.tail.length - 1 + 1) % c.support.tail.length = 0 := by
          rw [Nat.sub_add_cancel hlen, Nat.mod_self]
        have h0 : c.support.tail[(c.support.tail.length - 1 + 1) % c.support.tail.length]'(Nat.mod_lt _ (by omega)) =
            c.support.tail[0]'(by omega) := by congr 1
        rw [h0]
        simp [htail]
    | cons w l₁' =>
      simp only [List.cons_append] at hab
      rw [hcons] at hab
      rcases List.cons.inj hab with ⟨_, htail⟩
      have hj1 : l₁'.length < c.support.tail.length := by rw [htail]; simp
      have hj2 : l₁'.length + 1 < c.support.tail.length := by rw [htail]; simp
      refine ⟨⟨l₁'.length, hj1⟩, ?_, ?_⟩
      · simp [htail, List.append_assoc]
      · simp only [Nat.mod_eq_of_lt hj2]; simp [htail, List.append_assoc]
  rcases hl with hl | hl
  · exact Or.inl (hpair x y hl)
  · exact Or.inr (hpair y x hl)

end OMA.P_opg_chords_H1

open OMA.P_opg_chords_H1 in
private theorem transversal_proof : OMA.P_opg_chords_single_attach.TransversalProp := by
  classical
  intro V ι _ _ G u c cls hc hcls
  -- Let L = c.support.tail (nodup list of all vertices of c)
  let L : List V := c.support.tail
  have hL_nodup : L.Nodup := hc.support_nodup
  have hL_finset : L.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, L]
    rw [← c.cons_tail_support, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  -- Distinct class labels appearing on the cycle
  let C : Finset ι := c.support.toFinset.image cls
  let m : ℕ := C.card
  have hm : 0 < m :=
    Finset.card_pos.mpr ⟨cls u, Finset.mem_image_of_mem cls (List.mem_toFinset.mpr c.start_mem_support)⟩
  let eC : Fin m ≃ C := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- For each class i : Fin m, pick a 3-element subset of vertices in that class
  have h3sub : ∀ i : Fin m, ∃ S : Finset V,
      S ⊆ c.support.toFinset.filter (fun y => cls y = (eC i).1) ∧ S.card = 3 := by
    intro i
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (eC i).2
    have hge := hcls x (List.mem_toFinset.mp hx)
    rw [hxi] at hge
    exact Finset.exists_subset_card_eq hge
  choose sub hsub_le hsub_card using h3sub
  -- Pick a bijection Fin 3 ≃ sub i for each i
  let eSub : ∀ i : Fin m, Fin 3 ≃ sub i := fun i =>
    (Fintype.equivFinOfCardEq (by simp [hsub_card i])).symm
  let U : Finset V := Finset.univ.biUnion sub
  have hsub_disj : Pairwise fun i j : Fin m => Disjoint (sub i) (sub j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have c1 := (Finset.mem_filter.mp (hsub_le i hxi)).2
    have c2 := (Finset.mem_filter.mp (hsub_le j hxj)).2
    exact hij (eC.injective (Subtype.ext (c1.symm.trans c2)))
  have hU_card : U.card = 3 * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hsub_disj hij)]
    simp [hsub_card]
    ring
  have hU_sub : U ⊆ L.toFinset := by
    intro x hx
    rw [hL_finset]
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hsub_le i hxi)).1
  -- Filter L to U: L' is Nodup, has length 3*m, and preserves cyclic adjacency
  let L' : List V := L.filter (fun x => decide (x ∈ U))
  have hL'_nodup : L'.Nodup := hL_nodup.filter _
  have hL'_finset : L'.toFinset = U := by
    ext x
    simp only [L', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hU_sub hx), hx⟩⟩
  have hL'_len : L'.length = 3 * m := by
    rw [← List.toFinset_card_of_nodup hL'_nodup, hL'_finset, hU_card]
  -- Index L' by Fin (3*m)
  let vert : Fin (3 * m) → V := fun k => L'[k.val]'(by omega)
  have hvert_inj : Function.Injective vert := by
    intro k₁ k₂ h
    have := (List.Nodup.getElem_inj_iff hL'_nodup).mp h
    exact Fin.ext this
  have hvert_mem : ∀ k : Fin (3 * m), vert k ∈ U := by
    intro k
    rw [← hL'_finset, List.mem_toFinset]
    exact List.getElem_mem _
  have hvert_surj : ∀ x ∈ U, ∃ k : Fin (3 * m), vert k = x := by
    intro x hx
    rw [← hL'_finset, List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, by omega⟩, rfl⟩
  -- Build permutation σ : Perm (Fin (3*m)) mapping triEquiv m (i, r) to the index of (eSub i r).1
  let fPos : Fin (3 * m) → Fin (3 * m) := fun t =>
    let p := (triEquiv m).symm t
    Classical.choose (hvert_surj (eSub p.1 p.2).1
      (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, (eSub p.1 p.2).2⟩))
  have hfPos_spec : ∀ t : Fin (3 * m),
      vert (fPos t) = (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1 :=
    fun t => Classical.choose_spec (hvert_surj (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1
      (Finset.mem_biUnion.mpr ⟨((triEquiv m).symm t).1, Finset.mem_univ _,
        (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).2⟩))
  have hfPos_inj : Function.Injective fPos := by
    intro t₁ t₂ h
    have hv : vert (fPos t₁) = vert (fPos t₂) := congrArg vert h
    rw [hfPos_spec t₁, hfPos_spec t₂] at hv
    have hi : ((triEquiv m).symm t₁).1 = ((triEquiv m).symm t₂).1 := by
      by_contra hne
      have hdisj : Disjoint (sub ((triEquiv m).symm t₁).1) (sub ((triEquiv m).symm t₂).1) :=
        hsub_disj hne
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (eSub _ _).2 (hv.symm ▸ (eSub _ _).2)
    have hr : ((triEquiv m).symm t₁).2 = ((triEquiv m).symm t₂).2 := by
      generalize hp1 : (triEquiv m).symm t₁ = p1 at hi hv
      generalize hp2 : (triEquiv m).symm t₂ = p2 at hi hv
      rcases p1 with ⟨i1, r1⟩
      rcases p2 with ⟨i2, r2⟩
      dsimp only at hi hv
      subst hi
      exact (eSub i1).injective (Subtype.ext hv)
    exact (triEquiv m).symm.injective (Prod.ext hi hr)
  let σ : Equiv.Perm (Fin (3 * m)) :=
    Equiv.ofBijective fPos (Finite.injective_iff_bijective.mp hfPos_inj)
  have hT_vert : ∀ i : Fin m, ∀ r : Fin 3, vert (T σ i r) = (eSub i r).1 := by
    intro i r
    simp only [T, σ, Equiv.ofBijective_apply]
    have hspec := hfPos_spec (triEquiv m (i, r))
    rw [Equiv.symm_apply_apply] at hspec
    exact hspec
  -- Obtain a proper 3-coloring of C_{3m} + m K_3!
  obtain ⟨col, hcol_cyc, hcol_tri⟩ := exists_proper_three_coloring hm σ
  -- Take A = {vert k | col k = 0}
  let A : Finset V := (Finset.univ.filter fun k : Fin (3 * m) => col k = 0).image vert
  refine ⟨A, ?_, ?_, ?_⟩
  · -- 1. Every a ∈ A lies in c.support
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mp (hL_finset ▸ hU_sub (hvert_mem k))
  · -- 2. Every x ∈ c.support has a unique representative a ∈ A with cls a = cls x
    intro x hx
    have hxC : cls x ∈ C := Finset.mem_image_of_mem cls (List.mem_toFinset.mpr hx)
    let i : Fin m := eC.symm ⟨cls x, hxC⟩
    -- On triple i, r ↦ col (T σ i r) is injective Fin 3 → Fin 3, hence surjective!
    have hinj_i : Function.Injective (fun r : Fin 3 => col (T σ i r)) := by
      intro r₁ r₂ h
      by_contra hne
      exact hcol_tri i r₁ r₂ hne h
    have hsurj_i : Function.Surjective (fun r : Fin 3 => col (T σ i r)) :=
      (Finite.injective_iff_surjective).mp hinj_i
    obtain ⟨r₀, hr₀⟩ := hsurj_i 0
    refine ⟨vert (T σ i r₀), ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨T σ i r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩, rfl⟩
    · rw [hT_vert]
      have hmem := hsub_le i (eSub i r₀).2
      have hci := (Finset.mem_filter.mp hmem).2
      have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
      exact hci.trans this
    · rintro a ⟨haA, hca⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haA
      have hk0 : col k = 0 := (Finset.mem_filter.mp hk).2
      have hkd : vert k = vert (T σ (decode σ k).1 (decode σ k).2) := by rw [T_decode]
      rw [hkd, hT_vert] at hca
      have hci := (Finset.mem_filter.mp (hsub_le (decode σ k).1 (eSub (decode σ k).1 (decode σ k).2).2)).2
      have heq_i : (decode σ k).1 = i := by
        apply eC.injective
        apply Subtype.ext
        have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
        exact hci.symm.trans (hca.trans this.symm)
      have heq_r : (decode σ k).2 = r₀ := by
        apply hinj_i
        have hk' : T σ i (decode σ k).2 = k := by rw [← heq_i, T_decode]
        dsimp only
        rw [hk', hk0]
        exact hr₀.symm
      have hk_eq : k = T σ i r₀ := by rw [← heq_i, ← heq_r, T_decode]
      rw [hk_eq]
  · -- 3. A is independent in c.toSubgraph
    intro x y hxy hxA hyA
    obtain ⟨kx, hkx, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨ky, hky, rfl⟩ := Finset.mem_image.mp hyA
    have hkx0 : col kx = 0 := (Finset.mem_filter.mp hkx).2
    have hky0 : col ky = 0 := (Finset.mem_filter.mp hky).2
    have hne_xy : vert kx ≠ vert ky := hxy.ne
    have hcadj := cycle_adj_imp_cycAdj_tail c hc hxy
    have hfilt : cycAdj L' (vert kx) (vert ky) ∨ cycAdj L' (vert ky) (vert kx) := by
      rcases hcadj with h | h
      · exact Or.inl (cycAdj_filter L _ hne_xy h
          (decide_eq_true (hvert_mem kx)) (decide_eq_true (hvert_mem ky)))
      · exact Or.inr (cycAdj_filter L _ hne_xy.symm h
          (decide_eq_true (hvert_mem ky)) (decide_eq_true (hvert_mem kx)))
    have hnext_eq : ∀ a b : Fin (3 * m), cycAdj L' (vert a) (vert b) → b = nextFin (by omega) a := by
      intro a b ⟨⟨j, hj⟩, hja, hjb⟩
      have ha : j = a.val := (List.Nodup.getElem_inj_iff hL'_nodup).mp hja
      have hb : (j + 1) % L'.length = b.val := (List.Nodup.getElem_inj_iff hL'_nodup).mp hjb
      ext
      simp only [nextFin, ← hb, ha, hL'_len]
    rcases hfilt with h | h
    · have hEq := hnext_eq kx ky h
      rw [hEq] at hky0
      exact hcol_cyc kx (hkx0.trans hky0.symm)
    · have hEq := hnext_eq ky kx h
      rw [hEq] at hkx0
      exact hcol_cyc ky (hky0.trans hkx0.symm)
end TransversalProof

section ParityProof

/-!
# Proof of `opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H2`: Thomassen's Path-Rotation Parity Lemma

Proves that if `c` is a spanning cycle of a finite simple graph `G`, `B` is an independent set
containing the base vertex `a` such that every edge disjoint from `B` lies on `c`, and every
vertex outside `B` having a neighbor in `B` has odd degree in `G`, then there exists a second
spanning cycle `d` through the prescribed edge `(a, c.snd)` with `d.toSubgraph ≠ c.toSubgraph`.

Proof outline:
1. Parametrize `c` by an injective map `f₀ : Fin n → V` (`n = c.length ≥ 3`) with `f₀ 0 = a`,
   `f₀ 1 = c.snd`.
2. Consider the finite type `PSet` of spanning paths `f : Fin n → V` starting with `f 0 = a`,
   `f 1 = c.snd`. Counting edges touching the independent set `B ∩ S` shows that every `f ∈ PSet`
   ends at `f (n - 1) ∉ B` and uses every edge of `c` disjoint from `B`. Consequently every
   neighbor of `f (n - 1)` other than `f (n - 2)` lies in `B`, so `Odd (G.degree (f (n - 1)))`.
3. Equip `PSet` with the Pósa rotation graph `posaGraph` (reversing the suffix after any neighbor
   `f k` of `f (n - 1)` with `1 ≤ k < n - 2`). Then
   `posaGraph.degree f + 1 + (if G.Adj (f (n-1)) a then 1 else 0) = G.degree (f (n - 1))`,
   so `Odd (posaGraph.degree f) ↔ G.Adj (f (n - 1)) a`.
4. By the handshaking lemma (`SimpleGraph.even_card_odd_degree_vertices`), the number of closing
   paths is even; since `f₀` is one, there is a second closing path `f₁ ≠ f₀`, yielding a second
   spanning cycle `d` through `(a, c.snd)` with `d.toSubgraph ≠ c.toSubgraph`.
-/

namespace OMA_ThomassenH2

open SimpleGraph Finset

section CycleParam

variable {V : Type} {G : SimpleGraph V}

private lemma mem_edges_iff_exists_getVert {u v : V} (w : G.Walk u v) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ k : ℕ, k < w.length ∧ e = s(w.getVert k, w.getVert (k + 1)) := by
  induction w with
  | nil => simp
  | @cons x y z hxy p ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp [Walk.getVert]⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, by simp [Walk.getVert]⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp [Walk.getVert])
      | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, by simp [Walk.getVert]⟩

private lemma getVert_eq_support_getElem {u v : V} (w : G.Walk u v) {k : ℕ} (hk : k ≤ w.length) :
    w.getVert k = w.support[k]'(by rw [Walk.length_support]; omega) := by
  induction w generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; rfl
  | @cons x y z hxy p ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Walk.length_cons] at hk
      exact ih (Nat.le_of_succ_le_succ hk)

private lemma getVert_one_eq_snd {u v : V} (w : G.Walk u v) (hw : 1 ≤ w.length) :
    w.getVert 1 = w.snd := by
  cases w with
  | nil => simp at hw
  | cons h p => rfl

private lemma cycle_getVert_inj {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length => c.getVert i.val) := by
  have hc3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have htail : ∀ i : Fin c.length,
      c.getVert i.val = c.support.tail[(if i.val = 0 then c.length - 1 else i.val - 1)]'(by rw [hlen]; split_ifs <;> omega) := by
    intro i
    have hsup : ∀ k : ℕ, (hk : k < c.length) →
        c.support.tail[k]'(by rw [hlen]; exact hk) = c.getVert (k + 1) := by
      intro k hk
      rw [getVert_eq_support_getElem c (by omega)]
      simp [List.getElem_tail]
    by_cases hi : i.val = 0
    · simp only [if_pos hi]
      rw [hsup (c.length - 1) (by omega)]
      rw [show c.length - 1 + 1 = c.length by omega,
        c.getVert_length, hi, c.getVert_zero]
    · simp only [if_neg hi]
      rw [hsup (i.val - 1) (by omega), show i.val - 1 + 1 = i.val by omega]
  intro i j hij
  dsimp only at hij
  rw [htail i, htail j, List.Nodup.getElem_inj_iff hnodup] at hij
  ext
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · omega
  · simp only [if_pos hi, if_neg hj] at hij; omega
  · simp only [if_neg hi, if_pos hj] at hij; omega
  · simp only [if_neg hi, if_neg hj] at hij; omega

end CycleParam

section BuildCycle

variable {V : Type} {G : SimpleGraph V}

/-- Build a walk from `f (n - 1 - m)` to `a` following `f → ... → f (n-1) → a`. -/
private def walkToEnd {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) :
    (m : ℕ) → (hm : m < n) → G.Walk (f ⟨n - 1 - m, by omega⟩) a
  | 0, _ => Walk.cons hclose Walk.nil
  | m + 1, hm =>
    have hstep : G.Adj (f ⟨n - 1 - (m + 1), by omega⟩) (f ⟨n - 1 - m, by omega⟩) := by
      have h := hadj ⟨n - 1 - (m + 1), by omega⟩
      convert h using 2
      ext; dsimp; omega
    Walk.cons hstep (walkToEnd hn a f hadj hclose m (by omega))

private lemma walkToEnd_length {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkToEnd, ih]

private lemma walkToEnd_support {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).support =
      (List.ofFn fun j : Fin (m + 1) => f ⟨n - 1 - m + j.val, by omega⟩) ++ [a] := by
  induction m with
  | zero =>
    simp only [walkToEnd, Walk.support_cons, Walk.support_nil, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, add_zero, List.cons_append, List.nil_append]
  | succ m ih =>
    simp only [walkToEnd, Walk.support_cons, ih (by omega)]
    conv_rhs => rw [List.ofFn_succ, List.cons_append]
    refine congrArg₂ List.cons rfl (congrArg (· ++ [a]) ?_)
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_ofFn]
    exact congrArg f (Fin.ext (by dsimp; omega))

private lemma walkToEnd_edges {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).edges =
      (List.ofFn fun j : Fin m => s(f ⟨n - 1 - m + j.val, by omega⟩, f ⟨n - 1 - m + j.val + 1, by omega⟩)) ++
        [s(f ⟨n - 1, by omega⟩, a)] := by
  induction m with
  | zero => simp [walkToEnd]
  | succ m ih =>
    simp only [walkToEnd, Walk.edges_cons, ih (by omega)]
    rw [List.ofFn_succ, List.cons_append]
    refine congrArg₂ List.cons
      (congrArg₂ (fun u v => s(u, v))
        rfl
        (congrArg f (Fin.ext (by dsimp; omega))))
      (congrArg (· ++ [s(f ⟨n - 1, by omega⟩, a)]) ?_)
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_ofFn]
    exact congrArg₂ (fun u v => s(u, v))
      (congrArg f (Fin.ext (by dsimp; omega)))
      (congrArg f (Fin.ext (by dsimp; omega)))

end BuildCycle

section PosaRotation

variable {V : Type}

/-- Pósa suffix-reversal function on `Fin n → V` at index `k`. -/
private def rotFn {n : ℕ} (f : Fin n → V) (k : ℕ) (i : Fin n) : V :=
  if h : i.val ≤ k then f i else f ⟨n + k - i.val, by omega⟩

private lemma rotFn_invol {n : ℕ} (f : Fin n → V) {k : ℕ} (_hk : k < n) :
    rotFn (rotFn f k) k = f := by
  funext i
  dsimp only [rotFn]
  by_cases hi : i.val ≤ k
  · simp [hi]
  · have hj : ¬ (n + k - i.val ≤ k) := by omega
    simp only [dif_neg hi, dif_neg hj]
    exact congrArg f (Fin.ext (by dsimp; omega))

private lemma rotFn_inj {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) {k : ℕ} (_hk : k < n) :
    Function.Injective (rotFn f k) := by
  intro i j hij
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · simp only [rotFn, dif_pos hi, dif_pos hj] at hij; exact hf hij
  · exfalso
    simp only [rotFn, dif_pos hi, dif_neg hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this; omega
  · exfalso
    simp only [rotFn, dif_neg hi, dif_pos hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this; omega
  · simp only [rotFn, dif_neg hi, dif_neg hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this
    exact Fin.ext (by omega)

private lemma sym2_adj_fin_inj {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin (n - 1) => s(f ⟨i.val, by omega⟩, f ⟨i.val + 1, by omega⟩)) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (hf h1))
  · have e1 := congrArg Fin.val (hf h1)
    have e2 := congrArg Fin.val (hf h2)
    dsimp at e1 e2; omega

private lemma sym2_cycle_fin_inj {n : ℕ} (hn : 3 ≤ n) {f : Fin n → V} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin n => s(f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hf h1
  · have e1 := congrArg Fin.val (hf h1)
    have e2 := congrArg Fin.val (hf h2)
    dsimp at e1 e2
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
    · have hj' : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi] at e2; rw [hj', Nat.mod_self] at e1; omega
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
    · omega

variable [DecidableEq V]

/-- Spanning paths `f : Fin n → V` in `G` covering `S` and starting with `a → b`. -/
private abbrev PSet (G : SimpleGraph V) (S : Finset V) (n : ℕ) (hn : 3 ≤ n) (a b : V) :=
  { f : Fin n → V //
    Function.Injective f ∧
    (∀ i, f i ∈ S) ∧
    f ⟨0, by omega⟩ = a ∧
    f ⟨1, by omega⟩ = b ∧
    (∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) }

private lemma pset_image {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n) (f : PSet G S n hn a b) :
    Finset.univ.image f.1 = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact f.2.2.1 i
  · rw [Finset.card_image_of_injective _ f.2.1, Finset.card_univ, Fintype.card_fin, hScard]

private lemma pset_surj {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n) (f : PSet G S n hn a b) {x : V} (hx : x ∈ S) :
    ∃ i : Fin n, f.1 i = x := by
  rw [← pset_image hScard f] at hx
  rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
  exact ⟨i, rfl⟩

/-- Pósa rotation of a spanning path `f ∈ PSet` at index `k` (`1 ≤ k < n - 2`). -/
private def rotP {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (f : PSet G S n hn a b) (k : Fin n) (hk1 : 1 ≤ k.val) (hk2 : k.val + 2 < n)
    (hadj : G.Adj (f.1 ⟨n - 1, by omega⟩) (f.1 k)) : PSet G S n hn a b :=
  ⟨rotFn f.1 k.val,
    rotFn_inj f.2.1 k.isLt,
    fun i => by dsimp only [rotFn]; split_ifs <;> exact f.2.2.1 _,
    by dsimp only [rotFn]; rw [dif_pos (by omega)]; exact f.2.2.2.1,
    by dsimp only [rotFn]; rw [dif_pos (by omega)]; exact f.2.2.2.2.1,
    fun i => by
      dsimp only [rotFn]
      by_cases h1 : i.val + 1 ≤ k.val
      · have h0 : i.val ≤ k.val := by omega
        rw [dif_pos h0, dif_pos h1]; exact f.2.2.2.2.2 i
      · by_cases h0 : i.val ≤ k.val
        · have hik : i.val = k.val := by omega
          rw [dif_pos h0, dif_neg h1]
          have hL : f.1 ⟨i.val, by omega⟩ = f.1 k := congrArg f.1 (Fin.ext hik)
          have hR : f.1 ⟨n + k.val - (i.val + 1), by omega⟩ = f.1 ⟨n - 1, by omega⟩ :=
            congrArg f.1 (Fin.ext (by dsimp; omega))
          rw [hL, hR]; exact hadj.symm
        · rw [dif_neg h0, dif_neg h1]
          have hstep := f.2.2.2.2.2 ⟨n + k.val - (i.val + 1), by omega⟩
          have hL : f.1 ⟨n + k.val - i.val, by omega⟩ = f.1 ⟨n + k.val - (i.val + 1) + 1, by omega⟩ :=
            congrArg f.1 (Fin.ext (by dsimp; omega))
          rw [hL]; exact hstep.symm⟩

/-- Pósa rotation graph on `PSet`. -/
private def posaGraph (G : SimpleGraph V) (S : Finset V) (n : ℕ) (hn : 3 ≤ n) (a b : V) :
    SimpleGraph (PSet G S n hn a b) where
  Adj f g := ∃ k : Fin n, 1 ≤ k.val ∧ k.val + 2 < n ∧
    G.Adj (f.1 ⟨n - 1, by omega⟩) (f.1 k) ∧ g.1 = rotFn f.1 k.val
  symm := ⟨fun f g h => by
    rcases h with ⟨k, hk1, hk2, hadj, hg⟩
    refine ⟨k, hk1, hk2, ?_, ?_⟩
    · rw [hg]; dsimp only [rotFn]
      rw [dif_neg (by omega), dif_pos (le_refl k.val)]
      have hL : f.1 ⟨n + k.val - (n - 1), by omega⟩ = f.1 ⟨k.val + 1, by omega⟩ :=
        congrArg f.1 (Fin.ext (by dsimp; omega))
      rw [hL]
      exact (f.2.2.2.2.2 ⟨k.val, by omega⟩).symm
    · rw [hg, rotFn_invol f.1 k.isLt]⟩
  loopless := ⟨fun f h => by
    rcases h with ⟨k, -, hk2, -, heq⟩
    have hlast := congrFun heq ⟨n - 1, by omega⟩
    dsimp only [rotFn] at hlast
    rw [dif_neg (by omega)] at hlast
    have hfin := congrArg Fin.val (f.2.1 hlast)
    dsimp at hfin; omega⟩

/-- Every spanning path `f ∈ PSet` has endpoint outside `B` and odd degree in `G`. -/
private lemma path_endpoint_odd_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {c : G.Walk a a}
    (f₀ : Fin n → V) (hf₀_inj : Function.Injective f₀)
    (hf₀_mem : ∀ i, f₀ i ∈ S) (hf₀_surj : ∀ x ∈ S, ∃ i, f₀ i = x)
    (hScard : S.card = n)
    (hf₀_cyc_adj : ∀ i : Fin n, G.Adj (f₀ i) (f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (B : Finset V) (haB : a ∈ B)
    (hBind : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x))
    (f : PSet G S n hn a b) :
    Odd (G.degree (f.1 ⟨n - 1, by omega⟩)) := by
  set B₀ : Finset V := B ∩ S
  have hB₀_card_bij : ∀ (g : Fin n → V), Function.Injective g → (∀ i, g i ∈ S) →
      (∀ x ∈ S, ∃ i, g i = x) → (Finset.univ.filter fun i : Fin n => g i ∈ B).card = B₀.card := by
    intro g hginj hgmem hgsurj
    have hbij : ((Finset.univ.filter fun i : Fin n => g i ∈ B).image g) = B₀ := by
      ext x
      simp only [B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨i, hiB, rfl⟩; exact ⟨hiB, hgmem i⟩
      · rintro ⟨hxB, hxS⟩; obtain ⟨i, rfl⟩ := hgsurj x hxS; exact ⟨i, hxB, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ hginj]
  let offC : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    f₀ i ∉ B ∧ f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∉ B
  let Eoff : Finset (Sym2 V) := offC.image fun i =>
    s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
  have hoffC_sum : offC.card + 2 * B₀.card = n := by
    let nextFin : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp
          have hilt := i.isLt
          by_cases hlt : i.val + 1 < n
          · have hinner : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
            rw [hinner, show i.val + 1 + n - 1 = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
          · have hi : i.val + 1 = n := by omega
            have hinner : (i.val + 1) % n = 0 := by rw [hi, Nat.mod_self]
            rw [hinner, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          ext; dsimp
          have hilt := i.isLt
          by_cases hi0 : i.val = 0
          · have hinner : (i.val + n - 1) % n = n - 1 := by
              rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show n - 1 + 1 = n by omega, Nat.mod_self, hi0]
          · have hinner : (i.val + n - 1) % n = i.val - 1 := by
              rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hilt] }
    have hpt : ∀ i : Fin n,
        (if f₀ i ∉ B ∧ f₀ (nextFin i) ∉ B then (1 : ℕ) else 0) +
        (if f₀ i ∈ B then 1 else 0) +
        (if f₀ (nextFin i) ∈ B then 1 else 0) = 1 := by
      intro i
      by_cases h1 : f₀ i ∈ B
      · have h2 : f₀ (nextFin i) ∉ B := hBind (hf₀_cyc_adj i) h1
        simp [h1, h2]
      · by_cases h2 : f₀ (nextFin i) ∈ B <;> simp [h1, h2]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have h1 : (Finset.univ.filter fun i : Fin n => f₀ i ∈ B).card = B₀.card :=
      hB₀_card_bij f₀ hf₀_inj hf₀_mem hf₀_surj
    have h2 : (Finset.univ.filter fun i : Fin n => f₀ (nextFin i) ∈ B).card = B₀.card := by
      have heq : (Finset.univ.filter fun i : Fin n => f₀ (nextFin i) ∈ B).card =
          (Finset.univ.filter fun j : Fin n => f₀ j ∈ B).card := by
        apply Finset.card_bij (fun i _ => nextFin i)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact nextFin.injective h
        · intro j hj; refine ⟨nextFin.symm j, ?_, nextFin.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [nextFin.apply_symm_apply]
      rw [heq, h1]
    have h3 : (Finset.univ.filter fun i : Fin n => f₀ i ∉ B ∧ f₀ (nextFin i) ∉ B).card = offC.card := rfl
    rw [h3, h1, h2] at hsum; omega
  let offF : Finset (Fin (n - 1)) := Finset.univ.filter fun i : Fin (n - 1) =>
    f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B
  let Ef : Finset (Sym2 V) := offF.image fun i =>
    s(f.1 ⟨i.val, by omega⟩, f.1 ⟨i.val + 1, by omega⟩)
  have hEf_sub : Ef ⊆ Eoff := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    simp only [offF, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcadj : c.toSubgraph.Adj (f.1 ⟨i.val, by omega⟩) (f.1 ⟨i.val + 1, by omega⟩) :=
      hbase (f.2.2.2.2.2 i) hi.1 hi.2
    obtain ⟨j, hj⟩ := (hc_adj_iff _ _).mp hcadj
    refine Finset.mem_image.mpr ⟨j, ?_, hj.symm⟩
    simp only [offC, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hi.1, h2 ▸ hi.2⟩
    · exact ⟨h2 ▸ hi.2, h1 ▸ hi.1⟩
  have hoffF_sum : offF.card + 2 * B₀.card = n + (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) := by
    have hpt : ∀ i : Fin (n - 1),
        (if f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B then (1 : ℕ) else 0) +
        (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) +
        (if f.1 ⟨i.val + 1, by omega⟩ ∈ B then 1 else 0) = 1 := by
      intro i
      by_cases h1 : f.1 ⟨i.val, by omega⟩ ∈ B
      · have h2 : f.1 ⟨i.val + 1, by omega⟩ ∉ B := hBind (f.2.2.2.2.2 i) h1
        simp [h1, h2]
      · by_cases h2 : f.1 ⟨i.val + 1, by omega⟩ ∈ B <;> simp [h1, h2]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n - 1)))) rfl (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have hB_tot : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) = B₀.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact hB₀_card_bij f.1 f.2.1 f.2.2.1 (fun x hx => pset_surj hScard f hx)
    have hsplit_last : (Finset.univ.filter fun i : Fin (n - 1) => f.1 ⟨i.val, by omega⟩ ∈ B).card +
        (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) = B₀.card := by
      rw [← hB_tot]
      have hcast : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
          (∑ i : Fin (n - 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0)) +
            (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) := by
        have := Fin.sum_univ_castSucc (n := n - 1)
          (fun i : Fin ((n - 1) + 1) => if f.1 ⟨i.val, by omega⟩ ∈ B then (1 : ℕ) else 0)
        have hlhs : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
            ∑ i : Fin ((n - 1) + 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => ?_)
          exact congrArg (fun k => if f.1 k ∈ B then (1 : ℕ) else 0) (Fin.ext (by simp [finCongr]))
        rw [hlhs, this]; rfl
      rw [hcast, Finset.sum_boole, Nat.cast_id]
    have hsplit_first : (Finset.univ.filter fun i : Fin (n - 1) => f.1 ⟨i.val + 1, by omega⟩ ∈ B).card + 1 =
        B₀.card := by
      rw [← hB_tot]
      have hsucc : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
          (if f.1 ⟨0, by omega⟩ ∈ B then 1 else 0) +
            ∑ i : Fin (n - 1), (if f.1 ⟨i.val + 1, by omega⟩ ∈ B then 1 else 0) := by
        have := Fin.sum_univ_succ (n := n - 1)
          (fun i : Fin ((n - 1) + 1) => if f.1 ⟨i.val, by omega⟩ ∈ B then (1 : ℕ) else 0)
        have hlhs : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
            ∑ i : Fin ((n - 1) + 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => ?_)
          exact congrArg (fun k => if f.1 k ∈ B then (1 : ℕ) else 0) (Fin.ext (by simp [finCongr]))
        rw [hlhs, this]; rfl
      rw [hsucc, f.2.2.2.1, if_pos haB, Finset.sum_boole, Nat.cast_id]; omega
    have h3 : (Finset.univ.filter fun i : Fin (n - 1) =>
        f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B).card = offF.card := rfl
    rw [h3] at hsum; omega
  have hEf_card : Ef.card = offF.card :=
    Finset.card_image_of_injective _ (sym2_adj_fin_inj f.2.1)
  have hEoff_card : Eoff.card = offC.card :=
    Finset.card_image_of_injective _ (sym2_cycle_fin_inj hn hf₀_inj)
  have hle : offF.card ≤ offC.card := by
    rw [← hEf_card, ← hEoff_card]; exact Finset.card_le_card hEf_sub
  have hend_notB : f.1 ⟨n - 1, by omega⟩ ∉ B := by
    intro hmem; simp only [if_pos hmem] at hoffF_sum; omega
  have hEf_eq : Ef = Eoff := Finset.eq_of_subset_of_card_le hEf_sub (by
    rw [hEf_card, hEoff_card]; simp only [if_neg hend_notB] at hoffF_sum; omega)
  set x := f.1 ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := hf₀_surj x (f.2.2.1 ⟨n - 1, by omega⟩)
  let w1 := f₀ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let w2 := f₀ ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hw1_adj : G.Adj x w1 := by rw [← hj]; exact hf₀_cyc_adj j
  have hw2_adj : G.Adj x w2 := by
    rw [← hj]
    have hstep := hf₀_cyc_adj ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ((j.val + n - 1) % n + 1) % n = j.val := by
      have hjlt := j.isLt
      by_cases hj0 : j.val = 0
      · have hinner : (j.val + n - 1) % n = n - 1 := by
          rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hinner, show n - 1 + 1 = n by omega, Nat.mod_self, hj0]
      · have hinner : (j.val + n - 1) % n = j.val - 1 := by
          rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hinner, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hjlt]
    have heq : f₀ ⟨((j.val + n - 1) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ = f₀ j := by
      congr 1; ext; exact hmod
    rw [heq] at hstep; exact hstep.symm
  have hw12_ne : w1 ≠ w2 := fun heq => by
    have hfin := congrArg Fin.val (hf₀_inj heq); dsimp at hfin
    have hjlt := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · by_cases hjl : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hjl, show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hfin; omega
      · have hjeq : j.val + 1 = n := by omega
        rw [hjeq, Nat.mod_self, show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hfin; omega
  have hnb_ne : ∃ w : V, G.Adj x w ∧ w ≠ f.1 ⟨n - 2, by omega⟩ := by
    by_cases h1 : w1 = f.1 ⟨n - 2, by omega⟩
    · exact ⟨w2, hw2_adj, fun h2 => hw12_ne (h1.trans h2.symm)⟩
    · exact ⟨w1, hw1_adj, h1⟩
  obtain ⟨w, hxw, hw_ne⟩ := hnb_ne
  have hwB : w ∈ B := by
    by_contra hw_notB
    have hcadj : c.toSubgraph.Adj x w := hbase hxw hend_notB hw_notB
    obtain ⟨k, hk⟩ := (hc_adj_iff x w).mp hcadj
    have hmem : s(x, w) ∈ Eoff := by
      refine Finset.mem_image.mpr ⟨k, ?_, hk.symm⟩
      simp only [offC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Sym2.eq_iff] at hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hend_notB, h2 ▸ hw_notB⟩
      · exact ⟨h2 ▸ hw_notB, h1 ▸ hend_notB⟩
    rw [← hEf_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (f.2.1 h1); dsimp at this; omega
    · have he1 := congrArg Fin.val (f.2.1 h2); dsimp at he1
      apply hw_ne; exact h1.symm.trans (congrArg f.1 (Fin.ext (by dsimp; omega)))
  exact hodd x hend_notB ⟨w, hwB, hxw⟩

open Classical in
/-- Degree parity in the Pósa rotation graph: `Odd (H.degree f) ↔ G.Adj (f (n-1)) a`. -/
private lemma posa_degree_odd_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n)
    (hspan : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (f : PSet G S n hn a b)
    (hGodd : Odd (G.degree (f.1 ⟨n - 1, by omega⟩))) :
    Odd ((posaGraph G S n hn a b).degree f) ↔ G.Adj (f.1 ⟨n - 1, by omega⟩) a := by
  let H := posaGraph G S n hn a b
  set x := f.1 ⟨n - 1, by omega⟩
  set prev := f.1 ⟨n - 2, by omega⟩
  let Rem : Finset V := (G.neighborFinset x).filter fun w => w ≠ prev ∧ w ≠ a
  have hH_card : H.degree f = Rem.card := by
    rw [← H.card_neighborFinset_eq_degree]
    symm
    let idxOf : (w : V) → w ∈ Rem → Fin n := fun w hw =>
      Classical.choose (pset_surj hScard f (hspan ((G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1)).2)
    have hidx_eq : ∀ w (hw : w ∈ Rem), f.1 (idxOf w hw) = w := fun w hw =>
      Classical.choose_spec (pset_surj hScard f (hspan ((G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1)).2)
    have hidx_ge1 : ∀ w (hw : w ∈ Rem), 1 ≤ (idxOf w hw).val := fun w hw => by
      by_contra h0; push Not at h0
      have hk0 : idxOf w hw = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact (Finset.mem_filter.mp hw).2.2 (by rw [← hidx_eq w hw, hk0, f.2.2.2.1])
    have hidx_lt : ∀ w (hw : w ∈ Rem), (idxOf w hw).val + 2 < n := fun w hw => by
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1
      have hne : w ≠ prev ∧ w ≠ a := (Finset.mem_filter.mp hw).2
      by_contra hge; push Not at hge
      by_cases h1 : (idxOf w hw).val = n - 1
      · have hkl : idxOf w hw = ⟨n - 1, by omega⟩ := Fin.ext h1
        exact G.ne_of_adj hxw ((congrArg f.1 hkl).symm.trans (hidx_eq w hw))
      · have hlt := (idxOf w hw).isLt
        have hkp : idxOf w hw = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hne.1 ((hidx_eq w hw).symm.trans (congrArg f.1 hkp))
    apply Finset.card_bij (fun w hw =>
      rotP f (idxOf w hw) (hidx_ge1 w hw) (hidx_lt w hw)
        (by rw [hidx_eq w hw]; exact (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1))
    · intro w hw
      rw [H.mem_neighborFinset]
      exact ⟨idxOf w hw, hidx_ge1 w hw, hidx_lt w hw,
        by rw [hidx_eq w hw]; exact (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1, rfl⟩
    · intro w1 hw1 w2 hw2 heq
      have hlast := congrFun (congrArg Subtype.val heq) ⟨n - 1, by omega⟩
      dsimp only [rotP, rotFn] at hlast
      rw [dif_neg (by have := hidx_lt w1 hw1; omega), dif_neg (by have := hidx_lt w2 hw2; omega)] at hlast
      have hfin := congrArg Fin.val (f.2.1 hlast); dsimp at hfin
      rw [← hidx_eq w1 hw1, ← hidx_eq w2 hw2]
      exact congrArg f.1 (Fin.ext (by omega))
    · intro g hg
      rw [H.mem_neighborFinset] at hg
      obtain ⟨k, hk1, hk2, hadj, hgeq⟩ := hg
      have hw_mem : f.1 k ∈ Rem := by
        simp only [Rem, Finset.mem_filter, G.mem_neighborFinset]
        refine ⟨hadj, fun hp => ?_, fun ha => ?_⟩
        · have := congrArg Fin.val (f.2.1 hp); dsimp at this; omega
        · have := congrArg Fin.val (f.2.1 (ha.trans f.2.2.2.1.symm)); dsimp at this; omega
      refine ⟨f.1 k, hw_mem, Subtype.ext ?_⟩
      have hkeq : idxOf (f.1 k) hw_mem = k := f.2.1 (hidx_eq (f.1 k) hw_mem)
      dsimp only [rotP]; rw [hkeq, hgeq]
  have hprev_mem : prev ∈ G.neighborFinset x := by
    rw [G.mem_neighborFinset]
    have hstep := f.2.2.2.2.2 ⟨n - 2, by omega⟩
    have hx_eq : f.1 ⟨n - 2 + 1, by omega⟩ = x := congrArg f.1 (Fin.ext (by dsimp; omega))
    exact (hx_eq ▸ hstep).symm
  have hprev_ne_a : prev ≠ a := fun h => by
    have := congrArg Fin.val (f.2.1 (h.trans f.2.2.2.1.symm)); dsimp at this; omega
  have hdeg_split : Rem.card + 1 + (if G.Adj x a then 1 else 0) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    by_cases hxa : G.Adj x a
    · have ha_mem : a ∈ G.neighborFinset x := (G.mem_neighborFinset x a).mpr hxa
      have hrem_eq : Rem = ((G.neighborFinset x).erase prev).erase a := by
        ext w; simp only [Rem, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [if_pos hxa, hrem_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hprev_ne_a.symm, ha_mem⟩),
        Finset.card_erase_of_mem hprev_mem]
      have h2 : 2 ≤ (G.neighborFinset x).card := by
        have hsub : ({prev, a} : Finset V) ⊆ G.neighborFinset x := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact hprev_mem; exact ha_mem
        have hcard2 : ({prev, a} : Finset V).card = 2 := Finset.card_pair hprev_ne_a
        exact hcard2 ▸ Finset.card_le_card hsub
      omega
    · have ha_nmem : a ∉ G.neighborFinset x := fun h => hxa ((G.mem_neighborFinset x a).mp h)
      have hrem_eq : Rem = (G.neighborFinset x).erase prev := by
        ext w; simp only [Rem, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hw, h1, _⟩ => ⟨h1, hw⟩, fun ⟨h1, hw⟩ => ⟨hw, h1, fun h => ha_nmem (h ▸ hw)⟩⟩
      rw [if_neg hxa, hrem_eq, Finset.card_erase_of_mem hprev_mem]
      have h1 : 1 ≤ (G.neighborFinset x).card := Finset.card_pos.mpr ⟨prev, hprev_mem⟩
      omega
  rw [show (posaGraph G S n hn a b).degree f = Rem.card from hH_card]
  by_cases hxa : G.Adj x a
  · simp only [if_pos hxa] at hdeg_split
    constructor
    · intro _; exact hxa
    · intro _; obtain ⟨k, hk⟩ := hGodd; exact ⟨k - 1, by omega⟩
  · simp only [if_neg hxa] at hdeg_split
    constructor
    · intro hRodd; obtain ⟨k, hk⟩ := hGodd; obtain ⟨m, hm⟩ := hRodd; omega
    · intro h; exact absurd h hxa

/-- Build a spanning cycle `d : G.Walk a a` from a closing path `f₁ ≠ f₀` and prove `d.toSubgraph ≠ c.toSubgraph`. -/
private lemma cycle_of_closing_path (G : SimpleGraph V)
    {a b : V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {c : G.Walk a a}
    (f₀ : Fin n → V) (hf₀_inj : Function.Injective f₀)
    (hf₀_zero : f₀ ⟨0, by omega⟩ = a) (hf₀_one : f₀ ⟨1, by omega⟩ = b)
    (hScard : S.card = n)
    (hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (f₁ : PSet G S n hn a b) (hf₁_close : G.Adj (f₁.1 ⟨n - 1, by omega⟩) a)
    (hf₁_ne : f₁.1 ≠ f₀) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = S ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  let d0 : G.Walk (f₁.1 ⟨n - 1 - (n - 1), by omega⟩) a :=
    walkToEnd hn a f₁.1 f₁.2.2.2.2.2 hf₁_close (n - 1) (by omega)
  have hstart : f₁.1 ⟨n - 1 - (n - 1), by omega⟩ = a :=
    (congrArg f₁.1 (Fin.ext (by dsimp; omega))).trans f₁.2.2.2.1
  let d : G.Walk a a := d0.copy hstart rfl
  have hd_len : d.length = n := by
    simp only [d, Walk.length_copy, d0, walkToEnd_length]; omega
  have hd_sup : d.support = (List.ofFn f₁.1) ++ [a] := by
    simp only [d, Walk.support_copy, d0, walkToEnd_support]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact congrArg f₁.1 (Fin.ext (by dsimp; omega))
  have hd_edges : d.edges =
      (List.ofFn fun j : Fin (n - 1) => s(f₁.1 ⟨j.val, by omega⟩, f₁.1 ⟨j.val + 1, by omega⟩)) ++
        [s(f₁.1 ⟨n - 1, by omega⟩, a)] := by
    simp only [d, Walk.edges_copy, d0, walkToEnd_edges]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact congrArg₂ (fun u v => s(u, v))
        (congrArg f₁.1 (Fin.ext (by dsimp; omega)))
        (congrArg f₁.1 (Fin.ext (by dsimp; omega)))
  have hd_edge_iff : ∀ x y : V, d.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₁.1 i, f₁.1 ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro x y
    rw [Walk.adj_toSubgraph_iff_mem_edges, hd_edges, List.mem_append, List.mem_ofFn, List.mem_singleton]
    constructor
    · rintro (⟨j, hj⟩ | hlast)
      · refine ⟨⟨j.val, by omega⟩, hj.symm.trans ?_⟩
        exact congrArg (fun z => s(f₁.1 ⟨j.val, by omega⟩, z))
          (congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))
      · refine ⟨⟨n - 1, by omega⟩, hlast.trans ?_⟩
        refine congrArg (fun z => s(f₁.1 ⟨n - 1, by omega⟩, z)) ?_
        exact f₁.2.2.2.1.symm.trans (congrArg f₁.1 (Fin.ext (by
          dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])))
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val + 1 < n
      · left; refine ⟨⟨i.val, by omega⟩, ?_⟩
        exact (congrArg (fun z => s(f₁.1 i, z))
          (congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt hlt).symm))).trans hi.symm
      · right; have hi' : i.val = n - 1 := by omega
        have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
        rw [hi]
        have h1 : f₁.1 i = f₁.1 ⟨n - 1, by omega⟩ := congrArg f₁.1 (Fin.ext hi')
        have h2 : f₁.1 ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = a :=
          (congrArg f₁.1 (Fin.ext hmod)).trans f₁.2.2.2.1
        rw [h1, h2]
  have hd_cycle : d.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, hd_edges, List.nodup_append]
      refine ⟨(List.nodup_ofFn).mpr (sym2_adj_fin_inj f₁.2.1), List.nodup_singleton _, ?_⟩
      intro e1 he1 e2 he2 heq
      rw [List.mem_singleton] at he2; subst he2; subst heq
      rcases List.mem_ofFn.mp he1 with ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (f₁.2.1 h1); dsimp at this; omega
      · have h0 := congrArg Fin.val (f₁.2.1 (h1.trans f₁.2.2.2.1.symm)); dsimp at h0
        have hn1 := congrArg Fin.val (f₁.2.1 h2); dsimp at hn1; omega
    · intro hnil; rw [hnil] at hd_len; simp at hd_len; omega
    · have htail_eq : d.support.tail =
          (List.ofFn fun j : Fin (n - 1) => f₁.1 ⟨j.val + 1, by omega⟩) ++ [a] := by
        rw [hd_sup]
        have hof : List.ofFn f₁.1 = a :: List.ofFn (fun j : Fin (n - 1) => f₁.1 ⟨j.val + 1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            cases i with
            | zero => simpa using f₁.2.2.2.1
            | succ i => simp
        rw [hof, List.cons_append, List.tail_cons]
      rw [htail_eq, List.nodup_append]
      refine ⟨(List.nodup_ofFn).mpr (fun i j h => Fin.ext (by
        have := congrArg Fin.val (f₁.2.1 h); dsimp at this; omega)),
        List.nodup_singleton _, ?_⟩
      intro x1 hx1 x2 hx2 hxeq
      rw [List.mem_singleton] at hx2; subst hx2; subst hxeq
      rcases List.mem_ofFn.mp hx1 with ⟨j, hj⟩
      have := congrArg Fin.val (f₁.2.1 (hj.trans f₁.2.2.2.1.symm)); dsimp at this; omega
  have hd_sup_eq : d.support.toFinset = S := by
    rw [← pset_image hScard f₁]
    ext x
    simp only [hd_sup, List.mem_toFinset, List.mem_append, List.mem_ofFn, List.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i, rfl⟩
      · exact ⟨⟨0, by omega⟩, f₁.2.2.2.1⟩
    · rintro ⟨i, rfl⟩; exact Or.inl ⟨i, rfl⟩
  have hd_adj_ab : d.toSubgraph.Adj a b := by
    rw [hd_edge_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have h1eq : f₁.1 ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ = b := by
      calc f₁.1 ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩
          = f₁.1 ⟨1, by omega⟩ := congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)))
        _ = b := f₁.2.2.2.2.1
    rw [f₁.2.2.2.1, h1eq]
  have hd_ne_c : d.toSubgraph ≠ c.toSubgraph := by
    intro hsub_eq
    apply hf₁_ne; funext i
    have hind : ∀ t : ℕ, (ht : t < n) → f₁.1 ⟨t, ht⟩ = f₀ ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t iht =>
        intro ht
        match t with
        | 0 => exact f₁.2.2.2.1.trans hf₀_zero.symm
        | 1 => exact f₁.2.2.2.2.1.trans hf₀_one.symm
        | s + 2 =>
          have hs1 := iht (s + 1) (by omega) (by omega)
          have hs0 := iht s (by omega) (by omega)
          have hadj_d : d.toSubgraph.Adj (f₁.1 ⟨s + 1, by omega⟩) (f₁.1 ⟨s + 2, ht⟩) := by
            rw [hd_edge_iff]
            refine ⟨⟨s + 1, by omega⟩, ?_⟩
            refine congrArg (fun z => s(f₁.1 ⟨s + 1, by omega⟩, z)) ?_
            exact congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
          have hadj_c : c.toSubgraph.Adj (f₀ ⟨s + 1, by omega⟩) (f₁.1 ⟨s + 2, ht⟩) := by
            rw [← hs1, ← hsub_eq]; exact hadj_d
          obtain ⟨j, hj⟩ := (hc_adj_iff _ _).mp hadj_c
          rw [Sym2.eq_iff] at hj
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hj_eq := congrArg Fin.val (hf₀_inj h1); dsimp at hj_eq
            rw [h2]; congr 1; ext; dsimp
            rw [← hj_eq, Nat.mod_eq_of_lt (by omega)]
          · have hj_eq := congrArg Fin.val (hf₀_inj h1); dsimp at hj_eq
            have hjval : j.val = s := by
              by_cases hlt : j.val + 1 < n
              · rw [Nat.mod_eq_of_lt hlt] at hj_eq; omega
              · have : j.val + 1 = n := by omega
                rw [this, Nat.mod_self] at hj_eq; omega
            have hcontra : f₁.1 ⟨s + 2, ht⟩ = f₁.1 ⟨s, by omega⟩ := by
              rw [h2, hs0]; congr 1; ext; exact hjval
            have := congrArg Fin.val (f₁.2.1 hcontra); dsimp at this; omega
    exact hind i.val i.isLt
  exact ⟨d, hd_cycle, hd_sup_eq, hd_adj_ab, hd_ne_c⟩

end PosaRotation

open Classical in
/-- Main theorem establishing `OMA.P_opg_chords_single_attach.ParityProp`. -/
lemma main_H2 : OMA.P_opg_chords_single_attach.ParityProp := by
  intro V _ _ G _ a c hc B haB hBind hspan hbase hodd
  set S : Finset V := c.support.toFinset
  set n : ℕ := c.length
  have hn : 3 ≤ n := hc.three_le_length
  set b : V := c.snd
  let f₀ : Fin n → V := fun i => c.getVert i.val
  have hf₀_inj : Function.Injective f₀ := cycle_getVert_inj hc
  have hf₀_zero : f₀ ⟨0, by omega⟩ = a := c.getVert_zero
  have hf₀_one : f₀ ⟨1, by omega⟩ = b := getVert_one_eq_snd c (by omega)
  have hf₀_mem : ∀ i : Fin n, f₀ i ∈ S := fun i => List.mem_toFinset.mpr (c.getVert_mem_support i.val)
  have hf₀_surj : ∀ x ∈ S, ∃ i : Fin n, f₀ i = x := by
    intro x hx
    rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨k, hk, hkle⟩ := hx
    by_cases hlt : k < n
    · exact ⟨⟨k, hlt⟩, hk⟩
    · have hkeq : k = n := by omega
      subst hkeq; exact ⟨⟨0, by omega⟩, by rw [← hk]; simp [f₀, n]⟩
  have hS_card : S.card = n := by
    have hS_eq : S = Finset.univ.image f₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hf₀_surj x, fun ⟨i, hi⟩ => hi ▸ hf₀_mem i⟩
    rw [hS_eq, Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ, Fintype.card_fin]
  have hf₀_adj : ∀ i : Fin (n - 1), G.Adj (f₀ ⟨i.val, by omega⟩) (f₀ ⟨i.val + 1, by omega⟩) :=
    fun i => c.adj_getVert_succ (by omega)
  have hf₀_close : G.Adj (f₀ ⟨n - 1, by omega⟩) a := by
    have h := c.adj_getVert_succ (show n - 1 < c.length by omega)
    simpa [f₀, show n - 1 + 1 = c.length by omega] using h
  have hf₀_cyc_adj : ∀ i : Fin n,
      G.Adj (f₀ i) (f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have h := hf₀_adj ⟨i.val, by omega⟩
      convert h using 2; ext; dsimp; exact Nat.mod_eq_of_lt hlt
    · have hi : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f₀ i = f₀ ⟨n - 1, by omega⟩ := by congr 1; ext; exact hi
      have h2 : f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = a := by
        calc f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
            = f₀ ⟨0, by omega⟩ := by congr 1; ext; exact hmod
          _ = a := hf₀_zero
      rw [h1, h2]; exact hf₀_close
  have hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro x y
    rw [Walk.adj_toSubgraph_iff_mem_edges, mem_edges_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk, heq⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [heq]; congr 1
      by_cases hlt : k + 1 < n
      · simp [f₀, Nat.mod_eq_of_lt hlt]
      · have hk1 : k + 1 = n := by omega
        simp [f₀, hk1, n]
    · rintro ⟨i, heq⟩
      refine ⟨i.val, i.isLt, ?_⟩
      rw [heq]; congr 1
      by_cases hlt : i.val + 1 < n
      · simp [f₀, Nat.mod_eq_of_lt hlt]
      · have hi1 : i.val + 1 = n := by omega
        simp [f₀, hi1, n]
  let f₀P : PSet G S n hn a b := ⟨f₀, hf₀_inj, hf₀_mem, hf₀_zero, hf₀_one, hf₀_adj⟩
  have hH_deg : ∀ f : PSet G S n hn a b,
      Odd ((posaGraph G S n hn a b).degree f) ↔ G.Adj (f.1 ⟨n - 1, by omega⟩) a := fun f =>
    posa_degree_odd_iff G hS_card hspan f
      (path_endpoint_odd_degree G f₀ hf₀_inj hf₀_mem hf₀_surj hS_card hf₀_cyc_adj hc_adj_iff B haB hBind hbase hodd f)
  let CloseSet : Finset (PSet G S n hn a b) :=
    Finset.univ.filter fun f => G.Adj (f.1 ⟨n - 1, by omega⟩) a
  have hClose_even : Even CloseSet.card := by
    have hev := (posaGraph G S n hn a b).even_card_odd_degree_vertices
    have hset : (Finset.univ.filter fun f : PSet G S n hn a b =>
        Odd ((posaGraph G S n hn a b).degree f)) = CloseSet := by
      ext f; simp only [CloseSet, Finset.mem_filter, Finset.mem_univ, true_and, hH_deg]
    rwa [hset] at hev
  have hf₀_close_mem : f₀P ∈ CloseSet := by
    simp only [CloseSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₀_close
  have hClose_ge2 : 2 ≤ CloseSet.card := by
    have hpos : 1 ≤ CloseSet.card := Finset.card_pos.mpr ⟨f₀P, hf₀_close_mem⟩
    obtain ⟨k, hk⟩ := hClose_even; omega
  have hne_exists : ∃ f₁ ∈ CloseSet, f₁ ≠ f₀P := by
    by_contra hall; push Not at hall
    have hsub : CloseSet ⊆ {f₀P} := fun f hf => Finset.mem_singleton.mpr (hall f hf)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨f₁, hf₁_mem, hf₁_ne⟩ := hne_exists
  have hf₁_close : G.Adj (f₁.1 ⟨n - 1, by omega⟩) a := (Finset.mem_filter.mp hf₁_mem).2
  exact cycle_of_closing_path G f₀ hf₀_inj hf₀_zero hf₀_one hS_card hc_adj_iff f₁ hf₁_close
    (fun h => hf₁_ne (Subtype.ext h))

end OMA_ThomassenH2

end ParityProof

namespace OMA.P_opg_chords_single_attach

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

section EdgeCount

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem offSet_pair (B : Finset V) (x y : V) :
    Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (fun e => Disjoint B e.toFinset)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← w.cons_tail_support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [List.filter_cons, ha, decide_true, if_pos rfl, if_true,
      List.length_cons] at h
    omega
  · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) :
    b ∉ B ∧ (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

private theorem spanning_cycle_keeps_edges {a v : V} {w : G.Walk a a} {c : G.Walk v v}
    (hw : w.IsCycle) (hc : c.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_cycle hw B hi
  have hc' := count_cycle hc B hi
  rw [hs, hl] at hp
  exact eq_of_subset_of_card_le he (by omega)

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_filter, List.mem_toFinset, offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

end EdgeCount

section Attachments

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem rim_degree {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {x : V} (hx : x ∈ c.support) [DecidableRel (c.toSubgraph.spanningCoe).Adj] : (c.toSubgraph.spanningCoe).degree x = 2 := by
  rw [← (c.toSubgraph.spanningCoe).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact hc.ncard_neighborSet_toSubgraph_eq_two hx

private theorem rim_card {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have he : c.support.tail.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← c.cons_tail_support, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  rw [← he, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  omega

/-- Every component with an outside vertex has at least three attachments to the cycle. -/
private theorem three_attachments {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) {x : V} (hx : x ∉ c.support)
    [DecidablePred fun v => K.Reachable x v] :
    3 ≤ (c.support.toFinset.filter fun v => K.Reachable x v).card := by
  classical
  let R := c.support.toFinset
  let A := K
  let T := R.filter fun v => A.Reachable x v
  change 3 ≤ T.card
  by_contra! hT
  have hR : 3 ≤ R.card := (rim_card hc).symm ▸ hc.three_le_length
  obtain ⟨z, hzR, hzT⟩ : ∃ z ∈ R, z ∉ T := by
    by_contra! hall
    have hle : R.card ≤ T.card := card_le_card hall
    omega
  have hxT : x ∉ T := fun h => hx (List.mem_toFinset.mp (mem_filter.mp h).1)
  let U := (↑T : Set V)ᶜ
  obtain ⟨p⟩ := (hk.2 T hT).preconnected (⟨x, hxT⟩ : U) (⟨z, hzT⟩ : U)
  have hstay {v w : U} (q : (G.induce U).Walk v w)
      (hv : A.Reachable x v.1) : A.Reachable x w.1 := by
    induction q with
    | nil => exact hv
    | @cons v y w hvy _ ih =>
      have hvR : v.1 ∉ R := fun h => v.2 (mem_filter.mpr ⟨h, hv⟩)
      exact ih (hv.trans (show A.Adj v.1 y.1 from hK.mpr ⟨hvy, fun h => hvR h.1⟩).reachable)
  exact hzT (mem_filter.mpr ⟨hzR, hstay p .rfl⟩)

private theorem outside_path {G : SimpleGraph V} {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    (hreach : K.Reachable a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      (∀ x ∈ p.support, x ∈ c.support → x = a ∨ x = b) ∧
      ∀ x ∈ p.support, K.Reachable a x := by
  classical
  let Gout := G.induce {v : V | v ∉ c.support}
  let rep (z : V) : {v : V // v ∉ c.support} :=
    if hz : z ∈ c.support then (hattach z hz).choose else ⟨z, hz⟩
  have step_Gout : ∀ {y z : V}, K.Adj y z → Gout.Reachable (rep y) (rep z) := by
    intro y z h
    obtain ⟨hG, hnot⟩ := hK.mp h
    by_cases hy : y ∈ c.support
    · have hz : z ∉ c.support := fun hz =>
        hnot ⟨List.mem_toFinset.mpr hy, List.mem_toFinset.mpr hz⟩
      simpa only [rep, dif_pos hy, dif_neg hz] using
        hsingle y hy (hattach y hy).choose ⟨z, hz⟩ (hattach y hy).choose_spec hG
    · by_cases hz : z ∈ c.support
      · simpa only [rep, dif_neg hy, dif_pos hz] using
          hsingle z hz ⟨y, hy⟩ (hattach z hz).choose hG.symm (hattach z hz).choose_spec
      · simpa only [rep, dif_neg hy, dif_neg hz] using
          (show Gout.Adj ⟨y, hy⟩ ⟨z, hz⟩ from hG).reachable
  have walk_Gout : ∀ {y z : V}, K.Walk y z → Gout.Reachable (rep y) (rep z) := by
    intro y z w
    induction w with
    | nil => exact .rfl
    | cons h _ ih => exact (step_Gout h).trans ih
  obtain ⟨w⟩ := hreach
  obtain ⟨q₀, hq₀⟩ := (walk_Gout w).exists_isPath
  let inclG : Gout →g G := ⟨Subtype.val, fun h => h⟩
  let q : G.Walk (rep a).val (rep b).val := q₀.map inclG
  have hq : q.IsPath := hq₀.map Subtype.val_injective
  have hq_out : ∀ v ∈ q.support, v ∉ c.support := by
    intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact z.property
  have ha_adj : G.Adj a (rep a).val := by
    simpa only [rep, dif_pos ha] using (hattach a ha).choose_spec
  have hb_adj : G.Adj b (rep b).val := by
    simpa only [rep, dif_pos hb] using (hattach b hb).choose_spec
  let p : G.Walk a b := Walk.cons ha_adj (q.concat hb_adj.symm)
  have hpsupp : p.support = a :: (q.support ++ [b]) := by
    simp [p, Walk.support_concat]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, hpsupp, List.nodup_cons, List.nodup_append']
    refine ⟨fun h => ?_, hq.support_nodup, List.nodup_singleton b, fun x hx hxb => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hq_out a h ha
      · exact hab (List.mem_singleton.mp h)
    · exact hq_out x hx (List.mem_singleton.mp hxb ▸ hb)
  · simp [p, Walk.length_concat]
  · intro x hx hxc
    rw [hpsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h | rfl
    · exact Or.inl rfl
    · exact (hq_out x h hxc).elim
    · exact Or.inr rfl
  · intro x hx
    rw [hpsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h | rfl
    · exact .rfl
    · rw [Walk.support_map] at h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      let inclK : Gout →g K := ⟨Subtype.val, fun {x₁ x₂} h₁₂ =>
        hK.mpr ⟨h₁₂, fun hm => x₁.property (List.mem_toFinset.mp hm.1)⟩⟩
      have h1 : K.Adj a (rep a).val :=
        hK.mpr ⟨ha_adj, fun hm => (rep a).property (List.mem_toFinset.mp hm.2)⟩
      exact h1.reachable.trans ⟨(q₀.takeUntil z hz).map inclK⟩
    · exact ⟨w⟩

/-- Two attachments in the same component cannot be consecutive on a longest cycle. -/
private theorem consecutive_attachments {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {a b : V} (hab : c.toSubgraph.Adj a b) :
    ¬ K.Reachable a b := by
  intro hreach
  have ha := Walk.mem_support_of_adj_toSubgraph hab
  have hb := Walk.mem_support_of_adj_toSubgraph hab.symm
  have hne := (c.toSubgraph.adj_sub hab).ne
  obtain ⟨q, hq, hql, hqR, _⟩ := outside_path hK hattach hsingle ha hb hne hreach
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.1.rotate ha
  have hdt : d.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  obtain ⟨e, he, heb, het⟩ := hd.exists_isCycle_snd_verts_eq
    (show d.toSubgraph.Adj a b from hdt.symm ▸ hab)
  have hec : e.support.toFinset = c.support.toFinset := by
    ext v
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph]
    rw [het, hdt]
  have hel : e.length = c.length := by rw [← rim_card he, hec, rim_card hc.1]
  cases e with
  | nil => exact (he.ne_nil rfl).elim
  | @cons _ z _ haz p =>
    have hzb : z = b := by simpa using heb
    subst z
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p haz).mp he).1
    have hpR : ∀ x ∈ p.support, x ∈ c.support :=
      fun x hx => List.mem_toFinset.mp (hec ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx))
    have hdj : q.support.tail.Disjoint p.support.tail := by
      intro x hx hy
      rcases hqR x (List.mem_of_mem_tail hx) (hpR x (List.mem_of_mem_tail hy)) with rfl | rfl
      · exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hx
      · exact (List.nodup_cons.mp (p.cons_tail_support ▸ hp.support_nodup)).1 hy
    have hcyc := hq.isCycle_append hp hdj (Or.inl hql)
    have hlen := hc.2 a (q.append p) hcyc
    rw [Walk.length_append] at hlen
    simp only [Walk.length_cons] at hel
    omega

/-- Every class occurring on the cycle contains three cycle vertices. -/
private theorem three_in_class {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle)
    (hout : ∀ x ∈ c.support, ∃ y, G.Adj x y ∧ y ∉ c.support)
    (x : V) (hx : x ∈ c.support)
    [DecidablePred fun v => K.connectedComponentMk v =
      K.connectedComponentMk x] :
    3 ≤ (c.support.toFinset.filter fun v => K.connectedComponentMk v =
      K.connectedComponentMk x).card := by
  classical
  let R := c.support.toFinset
  let A := K
  obtain ⟨y, hxy, hy⟩ := hout x hx
  have hr : A.Reachable y x := (show A.Adj y x from
    hK.mpr ⟨hxy.symm, fun h => hy (List.mem_toFinset.mp h.1)⟩).reachable
  have hcard := three_attachments hk hK hc hy
  have he : (R.filter fun v => A.Reachable y v) =
      (R.filter fun v => K.connectedComponentMk v = K.connectedComponentMk x) := by
    ext v
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => ConnectedComponent.sound (h.symm.trans hr),
      fun h => hr.trans (ConnectedComponent.exact h).symm⟩
  rw [← he]
  exact hcard

/-- Chosen paths in different attachment classes have disjoint support. -/
private theorem stars_not_rim {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hreach : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (hs : S.Adj x y) :
    ¬ (c.toSubgraph.spanningCoe).Adj x y := by
  intro hd
  have hd' : c.toSubgraph.Adj x y := hd
  have hs := hS.mp hs
  rcases hs.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact consecutive_attachments hK hc hattach hsingle hd' (hreach _ hs.1)
  · exact consecutive_attachments hK hc hattach hsingle hd'.symm (hreach _ hs.2.1)

/-- Every vertex outside the representatives has one star edge and its two cycle edges. -/
private theorem degree_rim_with_stars {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x))
    {x : V} (hx : x ∈ c.support.toFinset) (hxA : x ∉ A)
    [DecidableRel (c.toSubgraph.spanningCoe ⊔ S).Adj] :
    (c.toSubgraph.spanningCoe ⊔ S).degree x = 3 := by
  classical
  let D := c.toSubgraph.spanningCoe
  let H := D ⊔ S
  have hn : H.neighborFinset x = insert (r x) (D.neighborFinset x) := by
    ext y
    simp only [mem_neighborFinset, mem_insert, H, SimpleGraph.sup_adj]
    have hs : S.Adj x y ↔ y = r x := by
      rw [hS]
      change x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
        ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) ↔ y = r x
      obtain ⟨hRx, hAx, _⟩ := hr x hx
      constructor
      · rintro ⟨_, _, h | h⟩
        · exact h.2.1
        · exact (hxA h.2.2).elim
      · rintro rfl
        exact ⟨hx, hRx, Or.inl ⟨hxA, rfl, hAx⟩⟩
    rw [hs, or_comm]
  have hn' : r x ∉ D.neighborFinset x := by
    intro h
    exact stars_not_rim hK hc hattach hsingle hS (fun v hv => (hr v hv).2.2)
      (show S.Adj x (r x) from hS.mpr ⟨hx, (hr x hx).1, Or.inl ⟨hxA, rfl, (hr x hx).2.1⟩⟩)
      ((D.mem_neighborFinset _ _).mp h)
  change H.degree x = 3
  rw [← H.card_neighborFinset_eq_degree, hn, card_insert_of_notMem hn',
    D.card_neighborFinset_eq_degree, rim_degree hc.1 (List.mem_toFinset.mp hx)]

private theorem first_alternative_cycle (parity : ParityProp) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let c₀ := c.rotate a haR
    let H := c.toSubgraph.spanningCoe ⊔ S
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧
        ¬c.toSubgraph.Adj x y := by
  classical
  dsimp only
  let c₀ := c.rotate a haR
  let R := c.support.toFinset
  let H := c.toSubgraph.spanningCoe ⊔ S
  have hrim : c₀.toSubgraph = c.toSubgraph := c.toSubgraph_rotate haR
  have hE : ∀ e ∈ c₀.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      apply H.mem_edgeSet.mpr
      have h := Walk.adj_toSubgraph_iff_mem_edges.mpr he
      rw [hrim] at h
      exact Or.inl h
  let d₀ := c₀.transfer H hE
  have hd₀ := (hc.1.rotate haR).transfer hE
  have hd₀Adj (x y : V) : d₀.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_transfer,
      ← Walk.adj_toSubgraph_iff_mem_edges, hrim]
  have hd₀s : d₀.support.toFinset = R := by
    rw [Walk.support_transfer]
    ext v
    simp only [R, List.mem_toFinset, ← Walk.mem_verts_toSubgraph]
    rw [hrim]
  have hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d₀.support.toFinset ∧ y ∈ d₀.support.toFinset := by
    rintro x y (hd | hs)
    · have h : c.toSubgraph.Adj x y := hd
      rw [hd₀s]
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · rw [hd₀s]
      exact ⟨(hS.mp hs).1, (hS.mp hs).2.1⟩
  have hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → d₀.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hd₀Adj _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hodd x (hx : x ∉ A) (h : ∃ y ∈ A, H.Adj x y) : Odd (H.degree x) := by
    obtain ⟨y, _, hxy⟩ := h
    have hxr := (hG hxy).1
    rw [hd₀s] at hxr
    rw [show H.degree x = 3 from degree_rim_with_stars hK hc hattach hsingle A r hS hr hxr hx]
    decide
  obtain ⟨d, hd, hds, hda, hne⟩ := parity V H a d₀ hd₀ A ha hB hG hbase hodd
  have hdsnd : d₀.snd = c₀.snd := by
    have h₀ : 1 ≤ c₀.length := le_trans (by decide) (hc.1.rotate haR).three_le_length
    have h₁ : 1 ≤ d₀.length := by simpa only [d₀, Walk.length_transfer] using h₀
    apply Option.some.inj
    change some (d₀.getVert 1) = some (c₀.getVert 1)
    rw [d₀.getVert_eq_support_getElem? h₁, c₀.getVert_eq_support_getElem? h₀,
      Walk.support_transfer]
  refine ⟨d, hd, hds.trans hd₀s, hdsnd ▸ hda, ?_⟩
  by_contra! h
  have hle : d.toSubgraph ≤ d₀.toSubgraph := by
    refine (Walk.toSubgraph_le_iff hd.not_nil).mpr ?_
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact d₀.mem_edges_toSubgraph.mpr ((Walk.adj_toSubgraph_iff_mem_edges).mp
        ((hd₀Adj x y).mpr (h x y (Walk.adj_toSubgraph_iff_mem_edges.mpr he))))
  have hcount (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he : d.edges.toFinset = d₀.edges.toFinset := by
    refine eq_of_subset_of_card_le ?_ (by rw [hcount d hd, hcount d₀ hd₀, hds])
    intro e he
    exact List.mem_toFinset.mpr (d₀.mem_edges_toSubgraph.mp
      (Subgraph.edgeSet_mono hle (d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp he))))
  apply hne
  apply le_antisymm hle
  apply (Walk.toSubgraph_le_iff hd₀.not_nil).mpr
  intro e he'
  exact d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp
    (he.symm ▸ List.mem_toFinset.mpr he'))

end Attachments

section Overlap

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

private theorem orient_through_edge {u a b : V} {c : H.Walk u u} (hc : c.IsCycle)
    (he : c.toSubgraph.Adj a b) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.snd = b ∧ d.toSubgraph = c.toSubgraph := by
  have ha := Walk.mem_support_of_adj_toSubgraph he
  let w := c.rotate a ha
  have hw := hc.rotate ha
  have hsub := c.toSubgraph_rotate ha
  have hb : b ∈ w.toSubgraph.neighborSet a := hsub.symm ▸ he
  rw [hw.neighborSet_toSubgraph_endpoint] at hb
  rcases Set.mem_insert_iff.mp hb with hs | hp
  · exact ⟨w, hw, hs.symm, hsub⟩
  · refine ⟨w.reverse, hw.reverse, ?_, (Walk.toSubgraph_reverse w).trans hsub⟩
    rw [Set.mem_singleton_iff] at hp
    rw [hp, Walk.snd, Walk.penultimate, Walk.getVert_reverse]

private theorem degree_union_three {D E H : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel E.Adj] [DecidableRel H.Adj]
    [DecidableRel (D ⊔ E).Adj] (hDH : D ≤ H) (hEH : E ≤ H)
    {x : V} (hd : D.degree x = 2) (he : E.degree x = 2) (hH : H.degree x ≤ 3)
    (hne : D.neighborFinset x ≠ E.neighborFinset x) :
    (D ⊔ E).degree x = 3 := by
  classical
  let J := D ⊔ E
  have hle : J.degree x ≤ H.degree x := degree_le_of_le (sup_le hDH hEH)
  have hDle : D.degree x ≤ J.degree x := degree_le_of_le (show D ≤ J from le_sup_left)
  have hne' : J.degree x ≠ 2 := by
    intro h2
    have hsD : D.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inl h
    have hsE : E.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inr h
    have hD : D.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsD (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd, h2])
    have hE : E.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsE (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he, h2])
    exact hne (hD.trans hE.symm)
  change J.degree x = 3
  omega

private theorem spanning_off_set_adj {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    d.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
  have hl : d.length = c.length := by rw [← rim_card hd, ← rim_card hc, hs]
  have he := spanning_cycle_keeps_edges hd hc A hB hs hl (keptEdges_sub A d c hbase)
  have hpair := (offSet_pair A x y).mpr ⟨hx,hy⟩
  simpa only [mem_filter, List.mem_toFinset, hpair, and_true,
    ← Walk.adj_toSubgraph_iff_mem_edges] using
    (show s(x, y) ∈ (d.edges.toFinset.filter fun e => Disjoint A e.toFinset) ↔ s(x, y) ∈ (c.edges.toFinset.filter fun e => Disjoint A e.toFinset) from he ▸ Iff.rfl)

private theorem compare_cycle_edges {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (hs : d.support.toFinset = c.support.toFinset)
    (hle : d.edges.toFinset ⊆ c.edges.toFinset) : d.toSubgraph = c.toSubgraph := by
  have hcount {a : V} (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he := eq_of_subset_of_card_le hle (by rw [hcount d hd, hcount c hc, hs])
  apply le_antisymm
  · apply (Walk.toSubgraph_le_iff hd.not_nil).mpr
    intro e hem
    exact c.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hem))
  · apply (Walk.toSubgraph_le_iff hc.not_nil).mpr
    intro e hem
    exact d.mem_edges_toSubgraph.mpr (List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hem))

private theorem second_cycle_through (parity : ParityProp) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hab : c.toSubgraph.Adj a b) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x)) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  obtain ⟨e, he, hes, het⟩ := orient_through_edge hc hab
  have hR : e.support.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph, het]
  have hG' : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ e.support.toFinset ∧ y ∈ e.support.toFinset := by
    simpa only [hR] using hG
  have hbase' : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → e.toSubgraph.Adj x y := by
    simpa only [het] using hbase
  obtain ⟨d,hd,hds,hda,hne⟩ := parity V H a e he B ha hB hG' hbase' hodd
  exact ⟨d, hd, hds.trans hR, hes ▸ hda, fun h => hne (h.trans het.symm)⟩

/-- In the union graph, a new cycle through an added edge improves the original-edge overlap. -/
private theorem increase_overlap (parity : ParityProp) [DecidableRel H.Adj] {u v a b : V}
    {c : H.Walk u u} {d : H.Walk v v}
    (hd : d.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hab : d.toSubgraph.Adj a b)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d.support.toFinset ∧ y ∈ d.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → d.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x))
    (hcover : ∀ ⦃x y : V⦄, H.Adj x y → c.toSubgraph.Adj x y ∨ d.toSubgraph.Adj x y)
    (hshared : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → d.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B) :
    ∃ e : H.Walk a a, e.IsCycle ∧ e.support.toFinset = d.support.toFinset ∧
      e.toSubgraph.Adj a b ∧
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ e.edges.toFinset := by
  obtain ⟨e, he, hes, hab', hne⟩ := second_cycle_through parity hd hab B ha hB hG hbase hodd
  have hg (x y : V) (hc' : c.toSubgraph.Adj x y) (hd' : d.toSubgraph.Adj x y) :
      e.toSubgraph.Adj x y := by
    obtain ⟨hx, hy⟩ := hshared hc' hd'
    exact (spanning_off_set_adj hd he B hB hbase hes hx hy).mpr hd'
  have hgain : ∃ x y, e.toSubgraph.Adj x y ∧ ¬d.toSubgraph.Adj x y := by
    by_contra! h
    apply hne
    apply compare_cycle_edges hd he hes
    intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact h x y
  obtain ⟨x, y, hexy, hdxy⟩ := hgain
  have hcxy := (hcover (e.toSubgraph.adj_sub hexy)).resolve_right hdxy
  refine ⟨e, he, hes, hab', ssubset_of_subset_of_ne ?_ ?_⟩
  · intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact fun ⟨hc', hd'⟩ => ⟨hc', hg x y hc' hd'⟩
  · intro heq
    have hmem : s(x, y) ∈ c.edges.toFinset ∩ e.edges.toFinset := by
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hcxy, hexy⟩
    rw [← heq] at hmem
    exact hdxy (Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp (mem_inter.mp hmem).2))

/-- Every common edge avoids the changed representatives when none is mixed. -/
private theorem common_edges_avoid_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    {A : Finset V}
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    {x y : V} (hc : c.toSubgraph.Adj x y) (hd : d.toSubgraph.Adj x y) :
    x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) ∧ y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
  classical
  have h {p q : V} (hp : c.toSubgraph.Adj p q) (hq : d.toSubgraph.Adj p q) :
      p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
    intro hb
    obtain ⟨hpA, t, ht, hnt⟩ := mem_filter.mp hb
    exact (hmon p hpA).elim (fun h => hnt (h t ht)) (fun h => h q hq hp)
  exact ⟨h hc hd, h hc.symm hd.symm⟩

/-- Outside the changed representatives, each rim edge is retained by the second cycle. -/
private theorem rim_edges_away_from_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hcx : c.toSubgraph.Adj x y)
    (hx : x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) (hy : y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) :
    d.toSubgraph.Adj x y := by
  classical
  have hkeep {p q : V} (h : c.toSubgraph.Adj p q) (hp : p ∈ A)
      (hpB : p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) : d.toSubgraph.Adj p q := by
    let C := c.toSubgraph.spanningCoe
    let D := d.toSubgraph.spanningCoe
    have hsub : D.neighborFinset p ⊆ C.neighborFinset p := by
      intro t ht
      by_contra ht'
      exact hpB (mem_filter.mpr ⟨hp, t, (D.mem_neighborFinset p t).mp ht,
        fun h => ht' ((C.mem_neighborFinset p t).mpr h)⟩)
    have hpc := Walk.mem_support_of_adj_toSubgraph h
    have hpd : p ∈ d.support :=
      List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr hpc)
    have he : D.neighborFinset p = C.neighborFinset p := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [C.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree,
        rim_degree hc hpc, rim_degree hd hpd]
    exact (D.mem_neighborFinset p q).mp (he.symm ▸ (C.mem_neighborFinset p q).mpr h)
  by_cases hxA : x ∈ A
  · exact hkeep hcx hxA hx
  by_cases hyA : y ∈ A
  · exact (hkeep hcx.symm hyA hy).symm
  exact (spanning_off_set_adj hc hd A hA hbase hs hxA hyA).mpr hcx

/-- In the union, a vertex adjacent to a changed representative has degree three. -/
private theorem union_degree_near_changed [DecidableRel H.Adj] {u v : V}
    {c : H.Walk u u} {d : H.Walk v v} (hc : c.IsCycle) (hd : d.IsCycle)
    (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hy : y ∈ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y))
    (hxy : (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj x y) [DecidableRel (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj] :
    (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).degree x = 3 := by
  classical
  let C := c.toSubgraph.spanningCoe
  let D := d.toSubgraph.spanningCoe
  have hyA : y ∈ A := (mem_filter.mp hy).1
  have hcle : C ≤ H := c.toSubgraph.spanningCoe_le
  have hdle : D ≤ H := d.toSubgraph.spanningCoe_le
  have hxA := hA ((sup_le hcle hdle) hxy).symm hyA
  have hxc : x ∈ c.support := by
    rcases hxy with h | h
    · exact Walk.mem_support_of_adj_toSubgraph h
    · exact List.mem_toFinset.mp (hs ▸ List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h))
  have hxd : x ∈ d.support := List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr hxc)
  have hne : C.neighborFinset x ≠ D.neighborFinset x := by
    intro he
    apply (common_edges_avoid_changed hmon (x := x) (y := y) ?_ ?_).2 hy
    · rcases hxy with h | h
      · exact h
      · exact (C.mem_neighborFinset x y).mp (he.symm ▸ (D.mem_neighborFinset x y).mpr h)
    · rcases hxy with h | h
      · exact (D.mem_neighborFinset x y).mp (he ▸ (C.mem_neighborFinset x y).mpr h)
      · exact h
  exact degree_union_three hcle hdle (rim_degree hc hxc) (rim_degree hd hxd)
    (hdeg x hxc hxA) hne

private theorem mixed_cycle_of_second (parity : ParityProp) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hab : c.toSubgraph.Adj a b)
    (hinit : ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) :
    ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  let valid := fun dE : Finset (Sym2 V) => ∃ (v : V) (d : H.Walk v v),
    d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
    d.toSubgraph.Adj a b ∧ (∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) ∧
    dE = d.edges.toFinset
  let opts : Finset (Finset (Sym2 V)) := univ.filter valid
  have hopts : opts.Nonempty := by
    obtain ⟨v, d, hd, hs, hf, he⟩ := hinit
    exact ⟨d.edges.toFinset, mem_filter.mpr ⟨mem_univ _, v, d, hd, hs, hf, he, rfl⟩⟩
  let score := fun dE : Finset (Sym2 V) => (c.edges.toFinset ∩ dE).card
  obtain ⟨m, hm, hmax⟩ := exists_max_image opts score hopts
  obtain ⟨v, d, hd, hs, hfix, he, hmE⟩ := (mem_filter.mp hm).2
  by_cases hmixed : ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
      c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z
  · exact ⟨v, d, hd, hs, hmixed⟩
  have hmon x (hx : x ∈ A) :
      (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
        ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y := by
    by_cases h : ∃ z, d.toSubgraph.Adj x z ∧ ¬c.toSubgraph.Adj x z
    · obtain ⟨z, hdz, hcz⟩ := h
      exact Or.inr fun y hdy hcy => hmixed ⟨x, hx, y, z, hdy, hdz, hcy, hcz⟩
    · exact Or.inl (by push Not at h; exact h)
  let B := (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)
  have hBA : B ⊆ A := fun _ h => (mem_filter.mp h).1
  obtain ⟨x, y, hdxy, hcxy⟩ := he
  have hxyA : x ∈ A ∨ y ∈ A := by
    by_contra! h
    exact hcxy (hbase (d.toSubgraph.adj_sub hdxy) h.1 h.2)
  obtain ⟨p, q, hp, hpq, hcpq⟩ :
      ∃ p q, p ∈ B ∧ d.toSubgraph.Adj p q ∧ ¬c.toSubgraph.Adj p q := by
    rcases hxyA with hx | hy
    · exact ⟨x, y, mem_filter.mpr ⟨hx, y, hdxy, hcxy⟩, hdxy, hcxy⟩
    · exact ⟨y, x, mem_filter.mpr ⟨hy, x, hdxy.symm, fun h => hcxy h.symm⟩,
        hdxy.symm, fun h => hcxy h.symm⟩
  let J := c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe
  have hcJ : ∀ f ∈ c.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  have hdJ : ∀ f ∈ d.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inr (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let cJ := c.transfer J hcJ
  let dJ := d.transfer J hdJ
  have hJ : J ≤ H := sup_le c.toSubgraph.spanningCoe_le d.toSubgraph.spanningCoe_le
  have hcJa (x y : V) : cJ.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, cJ, Walk.edges_transfer]
  have hdJa (x y : V) : dJ.toSubgraph.Adj x y ↔ d.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, dJ, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ B → y ∉ B :=
    fun _ _ h hx hy => hA (hJ h) (hBA hx) (hBA hy)
  have hG : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ dJ.support.toFinset ∧ y ∈ dJ.support.toFinset := by
    intro x y he
    simp only [dJ, Walk.support_transfer]
    rcases he with he | he
    · have h : c.toSubgraph.Adj x y := he
      rw [hs]
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · have h : d.toSubgraph.Adj x y := he
      exact ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h),
        List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
  have hbaseJ : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ B → y ∉ B → dJ.toSubgraph.Adj x y := by
    rintro x y (he | he) hx hy
    · exact (hdJa _ _).mpr (rim_edges_away_from_changed hc hd A hA hbase hs he hx hy)
    · exact (hdJa _ _).mpr he
  have hodd x (_ : x ∉ B) : (∃ y ∈ B, J.Adj x y) → Odd (J.degree x) := by
    rintro ⟨y, hy, hxy⟩
    rw [show J.degree x = 3 from union_degree_near_changed hc hd A hA hdeg hmon hs hy hxy]
    decide
  have hcover : ∀ ⦃x y : V⦄, J.Adj x y → cJ.toSubgraph.Adj x y ∨ dJ.toSubgraph.Adj x y :=
    fun x y h => h.imp (hcJa x y).mpr (hdJa x y).mpr
  have hshared : ∀ ⦃x y : V⦄, cJ.toSubgraph.Adj x y → dJ.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B :=
    fun x y h k => common_edges_avoid_changed hmon ((hcJa x y).mp h) ((hdJa x y).mp k)
  obtain ⟨e, he, hes, hepq, hbetter⟩ := increase_overlap parity (hd.transfer hdJ) B hp
    ((hdJa p q).mpr hpq) hB hG hbaseJ hodd hcover hshared
  let eH := e.mapLe hJ
  have heH : eH.IsCycle := he.map Function.injective_id
  have hesH : eH.support.toFinset = c.support.toFinset := by
    rw [Walk.support_mapLe_eq_support, hes, Walk.support_transfer, hs]
  have hea (x y : V) : eH.toSubgraph.Adj x y ↔ e.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, eH, Walk.edges_mapLe_eq_edges]
  have hbetter' :
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ eH.edges.toFinset := by
    simpa only [cJ, dJ, eH, Walk.edges_transfer, Walk.edges_mapLe_eq_edges] using hbetter
  have hfixe : eH.toSubgraph.Adj a b := by
    have hmem : s(a, b) ∈ c.edges.toFinset ∩ d.edges.toFinset := by
      simp only [mem_inter, List.mem_toFinset, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hab, hfix⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr
      (List.mem_toFinset.mp (mem_inter.mp (hbetter'.1 hmem)).2)
  have hmE' : eH.edges.toFinset ∈ opts :=
    mem_filter.mpr ⟨mem_univ _, p, eH, heH, hesH, hfixe, ⟨p, q, (hea p q).mpr hepq, hcpq⟩, rfl⟩
  have hle := hmax _ hmE'
  exact ((not_lt_of_ge hle) (hmE.symm ▸ card_lt_card hbetter')).elim

end Overlap

section Lifting

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mixed_auxiliary_cycle (parity : ParityProp) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : OMA.S_opg_chords_of_longest_cycles.IsLongestCycle c)
    (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let J := c.toSubgraph.spanningCoe ⊔ S
    ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  dsimp only
  let R := c.support.toFinset
  let J := c.toSubgraph.spanningCoe ⊔ S
  have hE : ∀ e ∈ c.edges, e ∈ J.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let w := c.transfer J hE
  have hw := hc.1.transfer hE
  have hwa (x y : V) : w.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, w, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hbase : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ A → y ∉ A → w.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hwa _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hdeg x (hx : x ∈ w.support) (hn : x ∉ A) : J.degree x ≤ 3 := by
    have hs : w.support = c.support := Walk.support_transfer _ _
    exact (degree_rim_with_stars hK hc hattach hsingle A r hS hr (List.mem_toFinset.mpr (hs ▸ hx)) hn).le
  let c₀ := c.rotate a haR
  have hfix := c₀.toSubgraph_adj_snd (hc.1.rotate haR).not_nil
  rw [show c₀.toSubgraph = c.toSubgraph from c.toSubgraph_rotate haR] at hfix
  obtain ⟨q, hq, hqs, hqa, x, y, hxy, hnxy⟩ :=
    first_alternative_cycle parity hK hc hattach hsingle A r hS a ha haR hA hr
  have hinit : ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = w.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬w.toSubgraph.Adj x y := by
    refine ⟨a, q, hq, ?_, hqa, x, y, hxy, fun h => hnxy ((hwa _ _).mp h)⟩
    simpa only [w, Walk.support_transfer] using hqs
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hwy, hwz⟩ :=
    mixed_cycle_of_second parity hw A hB hbase hdeg ((hwa _ _).mpr hfix) hinit
  exact ⟨v, d, hd, by simpa only [w, Walk.support_transfer] using hds, x, hx, y, z,
    hxy, hxz, (hwa _ _).mp hwy, fun h => hwz ((hwa _ _).mpr h)⟩

private theorem dropLast_append_walk {G : SimpleGraph V} {a b d : V}
    (p : G.Walk a b) (q : G.Walk b d) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append, List.dropLast_append_of_ne_nil
    q.support_ne_nil]

private theorem dropLast_cons_walk {G : SimpleGraph V} {a b d : V}
    (h : G.Adj a b) (p : G.Walk b d) :
    (Walk.cons h p).support.dropLast = a :: p.support.dropLast := by
  simpa using dropLast_append_walk h.toWalk p

private theorem path_dropLast_avoids_end {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : b ∉ p.support.dropLast := by
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat, List.nodup_append'] at hn
  exact fun h => hn.2.2 h (by simp)

-- In a replacement, a rim vertex comes from the original segment. An outside
-- vertex belongs to the attachment component of a representative in that segment.
private theorem append_tracked {G J K : SimpleGraph V} (R A : Finset V)
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y)
    {a b d : V} (p : J.Walk a b) (q : J.Walk b d) (p' : G.Walk a b) (q' : G.Walk b d)
    (h : (p.append q).support.dropLast.Nodup)
    (hp : p'.support.dropLast.Nodup) (hq : q'.support.dropLast.Nodup)
    (htp : (∀ vertex ∈ p'.support.dropLast, (vertex ∈ R → vertex ∈ p.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ p.support.dropLast, center ∈ A ∧ K.Reachable center vertex)))
    (htq : (∀ vertex ∈ q'.support.dropLast, (vertex ∈ R → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex))) :
    (p'.append q').support.dropLast.Nodup ∧
      (∀ vertex ∈ (p'.append q').support.dropLast, (vertex ∈ R → vertex ∈ (p.append q).support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ (p.append q).support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  simp only [dropLast_append_walk, List.nodup_append'] at h ⊢
  refine ⟨⟨hp, hq, ?_⟩, ?_⟩
  · intro x hx hy
    by_cases hxR : x ∈ R
    · exact h.2.2 ((htp x hx).1 hxR) ((htq x hy).1 hxR)
    · obtain ⟨s, hs, hsA, hsx⟩ := (htp x hx).2 hxR
      obtain ⟨t, ht, htA, htx⟩ := (htq x hy).2 hxR
      obtain rfl := hsep hsA htA (hsx.trans htx.symm)
      exact h.2.2 hs ht
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨fun hR => List.mem_append_left _ ((htp x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htp x hx).2 hR
        exact ⟨t, List.mem_append_left _ ht, htA, htx⟩⟩
    · exact ⟨fun hR => List.mem_append_right _ ((htq x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htq x hx).2 hR
        exact ⟨t, List.mem_append_right _ ht, htA, htx⟩⟩

private theorem auxiliary_independent {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A) :
    ∀ ⦃x y : V⦄, (c.toSubgraph.spanningCoe ⊔ S).Adj x y → x ∈ A → y ∉ A := by
  rintro x y (hd | hs) hx
  · exact hA hd hx
  · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)

private theorem star_reachable {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    {K : SimpleGraph V} (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (h : S.Adj x y) :
    K.Reachable x y := by
  have h := hS.mp h
  rcases h.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hr _ h.1
  · exact (hr _ h.2.1).symm

private theorem lift_two_edges {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b)
    (h₁ : G.Adj a x ∨ K.Reachable a x)
    (h₂ : G.Adj x b ∨ K.Reachable x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ v ∈ p.support, (v ∈ c.support → v = a ∨ v = x ∨ v = b) ∧
        (v ∉ c.support → K.Reachable x v)) := by
  classical
  by_cases haxG : G.Adj a x
  · by_cases hxbG : G.Adj x b
    · refine ⟨.cons haxG hxbG.toWalk, ?_, by simp, ?_, ?_⟩
      · simp [Walk.isPath_def, Adj.toWalk, hax, hxb, hab]
      · rintro (hn | hn) <;> contradiction
      · intro v hv
        have hm : v = a ∨ v = x ∨ v = b := by simpa [Adj.toWalk] using hv
        exact ⟨fun _ => hm, fun hn => False.elim (hm.elim (fun e => hn (e ▸ ha))
          (fun h => h.elim (fun e => hn (e ▸ hx)) (fun e => hn (e ▸ hb))))⟩
    · obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hattach hsingle hx hb hxb
        (h₂.resolve_left hxbG)
      refine ⟨.cons haxG p, ?_, by simp; omega, by simp; omega, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hm => (hinside a hm ha).elim hax hab, hp.support_nodup⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun _ => Or.inl rfl, fun hn => (hn ha).elim⟩
        · exact ⟨fun h => Or.inr (hinside _ hv h), fun _ => hr _ hv⟩
  · by_cases hxbG : G.Adj x b
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hattach hsingle hx ha hax.symm hreach.symm
      refine ⟨(Walk.cons hxbG.symm p).reverse, ?_, by simp; omega, by simp; omega, ?_⟩
      · apply Walk.IsPath.reverse
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hm => (hinside b hm hb).elim hxb.symm hab.symm, hp.support_nodup⟩
      · intro v hv
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun hn => (hn hb).elim⟩
        · exact ⟨fun h => (hinside _ hv h).elim (fun e => Or.inr (Or.inl e)) Or.inl,
            fun _ => hr _ hv⟩
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hattach hsingle ha hb hab
        (hreach.trans (h₂.resolve_left hxbG))
      refine ⟨p, hp, by omega, ?_, fun v hv => ⟨?_, fun _ => hreach.symm.trans (hr _ hv)⟩⟩
      · rintro _ (h | h) <;> contradiction
      · exact fun h => (hinside v hv h).imp_right Or.inr

private theorem lift_through_representative {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hxA : x ∈ A) (hab : a ≠ b)
    (h₁ : (c.toSubgraph.spanningCoe ⊔ S).Adj a x)
    (h₂ : (c.toSubgraph.spanningCoe ⊔ S).Adj x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ [a, x]) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ [a, x], center ∈ A ∧ K.Reachable center vertex)) := by
  have liftEdge (y z : V) (h : (c.toSubgraph.spanningCoe ⊔ S).Adj y z) :
      G.Adj y z ∨ K.Reachable y z :=
    h.elim (fun hd => Or.inl (c.toSubgraph.adj_sub hd)) (fun hs => Or.inr (star_reachable hS hr hs))
  obtain ⟨p, hp, hl, hs, ht⟩ := lift_two_edges hK hc hattach hsingle ha hx hb h₁.ne h₂.ne hab
    (liftEdge _ _ h₁) (liftEdge _ _ h₂)
  refine ⟨p, hp, hl, hs, fun v hv => ⟨?_, ?_⟩⟩
  · intro hvR
    rcases (ht v (List.mem_of_mem_dropLast hv)).1 (List.mem_toFinset.mp hvR) with e | e | e
    · simp [e]
    · simp [e]
    · exact False.elim (path_dropLast_avoids_end hp (e ▸ hv))
  · exact fun hn => ⟨x, by simp, hxA,
      (ht v (List.mem_of_mem_dropLast hv)).2 (fun h => hn (List.mem_toFinset.mpr h))⟩

private theorem lift_auxiliary_walk {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {a b : V} (q : (c.toSubgraph.spanningCoe ⊔ S).Walk a b)
    (ha : a ∉ A) (hb : b ∉ A) (hR : q.support ⊆ c.support) (ht : q.IsTrail)
    (hn : q.support.dropLast.Nodup) :
    ∃ p : G.Walk a b, q.length ≤ p.length ∧ p.support.dropLast.Nodup ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  classical
  generalize hlength : q.length = n
  induction n using Nat.strong_induction_on generalizing a b
  rename_i n ih
  cases q with
  | nil => exact ⟨.nil, by rw [← hlength]; simp, by simp, by simp⟩
  | @cons a x b h₁ q =>
    by_cases hxA : x ∈ A
    · cases q with
      | nil => exact (hb hxA).elim
      | @cons _ y _ h₂ q =>
        have hR' : q.support ⊆ c.support := fun _ h =>
          hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hay : a ≠ y := by
          rintro rfl
          have hne := (List.nodup_cons.mp ht.edges_nodup).1
          exact hne (List.mem_cons.mpr (Or.inl (Sym2.eq_swap)))
        obtain ⟨s, hs, hlen, _, htrack⟩ := lift_through_representative hK hc hattach hsingle hS hr
          (hR (by simp)) (hR (by simp)) (hR' q.start_mem_support) hxA hay h₁ h₂
        let t := Walk.cons h₁ h₂.toWalk
        have htq : (t.append q).support.dropLast.Nodup := hn
        have hyA := auxiliary_independent hS hA h₂ hxA
        have hqN := (List.nodup_append'.mp ((dropLast_append_walk t q) ▸ htq)).2.1
        have hlt : q.length < n := by
          simp only [Walk.length_cons] at hlength
          omega
        obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hyA hb hR'
          ht.of_cons.of_cons hqN rfl
        have hsT : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using htrack
        refine ⟨s.append p, ?_, append_tracked _ _ hsep t q s p htq
          (hs.support_nodup.sublist (List.dropLast_sublist _)) hpN hsT hpT⟩
        rw [← hlength]
        simp only [Walk.length_append, Walk.length_cons]
        omega
    · have h₁G : G.Adj a x := by
        rcases h₁ with hd | hs
        · exact c.toSubgraph.adj_sub hd
        · exact (hS.mp hs).2.2.elim (fun h => (hxA h.2.2).elim) (fun h => (ha h.2.2).elim)
      have hR' : q.support ⊆ c.support := fun _ h => hR (List.mem_cons_of_mem _ h)
      rw [dropLast_cons_walk] at hn
      have hlt : q.length < n := by
        simp only [Walk.length_cons] at hlength
        omega
      obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hxA hb hR'
        ht.of_cons (List.nodup_cons.mp hn).2 rfl
      have hsT : (∀ vertex ∈ h₁G.toWalk.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ h₁.toWalk.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ h₁.toWalk.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.dropLast_cons_cons,
          List.dropLast_singleton, List.mem_singleton]
        rintro _ rfl
        exact ⟨fun _ => rfl, fun hn => False.elim (hn (List.mem_toFinset.mpr (hR (by simp))))⟩
      have htq : (h₁.toWalk.append q).support.dropLast.Nodup := by
        change (Walk.cons h₁ q).support.dropLast.Nodup
        exact dropLast_cons_walk h₁ q ▸ hn
      refine ⟨h₁G.toWalk.append p, ?_, append_tracked _ _ hsep h₁.toWalk q h₁G.toWalk p htq
        (by simp [Adj.toWalk]) hpN hsT hpT⟩
      rw [← hlength]
      simp only [Walk.length_append, Adj.toWalk, Walk.length_cons, Walk.length_nil, Nat.zero_add]
      omega

private theorem longer_cycle_of_mixed {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hattach : ∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x)
    (hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support},
      G.Adj a x → G.Adj a y → (G.induce {v : V | v ∉ c.support}).Reachable x y)
    (hchord : ¬ HasChord c) {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {v : V} {d : (c.toSubgraph.spanningCoe ⊔ S).Walk v v}
    (hd : d.IsCycle) (hds : d.support.toFinset = c.support.toFinset)
    {x y z : V} (hx : x ∈ A) (hxy : d.toSubgraph.Adj x y) (hxz : d.toSubgraph.Adj x z)
    (hry : c.toSubgraph.Adj x y) (hrz : ¬c.toSubgraph.Adj x z) :
    ∃ p : G.Walk y y, p.IsCycle ∧ c.length < p.length := by
  classical
  obtain ⟨w, hw, hws, hwe⟩ := orient_through_edge hd hxy.symm
  have hwR : w.support.toFinset = c.support.toFinset := by
    refine Eq.trans ?_ hds
    ext t
    simp only [List.mem_toFinset, ← Walk.mem_verts_toSubgraph, hwe]
  have hl : w.length = c.length := by rw [← rim_card hw, ← rim_card hc.1, hwR]
  have hwL := hw.three_le_length
  have hz : w.getVert 2 = z := by
    have hn : z ∈ w.toSubgraph.neighborSet (w.getVert 1) := by
      change w.toSubgraph.Adj w.snd z
      rw [hws, hwe]
      exact hxz
    rw [hw.neighborSet_toSubgraph_internal (i := 1) (by decide) (by omega)] at hn
    have hzy : z ≠ y := fun e => hrz (e ▸ hry)
    exact (by simpa [hzy] using hn : z = w.getVert 2).symm
  cases w with
  | nil => simp at hwL
  | @cons _ a _ h₁ q =>
    simp only [Walk.snd_cons] at hws
    subst a
    cases q with
    | nil => simp at hwL
    | @cons _ b _ h₂ q =>
      simp at hz
      subst b
      have hR : (Walk.cons h₁ (Walk.cons h₂ q)).support ⊆ c.support := fun _ ht =>
        List.mem_toFinset.mp (hwR ▸ List.mem_toFinset.mpr ht)
      have hqR : q.support ⊆ c.support := fun _ ht =>
        hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      have hyA := auxiliary_independent hS hA h₁.symm hx
      have hzA := auxiliary_independent hS hA h₂ hx
      have hyz : y ≠ z := fun e => hrz (e ▸ hry)
      have hzG : ¬ G.Adj x z := fun h => hchord ⟨x, z, h, hR (by simp),
        hqR q.start_mem_support, fun he => hrz (Walk.adj_toSubgraph_iff_mem_edges.mpr he)⟩
      obtain ⟨s, hs, _, hsl, hsT⟩ := lift_through_representative hK hc.1 hattach hsingle hS hr
        (hR (by simp)) (hR (by simp)) (hqR q.start_mem_support) hx hyz h₁ h₂
      let t := Walk.cons h₁ h₂.toWalk
      have hn : (t.append q).support.dropLast.Nodup := hw.nodup_dropLast_support
      have hqN := (List.nodup_append'.mp ((dropLast_append_walk t q) ▸ hn)).2.1
      obtain ⟨p, hp, hpN, hpT⟩ := lift_auxiliary_walk hK hc.1 hattach hsingle hS hA hr hsep q hzA hyA hqR
        hw.isTrail.of_cons.of_cons hqN
      have hsT' : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using hsT
      have hnodup := (append_tracked _ _ hsep t q s p hn
        (hs.support_nodup.sublist (List.dropLast_sublist _)) hpN hsT' hpT).1
      have hgain := hsl (Or.inr hzG) (Or.inl (c.toSubgraph.adj_sub hry.symm))
      have hlen : c.length < (s.append p).length := by
        rw [Walk.length_append, ← hl]
        simp only [Walk.length_cons]
        omega
      refine ⟨s.append p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hlen⟩
      have hnonempty : ¬ (s.append p).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have htail := (s.append p).tail_support_perm_dropLast_support.nodup_iff.mpr hnodup
      rw [← Walk.cons_support_tail hnonempty] at htail
      exact Walk.IsPath.mk' htail

end Lifting

theorem single_attach_main : TransversalProp → ParityProp →
    OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H2_R1.H1 := by
  intro transversal parity V _ _ G _ hk _ _ u c hc hattach _ hsingle
  classical
  by_contra hchord
  have hout : ∀ x ∈ c.support, ∃ y, G.Adj x y ∧ y ∉ c.support := by
    intro x hx
    obtain ⟨y, hxy⟩ := hattach x hx
    exact ⟨y.val, hxy, y.property⟩
  let R := c.support.toFinset
  let K : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hK : ∀ ⦃x y : V⦄, K.Adj x y ↔ G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R) :=
    fun _ _ => Iff.rfl
  obtain ⟨A, hAR, hunique, hA⟩ := transversal V K.ConnectedComponent G u c
    K.connectedComponentMk hc.1 (fun x hx => three_in_class hk hK hc.1 hout x hx)
  let r (x : V) := if hx : x ∈ c.support then (hunique x hx).choose else x
  have hr (x : V) (hx : x ∈ R) : r x ∈ R ∧ r x ∈ A ∧ K.Reachable x (r x) := by
    have h := List.mem_toFinset.mp hx
    have hspec := (hunique x h).choose_spec.1
    rw [show r x = (hunique x h).choose from dif_pos h]
    exact ⟨List.mem_toFinset.mpr (hAR _ hspec.1), hspec.1,
      ConnectedComponent.exact hspec.2.symm⟩
  have hsep : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y := by
    intro x y hx hy hxy
    have hun := (hunique x (hAR x hx)).choose_spec.2
    exact (hun x ⟨hx, rfl⟩).trans (hun y ⟨hy, ConnectedComponent.sound hxy.symm⟩).symm
  obtain ⟨a, ha, _⟩ := (hunique u c.start_mem_support).exists
  let S : SimpleGraph V := {
    Adj x y := x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.elim (fun h => h.1 h.2.2) (fun h => h.1 h.2.2)⟩ }
  have hS : ∀ ⦃x y : V⦄, S.Adj x y ↔ x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) := fun _ _ => Iff.rfl
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hry, hrz⟩ :=
    mixed_auxiliary_cycle parity hK hc hattach hsingle A r hS a ha (hAR _ ha) hA hr
  obtain ⟨p, hp, hlen⟩ := longer_cycle_of_mixed hK hc hattach hsingle hchord hS hA
    (fun x hx => (hr x hx).2.2) hsep hd hds hx hxy hxz hry hrz
  exact (not_lt_of_ge (hc.2 y p hp)) hlen

end OMA.P_opg_chords_single_attach

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H2_R1.H1 :=
  OMA.P_opg_chords_single_attach.single_attach_main
    transversal_proof OMA_ThomassenH2.main_H2
