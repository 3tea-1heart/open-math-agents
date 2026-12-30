import OMAReductions.R_efx_existence_additive_R1
import Mathlib

-- Reduction efx-existence-additive.R1.H2.R1 of step efx-existence-additive.R1.H2
-- Credit: @minimumnz

namespace OMA.R_efx_existence_additive_R1_H2_R1

/-!
We preserve strict bundle comparisons by scaling and rounding, then work
with positive integer values. At fixed excess m-n, a single good worth at
least every disjoint set of size at most m-n to some agent allows us to
remove both. Positivity makes each residual agent receive a good, bounding
the size of any residual bundle after one deletion. The induction leaves
three agents or a family in which no singleton has this property.

For background on three-agent EFX see Chaudhury, Garg and Mehlhorn,
https://arxiv.org/abs/2002.05119. The three-agent case remains a separate
Lean hypothesis here. The argument uses the positive-deletion convention
of the parent statement, including when some original values vanish.
-/

open OMA.S_efx_existence_additive

/-- Simultaneous upward rounding preserves every strict comparison between
two bundles. Only these strict comparisons can witness a failure of EFX. -/
private lemma integerize {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ w : Fin n → Fin m → ℕ, (∀ i g, 0 < w i g) ∧
      ∀ a, IsEFX (fun i g => (w i g : ℝ)) a → IsEFX v a := by
  classical
  let value (i : Fin n) (s : Finset (Fin m)) : ℝ := ∑ g ∈ s, v i g
  let ratio (p : Fin n × Finset (Fin m) × Finset (Fin m)) : ℝ :=
    ((m : ℝ) + 1) / (value p.1 p.2.1 - value p.1 p.2.2)
  obtain ⟨B, hB⟩ := (Set.finite_range ratio).bddAbove
  let D : ℝ := max B 1
  have hD : 0 ≤ D := le_trans zero_le_one (le_max_right _ _)
  let w (i : Fin n) (g : Fin m) : ℕ := ⌊D * v i g⌋₊ + 1
  have hw (i : Fin n) (g : Fin m) : 0 < w i g := Nat.succ_pos _
  have lower (i : Fin n) (s : Finset (Fin m)) :
      D * value i s ≤ ∑ g ∈ s, (w i g : ℝ) := by
    unfold value
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    simpa only [w, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (D * v i g)).le
  have upper (i : Fin n) (s : Finset (Fin m)) :
      (∑ g ∈ s, (w i g : ℝ)) ≤ D * value i s + m := by
    calc
      _ ≤ ∑ g ∈ s, (D * v i g + 1) := by
        refine Finset.sum_le_sum fun g _ => ?_
        simp only [w, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (Nat.floor_le (mul_nonneg hD (hv i g))) _
      _ = D * value i s + (s.card : ℝ) := by
        simp [value, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ D * value i s + m := by
        have hs : s.card ≤ m := by simpa using Finset.card_le_univ s
        gcongr
  have reflect (i : Fin n) (s t : Finset (Fin m))
      (h : (∑ g ∈ s, (w i g : ℝ)) ≤ ∑ g ∈ t, (w i g : ℝ)) :
      value i s ≤ value i t := by
    by_contra! hlt
    have hratio : ((m : ℝ) + 1) / (value i s - value i t) ≤ D :=
      le_trans (hB (show ratio (i,s,t) ∈ Set.range ratio from ⟨(i,s,t), rfl⟩)) (le_max_left _ _)
    have hgap := (div_le_iff₀ (sub_pos.mpr hlt)).mp hratio
    linarith only [hgap, (lower i s).trans (h.trans (upper i t))]
  refine ⟨w, hw, ?_⟩
  intro a ha i j hij g hg _
  exact reflect i _ _ (ha i j hij g hg (Nat.cast_pos.mpr (hw i g)))

private lemma drop_card {n m : ℕ} {v : Fin n → Fin m → ℝ} {a : Fin m → Fin n}
    (hm : n < m) (hv : ∀ i g, 0 < v i g) (ha : IsEFX v a)
    (j : Fin n) (g : Fin m) (hg : a g = j) :
    (Finset.univ.filter (fun k => a k = j ∧ some k ≠ some g)).card ≤ m - n := by
  obtain ⟨x, y, hxy, hsame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt a (by simpa using hm)
  have hall (i : Fin n) : ∃ k, a k = i := by
    by_contra! hmiss
    have he : bundleVal v a i i none = 0 := by
      simp [bundleVal, hmiss]
    have hp : 0 < bundleVal v a i (a y) (some y) := by
      apply Finset.sum_pos (fun k _ => hv i k)
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame, by simpa using hxy⟩⟩
    exact hp.not_ge ((ha i (a y) (hmiss y).symm y rfl (hv i y)).trans_eq he)
  let s := Finset.univ.filter (fun k => a k = j ∧ some k ≠ some g)
  have hcover : sᶜ.image a = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    by_cases hi : i = j
    · exact Finset.mem_image.mpr ⟨g, by simp [s], hg.trans hi.symm⟩
    obtain ⟨k, hk⟩ := hall i
    exact Finset.mem_image.mpr ⟨k, by simp [s, hk, hi], hk⟩
  have hc := Finset.card_image_le (s := sᶜ) (f := a)
  rw [hcover, Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin] at hc
  change s.card ≤ m - n
  omega

private lemma lift_alloc {n m : ℕ} (i : Fin (n+1)) (g : Fin (m+1))
    (v : Fin (n+1) → Fin (m+1) → ℝ) (a : Fin m → Fin n) :
    ∃ b : Fin (m+1) → Fin (n+1), b g = i ∧
      (∀ t, b (g.succAbove t) = i.succAbove (a t)) ∧
      (∀ s t : Fin n, ∀ o : Option (Fin m),
        bundleVal v b (i.succAbove s) (i.succAbove t) (o.map g.succAbove) =
        bundleVal (fun k l => v (i.succAbove k) (g.succAbove l)) a s t o) ∧
      (∀ t : Fin n, ∀ k : Fin m,
        bundleVal v b i (i.succAbove t) (some (g.succAbove k)) =
        ∑ l ∈ Finset.univ.filter (fun l => a l = t ∧ some l ≠ some k), v i (g.succAbove l)) := by
  let b := Fin.insertNth (α := fun _ => Fin (n+1)) g i (fun t => i.succAbove (a t))
  have hg : b g = i := by simp [b]
  have hb (t : Fin m) : b (g.succAbove t) = i.succAbove (a t) := by simp [b]
  have hsum (s : Fin (n+1)) (t : Fin n) (o : Option (Fin m)) :
      bundleVal v b s (i.succAbove t) (o.map g.succAbove) =
      ∑ l ∈ Finset.univ.filter (fun l => a l = t ∧ some l ≠ o), v s (g.succAbove l) := by
    rw [bundleVal, Finset.sum_filter, Fin.sum_univ_succAbove _ g, Finset.sum_filter]
    cases o <;> simp [hg, hb, Fin.ne_succAbove]
  exact ⟨b, hg, hb, fun s t o => hsum (i.succAbove s) t o, fun t k => hsum i t (some k)⟩


/-- Extend the residual allocation by giving g alone to i. All cardinality
bounds concern bundles *after* removing one good. -/
private lemma extend_singleton {n m : ℕ} (hm : n < m)
    (i : Fin (n+1)) (g : Fin (m+1)) (v : Fin (n+1) → Fin (m+1) → ℝ)
    (hv : ∀ j k, 0 < v j k)
    (hd : ∀ S : Finset (Fin (m+1)), g ∉ S → S.card ≤ m - n →
      (∑ k ∈ S, v i k) ≤ v i g)
    (a : Fin m → Fin n)
    (ha : IsEFX (fun s t => v (i.succAbove s) (g.succAbove t)) a) :
    ∃ b, IsEFX v b := by
  obtain ⟨b, bg, ba, same, cross⟩ := lift_alloc i g v a
  have only (k) : b k = i ↔ k = g := by
    rcases g.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
    · simp [bg]
    · simp [ba, Fin.succAbove_ne]
  have own : bundleVal v b i i none = v i g := by
    simp [bundleVal, only, Finset.sum_filter]
  refine ⟨b, ?_⟩
  intro s t hst k hk hpos
  by_cases ht : t = i
  · rw [ht]
    have hkg := (only k).mp (hk.trans ht)
    subst k
    have hz : bundleVal v b s i (some g) = 0 := by
      simp [bundleVal, only]
    rw [hz]
    exact Finset.sum_nonneg fun l _ => (hv s l).le
  obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq ht
  have hkne : k ≠ g := by
    rintro rfl
    exact ht (hk.symm.trans bg)
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkne
  have hal : a l = t' := (Fin.succAbove_right_injective (p := i)) ((ba l).symm.trans hk)
  by_cases hs : s = i
  · subst s
    rw [own, cross]
    let U := Finset.univ.filter (fun p => a p = t' ∧ some p ≠ some l)
    have hcard : U.card ≤ m - n :=
      drop_card hm (fun _ _ => hv _ _) ha t' l hal
    have hg : g ∉ U.image g.succAbove := by
      simp [Fin.succAbove_ne]
    have h := hd (U.image g.succAbove) hg (Finset.card_image_le.trans hcard)
    rw [Finset.sum_image (Fin.succAbove_right_injective (p := g)).injOn] at h
    exact h
  obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq hs
  have hs't' : s' ≠ t' := fun e => hst (congrArg i.succAbove e)
  rw [show some (g.succAbove l) = (some l).map g.succAbove from rfl,
    same, show (none : Option (Fin (m+1))) = (none : Option (Fin m)).map g.succAbove from rfl,
    same]
  exact ha s' t' hs't' l hal hpos


/-- Three-agent base case, restricted to positive integer values. -/
def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin 3 → Fin m → ℕ), 3 < m → (∀ i g, 0 < w i g) →
    ∃ a, IsEFX (fun i g => (w i g : ℝ)) a

/-- Remaining cases have at least two excess goods. For every agent and
every single good, some disjoint set of at most m-n goods is worth more. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℕ), 4 ≤ n → n + 2 ≤ m →
    (∀ i g, 0 < w i g) →
    (∀ i g, ∃ S : Finset (Fin m), g ∉ S ∧ S.card ≤ m - n ∧
      w i g < ∑ k ∈ S, w i k) →
    ∃ a, IsEFX (fun i g => (w i g : ℝ)) a

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R1.H2 := by
  classical
  intro h1 h2
  have step (n m : ℕ) (w : Fin n → Fin m → ℕ) (hn : 3 ≤ n) (hm : n < m)
      (hw : ∀ i g, 0 < w i g) : ∃ a, IsEFX (fun i g => (w i g : ℝ)) a := by
    induction n generalizing m with
    | zero => omega
    | succ n ih =>
      by_cases he : n = 2
      · subst n
        exact h1 m w hm hw
      have hn' : 3 ≤ n := by omega
      cases m with
      | zero => omega
      | succ m =>
        by_cases h : ∀ i g, ∃ S : Finset (Fin (m+1)), g ∉ S ∧ S.card ≤ m - n ∧
            w i g < ∑ k ∈ S, w i k
        · have enough : n + 1 + 2 ≤ m + 1 := by
            by_contra hsmall
            let i : Fin (n+1) := 0
            obtain ⟨g, _, hmax⟩ := Finset.exists_max_image Finset.univ (w i) Finset.univ_nonempty
            obtain ⟨S, _, hs, hgt⟩ := h i g
            have hle : ∑ k ∈ S, w i k ≤ ∑ _k ∈ S, w i g :=
              Finset.sum_le_sum fun k _ => hmax k (Finset.mem_univ _)
            rw [Finset.sum_const, smul_eq_mul] at hle
            have hb := Nat.mul_le_mul_right (w i g) (show S.card ≤ 1 by omega)
            rw [one_mul] at hb
            exact hgt.not_ge (hle.trans hb)
          exact h2 _ _ w (by omega) enough hw (by simpa using h)
        · push Not at h
          obtain ⟨i, g, hd⟩ := h
          obtain ⟨a, ha⟩ := ih m (fun s t => w (i.succAbove s) (g.succAbove t))
            hn' (by omega) (fun _ _ => hw _ _)
          refine extend_singleton (by omega : n < m) i g (fun s t => (w s t : ℝ))
            (fun s t => Nat.cast_pos.mpr (hw s t)) ?_ a ha
          intro S hg hs
          change (∑ t ∈ S, (w i t : ℝ)) ≤ (w i g : ℝ)
          exact_mod_cast hd S hg hs
  intro n m v hn hm hv
  obtain ⟨w, hw, back⟩ := integerize v hv
  obtain ⟨a, ha⟩ := step n m w hn hm hw
  exact ⟨a, back a ha⟩

end OMA.R_efx_existence_additive_R1_H2_R1
