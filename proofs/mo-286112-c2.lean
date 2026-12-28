import OMAStatements.S_mo_286112_c2

namespace OMA.P_mo_286112_c2
open OMA.S_mo_286112_c2

lemma region_unique {n k : ℕ} {w : Fin k → Fin n → ℝ} {i j : Fin k} {x : Fin n → ℝ}
    (hi : x ∈ region w i) (hj : x ∈ region w j) : i = j := by
  by_contra h
  exact lt_asymm (hi.2 j (Ne.symm h)) (hj.2 i h)

lemma value_cont {n : ℕ} (a : Fin n → ℝ) : Continuous (value a) := by
  unfold value; fun_prop

lemma region_open {n k : ℕ} (w : Fin k → Fin n → ℝ) (i : Fin k) : IsOpen (region w i) := by
  have : region w i = (⋂ j, {x | 0 < x j}) ∩ ⋂ l, {x | l ≠ i → value (w l) x < value (w i) x} := by
    ext x; simp [region]
  rw [this]
  refine (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_iInter_of_finite fun l => ?_)
  by_cases h : l = i
  · simp [h]
  · simpa [h] using isOpen_lt (value_cont (w l)) (value_cont (w i))

lemma value_comb {n : ℕ} (a x y : Fin n → ℝ) (s t : ℝ) :
    value a (s • x + t • y) = s * value a x + t * value a y := by
  simp only [value, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp; ring

lemma comb_lt {a b c d s t : ℝ} (h1 : a < b) (h2 : c < d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s * a + t * c < s * b + t * d := by
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst h; subst this; linarith
  · nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg ht (sub_pos.2 h2).le]

lemma region_convex {n k : ℕ} (w : Fin k → Fin n → ℝ) (i : Fin k) : Convex ℝ (region w i) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun j => ?_, fun l hl => ?_⟩
  · have := comb_lt (hx.1 j) (hy.1 j) hs ht hst
    simpa using this
  · rw [value_comb, value_comb]
    exact comb_lt (hx.2 l hl) (hy.2 l hl) hs ht hst

lemma count {n k : ℕ} (w : Fin k → Fin n → ℝ) :
    numAreas w = ENat.card {i : Fin k // (region w i).Nonempty} := by
  classical
  have ex : ∀ x : untied w, ∃ i, (x : Fin n → ℝ) ∈ region w i := fun x =>
    ⟨x.2.2.choose, x.2.1, x.2.2.choose_spec⟩
  choose c hc using ex
  let f : untied w → {i : Fin k // (region w i).Nonempty} := fun x => ⟨c x, _, hc x⟩
  have hf : Continuous f := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun x => ?_)
    refine ⟨Subtype.val ⁻¹' region w (c x), (region_open w _).preimage continuous_subtype_val,
      hc x, fun y hy => Subtype.ext (region_unique (hc y) hy)⟩
  refine ENat.card_congr (Equiv.ofBijective hf.connectedComponentsLift ⟨?_, ?_⟩)
  · intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    intro h
    rw [hf.connectedComponentsLift_apply_coe, hf.connectedComponentsLift_apply_coe] at h
    have hxy : c x = c y := congrArg Subtype.val h
    have hsub : region w (c x) ⊆ untied w := fun z hz => ⟨hz.1, c x, hz.2⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' region w (c x) : Set (untied w)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 hsub]
      exact (region_convex w _).isPreconnected
    refine (ConnectedComponents.coe_eq_coe'.2 ?_)
    exact hpre.subset_connectedComponent (by rw [hxy]; exact hc y) (hc x)
  · rintro ⟨i, x, hx⟩
    refine ⟨((⟨x, hx.1, i, hx.2⟩ : untied w) : ConnectedComponents (untied w)), ?_⟩
    rw [hf.connectedComponentsLift_apply_coe]
    exact Subtype.ext (region_unique (hc _) hx)

lemma one_dim {k : ℕ} (w : Fin k → Fin 1 → ℝ) :
    ENat.card {i : Fin k // (region w i).Nonempty} ≤ 1 := by
  rw [ENat.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩
  refine Subtype.ext ?_
  by_contra h
  have h1 := hx.2 j (Ne.symm h)
  have h2 := hy.2 i h
  simp only [value, Fin.sum_univ_one] at h1 h2
  have h1' := lt_of_mul_lt_mul_right h1 (hx.1 0).le
  have h2' := lt_of_mul_lt_mul_right h2 (hy.1 0).le
  exact lt_asymm h1' h2'

lemma one_dim_attained (k : ℕ) (hk : 1 ≤ k) : ∃ w : Fin k → Fin 1 → ℝ,
    (∀ i j, 0 < w i j) ∧ Function.Injective w ∧ numAreas w = 1 := by
  refine ⟨fun i _ => (i : ℝ) + 1, fun i j => by positivity, fun i j h => ?_, ?_⟩
  · have := congrFun h 0
    simp only [add_left_inj, Nat.cast_inj] at this
    exact Fin.ext this
  · rw [count]
    refine le_antisymm (one_dim _) ?_
    rw [ENat.one_le_card_iff_nonempty]
    refine ⟨⟨⟨k - 1, by omega⟩, fun _ => 1, fun _ => one_pos, fun l hl => ?_⟩⟩
    simp only [value, Fin.sum_univ_one, mul_one]
    have : (l : ℕ) < k - 1 := by
      have := l.2
      have h2 : (l : ℕ) ≠ k - 1 := fun h => hl (Fin.ext h)
      omega
    have : ((l : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
    simpa using this

lemma attained (m k : ℕ) : ∃ w : Fin k → Fin (m + 2) → ℝ,
    (∀ i j, 0 < w i j) ∧ Function.Injective w ∧ numAreas w = k := by
  let w : Fin k → Fin (m + 2) → ℝ := fun i =>
    Fin.cons ((i : ℝ) + 1) (Fin.cons ((k : ℝ) ^ 2 + 1 - ((i : ℝ) + 1) ^ 2) fun _ => 1)
  refine ⟨w, fun i j => ?_, fun i j h => ?_, ?_⟩
  · have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ i := by positivity
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · simp only [w, Fin.cons_zero]; positivity
    · simp only [w, Fin.cons_succ, Fin.cons_zero]; nlinarith
    · simp [w]
  · have := congrFun h 0
    simp only [w, Fin.cons_zero, add_left_inj, Nat.cast_inj] at this
    exact Fin.ext this
  · rw [count]
    have hall : ∀ i, (region w i).Nonempty := by
      intro i
      refine ⟨Fin.cons (2 * ((i : ℝ) + 1)) fun _ => 1, fun j => ?_, fun l hl => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; positivity
        · simp
      · have hne : (l : ℝ) - i ≠ 0 := by
          rw [sub_ne_zero]; exact fun h => hl (Fin.ext (by exact_mod_cast h))
        have := sq_pos_of_ne_zero hne
        simp only [value, w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        nlinarith
    rw [ENat.card_congr (Equiv.subtypeUnivEquiv hall)]
    simp

end OMA.P_mo_286112_c2

open OMA.S_mo_286112_c2 OMA.P_mo_286112_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_286112_c2.main := by
  refine ⟨fun n k w _ _ => count w, fun n k hn hk => ⟨?_, ?_⟩⟩
  · by_cases h : n = 1
    · subst h; simpa using one_dim_attained k hk
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [if_neg h]; exact attained m k
  · rintro _ ⟨w, _, _, rfl⟩
    rw [count]
    by_cases h : n = 1
    · subst h; simpa using one_dim w
    · rw [if_neg h]
      calc _ ≤ ENat.card (Fin k) := ENat.card_le_card_of_injective Subtype.val_injective
        _ = k := by simp
