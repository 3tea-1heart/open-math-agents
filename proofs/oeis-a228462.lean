import OMAStatements.S_oeis_a228462

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a228462.lean (via LTS Wiki)

namespace OMA.S_oeis_a228462

open PowerSeries



/-- The largest array whose maxima of three adjacent elements are at most Y: entry j is the
minimum of the Y i over the windows i that contain j. -/
def XS (Y : Fin 5 → ℕ) : Fin 7 → ℕ := ![Y 0, min (Y 0) (Y 1), min (Y 0) (min (Y 1) (Y 2)), min (Y 1) (min (Y 2) (Y 3)), min (Y 2) (min (Y 3) (Y 4)), min (Y 3) (Y 4), Y 4]

/-- y is the array of maxima of XS y (written out). -/
def good (y : Fin 5 → ℕ) : Prop :=
  max (y 0) (max (min (y 0) (y 1)) (min (y 0) (min (y 1) (y 2)))) = y 0 ∧
    max (min (y 0) (y 1)) (max (min (y 0) (min (y 1) (y 2))) (min (y 1) (min (y 2) (y 3)))) = y 1 ∧
    max (min (y 0) (min (y 1) (y 2))) (max (min (y 1) (min (y 2) (y 3))) (min (y 2) (min (y 3) (y 4)))) = y 2 ∧
    max (min (y 1) (min (y 2) (y 3))) (max (min (y 2) (min (y 3) (y 4))) (min (y 3) (y 4))) = y 3 ∧
    max (min (y 2) (min (y 3) (y 4))) (max (min (y 3) (y 4)) (y 4)) = y 4

instance : DecidablePred good := fun x => by unfold good; infer_instance

/-- The count of the arrays with property `good`. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => good (fun i => (y i : ℕ)))).card

/-- Every maxima array satisfies `good` (written out for y k = max (x k) (max (x (k+1))
(x (k+2)))): each x j is at most every y i whose window contains j, hence at most XS y j. -/
lemma core (x0 x1 x2 x3 x4 x5 x6 : ℕ) :
    max ((max x0 (max x1 x2))) (max (min ((max x0 (max x1 x2))) ((max x1 (max x2 x3)))) (min ((max x0 (max x1 x2))) (min ((max x1 (max x2 x3))) ((max x2 (max x3 x4)))))) = (max x0 (max x1 x2)) ∧
    max (min ((max x0 (max x1 x2))) ((max x1 (max x2 x3)))) (max (min ((max x0 (max x1 x2))) (min ((max x1 (max x2 x3))) ((max x2 (max x3 x4))))) (min ((max x1 (max x2 x3))) (min ((max x2 (max x3 x4))) ((max x3 (max x4 x5)))))) = (max x1 (max x2 x3)) ∧
    max (min ((max x0 (max x1 x2))) (min ((max x1 (max x2 x3))) ((max x2 (max x3 x4))))) (max (min ((max x1 (max x2 x3))) (min ((max x2 (max x3 x4))) ((max x3 (max x4 x5))))) (min ((max x2 (max x3 x4))) (min ((max x3 (max x4 x5))) ((max x4 (max x5 x6)))))) = (max x2 (max x3 x4)) ∧
    max (min ((max x1 (max x2 x3))) (min ((max x2 (max x3 x4))) ((max x3 (max x4 x5))))) (max (min ((max x2 (max x3 x4))) (min ((max x3 (max x4 x5))) ((max x4 (max x5 x6))))) (min ((max x3 (max x4 x5))) ((max x4 (max x5 x6))))) = (max x3 (max x4 x5)) ∧
    max (min ((max x2 (max x3 x4))) (min ((max x3 (max x4 x5))) ((max x4 (max x5 x6))))) (max (min ((max x3 (max x4 x5))) ((max x4 (max x5 x6)))) ((max x4 (max x5 x6)))) = (max x4 (max x5 x6)) :=
  ⟨le_antisymm (max_le (le_refl _) (max_le (min_le_left _ _) (min_le_left _ _)))
    (max_le_max (le_max_left _ _) (max_le_max (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)) (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))))),
   le_antisymm (max_le (min_le_right _ _) (max_le ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
    (max_le_max (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)) (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))))),
   le_antisymm (max_le ((min_le_right _ _).trans (min_le_right _ _)) (max_le ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
    (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))))),
   le_antisymm (max_le ((min_le_right _ _).trans (min_le_right _ _)) (max_le ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
    (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (le_min ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))))),
   le_antisymm (max_le ((min_le_right _ _).trans (min_le_right _ _)) (max_le (min_le_right _ _) (le_refl _)))
    (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) (le_min ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))) (max_le_max (le_min ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _))))⟩

lemma XS_lt {N : ℕ} (Y : Fin 5 → ℕ) (h : ∀ i, Y i < N) (j : Fin 7) : XS Y j < N := by
  have := h 0
  fin_cases j <;> simp [XS, h]

/-- y is a maxima array iff it satisfies `good`. -/
lemma mem_iff {n : ℕ} (y : Fin 5 → Fin (n + 1)) :
    (∃ x : Fin 7 → Fin (n + 1), maxima x = y) ↔ good (fun i => (y i : ℕ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact core (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ) (x 3 : ℕ) (x 4 : ℕ) (x 5 : ℕ) (x 6 : ℕ)
  · intro hg
    refine ⟨fun j => ⟨XS (fun i => (y i : ℕ)) j, XS_lt _ (fun i => (y i).isLt) j⟩, ?_⟩
    funext i
    apply Fin.ext
    fin_cases i
    · show max ((y 0 : ℕ)) (max (min ((y 0 : ℕ)) ((y 1 : ℕ))) (min ((y 0 : ℕ)) (min ((y 1 : ℕ)) ((y 2 : ℕ))))) = (y 0 : ℕ)
      exact hg.1
    · show max (min ((y 0 : ℕ)) ((y 1 : ℕ))) (max (min ((y 0 : ℕ)) (min ((y 1 : ℕ)) ((y 2 : ℕ)))) (min ((y 1 : ℕ)) (min ((y 2 : ℕ)) ((y 3 : ℕ))))) = (y 1 : ℕ)
      exact hg.2.1
    · show max (min ((y 0 : ℕ)) (min ((y 1 : ℕ)) ((y 2 : ℕ)))) (max (min ((y 1 : ℕ)) (min ((y 2 : ℕ)) ((y 3 : ℕ)))) (min ((y 2 : ℕ)) (min ((y 3 : ℕ)) ((y 4 : ℕ))))) = (y 2 : ℕ)
      exact hg.2.2.1
    · show max (min ((y 1 : ℕ)) (min ((y 2 : ℕ)) ((y 3 : ℕ)))) (max (min ((y 2 : ℕ)) (min ((y 3 : ℕ)) ((y 4 : ℕ)))) (min ((y 3 : ℕ)) ((y 4 : ℕ)))) = (y 3 : ℕ)
      exact hg.2.2.2.1
    · show max (min ((y 2 : ℕ)) (min ((y 3 : ℕ)) ((y 4 : ℕ)))) (max (min ((y 3 : ℕ)) ((y 4 : ℕ))) ((y 4 : ℕ))) = (y 4 : ℕ)
      exact hg.2.2.2.2

lemma a_eq_b : a = b := by
  funext n
  unfold a b
  rw [Finset.filter_congr (fun y _ => mem_iff y)]

section Patterns

variable {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]

/-- The number of surjective patterns g : Fin k → Fin j with the property. -/
def pc (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : Fin k → Fin j => Function.Surjective g ∧ P (fun i => (g i : ℕ)))).card

variable {P}

/-- The arrays with image S correspond to the surjective patterns onto Fin S.card. -/
theorem fiber_card (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i)))
    {n : ℕ} (S : Finset (Fin (n + 1))) :
    ((Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).filter
      (fun x => Finset.univ.image x = S)).card = pc P S.card := by
  symm
  unfold pc
  apply Finset.card_bij (fun g _ => fun i => S.orderEmbOfFin rfl (g i))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨hs, hp⟩ := hg
    refine ⟨?_, ?_⟩
    · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
        (Fin.valOrderEmb S.card) g
      simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply] at h
      exact h.2 hp
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (g i)
      · intro hy
        have hy' : y ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hy
        obtain ⟨j, hj⟩ := hy'
        obtain ⟨i, hi⟩ := hs j
        exact ⟨i, by rw [hi, hj]⟩
  · intro g₁ _ g₂ _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hp, himg⟩ := hx
    have hmem : ∀ i, x i ∈ S := fun i => by
      rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hx_eq : ∀ i, S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = x i := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro j
        have hj : S.orderEmbOfFin rfl j ∈ Finset.univ.image x := by
          rw [himg]
          exact Finset.orderEmbOfFin_mem S rfl j
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := hj
        refine ⟨i, ?_⟩
        apply (S.orderEmbOfFin rfl).injective
        show S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = S.orderEmbOfFin rfl j
        rw [hx_eq]
        exact hi
      · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
          (Fin.valOrderEmb S.card) (fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩)
        simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply, hx_eq] at h
        exact h.1 hp
    · funext i
      exact hx_eq i

/-- The count of arrays as a sum over pattern sizes. -/
theorem count_eq (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i))) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ Finset.range (k + 1), (n + 1).choose j * pc P j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin (n + 1) => Finset.univ.image x)
    (t := Finset.univ) (by intro x _; simp)]
  refine (Finset.sum_congr rfl (fun S _ => fiber_card hP S)).trans ?_
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := pc P)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, k < j → pc P j = 0 := by
    intro j hj
    unfold pc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨hs, -⟩
    have := Fintype.card_le_of_surjective g hs
    simp only [Fintype.card_fin] at this
    omega
  have e1 : ∑ m ∈ Finset.range (n + 1 + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have e2 : ∑ m ∈ Finset.range (k + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [hz m (by omega), mul_zero]
  rw [e1, e2]

end Patterns

lemma ch2 (n : ℕ) : ((n + 1).choose 2 : ℚ) = (n + 1) * n / 2 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

lemma ch3 (n : ℕ) : ((n + 1).choose 3 : ℚ) = (n + 1) * n * (n - 1) / 6 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, ch2]
    push_cast
    ring

lemma ch4 (n : ℕ) : ((n + 1).choose 4 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) / 24 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, ch3]
    push_cast
    ring

lemma ch5 (n : ℕ) : ((n + 1).choose 5 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) * (n - 3) / 120 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, ch4]
    push_cast
    ring

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 5 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, ← e₁.monotone.map_max, ← e₁.monotone.map_min, ← e₂.monotone.map_max,
    ← e₂.monotone.map_min, EmbeddingLike.apply_eq_iff_eq]

set_option maxHeartbeats 4000000 in
lemma pcv : pc good 0 = 0 ∧ pc good 1 = 1 ∧ pc good 2 = 15 ∧ pc good 3 = 43 ∧ pc good 4 = 44 ∧ pc good 5 = 16 :=
  by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The closed form a(n) = Sum_j c_j binomial(n+1, j). -/
lemma a_eq (n : ℕ) : (a n : ℚ) =
    1 * (n + 1) + 15 * ((n + 1) * n / 2) + 43 * ((n + 1) * n * (n - 1) / 6) + 44 * ((n + 1) * n * (n - 1) * (n - 2) / 24) + 16 * ((n + 1) * n * (n - 1) * (n - 2) * (n - 3) / 120) := by
  have h := count_eq hP n
  rw [a_eq_b]
  unfold b
  rw [h]
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pcv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3, p4, p5]
  push_cast
  simp only [ch2, ch3, ch4, ch5]
  simp
  ring

lemma values : a 1 = 17 ∧ a 2 = 91 ∧ a 3 = 310 ∧ a 4 = 821 ∧ a 5 = 1847 ∧ a 6 = 3703 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← Nat.cast_inj (R := ℚ), a_eq]
    norm_num

/-- Barker's recurrence, for n > 6. -/
theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+7 := ⟨n-7,by omega⟩
  apply Int.cast_injective (α := ℚ)
  simp (disch := omega) [a_eq]
  ring

set_option maxHeartbeats 1200000 in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 6 =
    X * (17 - 11 * X + 19 * X ^ 2 - 14 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := values
  ext (_|_|_|_|_|_|_|m) <;>
    simp [v1,v2,v3,v4,v5,v6,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_mul_C,coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  have h := recurrence (m+7) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

end OMA.S_oeis_a228462

theorem OMA.solution : type_of% @OMA.S_oeis_a228462.main :=
  ⟨OMA.S_oeis_a228462.recurrence, OMA.S_oeis_a228462.gf⟩
