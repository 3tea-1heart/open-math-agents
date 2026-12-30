import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1

-- Proof of efx-pareto-optimal-allocation-three-types-of-goods.R1.H3.R1.H2.R1.H1
-- Credit: @GusEllerm
-- Original pure-integer Dirichlet simultaneous approximation (pigeonhole) proof.

open Finset

namespace OMA.Proof_efx_pareto_R1_H3_R1_H2_R1_H1

private lemma div_bucket_diff_lt {q n a b : ℕ} (hn : 0 < n)
    (heq : a * q / n = b * q / n) :
    |(a : ℤ) * (q : ℤ) - (b : ℤ) * (q : ℤ)| < (n : ℤ) := by
  have h1 : (a * q / n) * n ≤ a * q := Nat.div_mul_le_self (a * q) n
  have h2 : a * q < (a * q / n + 1) * n := by
    have := Nat.lt_div_mul_add hn (a := a * q)
    linarith
  have h3 : (b * q / n) * n ≤ b * q := Nat.div_mul_le_self (b * q) n
  have h4 : b * q < (b * q / n + 1) * n := by
    have := Nat.lt_div_mul_add hn (a := b * q)
    linarith
  rw [heq] at h1 h2
  rw [add_mul, one_mul] at h2 h4
  rw [abs_lt]
  constructor <;> omega

lemma h1_core (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) (m : Fin 3 → ℕ) (w : Fin n → T)
    (hm_pos : ∀ c, 0 < m c) (hm_sum : (∑ c, m c) = n + d) :
    let k := Fintype.card T
    (k + 4) * ((d + k * 3 * (5 * d) + 2) * ((k + 4) ^ (k + 3) + 1)) < n →
    ∃ (R : Finset (Fin n)) (s : Fin 3 → ℕ),
      0 < R.card ∧ R.card < n ∧ (∀ c, s c < m c) ∧ (∑ c, s c) = R.card ∧
      ∀ (U : Finset T) (V : Finset (Fin 3)),
        (∑ c ∈ V, s c) < (R.filter fun i => w i ∈ U).card →
        (∑ c ∈ V, (m c - s c)) + d + Fintype.card T * 3 * (5 * d) <
          (Rᶜ.filter fun i => w i ∈ U).card := by
  intro k hn_big
  let q : ℕ := k + 4
  let Qmax : ℕ := q ^ (k + 3)
  let B : ℕ := d + k * 3 * (5 * d) + 2
  have hq_pos : 0 < q := by omega
  have hQmax_pos : 0 < Qmax := Nat.pow_pos hq_pos
  have hB_ge2 : 2 ≤ B := by omega
  have hn_gt : q * (B * (Qmax + 1)) < n := hn_big
  have hn_pos : 0 < n := by
    have : 0 < q * (B * (Qmax + 1)) := by positivity
    omega
  -- Counts per agent type
  let N : T → ℕ := fun t => (univ.filter fun i : Fin n => w i = t).card
  have hN_sum : (∑ t : T, N t) = n := by
    have h1 : (∑ t : T, (univ.filter fun i : Fin n => w i = t).card) =
        (univ : Finset (Fin n)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp
      · intro t₁ _ t₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    simpa [N] using h1
  -- Pigeonhole map Fin (Qmax + 1) → (T ⊕ Fin 3 → Fin q)
  let bucket : Fin (Qmax + 1) → (T ⊕ Fin 3 → Fin q) := fun j x =>
    let val := match x with | Sum.inl t => N t | Sum.inr c => m c
    ⟨((j.val * val) % n) * q / n, by
      have hmod : (j.val * val) % n < n := Nat.mod_lt _ hn_pos
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hmod hq_pos)⟩
  have hcard_lt : Fintype.card (T ⊕ Fin 3 → Fin q) < Fintype.card (Fin (Qmax + 1)) := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    dsimp [Qmax, q, k]
    omega
  obtain ⟨j₁, j₂, hjne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val :=
    lt_or_gt_of_ne fun h => hjne (Fin.ext h)
  obtain ⟨a, b, hab_lt, hb_le, hbox⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ Qmax ∧
        (∀ t : T, ((a * N t) % n) * q / n = ((b * N t) % n) * q / n) ∧
        (∀ c : Fin 3, ((a * m c) % n) * q / n = ((b * m c) % n) * q / n) := by
    rcases hlt_or with h | h
    · refine ⟨j₁.val, j₂.val, h, by omega, ?_, ?_⟩
      · intro t; exact congrArg Fin.val (congrFun hbeq (Sum.inl t))
      · intro c; exact congrArg Fin.val (congrFun hbeq (Sum.inr c))
    · refine ⟨j₂.val, j₁.val, h, by omega, ?_, ?_⟩
      · intro t; exact (congrArg Fin.val (congrFun hbeq (Sum.inl t))).symm
      · intro c; exact (congrArg Fin.val (congrFun hbeq (Sum.inr c))).symm
  let Q : ℕ := b - a
  have hQ_pos : 1 ≤ Q := by omega
  have hQ_le : Q ≤ Qmax := by omega
  let r : T → ℕ := fun t => (b * N t) / n - (a * N t) / n
  let s : Fin 3 → ℕ := fun c => (b * m c) / n - (a * m c) / n
  have happrox : ∀ (x : ℕ),
      ((a * x) % n) * q / n = ((b * x) % n) * q / n →
      |(q : ℤ) * ((Q : ℤ) * (x : ℤ) - (((b * x) / n - (a * x) / n : ℕ) : ℤ) * (n : ℤ))| <
        (n : ℤ) := by
    intro x hx
    have hdiv_le : (a * x) / n ≤ (b * x) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right x hab_lt.le)
    have hda : a * x = n * ((a * x) / n) + (a * x) % n := (Nat.div_add_mod (a * x) n).symm
    have hdb : b * x = n * ((b * x) / n) + (b * x) % n := (Nat.div_add_mod (b * x) n).symm
    have hQ_eq : (Q : ℤ) = (b : ℤ) - (a : ℤ) := by dsimp [Q]; omega
    have hr_eq : (((b * x) / n - (a * x) / n : ℕ) : ℤ) =
        (((b * x) / n : ℕ) : ℤ) - (((a * x) / n : ℕ) : ℤ) := by omega
    have hres : (q : ℤ) * ((Q : ℤ) * (x : ℤ) -
        (((b * x) / n - (a * x) / n : ℕ) : ℤ) * (n : ℤ)) =
        (((b * x) % n : ℕ) : ℤ) * (q : ℤ) - (((a * x) % n : ℕ) : ℤ) * (q : ℤ) := by
      rw [hQ_eq, hr_eq]
      have hdaZ : (a : ℤ) * (x : ℤ) = (n : ℤ) * (((a * x) / n : ℕ) : ℤ) + (((a * x) % n : ℕ) : ℤ) := by
        exact_mod_cast hda
      have hdbZ : (b : ℤ) * (x : ℤ) = (n : ℤ) * (((b * x) / n : ℕ) : ℤ) + (((b * x) % n : ℕ) : ℤ) := by
        exact_mod_cast hdb
      linear_combination (q : ℤ) * (hdbZ - hdaZ)
    rw [hres]
    exact div_bucket_diff_lt hn_pos hx.symm
  have hr_err : ∀ t : T, |(q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))| < (n : ℤ) :=
    fun t => happrox (N t) (hbox.1 t)
  have hs_err : ∀ c : Fin 3, |(q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))| < (n : ℤ) :=
    fun c => happrox (m c) (hbox.2 c)
  -- Show ∑ r t = Q
  have hr_sum : (∑ t : T, r t) = Q := by
    have h1 : |(∑ t : T, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ)))| ≤
        ∑ t : T, |(q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ t : T, |(q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))|) ≤
        (k : ℤ) * (n : ℤ) := by
      calc (∑ t : T, |(q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))|)
          ≤ ∑ _t : T, (n : ℤ) := Finset.sum_le_sum fun t _ => (hr_err t).le
        _ = (k : ℤ) * (n : ℤ) := by simp [k]
    have h3 : (∑ t : T, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))) =
        (q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ t : T, r t : ℕ) : ℤ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hN_Z : (∑ t : T, (N t : ℤ)) = (n : ℤ) := by exact_mod_cast hN_sum
      have hr_Z : (∑ t : T, (r t : ℤ)) = ((∑ t : T, r t : ℕ) : ℤ) := by push_cast; rfl
      rw [hN_Z, hr_Z]; ring
    rw [h3] at h1
    have h4 : |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ t : T, r t : ℕ) : ℤ))| < (q : ℤ) * (n : ℤ) := by
      have : (k : ℤ) * (n : ℤ) < (q : ℤ) * (n : ℤ) :=
        mul_lt_mul_of_pos_right (show (k : ℤ) < (q : ℤ) by dsimp [q]; omega) (by positivity)
      linarith
    have hdiff0 : (Q : ℤ) - ((∑ t : T, r t : ℕ) : ℤ) = 0 := by
      by_contra hne
      have habs1 : 1 ≤ |(Q : ℤ) - ((∑ t : T, r t : ℕ) : ℤ)| := Int.one_le_abs hne
      have hqn_pos : (0 : ℤ) < (q : ℤ) * (n : ℤ) := by positivity
      have hmul : (q : ℤ) * (n : ℤ) * 1 ≤
          |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ t : T, r t : ℕ) : ℤ))| := by
        rw [abs_mul, abs_of_pos hqn_pos]
        exact mul_le_mul_of_nonneg_left habs1 hqn_pos.le
      linarith
    omega
  -- Show ∑ s c = Q
  have hs_sum : (∑ c : Fin 3, s c) = Q := by
    have h1 : |(∑ c : Fin 3, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ)))| ≤
        ∑ c : Fin 3, |(q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ c : Fin 3, |(q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))|) <
        3 * (n : ℤ) := by
      have : (∑ c : Fin 3, |(q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))|) <
          ∑ _c : Fin 3, (n : ℤ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hs_err c
      simpa using this
    have h3 : (∑ c : Fin 3, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))) =
        (q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ)) +
        (q : ℤ) * (Q : ℤ) * (d : ℤ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hm_Z : (∑ c : Fin 3, (m c : ℤ)) = (n : ℤ) + (d : ℤ) := by exact_mod_cast hm_sum
      have hs_Z : (∑ c : Fin 3, (s c : ℤ)) = ((∑ c : Fin 3, s c : ℕ) : ℤ) := by push_cast; rfl
      rw [hm_Z, hs_Z]; ring
    rw [h3] at h1
    have hqQd_lt : (q : ℤ) * (Q : ℤ) * (d : ℤ) < (n : ℤ) := by
      have hQ1 : (Q : ℤ) ≤ (Qmax : ℤ) := by exact_mod_cast hQ_le
      have hdB : (d : ℤ) ≤ (B : ℤ) := by
        exact_mod_cast (show d ≤ B by dsimp [B]; omega)
      have hstep : (q : ℤ) * (Q : ℤ) * (d : ℤ) ≤ (q : ℤ) * ((B : ℤ) * ((Qmax : ℤ) + 1)) := by
        have hQd : (Q : ℤ) * (d : ℤ) ≤ (B : ℤ) * ((Qmax : ℤ) + 1) := by
          rw [mul_comm (B : ℤ)]
          exact mul_le_mul (by omega) hdB (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hQd (show (0 : ℤ) ≤ (q : ℤ) by positivity)
        linarith
      have hnZ : (q : ℤ) * ((B : ℤ) * ((Qmax : ℤ) + 1)) < (n : ℤ) := by exact_mod_cast hn_gt
      linarith
    have h4 : |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ))| <
        (q : ℤ) * (n : ℤ) := by
      have htri : |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ))| ≤
          |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ)) +
            (q : ℤ) * (Q : ℤ) * (d : ℤ)| + |(q : ℤ) * (Q : ℤ) * (d : ℤ)| := by
        have := abs_sub ((q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ)) +
            (q : ℤ) * (Q : ℤ) * (d : ℤ)) ((q : ℤ) * (Q : ℤ) * (d : ℤ))
        simpa [add_sub_cancel_right] using this
      have habs_qQd : |(q : ℤ) * (Q : ℤ) * (d : ℤ)| = (q : ℤ) * (Q : ℤ) * (d : ℤ) :=
        abs_of_nonneg (by positivity)
      have h4n : 4 * (n : ℤ) ≤ (q : ℤ) * (n : ℤ) := by
        have hq4 : (4 : ℤ) ≤ (q : ℤ) := by dsimp [q]; omega
        exact mul_le_mul_of_nonneg_right hq4 (by positivity)
      linarith
    have hdiff0 : (Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ) = 0 := by
      by_contra hne
      have habs1 : 1 ≤ |(Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ)| := Int.one_le_abs hne
      have hqn_pos : (0 : ℤ) < (q : ℤ) * (n : ℤ) := by positivity
      have hmul : (q : ℤ) * (n : ℤ) * 1 ≤
          |(q : ℤ) * (n : ℤ) * ((Q : ℤ) - ((∑ c : Fin 3, s c : ℕ) : ℤ))| := by
        rw [abs_mul, abs_of_pos hqn_pos]
        exact mul_le_mul_of_nonneg_left habs1 hqn_pos.le
      linarith
    omega
  -- Show q * Q < n (hence r t ≤ N t and s c < m c)
  have hqQ_lt_n : q * Q < n := by
    have h1 : q * Q ≤ q * (B * (Qmax + 1)) := by
      refine Nat.mul_le_mul_left q ?_
      calc Q ≤ Qmax + 1 := by omega
        _ = 1 * (Qmax + 1) := (Nat.one_mul _).symm
        _ ≤ B * (Qmax + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hQ_lt_n : Q < n := by
    have : Q ≤ q * Q := Nat.le_mul_of_pos_left Q hq_pos
    omega
  have hq_sub_gt : (n : ℤ) < (q : ℤ) * ((n : ℤ) - (Q : ℤ)) := by
    have hq4 : (4 : ℤ) ≤ (q : ℤ) := by dsimp [q]; omega
    have hqQ_Z : (q : ℤ) * (Q : ℤ) < (n : ℤ) := by exact_mod_cast hqQ_lt_n
    have h4n : 4 * (n : ℤ) ≤ (q : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_right hq4 (by positivity)
    linarith
  have hlt_of_err : ∀ {x y : ℕ}, 1 ≤ x →
      |(q : ℤ) * ((Q : ℤ) * (x : ℤ) - (y : ℤ) * (n : ℤ))| < (n : ℤ) → y < x := by
    intro x y hx herr
    have hlo := (abs_lt.mp herr).1
    have h1 : (q : ℤ) * (y : ℤ) * (n : ℤ) < (q : ℤ) * (Q : ℤ) * (x : ℤ) + (n : ℤ) := by
      linarith
    have h2 : (n : ℤ) < (q : ℤ) * ((n : ℤ) - (Q : ℤ)) * (x : ℤ) := by
      have hpos : (0 : ℤ) ≤ (q : ℤ) * ((n : ℤ) - (Q : ℤ)) := by
        have : (0 : ℤ) < (n : ℤ) := by positivity
        linarith
      have hmul : (q : ℤ) * ((n : ℤ) - (Q : ℤ)) * 1 ≤ (q : ℤ) * ((n : ℤ) - (Q : ℤ)) * (x : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hpos
      linarith
    have h3 : ((q : ℤ) * (n : ℤ)) * (y : ℤ) < ((q : ℤ) * (n : ℤ)) * (x : ℤ) := by
      linarith
    have hqn_pos : (0 : ℤ) < (q : ℤ) * (n : ℤ) := by positivity
    have hyx : (y : ℤ) < (x : ℤ) := lt_of_mul_lt_mul_left h3 hqn_pos.le
    omega
  have hr_le : ∀ t : T, r t ≤ N t := by
    intro t
    by_cases hNt : N t = 0
    · simp [r, hNt]
    · exact (hlt_of_err (by omega) (hr_err t)).le
  have hs_lt : ∀ c : Fin 3, s c < m c :=
    fun c => hlt_of_err (hm_pos c) (hs_err c)
  -- Pick subsets R_t ⊆ fiber(t) of cardinality r t and take their disjoint union R
  have hexR : ∀ t : T, ∃ Rt : Finset (Fin n),
      Rt ⊆ (univ.filter fun i : Fin n => w i = t) ∧ Rt.card = r t :=
    fun t => Finset.exists_subset_card_eq (hr_le t)
  choose Rpart hRpart_sub hRpart_card using hexR
  let R : Finset (Fin n) := univ.biUnion Rpart
  have hR_disj : Set.PairwiseDisjoint (↑(univ : Finset T)) Rpart := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp (hRpart_sub t₁ hi1)).2
    have h2 := (Finset.mem_filter.mp (hRpart_sub t₂ hi2)).2
    exact hne (h1.symm.trans h2)
  have hR_card : R.card = Q := by
    dsimp [R]
    rw [Finset.card_biUnion hR_disj]
    simp_rw [hRpart_card]
    exact hr_sum
  have hR_filter : ∀ U : Finset T, (R.filter fun i => w i ∈ U).card = ∑ t ∈ U, r t := by
    intro U
    have heq : R.filter (fun i => w i ∈ U) = U.biUnion Rpart := by
      ext i
      simp only [Finset.mem_filter, R, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨t, hit⟩, hiU⟩
        have hwt : w i = t := (Finset.mem_filter.mp (hRpart_sub t hit)).2
        exact ⟨t, hwt ▸ hiU, hit⟩
      · rintro ⟨t, htU, hit⟩
        have hwt : w i = t := (Finset.mem_filter.mp (hRpart_sub t hit)).2
        exact ⟨⟨t, hit⟩, hwt.symm ▸ htU⟩
    rw [heq, Finset.card_biUnion (hR_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ U)))]
    exact Finset.sum_congr rfl fun t _ => hRpart_card t
  have hRc_filter : ∀ U : Finset T,
      (Rᶜ.filter fun i => w i ∈ U).card = (∑ t ∈ U, N t) - ∑ t ∈ U, r t := by
    intro U
    have htot : (univ.filter fun i : Fin n => w i ∈ U).card = ∑ t ∈ U, N t := by
      have heq : (univ.filter fun i : Fin n => w i ∈ U) =
          U.biUnion fun t => univ.filter fun i : Fin n => w i = t := by
        ext i; simp
      rw [heq, Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    have hpart : (R.filter fun i => w i ∈ U).card + (Rᶜ.filter fun i => w i ∈ U).card =
        (univ.filter fun i : Fin n => w i ∈ U).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; by_cases hi : i ∈ R <;> simp [hi]
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp hi2).1) (Finset.mem_filter.mp hi1).1
    rw [hR_filter U, htot] at hpart
    omega
  refine ⟨R, s, by omega, by omega, hs_lt, by omega, ?_⟩
  intro U V hlt
  rw [hR_filter U] at hlt
  rw [hRc_filter U]
  have hle_N : ∑ t ∈ U, r t ≤ ∑ t ∈ U, N t := Finset.sum_le_sum fun t _ => hr_le t
  have hle_m : ∑ c ∈ V, s c ≤ ∑ c ∈ V, m c := Finset.sum_le_sum fun c _ => (hs_lt c).le
  have hm_sub : (∑ c ∈ V, (m c - s c)) = (∑ c ∈ V, m c) - ∑ c ∈ V, s c := by
    have hadd : (∑ c ∈ V, (m c - s c)) + ∑ c ∈ V, s c = ∑ c ∈ V, m c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hs_lt c).le
    omega
  rw [hm_sub]
  let Δr : ℤ := ((∑ t ∈ U, r t : ℕ) : ℤ) - ((∑ c ∈ V, s c : ℕ) : ℤ)
  let ΔN : ℤ := ((∑ t ∈ U, N t : ℕ) : ℤ) - ((∑ c ∈ V, m c : ℕ) : ℤ)
  have hΔr_ge1 : (1 : ℤ) ≤ Δr := by dsimp [Δr]; omega
  -- Bound |q * (Q * ΔN - Δr * n)| < (|U| + |V|) * n ≤ (k + 3) * n
  have hU_nonempty : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp; simp at hlt
  have hsum_err : |(q : ℤ) * ((Q : ℤ) * ΔN - Δr * (n : ℤ))| <
      ((U.card + V.card : ℕ) : ℤ) * (n : ℤ) := by
    have heq : (q : ℤ) * ((Q : ℤ) * ΔN - Δr * (n : ℤ)) =
        (∑ t ∈ U, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))) -
        (∑ c ∈ V, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.mul_sum,
        ← Finset.sum_mul, ΔN, Δr]
      push_cast
      ring
    rw [heq]
    have hU_lt : |(∑ t ∈ U, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ)))| <
        (U.card : ℤ) * (n : ℤ) := by
      calc |(∑ t ∈ U, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ)))|
          ≤ ∑ t ∈ U, |(q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _t ∈ U, (n : ℤ) := Finset.sum_lt_sum_of_nonempty hU_nonempty fun t _ => hr_err t
        _ = (U.card : ℤ) * (n : ℤ) := by simp
    have hV_le : |(∑ c ∈ V, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ)))| ≤
        (V.card : ℤ) * (n : ℤ) := by
      calc |(∑ c ∈ V, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ)))|
          ≤ ∑ c ∈ V, |(q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ V, (n : ℤ) := Finset.sum_le_sum fun c _ => (hs_err c).le
        _ = (V.card : ℤ) * (n : ℤ) := by simp
    have htri := abs_sub
      (∑ t ∈ U, (q : ℤ) * ((Q : ℤ) * (N t : ℤ) - (r t : ℤ) * (n : ℤ)))
      (∑ c ∈ V, (q : ℤ) * ((Q : ℤ) * (m c : ℤ) - (s c : ℤ) * (n : ℤ)))
    push_cast
    linarith
  have hUV_le : U.card + V.card ≤ k + 3 := by
    have hU : U.card ≤ k := Finset.card_le_univ U
    have hV : V.card ≤ 3 := by
      calc V.card ≤ (univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    omega
  have hUV_Z : ((U.card + V.card : ℕ) : ℤ) * (n : ℤ) ≤ ((k + 3 : ℕ) : ℤ) * (n : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hUV_le) (by positivity)
  have herr_lo : -(((k + 3 : ℕ) : ℤ) * (n : ℤ)) < (q : ℤ) * ((Q : ℤ) * ΔN - Δr * (n : ℤ)) := by
    have := (abs_lt.mp hsum_err).1
    linarith
  -- Step A: q * Q * ΔN > n
  have hqQΔN : (n : ℤ) < (q : ℤ) * (Q : ℤ) * ΔN := by
    have hqΔr : (q : ℤ) * (n : ℤ) ≤ (q : ℤ) * (n : ℤ) * Δr := by
      have hqn_pos : (0 : ℤ) < (q : ℤ) * (n : ℤ) := by positivity
      have := mul_le_mul_of_nonneg_left hΔr_ge1 hqn_pos.le
      linarith
    have hq_eq : (q : ℤ) = ((k + 3 : ℕ) : ℤ) + 1 := by dsimp [q]; omega
    have hq_sub : (q : ℤ) * (n : ℤ) - ((k + 3 : ℕ) : ℤ) * (n : ℤ) = (n : ℤ) := by
      rw [hq_eq]; ring
    linarith
  -- Step B: q * n * Q * (ΔN - Δr) > n * (n - q * Q) > n * q * (B - 2) * Q
  have hn_sub_qQ : (q : ℤ) * ((B - 2 : ℕ) : ℤ) * (Q : ℤ) < (n : ℤ) - (q : ℤ) * (Q : ℤ) := by
    have hnZ : (q : ℤ) * ((B : ℤ) * ((Qmax : ℤ) + 1)) < (n : ℤ) := by exact_mod_cast hn_gt
    have hQZ : (Q : ℤ) ≤ (Qmax : ℤ) + 1 := by omega
    have hBsub : ((B - 2 : ℕ) : ℤ) + 1 ≤ (B : ℤ) := by omega
    have h1 : (((B - 2 : ℕ) : ℤ) + 1) * (Q : ℤ) ≤ (B : ℤ) * ((Qmax : ℤ) + 1) :=
      mul_le_mul hBsub hQZ (by positivity) (by positivity)
    have h2 : (q : ℤ) * ((((B - 2 : ℕ) : ℤ) + 1) * (Q : ℤ)) ≤
        (q : ℤ) * ((B : ℤ) * ((Qmax : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hmain : ((q : ℤ) * (n : ℤ) * (Q : ℤ)) * ((B - 2 : ℕ) : ℤ) <
      ((q : ℤ) * (n : ℤ) * (Q : ℤ)) * (ΔN - Δr) := by
    have hid : ((q : ℤ) * (n : ℤ) * (Q : ℤ)) * (ΔN - Δr) =
        ((n : ℤ) - (Q : ℤ)) * ((q : ℤ) * (Q : ℤ) * ΔN) +
        (Q : ℤ) * ((q : ℤ) * ((Q : ℤ) * ΔN - Δr * (n : ℤ))) := by ring
    rw [hid]
    have h1 : ((n : ℤ) - (Q : ℤ)) * (n : ℤ) < ((n : ℤ) - (Q : ℤ)) * ((q : ℤ) * (Q : ℤ) * ΔN) := by
      have hpos : (0 : ℤ) < (n : ℤ) - (Q : ℤ) := by omega
      exact mul_lt_mul_of_pos_left hqQΔN hpos
    have h2 : -((Q : ℤ) * (((k + 3 : ℕ) : ℤ) * (n : ℤ))) <
        (Q : ℤ) * ((q : ℤ) * ((Q : ℤ) * ΔN - Δr * (n : ℤ))) := by
      have hQp : (0 : ℤ) < (Q : ℤ) := by omega
      have := mul_lt_mul_of_pos_left herr_lo hQp
      linarith
    have h3 : (n : ℤ) * ((q : ℤ) * ((B - 2 : ℕ) : ℤ) * (Q : ℤ)) <
        (n : ℤ) * ((n : ℤ) - (q : ℤ) * (Q : ℤ)) :=
      mul_lt_mul_of_pos_left hn_sub_qQ (by positivity)
    have hq_eq : (q : ℤ) = ((k + 3 : ℕ) : ℤ) + 1 := by dsimp [q]; omega
    have h4 : ((n : ℤ) - (Q : ℤ)) * (n : ℤ) - (Q : ℤ) * (((k + 3 : ℕ) : ℤ) * (n : ℤ)) =
        (n : ℤ) * ((n : ℤ) - (q : ℤ) * (Q : ℤ)) := by
      rw [hq_eq]; ring
    linarith
  have hΔ_gt_B : ((B - 2 : ℕ) : ℤ) < ΔN - Δr := by
    have hpos : (0 : ℤ) < (q : ℤ) * (n : ℤ) * (Q : ℤ) := by positivity
    exact lt_of_mul_lt_mul_left hmain hpos.le
  dsimp [ΔN, Δr, B, k] at hΔ_gt_B
  omega

end OMA.Proof_efx_pareto_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_efx_pareto_R1_H3_R1_H2_R1_H1.h1_core
