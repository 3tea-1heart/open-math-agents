import OMAReductions.R_arxiv_2602_07563_R2_H1_R1

-- Step arxiv-2602.07563.R2.H1.R1.H1: hypothesis H1 of reduction arxiv-2602.07563.R2.H1.R1
-- Credit: @bdolan02
-- Source problem: Johan Wästlund, arXiv:2602.07563, Conjecture 11.
-- Reductions: @adavidzh (R2, PR #394955) and @ckpxgfnksd-max (R2.H1.R1, PR #396517).

namespace OMA.P_arxiv_2602_07563_R2_H1_R1_H1

open Set MeasureTheory Finset OMA.S_arxiv_2602_07563
open scoped BigOperators Pointwise

private def matchingSet {m n : ℕ} (k : ℕ) (a : Costs m n) : Set ℝ :=
  {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n), v = ∑ i, a (row i) (col i)}

private lemma matchingSet_finite {m n : ℕ} (k : ℕ) (a : Costs m n) :
    (matchingSet k a).Finite := by
  have hsub : matchingSet k a ⊆
      (fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) => ∑ i, a (p.1 i) (p.2 i)) '' Set.univ := by
    rintro v ⟨row, col, rfl⟩
    exact ⟨(row, col), mem_univ _, rfl⟩
  exact ((Set.toFinite (Set.univ : Set ((Fin k ↪ Fin m) × (Fin k ↪ Fin n)))).image _).subset hsub

private lemma matchingSet_nonempty {k m n : ℕ} (km : k ≤ m) (kn : k ≤ n) (a : Costs m n) :
    (matchingSet k a).Nonempty :=
  ⟨_, Fin.castLEEmb km, Fin.castLEEmb kn, rfl⟩

private lemma minCost_nonneg {k m n : ℕ} (km : k ≤ m) (kn : k ≤ n) {a : Costs m n}
    (ha : ∀ i j, 0 ≤ a i j) : 0 ≤ minCost k a := by
  unfold minCost
  apply le_csInf (matchingSet_nonempty km kn a)
  rintro _ ⟨row, col, rfl⟩
  exact Finset.sum_nonneg fun i _ => ha _ _

private def shiftEmb {k m : ℕ} (km : k ≤ m) (hm : 0 < m) (u : Fin m) : Fin k ↪ Fin m where
  toFun r := ⟨(u.val + r.val) % m, Nat.mod_lt _ hm⟩
  inj' := by
    intro r₁ r₂ h
    have hval : (u.val + r₁.val) % m = (u.val + r₂.val) % m := congrArg Fin.val h
    have h1 : r₁.val < m := lt_of_lt_of_le r₁.isLt km
    have h2 : r₂.val < m := lt_of_lt_of_le r₂.isLt km
    have hu : u.val < m := u.isLt
    have hmod (r : ℕ) (hr : r < m) :
        (u.val + r) % m = if u.val + r < m then u.val + r else u.val + r - m := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod r₁.val h1, hmod r₂.val h2] at hval
    ext
    split_ifs at hval <;> omega

private def shiftEquiv {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r < m) : Fin m ≃ Fin m where
  toFun u := ⟨(u.val + r) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + (m - r)) % m, Nat.mod_lt _ hm⟩
  left_inv u := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show u.val + r + (m - r) = u.val + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt u.isLt
  right_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + (m - r) + r = i.val + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt i.isLt

/-- Cyclic-shift averaging bound: `m * n * minCost k a ≤ k * ∑ i, ∑ j, a i j`. -/
private lemma mul_minCost_le_sum {k m n : ℕ} (hk : 0 < k) (km : k ≤ m) (kn : k ≤ n)
    (a : Costs m n) :
    ((m : ℝ) * n) * minCost k a ≤ (k : ℝ) * ∑ i, ∑ j, a i j := by
  have hm : 0 < m := lt_of_lt_of_le hk km
  have hn : 0 < n := lt_of_lt_of_le hk kn
  have hbdd : BddBelow (matchingSet k a) := (matchingSet_finite k a).bddBelow
  have hsum :
      ∑ _u : Fin m, ∑ _v : Fin n, minCost k a ≤
        ∑ u : Fin m, ∑ v : Fin n, ∑ r : Fin k, a (shiftEmb km hm u r) (shiftEmb kn hn v r) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      csInf_le hbdd ⟨shiftEmb km hm u, shiftEmb kn hn v, rfl⟩
  have hlhs : ∑ _u : Fin m, ∑ _v : Fin n, minCost k a = ((m : ℝ) * n) * minCost k a := by
    simp [Finset.sum_const, mul_assoc]
  have hrhs :
      ∑ u : Fin m, ∑ v : Fin n, ∑ r : Fin k, a (shiftEmb km hm u r) (shiftEmb kn hn v r) =
        (k : ℝ) * ∑ i, ∑ j, a i j := by
    calc
      ∑ u : Fin m, ∑ v : Fin n, ∑ r : Fin k, a (shiftEmb km hm u r) (shiftEmb kn hn v r)
          = ∑ u : Fin m, ∑ r : Fin k, ∑ v : Fin n, a (shiftEmb km hm u r) (shiftEmb kn hn v r) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ u : Fin m, ∑ v : Fin n, a (shiftEmb km hm u r) (shiftEmb kn hn v r) :=
            Finset.sum_comm
      _ = ∑ _r : Fin k, ∑ i : Fin m, ∑ j : Fin n, a i j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hrm : r.val < m := lt_of_lt_of_le r.isLt km
            have hrn : r.val < n := lt_of_lt_of_le r.isLt kn
            have hinner : ∀ u : Fin m,
                ∑ v : Fin n, a (shiftEmb km hm u r) (shiftEmb kn hn v r) =
                  ∑ j : Fin n, a (shiftEquiv hm r.val hrm u) j := fun u =>
              Equiv.sum_comp (shiftEquiv hn r.val hrn) (fun j => a (shiftEquiv hm r.val hrm u) j)
            simp_rw [hinner]
            exact Equiv.sum_comp (shiftEquiv hm r.val hrm) (fun i => ∑ j : Fin n, a i j)
      _ = (k : ℝ) * ∑ i, ∑ j, a i j := by simp [Finset.sum_const]
  linarith

/-- Positive homogeneity of `minCost k`. -/
private lemma minCost_smul {k m n : ℕ} {c : ℝ} (hc : 0 ≤ c) (a : Costs m n) :
    minCost k (c • a) = c * minCost k a := by
  have hset : matchingSet k (c • a) = c • matchingSet k a := by
    ext v
    constructor
    · rintro ⟨row, col, rfl⟩
      refine ⟨∑ i, a (row i) (col i), ⟨row, col, rfl⟩, ?_⟩
      change c * ∑ i, a (row i) (col i) = ∑ i, c * a (row i) (col i)
      rw [Finset.mul_sum]
    · rintro ⟨w, ⟨row, col, rfl⟩, rfl⟩
      refine ⟨row, col, ?_⟩
      change c * ∑ i, a (row i) (col i) = ∑ i, c * a (row i) (col i)
      rw [Finset.mul_sum]
  change sInf (matchingSet k (c • a)) = c * sInf (matchingSet k a)
  rw [hset, Real.sInf_smul_of_nonneg hc]
  rfl

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => s.inf' hs (fun b => f b x)) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
    intro hs
    exact (Finset.not_nonempty_empty hs).elim
  | @insert b t hbt ih =>
    intro hs
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert b t).inf' hs (fun c => f c x)) =
          fun x => min (f b x) (t.inf' ht (fun c => f c x)) := by
        ext x
        exact Finset.inf'_insert (f := fun c => f c x) ht
      rw [heq]
      exact (hf b (Finset.mem_insert_self b t)).min
        (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)) ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf b (Finset.mem_singleton_self b)

private lemma continuous_minCost {k m n : ℕ} (km : k ≤ m) (kn : k ≤ n) :
    Continuous (fun a : Costs m n => minCost k a) := by
  classical
  let _ : Fintype ((Fin k ↪ Fin m) × (Fin k ↪ Fin n)) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset ((Fin k ↪ Fin m) × (Fin k ↪ Fin n))).Nonempty :=
    ⟨(Fin.castLEEmb km, Fin.castLEEmb kn), Finset.mem_univ _⟩
  have heq : (fun a : Costs m n => minCost k a) =
      fun a => Finset.univ.inf' hne (fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) =>
        ∑ i, a (p.1 i) (p.2 i)) := by
    ext a
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro p _
      exact csInf_le (matchingSet_finite k a).bddBelow ⟨p.1, p.2, rfl⟩
    · apply le_csInf (matchingSet_nonempty km kn a)
      rintro _ ⟨row, col, rfl⟩
      exact Finset.inf'_le (f := fun p : (Fin k ↪ Fin m) × (Fin k ↪ Fin n) =>
        ∑ i, a (p.1 i) (p.2 i)) (Finset.mem_univ (row, col))
  rw [heq]
  apply continuous_finset_inf'
  intro p _
  fun_prop

private lemma orthant_eq_pi (m n : ℕ) :
    ({a : Costs m n | ∀ i j, 0 ≤ a i j} : Set (Costs m n)) =
      Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin n => Set.Ici (0 : ℝ) := by
  ext a
  simp [Pi.le_def]

private lemma measurableSet_orthant (m n : ℕ) :
    MeasurableSet ({a : Costs m n | ∀ i j, 0 ≤ a i j} : Set (Costs m n)) := by
  rw [orthant_eq_pi]
  exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ici

private lemma integrableOn_prod_exp {m n : ℕ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun a : Costs m n => ∏ i : Fin m, ∏ j : Fin n, Real.exp (-c * a i j))
      {a : Costs m n | ∀ i j, 0 ≤ a i j} volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  have h2 : Integrable (fun row : Fin n → ℝ => ∏ j : Fin n, Real.exp (-c * row j))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ici 0)) :=
    Integrable.fintype_prod (fun _ => h1)
  have h3 : Integrable (fun a : Costs m n => ∏ i : Fin m, ∏ j : Fin n, Real.exp (-c * a i j))
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n =>
        (volume : Measure ℝ).restrict (Set.Ici 0)) :=
    Integrable.fintype_prod (fun _ => h2)
  have hmeas :
      (volume : Measure (Costs m n)).restrict {a : Costs m n | ∀ i j, 0 ≤ a i j} =
        Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n =>
          (volume : Measure ℝ).restrict (Set.Ici 0) := by
    rw [orthant_eq_pi]
    change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin n => Set.Ici (0 : ℝ)) = _
    rw [Measure.restrict_pi_pi]
    congr 1
    funext _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun _ => Set.Ici (0 : ℝ))
  simpa [IntegrableOn, hmeas] using h3

private lemma integrableOn_L {k m n : ℕ} (hk : 0 < k) (km : k ≤ m) (kn : k ≤ n)
    {t : ℝ} (ht : t < ((m : ℝ) * n) / k) :
    IntegrableOn (fun a : Costs m n => Real.exp (t * minCost k a - ∑ i, ∑ j, a i j))
      {a : Costs m n | ∀ i j, 0 ≤ a i j} volume := by
  let R : ℝ := ((m : ℝ) * n) / k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk km)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk kn)
  have hR_pos : 0 < R := by unfold R; positivity
  let c : ℝ := min 1 (1 - t / R)
  have hc_pos : 0 < c := lt_min zero_lt_one (by rw [sub_pos, div_lt_one hR_pos]; exact ht)
  have hdom := integrableOn_prod_exp (m := m) (n := n) hc_pos
  have hcont : Continuous (fun a : Costs m n => Real.exp (t * minCost k a - ∑ i, ∑ j, a i j)) := by
    have hmc := continuous_minCost km kn
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_orthant m n)] with a ha
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hprod : ∏ i : Fin m, ∏ j : Fin n, Real.exp (-c * a i j) =
      Real.exp (-c * ∑ i : Fin m, ∑ j : Fin n, a i j) := by
    simp_rw [← Real.exp_sum, Finset.mul_sum]
  rw [hprod]
  apply Real.exp_le_exp.mpr
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, a i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j
  have hmc0 : 0 ≤ minCost k a := minCost_nonneg km kn ha
  have hmcR : R * minCost k a ≤ ∑ i : Fin m, ∑ j : Fin n, a i j := by
    have havg := mul_minCost_le_sum hk km kn a
    unfold R
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    linarith
  by_cases ht0 : 0 ≤ t
  · have h1 : t * minCost k a ≤ (t / R) * ∑ i, ∑ j, a i j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos]
      nlinarith
    have h2 : c ≤ 1 - t / R := min_le_right _ _
    nlinarith
  · have h1 : t * minCost k a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) hmc0
    have h2 : c ≤ 1 := min_le_left _ _
    nlinarith

private lemma pos_L {k m n : ℕ} (hk : 0 < k) (km : k ≤ m) (kn : k ≤ n)
    {t : ℝ} (ht : t < ((m : ℝ) * n) / k) :
    0 < ∫ a : Costs m n in {a | ∀ i j, 0 ≤ a i j},
      Real.exp (t * minCost k a - ∑ i, ∑ j, a i j) := by
  let D : Set (Costs m n) := {a | ∀ i j, 0 ≤ a i j}
  let Q : Set (Costs m n) :=
    Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1
  have hQD : Q ⊆ D := by
    intro a ha i j
    exact (ha i (mem_univ i) j (mem_univ j)).1
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQ_vol : volume Q = 1 := by
    have hrow : (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.pi_pi]
      simp [Real.volume_Icc]
    change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => (volume : Measure ℝ)) Q = 1
    unfold Q
    rw [Measure.pi_pi]
    rw [Finset.prod_congr rfl fun _ _ => hrow]
    simp
  let M : ℝ := Real.exp (-(|t| + 1) * ((m : ℝ) * n))
  have hM_pos : 0 < M := Real.exp_pos _
  have hintD := integrableOn_L hk km kn ht
  have hintQ : IntegrableOn (fun a : Costs m n => Real.exp (t * minCost k a - ∑ i, ∑ j, a i j))
      Q volume := hintD.mono_set hQD
  have hconst_int : IntegrableOn (fun _ : Costs m n => M) Q volume :=
    integrableOn_const (by rw [hQ_vol]; exact ENNReal.one_ne_top)
  have hQ_lb : ∫ _a : Costs m n in Q, M ≤
      ∫ a : Costs m n in Q, Real.exp (t * minCost k a - ∑ i, ∑ j, a i j) := by
    apply setIntegral_mono_on hconst_int hintQ hQ_meas
    intro a ha
    apply Real.exp_le_exp.mpr
    have ha0 : ∀ i j, 0 ≤ a i j := fun i j => (ha i (mem_univ i) j (mem_univ j)).1
    have ha1 : ∀ i j, a i j ≤ 1 := fun i j => (ha i (mem_univ i) j (mem_univ j)).2
    have hsum_le : ∑ i : Fin m, ∑ j : Fin n, a i j ≤ (m : ℝ) * n := by
      calc
        ∑ i : Fin m, ∑ j : Fin n, a i j ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha1 i j
        _ = (m : ℝ) * n := by simp
    have hmc0 : 0 ≤ minCost k a := minCost_nonneg km kn ha0
    have hmc_le : minCost k a ≤ (m : ℝ) * n := by
      have havg := mul_minCost_le_sum hk km kn a
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk km)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk kn)
      have hk_le : (k : ℝ) ≤ (m : ℝ) * n := by
        have h1 : (k : ℝ) ≤ m := by exact_mod_cast km
        have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (lt_of_lt_of_le hk kn)
        nlinarith
      have hsum0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, a i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha0 i j
      have hprod_le : (k : ℝ) * ∑ i : Fin m, ∑ j : Fin n, a i j ≤ ((m : ℝ) * n) * ((m : ℝ) * n) :=
        mul_le_mul hk_le hsum_le hsum0 (by positivity)
      exact le_of_mul_le_mul_left (havg.trans hprod_le) (mul_pos hm_pos hn_pos)
    have htabs : -|t| * ((m : ℝ) * n) ≤ t * minCost k a := by
      have h1 : -|t| ≤ t := neg_abs_le t
      have h2 : -|t| * minCost k a ≤ t * minCost k a := mul_le_mul_of_nonneg_right h1 hmc0
      have h3 : -|t| * ((m : ℝ) * n) ≤ -|t| * minCost k a := by
        nlinarith [abs_nonneg t]
      linarith
    nlinarith
  have hQ_eq : ∫ _a : Costs m n in Q, M = M := by
    rw [setIntegral_const, Measure.real, hQ_vol, ENNReal.toReal_one, one_smul]
  have hQD_le : ∫ a : Costs m n in Q, Real.exp (t * minCost k a - ∑ i, ∑ j, a i j) ≤
      ∫ a : Costs m n in D, Real.exp (t * minCost k a - ∑ i, ∑ j, a i j) := by
    apply setIntegral_mono_set hintD
    · filter_upwards with a
      exact (Real.exp_pos _).le
    · exact hQD.eventuallyLE
  linarith

/-- Bernoulli's inequality in the form `(2N / (2N - 1))^N ≤ 2` for `1 ≤ N`. -/
private lemma lam_pow_le_two {N : ℕ} (hN : 1 ≤ N) :
    ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1)) ^ N ≤ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hbernoulli : ∀ (r : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → 1 - (r : ℝ) * x ≤ (1 - x) ^ r := by
    intro r x hx0 hx1
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 - (r : ℝ) * x) * (1 - x) ≤ (1 - x) ^ r * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith [mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x)]
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hx1 : 1 / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hhalf : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (N : ℝ))) ^ N := by
    have hb := hbernoulli N (1 / (2 * (N : ℝ))) hx0 hx1
    have hsimp : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp
    linarith
  have hinv : 1 - 1 / (2 * (N : ℝ)) = ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1))⁻¹ := by
    have hden : (2 * (N : ℝ) - 1) ≠ 0 := by linarith
    field_simp
  rw [hinv, inv_pow] at hhalf
  have hlam_pos : 0 < ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1)) ^ N := by
    apply pow_pos
    apply div_pos <;> linarith
  rw [le_inv_comm₀ (by positivity) hlam_pos] at hhalf
  linarith

private lemma finrank_costs (m n : ℕ) : Module.finrank ℝ (Costs m n) = m * n := by
  change Module.finrank ℝ (Fin m → Fin n → ℝ) = m * n
  rw [Module.finrank_pi_fintype]
  simp

end OMA.P_arxiv_2602_07563_R2_H1_R1_H1

open Set MeasureTheory Finset OMA.S_arxiv_2602_07563 OMA.P_arxiv_2602_07563_R2_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2602_07563_R2_H1_R1.H1 := by
  intro k m n _even hk km kn R s hs h L
  have hm_pos_nat : 0 < m := lt_of_lt_of_le hk km
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hk kn
  have hN_ge : 1 ≤ m * n := Nat.mul_pos hm_pos_nat hn_pos_nat
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hN_pos : (0 : ℝ) < (m : ℝ) * n := by positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hs_lt : s < R := (abs_lt.mp hs).2
  have hh_pos : 0 < h := by
    dsimp [h]
    have : 0 < R - s := by linarith
    positivity
  have hsh_lt : s + h < R := by
    dsimp [h]
    have hN1 : (1 : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast hN_ge
    have hRs : 0 < R - s := by linarith
    have hstep : (R - s) / (2 * (m : ℝ) * n) < R - s := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpos_sh : 0 < L (s + h) := pos_L hk km kn hsh_lt
  have hpos_s : 0 < L s := pos_L hk km kn hs_lt
  refine ⟨hpos_sh, ?_⟩
  let D : Set (Costs m n) := {a | ∀ i j, 0 ≤ a i j}
  have hD_meas : MeasurableSet D := measurableSet_orthant m n
  let N : ℕ := m * n
  let lam : ℝ := (2 * (N : ℝ)) / (2 * (N : ℝ) - 1)
  have hN_cast : (N : ℝ) = (m : ℝ) * n := by simp [N]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    apply div_pos <;> linarith
  have hlam_gt_one : 1 < lam := by
    dsimp [lam]
    rw [one_lt_div (by linarith)]
    linarith
  -- Haar scaling change of variables on D: L(s + h) = lam^N * ∫ b in D, g(lam • b)
  let g : Costs m n → ℝ := fun a => Real.exp ((s + h) * minCost k a - ∑ i, ∑ j, a i j)
  have hind_smul : ∀ b : Costs m n, D.indicator g (lam • b) = D.indicator (fun x => g (lam • x)) b := by
    intro b
    have hmem : lam • b ∈ D ↔ b ∈ D := by
      constructor
      · intro hb i j
        have := hb i j
        change 0 ≤ lam * b i j at this
        exact nonneg_of_mul_nonneg_right this hlam_pos
      · intro hb i j
        change 0 ≤ lam * b i j
        exact mul_nonneg hlam_pos.le (hb i j)
    by_cases hb : b ∈ D
    · simp [Set.indicator_of_mem hb, Set.indicator_of_mem (hmem.mpr hb)]
    · simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem (mt hmem.mp hb)]
  have hscale :
      ∫ b : Costs m n in D, g (lam • b) = (lam ^ N)⁻¹ * L (s + h) := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Costs m n))
      (D.indicator g) lam
    rw [finrank_costs m n] at hcomp
    simp_rw [hind_smul] at hcomp
    rw [integral_indicator hD_meas, integral_indicator hD_meas] at hcomp
    have habs : |(lam ^ (m * n))⁻¹| = (lam ^ N)⁻¹ :=
      abs_of_pos (inv_pos.mpr (pow_pos hlam_pos _))
    simpa [L, g, habs, smul_eq_mul] using hcomp
  have hLsh_eq : L (s + h) = lam ^ N * ∫ b : Costs m n in D, g (lam • b) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_pos hlam_pos N).ne', one_mul]
  -- Pointwise comparison on D: g(lam • b) ≤ exp(s * minCost k b - ∑ b)
  have hpoint : ∀ b ∈ D,
      g (lam • b) ≤ Real.exp (s * minCost k b - ∑ i, ∑ j, b i j) := by
    intro b hb
    dsimp [g]
    rw [minCost_smul hlam_pos.le b]
    simp_rw [← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have havg : R * minCost k b ≤ ∑ i : Fin m, ∑ j : Fin n, b i j := by
      have h1 := mul_minCost_le_sum hk km kn b
      dsimp [R]
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
    have hid : lam * (s + h) - s = (lam - 1) * R := by
      have hM1 : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
      have hM2 : 2 * (N : ℝ) ≠ 0 := by positivity
      have hlam_mul : lam * (2 * (N : ℝ) - 1) = 2 * (N : ℝ) :=
        div_mul_cancel₀ _ hM1
      have hh_mul : h * (2 * (N : ℝ)) = R - s := by
        dsimp [h]
        rw [hN_cast, show 2 * (m : ℝ) * n = 2 * ((m : ℝ) * n) by ring]
        exact div_mul_cancel₀ _ (by rw [← hN_cast]; exact hM2)
      apply mul_right_cancel₀ hM1
      calc
        (lam * (s + h) - s) * (2 * (N : ℝ) - 1)
            = lam * (2 * (N : ℝ) - 1) * (s + h) - s * (2 * (N : ℝ) - 1) := by ring
        _ = 2 * (N : ℝ) * (s + h) - s * (2 * (N : ℝ) - 1) := by rw [hlam_mul]
        _ = 2 * (N : ℝ) * s + h * (2 * (N : ℝ)) - s * (2 * (N : ℝ) - 1) := by ring
        _ = 2 * (N : ℝ) * s + (R - s) - s * (2 * (N : ℝ) - 1) := by rw [hh_mul]
        _ = (2 * (N : ℝ) - (2 * (N : ℝ) - 1)) * R := by ring
        _ = (lam * (2 * (N : ℝ) - 1) - (2 * (N : ℝ) - 1)) * R := by rw [hlam_mul]
        _ = (lam - 1) * R * (2 * (N : ℝ) - 1) := by ring
    have hstep : (lam * (s + h) - s) * minCost k b ≤ (lam - 1) * ∑ i, ∑ j, b i j := by
      rw [hid, mul_assoc]
      exact mul_le_mul_of_nonneg_left havg (by linarith)
    linarith
  -- Integrability of g(lam • b) on D
  have hint_s : IntegrableOn (fun b : Costs m n => Real.exp (s * minCost k b - ∑ i, ∑ j, b i j))
      D volume := integrableOn_L hk km kn hs_lt
  have hint_scaled : IntegrableOn (fun b : Costs m n => g (lam • b)) D volume := by
    have hcont : Continuous (fun b : Costs m n => g (lam • b)) := by
      have hmc := continuous_minCost km kn
      dsimp [g]
      fun_prop
    refine hint_s.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with b hb
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpoint b hb
  have hint_le : ∫ b : Costs m n in D, g (lam • b) ≤ L s :=
    setIntegral_mono_on hint_scaled hint_s hD_meas hpoint
  have hbern : lam ^ N ≤ 2 := lam_pow_le_two hN_ge
  calc
    L (s + h) = lam ^ N * ∫ b : Costs m n in D, g (lam • b) := hLsh_eq
    _ ≤ lam ^ N * L s := mul_le_mul_of_nonneg_left hint_le (pow_pos hlam_pos N).le
    _ ≤ 2 * L s := mul_le_mul_of_nonneg_right hbern hpos_s.le
