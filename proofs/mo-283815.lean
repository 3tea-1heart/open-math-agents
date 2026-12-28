import OMAStatements.S_mo_283815

open OMA.S_mo_283815

namespace OMA.P_mo_283815

noncomputable section

open scoped InnerProductSpace ComplexOrder

/-! ### Section 1: The free group on 2 generators is ICC -/

abbrev G := FreeGroup (Fin 2)

lemma reduce_eq_self_of_isChain {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool),
      L.IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) →
      FreeGroup.reduce L = L
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: L, h => by
    have hxy : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
      cases h with
      | cons_cons h1 _ => exact h1
    have hrest : (y :: L).IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
      cases h with
      | cons_cons _ h2 => exact h2
    have ih := reduce_eq_self_of_isChain (y :: L) hrest
    rw [FreeGroup.reduce.cons, ih]
    dsimp only
    rw [if_neg hxy]

lemma isChain_reduce {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    (FreeGroup.reduce L).IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
  induction L with
  | nil => simp [FreeGroup.reduce_nil]
  | cons x L ih =>
    rw [FreeGroup.reduce.cons]
    cases hr : FreeGroup.reduce L with
    | nil => simp
    | cons y tl =>
      dsimp only
      rw [hr] at ih
      split_ifs with h
      · cases ih with
        | singleton => exact .nil
        | cons_cons _ htl => exact htl
      · exact .cons_cons h ih

lemma isChain_toWord (w : G) :
    w.toWord.IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
  simpa [FreeGroup.reduce_toWord] using isChain_reduce w.toWord

lemma isChain_replicate {α : Type*} [DecidableEq α] (n : ℕ) (c : α × Bool) :
    (List.replicate n c).IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ] at ih ⊢
      exact .cons_cons (by intro ⟨_, h⟩; cases c.2 <;> simp at h) ih

lemma isChain_append {α : Type*} {R : α → α → Prop} :
    ∀ {L₁ L₂ : List α}, L₁.IsChain R → L₂.IsChain R →
      (∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, R a b) →
      (L₁ ++ L₂).IsChain R
  | [], _, _, h₂, _ => h₂
  | [a], [], h₁, _, _ => by simpa using h₁
  | [a], b :: L₂, _, h₂, hlink => by
    simp only [List.singleton_append]
    exact .cons_cons (hlink a (by simp) b (by simp)) h₂
  | a :: x :: L₁, L₂, h₁, h₂, hlink => by
    cases h₁ with
    | cons_cons hax hrest =>
      have ih := isChain_append hrest h₂ (fun z hz b hb => hlink z (by simpa using hz) b hb)
      exact .cons_cons hax ih

lemma getLast?_append_of_ne_nil {α : Type*} (L₁ L₂ : List α) (hL₂ : L₂ ≠ []) :
    (L₁ ++ L₂).getLast? = L₂.getLast? := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
    rw [List.cons_append, List.getLast?_cons, ih]
    cases h : L₂.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hL₂
    | some b => rfl

lemma isChain_conj_word (L : List (Fin 2 × Bool)) (hLne : L ≠ [])
    (hL : L.IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)))
    (c : Fin 2 × Bool)
    (hhead : ∀ b ∈ L.head?, ¬ (c.1 = b.1 ∧ c.2 = !b.2))
    (hlast : ∀ a ∈ L.getLast?, ¬ (a.1 = c.1 ∧ a.2 = c.2))
    (n : ℕ) :
    (List.replicate n c ++ L ++ List.replicate n (c.1, !c.2)).IsChain
      (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
  have h1 : (List.replicate n c ++ L).IsChain (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
    refine isChain_append (isChain_replicate n c) hL fun a ha b hb => ?_
    have hac : a = c := List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha)
    subst hac
    exact hhead b hb
  refine isChain_append h1 (isChain_replicate n (c.1, !c.2)) fun a ha b hb => ?_
  have hbc : b = (c.1, !c.2) := List.eq_of_mem_replicate (List.mem_of_mem_head? hb)
  subst hbc
  rw [getLast?_append_of_ne_nil _ _ hLne] at ha
  simpa using hlast a ha

def genPow (c : Fin 2 × Bool) (n : ℕ) : G :=
  (if c.2 then FreeGroup.of c.1 else (FreeGroup.of c.1)⁻¹) ^ n

lemma toWord_genPow (c : Fin 2 × Bool) (n : ℕ) :
    (genPow c n).toWord = List.replicate n c := by
  unfold genPow
  cases hc : c.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction n with
    | zero => simp [FreeGroup.toWord_one]
    | succ n ih =>
      rw [pow_succ, FreeGroup.toWord_mul, ih]
      have h1 : ((FreeGroup.of c.1)⁻¹ : G).toWord = [(c.1, false)] := by
        rw [FreeGroup.toWord_inv, FreeGroup.toWord_of]; rfl
      rw [h1, List.replicate_succ']
      have hch : (List.replicate n (c.1, false) ++ [(c.1, false)]).IsChain
          (fun a b => ¬ (a.1 = b.1 ∧ a.2 = !b.2)) := by
        rw [← List.replicate_succ']
        exact isChain_replicate (n + 1) (c.1, false)
      have := reduce_eq_self_of_isChain _ hch
      simpa [← hc] using this
  · simp only [↓reduceIte, FreeGroup.toWord_of_pow]
    rw [show c = (c.1, true) from Prod.ext rfl hc]

lemma toWord_genPow_inv (c : Fin 2 × Bool) (n : ℕ) :
    ((genPow c n)⁻¹).toWord = List.replicate n (c.1, !c.2) := by
  rw [FreeGroup.toWord_inv, toWord_genPow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, FreeGroup.invRev_cons, ih, List.replicate_succ']
    rfl

lemma freeGroup_icc (w : G) (hw : w ≠ 1) :
    ∃ f : ℕ → G, Function.Injective (fun n => f n * w * (f n)⁻¹) := by
  have hLne : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  cases hhd : w.toWord.head? with
  | none => exact absurd (List.head?_eq_none_iff.mp hhd) hLne
  | some hd =>
    cases hlt : w.toWord.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlt) hLne
    | some lt =>
      have hex : ∃ c : Fin 2 × Bool,
          ¬ (c.1 = hd.1 ∧ c.2 = !hd.2) ∧ ¬ (lt.1 = c.1 ∧ lt.2 = c.2) := by
        by_cases h1 : ¬ ((0 : Fin 2) = hd.1 ∧ true = !hd.2) ∧ ¬ (lt.1 = 0 ∧ lt.2 = true)
        · exact ⟨(0, true), h1⟩
        · by_cases h2 : ¬ ((0 : Fin 2) = hd.1 ∧ false = !hd.2) ∧ ¬ (lt.1 = 0 ∧ lt.2 = false)
          · exact ⟨(0, false), h2⟩
          · refine ⟨(1, true), ?_⟩
            rcases hd with ⟨hd1, hd2⟩
            rcases lt with ⟨lt1, lt2⟩
            fin_cases hd1 <;> fin_cases lt1 <;> cases hd2 <;> cases lt2 <;> simp at h1 h2 ⊢
      obtain ⟨c, hc1, hc2⟩ := hex
      refine ⟨genPow c, fun m n hmn => ?_⟩
      have hword : ∀ k : ℕ,
          (genPow c k * w * (genPow c k)⁻¹).toWord =
            List.replicate k c ++ w.toWord ++ List.replicate k (c.1, !c.2) := by
        intro k
        calc (genPow c k * w * (genPow c k)⁻¹).toWord
            = FreeGroup.reduce (FreeGroup.reduce (List.replicate k c ++ w.toWord) ++
                List.replicate k (c.1, !c.2)) := by
              rw [FreeGroup.toWord_mul, FreeGroup.toWord_mul, toWord_genPow, toWord_genPow_inv]
          _ = FreeGroup.reduce (FreeGroup.reduce (List.replicate k c ++ w.toWord) ++
                FreeGroup.reduce (List.replicate k (c.1, !c.2))) := by
              rw [FreeGroup.reduce_replicate]
          _ = FreeGroup.reduce ((List.replicate k c ++ w.toWord) ++ List.replicate k (c.1, !c.2)) :=
              FreeGroup.reduce_append_reduce_reduce
          _ = List.replicate k c ++ w.toWord ++ List.replicate k (c.1, !c.2) :=
              reduce_eq_self_of_isChain _ (isChain_conj_word w.toWord hLne (isChain_toWord w) c
                (fun b hb => by rw [hhd] at hb; cases hb; exact hc1)
                (fun a ha => by rw [hlt] at ha; cases ha; exact hc2) k)
      have hlen := congrArg (fun x => x.toWord.length) hmn
      rw [hword m, hword n] at hlen
      simp only [List.length_append, List.length_replicate] at hlen
      omega

instance : Infinite G := by
  refine Infinite.of_injective (fun n : ℕ => FreeGroup.of (0 : Fin 2) ^ n) fun m n hmn => ?_
  have h := congrArg (fun x : G => x.toWord.length) hmn
  simp only [FreeGroup.toWord_of_pow, List.length_replicate] at h
  exact h

/-! ### Section 2: Hilbert space H = l2(Fin 4 × G) and basic operators -/

abbrev Idx := Fin 4 × G

noncomputable abbrev H := lp (fun _ : Idx => ℂ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma summ (x : H) : Summable fun p => ‖x p‖ ^ 2 := by
  have := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)
  simpa [two_toReal, Real.rpow_two] using this

lemma memℓp_of_summ {f : Idx → ℂ} (h : Summable fun p => ‖f p‖ ^ 2) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa [two_toReal, Real.rpow_two] using h

lemma sq_norm (x : H) : ‖x‖ ^ 2 = ∑' p, ‖x p‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa [two_toReal, Real.rpow_two] using this

lemma ext_H {x y : H} (h : ∀ p, x p = y p) : x = y := Subtype.ext (funext h)

noncomputable def e (p : Idx) : H := lp.single 2 p (1 : ℂ)

lemma e_apply (p q : Idx) : (e p) q = if q = p then 1 else 0 := by
  simp only [e, lp.single_apply, Pi.single_apply]

lemma inner_e (p : Idx) (x : H) : ⟪e p, x⟫_ℂ = x p := by
  simp [e, lp.inner_single_left]

lemma e_inner (p : Idx) (x : H) : ⟪x, e p⟫_ℂ = (starRingEnd ℂ) (x p) := by
  simp [e, lp.inner_single_right]

lemma norm_e (p : Idx) : ‖e p‖ = 1 := by
  have h : ‖e p‖ ^ 2 = 1 := by
    rw [sq_norm]
    rw [tsum_eq_single p (fun q hq => by simp [e_apply, hq])]
    simp [e_apply]
  nlinarith [norm_nonneg (e p)]

lemma e_orthonormal : Orthonormal ℂ e := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_e, e_apply]

lemma ext_op_e {X Y : H →L[ℂ] H} (h : ∀ p : Idx, X (e p) = Y (e p)) : X = Y := by
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := nat_lit 2)) fun p => ?_
  refine ContinuousLinearMap.ext fun c => ?_
  have h1 : lp.singleContinuousLinearMap ℂ (fun _ : Idx => ℂ) 2 p c = c • e p := by
    apply ext_H; intro q
    simp only [lp.singleContinuousLinearMap_apply, e_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    by_cases hqp : q = p
    · subst hqp; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hqp, hqp]
  simp only [ContinuousLinearMap.comp_apply, h1, map_smul, h p]

lemma separable_H : TopologicalSpace.SeparableSpace H := by
  let D : Set H := Set.range fun (f : Idx →₀ (ℚ × ℚ)) =>
    f.sum fun p c => ((c.1 : ℂ) + (c.2 : ℂ) * Complex.I) • e p
  refine ⟨⟨D, Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hsum : HasSum (fun p : Idx => lp.single 2 p (x p)) x :=
    lp.hasSum_single ENNReal.ofNat_ne_top x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum (ε / 2) (by linarith)).exists
  have happrox : ∀ p : Idx, ∃ q : ℚ × ℚ,
      ‖x p - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ < ε / (2 * (s.card + 1)) := by
    intro p
    have hδ : 0 < ε / (4 * (s.card + 1)) := by positivity
    obtain ⟨q₁, hq₁⟩ := exists_rat_near (x p).re hδ
    obtain ⟨q₂, hq₂⟩ := exists_rat_near (x p).im hδ
    refine ⟨(q₁, q₂), ?_⟩
    have hre : ((x p - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I))).re = (x p).re - q₁ := by simp
    have him : ((x p - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I))).im = (x p).im - q₂ := by simp
    calc ‖x p - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I)‖
        ≤ |(x p - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I)).re| +
          |(x p - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(x p).re - q₁| + |(x p).im - q₂| := by rw [hre, him]
      _ < ε / (4 * (s.card + 1)) + ε / (4 * (s.card + 1)) := add_lt_add hq₁ hq₂
      _ = ε / (2 * (s.card + 1)) := by field_simp; ring
  choose q hq using happrox
  let f : Idx →₀ (ℚ × ℚ) := Finsupp.onFinset s (fun p => if p ∈ s then q p else 0)
    (fun p hp => by by_contra hps; simp [hps] at hp)
  let y : H := f.sum fun p c => ((c.1 : ℂ) + (c.2 : ℂ) * Complex.I) • e p
  have hyD : y ∈ D := ⟨f, rfl⟩
  have hy_eq : y = ∑ p ∈ s, ((q p).1 + (q p).2 * Complex.I : ℂ) • e p := by
    dsimp [y]
    rw [Finsupp.sum_of_support_subset f Finsupp.support_onFinset_subset _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [f, hp]
  have hx_eq : ∑ p ∈ s, lp.single 2 p (x p) = ∑ p ∈ s, x p • e p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    apply ext_H; intro r
    simp [lp.single_apply, Pi.single_apply, e_apply]
  have hdist1 : ‖(∑ p ∈ s, x p • e p) - x‖ < ε / 2 := by
    rw [hx_eq, dist_eq_norm] at hs
    exact hs
  have hdist2 : ‖y - ∑ p ∈ s, x p • e p‖ < ε / 2 := by
    rw [hy_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ p ∈ s, (((q p).1 + (q p).2 * Complex.I : ℂ) • e p - x p • e p)‖
        ≤ ∑ p ∈ s, ‖((q p).1 + (q p).2 * Complex.I : ℂ) • e p - x p • e p‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ s, ‖((q p).1 + (q p).2 * Complex.I : ℂ) - x p‖ * ‖e p‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← sub_smul, norm_smul]
      _ = ∑ p ∈ s, ‖x p - ((q p).1 + (q p).2 * Complex.I : ℂ)‖ := by
          refine Finset.sum_congr rfl fun p _ => by rw [norm_e, mul_one, norm_sub_rev]
      _ ≤ ∑ _p ∈ s, ε / (2 * (s.card + 1)) := by
          refine Finset.sum_le_sum fun p _ => (hq p).le
      _ = s.card * (ε / (2 * (s.card + 1))) := by simp
      _ < ε / 2 := by
          have hs1 : (s.card : ℝ) < s.card + 1 := by linarith
          calc (s.card : ℝ) * (ε / (2 * (s.card + 1)))
              < (s.card + 1) * (ε / (2 * (s.card + 1))) :=
                mul_lt_mul_of_pos_right hs1 (by positivity)
            _ = ε / 2 := by
                have hpos : (s.card : ℝ) + 1 ≠ 0 := by positivity
                field_simp
  have hdist : dist y x < ε := by
    rw [dist_eq_norm]
    calc ‖y - x‖ = ‖(y - ∑ p ∈ s, x p • e p) + ((∑ p ∈ s, x p • e p) - x)‖ := by
          congr 1; abel
      _ ≤ ‖y - ∑ p ∈ s, x p • e p‖ + ‖(∑ p ∈ s, x p • e p) - x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist2 hdist1
      _ = ε := add_halves ε
  exact ⟨y, Metric.mem_ball.mpr hdist, hyD⟩

/-! #### Matrix units E i j -/

def E_fun (i j : Fin 4) (x : H) : Idx → ℂ := fun p => if p.1 = i then x (j, p.2) else 0

lemma summ_E (i j : Fin 4) (x : H) : Summable fun p => ‖E_fun i j x p‖ ^ 2 := by
  have hsub : Summable fun g : G => ‖x (j, g)‖ ^ 2 :=
    (summ x).comp_injective (fun g₁ g₂ h => (Prod.ext_iff.mp h).2)
  have hprod : Summable fun p : Idx => if p.1 = i then ‖x (j, p.2)‖ ^ 2 else 0 := by
    rw [summable_prod_of_nonneg (fun p => by dsimp; split_ifs <;> positivity)]
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using hsub
      · simpa [hk] using summable_zero
    · exact summable_of_finite_support (Set.toFinite _)
  refine hprod.congr fun p => ?_
  dsimp [E_fun]
  split_ifs <;> simp

def E_lin (i j : Fin 4) : H →ₗ[ℂ] H where
  toFun x := ⟨E_fun i j x, memℓp_of_summ (summ_E i j x)⟩
  map_add' x y := by
    apply ext_H; intro p
    simp only [E_fun, lp.coeFn_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    apply ext_H; intro p
    simp only [E_fun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

lemma norm_E_lin (i j : Fin 4) (x : H) : ‖E_lin i j x‖ ≤ 1 * ‖x‖ := by
  have h : ‖E_lin i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    have h1 : (∑' p : Idx, ‖(E_lin i j x) p‖ ^ 2) = ∑' g : G, ‖x (j, g)‖ ^ 2 := by
      have hs : Summable fun p : Idx => ‖(E_lin i j x) p‖ ^ 2 := summ (E_lin i j x)
      rw [hs.tsum_prod]
      rw [tsum_eq_single i (fun k hk => by simp [E_lin, E_fun, hk])]
      simp [E_lin, E_fun]
    have h2 : (∑' g : G, ‖x (j, g)‖ ^ 2) ≤ ∑' p : Idx, ‖x p‖ ^ 2 := by
      have hs : Summable fun p : Idx => ‖x p‖ ^ 2 := summ x
      rw [hs.tsum_prod, tsum_fintype (f := fun k : Fin 4 => ∑' g : G, ‖x (k, g)‖ ^ 2)]
      exact Finset.single_le_sum (f := fun k : Fin 4 => ∑' g : G, ‖x (k, g)‖ ^ 2)
        (fun k _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  rw [one_mul]
  nlinarith [norm_nonneg (E_lin i j x), norm_nonneg x]

def E (i j : Fin 4) : H →L[ℂ] H := LinearMap.mkContinuous (E_lin i j) 1 (norm_E_lin i j)

lemma E_apply (i j : Fin 4) (x : H) (p : Idx) :
    (E i j x) p = if p.1 = i then x (j, p.2) else 0 := rfl

lemma E_e (i j k : Fin 4) (g : G) :
    E i j (e (k, g)) = if j = k then e (i, g) else 0 := by
  apply ext_H; intro ⟨m, h⟩
  by_cases hm : m = i <;> by_cases hjk : j = k <;> simp [E_apply, e_apply, hm, hjk]

lemma E_mul_E (i j k l : Fin 4) :
    E i j * E k l = if j = k then E i l else 0 := by
  refine ContinuousLinearMap.ext fun x => ext_H fun ⟨m, g⟩ => ?_
  simp only [mul_apply_eq_comp, E_apply]
  by_cases hjk : j = k <;> by_cases hm : m = i <;> simp [E_apply, hjk, hm]

lemma star_E (i j : Fin 4) : star (E i j) = E j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hL : Summable fun p : Idx => ⟪(E j i x) p, y p⟫_ℂ := lp.summable_inner (E j i x) y
  have hR : Summable fun p : Idx => ⟪x p, (E i j y) p⟫_ℂ := lp.summable_inner x (E i j y)
  rw [hL.tsum_prod, hR.tsum_prod]
  rw [tsum_eq_single j (fun k hk => by simp [E_apply, hk])]
  rw [tsum_eq_single i (fun k hk => by simp [E_apply, hk])]
  simp [E_apply]

lemma sum_E_diag : (∑ i : Fin 4, E i i) = 1 := by
  refine ContinuousLinearMap.ext fun x => ext_H fun ⟨k, g⟩ => ?_
  rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [E_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single k (fun i _ hi => if_neg (Ne.symm hi)) (fun h => absurd (Finset.mem_univ k) h),
    if_pos rfl]

/-! #### Left and Right group translations L g and R g -/

def L_lin (g : G) : H →ₗ[ℂ] H where
  toFun x := ⟨fun p => x (p.1, g⁻¹ * p.2), memℓp_of_summ <| by
    have hinj : Function.Injective (fun p : Idx => (p.1, g⁻¹ * p.2)) :=
      fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ h => by
        rcases Prod.ext_iff.mp h with ⟨hi, hh⟩
        exact Prod.ext hi (mul_left_cancel hh)
    exact (summ x).comp_injective hinj⟩
  map_add' x y := by apply ext_H; intro p; rfl
  map_smul' c x := by apply ext_H; intro p; rfl

lemma norm_L_lin (g : G) (x : H) : ‖L_lin g x‖ ≤ 1 * ‖x‖ := by
  have h : ‖L_lin g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    let eG : Idx ≃ Idx := ⟨fun p => (p.1, g⁻¹ * p.2), fun p => (p.1, g * p.2),
      fun ⟨i, h⟩ => by simp, fun ⟨i, h⟩ => by simp⟩
    exact eG.tsum_eq (fun p => ‖x p‖ ^ 2)
  rw [one_mul]
  nlinarith [norm_nonneg (L_lin g x), norm_nonneg x]

def L (g : G) : H →L[ℂ] H := LinearMap.mkContinuous (L_lin g) 1 (norm_L_lin g)

lemma L_apply (g : G) (x : H) (p : Idx) : (L g x) p = x (p.1, g⁻¹ * p.2) := rfl

lemma L_one : L 1 = 1 := by
  ext x p; simp [L_apply]

lemma L_mul (g h : G) : L (g * h) = L g * L h := by
  ext x p; simp [L_apply, mul_assoc]

lemma star_L (g : G) : star (L g) = L g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let eG : Idx ≃ Idx := ⟨fun p => (p.1, g * p.2), fun p => (p.1, g⁻¹ * p.2),
    fun ⟨i, h⟩ => by simp, fun ⟨i, h⟩ => by simp⟩
  rw [← eG.tsum_eq (fun p => ⟪x p, (L g y) p⟫_ℂ)]
  congr 1; funext ⟨i, h⟩
  simp [L_apply, eG]

lemma L_E_comm (g : G) (i j : Fin 4) : L g * E i j = E i j * L g := by
  refine ContinuousLinearMap.ext fun x => ext_H fun ⟨k, h⟩ => ?_
  simp only [mul_apply_eq_comp, L_apply, E_apply]

lemma L_e (g : G) (i : Fin 4) (h : G) : L g (e (i, h)) = e (i, g * h) := by
  apply ext_H; intro ⟨k, m⟩
  rw [L_apply, e_apply, e_apply]
  have : (k = i ∧ g⁻¹ * m = h) ↔ (k = i ∧ m = g * h) := by
    constructor <;> rintro ⟨rfl, hm⟩
    · exact ⟨rfl, by rw [← hm, mul_inv_cancel_left]⟩
    · exact ⟨rfl, by rw [hm, inv_mul_cancel_left]⟩
  simpa [Prod.ext_iff] using if_congr this rfl rfl

def R_lin (g : G) : H →ₗ[ℂ] H where
  toFun x := ⟨fun p => x (p.1, p.2 * g), memℓp_of_summ <| by
    have hinj : Function.Injective (fun p : Idx => (p.1, p.2 * g)) :=
      fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ h => by
        rcases Prod.ext_iff.mp h with ⟨hi, hh⟩
        exact Prod.ext hi (mul_right_cancel hh)
    exact (summ x).comp_injective hinj⟩
  map_add' x y := by apply ext_H; intro p; rfl
  map_smul' c x := by apply ext_H; intro p; rfl

lemma norm_R_lin (g : G) (x : H) : ‖R_lin g x‖ ≤ 1 * ‖x‖ := by
  have h : ‖R_lin g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    let eG : Idx ≃ Idx := ⟨fun p => (p.1, p.2 * g), fun p => (p.1, p.2 * g⁻¹),
      fun ⟨i, h⟩ => by simp, fun ⟨i, h⟩ => by simp⟩
    exact eG.tsum_eq (fun p => ‖x p‖ ^ 2)
  rw [one_mul]
  nlinarith [norm_nonneg (R_lin g x), norm_nonneg x]

def R (g : G) : H →L[ℂ] H := LinearMap.mkContinuous (R_lin g) 1 (norm_R_lin g)

lemma R_apply (g : G) (x : H) (p : Idx) : (R g x) p = x (p.1, p.2 * g) := rfl

lemma R_one : R 1 = 1 := by
  ext x p; simp [R_apply]

lemma R_mul (g h : G) : R (g * h) = R g * R h := by
  refine ContinuousLinearMap.ext fun x => ext_H fun p => ?_
  simp [R_apply, mul_assoc]

lemma star_R (g : G) : star (R g) = R g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let eG : Idx ≃ Idx := ⟨fun p => (p.1, p.2 * g⁻¹), fun p => (p.1, p.2 * g),
    fun ⟨i, h⟩ => by simp, fun ⟨i, h⟩ => by simp⟩
  rw [← eG.tsum_eq (fun p => ⟪x p, (R g y) p⟫_ℂ)]
  congr 1; funext ⟨i, h⟩
  simp [R_apply, eG]

lemma R_E_comm (g : G) (i j : Fin 4) : R g * E i j = E i j * R g := by
  refine ContinuousLinearMap.ext fun x => ext_H fun ⟨k, h⟩ => ?_
  simp only [mul_apply_eq_comp, R_apply, E_apply]

lemma L_R_comm (g h : G) : L g * R h = R h * L g := by
  refine ContinuousLinearMap.ext fun x => ext_H fun ⟨k, m⟩ => ?_
  simp only [mul_apply_eq_comp, L_apply, R_apply, mul_assoc]

lemma R_e (g : G) (i : Fin 4) (h : G) : R g (e (i, h)) = e (i, h * g⁻¹) := by
  apply ext_H; intro ⟨k, m⟩
  rw [R_apply, e_apply, e_apply]
  have : (k = i ∧ m * g = h) ↔ (k = i ∧ m = h * g⁻¹) := by
    constructor <;> rintro ⟨rfl, hm⟩
    · exact ⟨rfl, by rw [← hm, mul_inv_cancel_right]⟩
    · exact ⟨rfl, by rw [hm, inv_mul_cancel_right]⟩
  simpa [Prod.ext_iff] using if_congr this rfl rfl

/-! ### Section 3: The single generator T and characterization of generatedBy T -/

def genA : G := FreeGroup.of 0
def genB : G := FreeGroup.of 1

def HT : H →L[ℂ] H := ∑ i : Fin 4, ((i.val + 1 : ℂ)) • E i i

def KT : H →L[ℂ] H :=
  E 0 1 + E 1 0 + E 1 2 + E 2 1 + E 2 3 + E 3 2 +
    E 0 2 * L genA + L genA⁻¹ * E 2 0 +
    E 0 3 * L genB + L genB⁻¹ * E 3 0

def T_op : H →L[ℂ] H := HT + Complex.I • KT

lemma star_HT : star HT = HT := by
  unfold HT
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, star_E]
  have : star (i.val + 1 : ℂ) = (i.val + 1 : ℂ) := by simp
  rw [this]

lemma star_KT : star KT = KT := by
  unfold KT
  simp only [star_add, star_mul, star_E, star_L, inv_inv]
  abel

lemma HT_eq_T_add_star : HT = ((1 / 2 : ℂ)) • (T_op + star T_op) := by
  unfold T_op
  rw [star_add, star_smul, star_HT, star_KT, Complex.star_def, Complex.conj_I]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [smul_apply, add_apply]
  module

lemma KT_eq_T_sub_star : KT = (-(Complex.I / 2)) • (T_op - star T_op) := by
  unfold T_op
  rw [star_add, star_smul, star_HT, star_KT, Complex.star_def, Complex.conj_I]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [smul_apply, sub_apply, add_apply]
  have hsq : -(Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
    calc -(Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 1 / 2 := by ring
  calc KT x = (1 / 2 : ℂ) • KT x + (1 / 2 : ℂ) • KT x := by module
    _ = (-(Complex.I / 2) * Complex.I) • KT x + (-(Complex.I / 2) * Complex.I) • KT x := by rw [hsq]
    _ = (-(Complex.I / 2)) • (HT x + Complex.I • KT x - (HT x + -Complex.I • KT x)) := by module

lemma mem_commutant_T_iff (y : H →L[ℂ] H) :
    y ∈ (generatedBy T_op).commutant ↔
      (∀ i j : Fin 4, y * E i j = E i j * y) ∧ (∀ g : G, y * L g = L g * y) := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro hy
    have hT_mem : T_op ∈ generatedBy T_op := by
      rw [generatedBy]
      exact (StarSubalgebra.mem_centralizer_iff _).mpr fun z hz => by
        have hz' := Set.mem_centralizer_iff.mp hz
        have h1 := (hz' T_op (Set.mem_insert _ _)).symm
        have h2 := congrArg star (hz' (star T_op) (Set.mem_insert_of_mem _ rfl))
        simp only [star_mul, star_star] at h2
        exact ⟨h1, h2⟩
    have hsT_mem : star T_op ∈ generatedBy T_op := star_mem hT_mem
    have hyT : y * T_op = T_op * y := (hy T_op hT_mem).symm
    have hysT : y * star T_op = star T_op * y := (hy (star T_op) hsT_mem).symm
    have hyHT : y * HT = HT * y := by
      rw [HT_eq_T_add_star, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hyT, hysT]
    have hyKT : y * KT = KT * y := by
      rw [KT_eq_T_sub_star, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hyT, hysT]
    have hdiag : ∀ i j : Fin 4, i ≠ j → E i i * y * E j j = 0 := by
      intro i j hij
      have h1 := congrArg (fun z => E i i * z * E j j) hyHT
      have hL : E i i * (y * HT) * E j j = ((j.val + 1 : ℂ)) • (E i i * y * E j j) := by
        simp only [HT, mul_assoc, Finset.mul_sum, Finset.sum_mul,
          mul_smul_comm, smul_mul_assoc]
        rw [Finset.sum_eq_single j
          (fun k _ hk => by rw [E_mul_E, if_neg hk, mul_zero, mul_zero, smul_zero])
          (fun h => absurd (Finset.mem_univ j) h)]
        rw [E_mul_E, if_pos rfl, ← mul_assoc]
      have hR : E i i * (HT * y) * E j j = ((i.val + 1 : ℂ)) • (E i i * y * E j j) := by
        simp only [HT, mul_assoc, Finset.mul_sum, Finset.sum_mul,
          mul_smul_comm, smul_mul_assoc]
        rw [Finset.sum_eq_single i
          (fun k _ hk => by rw [← mul_assoc (E i i), E_mul_E, if_neg hk.symm, zero_mul, smul_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        rw [← mul_assoc (E i i), E_mul_E, if_pos rfl, ← mul_assoc]
      rw [hL, hR] at h1
      have hsub : ((j.val + 1 : ℂ) - (i.val + 1 : ℂ)) • (E i i * y * E j j) = 0 := by
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hz
      · exfalso
        apply hij
        apply Fin.ext
        have : (j.val : ℂ) = (i.val : ℂ) := by linear_combination hc
        exact_mod_cast this.symm
      · exact hz
    have hyE_diag : ∀ i : Fin 4, y * E i i = E i i * y := by
      intro i
      have h1 : y * E i i = (∑ k : Fin 4, E k k) * (y * E i i) := by rw [sum_E_diag, one_mul]
      have h2 : E i i * y = (E i i * y) * (∑ k : Fin 4, E k k) := by rw [sum_E_diag, mul_one]
      rw [h1, Finset.sum_mul]
      rw [Finset.sum_eq_single i (fun k _ hk => by
        simpa [mul_assoc] using hdiag k i hk) (fun h => absurd (Finset.mem_univ i) h)]
      rw [h2, Finset.mul_sum]
      rw [Finset.sum_eq_single i (fun k _ hk => by
        simpa [mul_assoc] using hdiag i k hk.symm) (fun h => absurd (Finset.mem_univ i) h)]
      simp only [mul_assoc]
    have hcomm_entry : ∀ i j : Fin 4, y * (E i i * KT * E j j) = (E i i * KT * E j j) * y := by
      intro i j
      have h := congrArg (fun z => E i i * z * E j j) hyKT
      calc y * (E i i * KT * E j j)
          = (y * E i i) * KT * E j j := by simp [mul_assoc]
        _ = (E i i * y) * KT * E j j := by rw [hyE_diag i]
        _ = E i i * (y * KT) * E j j := by simp [mul_assoc]
        _ = E i i * (KT * y) * E j j := h
        _ = E i i * KT * (y * E j j) := by simp [mul_assoc]
        _ = E i i * KT * (E j j * y) := by rw [hyE_diag j]
        _ = (E i i * KT * E j j) * y := by simp [mul_assoc]
    have hE3 : ∀ i k l j : Fin 4,
        E i i * E k l * E j j = if i = k ∧ l = j then E i j else 0 := by
      intro i k l j
      by_cases hik : i = k
      · subst hik; by_cases hlj : l = j <;> simp [E_mul_E, hlj]
      · simp [E_mul_E, hik]
    have hEL : ∀ (i k l j : Fin 4) (g : G),
        E i i * (E k l * L g) * E j j = if i = k ∧ l = j then E i j * L g else 0 := by
      intro i k l j g
      calc E i i * (E k l * L g) * E j j
          = (E i i * E k l) * (L g * E j j) := by simp [mul_assoc]
        _ = (E i i * E k l) * (E j j * L g) := by rw [L_E_comm]
        _ = (E i i * E k l * E j j) * L g := by simp [mul_assoc]
        _ = (if i = k ∧ l = j then E i j else 0) * L g := by rw [hE3]
        _ = if i = k ∧ l = j then E i j * L g else 0 := by split_ifs <;> simp
    have hLE : ∀ (i k l j : Fin 4) (g : G),
        E i i * (L g * E k l) * E j j = if i = k ∧ l = j then L g * E i j else 0 := by
      intro i k l j g
      calc E i i * (L g * E k l) * E j j
          = (E i i * L g) * (E k l * E j j) := by simp [mul_assoc]
        _ = (L g * E i i) * (E k l * E j j) := by rw [L_E_comm]
        _ = L g * (E i i * E k l * E j j) := by simp [mul_assoc]
        _ = L g * (if i = k ∧ l = j then E i j else 0) := by rw [hE3]
        _ = if i = k ∧ l = j then L g * E i j else 0 := by split_ifs <;> simp
    have hy01 : y * E 0 1 = E 0 1 * y := by
      have h := hcomm_entry 0 1
      have h01 : E 0 0 * KT * E 1 1 = E 0 1 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h01] at h
    have hy10 : y * E 1 0 = E 1 0 * y := by
      have h := hcomm_entry 1 0
      have h10 : E 1 1 * KT * E 0 0 = E 1 0 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h10] at h
    have hy12 : y * E 1 2 = E 1 2 * y := by
      have h := hcomm_entry 1 2
      have h12 : E 1 1 * KT * E 2 2 = E 1 2 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h12] at h
    have hy21 : y * E 2 1 = E 2 1 * y := by
      have h := hcomm_entry 2 1
      have h21 : E 2 2 * KT * E 1 1 = E 2 1 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h21] at h
    have hy23 : y * E 2 3 = E 2 3 * y := by
      have h := hcomm_entry 2 3
      have h23 : E 2 2 * KT * E 3 3 = E 2 3 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h23] at h
    have hy32 : y * E 3 2 = E 3 2 * y := by
      have h := hcomm_entry 3 2
      have h32 : E 3 3 * KT * E 2 2 = E 3 2 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h32] at h
    have hy02 : y * E 0 2 = E 0 2 * y := by
      rw [show E 0 2 = E 0 1 * E 1 2 from by simp [E_mul_E]]
      rw [← mul_assoc, hy01, mul_assoc, hy12, ← mul_assoc]
    have hy20 : y * E 2 0 = E 2 0 * y := by
      rw [show E 2 0 = E 2 1 * E 1 0 from by simp [E_mul_E]]
      rw [← mul_assoc, hy21, mul_assoc, hy10, ← mul_assoc]
    have hy03 : y * E 0 3 = E 0 3 * y := by
      rw [show E 0 3 = E 0 2 * E 2 3 from by simp [E_mul_E]]
      rw [← mul_assoc, hy02, mul_assoc, hy23, ← mul_assoc]
    have hy30 : y * E 3 0 = E 3 0 * y := by
      rw [show E 3 0 = E 3 2 * E 2 0 from by simp [E_mul_E]]
      rw [← mul_assoc, hy32, mul_assoc, hy20, ← mul_assoc]
    have hyE : ∀ i j : Fin 4, y * E i j = E i j * y := by
      have h0j : ∀ j : Fin 4, y * E 0 j = E 0 j * y := fun j => by
        fin_cases j <;> [exact hyE_diag 0; exact hy01; exact hy02; exact hy03]
      have hi0 : ∀ i : Fin 4, y * E i 0 = E i 0 * y := fun i => by
        fin_cases i <;> [exact hyE_diag 0; exact hy10; exact hy20; exact hy30]
      intro i j
      rw [show E i j = E i 0 * E 0 j from by simp [E_mul_E]]
      rw [← mul_assoc, hi0 i, mul_assoc, h0j j, ← mul_assoc]
    refine ⟨hyE, ?_⟩
    have hL_from_0k : ∀ k : Fin 4, ∀ g : G,
        y * (E 0 k * L g) = (E 0 k * L g) * y → y * L g = L g * y := by
      intro k g hcomm
      have hdiagL : ∀ i : Fin 4, y * (E i i * L g) = (E i i * L g) * y := by
        intro i
        have h1 := congrArg (fun z => E i 0 * z * E k i) hcomm
        have hL1 : E i 0 * (y * (E 0 k * L g)) * E k i = y * (E i i * L g) := by
          calc E i 0 * (y * (E 0 k * L g)) * E k i
              = (E i 0 * y) * (E 0 k * L g) * E k i := by simp [mul_assoc]
            _ = (y * E i 0) * (E 0 k * L g) * E k i := by rw [hyE i 0]
            _ = y * ((E i 0 * E 0 k) * L g * E k i) := by simp [mul_assoc]
            _ = y * (E i k * L g * E k i) := by simp [E_mul_E]
            _ = y * (E i k * (E k i * L g)) := by rw [mul_assoc, L_E_comm]
            _ = y * ((E i k * E k i) * L g) := by simp [mul_assoc]
            _ = y * (E i i * L g) := by simp [E_mul_E]
        have hR1 : E i 0 * ((E 0 k * L g) * y) * E k i = (E i i * L g) * y := by
          calc E i 0 * ((E 0 k * L g) * y) * E k i
              = (E i 0 * E 0 k) * L g * (y * E k i) := by simp [mul_assoc]
            _ = E i k * L g * (E k i * y) := by simp [E_mul_E, hyE k i]
            _ = E i k * (L g * E k i) * y := by simp [mul_assoc]
            _ = E i k * (E k i * L g) * y := by rw [L_E_comm]
            _ = (E i k * E k i) * L g * y := by simp [mul_assoc]
            _ = (E i i * L g) * y := by simp [E_mul_E]
        rw [hL1, hR1] at h1
        exact h1
      calc y * L g = y * ((∑ i : Fin 4, E i i) * L g) := by rw [sum_E_diag, one_mul]
        _ = ∑ i : Fin 4, y * (E i i * L g) := by
          rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin 4, (E i i * L g) * y := Finset.sum_congr rfl fun i _ => hdiagL i
        _ = ((∑ i : Fin 4, E i i) * L g) * y := by
          rw [Finset.sum_mul, Finset.sum_mul]
        _ = L g * y := by rw [sum_E_diag, one_mul]
    have hyA : y * L genA = L genA * y := by
      refine hL_from_0k 2 genA ?_
      have h := hcomm_entry 0 2
      have h02 : E 0 0 * KT * E 2 2 = E 0 2 * L genA := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h02] at h
    have hyB : y * L genB = L genB * y := by
      refine hL_from_0k 3 genB ?_
      have h := hcomm_entry 0 3
      have h03 : E 0 0 * KT * E 3 3 = E 0 3 * L genB := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rwa [h03] at h
    have hyAinv : y * L genA⁻¹ = L genA⁻¹ * y := by
      refine hL_from_0k 2 genA⁻¹ ?_
      have h := hcomm_entry 2 0
      have h20 : E 2 2 * KT * E 0 0 = L genA⁻¹ * E 2 0 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rw [h20] at h
      have h2 := congrArg (fun z => E 0 2 * z * E 0 2) h
      have hL2 : E 0 2 * (y * (L genA⁻¹ * E 2 0)) * E 0 2 = y * (E 0 2 * L genA⁻¹) := by
        calc E 0 2 * (y * (L genA⁻¹ * E 2 0)) * E 0 2
            = (E 0 2 * y) * (L genA⁻¹ * E 2 0) * E 0 2 := by simp [mul_assoc]
          _ = (y * E 0 2) * (L genA⁻¹ * E 2 0) * E 0 2 := by rw [hyE 0 2]
          _ = y * (E 0 2 * L genA⁻¹) * (E 2 0 * E 0 2) := by simp [mul_assoc]
          _ = y * (E 0 2 * L genA⁻¹) * E 2 2 := by simp [E_mul_E]
          _ = y * (L genA⁻¹ * (E 0 2 * E 2 2)) := by
            rw [mul_assoc y, ← L_E_comm, mul_assoc]
          _ = y * (L genA⁻¹ * E 0 2) := by simp [E_mul_E]
          _ = y * (E 0 2 * L genA⁻¹) := by rw [L_E_comm]
      have hR2 : E 0 2 * ((L genA⁻¹ * E 2 0) * y) * E 0 2 = (E 0 2 * L genA⁻¹) * y := by
        calc E 0 2 * ((L genA⁻¹ * E 2 0) * y) * E 0 2
            = E 0 2 * L genA⁻¹ * (E 2 0 * y * E 0 2) := by simp [mul_assoc]
          _ = E 0 2 * L genA⁻¹ * (y * E 2 0 * E 0 2) := by rw [hyE 2 0]
          _ = E 0 2 * L genA⁻¹ * (y * (E 2 0 * E 0 2)) := by simp [mul_assoc]
          _ = E 0 2 * L genA⁻¹ * (y * E 2 2) := by simp [E_mul_E]
          _ = E 0 2 * L genA⁻¹ * (E 2 2 * y) := by rw [hyE 2 2]
          _ = (E 0 2 * (L genA⁻¹ * E 2 2)) * y := by simp [mul_assoc]
          _ = (E 0 2 * (E 2 2 * L genA⁻¹)) * y := by rw [L_E_comm]
          _ = ((E 0 2 * E 2 2) * L genA⁻¹) * y := by simp [mul_assoc]
          _ = (E 0 2 * L genA⁻¹) * y := by simp [E_mul_E]
      rwa [hL2, hR2] at h2
    have hyBinv : y * L genB⁻¹ = L genB⁻¹ * y := by
      refine hL_from_0k 3 genB⁻¹ ?_
      have h := hcomm_entry 3 0
      have h30 : E 3 3 * KT * E 0 0 = L genB⁻¹ * E 3 0 := by
        simp [KT, mul_add, add_mul, hE3, hEL, hLE]
      rw [h30] at h
      have h2 := congrArg (fun z => E 0 3 * z * E 0 3) h
      have hL2 : E 0 3 * (y * (L genB⁻¹ * E 3 0)) * E 0 3 = y * (E 0 3 * L genB⁻¹) := by
        calc E 0 3 * (y * (L genB⁻¹ * E 3 0)) * E 0 3
            = (E 0 3 * y) * (L genB⁻¹ * E 3 0) * E 0 3 := by simp [mul_assoc]
          _ = (y * E 0 3) * (L genB⁻¹ * E 3 0) * E 0 3 := by rw [hyE 0 3]
          _ = y * (E 0 3 * L genB⁻¹) * (E 3 0 * E 0 3) := by simp [mul_assoc]
          _ = y * (E 0 3 * L genB⁻¹) * E 3 3 := by simp [E_mul_E]
          _ = y * (L genB⁻¹ * (E 0 3 * E 3 3)) := by
            rw [mul_assoc y, ← L_E_comm, mul_assoc]
          _ = y * (L genB⁻¹ * E 0 3) := by simp [E_mul_E]
          _ = y * (E 0 3 * L genB⁻¹) := by rw [L_E_comm]
      have hR2 : E 0 3 * ((L genB⁻¹ * E 3 0) * y) * E 0 3 = (E 0 3 * L genB⁻¹) * y := by
        calc E 0 3 * ((L genB⁻¹ * E 3 0) * y) * E 0 3
            = E 0 3 * L genB⁻¹ * (E 3 0 * y * E 0 3) := by simp [mul_assoc]
          _ = E 0 3 * L genB⁻¹ * (y * E 3 0 * E 0 3) := by rw [hyE 3 0]
          _ = E 0 3 * L genB⁻¹ * (y * (E 3 0 * E 0 3)) := by simp [mul_assoc]
          _ = E 0 3 * L genB⁻¹ * (y * E 3 3) := by simp [E_mul_E]
          _ = E 0 3 * L genB⁻¹ * (E 3 3 * y) := by rw [hyE 3 3]
          _ = (E 0 3 * (L genB⁻¹ * E 3 3)) * y := by simp [mul_assoc]
          _ = (E 0 3 * (E 3 3 * L genB⁻¹)) * y := by rw [L_E_comm]
          _ = ((E 0 3 * E 3 3) * L genB⁻¹) * y := by simp [mul_assoc]
          _ = (E 0 3 * L genB⁻¹) * y := by simp [E_mul_E]
      rwa [hL2, hR2] at h2
    intro g
    refine FreeGroup.induction_on g (by simp [L_one]) ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact hyA
      · exact hyB
    · intro i _
      fin_cases i
      · exact hyAinv
      · exact hyBinv
    · intro x z hx hz
      rw [L_mul, ← mul_assoc, hx, mul_assoc, hz, ← mul_assoc]
  · rintro ⟨hyE, hyL⟩ x hx
    have hyHT : HT * y = y * HT := by
      simp only [HT, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyE i i]
    have hyKT : KT * y = y * KT := by
      simp only [KT, add_mul, mul_add, mul_assoc]
      rw [← hyE 0 1, ← hyE 1 0, ← hyE 1 2, ← hyE 2 1, ← hyE 2 3, ← hyE 3 2]
      have h1 : E 0 2 * (L genA * y) = y * (E 0 2 * L genA) := by
        rw [← hyL genA, ← mul_assoc, ← hyE 0 2, mul_assoc]
      have h2 : L genA⁻¹ * (E 2 0 * y) = y * (L genA⁻¹ * E 2 0) := by
        rw [← hyE 2 0, ← mul_assoc, ← hyL genA⁻¹, mul_assoc]
      have h3 : E 0 3 * (L genB * y) = y * (E 0 3 * L genB) := by
        rw [← hyL genB, ← mul_assoc, ← hyE 0 3, mul_assoc]
      have h4 : L genB⁻¹ * (E 3 0 * y) = y * (L genB⁻¹ * E 3 0) := by
        rw [← hyE 3 0, ← mul_assoc, ← hyL genB⁻¹, mul_assoc]
      rw [h1, h2, h3, h4]
    have hyT : T_op * y = y * T_op := by
      simp only [T_op, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hyHT, hyKT]
    have hysT : star T_op * y = y * star T_op := by
      rw [T_op, star_add, star_smul, star_HT, star_KT, Complex.star_def, Complex.conj_I]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hyHT, hyKT]
    have hyM : y ∈ Set.centralizer ({T_op, star T_op} : Set (H →L[ℂ] H)) := by
      rw [Set.mem_centralizer_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact hyT
      · exact hysT
    change x ∈ StarSubalgebra.centralizer ℂ
      (Set.centralizer ({T_op, star T_op} : Set (H →L[ℂ] H))) at hx
    exact ((StarSubalgebra.mem_centralizer_iff _).mp hx y hyM).1.symm

lemma E_mem_M (i j : Fin 4) : E i j ∈ generatedBy T_op := by
  rw [← (generatedBy T_op).commutant_commutant]
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  exact ((mem_commutant_T_iff y).mp hy).1 i j

lemma L_mem_M (g : G) : L g ∈ generatedBy T_op := by
  rw [← (generatedBy T_op).commutant_commutant]
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  exact ((mem_commutant_T_iff y).mp hy).2 g

lemma R_mem_commutant (g : G) : R g ∈ (generatedBy T_op).commutant := by
  rw [mem_commutant_T_iff]
  exact ⟨fun i j => R_E_comm g i j, fun h => (L_R_comm h g).symm⟩

lemma comm_R_of_mem_M {x : H →L[ℂ] H} (hx : x ∈ generatedBy T_op) (g : G) :
    x * R g = R g * x :=
  VonNeumannAlgebra.mem_commutant_iff.mp (R_mem_commutant g) x hx

/-! ### Section 4: IsFactor (generatedBy T_op) -/

lemma isFactor_generatedBy : IsFactor (generatedBy T_op) := by
  intro x hxM hxcomm
  have hxE : ∀ i j : Fin 4, x * E i j = E i j * x := fun i j => hxcomm (E i j) (E_mem_M i j)
  have hxL : ∀ g : G, x * L g = L g * x := fun g => hxcomm (L g) (L_mem_M g)
  have hxR : ∀ g : G, x * R g = R g * x := fun g => comm_R_of_mem_M hxM g
  let v : H := x (e (0, 1))
  have hv_conj : ∀ g w : G, v (0, g * w * g⁻¹) = v (0, w) := by
    intro g w
    have hL : L g v = x (L g (e (0, 1))) := (congrArg (fun f : H →L[ℂ] H => f (e (0, 1))) (hxL g)).symm
    have hR : R g⁻¹ v = x (R g⁻¹ (e (0, 1))) := (congrArg (fun f : H →L[ℂ] H => f (e (0, 1))) (hxR g⁻¹)).symm
    have hLR : L g (e (0, 1)) = R g⁻¹ (e (0, 1)) := by
      rw [L_e, R_e, inv_inv, mul_one, one_mul]
    have heq : L g v = R g⁻¹ v := by rw [hL, hR, hLR]
    have hval := congrArg (fun z : H => z (0, g * w)) heq
    rw [L_apply, R_apply] at hval
    simpa [mul_assoc] using hval.symm
  have hv_triv : ∀ w : G, w ≠ 1 → v (0, w) = 0 := by
    intro w hw
    obtain ⟨f, hf⟩ := freeGroup_icc w hw
    by_contra hvw
    have hpos : 0 < ‖v (0, w)‖ ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' p : Idx, ‖v p‖ ^ 2) / (‖v (0, w)‖ ^ 2))
    have hsum : ∑ n ∈ Finset.range N, ‖v (0, w)‖ ^ 2 ≤ ∑' p : Idx, ‖v p‖ ^ 2 := by
      have hinj : Function.Injective (fun n : ℕ => ((0 : Fin 4), f n * w * (f n)⁻¹)) :=
        fun m n h => hf (Prod.ext_iff.mp h).2
      have hterm : ∑ n ∈ Finset.range N, ‖v (0, w)‖ ^ 2 =
          ∑ n ∈ Finset.range N, ‖v (0, f n * w * (f n)⁻¹)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hv_conj (f n) w]
      rw [hterm]
      rw [← Finset.sum_image (f := fun p : Idx => ‖v p‖ ^ 2)
        (g := fun n : ℕ => ((0 : Fin 4), f n * w * (f n)⁻¹)) (fun m _ n _ h => hinj h)]
      exact (summ v).sum_le_tsum _ (fun p _ => sq_nonneg _)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hlt : ∑' p : Idx, ‖v p‖ ^ 2 < (N : ℝ) * ‖v (0, w)‖ ^ 2 :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  have hv0 : v = v (0, 1) • e (0, 1) := by
    have hvE : E 0 0 v = v := by
      have h1 : x (E 0 0 (e (0, 1))) = E 0 0 (x (e (0, 1))) :=
        congrArg (fun f : H →L[ℂ] H => f (e (0, 1))) (hxE 0 0)
      have h2 : E 0 0 (e (0, 1)) = e (0, 1) := by simp [E_e]
      rw [h2] at h1
      exact h1.symm
    apply ext_H; intro ⟨i, g⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hv_triv g hg, hg]
    · have h0 : (E 0 0 v) (i, g) = 0 := by simp [E_apply, hi]
      rw [hvE] at h0
      simp [h0, hi]
  refine ⟨v (0, 1), ?_⟩
  apply ext_op_e; intro ⟨i, g⟩
  have he : e (i, g) = E i 0 (L g (e (0, 1))) := by
    rw [L_e, E_e]; simp [mul_one]
  calc x (e (i, g)) = x (E i 0 (L g (e (0, 1)))) := by rw [he]
    _ = E i 0 (x (L g (e (0, 1)))) := by
      exact congrArg (fun f : H →L[ℂ] H => f (L g (e (0, 1)))) (hxE i 0)
    _ = E i 0 (L g (x (e (0, 1)))) := by
      exact congrArg (fun f : H →L[ℂ] H => E i 0 (f (e (0, 1)))) (hxL g)
    _ = E i 0 (L g (v (0, 1) • e (0, 1))) := by
      rw [show x (e (0, 1)) = v from rfl]
      nth_rw 1 [hv0]
    _ = v (0, 1) • E i 0 (L g (e (0, 1))) := by simp
    _ = v (0, 1) • e (i, g) := by rw [← he]
    _ = (v (0, 1) • (1 : H →L[ℂ] H)) (e (i, g)) := rfl

/-! ### Section 5: Faithful finite trace τ and non-minimality / non-finite-rank -/

def tr (X : H →L[ℂ] H) : ℂ := ∑ i : Fin 4, ⟪e (i, 1), X (e (i, 1))⟫_ℂ

lemma tr_one : tr 1 = 4 := by
  unfold tr
  simp only [one_apply_eq_self, inner_e, e_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

lemma tr_add (X Y : H →L[ℂ] H) : tr (X + Y) = tr X + tr Y := by
  simp only [tr, add_apply, inner_add_right, Finset.sum_add_distrib]

lemma tr_sub (X Y : H →L[ℂ] H) : tr (X - Y) = tr X - tr Y := by
  simp only [tr, sub_apply, inner_sub_right, Finset.sum_sub_distrib]

lemma tr_smul (c : ℂ) (X : H →L[ℂ] H) : tr (c • X) = c * tr X := by
  simp only [tr, smul_apply, inner_smul_right, Finset.mul_sum]

lemma tr_star_mul_self (X : H →L[ℂ] H) :
    tr (star X * X) = ∑ i : Fin 4, ((‖X (e (i, 1))‖ ^ 2 : ℝ) : ℂ) := by
  unfold tr
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma tr_star_mul_self_nonneg (X : H →L[ℂ] H) : 0 ≤ (tr (star X * X)).re := by
  rw [tr_star_mul_self]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma tr_faithful {X : H →L[ℂ] H} (hX : ∀ g : G, X * R g = R g * X)
    (htr : tr (star X * X) = 0) : X = 0 := by
  have hre : (tr (star X * X)).re = 0 := by rw [htr, Complex.zero_re]
  rw [tr_star_mul_self, Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  have h0 : ∀ i : Fin 4, ‖X (e (i, 1))‖ ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hre i (Finset.mem_univ i)
  apply ext_op_e; intro ⟨i, g⟩
  have hXe1 : X (e (i, 1)) = 0 := by
    have := h0 i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have he : e (i, g) = R g⁻¹ (e (i, 1)) := by rw [R_e, inv_inv, one_mul]
  rw [he]
  have hcomm := congrArg (fun f : H →L[ℂ] H => f (e (i, 1))) (hX g⁻¹)
  change X (R g⁻¹ (e (i, 1))) = R g⁻¹ (X (e (i, 1))) at hcomm
  rw [hcomm, hXe1, map_zero, zero_apply]

lemma tr_comm {X Y : H →L[ℂ] H} (hX : ∀ g : G, X * R g = R g * X)
    (_hY : ∀ g : G, Y * R g = R g * Y) : tr (X * Y) = tr (Y * X) := by
  have entry_eq : ∀ (Z : H →L[ℂ] H), (∀ g : G, Z * R g = R g * Z) →
      ∀ (i j : Fin 4) (g : G),
      (starRingEnd ℂ) ((star Z (e (i, 1))) (j, g)) = (Z (e (j, 1))) (i, g⁻¹) := by
    intro Z hZ i j g
    rw [← inner_e (j, g) (star Z (e (i, 1))), inner_conj_symm,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have he : e (j, g) = R g⁻¹ (e (j, 1)) := by rw [R_e, inv_inv, one_mul]
    rw [he]
    have hcomm := congrArg (fun f : H →L[ℂ] H => f (e (j, 1))) (hZ g⁻¹)
    change Z (R g⁻¹ (e (j, 1))) = R g⁻¹ (Z (e (j, 1))) at hcomm
    rw [hcomm, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      star_R, inv_inv, R_e, one_mul, inner_e]
  have tr_expand : ∀ (A B : H →L[ℂ] H), (∀ g : G, A * R g = R g * A) →
      tr (A * B) = ∑ i : Fin 4, ∑ j : Fin 4, ∑' g : G, (A (e (j, 1))) (i, g⁻¹) * (B (e (i, 1))) (j, g) := by
    intro A B hA
    unfold tr
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum]
    have hs : Summable fun p : Idx => ⟪(star A (e (i, 1))) p, (B (e (i, 1))) p⟫_ℂ :=
      lp.summable_inner _ _
    rw [hs.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext g
    simp only [RCLike.inner_apply, entry_eq A hA i j g]
    ring
  rw [tr_expand X Y hX]
  -- Also compute tr (Y * X) using the dual formula or symmetry:
  have tr_expand2 : tr (Y * X) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑' g : G, (X (e (j, 1))) (i, g⁻¹) * (Y (e (i, 1))) (j, g) := by
    rw [tr_expand Y X _hY]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    let invEquiv : G ≃ G := Equiv.inv G
    rw [← invEquiv.tsum_eq]
    congr 1; funext g
    simp [invEquiv, mul_comm]
  exact tr_expand2.symm

lemma infinite_dim_of_proj {p : H →L[ℂ] H} (hpM : p ∈ generatedBy T_op)
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : ¬ FiniteDimensional ℂ p.range := by
  intro hfin
  have hnt : Nontrivial p.range := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    apply hp0
    refine ContinuousLinearMap.ext fun x => ?_
    have : (⟨p x, ⟨x, rfl⟩⟩ : p.range) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  let d := Module.finrank ℂ p.range
  have hd : 0 < d := Module.finrank_pos
  let b : OrthonormalBasis (Fin d) ℂ p.range := stdOrthonormalBasis ℂ p.range
  let qVec : Fin 4 → p.range := fun i => ⟨p (e (i, 1)), ⟨e (i, 1), rfl⟩⟩
  have hparseval : ∀ (b' : OrthonormalBasis (Fin d) ℂ p.range) (i : Fin 4),
      ∑ k : Fin d, ‖(b' k : H) (i, 1)‖ ^ 2 = ‖qVec i‖ ^ 2 := by
    intro b' i
    have hsum := b'.sum_sq_norm_inner_right (qVec i)
    have hnorm : ∑ k : Fin d, ‖⟪b' k, qVec i⟫_ℂ‖ ^ 2 = ∑ k : Fin d, ‖(b' k : H) (i, 1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ⟪b' k, qVec i⟫_ℂ = ⟪(b' k : H), p (e (i, 1))⟫_ℂ := rfl
      have hp_self : ⟪(b' k : H), p (e (i, 1))⟫_ℂ = ⟪p (b' k : H), e (i, 1)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hp.isSelfAdjoint.star_eq]
      have hfix : p (b' k : H) = (b' k : H) := by
        obtain ⟨u, hu⟩ := (b' k).2
        have h1 := congrArg (fun f : H →L[ℂ] H => f u) hp.isIdempotentElem.eq
        simpa [← hu] using h1
      rw [hk, hp_self, hfix, e_inner, Complex.norm_conj]
    rw [hnorm] at hsum
    exact hsum
  have hconst : ∀ h : G, ∑ i : Fin 4, ∑ k : Fin d, ‖(b k : H) (i, h)‖ ^ 2 =
      ∑ i : Fin 4, ‖qVec i‖ ^ 2 := by
    intro h
    have hRh_inv : ∀ u ∈ p.range, R h u ∈ p.range := by
      rintro u ⟨x, rfl⟩
      refine ⟨R h x, ?_⟩
      exact congrArg (fun f : H →L[ℂ] H => f x) (comm_R_of_mem_M hpM h)
    let Rh_p : p.range →ₗᵢ[ℂ] p.range :=
      { toLinearMap := (R h).toLinearMap.restrict hRh_inv
        norm_map' := fun u => by
          change ‖R h (u : H)‖ = ‖u‖
          have hsq : ‖R h (u : H)‖ ^ 2 = ‖(u : H)‖ ^ 2 := by
            rw [sq_norm, sq_norm]
            let eG : Idx ≃ Idx := ⟨fun q => (q.1, q.2 * h), fun q => (q.1, q.2 * h⁻¹),
              fun ⟨i, m⟩ => by simp, fun ⟨i, m⟩ => by simp⟩
            exact eG.tsum_eq (fun q => ‖(u : H) q‖ ^ 2)
          change ‖R h (u : H)‖ = ‖(u : H)‖
          rw [← Real.sqrt_sq (norm_nonneg (R h (u : H))), ← Real.sqrt_sq (norm_nonneg (u : H)), hsq] }
    have hRh_surj : Function.Surjective Rh_p := by
      intro ⟨v, hv⟩
      have hv' : R h⁻¹ v ∈ p.range := by
        obtain ⟨x, rfl⟩ := hv
        refine ⟨R h⁻¹ x, ?_⟩
        exact congrArg (fun f : H →L[ℂ] H => f x) (comm_R_of_mem_M hpM h⁻¹)
      refine ⟨⟨R h⁻¹ v, hv'⟩, ?_⟩
      apply Subtype.ext
      change R h (R h⁻¹ v) = v
      rw [← mul_apply_eq_comp, ← R_mul, mul_inv_cancel, R_one,
        one_apply_eq_self]
    let Rh_eq : p.range ≃ₗᵢ[ℂ] p.range := LinearIsometryEquiv.ofSurjective Rh_p hRh_surj
    let b' : OrthonormalBasis (Fin d) ℂ p.range := b.map Rh_eq
    have hb'_eq : ∑ i : Fin 4, ∑ k : Fin d, ‖(b' k : H) (i, 1)‖ ^ 2 =
        ∑ i : Fin 4, ‖qVec i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => hparseval b' i
    have hcoord : ∀ (i : Fin 4) (k : Fin d), ‖(b' k : H) (i, 1)‖ ^ 2 = ‖(b k : H) (i, h)‖ ^ 2 := by
      intro i k
      have : (b' k : H) = R h (b k : H) := rfl
      rw [this, R_apply, one_mul]
    simpa only [hcoord] using hb'_eq
  have hsum_all : (∑' h : G, ∑ i : Fin 4, ∑ k : Fin d, ‖(b k : H) (i, h)‖ ^ 2) = d := by
    have hsumm_ik : ∀ (i : Fin 4) (k : Fin d), Summable fun h : G => ‖(b k : H) (i, h)‖ ^ 2 :=
      fun i k => (summ (b k : H)).comp_injective (fun g₁ g₂ h => (Prod.ext_iff.mp h).2)
    have hsumm_i : ∀ i : Fin 4, Summable fun h : G => ∑ k : Fin d, ‖(b k : H) (i, h)‖ ^ 2 :=
      fun i => summable_sum fun k _ => hsumm_ik i k
    have h1 : (∑' h : G, ∑ i : Fin 4, ∑ k : Fin d, ‖(b k : H) (i, h)‖ ^ 2) =
        ∑ i : Fin 4, ∑ k : Fin d, ∑' h : G, ‖(b k : H) (i, h)‖ ^ 2 := by
      rw [Summable.tsum_finsetSum fun i _ => hsumm_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Summable.tsum_finsetSum fun k _ => hsumm_ik i k
    rw [h1, Finset.sum_comm]
    have h2 : ∀ k : Fin d, ∑ i : Fin 4, ∑' h : G, ‖(b k : H) (i, h)‖ ^ 2 = 1 := by
      intro k
      have hsq : ‖(b k : H)‖ ^ 2 = 1 := by
        have hbk1 : ‖(b k : H)‖ = 1 := b.orthonormal.norm_eq_one k
        rw [hbk1, one_pow]
      rw [← hsq, sq_norm, (summ (b k : H)).tsum_prod, tsum_fintype]
    simp [h2]
  have hsumm_const : Summable (fun _ : G => ∑ i : Fin 4, ‖qVec i‖ ^ 2) := by
    have hsumm_h : Summable fun h : G => ∑ i : Fin 4, ∑ k : Fin d, ‖(b k : H) (i, h)‖ ^ 2 :=
      summable_sum fun i _ => summable_sum fun k _ =>
        (summ (b k : H)).comp_injective (fun g₁ g₂ h => (Prod.ext_iff.mp h).2)
    exact hsumm_h.congr hconst
  have hC0 : (∑ i : Fin 4, ‖qVec i‖ ^ 2) = 0 := (summable_const_iff _).mp hsumm_const
  have hd0 : (d : ℝ) = 0 := by
    rw [← hsum_all]
    simp [hconst]
  have : d = 0 := by exact_mod_cast hd0
  omega

lemma not_minimal_of_proj {p : H →L[ℂ] H} (hpM : p ∈ generatedBy T_op)
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ¬ ∀ x ∈ generatedBy T_op, ∃ c : ℂ, p * x * p = c • p := by
  intro hmin
  have htr_p : 0 < (tr p).re := by
    have h1 : tr p = tr (star p * p) := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    rw [h1]
    have hge : 0 ≤ (tr (star p * p)).re := tr_star_mul_self_nonneg p
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      have h0 : tr (star p * p) = 0 := by
        apply Complex.ext
        · exact heq.symm
        · rw [tr_star_mul_self]
          simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero, Complex.zero_im]
      exact hp0 (tr_faithful (comm_R_of_mem_M hpM) h0)
    · exact hlt
  let Valid (n : ℕ) : Prop :=
    ∃ eFam : Fin n → (H →L[ℂ] H),
      (∀ k, eFam k ∈ generatedBy T_op) ∧
      (∀ k, eFam k * p = eFam k) ∧
      (∀ j k, star (eFam j) * eFam k = if j = k then p else 0)
  have hbound : ∀ n, Valid n → n ≤ Nat.floor (4 / (tr p).re) + 1 := by
    rintro n ⟨eFam, heM, _, heorth⟩
    let Q : H →L[ℂ] H := ∑ k : Fin n, eFam k * star (eFam k)
    have hQM : Q ∈ generatedBy T_op :=
      sum_mem fun k _ => mul_mem (heM k) (star_mem (heM k))
    have hQproj : IsStarProjection Q := by
      refine ⟨?_, ?_⟩
      · show Q * Q = Q
        simp only [Q, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · calc (eFam j * star (eFam j)) * (eFam j * star (eFam j))
              = eFam j * (star (eFam j) * eFam j) * star (eFam j) := by simp [mul_assoc]
            _ = eFam j * p * star (eFam j) := by simp [heorth j j]
            _ = eFam j * star (eFam j) := by rw [‹∀ k, eFam k * p = eFam k› j]
        · intro k _ hkj
          calc (eFam k * star (eFam k)) * (eFam j * star (eFam j))
              = eFam k * (star (eFam k) * eFam j) * star (eFam j) := by simp [mul_assoc]
            _ = eFam k * 0 * star (eFam j) := by rw [heorth k j, if_neg hkj]
            _ = 0 := by simp
        · intro h; exact absurd (Finset.mem_univ j) h
      · show star Q = Q
        simp only [Q, star_sum, star_mul, star_star]
    have h1Q : IsStarProjection (1 - Q) := by
      refine ⟨?_, ?_⟩
      · show (1 - Q) * (1 - Q) = 1 - Q
        rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hQproj.isIdempotentElem.eq]
        abel
      · show star (1 - Q) = 1 - Q
        rw [star_sub, star_one, hQproj.isSelfAdjoint.star_eq]
    have htr_1Q : 0 ≤ (tr (1 - Q)).re := by
      have := tr_star_mul_self_nonneg (1 - Q)
      rwa [h1Q.isSelfAdjoint.star_eq, h1Q.isIdempotentElem.eq] at this
    have htr_Q : tr Q = (n : ℂ) * tr p := by
      simp only [Q]
      have hsum : tr (∑ k : Fin n, eFam k * star (eFam k)) =
          ∑ k : Fin n, tr (eFam k * star (eFam k)) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp [tr]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, tr_add, ih, Finset.sum_insert ha]
      rw [hsum]
      have hterm : ∀ k : Fin n, tr (eFam k * star (eFam k)) = tr p := fun k => by
        rw [tr_comm (comm_R_of_mem_M (heM k)) (comm_R_of_mem_M (star_mem (heM k)))]
        simp [heorth k k]
      simp [hterm]
    have htr_le : (n : ℝ) * (tr p).re ≤ 4 := by
      have hre : (tr (1 - Q)).re = 4 - (n : ℝ) * (tr p).re := by
        rw [tr_sub, tr_one, htr_Q]
        simp
      linarith
    have hle : (n : ℝ) ≤ 4 / (tr p).re := (le_div_iff₀ htr_p).mpr htr_le
    exact le_trans (Nat.le_floor hle) (Nat.le_succ _)
  classical
  let d := Nat.findGreatest Valid (Nat.floor (4 / (tr p).re) + 1)
  have hd_valid : Valid d :=
    Nat.findGreatest_spec (P := Valid) (Nat.zero_le _)
      ⟨Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun j => Fin.elim0 j⟩
  obtain ⟨eFam, heM, hep, heorth⟩ := hd_valid
  let Q : H →L[ℂ] H := ∑ k : Fin d, eFam k * star (eFam k)
  have hQM : Q ∈ generatedBy T_op :=
    sum_mem fun k _ => mul_mem (heM k) (star_mem (heM k))
  have h1Q_kill : ∀ y ∈ generatedBy T_op, (1 - Q) * y * p = 0 := by
    intro y hyM
    by_contra hy0
    let z : H →L[ℂ] H := (1 - Q) * y * p
    have hzM : z ∈ generatedBy T_op :=
      mul_mem (mul_mem (sub_mem (one_mem _) hQM) hyM) hpM
    have hzp : z * p = z := by
      simp [z, mul_assoc, hp.isIdempotentElem.eq]
    have hzs_mem : star z * z ∈ generatedBy T_op := mul_mem (star_mem hzM) hzM
    obtain ⟨c, hc⟩ := hmin (star z * z) hzs_mem
    have hc_eq : star z * z = c • p := by
      have h1 : p * (star z * z) * p = star z * z := by
        have hsz : p * star z = star z := by
          have := congrArg star hzp
          rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
        calc p * (star z * z) * p = (p * star z) * (z * p) := by simp [mul_assoc]
          _ = star z * z := by rw [hsz, hzp]
      rwa [h1] at hc
    have htr_zz : 0 < (tr (star z * z)).re := by
      have hge := tr_star_mul_self_nonneg z
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        have h0 : tr (star z * z) = 0 := by
          apply Complex.ext
          · exact heq.symm
          · rw [tr_star_mul_self]
            simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero, Complex.zero_im]
        exact hy0 (tr_faithful (comm_R_of_mem_M hzM) h0)
      · exact hlt
    have hc_tr : c * tr p = tr (star z * z) := by
      rw [← tr_smul, ← hc_eq]
    have htr_p_im : (tr p).im = 0 := by
      have h1 : tr p = tr (star p * p) := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      rw [h1, tr_star_mul_self]
      simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
    have htr_zz_im : (tr (star z * z)).im = 0 := by
      rw [tr_star_mul_self]
      simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
    have hc_im : c.im = 0 := by
      have him := congrArg Complex.im hc_tr
      rw [Complex.mul_im, htr_p_im, mul_zero, zero_add, htr_zz_im] at him
      exact (mul_eq_zero.mp him).resolve_right htr_p.ne'
    have hc_re_pos : 0 < c.re := by
      have hre := congrArg Complex.re hc_tr
      rw [Complex.mul_re, htr_p_im, mul_zero, sub_zero] at hre
      rw [← hre] at htr_zz
      exact pos_of_mul_pos_left htr_zz htr_p.le
    let α : ℂ := ((Real.sqrt c.re)⁻¹ : ℝ)
    let eNew : H →L[ℂ] H := α • z
    have hα_sq : star α * α * c = 1 := by
      have hc_eq_re : c = (c.re : ℂ) := Complex.ext rfl hc_im
      rw [hc_eq_re]
      have hsq : Real.sqrt c.re * Real.sqrt c.re = c.re := Real.mul_self_sqrt hc_re_pos.le
      have hrt : Real.sqrt c.re ≠ 0 := Real.sqrt_ne_zero'.mpr hc_re_pos
      simp only [α, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hreal : (Real.sqrt c.re)⁻¹ * (Real.sqrt c.re)⁻¹ * c.re = 1 := by
        calc (Real.sqrt c.re)⁻¹ * (Real.sqrt c.re)⁻¹ * c.re
            = (Real.sqrt c.re * Real.sqrt c.re)⁻¹ * c.re := by rw [mul_inv]
          _ = c.re⁻¹ * c.re := by rw [hsq]
          _ = 1 := inv_mul_cancel₀ hc_re_pos.ne'
      rw [hreal, Complex.ofReal_one]
    have hValid_succ : Valid (d + 1) := by
      refine ⟨Fin.snoc eFam eNew, ?_, ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · simpa using (generatedBy T_op).toStarSubalgebra.smul_mem hzM α
        · intro j; simpa using heM j
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · simp [eNew, hzp]
        · intro j; simpa using hep j
      · intro j k
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.snoc_last, ↓reduceIte, eNew, star_smul, mul_smul_comm, smul_mul_assoc,
              hc_eq, smul_smul]
            rw [show α * (star α * c) = star α * α * c from by ring, hα_sq, one_smul]
          · intro k'
            simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last k').symm, ↓reduceIte]
            have h1 : star z * eFam k' = 0 := by
              have := congrArg star (show star (eFam k') * z = 0 from by
                have hk' : star (eFam k') * (1 - Q) = 0 := by
                  have hQ_k' : star (eFam k') * Q = star (eFam k') := by
                    simp only [Q, Finset.mul_sum]
                    rw [Finset.sum_eq_single k']
                    · have hps : p * star (eFam k') = star (eFam k') := by
                        have := congrArg star (hep k')
                        rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
                      rw [← mul_assoc, heorth k' k', if_pos rfl, hps]
                    · intro m _ hmk
                      rw [← mul_assoc, heorth k' m, if_neg hmk.symm, zero_mul]
                    · intro h; exact absurd (Finset.mem_univ k') h
                  rw [mul_sub, mul_one, hQ_k', sub_self]
                calc star (eFam k') * z = (star (eFam k') * (1 - Q)) * (y * p) := by simp [z, mul_assoc]
                  _ = 0 := by rw [hk', zero_mul])
              simpa [star_mul] using this
            simp [eNew, h1]
        · intro j'
          refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
            have hk' : star (eFam j') * (1 - Q) = 0 := by
              have hQ_j' : star (eFam j') * Q = star (eFam j') := by
                simp only [Q, Finset.mul_sum]
                rw [Finset.sum_eq_single j']
                · have hps : p * star (eFam j') = star (eFam j') := by
                    have := congrArg star (hep j')
                    rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
                  rw [← mul_assoc, heorth j' j', if_pos rfl, hps]
                · intro m _ hmj
                  rw [← mul_assoc, heorth j' m, if_neg hmj.symm, zero_mul]
                · intro h; exact absurd (Finset.mem_univ j') h
              rw [mul_sub, mul_one, hQ_j', sub_self]
            calc star (eFam j') * eNew = α • (star (eFam j') * z) := by simp [eNew]
              _ = α • ((star (eFam j') * (1 - Q)) * (y * p)) := by simp [z, mul_assoc]
              _ = 0 := by rw [hk', zero_mul, smul_zero]
          · intro k'
            simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
            exact heorth j' k'
    have hle_succ := hbound (d + 1) hValid_succ
    have hgt : d + 1 ≤ d := Nat.le_findGreatest hle_succ hValid_succ
    omega
  -- Now prove Q = 1 using isFactor_generatedBy!
  let S0 : Submodule ℂ H :=
    Submodule.span ℂ {u : H | ∃ y ∈ generatedBy T_op, ∃ ξ : H, u = y (p ξ)}
  let S : Submodule ℂ H := S0.topologicalClosure
  have hS_map : ∀ (T : H →L[ℂ] H), (∀ v ∈ S0, T v ∈ S0) → ∀ u ∈ S, T u ∈ S :=
    fun T hT u hu => closure_mono (Set.image_subset_iff.mpr hT)
      (image_closure_subset_closure_image T.continuous ⟨u, hu, rfl⟩)
  have hS_inv_comm : ∀ z ∈ (generatedBy T_op).commutant, S ∈ Module.End.invtSubmodule z := by
    intro z hz
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    refine hS_map z fun v hv => ?_
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, hyM, ξ, rfl⟩ := hw
      refine Submodule.subset_span ⟨y, hyM, z ξ, ?_⟩
      have hzy : z * y = y * z := (VonNeumannAlgebra.mem_commutant_iff.mp hz y hyM).symm
      have hzp : z * p = p * z := (VonNeumannAlgebra.mem_commutant_iff.mp hz p hpM).symm
      calc z (y (p ξ)) = (z * y) (p ξ) := rfl
        _ = y (z (p ξ)) := by rw [hzy]; rfl
        _ = y (p (z ξ)) := by rw [show z (p ξ) = p (z ξ) from congrArg (fun f : H →L[ℂ] H => f ξ) hzp]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hS_proj_mem : S.starProjection ∈ generatedBy T_op :=
    (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection (generatedBy T_op)).mpr
      fun z hz => by simpa [Submodule.range_starProjection] using hS_inv_comm z hz
  have hS_comm : ∀ y ∈ generatedBy T_op, S.starProjection * y = y * S.starProjection := by
    intro y hyM
    have hy_inv : ∀ u ∈ S, y u ∈ S := by
      refine hS_map y fun v hv => ?_
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨y', hy'M, ξ, rfl⟩ := hw
        exact Submodule.subset_span ⟨y * y', mul_mem hyM hy'M, ξ, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    have hsy_inv : ∀ u ∈ S, star y u ∈ S := by
      refine hS_map (star y) fun v hv => ?_
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨y', hy'M, ξ, rfl⟩ := hw
        exact Submodule.subset_span ⟨star y * y', mul_mem (star_mem hyM) hy'M, ξ, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    refine ContinuousLinearMap.ext fun ξ => ?_
    have h1 : S.starProjection (y ξ) = y (S.starProjection ξ) := by
      have hL : S.starProjection (y (S.starProjection ξ)) = y (S.starProjection ξ) :=
        Submodule.starProjection_eq_self_iff.mpr (hy_inv _ (Submodule.starProjection_apply_mem S ξ))
      have hR : S.starProjection (y (ξ - S.starProjection ξ)) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff]
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero ξ _ (hsy_inv w hw))
      calc S.starProjection (y ξ)
          = S.starProjection (y (S.starProjection ξ + (ξ - S.starProjection ξ))) := by simp
        _ = S.starProjection (y (S.starProjection ξ)) + S.starProjection (y (ξ - S.starProjection ξ)) := by
            rw [map_add, map_add]
        _ = y (S.starProjection ξ) := by rw [hL, hR, add_zero]
    exact h1
  obtain ⟨cS, hcS⟩ := isFactor_generatedBy S.starProjection hS_proj_mem hS_comm
  have hS_top : S = ⊤ := by
    obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, p ξ₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (ContinuousLinearMap.ext h)
    have hpξ₀_mem : p ξ₀ ∈ S :=
      Submodule.le_topologicalClosure S0 (Submodule.subset_span ⟨1, one_mem _, ξ₀, rfl⟩)
    have hfix : S.starProjection (p ξ₀) = p ξ₀ :=
      Submodule.starProjection_eq_self_iff.mpr hpξ₀_mem
    have hsmul : cS • p ξ₀ = p ξ₀ := by
      have := congrArg (fun f : H →L[ℂ] H => f (p ξ₀)) hcS
      simpa [hfix] using this.symm
    have hcS1 : cS = 1 := by
      have : (cS - 1) • p ξ₀ = 0 := by rw [sub_smul, one_smul, hsmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hξ₀)
    rw [hcS1, one_smul] at hcS
    rw [eq_top_iff]
    intro ξ _
    have := congrArg (fun f : H →L[ℂ] H => f ξ) hcS
    rw [one_apply_eq_self] at this
    rw [← this]
    exact Submodule.starProjection_apply_mem S ξ
  have hQ1 : Q = 1 := by
    have hkill : ∀ u ∈ S, (1 - Q) u = 0 := by
      intro u hu
      have hsub : (Submodule.span ℂ {u : H | ∃ y ∈ generatedBy T_op, ∃ ξ : H, u = y (p ξ)} : Set H) ⊆
          (1 - Q).ker := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨y, hyM, ξ, rfl⟩ := hw
          change (1 - Q) (y (p ξ)) = 0
          exact congrArg (fun f : H →L[ℂ] H => f ξ) (h1Q_kill y hyM)
        | zero => exact (1 - Q).ker.zero_mem
        | add a b _ _ ha hb => exact (1 - Q).ker.add_mem ha hb
        | smul c a _ ha => exact (1 - Q).ker.smul_mem c ha
      have hcl := (1 - Q).isClosed_ker.closure_subset_iff.mpr hsub
      exact hcl hu
    refine ContinuousLinearMap.ext fun ξ => ?_
    have := hkill ξ (hS_top ▸ Submodule.mem_top)
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this.symm
  -- Now Q = 1, so every L g lies in finite-dimensional span { e_i * p * star e_j }!
  let spanOps : Submodule ℂ (H →L[ℂ] H) :=
    Submodule.span ℂ (Set.range fun ij : Fin d × Fin d => eFam ij.1 * p * star (eFam ij.2))
  have hspan_fin : FiniteDimensional ℂ spanOps :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hLg_mem : ∀ g : G, L g ∈ spanOps := by
    intro g
    have hLg_eq : L g = Q * L g * Q := by rw [hQ1, one_mul, mul_one]
    rw [hLg_eq]
    simp only [Q, Finset.sum_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
    have hmid_mem : star (eFam i) * L g * eFam j ∈ generatedBy T_op :=
      mul_mem (mul_mem (star_mem (heM i)) (L_mem_M g)) (heM j)
    obtain ⟨c, hc⟩ := hmin (star (eFam i) * L g * eFam j) hmid_mem
    have hep_s : p * star (eFam i) = star (eFam i) := by
      have := congrArg star (hep i)
      rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
    have heq : (eFam i * star (eFam i)) * L g * (eFam j * star (eFam j)) =
        c • (eFam i * p * star (eFam j)) := by
      calc (eFam i * star (eFam i)) * L g * (eFam j * star (eFam j))
          = (eFam i * (p * star (eFam i))) * L g * ((eFam j * p) * star (eFam j)) := by
            rw [hep_s, hep j]
        _ = eFam i * (p * (star (eFam i) * L g * eFam j) * p) * star (eFam j) := by
            simp only [mul_assoc]
        _ = eFam i * (c • p) * star (eFam j) := by rw [hc]
        _ = c • (eFam i * p * star (eFam j)) := by simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(i, j), rfl⟩)
  let eval01 : (H →L[ℂ] H) →ₗ[ℂ] H :=
    { toFun := fun X => X (e (0, 1))
      map_add' := fun X Y => rfl
      map_smul' := fun c X => rfl }
  let V : Submodule ℂ H := spanOps.map eval01
  have hV_fin : FiniteDimensional ℂ V := Module.Finite.map spanOps eval01
  have he_mem_V : ∀ g : G, e (0, g) ∈ V := fun g => by
    rw [← mul_one g, ← L_e g 0 1]
    exact ⟨L g, hLg_mem g, rfl⟩
  have hli : LinearIndependent ℂ (fun g : G => e (0, g)) :=
    (e_orthonormal.comp (fun g : G => ((0 : Fin 4), g))
      (fun g₁ g₂ h => (Prod.ext_iff.mp h).2)).linearIndependent
  have hliV : LinearIndependent ℂ (fun g : G => (⟨e (0, g), he_mem_V g⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hli
  have : Finite G := hliV.finite
  exact not_finite G

lemma cfc_split_of_nonscalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hnonscalar : ∀ c : ℝ, T ≠ (c : ℂ) • (1 : E →L[ℂ] E)) :
    ∃ b₁ b₂ : E →L[ℂ] E, b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₁ * b₂ = 0 ∧
      ∀ S : E →L[ℂ] E, Commute T S → Commute b₁ S := by
  have hne_spec : (spectrum ℝ T).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty T hT
  obtain ⟨r₁, hr₁⟩ := hne_spec
  have hnot_sub : ¬ (spectrum ℝ T ⊆ {r₁}) := by
    intro h
    have halg := CFC.eq_algebraMap_of_spectrum_subset_singleton T r₁ h hT
    apply hnonscalar r₁
    rw [halg, Algebra.algebraMap_eq_smul_one]
    refine ContinuousLinearMap.ext fun u => ?_
    change r₁ • u = (r₁ : ℂ) • u
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r₁ u
  obtain ⟨r₂, hr₂, hr₁₂⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_singleton_iff] at hr₁₂
  let δ : ℝ := |r₁ - r₂| / 2
  have hδ : 0 < δ := by positivity
  let f₁ : ℝ → ℝ := fun t => max 0 (δ - |t - r₁|)
  let f₂ : ℝ → ℝ := fun t => max 0 (δ - |t - r₂|)
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₂_cont : Continuous f₂ := by fun_prop
  let b₁ : E →L[ℂ] E := cfc f₁ T
  let b₂ : E →L[ℂ] E := cfc f₂ T
  have hb₁_ne : b₁ ≠ 0 := by
    intro h0
    have heq : cfc f₁ T = cfc (0 : ℝ → ℝ) T := by dsimp [b₁] at h0; rw [h0, cfc_zero]
    have heqOn := (cfc_eq_cfc_iff_eqOn).mp heq
    have hval := heqOn hr₁
    simp only [f₁, Pi.zero_apply, sub_self, abs_zero, sub_zero, max_eq_right hδ.le] at hval
    linarith
  have hb₂_ne : b₂ ≠ 0 := by
    intro h0
    have heq : cfc f₂ T = cfc (0 : ℝ → ℝ) T := by dsimp [b₂] at h0; rw [h0, cfc_zero]
    have heqOn := (cfc_eq_cfc_iff_eqOn).mp heq
    have hval := heqOn hr₂
    simp only [f₂, Pi.zero_apply, sub_self, abs_zero, sub_zero, max_eq_right hδ.le] at hval
    linarith
  have hb_mul : b₁ * b₂ = 0 := by
    dsimp [b₁, b₂]
    rw [← cfc_mul f₁ f₂ T hf₁_cont.continuousOn hf₂_cont.continuousOn]
    have hprod0 : (fun t : ℝ => f₁ t * f₂ t) = 0 := by
      funext t
      dsimp [f₁, f₂]
      by_cases ht₁ : |t - r₁| < δ
      · have ht₂ : δ ≤ |t - r₂| := by
          have := abs_sub_le r₁ t r₂
          rw [abs_sub_comm r₁ t] at this
          dsimp [δ] at ht₁ ⊢
          linarith
        have : δ - |t - r₂| ≤ 0 := sub_nonpos.mpr ht₂
        simp [max_eq_left this]
      · have : δ - |t - r₁| ≤ 0 := sub_nonpos.mpr (not_lt.mp ht₁)
        simp [max_eq_left this]
    rw [hprod0, cfc_zero]
  exact ⟨b₁, b₂, hb₁_ne, hb₂_ne, hb_mul, fun S hS => hS.cfc_real f₁⟩

lemma subproj_of_proj {p : H →L[ℂ] H} (hpM : p ∈ generatedBy T_op)
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ q : H →L[ℂ] H, IsStarProjection q ∧ q ∈ generatedBy T_op ∧ q * p = q ∧ q ≠ 0 ∧ q ≠ p := by
  have hnot := not_minimal_of_proj hpM hp hp0
  push Not at hnot
  obtain ⟨x₀, hx₀M, hx₀⟩ := hnot
  have hsa_cases : ∃ x ∈ generatedBy T_op, IsSelfAdjoint x ∧
      ¬ ∃ c : ℝ, p * x * p = (c : ℂ) • p := by
    let x₁ := x₀ + star x₀
    let x₂ := Complex.I • (x₀ - star x₀)
    have hx₁M : x₁ ∈ generatedBy T_op := add_mem hx₀M (star_mem hx₀M)
    have hx₂M : x₂ ∈ generatedBy T_op :=
      (generatedBy T_op).toStarSubalgebra.smul_mem (sub_mem hx₀M (star_mem hx₀M)) Complex.I
    have hs₁ : IsSelfAdjoint x₁ := by
      show star (x₀ + star x₀) = x₀ + star x₀
      rw [star_add, star_star, add_comm]
    have hs₂ : IsSelfAdjoint x₂ := by
      show star (Complex.I • (x₀ - star x₀)) = Complex.I • (x₀ - star x₀)
      rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star, neg_smul, ← smul_neg,
        neg_sub]
    by_contra hcon
    push Not at hcon
    obtain ⟨c₁, hc₁⟩ := hcon x₁ hx₁M hs₁
    obtain ⟨c₂, hc₂⟩ := hcon x₂ hx₂M hs₂
    apply hx₀ ((c₁ / 2 : ℂ) - Complex.I * (c₂ / 2 : ℂ))
    have hx0_eq : x₀ = (1 / 2 : ℂ) • x₁ - (Complex.I / 2 : ℂ) • x₂ := by
      dsimp [x₁, x₂]
      rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, div_mul_eq_mul_div, Complex.I_mul_I]
      simp only [neg_div, neg_smul]
      module
    calc p * x₀ * p = (1 / 2 : ℂ) • (p * x₁ * p) - (Complex.I / 2 : ℂ) • (p * x₂ * p) := by
          rw [hx0_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = (1 / 2 : ℂ) • ((c₁ : ℂ) • p) - (Complex.I / 2 : ℂ) • ((c₂ : ℂ) • p) := by rw [hc₁, hc₂]
      _ = ((c₁ / 2 : ℂ) - Complex.I * (c₂ / 2 : ℂ)) • p := by
          rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  obtain ⟨x, hxM, hxsa, hxnonscalar⟩ := hsa_cases
  let a : H →L[ℂ] H := p * x * p
  have haM : a ∈ generatedBy T_op := mul_mem (mul_mem hpM hxM) hpM
  have hasa : IsSelfAdjoint a := by
    show star (p * x * p) = p * x * p
    rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, hxsa.star_eq, mul_assoc]
  have hpa : p * a = a := by
    calc p * a = (p * p) * x * p := by simp [a, mul_assoc]
      _ = p * x * p := by rw [hp.isIdempotentElem.eq]
  have hap : a * p = a := by
    calc a * p = p * x * (p * p) := by simp [a, mul_assoc]
      _ = p * x * p := by rw [hp.isIdempotentElem.eq]
  let Kp := p.range
  have hKp_eq_ker : Kp = (1 - p).ker := by
    ext ξ
    simp only [Kp, LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, one_apply_eq_self, sub_eq_zero]
    constructor
    · rintro ⟨η, rfl⟩
      exact (congrArg (fun f : H →L[ℂ] H => f η) hp.isIdempotentElem.eq).symm
    · intro h
      exact ⟨ξ, h.symm⟩
  have hKp_closed : IsClosed (Kp : Set H) := by
    rw [hKp_eq_ker]; exact (1 - p).isClosed_ker
  have : CompleteSpace Kp := hKp_closed.completeSpace_coe
  have hp_eq_starProj : p = Kp.starProjection :=
    ContinuousLinearMap.IsStarProjection.ext hp isStarProjection_starProjection
      (Submodule.range_starProjection Kp).symm
  have hKp_nontriv : Nontrivial Kp := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    apply hp0
    refine ContinuousLinearMap.ext fun ξ => ?_
    have : (⟨p ξ, ⟨ξ, rfl⟩⟩ : Kp) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have ha_mem_Kp : ∀ u : Kp, a (u : H) ∈ Kp := fun u => ⟨x (p u), rfl⟩
  let a_p : Kp →L[ℂ] Kp := ContinuousLinearMap.codRestrict (a.comp Kp.subtypeL) Kp ha_mem_Kp
  have ha_p_sa : IsSelfAdjoint a_p := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    show ⟪a (u : H), (v : H)⟫_ℂ = ⟪(u : H), a (v : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hasa.star_eq]
  have ha_p_nonscalar : ∀ c : ℝ, a_p ≠ (c : ℂ) • (1 : Kp →L[ℂ] Kp) := by
    intro c hc
    apply hxnonscalar
    refine ⟨c, ContinuousLinearMap.ext fun ξ => ?_⟩
    have h1 := congrArg (fun f : Kp →L[ℂ] Kp => (f ⟨p ξ, ⟨ξ, rfl⟩⟩ : H)) hc
    have hL : (a_p ⟨p ξ, ⟨ξ, rfl⟩⟩ : H) = a ξ := by
      change a (p ξ) = a ξ
      exact congrArg (fun f : H →L[ℂ] H => f ξ) hap
    have hR : (((c : ℂ) • (1 : Kp →L[ℂ] Kp)) ⟨p ξ, ⟨ξ, rfl⟩⟩ : H) = ((c : ℂ) • p) ξ := rfl
    rw [hL, hR] at h1
    exact h1
  obtain ⟨b₁, b₂, hb₁_ne, hb₂_ne, hb_mul, hb₁_comm⟩ :=
    cfc_split_of_nonscalar a_p ha_p_sa ha_p_nonscalar
  let B₁ : H →L[ℂ] H := Kp.subtypeL.comp (b₁.comp Kp.orthogonalProjectionOnto)
  have hB₁_comm : ∀ y ∈ (generatedBy T_op).commutant, B₁ * y = y * B₁ := by
    intro y hy
    have hyp : y * p = p * y := (VonNeumannAlgebra.mem_commutant_iff.mp hy p hpM).symm
    have hya : y * a = a * y := (VonNeumannAlgebra.mem_commutant_iff.mp hy a haM).symm
    have hy_Kp : ∀ u : Kp, y (u : H) ∈ Kp := by
      rintro ⟨_, ⟨ξ, rfl⟩⟩
      exact ⟨y ξ, (congrArg (fun f : H →L[ℂ] H => f ξ) hyp).symm⟩
    let y_p : Kp →L[ℂ] Kp := ContinuousLinearMap.codRestrict (y.comp Kp.subtypeL) Kp hy_Kp
    have hcomm_ap : Commute a_p y_p := by
      refine ContinuousLinearMap.ext fun u => Subtype.ext ?_
      exact congrArg (fun f : H →L[ℂ] H => f (u : H)) hya.symm
    have hcomm_b₁ : Commute b₁ y_p := hb₁_comm y_p hcomm_ap
    refine ContinuousLinearMap.ext fun ξ => ?_
    have hproj_y : Kp.orthogonalProjectionOnto (y ξ) = y_p (Kp.orthogonalProjectionOnto ξ) := by
      apply Subtype.ext
      change Kp.starProjection (y ξ) = y (Kp.starProjection ξ)
      rw [← hp_eq_starProj]
      exact congrArg (fun f : H →L[ℂ] H => f ξ) hyp.symm
    change (b₁ (Kp.orthogonalProjectionOnto (y ξ)) : H) = y (b₁ (Kp.orthogonalProjectionOnto ξ) : H)
    rw [hproj_y]
    exact congrArg (fun f : Kp →L[ℂ] Kp => (f (Kp.orthogonalProjectionOnto ξ) : H)) hcomm_b₁.eq
  let Qsub : Submodule ℂ H := B₁.ker ⊓ Kp
  have hQsub_closed : IsClosed (Qsub : Set H) := B₁.isClosed_ker.inter hKp_closed
  have : CompleteSpace Qsub := hQsub_closed.completeSpace_coe
  let q : H →L[ℂ] H := Qsub.starProjection
  have hqproj : IsStarProjection q := isStarProjection_starProjection
  have hqM : q ∈ generatedBy T_op := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hqproj (generatedBy T_op)]
    intro y hy
    rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro u ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu1 ⊢
      have hcomm := congrArg (fun f : H →L[ℂ] H => f u) (hB₁_comm y hy)
      change B₁ (y u) = y (B₁ u) at hcomm
      rw [hcomm, hu1, map_zero]
    · obtain ⟨ξ, rfl⟩ := hu2
      have hyp : y * p = p * y := (VonNeumannAlgebra.mem_commutant_iff.mp hy p hpM).symm
      exact ⟨y ξ, (congrArg (fun f : H →L[ℂ] H => f ξ) hyp).symm⟩
  have hqp : q * p = q := by
    have hpq : p * q = q := by
      refine ContinuousLinearMap.ext fun ξ => ?_
      have hq_mem : q ξ ∈ Kp := (Submodule.starProjection_apply_mem Qsub ξ).2
      rw [hp_eq_starProj]
      exact Submodule.starProjection_eq_self_iff.mpr hq_mem
    have := congrArg star hpq
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hqproj.isSelfAdjoint.star_eq] at this
  have hq0 : q ≠ 0 := by
    intro h0
    have hex : ∃ u : Kp, b₂ u ≠ 0 := by
      by_contra h
      push Not at h
      exact hb₂_ne (ContinuousLinearMap.ext h)
    obtain ⟨u, hu⟩ := hex
    have hu_ker : (b₂ u : H) ∈ B₁.ker := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hproj_u : Kp.orthogonalProjectionOnto (b₂ u : H) = b₂ u := by
        apply Subtype.ext
        change Kp.starProjection ((b₂ u : H)) = (b₂ u : H)
        exact Submodule.starProjection_eq_self_iff.mpr (b₂ u).2
      change (b₁ (Kp.orthogonalProjectionOnto (b₂ u : H)) : H) = 0
      rw [hproj_u]
      have := congrArg (fun f : Kp →L[ℂ] Kp => (f u : H)) hb_mul
      exact this
    have hu_Q : (b₂ u : H) ∈ Qsub := ⟨hu_ker, (b₂ u).2⟩
    have hfix : q (b₂ u : H) = (b₂ u : H) := Submodule.starProjection_eq_self_iff.mpr hu_Q
    rw [h0, zero_apply] at hfix
    exact hu (Subtype.ext hfix.symm)
  have hqp_ne : q ≠ p := by
    intro h0
    have hex : ∃ u : Kp, b₁ u ≠ 0 := by
      by_contra h
      push Not at h
      exact hb₁_ne (ContinuousLinearMap.ext h)
    obtain ⟨u, hu⟩ := hex
    have hpu : p (u : H) = (u : H) := by
      rw [hp_eq_starProj]
      exact Submodule.starProjection_eq_self_iff.mpr u.2
    have hqu : q (u : H) = (u : H) := by rw [h0, hpu]
    have hu_ker : (u : H) ∈ B₁.ker := by
      rw [← hqu]
      exact (Submodule.starProjection_apply_mem Qsub (u : H)).1
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu_ker
    have hproj_u : Kp.orthogonalProjectionOnto (u : H) = u := by
      apply Subtype.ext
      change Kp.starProjection (u : H) = (u : H)
      exact Submodule.starProjection_eq_self_iff.mpr u.2
    have hB₁u : B₁ (u : H) = (b₁ u : H) := by
      change (b₁ (Kp.orthogonalProjectionOnto (u : H)) : H) = (b₁ u : H)
      rw [hproj_u]
    rw [hB₁u] at hu_ker
    exact hu (Subtype.ext hu_ker)
  exact ⟨q, hqproj, hqM, hqp, hq0, hqp_ne⟩

/-! ### Section 6: Murray-von Neumann equivalence of infinite-dimensional projections in B(H) -/

lemma countable_and_infinite_hilbertBasis {U : Submodule ℂ H} [CompleteSpace U]
    (hinf : ¬ FiniteDimensional ℂ U) :
    ∃ (w : Set U) (_ : HilbertBasis w ℂ U), Countable w ∧ Infinite w := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := U)
  have : TopologicalSpace.SeparableSpace H := separable_H
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopology U := inferInstance
  have : TopologicalSpace.SeparableSpace U := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  have hdist : ∀ x y : w, x ≠ y → (1 : ℝ) < ‖(x : U) - (y : U)‖ := by
    intro x y hxy
    have hx1 : ‖(x : U)‖ = 1 := by simpa [hb] using b.orthonormal.norm_eq_one x
    have hy1 : ‖(y : U)‖ = 1 := by simpa [hb] using b.orthonormal.norm_eq_one y
    have hxy0 : ⟪(x : U), (y : U)⟫_ℂ = 0 := by
      simpa [hb] using b.orthonormal.inner_eq_zero hxy
    have hsq : ‖(x : U) - (y : U)‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ) (x : U) (y : U), hx1, hy1, hxy0]
      norm_num
    nlinarith [norm_nonneg ((x : U) - (y : U))]
  have hball_ne : ∀ x : w, ∃ d ∈ D, d ∈ Metric.ball (x : U) (1 / 2) := fun x => by
    obtain ⟨d, hd_ball, hd_D⟩ := hDd.inter_open_nonempty (Metric.ball (x : U) (1 / 2))
      Metric.isOpen_ball ⟨(x : U), Metric.mem_ball_self (by norm_num)⟩
    exact ⟨d, hd_D, hd_ball⟩
  choose d hdD hd_ball using hball_ne
  have hd_inj : Function.Injective (fun x : w => (⟨d x, hdD x⟩ : D)) := by
    intro x y heq
    by_contra hne
    have h1 := hdist x y hne
    have hdx : dist (d x) (x : U) < 1 / 2 := hd_ball x
    have hdy : dist (d y) (y : U) < 1 / 2 := hd_ball y
    have hd_eq : d x = d y := congrArg Subtype.val heq
    rw [hd_eq] at hdx
    have hlt : ‖(x : U) - (y : U)‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist (x : U) (y : U) ≤ dist (x : U) (d y) + dist (d y) (y : U) := dist_triangle _ _ _
        _ = dist (d y) (x : U) + dist (d y) (y : U) := by rw [dist_comm (x : U) (d y)]
        _ < 1 / 2 + 1 / 2 := add_lt_add hdx hdy
        _ = 1 := by norm_num
    linarith
  have : Countable D := hDc.to_subtype
  have hcw : Countable w := hd_inj.countable
  have hiw : Infinite w := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have : Fintype w := Fintype.ofFinite w
    let L : lp (fun _ : w => ℂ) 2 →ₗ[ℂ] (w → ℂ) :=
      { toFun := fun f i => f i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hLinj : Function.Injective L := fun f g h => Subtype.ext h
    have hlp_fin : FiniteDimensional ℂ (lp (fun _ : w => ℂ) 2) :=
      FiniteDimensional.of_injective L hLinj
    have hU_fin : FiniteDimensional ℂ U := b.repr.symm.toLinearEquiv.finiteDimensional
    exact hinf hU_fin
  exact ⟨w, b, hcw, hiw⟩

lemma memℓp_comp_equiv {α β : Type*} (e : α ≃ β) (f : lp (fun _ : β => ℂ) 2) :
    Memℓp (fun i => f (e i)) 2 := by
  have := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp f)
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  exact e.summable_iff.mpr this

def lpEquivOfEquiv {α β : Type*} (eqv : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toLinearEquiv :=
    { toFun := fun f => ⟨fun j => f (eqv.symm j), memℓp_comp_equiv eqv.symm f⟩
      invFun := fun g => ⟨fun i => g (eqv i), memℓp_comp_equiv eqv g⟩
      left_inv := fun f => Subtype.ext (funext fun i => by simp)
      right_inv := fun g => Subtype.ext (funext fun j => by simp)
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  norm_map' := fun f => by
    let f' : lp (fun _ : β => ℂ) 2 := ⟨fun j => f (eqv.symm j), memℓp_comp_equiv eqv.symm f⟩
    have hsq : ‖f'‖ ^ 2 = ‖f‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f'
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f
      simp only [two_toReal, Real.rpow_two] at h1 h2
      rw [h1, h2]
      exact eqv.symm.tsum_eq (fun i => ‖f i‖ ^ 2)
    change ‖f'‖ = ‖f‖
    rw [← Real.sqrt_sq (norm_nonneg f'), ← Real.sqrt_sq (norm_nonneg f), hsq]

lemma mvneq_of_infinite_dim {q p : H →L[ℂ] H} (hq : IsStarProjection q) (hp : IsStarProjection p)
    (hqinf : ¬ FiniteDimensional ℂ q.range) (hpinf : ¬ FiniteDimensional ℂ p.range) :
    MVNEq q p := by
  have hq_cl : IsClosed (q.range : Set H) := by
    have : q.range = (1 - q).ker := by
      ext ξ
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
        sub_apply, one_apply_eq_self, sub_eq_zero]
      exact ⟨fun ⟨η, hη⟩ => by rw [← hη]; exact (congrArg (fun f : H →L[ℂ] H => f η) hq.isIdempotentElem.eq).symm,
        fun h => ⟨ξ, h.symm⟩⟩
    rw [this]; exact (1 - q).isClosed_ker
  have hp_cl : IsClosed (p.range : Set H) := by
    have : p.range = (1 - p).ker := by
      ext ξ
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
        sub_apply, one_apply_eq_self, sub_eq_zero]
      exact ⟨fun ⟨η, hη⟩ => by rw [← hη]; exact (congrArg (fun f : H →L[ℂ] H => f η) hp.isIdempotentElem.eq).symm,
        fun h => ⟨ξ, h.symm⟩⟩
    rw [this]; exact (1 - p).isClosed_ker
  have : CompleteSpace q.range := hq_cl.completeSpace_coe
  have : CompleteSpace p.range := hp_cl.completeSpace_coe
  have hq_eq : q = q.range.starProjection :=
    ContinuousLinearMap.IsStarProjection.ext hq isStarProjection_starProjection
      (Submodule.range_starProjection q.range).symm
  have hp_eq : p = p.range.starProjection :=
    ContinuousLinearMap.IsStarProjection.ext hp isStarProjection_starProjection
      (Submodule.range_starProjection p.range).symm
  obtain ⟨wq, bq, hcq, hiq⟩ := countable_and_infinite_hilbertBasis hqinf
  obtain ⟨wp, bp, hcp, hip⟩ := countable_and_infinite_hilbertBasis hpinf
  have : Countable wq := hcq
  have : Infinite wq := hiq
  have : Countable wp := hcp
  have : Infinite wp := hip
  obtain ⟨eqv⟩ := (inferInstance : Nonempty (wq ≃ wp))
  let lpEquiv : lp (fun _ : wq => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : wp => ℂ) 2 := lpEquivOfEquiv eqv
  let u : q.range ≃ₗᵢ[ℂ] p.range := bq.repr.trans (lpEquiv.trans bp.repr.symm)
  let v : H →L[ℂ] H :=
    p.range.subtypeL.comp (u.toLinearIsometry.toContinuousLinearMap.comp q.range.orthogonalProjectionOnto)
  let w : H →L[ℂ] H :=
    q.range.subtypeL.comp (u.symm.toLinearIsometry.toContinuousLinearMap.comp p.range.orthogonalProjectionOnto)
  have hw_eq : star v = w := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    have hx : ⟪(w x : H), y⟫_ℂ = ⟪u.symm (p.range.orthogonalProjectionOnto x), q.range.orthogonalProjectionOnto y⟫_ℂ := by
      have h1 : w x = (u.symm (p.range.orthogonalProjectionOnto x) : H) := rfl
      rw [h1]
      have h0 : ⟪(u.symm (p.range.orthogonalProjectionOnto x) : H),
          y - (q.range.orthogonalProjectionOnto y : H)⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero y _
          (u.symm (p.range.orthogonalProjectionOnto x)).2)
      calc ⟪(u.symm (p.range.orthogonalProjectionOnto x) : H), y⟫_ℂ
          = ⟪(u.symm (p.range.orthogonalProjectionOnto x) : H),
              (q.range.orthogonalProjectionOnto y : H) + (y - (q.range.orthogonalProjectionOnto y : H))⟫_ℂ := by
            congr 1; abel
        _ = ⟪(u.symm (p.range.orthogonalProjectionOnto x) : H),
              (q.range.orthogonalProjectionOnto y : H)⟫_ℂ + 0 := by rw [inner_add_right, h0]
        _ = ⟪u.symm (p.range.orthogonalProjectionOnto x), q.range.orthogonalProjectionOnto y⟫_ℂ := by
            rw [add_zero]; rfl
    have hy : ⟪x, v y⟫_ℂ = ⟪p.range.orthogonalProjectionOnto x, u (q.range.orthogonalProjectionOnto y)⟫_ℂ := by
      have h1 : v y = (u (q.range.orthogonalProjectionOnto y) : H) := rfl
      rw [h1]
      have h0 : ⟪x - (p.range.orthogonalProjectionOnto x : H),
          (u (q.range.orthogonalProjectionOnto y) : H)⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero x _ (u (q.range.orthogonalProjectionOnto y)).2
      calc ⟪x, (u (q.range.orthogonalProjectionOnto y) : H)⟫_ℂ
          = ⟪(p.range.orthogonalProjectionOnto x : H) + (x - (p.range.orthogonalProjectionOnto x : H)),
              (u (q.range.orthogonalProjectionOnto y) : H)⟫_ℂ := by congr 1; abel
        _ = ⟪(p.range.orthogonalProjectionOnto x : H),
              (u (q.range.orthogonalProjectionOnto y) : H)⟫_ℂ + 0 := by rw [inner_add_left, h0]
        _ = ⟪p.range.orthogonalProjectionOnto x, u (q.range.orthogonalProjectionOnto y)⟫_ℂ := by
            rw [add_zero]; rfl
    rw [hx, hy, ← u.inner_map_map (u.symm (p.range.orthogonalProjectionOnto x))
      (q.range.orthogonalProjectionOnto y), u.apply_symm_apply]
  refine ⟨v, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun ξ => ?_
    rw [mul_apply_eq_comp, hw_eq]
    have hproj : p.range.orthogonalProjectionOnto (u (q.range.orthogonalProjectionOnto ξ) : H) =
        u (q.range.orthogonalProjectionOnto ξ) := by
      apply Subtype.ext
      change p.range.starProjection (u (q.range.orthogonalProjectionOnto ξ) : H) =
        (u (q.range.orthogonalProjectionOnto ξ) : H)
      exact Submodule.starProjection_eq_self_iff.mpr (u (q.range.orthogonalProjectionOnto ξ)).2
    change (u.symm (p.range.orthogonalProjectionOnto (u (q.range.orthogonalProjectionOnto ξ) : H)) : H) = q ξ
    rw [hproj, u.symm_apply_apply]
    conv_rhs => rw [hq_eq]
    rfl
  · refine ContinuousLinearMap.ext fun ξ => ?_
    rw [mul_apply_eq_comp, hw_eq]
    have hproj : q.range.orthogonalProjectionOnto (u.symm (p.range.orthogonalProjectionOnto ξ) : H) =
        u.symm (p.range.orthogonalProjectionOnto ξ) := by
      apply Subtype.ext
      change q.range.starProjection (u.symm (p.range.orthogonalProjectionOnto ξ) : H) =
        (u.symm (p.range.orthogonalProjectionOnto ξ) : H)
      exact Submodule.starProjection_eq_self_iff.mpr (u.symm (p.range.orthogonalProjectionOnto ξ)).2
    change (u (q.range.orthogonalProjectionOnto (u.symm (p.range.orthogonalProjectionOnto ξ) : H)) : H) = p ξ
    rw [hproj, u.apply_symm_apply]
    conv_rhs => rw [hp_eq]
    rfl

lemma isTypeIII_generatedBy : IsTypeIII (generatedBy T_op) := by
  intro p ⟨hp_proj, hpM, hpfin⟩
  by_contra hp0
  obtain ⟨q, hq_proj, hqM, hqp, hq0, hqp_ne⟩ := subproj_of_proj hpM hp_proj hp0
  have hq_inf : ¬ FiniteDimensional ℂ q.range := infinite_dim_of_proj hqM hq_proj hq0
  have hp_inf : ¬ FiniteDimensional ℂ p.range := infinite_dim_of_proj hpM hp_proj hp0
  have hmvn : MVNEq q p := mvneq_of_infinite_dim hq_proj hp_proj hq_inf hp_inf
  exact hqp_ne (hpfin q hq_proj hqM hqp hmvn)

end

end OMA.P_mo_283815

theorem OMA.solution : type_of% @OMA.S_mo_283815.main :=
  ⟨OMA.P_mo_283815.H, inferInstance, inferInstance, inferInstance,
    ⟨⟨OMA.P_mo_283815.e ((0 : Fin 4), (1 : OMA.P_mo_283815.G)), 0, by
      intro h
      have h0 := congrArg (fun x : OMA.P_mo_283815.H => x (0, 1)) h
      simp [OMA.P_mo_283815.e_apply] at h0⟩⟩,
    OMA.P_mo_283815.T_op,
    ⟨OMA.P_mo_283815.isFactor_generatedBy, OMA.P_mo_283815.isTypeIII_generatedBy⟩⟩
