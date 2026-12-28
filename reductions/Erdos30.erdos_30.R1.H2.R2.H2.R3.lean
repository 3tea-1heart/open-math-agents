import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2

-- Reduction Erdos30.erdos_30.R1.H2.R2.H2.R3 of step Erdos30.erdos_30.R1.H2.R2.H2
-- Credit: @YlliBala

/-
# Ordered two-sided integer representations for the Sidon diameter problem

Count a regular complementary pair of distances as +1 and simultaneous
absence as -1. Take strict records of the running score, keeping only
the earliest occurrence of an unordered pair of lower endpoints, then
discard labels through the square root of the product of size and span.

H1 asks for the deficit bound from the number of eligible records.
H2 asks for one small positive multiplier which fails on at least half
the eligible targets. Both representations must use the same multiplier
with earlier records on one side and later records on the other. Subtracting two subset sums gives coefficients in
{-1,0,1}, even when the subsets intersect.

The combinatorial implication is proved here. In a list of more than
38 m t columns of four tagged endpoints on m marks, some column has
both representations with multiplier t. The proof counts distinct
endpoint histograms by geometric weights and uses disjoint selections
in the two orders. No upper bound for the multiplier is assumed in
that part of the proof.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R3

open scoped Classical

/-- Extraction from the deficit in the squared cardinality. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∀ (a b : ℕ), a ∈ A → b ∈ A → (∀ x ∈ A, a ≤ x ∧ x ≤ b) → b - a ≤ A.card ^ 2 →
    let L := b - a
    let good := fun (d : ℕ) (p : Fin 4 → ℕ) =>
      (∀ r, p r ∈ A ∧ a < p r ∧ p r < b) ∧ Function.Injective p ∧
      p 1 = p 0 + d ∧ p 3 = p 2 + (L - d)
    let hit := fun d : ℕ => ∃ x ∈ A, x + d ∈ A
    let score := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n,
      if ∃ p, good d p then (1 : ℤ) else if hit d ∨ hit (L - d) then 0 else -1
    let peak := fun d : ℕ => 0 < d ∧ d < L / 16 ∧ ∀ e < d, score e < score d
    let keep := fun (d : ℕ) (p : Fin 4 → ℕ) =>
      good d p ∧ peak d ∧ A.card * L < d ^ 2 ∧
      ∀ e < d, peak e → ∀ u, good e u →
        ({u 0, u 2} : Finset ℕ) ≠ {p 0, p 2}
    ∃ (S : Finset ℕ) (v : ℕ → Fin 4 → ℕ), (∀ i ∈ S, keep i (v i)) ∧
      (∀ d, (∃ p, keep d p) → d ∈ S) ∧
      (A.card : ℝ) ^ 2 ≤ (b : ℝ) - (a : ℝ) + C * ((A.card : ℝ) + S.card)

/-- A common integer multiplier on opposite sides of a strict record. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∀ (a b : ℕ), a ∈ A → b ∈ A → (∀ x ∈ A, a ≤ x ∧ x ≤ b) → b - a ≤ A.card ^ 2 →
    let L := b - a
    let good := fun (d : ℕ) (p : Fin 4 → ℕ) =>
      (∀ r, p r ∈ A ∧ a < p r ∧ p r < b) ∧ Function.Injective p ∧
      p 1 = p 0 + d ∧ p 3 = p 2 + (L - d)
    let hit := fun d : ℕ => ∃ x ∈ A, x + d ∈ A
    let score := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n,
      if ∃ p, good d p then (1 : ℤ) else if hit d ∨ hit (L - d) then 0 else -1
    let peak := fun d : ℕ => 0 < d ∧ d < L / 16 ∧ ∀ e < d, score e < score d
    let keep := fun (d : ℕ) (p : Fin 4 → ℕ) =>
      good d p ∧ peak d ∧ A.card * L < d ^ 2 ∧
      ∀ e < d, peak e → ∀ u, good e u →
        ({u 0, u 2} : Finset ℕ) ≠ {p 0, p 2}
    ∀ (S : Finset ℕ) (v : ℕ → Fin 4 → ℕ), (∀ i ∈ S, keep i (v i)) →
    (∀ d, (∃ p, keep d p) → d ∈ S) →
    let M := fun (i : ℕ) (p : Fin 4 × ℕ) => if v i p.1 = p.2 then (1 : ℤ) else 0
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (A.card : ℝ) ^ δ ∧
    ∃ D : Finset ℕ, D ⊆ S ∧ S.card ≤ 2 * D.card ∧ ∀ i ∈ D, ¬ (
      (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, j < i) ∧
        (∑ j ∈ X, M j) - (∑ j ∈ Y, M j) = t • M i) ∧
      (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, i < j) ∧
        (∑ j ∈ X, M j) - (∑ j ∈ Y, M j) = t • M i))

/-- Keep a column only if no signed combination of the previously kept columns equals it. -/
lemma greedy_span {G : Type} [AddCommGroup G] (S : Finset ℕ) (a : ℕ → G) (ord : ℕ → ℕ)
    (hin : Set.InjOn ord ↑S) :
    ∃ B : Finset ℕ, B ⊆ S ∧
      Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, a i) (↑B.powerset : Set (Finset ℕ)) ∧
      ∀ i ∈ S, i ∉ B → ∃ X Y : Finset ℕ, X ⊆ B ∧ Y ⊆ B ∧
        (∀ j ∈ X ∪ Y, ord j < ord i) ∧ (∑ j ∈ X, a j) - (∑ j ∈ Y, a j) = a i := by
  induction S using Finset.induction_on_max_value ord with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    simp
  | insert i S hi hmax ih =>
    have hsub := Finset.subset_insert i S
    obtain ⟨B, hB, hd, hspan⟩ := ih (hin.mono (Finset.coe_subset.mpr hsub))
    by_cases h : ∃ X Y : Finset ℕ, X ⊆ B ∧ Y ⊆ B ∧
        (∑ j ∈ X, a j) - (∑ j ∈ Y, a j) = a i
    · refine ⟨B, hB.trans hsub, hd, ?_⟩
      intro k hk hkb
      rcases Finset.mem_insert.mp hk with rfl | hks
      · obtain ⟨X, Y, hX, hY, he⟩ := h
        refine ⟨X, Y, hX, hY, ?_, he⟩
        intro j hj
        have hjs := hB (Finset.union_subset hX hY hj)
        refine lt_of_le_of_ne (hmax j hjs) ?_
        intro heq
        exact hi ((hin (hsub hjs) (Finset.mem_insert_self _ _) heq) ▸ hjs)
      · exact hspan k hks hkb
    · refine ⟨insert i B, Finset.insert_subset_insert i hB, ?_, ?_⟩
      · intro X hX Y hY he
        change (∑ j ∈ X, a j) = ∑ j ∈ Y, a j at he
        have hx := Finset.subset_insert_iff.mp (Finset.mem_powerset.mp hX)
        have hy := Finset.subset_insert_iff.mp (Finset.mem_powerset.mp hY)
        by_cases hix : i ∈ X
        · rw [← Finset.add_sum_erase X a hix] at he
          by_cases hiy : i ∈ Y
          · rw [← Finset.add_sum_erase Y a hiy] at he
            have heq := hd (Finset.mem_powerset.mpr hx) (Finset.mem_powerset.mpr hy)
              (add_left_cancel he)
            exact (Finset.insert_erase hix).symm.trans
              ((congrArg (insert i) heq).trans (Finset.insert_erase hiy))
          · rw [Finset.erase_eq_of_notMem hiy] at hy
            exact (h ⟨Y, X.erase i, hy, hx, sub_eq_iff_eq_add.mpr he.symm⟩).elim
        · rw [Finset.erase_eq_of_notMem hix] at hx
          by_cases hiy : i ∈ Y
          · rw [← Finset.add_sum_erase Y a hiy] at he
            exact (h ⟨X, Y.erase i, hx, hy, sub_eq_iff_eq_add.mpr he⟩).elim
          · rw [Finset.erase_eq_of_notMem hiy] at hy
            exact hd (Finset.mem_powerset.mpr hx) (Finset.mem_powerset.mpr hy) he
      · intro k hk hkb
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact (hkb (Finset.mem_insert_self _ _)).elim
        · have hb := Finset.subset_insert i B
          obtain ⟨X, Y, hX, hY, ho, he⟩ := hspan k hks (fun h => hkb (hb h))
          exact ⟨X, Y, hX.trans hb, hY.trans hb, ho, he⟩

/-- Extract a fresh set of columns at each step. The disjointness of these sets
keeps both sums free of repetitions when their differences are added. -/
lemma mult_span {G : Type} [AddCommGroup G] (S : Finset ℕ) (a : ℕ → G) (ord : ℕ → ℕ)
    (hin : Set.InjOn ord ↑S) (K : ℕ)
    (hK : ∀ B : Finset ℕ, B ⊆ S →
      Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, a i) (↑B.powerset : Set (Finset ℕ)) →
      B.card ≤ K) (t : ℕ) :
    ∃ E : Finset ℕ, E ⊆ S ∧ E.card ≤ K * t ∧
      ∀ i ∈ S, i ∉ E → ∃ X Y : Finset ℕ, X ⊆ E ∧ Y ⊆ E ∧
        (∀ j ∈ X ∪ Y, ord j < ord i) ∧ (∑ j ∈ X, a j) - (∑ j ∈ Y, a j) = t • a i := by
  induction t with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, by simp, fun i _ _ => ?_⟩
    exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨E, hES, hE, he⟩ := ih
    have hsub : S \ E ⊆ S := Finset.sdiff_subset
    obtain ⟨B, hB, hBi, hb⟩ := greedy_span (S \ E) a ord (hin.mono hsub)
    have hBS := hB.trans hsub
    have hd : Disjoint E B := Finset.disjoint_left.mpr fun _ hu hv =>
      (Finset.mem_sdiff.mp (hB hv)).2 hu
    refine ⟨E ∪ B, Finset.union_subset hES hBS, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Nat.mul_succ]
      exact Nat.add_le_add hE (hK B hBS hBi)
    intro i hi hne
    obtain ⟨hiE, hiB⟩ := not_or.mp (mt Finset.mem_union.mpr hne)
    obtain ⟨X, Y, hX, hY, hxy, heq⟩ := he i hi hiE
    obtain ⟨U, V, hU, hV, huv, hunit⟩ := hb i (Finset.mem_sdiff.mpr ⟨hi, hiE⟩) hiB
    refine ⟨X ∪ U, Y ∪ V, Finset.union_subset_union hX hU, Finset.union_subset_union hY hV,
      ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · rcases Finset.mem_union.mp hj with hx | hu
        · exact hxy j (Finset.mem_union.mpr (.inl hx))
        · exact huv j (Finset.mem_union.mpr (.inl hu))
      · rcases Finset.mem_union.mp hj with hy | hv
        · exact hxy j (Finset.mem_union.mpr (.inr hy))
        · exact huv j (Finset.mem_union.mpr (.inr hv))
    · rw [Finset.sum_union (hd.mono hX hU), Finset.sum_union (hd.mono hY hV),
        ← sub_add_sub_comm, heq, hunit, succ_nsmul]

/-- Apply the extraction in both orders. When the exceptional sets cannot cover
the list, the same target and multiplier work in both directions. -/
lemma both_sides {G : Type} [AddCommGroup G] (S : Finset ℕ) (a : ℕ → G) (K : ℕ)
    (hK : ∀ B : Finset ℕ, B ⊆ S →
      Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, a i) (↑B.powerset : Set (Finset ℕ)) →
      B.card ≤ K) (t : ℕ) (ht : 2 * K * t < S.card) :
    ∃ i ∈ S,
      (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, j < i) ∧
        (∑ j ∈ X, a j) - (∑ j ∈ Y, a j) = t • a i) ∧
      (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, i < j) ∧
        (∑ j ∈ X, a j) - (∑ j ∈ Y, a j) = t • a i) := by
  let M := S.sup id
  have hM : ∀ j ∈ S, j ≤ M := fun _ hj => Finset.le_sup (f := id) hj
  have hinv : Set.InjOn (fun j : ℕ => M - j) ↑S := by
    intro i hi j hj h
    change M - i = M - j at h
    have := hM i hi
    have := hM j hj
    omega
  obtain ⟨L, hLS, hL, hl⟩ := mult_span S a id (fun _ _ _ _ h => h) K hK t
  obtain ⟨R, hRS, hR, hr⟩ := mult_span S a (fun j => M - j) hinv K hK t
  have hlt : (L ∪ R).card < S.card := by
    rw [two_mul, add_mul] at ht
    exact lt_of_le_of_lt ((Finset.card_union_le L R).trans (Nat.add_le_add hL hR)) ht
  obtain ⟨i, hi, hex⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hiL, hiR⟩ := not_or.mp (mt Finset.mem_union.mpr hex)
  refine ⟨i, hi, ?_, ?_⟩
  · obtain ⟨X, Y, hX, hY, hxy, he⟩ := hl i hi hiL
    exact ⟨X, Y, hX.trans hLS, hY.trans hLS, hxy, he⟩
  · obtain ⟨X, Y, hX, hY, hxy, he⟩ := hr i hi hiR
    refine ⟨X, Y, hX.trans hRS, hY.trans hRS, ?_, he⟩
    intro j hj
    have hji : M - j < M - i := hxy j hj
    omega

/-- Distinct histograms are bounded in aggregate by a product of geometric sums. -/
lemma histogram_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (H : Finset ℕ → ι → ℕ)
    (hinj : Set.InjOn H (↑S.powerset : Set (Finset ℕ)))
    (htot : ∀ T ∈ S.powerset, ∑ p, H T p = 4 * T.card) :
    ((5/6 : ℝ)^4 + 1)^S.card ≤ 6 ^ Fintype.card ι := by
  let q : ℝ := 5/6
  let N := 4 * S.card + 1
  have hq : 0 ≤ q := by norm_num [q]
  have hgeom : ∑ j ∈ Finset.range N, q ^ j ≤ 6 := by
    have hn := pow_nonneg hq N
    have he := geom_sum_mul_neg q N
    unfold q at *
    linarith
  have hs : S.powerset.image H ⊆ Fintype.piFinset (fun _ : ι => Finset.range N) := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      H T p ≤ ∑ r, H T r :=
        Finset.single_le_sum (f := H T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      _ = 4 * T.card := htot T hT
      _ ≤ 4 * S.card := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.mem_powerset.mp hT))
  calc
    (q^4 + 1)^S.card = ∏ _ ∈ S, (q^4 + 1) := by rw [Finset.prod_const]
    _ = ∑ T ∈ S.powerset, ∏ _ ∈ T, q^4 := Finset.prod_add_one (f := fun _ => q^4) S
    _ = ∑ x ∈ S.powerset.image H, ∏ p, q ^ x p := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, htot T hT, pow_mul]
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.range N), ∏ p, q ^ x p :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ =>
        Finset.prod_nonneg (fun p _ => pow_nonneg hq _))
    _ = ∏ _ : ι, ∑ j ∈ Finset.range N, q ^ j :=
      Finset.sum_prod_piFinset _ (fun (_ : ι) j => q ^ j)
    _ ≤ 6 ^ Fintype.card ι := by
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => pow_nonneg hq _)) hgeom _

/-- Any dissociated list of four-role endpoint columns has at most 19 entries per mark. -/
lemma distinct_bound (A S : Finset ℕ) (v : ℕ → Fin 4 → ℕ)
    (hv : ∀ i ∈ S, ∀ r, v i r ∈ A)
    (hinj : Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T,
      (fun (p : Fin 4 × ℕ) => if v i p.1 = p.2 then (1 : ℤ) else 0))
      (↑S.powerset : Set (Finset ℕ))) :
    S.card ≤ 19 * A.card := by
  let H (T : Finset ℕ) (p : Fin 4 × ↥A) :=
    ∑ i ∈ T, if v i p.1 = p.2.val then (1 : ℕ) else 0
  have hi : Set.InjOn H (↑S.powerset : Set (Finset ℕ)) := by
    intro T hT U hU he
    apply hinj hT hU
    funext p
    simp only [Finset.sum_apply]
    by_cases hp : p.2 ∈ A
    · have htu := congrFun he (p.1, ⟨p.2, hp⟩)
      simpa [H] using congrArg (fun n : ℕ => (n : ℤ)) htu
    · have hz (R : Finset ℕ) (hR : R ∈ S.powerset) :
          (∑ i ∈ R, if v i p.1 = p.2 then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact if_neg (fun heq : v i p.1 = p.2 => hp (heq ▸ hv i (Finset.mem_powerset.mp hR hi) p.1))
      exact (hz T hT).trans (hz U hU).symm
  have ht : ∀ T ∈ S.powerset, ∑ p, H T p = 4 * T.card := by
    intro T hT
    unfold H
    rw [Finset.sum_comm]
    have hj (i : ℕ) (hi : i ∈ T) :
        (∑ p : Fin 4 × ↥A, if v i p.1 = p.2.val then (1 : ℕ) else 0) = 4 := by
      rw [Fintype.sum_prod_type]
      have hr (r : Fin 4) :
          (∑ x : ↥A, if v i r = x.val then (1 : ℕ) else 0) = 1 := by
        let x : ↥A := ⟨v i r, hv i (Finset.mem_powerset.mp hT hi) r⟩
        rw [Finset.sum_eq_single x]
        · simp [x]
        · intro y _ hy
          exact if_neg (fun heq => hy (Subtype.ext heq.symm))
        · simp
      rw [Finset.sum_congr rfl (fun r _ => hr r)]
      simp
    rw [Finset.sum_congr rfl hj]
    simp [mul_comm]
  have hw := histogram_weight S H hi ht
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, pow_mul] at hw
  by_contra! h
  exact (not_lt_of_ge hw) (calc
    ((6 : ℝ)^4)^A.card ≤ (((5/6 : ℝ)^4 + 1)^19)^A.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((5/6 : ℝ)^4 + 1)^(19*A.card) := (pow_mul _ _ _).symm
    _ < ((5/6 : ℝ)^4 + 1)^S.card := pow_lt_pow_right₀ (by norm_num) h)

lemma growth (C ε : ℝ) (hC : 0 < C) (he : 0 < ε) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      C * (m : ℝ) * ((m : ℝ) ^ (ε / 2) + 1) ≤ (m : ℝ) ^ (1 + ε) := by
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp ht (max 1 (2 * C))
  refine ⟨max 1 k, ?_⟩
  intro m hm
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (le_max_left 1 k).trans hm
  obtain ⟨h1, h2⟩ := max_le_iff.mp (hk m ((le_max_right 1 k).trans hm))
  let y := (m : ℝ) ^ (ε / 2)
  have h : C * (y + 1) ≤ y * y := calc
    C * (y + 1) ≤ C * (y + y) := mul_le_mul_of_nonneg_left
      (add_le_add_right h1 y) hC.le
    _ = 2 * C * y := by ring
    _ ≤ y * y := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)
  calc
    C * (m : ℝ) * (y + 1) = (m : ℝ) * (C * (y + 1)) := by ring
    _ ≤ (m : ℝ) * (y * y) := mul_le_mul_of_nonneg_left h hmpos.le
    _ = (m : ℝ) ^ (1 + ε) := by
      dsimp only [y]
      rw [Real.rpow_add hmpos, Real.rpow_one, ← Real.rpow_add hmpos, add_halves]

/-- Every set of failed targets has size at most 38 times the number of
marks times the multiplier. This is independent of the Sidon hypotheses. -/
lemma failed_targets (A S D : Finset ℕ) (v : ℕ → Fin 4 → ℕ)
    (hv : ∀ i ∈ S, ∀ r, v i r ∈ A) (hD : D ⊆ S) (t : ℕ)
    (hbad :
      let M := fun (i : ℕ) (p : Fin 4 × ℕ) => if v i p.1 = p.2 then (1 : ℤ) else 0
      ∀ i ∈ D, ¬ (
        (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, j < i) ∧
          (∑ j ∈ X, M j) - (∑ j ∈ Y, M j) = t • M i) ∧
        (∃ X Y : Finset ℕ, X ⊆ S ∧ Y ⊆ S ∧ (∀ j ∈ X ∪ Y, i < j) ∧
          (∑ j ∈ X, M j) - (∑ j ∈ Y, M j) = t • M i))) :
    D.card ≤ 38 * A.card * t := by
  let M := fun (i : ℕ) (p : Fin 4 × ℕ) => if v i p.1 = p.2 then (1 : ℤ) else 0
  have hcount (B : Finset ℕ) (hB : B ⊆ D)
      (hi : Set.InjOn (fun T : Finset ℕ => ∑ j ∈ T, M j)
        (↑B.powerset : Set (Finset ℕ))) : B.card ≤ 19 * A.card :=
    distinct_bound A B v (fun i h => hv i (hD (hB h))) hi
  by_contra! h
  have hlt : 2 * (19 * A.card) * t < D.card := by
    rw [← mul_assoc 2 19]
    exact h
  obtain ⟨i, hi, ⟨X, Y, hX, hY, lo, hlo⟩, ⟨U, V, hU, hV, up, hup⟩⟩ :=
    both_sides D M (19 * A.card) hcount t hlt
  exact hbad i hi ⟨⟨X, Y, hX.trans hD, hY.trans hD, lo, hlo⟩,
    ⟨U, V, hU.trans hD, hV.trans hD, up, hup⟩⟩

lemma absorb_count (a b m s d t : ℕ) (C ε : ℝ)
    (hC : 0 < C)
    (hdef : (m : ℝ) ^ 2 ≤ (b : ℝ) - (a : ℝ) + C * ((m : ℝ) + s))
    (hg : 77 * C * (m : ℝ) * ((m : ℝ) ^ (ε / 2) + 1) ≤ (m : ℝ) ^ (1 + ε))
    (ht : (t : ℝ) ≤ (m : ℝ) ^ (ε / 2)) (half : s ≤ 2 * d)
    (hDcard : d ≤ 38 * m * t) :
    (m : ℝ) ^ 2 - (m : ℝ) ^ (1 + ε) ≤ (b : ℝ) - (a : ℝ) := by
  have hsize : s ≤ 76 * m * t := by
    calc
      _ ≤ 2 * d := half
      _ ≤ 2 * (38 * m * t) := Nat.mul_le_mul_left 2 hDcard
      _ = _ := by ring
  let y := (m : ℝ) ^ (ε / 2)
  have hy : 0 ≤ y := by unfold y; positivity
  have hty : (t : ℝ) ≤ y + 1 := ht.trans (le_add_of_nonneg_right zero_le_one)
  have hsize' : (s : ℝ) ≤ 76 * (m : ℝ) * (t : ℝ) := by
    exact_mod_cast hsize
  have hcost : C * ((m : ℝ) + s) ≤ (m : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ C * ((m : ℝ) + 76 * (m : ℝ) * (y + 1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (hsize'.trans (mul_le_mul_of_nonneg_left hty (by positivity))) _)
          hC.le
      _ ≤ 77 * C * (m : ℝ) * (y + 1) := by
        nlinarith only [mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg m : (0 : ℝ) ≤ _)) hy]
      _ ≤ _ := hg
  linarith only [hdef, hcost]

/-- The two hypotheses suffice for the diameter estimate at every positive exponent. -/
lemma full_diameter : H1 → H2 → OMA.R_Erdos30_erdos_30_R1.H2 := by
  rintro ⟨C, hC, K₁, h₁⟩ h₂ ε he
  obtain ⟨K₂, h₂'⟩ := h₂ (ε / 2) (half_pos he)
  obtain ⟨K₃, hg⟩ := growth (77 * C) ε (by positivity) he
  refine ⟨max 1 (max K₁ (max K₂ K₃)), ?_⟩
  intro A hA hlarge
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := A.min'_mem hne
  have hb : b ∈ A := A.max'_mem hne
  have hext : ∀ x ∈ A, a ≤ x ∧ x ≤ b :=
    fun x hx => ⟨A.min'_le x hx, A.le_max' x hx⟩
  refine ⟨a, ha, b, hb, ?_⟩
  by_cases hspan : b - a ≤ A.card ^ 2
  · obtain ⟨S, v, hv, hfull, hdef⟩ := h₁ A hA (by omega) a b ha hb hext hspan
    obtain ⟨t, _, ht, D, hD, half, hbad⟩ :=
      h₂' A hA (by omega) a b ha hb hext hspan S v hv hfull
    have hDcard := failed_targets A S D v (fun i h r => ((hv i h).1.1 r).1) hD t hbad
    exact absorb_count a b A.card S.card D.card t C ε hC hdef
      (hg A.card (by omega)) ht half hDcard
  · have hle : (A.card : ℝ) ^ 2 + (a : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (show A.card ^ 2 + a ≤ b by omega)
    have hn : 0 ≤ (A.card : ℝ) ^ (1 + ε) := by positivity
    linarith only [hle, hn]

/-- The strict small-exponent step follows from the all-exponent implication. -/
theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H2 := by
  intro h₁ h₂ ε he _
  exact full_diameter h₁ h₂ ε he

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R3
