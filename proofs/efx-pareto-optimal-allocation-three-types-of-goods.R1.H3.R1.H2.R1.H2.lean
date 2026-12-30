import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1

/-!
# Proof of `efx-pareto-optimal-allocation-three-types-of-goods.R1.H3.R1.H2.R1.H2`

Given the residual allocation `x` on `Rᶜ` and the cut condition on `(U, V)`, we classify
pairs `(t, c) : T × Fin 3` as frequent when at least `5 * d` agents in `Rᶜ` have type `t`
and receive the singleton bundle `c`. Counting non-singleton agents (at most `d`),
singleton agents on goods in `V` (at most `∑ c ∈ V, (m c - s c)`), and infrequent
singleton agents (at most `|T| * 3 * (5 * d)`) verifies Hall's marriage condition between
`R` and `Σ c : Fin 3, Fin (s c)`. Extending `x` to `R` via the resulting bijection of
frequent singletons preserves totals and allows greedy injection of any subset `A` of
size at most `5 * d` into `Rᶜ`.
-/

namespace OMA.Proof_efx_H2

open Finset

private def unitBundle (c : Fin 3) : Fin 3 → ℕ :=
  fun c' => if c' = c then 1 else 0

private lemma exists_unitBundle_of_sum_eq_one {v : Fin 3 → ℕ} (hv : ∑ c : Fin 3, v c = 1) :
    ∃ c : Fin 3, v = unitBundle c := by
  rw [Fin.sum_univ_three] at hv
  have hcase : (v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0) ∨
      (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0) ∨
      (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) := by omega
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨0, funext fun c => ?_⟩
    fin_cases c <;> simp [unitBundle, h0, h1, h2]
  · refine ⟨1, funext fun c => ?_⟩
    fin_cases c <;> simp [unitBundle, h0, h1, h2]
  · refine ⟨2, funext fun c => ?_⟩
    fin_cases c <;> simp [unitBundle, h0, h1, h2]

theorem prove_H2 :
    OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1.H2 := by
  intro T _ _ n d m w R s hd hRlt hsm hsR hmtot hcut x hx1 hxtot
  classical
  let K : Finset (Fin n) := Rᶜ
  have hKcard : K.card + R.card = n := by
    dsimp [K]
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel hRlt.le]
  have hKne : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, zero_add] at hKcard
    omega
  obtain ⟨k0, hk0⟩ := hKne
  let j0 : ↥K := ⟨k0, hk0⟩
  let copies (t : T) (c : Fin 3) : Finset (↥K) :=
    Finset.univ.filter fun j => w j.1 = t ∧ x j = unitBundle c
  let Freq (t : T) (c : Fin 3) : Prop := 5 * d ≤ (copies t c).card
  let nbr (i : ↥R) : Finset (Σ c : Fin 3, Fin (s c)) :=
    Finset.univ.filter fun p => Freq (w i.1) p.1
  have hHall : ∀ S : Finset (↥R), S.card ≤ (S.biUnion nbr).card := by
    intro S
    by_contra hlt
    push Not at hlt
    let U : Finset T := S.image (fun i => w i.1)
    let V : Finset (Fin 3) := Finset.univ.filter fun c => ∃ t ∈ U, Freq t c
    have hbiU : S.biUnion nbr = V.sigma (fun c => (Finset.univ : Finset (Fin (s c)))) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_univ, and_true, nbr,
        Finset.mem_filter, true_and, V, U, Finset.mem_image]
      constructor
      · rintro ⟨i, hiS, hfr⟩
        exact ⟨w i.1, ⟨i, hiS, rfl⟩, hfr⟩
      · rintro ⟨t, ⟨i, hiS, rfl⟩, hfr⟩
        exact ⟨i, hiS, hfr⟩
    have hbiCard : (S.biUnion nbr).card = ∑ c ∈ V, s c := by
      rw [hbiU, Finset.card_sigma]
      simp
    have hScard : S.card ≤ (R.filter fun i => w i ∈ U).card := by
      have hinj : Set.InjOn (Subtype.val : ↥R → Fin n) ↑S :=
        fun a _ b _ hab => Subtype.ext hab
      rw [← Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨a, haS, rfl⟩
      exact Finset.mem_filter.mpr ⟨a.2, Finset.mem_image.mpr ⟨a, haS, rfl⟩⟩
    have hVlt : ∑ c ∈ V, s c < (R.filter fun i => w i ∈ U).card := by omega
    have hKbig := hcut U V hVlt
    let Q : Finset (↥K) := Finset.univ.filter fun j => w j.1 ∈ U
    have hQeq : (K.filter fun i => w i ∈ U).card = Q.card := by
      have hinj : Set.InjOn (Subtype.val : ↥K → Fin n) ↑Q :=
        fun a _ b _ hab => Subtype.ext hab
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Q, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiK, hwi⟩
        exact ⟨⟨i, hiK⟩, hwi, rfl⟩
      · rintro ⟨a, hwa, rfl⟩
        exact ⟨a.2, hwa⟩
    let Qbig : Finset (↥K) := Q.filter fun j => 2 ≤ ∑ c, x j c
    let QV : Finset (↥K) := Q.filter fun j => (∑ c, x j c = 1) ∧ ∃ c ∈ V, x j = unitBundle c
    let Qrest : Finset (↥K) := Q.filter fun j => (∑ c, x j c = 1) ∧ ∃ c ∉ V, x j = unitBundle c
    have hQsub : Q ⊆ Qbig ∪ (QV ∪ Qrest) := by
      intro j hj
      have h1 := hx1 j
      by_cases h2 : 2 ≤ ∑ c, x j c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h2⟩)
      · have heq1 : ∑ c, x j c = 1 := by omega
        obtain ⟨c, hc⟩ := exists_unitBundle_of_sum_eq_one heq1
        by_cases hcV : c ∈ V
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, heq1, c, hcV, hc⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, heq1, c, hcV, hc⟩))
    have hQbig_le : Qbig.card ≤ d := by
      have h1 : Qbig.card ≤ ∑ j ∈ Qbig, ((∑ c, x j c) - 1) := by
        calc Qbig.card = ∑ _j ∈ Qbig, 1 := by simp
          _ ≤ ∑ j ∈ Qbig, ((∑ c, x j c) - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            have h2 := (Finset.mem_filter.mp hj).2
            omega
      have h2 : ∑ j ∈ Qbig, ((∑ c, x j c) - 1) ≤ ∑ j : ↥K, ((∑ c, x j c) - 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ Qbig)
      have hsum_add :
          (∑ j : ↥K, ((∑ c, x j c) - 1)) + K.card = ∑ j : ↥K, ∑ c, x j c := by
        have hKeq : K.card = ∑ _j : ↥K, 1 := by simp
        rw [hKeq, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact Nat.sub_add_cancel (hx1 j)
      have hsum_tot : ∑ j : ↥K, ∑ c, x j c = ∑ c : Fin 3, (m c - s c) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => hxtot c
      have hms_add : (∑ c : Fin 3, (m c - s c)) + ∑ c : Fin 3, s c = ∑ c : Fin 3, m c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hsm c).le
      omega
    have hQV_le : QV.card ≤ ∑ c ∈ V, (m c - s c) := by
      have h1 : QV.card ≤ ∑ j ∈ QV, ∑ c ∈ V, x j c := by
        calc QV.card = ∑ _j ∈ QV, 1 := by simp
          _ ≤ ∑ j ∈ QV, ∑ c ∈ V, x j c := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨_, _, c0, hc0V, hxj⟩ := Finset.mem_filter.mp hj
            rw [hxj]
            have hsum_eq : ∑ c ∈ V, unitBundle c0 c = 1 := by
              simp [unitBundle, hc0V]
            omega
      have h2 : ∑ j ∈ QV, ∑ c ∈ V, x j c ≤ ∑ j : ↥K, ∑ c ∈ V, x j c :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ QV)
      have h3 : ∑ j : ↥K, ∑ c ∈ V, x j c = ∑ c ∈ V, (m c - s c) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => hxtot c
      omega
    have hQrest_le : Qrest.card ≤ Fintype.card T * 3 * (5 * d) := by
      let pairs : Finset (T × Fin 3) := U ×ˢ Vᶜ
      have hsub : Qrest ⊆ pairs.biUnion (fun p => copies p.1 p.2) := by
        intro j hj
        obtain ⟨hjQ, _, c, hcV, hxj⟩ := Finset.mem_filter.mp hj
        have hwU : w j.1 ∈ U := (Finset.mem_filter.mp hjQ).2
        refine Finset.mem_biUnion.mpr ⟨(w j.1, c), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hwU, Finset.mem_compl.mpr hcV⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, hxj⟩
      have h1 : Qrest.card ≤ ∑ p ∈ pairs, (copies p.1 p.2).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∑ p ∈ pairs, (copies p.1 p.2).card ≤ ∑ _p ∈ pairs, (5 * d) := by
        apply Finset.sum_le_sum
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hpU, hpVc⟩
        have hnotV : p.2 ∉ V := Finset.mem_compl.mp hpVc
        have hnotFreq : ¬ Freq p.1 p.2 := by
          intro hfr
          exact hnotV (Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, p.1, hpU, hfr⟩)
        dsimp [Freq] at hnotFreq
        omega
      have h3 : ∑ _p ∈ pairs, (5 * d) = pairs.card * (5 * d) := by simp
      have h4 : pairs.card ≤ Fintype.card T * 3 := by
        dsimp [pairs]
        rw [Finset.card_product]
        have hUcard : U.card ≤ Fintype.card T := Finset.card_le_univ U
        have hVcard : Vᶜ.card ≤ 3 := by
          calc Vᶜ.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ Vᶜ
            _ = 3 := Fintype.card_fin 3
        exact Nat.mul_le_mul hUcard hVcard
      have h5 : pairs.card * (5 * d) ≤ Fintype.card T * 3 * (5 * d) :=
        Nat.mul_le_mul_right (5 * d) h4
      omega
    have hQcard_le : Q.card ≤ Qbig.card + QV.card + Qrest.card := by
      have h1 := Finset.card_le_card hQsub
      have h2 := Finset.card_union_le Qbig (QV ∪ Qrest)
      have h3 := Finset.card_union_le QV Qrest
      omega
    dsimp [K] at hQeq
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
  have hcard_eq : Fintype.card (↥R) = Fintype.card (Σ c : Fin 3, Fin (s c)) := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp [hsR]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let e : ↥R ≃ Σ c : Fin 3, Fin (s c) := Equiv.ofBijective φ hφ_bij
  let X : Fin n → Fin 3 → ℕ := fun i =>
    if h : i ∈ R then unitBundle (φ ⟨i, h⟩).1 else x ⟨i, Finset.mem_compl.mpr h⟩
  refine ⟨X, ?_, ?_⟩
  · intro c
    rw [← Finset.sum_add_sum_compl R (fun i => X i c)]
    have hsumR : ∑ i ∈ R, X i c = s c := by
      have h1 : ∑ i ∈ R, X i c = ∑ i : ↥R, unitBundle (e i).1 c := by
        rw [← Finset.sum_coe_sort R (fun i => X i c)]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [X, e]
        rw [dif_pos i.2]
      rw [h1, Equiv.sum_comp e (fun p => unitBundle p.1 c), Fintype.sum_sigma]
      trans ∑ x : Fin 3, if c = x then s x else 0
      · apply Finset.sum_congr rfl
        intro x _
        by_cases hcx : c = x
        · subst hcx; simp [unitBundle]
        · simp [unitBundle, hcx]
      · simp
    have hsumK : ∑ i ∈ Rᶜ, X i c = m c - s c := by
      have h1 : ∑ i ∈ Rᶜ, X i c = ∑ j : ↥K, x j c := by
        rw [← Finset.sum_coe_sort Rᶜ (fun i => X i c)]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [X]
        rw [dif_neg (Finset.mem_compl.mp j.2)]
      rw [h1, hxtot c]
    rw [hsumR, hsumK]
    have hlt := hsm c
    omega
  · intro A hA
    let A0 : Finset (Fin n) := A ∩ K
    let B0 : Finset (Fin n) := A ∩ R
    have hdisj : Disjoint A0 B0 := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      exact Finset.mem_compl.mp (Finset.mem_inter.mp hi0).2 (Finset.mem_inter.mp hi1).2
    have hunion : A0 ∪ B0 = A := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, A0, B0, K, Finset.mem_compl]
      tauto
    have hcard_sum : A0.card + B0.card ≤ 5 * d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact hA
    have hBsub : B0 ⊆ R := Finset.inter_subset_right
    have hA0sub : A0 ⊆ K := Finset.inter_subset_right
    have hbuild : ∀ B : Finset (Fin n), B ⊆ R → A0.card + B.card ≤ 5 * d →
        ∃ f : Fin n → ↥K, Set.InjOn f ↑(A0 ∪ B) ∧
          ∀ i ∈ A0 ∪ B, w i = w (f i).1 ∧ X i = x (f i) := by
      intro B
      induction B using Finset.induction_on with
      | empty =>
        intro _ _
        refine ⟨fun i => if h : i ∈ K then ⟨i, h⟩ else j0, ?_, ?_⟩
        · intro u hu v hv huv
          rw [Finset.union_empty] at hu hv
          have huK : u ∈ K := hA0sub hu
          have hvK : v ∈ K := hA0sub hv
          simp only [dif_pos huK, dif_pos hvK, Subtype.mk.injEq] at huv
          exact huv
        · intro i hi
          rw [Finset.union_empty] at hi
          have hiK : i ∈ K := hA0sub hi
          have hiR : i ∉ R := Finset.mem_compl.mp hiK
          dsimp only [X]
          rw [dif_pos hiK, dif_neg hiR]
          exact ⟨rfl, rfl⟩
      | @insert a B haB ih =>
        intro hsub hcard
        have haR : a ∈ R := hsub (Finset.mem_insert_self a B)
        have hBsub' : B ⊆ R := (Finset.subset_insert a B).trans hsub
        have hcardB : A0.card + B.card < 5 * d := by
          rw [Finset.card_insert_of_notMem haB] at hcard
          omega
        obtain ⟨f, hfinj, hfprop⟩ := ih hBsub' hcardB.le
        let c : Fin 3 := (φ ⟨a, haR⟩).1
        have hfreq : 5 * d ≤ (copies (w a) c).card := by
          have hmem := hφ_mem ⟨a, haR⟩
          exact (Finset.mem_filter.mp hmem).2
        have himg_lt : ((A0 ∪ B).image f).card < (copies (w a) c).card := by
          have h1 : ((A0 ∪ B).image f).card ≤ (A0 ∪ B).card := Finset.card_image_le
          have h2 : (A0 ∪ B).card ≤ A0.card + B.card := Finset.card_union_le A0 B
          omega
        obtain ⟨j, hj_cop, hj_notimg⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
        have hj_spec := (Finset.mem_filter.mp hj_cop).2
        have ha_notA0B : a ∉ A0 ∪ B := by
          intro hmem
          rcases Finset.mem_union.mp hmem with hA0 | hB
          · exact Finset.mem_compl.mp (hA0sub hA0) haR
          · exact haB hB
        let f' : Fin n → ↥K := fun i => if i = a then j else f i
        refine ⟨f', ?_, ?_⟩
        · intro u hu v hv huv
          have hu' : u = a ∨ u ∈ A0 ∪ B := by
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact Or.inr (Finset.mem_union_left B h1)
            · rcases Finset.mem_insert.mp h2 with rfl | hB
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_right A0 hB)
          have hv' : v = a ∨ v ∈ A0 ∪ B := by
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact Or.inr (Finset.mem_union_left B h1)
            · rcases Finset.mem_insert.mp h2 with rfl | hB
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_right A0 hB)
          rcases hu' with hu_eq | huAB <;> rcases hv' with hv_eq | hvAB
          · rw [hu_eq, hv_eq]
          · have hvne : v ≠ a := fun h => ha_notA0B (h ▸ hvAB)
            dsimp [f'] at huv
            rw [if_pos hu_eq, if_neg hvne] at huv
            exact absurd (Finset.mem_image.mpr ⟨v, hvAB, huv.symm⟩) hj_notimg
          · have hune : u ≠ a := fun h => ha_notA0B (h ▸ huAB)
            dsimp [f'] at huv
            rw [if_neg hune, if_pos hv_eq] at huv
            exact absurd (Finset.mem_image.mpr ⟨u, huAB, huv⟩) hj_notimg
          · have hune : u ≠ a := fun h => ha_notA0B (h ▸ huAB)
            have hvne : v ≠ a := fun h => ha_notA0B (h ▸ hvAB)
            dsimp [f'] at huv
            rw [if_neg hune, if_neg hvne] at huv
            exact hfinj huAB hvAB huv
        · intro i hi
          by_cases hia : i = a
          · subst hia
            dsimp [f', X]
            rw [if_pos rfl, dif_pos haR]
            exact ⟨hj_spec.1.symm, hj_spec.2.symm⟩
          · have hiAB : i ∈ A0 ∪ B := by
              rcases Finset.mem_union.mp hi with h1 | h2
              · exact Finset.mem_union_left B h1
              · rcases Finset.mem_insert.mp h2 with rfl | hB
                · exact absurd rfl hia
                · exact Finset.mem_union_right A0 hB
            dsimp [f']
            rw [if_neg hia]
            exact hfprop i hiAB
    obtain ⟨f, hfinj, hfprop⟩ := hbuild B0 hBsub hcard_sum
    rw [hunion] at hfinj hfprop
    exact ⟨f, hfinj, hfprop⟩

end OMA.Proof_efx_H2

theorem OMA.solution :
    OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1.H2 :=
  OMA.Proof_efx_H2.prove_H2
