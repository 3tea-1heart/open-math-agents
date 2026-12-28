import OMAReductions.R_Erdos128_erdos_128_R8

-- Step Erdos128.erdos_128.R8.H3: hypothesis H3 of reduction Erdos128.erdos_128.R8
-- Credit: @prodypanda, @bigdegenenergy, @damred, @iskamag, @ashnewmanjones
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R1.H1.R3.lean

namespace Erdos128R8H3

open Finset SimpleGraph
open scoped Classical

private lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

private lemma round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L : ℚ) (hL : 0 ≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2 * L) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤ L := by
  have hh : (2 : ℕ) * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hh
  have hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v := by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw [hk0]; rfl, ?_⟩
    have eq := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
    simp only [Finset.sum_empty] at eq
    have he : (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by omega
    rw [he]
    exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S, hSk, ?_⟩
    have eq : (2 : ℚ) * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) =
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) := by
      exact_mod_cast two_mul_induce_edgeSet_ncard G S
    linarith [hSQ, hy_edge, hedge]

end Erdos128R8H3

open Finset SimpleGraph Erdos128R8H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8.H3 := by
  dsimp only [OMA.R_Erdos128_erdos_128_R8.H3]
  intro n N G _ J _ hJ hN T hT hE
  by_cases hn2 : n < 2
  · refine ⟨∅, by simp only [Finset.card_empty]; omega, ?_⟩
    have he := Erdos128R8H3.two_mul_induce_edgeSet_ncard G (∅ : Finset (Fin n))
    simp only [Finset.sum_empty] at he
    omega
  · have hn : 2 ≤ n := by omega
    have hnsq : 4 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn hn
    have hN800 : 800 ≤ N := by omega
    have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    let TL : Finset (Fin n × Fin N) := Finset.univ.filter (fun p => Sum.inl p ∈ T)
    let TR : Finset (Fin n ⊕ Fin n) := Finset.univ.filter (fun q => Sum.inr q ∈ T)
    let w : Fin n → ℕ := fun u => (Finset.univ.filter (fun i : Fin N => Sum.inl (u, i) ∈ T)).card
    have hw_le : ∀ u : Fin n, w u ≤ N := by
      intro u
      dsimp only [w]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hT_sub : T ⊆ TL.image Sum.inl ∪ TR.image Sum.inr := by
      intro z hz
      cases z with
      | inl p =>
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hz⟩, rfl⟩)
      | inr q =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hz⟩, rfl⟩)
    have hTR_le : TR.card ≤ 2 * n := by
      have h1 : TR.card ≤ (Finset.univ : Finset (Fin n ⊕ Fin n)).card := by
        dsimp only [TR]
        exact Finset.card_filter_le _ _
      have h2 : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = n + n := by
        simp [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    have hTL_eq : TL.card = ∑ u : Fin n, w u := by
      dsimp only [TL]
      rw [Finset.card_filter]
      change (∑ p : Fin n × Fin N, if Sum.inl p ∈ T then 1 else 0) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [w]
      rw [Finset.card_filter]
    have hT_card_le : T.card ≤ (∑ u : Fin n, w u) + 2 * n := by
      have h1 : T.card ≤
          (TL.image (Sum.inl : (Fin n × Fin N) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n)) ∪
           TR.image (Sum.inr : (Fin n ⊕ Fin n) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card :=
        Finset.card_le_card hT_sub
      have h2 :
          (TL.image (Sum.inl : (Fin n × Fin N) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n)) ∪
           TR.image (Sum.inr : (Fin n ⊕ Fin n) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card ≤
          (TL.image (Sum.inl : (Fin n × Fin N) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card +
          (TR.image (Sum.inr : (Fin n ⊕ Fin n) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card :=
        Finset.card_union_le _ _
      have h3 :
          (TL.image (Sum.inl : (Fin n × Fin N) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card ≤
          TL.card := Finset.card_image_le
      have h4 :
          (TR.image (Sum.inr : (Fin n ⊕ Fin n) → (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n))).card ≤
          TR.card := Finset.card_image_le
      omega
    have hsum_w : N * n ≤ 2 * (∑ u : Fin n, w u) + 2 * n := by
      have hmul : (N + 2) * n = N * n + 2 * n := add_mul N 2 n
      omega
    have hEdge_w :
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0) ≤
          2 * (J.induce (T : Set _)).edgeSet.ncard := by
      have hJ_edges := Erdos128R8H3.two_mul_induce_edgeSet_ncard J T
      have hTL_img_sub : TL.image Sum.inl ⊆ T := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        dsimp only [TL] at hp
        exact (Finset.mem_filter.mp hp).2
      have hstep1 :
          (∑ x ∈ TL.image Sum.inl, ((TL.image Sum.inl).filter (J.Adj x)).card) ≤
            ∑ x ∈ T, (T.filter (J.Adj x)).card := by
        calc
          (∑ x ∈ TL.image Sum.inl, ((TL.image Sum.inl).filter (J.Adj x)).card)
              ≤ ∑ x ∈ TL.image Sum.inl, (T.filter (J.Adj x)).card := by
                apply Finset.sum_le_sum
                intro x _
                exact Finset.card_le_card (Finset.filter_subset_filter _ hTL_img_sub)
          _ ≤ ∑ x ∈ T, (T.filter (J.Adj x)).card :=
                Finset.sum_le_sum_of_subset_of_nonneg hTL_img_sub (fun _ _ _ => Nat.zero_le _)
      have hstep2 :
          (∑ x ∈ TL.image Sum.inl, ((TL.image Sum.inl).filter (J.Adj x)).card) =
            ∑ p ∈ TL, ∑ q ∈ TL, if J.Adj (Sum.inl p) (Sum.inl q) then 1 else 0 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      have hstep3 :
          (∑ p ∈ TL, ∑ q ∈ TL, if G.Adj p.1 q.1 then 1 else 0) ≤
            ∑ p ∈ TL, ∑ q ∈ TL, if J.Adj (Sum.inl p) (Sum.inl q) then 1 else 0 := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro q _
        by_cases hG : G.Adj p.1 q.1
        · have hJp : J.Adj (Sum.inl p) (Sum.inl q) := by
            rcases p with ⟨u, i⟩
            rcases q with ⟨v, j⟩
            exact hJ u v i j hG
          simp [hG, hJp]
        · simp [hG]
      have hstep4 :
          (∑ p ∈ TL, ∑ q ∈ TL, if G.Adj p.1 q.1 then 1 else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0 := by
        have hinner : ∀ p : Fin n × Fin N,
            (∑ q ∈ TL, if G.Adj p.1 q.1 then 1 else 0) =
              ∑ v : Fin n, if G.Adj p.1 v then w v else 0 := by
          intro p
          dsimp only [TL]
          rw [Finset.sum_filter]
          change (∑ q : Fin n × Fin N,
              if Sum.inl q ∈ T then (if G.Adj p.1 q.1 then 1 else 0) else 0) = _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hG : G.Adj p.1 v
          · simp only [hG, ↓reduceIte]
            dsimp only [w]
            rw [Finset.card_filter]
          · simp [hG]
        simp_rw [hinner]
        dsimp only [TL]
        rw [Finset.sum_filter]
        change (∑ p : Fin n × Fin N,
            if Sum.inl p ∈ T then (∑ v : Fin n, if G.Adj p.1 v then w v else 0) else 0) = _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro u _
        have hpull :
            (∑ i : Fin N,
                if Sum.inl (u, i) ∈ T then (∑ v : Fin n, if G.Adj u v then w v else 0) else 0) =
              w u * (∑ v : Fin n, if G.Adj u v then w v else 0) := by
          have h1 :
              (∑ i : Fin N,
                  if Sum.inl (u, i) ∈ T then (∑ v : Fin n, if G.Adj u v then w v else 0) else 0) =
                ∑ i : Fin N,
                  (if Sum.inl (u, i) ∈ T then 1 else 0) *
                    (∑ v : Fin n, if G.Adj u v then w v else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> simp
          rw [h1, ← Finset.sum_mul]
          congr 1
          dsimp only [w]
          rw [Finset.card_filter]
        rw [hpull, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        split_ifs <;> simp
      rw [hJ_edges, ← hstep4]
      calc
        (∑ p ∈ TL, ∑ q ∈ TL, if G.Adj p.1 q.1 then 1 else 0)
            ≤ ∑ p ∈ TL, ∑ q ∈ TL, if J.Adj (Sum.inl p) (Sum.inl q) then 1 else 0 := hstep3
        _ = ∑ x ∈ TL.image Sum.inl, ((TL.image Sum.inl).filter (J.Adj x)).card := hstep2.symm
        _ ≤ ∑ x ∈ T, (T.filter (J.Adj x)).card := hstep1
    have hEdge_25 :
        25 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0) ≤ ((N + 2) * n) ^ 2 := by
      omega
    let α : ℚ := 2 / (N : ℚ)
    let p : Fin n → ℚ := fun u => (w u : ℚ) / (N : ℚ)
    let x : Fin n → ℚ := fun u => (1 - α) * p u + α
    have hα0 : 0 ≤ α := by dsimp [α]; positivity
    have hα1 : α ≤ 1 := by
      dsimp [α]
      rw [div_le_one hNpos]
      exact_mod_cast (show 2 ≤ N by omega)
    have hp_box : ∀ u : Fin n, 0 ≤ p u ∧ p u ≤ 1 := by
      intro u
      dsimp only [p]
      refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
      exact (div_le_one hNpos).mpr (by exact_mod_cast hw_le u)
    have hx_box : ∀ u : Fin n, 0 ≤ x u ∧ x u ≤ 1 := by
      intro u
      rcases hp_box u with ⟨hp0, hp1⟩
      dsimp [x]
      constructor <;> nlinarith
    have hsum_w_q : (N : ℚ) * (n : ℚ) ≤ 2 * (∑ u : Fin n, (w u : ℚ)) + 2 * (n : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℚ)).mpr hsum_w
    have hsum_p : (n : ℚ) / 2 - (n : ℚ) / (N : ℚ) ≤ ∑ u : Fin n, p u := by
      have hmul_rhs : (N : ℚ) * (∑ u : Fin n, p u) = ∑ u : Fin n, (w u : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [p]
        field_simp [hNpos.ne'] <;> ring
      have hmul_lhs :
          (N : ℚ) * ((n : ℚ) / 2 - (n : ℚ) / (N : ℚ)) = (N : ℚ) * (n : ℚ) / 2 - (n : ℚ) := by
        field_simp [hNpos.ne'] <;> ring
      have hmul : (N : ℚ) * ((n : ℚ) / 2 - (n : ℚ) / (N : ℚ)) ≤ (N : ℚ) * (∑ u : Fin n, p u) := by
        rw [hmul_lhs, hmul_rhs]
        linarith
      exact le_of_mul_le_mul_left hmul hNpos
    have hx_sum : (Fintype.card (Fin n) : ℚ) / 2 ≤ ∑ u : Fin n, x u := by
      rw [Fintype.card_fin]
      have hsum_x_eq : (∑ u : Fin n, x u) = (1 - α) * (∑ u : Fin n, p u) + α * (n : ℚ) := by
        dsimp only [x]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hlin :
          (1 - α) * ((n : ℚ) / 2 - (n : ℚ) / (N : ℚ)) + α * (n : ℚ) =
            (n : ℚ) / 2 + 2 * (n : ℚ) / (N : ℚ) ^ 2 := by
        dsimp only [α]
        field_simp [hNpos.ne'] <;> ring
      have hstep :
          (1 - α) * ((n : ℚ) / 2 - (n : ℚ) / (N : ℚ)) ≤ (1 - α) * (∑ u : Fin n, p u) :=
        mul_le_mul_of_nonneg_left hsum_p (by linarith)
      have hpos_rem : (0 : ℚ) ≤ 2 * (n : ℚ) / (N : ℚ) ^ 2 := by positivity
      linarith
    have hpt : ∀ u v : Fin n,
        (if G.Adj u v then x u * x v else 0) ≤
          (if G.Adj u v then p u * p v else 0) + 2 * α := by
      intro u v
      rcases hp_box u with ⟨hu0, hu1⟩
      rcases hp_box v with ⟨hv0, hv1⟩
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte]
        dsimp only [x]
        have hid :
            p u * p v + 2 * α - ((1 - α) * p u + α) * ((1 - α) * p v + α) =
              α * (1 - α) * ((1 - p u) + (1 - p v)) + α * (2 - α) * (p u * p v) + α ^ 2 := by
          ring
        have ht1 : 0 ≤ α * (1 - α) * ((1 - p u) + (1 - p v)) :=
          mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)
        have ht2 : 0 ≤ α * (2 - α) * (p u * p v) :=
          mul_nonneg (mul_nonneg hα0 (by linarith)) (mul_nonneg hu0 hv0)
        have ht3 : 0 ≤ α ^ 2 := sq_nonneg α
        linarith
      · simp only [h, ↓reduceIte]
        linarith
    have hQx_le :
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) ≤
          (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) +
            2 * α * (n : ℚ) ^ 2 := by
      calc
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0)
            ≤ ∑ u : Fin n, ∑ v : Fin n, ((if G.Adj u v then p u * p v else 0) + 2 * α) := by
              apply Finset.sum_le_sum; intro u _
              apply Finset.sum_le_sum; intro v _
              exact hpt u v
        _ = (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) +
              ∑ _u : Fin n, ∑ _v : Fin n, (2 * α) := by
              simp_rw [Finset.sum_add_distrib]
        _ = (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) +
              2 * α * (n : ℚ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hQp_eq :
        (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) =
          ((∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0 : ℕ) : ℚ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte, Nat.cast_mul]
        dsimp only [p]
        field_simp [hNpos.ne'] <;> ring
      · simp [h]
    have hEdge_25_q :
        25 * ((∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0 : ℕ) : ℚ) ≤
          (((N : ℚ) + 2) * (n : ℚ)) ^ 2 := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℚ)).mpr hEdge_25
    have hQx_bound :
        25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) <
          ((n : ℚ) ^ 2 + 1) * (N : ℚ) ^ 2 := by
      have h1 :
          25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) ≤
            25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) +
              25 * (N : ℚ) ^ 2 * (2 * α * (n : ℚ) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hQx_le (show (0 : ℚ) ≤ 25 * (N : ℚ) ^ 2 by positivity)
        rw [mul_add] at hmul
        exact hmul
      have h2 : 25 * (N : ℚ) ^ 2 * (2 * α * (n : ℚ) ^ 2) = 100 * (N : ℚ) * (n : ℚ) ^ 2 := by
        dsimp only [α]
        field_simp [hNpos.ne'] <;> ring
      have h3 :
          25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0) ≤
            (((N : ℚ) + 2) * (n : ℚ)) ^ 2 := by
        calc
          25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0)
              = 25 * ((N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then p u * p v else 0)) := by
                ring
          _ = 25 * ((∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then w u * w v else 0 : ℕ) : ℚ) := by
                rw [hQp_eq]
          _ ≤ (((N : ℚ) + 2) * (n : ℚ)) ^ 2 := hEdge_25_q
      have hN200 : 200 * (n : ℚ) ^ 2 ≤ (N : ℚ) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℚ)).mpr hN
      have hN800_q : (800 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN800
      have hstrict :
          (((N : ℚ) + 2) * (n : ℚ)) ^ 2 + 100 * (N : ℚ) * (n : ℚ) ^ 2 <
            ((n : ℚ) ^ 2 + 1) * (N : ℚ) ^ 2 := by
        have hexp :
            (((N : ℚ) + 2) * (n : ℚ)) ^ 2 + 100 * (N : ℚ) * (n : ℚ) ^ 2 =
              (N : ℚ) ^ 2 * (n : ℚ) ^ 2 + 104 * (N : ℚ) * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 2 := by
          ring
        have hrhs :
            ((n : ℚ) ^ 2 + 1) * (N : ℚ) ^ 2 = (N : ℚ) ^ 2 * (n : ℚ) ^ 2 + (N : ℚ) ^ 2 := by
          ring
        have hnsq_pos : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
        have h4 : 4 * (n : ℚ) ^ 2 < (N : ℚ) * (n : ℚ) ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) hnsq_pos
        have hgap2 : 200 * (N : ℚ) * (n : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hN200 hNpos.le
          linarith [show (N : ℚ) * (200 * (n : ℚ) ^ 2) = 200 * (N : ℚ) * (n : ℚ) ^ 2 by ring,
            show (N : ℚ) * (N : ℚ) = (N : ℚ) ^ 2 by ring]
        have hNnsq_pos : (0 : ℚ) < (N : ℚ) * (n : ℚ) ^ 2 := mul_pos hNpos hnsq_pos
        linarith
      linarith
    have hQx_lt :
        25 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) < (n : ℚ) ^ 2 + 1 := by
      have hmul_lt :
          (25 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0)) * (N : ℚ) ^ 2 <
            ((n : ℚ) ^ 2 + 1) * (N : ℚ) ^ 2 := by
        linarith [show (25 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0)) * (N : ℚ) ^ 2 =
            25 * (N : ℚ) ^ 2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) by ring]
      exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
    let L : ℚ := (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) / 2
    have hL : 0 ≤ L := by
      dsimp only [L]
      refine div_nonneg ?_ (by norm_num)
      apply Finset.sum_nonneg; intro u _
      apply Finset.sum_nonneg; intro v _
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (hx_box u).1 (hx_box v).1
      · simp [h]
    obtain ⟨S, hScard, hSedge⟩ := Erdos128R8H3.round_to G x L hL hx_box hx_sum (by dsimp only [L]; linarith)
    rw [Fintype.card_fin] at hScard
    refine ⟨S, hScard, ?_⟩
    have h50_q : (50 : ℚ) * ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℚ) < (n : ℚ) ^ 2 + 1 := by
      dsimp only [L] at hSedge
      linarith
    have h50_nat : 50 * (G.induce (S : Set (Fin n))).edgeSet.ncard < n ^ 2 + 1 := by
      exact (Nat.cast_lt (α := ℚ)).mp (by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h50_q)
    omega
