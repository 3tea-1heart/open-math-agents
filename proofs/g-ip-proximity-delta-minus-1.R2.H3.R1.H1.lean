import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H3_R1

-- Step g-ip-proximity-delta-minus-1.R2.H3.R1.H1: hypothesis H1 of reduction g-ip-proximity-delta-minus-1.R2.H3.R1
-- Credit: @ordinarybob

namespace GIPProxH3H1

open Finset OMA.S_g_ip_proximity_delta_minus_1
open scoped BigOperators

private lemma prefix_bound {L₁ L₂ : ℕ} (w₁ : Fin L₁ → ℕ) (w₂ : Fin L₂ → ℕ)
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j)
    (hlt : ∑ j, w₂ j < ∑ i, w₁ i)
    (hdisj : ∀ (U : Finset (Fin L₁)) (V : Finset (Fin L₂)),
      U.Nonempty → ∑ i ∈ U, w₁ i ≠ ∑ j ∈ V, w₂ j) :
    L₁ * (L₂ + 1) ≤ ∑ i, w₁ i := by
  classical
  set W := ∑ i, w₁ i with hW_def
  have hW_pos : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero W := ⟨Nat.ne_of_gt hW_pos⟩
  let A : Fin L₁ → ℕ := fun i => ∑ t ∈ univ.filter (fun t : Fin L₁ => t < i), w₁ t
  let B : Fin (L₂ + 1) → ℕ := fun j => ∑ s ∈ univ.filter (fun s : Fin L₂ => s.1 < j.1), w₂ s
  have hA_lt : ∀ i : Fin L₁, A i < W := by
    intro i
    have hsub : univ.filter (fun t : Fin L₁ => t < i) ⊆ univ.erase i := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact mem_erase.mpr ⟨ne_of_lt ht, mem_univ t⟩
    have h1 : A i ≤ ∑ t ∈ univ.erase i, w₁ t :=
      Finset.sum_le_sum_of_subset hsub
    have h2 : ∑ t ∈ univ.erase i, w₁ t + w₁ i = W :=
      Finset.sum_erase_add univ w₁ (mem_univ i)
    have h3 := hw₁ i
    omega
  have hB_lt : ∀ j : Fin (L₂ + 1), B j < W := by
    intro j
    have h1 : B j ≤ ∑ s, w₂ s := Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
  let f : Fin L₁ × Fin (L₂ + 1) → ZMod W := fun p => ((A p.1 : ℤ) - (B p.2 : ℤ) : ℤ)
  have hf_inj : Function.Injective f := by
    suffices hle : ∀ (i₁ i₂ : Fin L₁) (j₁ j₂ : Fin (L₂ + 1)),
        i₂ ≤ i₁ → f (i₁, j₁) = f (i₂, j₂) → i₁ = i₂ ∧ j₁ = j₂ by
      intro p₁ p₂ hp
      rcases le_total p₂.1 p₁.1 with h | h
      · obtain ⟨hi, hj⟩ := hle p₁.1 p₂.1 p₁.2 p₂.2 h hp
        exact Prod.ext hi hj
      · obtain ⟨hi, hj⟩ := hle p₂.1 p₁.1 p₂.2 p₁.2 h hp.symm
        exact Prod.ext hi.symm hj.symm
    intro i₁ i₂ j₁ j₂ hi hEq
    have hdvd : (W : ℤ) ∣ ((A i₁ : ℤ) - (A i₂ : ℤ)) - ((B j₁ : ℤ) - (B j₂ : ℤ)) := by
      have h0 : (((A i₁ : ℤ) - (B j₁ : ℤ) : ℤ) : ZMod W) =
          (((A i₂ : ℤ) - (B j₂ : ℤ) : ℤ) : ZMod W) := hEq
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h0
      have hring : ((A i₂ : ℤ) - (B j₂ : ℤ)) - ((A i₁ : ℤ) - (B j₁ : ℤ)) =
          -(((A i₁ : ℤ) - (A i₂ : ℤ)) - ((B j₁ : ℤ) - (B j₂ : ℤ))) := by ring
      rw [hring] at h0
      exact dvd_neg.mp h0
    let U : Finset (Fin L₁) := univ.filter (fun t : Fin L₁ => i₂ ≤ t ∧ t < i₁)
    have hU_sum : A i₁ = A i₂ + ∑ t ∈ U, w₁ t := by
      have hsub : univ.filter (fun t : Fin L₁ => t < i₂) ⊆
          univ.filter (fun t : Fin L₁ => t < i₁) := by
        intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht ⊢
        exact lt_of_lt_of_le ht hi
      have hsdiff : univ.filter (fun t : Fin L₁ => t < i₁) \
          univ.filter (fun t : Fin L₁ => t < i₂) = U := by
        ext t
        simp only [U, mem_sdiff, mem_filter, mem_univ, true_and, not_lt]
        tauto
      rw [← hsdiff, add_comm]
      exact (Finset.sum_sdiff hsub).symm
    have hU_lt : ∑ t ∈ U, w₁ t < W := by
      have := hA_lt i₁
      omega
    rcases le_or_gt j₂ j₁ with hj | hj
    · let V : Finset (Fin L₂) := univ.filter (fun s : Fin L₂ => j₂.1 ≤ s.1 ∧ s.1 < j₁.1)
      have hV_sum : B j₁ = B j₂ + ∑ s ∈ V, w₂ s := by
        have hsub : univ.filter (fun s : Fin L₂ => s.1 < j₂.1) ⊆
            univ.filter (fun s : Fin L₂ => s.1 < j₁.1) := by
          intro s hs
          simp only [mem_filter, mem_univ, true_and] at hs ⊢
          exact lt_of_lt_of_le hs hj
        have hsdiff : univ.filter (fun s : Fin L₂ => s.1 < j₁.1) \
            univ.filter (fun s : Fin L₂ => s.1 < j₂.1) = V := by
          ext s
          simp only [V, mem_sdiff, mem_filter, mem_univ, true_and, not_lt]
          tauto
        rw [← hsdiff, add_comm]
        exact (Finset.sum_sdiff hsub).symm
      have hV_lt : ∑ s ∈ V, w₂ s < W := by
        have := hB_lt j₁
        omega
      have hdvd' : (W : ℤ) ∣ (∑ t ∈ U, w₁ t : ℕ) - (∑ s ∈ V, w₂ s : ℕ) := by
        have h1 : (A i₁ : ℤ) - (A i₂ : ℤ) = (∑ t ∈ U, w₁ t : ℕ) := by omega
        have h2 : (B j₁ : ℤ) - (B j₂ : ℤ) = (∑ s ∈ V, w₂ s : ℕ) := by omega
        rw [h1, h2] at hdvd
        exact hdvd
      have heq_sum : ∑ t ∈ U, w₁ t = ∑ s ∈ V, w₂ s := by
        have hz : ((∑ t ∈ U, w₁ t : ℕ) : ℤ) - ((∑ s ∈ V, w₂ s : ℕ) : ℤ) = 0 :=
          Int.eq_zero_of_abs_lt_dvd hdvd' (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
      have hU_empty : U = ∅ := by
        by_contra hne
        exact hdisj U V (Finset.nonempty_iff_ne_empty.mpr hne) heq_sum
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hlt_i : i₂ < i₁ := lt_of_le_of_ne hi (Ne.symm hne)
        have hmem : i₂ ∈ U := by
          simp only [U, mem_filter, mem_univ, true_and]
          exact ⟨le_rfl, hlt_i⟩
        rw [hU_empty] at hmem
        exact notMem_empty _ hmem
      have hV_empty : V = ∅ := by
        by_contra hne
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < ∑ x ∈ V, w₂ x :=
          lt_of_lt_of_le (hw₂ s) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)
        rw [hU_empty, sum_empty] at heq_sum
        omega
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        have hlt_j : j₂.1 < j₁.1 := lt_of_le_of_ne hj (fun h => hne (Fin.ext h).symm)
        have hmem : (⟨j₂.1, by omega⟩ : Fin L₂) ∈ V := by
          simp only [V, mem_filter, mem_univ, true_and]
          exact ⟨le_rfl, hlt_j⟩
        rw [hV_empty] at hmem
        exact notMem_empty _ hmem
      exact ⟨hi_eq, hj_eq⟩
    · exfalso
      let V : Finset (Fin L₂) := univ.filter (fun s : Fin L₂ => j₁.1 ≤ s.1 ∧ s.1 < j₂.1)
      have hV_sum : B j₂ = B j₁ + ∑ s ∈ V, w₂ s := by
        have hsub : univ.filter (fun s : Fin L₂ => s.1 < j₁.1) ⊆
            univ.filter (fun s : Fin L₂ => s.1 < j₂.1) := by
          intro s hs
          simp only [mem_filter, mem_univ, true_and] at hs ⊢
          exact lt_trans hs hj
        have hsdiff : univ.filter (fun s : Fin L₂ => s.1 < j₂.1) \
            univ.filter (fun s : Fin L₂ => s.1 < j₁.1) = V := by
          ext s
          simp only [V, mem_sdiff, mem_filter, mem_univ, true_and, not_lt]
          tauto
        rw [← hsdiff, add_comm]
        exact (Finset.sum_sdiff hsub).symm
      have hV_ne : V.Nonempty := by
        refine ⟨⟨j₁.1, by omega⟩, ?_⟩
        simp only [V, mem_filter, mem_univ, true_and]
        exact ⟨le_rfl, hj⟩
      have hV_pos : 0 < ∑ s ∈ V, w₂ s := by
        obtain ⟨s, hs⟩ := hV_ne
        exact lt_of_lt_of_le (hw₂ s) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)
      have hV_lt : ∑ s ∈ V, w₂ s < W := by
        have := hB_lt j₂
        omega
      have hdvd' : (W : ℤ) ∣ ((∑ t ∈ U, w₁ t : ℕ) : ℤ) + ((∑ s ∈ V, w₂ s : ℕ) : ℤ) := by
        have h1 : (A i₁ : ℤ) - (A i₂ : ℤ) = (∑ t ∈ U, w₁ t : ℕ) := by omega
        have h2 : (B j₁ : ℤ) - (B j₂ : ℤ) = -((∑ s ∈ V, w₂ s : ℕ) : ℤ) := by omega
        rw [h1, h2] at hdvd
        simpa [sub_neg_eq_add] using hdvd
      obtain ⟨k, hk⟩ := hdvd'
      have hW_z : (0 : ℤ) < (W : ℤ) := by omega
      have hsum_pos : (0 : ℤ) < ((∑ t ∈ U, w₁ t : ℕ) : ℤ) + ((∑ s ∈ V, w₂ s : ℕ) : ℤ) := by omega
      have hsum_lt : ((∑ t ∈ U, w₁ t : ℕ) : ℤ) + ((∑ s ∈ V, w₂ s : ℕ) : ℤ) < 2 * (W : ℤ) := by omega
      have hk1 : k = 1 := by nlinarith
      have hsumW : ∑ t ∈ U, w₁ t + ∑ s ∈ V, w₂ s = W := by
        have : ((∑ t ∈ U, w₁ t : ℕ) : ℤ) + ((∑ s ∈ V, w₂ s : ℕ) : ℤ) = (W : ℤ) := by
          rw [hk, hk1, mul_one]
        omega
      have hcompl : ∑ t ∈ univ \ U, w₁ t = ∑ s ∈ V, w₂ s := by
        have hadd : ∑ t ∈ univ \ U, w₁ t + ∑ t ∈ U, w₁ t = W :=
          Finset.sum_sdiff (subset_univ U)
        omega
      have hcompl_ne : (univ \ U).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, sum_empty] at hcompl
        omega
      exact hdisj (univ \ U) V hcompl_ne hcompl
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hcard

private lemma replicate_count_list {α : Type*} [DecidableEq α]
    (xs : List α) (f : α → ℕ) (hnd : xs.Nodup) (a : α) :
    (xs.flatMap fun x => List.replicate (f x) x).count a = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.mem_cons]
    rw [ih hnd.2]
    by_cases hax : a = x
    · subst hax
      simp [hnd.1]
    · simp [hax, Ne.symm hax]

private lemma sum_list_wt {α : Type*} (L : List α) (wt : α → ℕ) :
    (∑ t : Fin L.length, wt L[t]) = (L.map wt).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i hi _ => by simp)

private lemma sum_flatMap_replicate_list {α : Type*} (xs : List α) (cnt : α → ℕ) (wt : α → ℕ) :
    ((xs.flatMap fun j => List.replicate (cnt j) j).map wt).sum =
      (xs.map fun j => cnt j * wt j).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons, ih]

private lemma sum_flatMap_replicate {α : Type*} [DecidableEq α]
    (S : Finset α) (cnt : α → ℕ) (wt : α → ℕ) :
    ((S.toList.flatMap fun j => List.replicate (cnt j) j).map wt).sum =
      ∑ j ∈ S, cnt j * wt j := by
  rw [sum_flatMap_replicate_list, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma flatMap_replicate_len {α : Type*} [DecidableEq α]
    (S : Finset α) (cnt : α → ℕ) :
    (S.toList.flatMap fun j => List.replicate (cnt j) j).length = ∑ j ∈ S, cnt j := by
  have h := sum_flatMap_replicate S cnt (fun _ => 1)
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using h

private lemma filter_get_card_le_count {α : Type*} [DecidableEq α]
    (L : List α) (U : Finset (Fin L.length)) (a : α) :
    (U.filter fun t => L[t] = a).card ≤ L.count a := by
  have hsub : U.filter (fun t => L[t] = a) ⊆ univ.filter (fun t : Fin L.length => L[t] = a) :=
    fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.2
  refine (Finset.card_le_card hsub).trans_eq ?_
  have h1 : (univ.filter fun t : Fin L.length => L[t] = a).card =
      ∑ t : Fin L.length, if L[t] = a then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1]
  have h2 : (∑ t : Fin L.length, if L[t] = a then 1 else 0) =
      (L.map fun x => if x = a then 1 else 0).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (fun i hi _ => by simp)
  rw [h2]
  clear h1 h2 hsub U
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst h; simp [add_comm]
    · simp [h]

private lemma sum_fiber_list {s : ℕ} (L : List (Fin s)) (U : Finset (Fin L.length))
    (wt : Fin s → ℤ) :
    ∑ t ∈ U, wt L[t] = ∑ j : Fin s, ((U.filter fun t => L[t] = j).card : ℤ) * wt j := by
  have h := Finset.sum_fiberwise_of_maps_to (s := U) (t := (univ : Finset (Fin s)))
    (g := fun t : Fin L.length => L[t]) (f := fun t : Fin L.length => wt L[t])
    (fun _ _ => mem_univ _)
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ t ∈ U.filter (fun t => L[t] = j), wt L[t] = wt j := by
    intro t ht
    rw [(mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]

private lemma token_bounds {s : ℕ} (b' : Fin s → ℤ) (a : Fin s → ℕ) (v : Fin s → ℝ)
    (j₀ : Fin s) (q m r₀ T SN_int M : ℕ)
    (Pset Nset : Finset (Fin s))
    (hP_pos : ∀ j ∈ Pset, 0 < b' j)
    (hN_neg : ∀ j ∈ Nset, b' j < 0)
    (hj₀_N : j₀ ∈ Nset) (hj₀_notP : j₀ ∉ Pset)
    (hq_b' : b' j₀ = -(q : ℤ))
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < q)
    (hT_def : T = ∑ j ∈ Pset, (b' j).toNat * a j)
    (hSN_def : SN_int = ∑ j ∈ Nset.erase j₀, (-b' j).toNat * a j)
    (hT_eq_SN : T = SN_int + m * q + r₀)
    (ha_eq : ∀ j, j ≠ j₀ → v j = (a j : ℝ))
    (hceil_j₀ : (m + 1 : ℤ) ≤ ⌈v j₀⌉)
    (hle_M : ∀ j : Fin s, (b' j).natAbs ≤ M)
    (hb'_box : ∀ x : Fin s → ℤ, ∑ j, b' j * x j = 0 →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0) :
    let LP := ∑ j ∈ Pset, a j
    let K := (∑ j ∈ Nset.erase j₀, a j) + m
    LP * (K + 1) ≤ T ∧ (K + 1) * (LP + 1) ≤ T + q - r₀ ∧ T + q - r₀ ≤ (K + 1) * M := by
  classical
  dsimp only
  let P_idx : List (Fin s) := Pset.toList.flatMap fun j => List.replicate (a j) j
  let N_int_idx : List (Fin s) := (Nset.erase j₀).toList.flatMap fun j => List.replicate (a j) j
  let N_sub_idx : List (Fin s) := N_int_idx ++ List.replicate m j₀
  let N_box_idx : List (Fin s) := N_sub_idx ++ [j₀]
  have hLP_eq : P_idx.length = ∑ j ∈ Pset, a j := flatMap_replicate_len Pset a
  have hK_eq : N_sub_idx.length = (∑ j ∈ Nset.erase j₀, a j) + m := by
    simp only [N_sub_idx, List.length_append, List.length_replicate, N_int_idx]
    rw [flatMap_replicate_len]
  have hNbox_len : N_box_idx.length = N_sub_idx.length + 1 := by simp [N_box_idx]
  let wP : Fin P_idx.length → ℕ := fun t => (b' P_idx[t]).toNat
  let wN_sub : Fin N_sub_idx.length → ℕ := fun t => (-b' N_sub_idx[t]).toNat
  let wN_box : Fin N_box_idx.length → ℕ := fun t => (-b' N_box_idx[t]).toNat
  have hP_mem : ∀ j ∈ P_idx, j ∈ Pset := by
    intro j hj
    simp only [P_idx, List.mem_flatMap, List.mem_replicate] at hj
    obtain ⟨x, hx, _, rfl⟩ := hj
    exact Finset.mem_toList.mp hx
  have hNbox_mem : ∀ j ∈ N_box_idx, j ∈ Nset := by
    intro j hj
    simp only [N_box_idx, N_sub_idx, N_int_idx, List.mem_append, List.mem_flatMap,
      List.mem_replicate, List.mem_singleton] at hj
    rcases hj with (⟨x, hx, _, rfl⟩ | ⟨_, rfl⟩) | rfl
    · exact mem_of_mem_erase (Finset.mem_toList.mp hx)
    · exact hj₀_N
    · exact hj₀_N
  have hNsub_mem : ∀ j ∈ N_sub_idx, j ∈ Nset :=
    fun j hj => hNbox_mem j (List.mem_append_left _ hj)
  have hwP_pos : ∀ t : Fin P_idx.length, 0 < wP t := by
    intro t
    have hpos : 0 < b' P_idx[t] := hP_pos _ (hP_mem _ (List.getElem_mem t.2))
    dsimp only [wP]; omega
  have hwNsub_pos : ∀ t : Fin N_sub_idx.length, 0 < wN_sub t := by
    intro t
    have hneg : b' N_sub_idx[t] < 0 := hN_neg _ (hNsub_mem _ (List.getElem_mem t.2))
    dsimp only [wN_sub]; omega
  have hwNbox_pos : ∀ t : Fin N_box_idx.length, 0 < wN_box t := by
    intro t
    have hneg : b' N_box_idx[t] < 0 := hN_neg _ (hNbox_mem _ (List.getElem_mem t.2))
    dsimp only [wN_box]; omega
  have hsum_wP : ∑ t : Fin P_idx.length, wP t = T := by
    rw [sum_list_wt P_idx (fun j => (b' j).toNat), sum_flatMap_replicate, hT_def]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hq_toNat : (-b' j₀).toNat = q := by omega
  have hsum_wNsub : ∑ t : Fin N_sub_idx.length, wN_sub t = SN_int + m * q := by
    rw [sum_list_wt N_sub_idx (fun j => (-b' j).toNat)]
    simp only [N_sub_idx, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, hq_toNat]
    rw [sum_flatMap_replicate, hSN_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsum_wNbox : ∑ t : Fin N_box_idx.length, wN_box t = SN_int + m * q + q := by
    rw [sum_list_wt N_box_idx (fun j => (-b' j).toNat)]
    simp only [N_box_idx, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hq_toNat]
    rw [← sum_list_wt N_sub_idx (fun j => (-b' j).toNat), hsum_wNsub]
  have hP_count : ∀ j : Fin s, P_idx.count j ≤ a j := by
    intro j
    rw [replicate_count_list Pset.toList a (Finset.nodup_toList Pset)]
    split_ifs <;> omega
  have hNbox_count : ∀ j : Fin s, (N_box_idx.count j : ℤ) ≤ ⌈v j⌉ := by
    intro j
    simp only [N_box_idx, N_sub_idx, N_int_idx, List.count_append]
    rw [replicate_count_list (Nset.erase j₀).toList a (Finset.nodup_toList _)]
    by_cases hj : j = j₀
    · subst hj
      have hnot : j ∉ (Nset.erase j).toList := by simp
      have hc1 : List.count j (List.replicate m j) = m := by simp
      have hc2 : List.count j [j] = 1 := by simp
      rw [if_neg hnot, hc1, hc2, zero_add]
      push_cast
      exact hceil_j₀
    · have hc1 : List.count j (List.replicate m j₀) = 0 := by simp [List.count_replicate, Ne.symm hj]
      have hc2 : List.count j [j₀] = 0 := by simp [Ne.symm hj]
      rw [hc1, hc2, add_zero, add_zero, ha_eq j hj, Int.ceil_natCast]
      split_ifs <;> omega
  have hdisj_box : ∀ (U : Finset (Fin P_idx.length)) (V : Finset (Fin N_box_idx.length)),
      (U.Nonempty ∨ V.Nonempty) → ∑ t ∈ U, wP t ≠ ∑ t ∈ V, wN_box t := by
    intro U V hne heq
    let xP : Fin s → ℤ := fun j => ((U.filter fun t => P_idx[t] = j).card : ℤ)
    let xN : Fin s → ℤ := fun j => ((V.filter fun t => N_box_idx[t] = j).card : ℤ)
    let x : Fin s → ℤ := fun j => xP j + xN j
    have hxP_supp : ∀ j, j ∉ Pset → xP j = 0 := by
      intro j hj
      have hempty : U.filter (fun t => P_idx[t] = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ hEq
        exact hj (hEq ▸ hP_mem _ (List.getElem_mem t.2))
      dsimp only [xP]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hxN_supp : ∀ j, j ∉ Nset → xN j = 0 := by
      intro j hj
      have hempty : V.filter (fun t => N_box_idx[t] = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ hEq
        exact hj (hEq ▸ hNbox_mem _ (List.getElem_mem t.2))
      dsimp only [xN]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hxP_sum : ∑ j, b' j * xP j = (∑ t ∈ U, wP t : ℕ) := by
      have h1 := sum_fiber_list P_idx U b'
      have h2 : ∑ t ∈ U, b' P_idx[t] = (∑ t ∈ U, wP t : ℕ) := by
        push_cast
        refine Finset.sum_congr rfl fun t _ => ?_
        have hpos := hP_pos _ (hP_mem _ (List.getElem_mem t.2))
        exact (Int.toNat_of_nonneg hpos.le).symm
      rw [← h2, h1]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hxN_sum : ∑ j, b' j * xN j = -((∑ t ∈ V, wN_box t : ℕ) : ℤ) := by
      have h1 := sum_fiber_list N_box_idx V b'
      have h2 : ∑ t ∈ V, b' N_box_idx[t] = -((∑ t ∈ V, wN_box t : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hneg : b' N_box_idx[t] < 0 := hN_neg _ (hNbox_mem _ (List.getElem_mem t.2))
        have : ((-b' N_box_idx[t]).toNat : ℤ) = -b' N_box_idx[t] := Int.toNat_of_nonneg (by omega)
        dsimp only [wN_box]; omega
      rw [← h2, h1]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hxker : ∑ j, b' j * x j = 0 := by
      have : ∑ j, b' j * x j = (∑ j, b' j * xP j) + (∑ j, b' j * xN j) := by
        simp only [x, mul_add, Finset.sum_add_distrib]
      rw [this, hxP_sum, hxN_sum, heq]
      ring
    have hxbox : ∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉ := by
      intro j
      refine ⟨add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      by_cases hP : j ∈ Pset
      · have hnotN : j ∉ Nset := fun hN => by have := hP_pos j hP; have := hN_neg j hN; omega
        have hne_j : j ≠ j₀ := fun h => hj₀_notP (h ▸ hP)
        have hxj : x j = xP j := by dsimp only [x]; rw [hxN_supp j hnotN, add_zero]
        rw [hxj, ha_eq j hne_j, Int.ceil_natCast]
        have hc := (filter_get_card_le_count P_idx U j).trans (hP_count j)
        dsimp only [xP]
        exact_mod_cast hc
      · have hxj : x j = xN j := by dsimp only [x]; rw [hxP_supp j hP, zero_add]
        rw [hxj]
        have hc : (xN j : ℤ) ≤ (N_box_idx.count j : ℤ) := by
          dsimp only [xN]
          exact_mod_cast filter_get_card_le_count N_box_idx V j
        exact hc.trans (hNbox_count j)
    have hx0 := hb'_box x hxker hxbox
    rcases hne with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h0 : x P_idx[t] = 0 := congrFun hx0 P_idx[t]
      have hpos : 0 < xP P_idx[t] := by
        dsimp only [xP]
        have : t ∈ U.filter (fun u => P_idx[u] = P_idx[t]) := mem_filter.mpr ⟨ht, rfl⟩
        exact_mod_cast Finset.card_pos.mpr ⟨t, this⟩
      have hnn : 0 ≤ xN P_idx[t] := Nat.cast_nonneg _
      dsimp only [x] at h0; omega
    · have h0 : x N_box_idx[t] = 0 := congrFun hx0 N_box_idx[t]
      have hpos : 0 < xN N_box_idx[t] := by
        dsimp only [xN]
        have : t ∈ V.filter (fun u => N_box_idx[u] = N_box_idx[t]) := mem_filter.mpr ⟨ht, rfl⟩
        exact_mod_cast Finset.card_pos.mpr ⟨t, this⟩
      have hnn : 0 ≤ xP N_box_idx[t] := Nat.cast_nonneg _
      dsimp only [x] at h0; omega
  have hdisj_sub : ∀ (U : Finset (Fin P_idx.length)) (V : Finset (Fin N_sub_idx.length)),
      U.Nonempty → ∑ t ∈ U, wP t ≠ ∑ t ∈ V, wN_sub t := by
    intro U V hU heq
    let emb : Fin N_sub_idx.length ↪ Fin N_box_idx.length :=
      ⟨fun t => ⟨t.1, by rw [hNbox_len]; exact Nat.lt_succ_of_lt t.2⟩,
       fun a b h => Fin.ext (Fin.mk.inj h)⟩
    have hV_eq : ∑ t ∈ V.map emb, wN_box t = ∑ t ∈ V, wN_sub t := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [wN_box, wN_sub, emb]
      exact congrArg (fun x => (-b' x).toNat) (List.getElem_append_left t.2)
    exact hdisj_box U (V.map emb) (Or.inl hU) (heq.trans hV_eq.symm)
  have hbound2 : P_idx.length * (N_sub_idx.length + 1) ≤ T := by
    have hlt : ∑ t : Fin N_sub_idx.length, wN_sub t < ∑ t : Fin P_idx.length, wP t := by
      rw [hsum_wNsub, hsum_wP]; omega
    have h := prefix_bound wP wN_sub hwP_pos hwNsub_pos hlt hdisj_sub
    rwa [hsum_wP] at h
  have hbound1 : (N_sub_idx.length + 1) * (P_idx.length + 1) ≤ T + q - r₀ := by
    have hlt : ∑ t : Fin P_idx.length, wP t < ∑ t : Fin N_box_idx.length, wN_box t := by
      rw [hsum_wP, hsum_wNbox]; omega
    have hdisj2 : ∀ (V : Finset (Fin N_box_idx.length)) (U : Finset (Fin P_idx.length)),
        V.Nonempty → ∑ t ∈ V, wN_box t ≠ ∑ t ∈ U, wP t :=
      fun V U hV h => hdisj_box U V (Or.inr hV) h.symm
    have h := prefix_bound wN_box wP hwNbox_pos hwP_pos hlt hdisj2
    rw [hsum_wNbox] at h
    rw [hNbox_len] at h
    omega
  have hNbox_le_M : T + q - r₀ ≤ (N_sub_idx.length + 1) * M := by
    have h1 : ∑ t : Fin N_box_idx.length, wN_box t ≤ ∑ _t : Fin N_box_idx.length, M := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hneg : b' N_box_idx[t] < 0 := hN_neg _ (hNbox_mem _ (List.getElem_mem t.2))
      have h2 : wN_box t = (b' N_box_idx[t]).natAbs := by dsimp only [wN_box]; omega
      rw [h2]; exact hle_M _
    rw [hsum_wNbox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNbox_len, smul_eq_mul] at h1
    omega
  rw [← hLP_eq, ← hK_eq]
  exact ⟨hbound2, hbound1, hNbox_le_M⟩

private lemma nat_alg_bound {LP K q r₀ T M : ℕ}
    (_hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < q) (hq_le_M : q ≤ M)
    (hbound2 : LP * (K + 1) ≤ T)
    (hbound1 : (K + 1) * (LP + 1) ≤ T + q - r₀)
    (hNbox_le_M : T + q - r₀ ≤ (K + 1) * M) :
    M * LP * (q * K + r₀) ≤ q * T * (M - 1) := by
  have hLP_lt_M : LP + 1 ≤ M := by
    have h1 : LP * (K + 1) < (K + 1) * M := by omega
    have h2 : LP < M := by nlinarith
    omega
  set x : ℕ := T - LP * (K + 1)
  have hTx : T = LP * (K + 1) + x := by omega
  have hbound1' : (K + 1) * (LP + 1) ≤ LP * (K + 1) + x + (q - r₀) := by omega
  have hK_le : K + 1 ≤ x + (q - r₀) := by nlinarith
  have hT_le : T ≤ M * x + LP * (q - r₀) := by
    have h1 : LP * (K + 1) ≤ LP * (x + (q - r₀)) := Nat.mul_le_mul_left LP hK_le
    have h2 : (LP + 1) * x ≤ M * x := Nat.mul_le_mul_right x hLP_lt_M
    nlinarith
  have h1 : q * T ≤ q * M * x + M * LP * (q - r₀) := by
    have hq1 : q * T ≤ q * (M * x + LP * (q - r₀)) := Nat.mul_le_mul_left q hT_le
    have hq2 : q * (LP * (q - r₀)) ≤ M * (LP * (q - r₀)) := Nat.mul_le_mul_right _ hq_le_M
    nlinarith
  have hM1 : 1 ≤ M := by omega
  zify [hM1, hr₀_lt.le, hbound2] at h1 hTx ⊢
  have hsub : (q : ℤ) * (M : ℤ) * (x : ℤ) =
      (q : ℤ) * (M : ℤ) * (T : ℤ) - (q : ℤ) * (M : ℤ) * (LP : ℤ) * ((K : ℤ) + 1) := by
    linear_combination -(q : ℤ) * (M : ℤ) * hTx
  linarith

private lemma row1_nonneg_case {s g D : ℕ} (b c : Fin s → ℤ) (v : Fin s → ℝ)
    (hg : 0 < g) (hgD : g ≤ D)
    (hb : ∀ j, (g : ℤ) * |b j| ≤ D)
    (hcb : ∀ i j, |c i * b j - c j * b i| ≤ D)
    (hv0 : ∀ j, 0 ≤ v j)
    (hker : ∑ j, (b j : ℝ) * v j = 0)
    (hvert : ∀ d : Fin s → ℝ, ∑ j, (b j : ℝ) * d j = 0 →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0)
    (hbox : ∀ x : Fin s → ℤ, ∑ j, b j * x j = 0 →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0) :
    ∑ j, (c j : ℝ) * v j ≤ (D : ℝ) - g := by
  classical
  -- If all coordinates are integers, box-free forces v = 0.
  by_cases hall : ∀ j, ∃ a : ℤ, v j = a
  · let x : Fin s → ℤ := fun j => ⌊v j⌋
    have hxv : ∀ j, (x j : ℝ) = v j := by
      intro j
      obtain ⟨a, ha⟩ := hall j
      simp [x, ha]
    have hxker : ∑ j, b j * x j = 0 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      simpa [hxv] using hker
    have hxbox : ∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉ := by
      intro j
      refine ⟨Int.floor_nonneg.mpr (hv0 j), Int.floor_le_ceil (v j)⟩
    have hx0 : x = 0 := hbox x hxker hxbox
    have hvzero : ∀ j, v j = 0 := by
      intro j
      rw [← hxv j, hx0]; simp
    have hsum0 : ∑ j, (c j : ℝ) * v j = 0 := by simp [hvzero]
    rw [hsum0]
    have : (g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hgD
    linarith
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  -- Unique non-integer coordinate j₀ and b j₀ ≠ 0.
  have hbj₀_ne : b j₀ ≠ 0 := by
    intro h0
    let d : Fin s → ℝ := fun j => if j = j₀ then 1 else 0
    have hdker : ∑ j, (b j : ℝ) * d j = 0 := by
      simp [d, h0]
    have hdint : ∀ j, (∃ a : ℤ, v j = a) → d j = 0 := by
      intro j ⟨a, ha⟩
      have hne : j ≠ j₀ := fun h => hj₀ a (h ▸ ha)
      simp [d, hne]
    have hd0 := hvert d hdker hdint
    have : d j₀ = 0 := congrFun hd0 j₀
    simp [d] at this
  have huniq : ∀ j, j ≠ j₀ → ∃ a : ℤ, v j = a := by
    intro j₁ hne
    by_contra hni
    let d : Fin s → ℝ := fun j =>
      if j = j₀ then (b j₁ : ℝ) else if j = j₁ then -(b j₀ : ℝ) else 0
    have hdker : ∑ j, (b j : ℝ) * d j = 0 := by
      have h1 : ∀ j, (b j : ℝ) * d j =
          (if j = j₀ then (b j₀ : ℝ) * (b j₁ : ℝ) else 0) +
          (if j = j₁ then -(b j₁ : ℝ) * (b j₀ : ℝ) else 0) := by
        intro j
        by_cases h1 : j = j₀
        · subst h1; simp [d, hne.symm]
        · by_cases h2 : j = j₁
          · subst h2; simp [d, hne]
          · simp [d, h1, h2]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      ring
    have hdint : ∀ j, (∃ a : ℤ, v j = a) → d j = 0 := by
      intro j ⟨a, ha⟩
      have h1 : j ≠ j₀ := fun h => hj₀ a (h ▸ ha)
      have h2 : j ≠ j₁ := fun h => hni ⟨a, h ▸ ha⟩
      simp [d, h1, h2]
    have hd0 := hvert d hdker hdint
    have hdj₁ : d j₁ = 0 := congrFun hd0 j₁
    dsimp only [d] at hdj₁
    rw [if_neg hne, if_pos rfl] at hdj₁
    have hb0r : (b j₀ : ℝ) = 0 := neg_eq_zero.mp hdj₁
    exact hbj₀_ne (by exact_mod_cast hb0r)
  -- Flip row sign if needed so b' j₀ < 0.
  let sgn : ℤ := if b j₀ < 0 then 1 else -1
  have hsgn_abs : |sgn| = 1 := by by_cases h : b j₀ < 0 <;> simp [sgn, h]
  have hsgn_sq : (sgn : ℝ) * (sgn : ℝ) = 1 := by by_cases h : b j₀ < 0 <;> simp [sgn, h]
  let b' : Fin s → ℤ := fun j => sgn * b j
  have hb'_neg : b' j₀ < 0 := by
    by_cases h : b j₀ < 0
    · simp [b', sgn, h]
    · have hpos : 0 < b j₀ := lt_of_le_of_ne (not_lt.mp h) hbj₀_ne.symm
      simp [b', sgn, h, hpos]
  have hb'_bound : ∀ j, (g : ℤ) * |b' j| ≤ D := by
    intro j
    have : |b' j| = |b j| := by simp [b', abs_mul, hsgn_abs]
    rw [this]; exact hb j
  have hcb'_bound : ∀ i j, |c i * b' j - c j * b' i| ≤ D := by
    intro i j
    have : c i * b' j - c j * b' i = sgn * (c i * b j - c j * b i) := by simp [b']; ring
    rw [this, abs_mul, hsgn_abs, one_mul]
    exact hcb i j
  have hb'_ker : ∑ j, (b' j : ℝ) * v j = 0 := by
    have : ∑ j, (b' j : ℝ) * v j = (sgn : ℝ) * ∑ j, (b j : ℝ) * v j := by
      simp [b', Finset.mul_sum, mul_assoc]
    rw [this, hker, mul_zero]
  have hb'_box : ∀ x : Fin s → ℤ, ∑ j, b' j * x j = 0 →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0 := by
    intro x hx hxb
    apply hbox x _ hxb
    have hmul : sgn * ∑ j, b j * x j = 0 := by
      simpa [b', Finset.mul_sum, mul_assoc] using hx
    have hsgn_ne : sgn ≠ 0 := by by_cases h : b j₀ < 0 <;> simp [sgn, h]
    exact (mul_eq_zero.mp hmul).resolve_left hsgn_ne
  -- Integer coordinates a j for j ≠ j₀.
  let a : Fin s → ℕ := fun j => if j = j₀ then 0 else (⌊v j⌋).toNat
  have ha_eq : ∀ j, j ≠ j₀ → v j = (a j : ℝ) := by
    intro j hne
    obtain ⟨z, hz⟩ := huniq j hne
    have hz0 : 0 ≤ z := by
      have := hv0 j; rw [hz] at this; exact_mod_cast this
    simp only [a, if_neg hne, hz, Int.floor_intCast]
    exact_mod_cast (Int.toNat_of_nonneg hz0).symm
  -- Any j ≠ j₀ with b' j = 0 must have a j = 0.
  have ha_zero_of_b0 : ∀ j, j ≠ j₀ → b' j = 0 → a j = 0 := by
    intro j hne hb0
    by_contra ha_ne
    have ha_pos : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr ha_ne
    let x : Fin s → ℤ := fun k => if k = j then 1 else 0
    have hxker : ∑ k, b' k * x k = 0 := by simp [x, hb0]
    have hxbox : ∀ k, 0 ≤ x k ∧ x k ≤ ⌈v k⌉ := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        refine ⟨by simp [x], ?_⟩
        simp only [x, if_pos rfl]
        rw [ha_eq k hne, Int.ceil_natCast]
        omega
      · simp only [x, if_neg hkj]
        exact ⟨le_rfl, Int.ceil_nonneg (hv0 k)⟩
    have hx0 := hb'_box x hxker hxbox
    have : x j = 0 := congrFun hx0 j
    simp [x] at this
  -- Denominator q = -b' j₀ > 0, and write v j₀ = m + r₀ / q.
  let q : ℕ := (-b' j₀).toNat
  have hq_eq : (q : ℤ) = -b' j₀ := Int.toNat_of_nonneg (by omega)
  have hq_pos : 0 < q := by omega
  have hq_b' : b' j₀ = -(q : ℤ) := by omega
  let Pset : Finset (Fin s) := univ.filter (fun j => 0 < b' j)
  let Nset : Finset (Fin s) := univ.filter (fun j => b' j < 0)
  have hj₀_N : j₀ ∈ Nset := by simp [Nset, hb'_neg]
  have hj₀_notP : j₀ ∉ Pset := by simp [Pset]; omega
  let T : ℕ := ∑ j ∈ Pset, (b' j).toNat * a j
  let SN_int : ℕ := ∑ j ∈ Nset.erase j₀, (-b' j).toNat * a j
  have hT_real : (T : ℝ) = ∑ j ∈ Pset, (b' j : ℝ) * v j := by
    simp only [T, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpos : 0 < b' j := (mem_filter.mp hj).2
    have hne : j ≠ j₀ := fun h => hj₀_notP (h ▸ hj)
    have h1 : ((b' j).toNat : ℝ) = (b' j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos.le
    rw [h1, ha_eq j hne]
  have hSN_real : (SN_int : ℝ) = ∑ j ∈ Nset.erase j₀, (-(b' j : ℝ)) * v j := by
    simp only [SN_int, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := (mem_erase.mp hj).1
    have hneg : b' j < 0 := (mem_filter.mp (mem_erase.mp hj).2).2
    have h1 : ((-b' j).toNat : ℝ) = -(b' j : ℝ) := by
      have : ((-b' j).toNat : ℤ) = -b' j := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [h1, ha_eq j hne]
  have hbal_real : (T : ℝ) = (SN_int : ℝ) + (q : ℝ) * v j₀ := by
    have hsplit : ∑ j : Fin s, (b' j : ℝ) * v j =
        (∑ j ∈ Pset, (b' j : ℝ) * v j) + (∑ j ∈ Nset, (b' j : ℝ) * v j) := by
      have hdisjPN : Disjoint Pset Nset := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      rw [← Finset.sum_union hdisjPN]
      symm
      refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
      have hb0 : b' j = 0 := by
        simp only [mem_union, Pset, Nset, mem_filter, mem_univ, true_and] at hnot
        omega
      simp [hb0]
    have hNsplit : ∑ j ∈ Nset, (b' j : ℝ) * v j =
        (b' j₀ : ℝ) * v j₀ + ∑ j ∈ Nset.erase j₀, (b' j : ℝ) * v j :=
      (Finset.add_sum_erase Nset (fun j => (b' j : ℝ) * v j) hj₀_N).symm
    have hnegsum : ∑ j ∈ Nset.erase j₀, (b' j : ℝ) * v j = -(SN_int : ℝ) := by
      rw [hSN_real, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, ← hT_real, hNsplit, hnegsum] at hb'_ker
    have hqb : (b' j₀ : ℝ) = -(q : ℝ) := by exact_mod_cast hq_b'
    rw [hqb] at hb'_ker
    linarith
  have hvj₀_pos : 0 < v j₀ := lt_of_le_of_ne (hv0 j₀) (fun h => hj₀ 0 (by simp [h.symm]))
  have hSN_lt_T : SN_int < T := by
    have hq_r : (0 : ℝ) < (q : ℝ) * v j₀ := mul_pos (by exact_mod_cast hq_pos) hvj₀_pos
    have : (SN_int : ℝ) < (T : ℝ) := by linarith
    exact_mod_cast this
  let rem : ℕ := T - SN_int
  have hrem_pos : 0 < rem := Nat.sub_pos_of_lt hSN_lt_T
  have hrem_eq : (rem : ℝ) = (q : ℝ) * v j₀ := by
    have hcast : (rem : ℝ) = (T : ℝ) - (SN_int : ℝ) := by
      exact_mod_cast Nat.cast_sub hSN_lt_T.le
    linarith
  let m : ℕ := rem / q
  let r₀ : ℕ := rem % q
  have hrem_div : m * q + r₀ = rem := by
    rw [mul_comm]
    exact Nat.div_add_mod rem q
  have hr₀_lt : r₀ < q := Nat.mod_lt rem hq_pos
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hv_eq : v j₀ = ((m : ℤ) : ℝ) := by
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq_pos
      apply mul_left_cancel₀ hqne
      have : (rem : ℝ) = (q : ℝ) * (m : ℝ) := by
        have h1 : rem = m * q := by omega
        rw [h1]; push_cast; ring
      rw [← hrem_eq, this]; push_cast; ring
    exact hj₀ (m : ℤ) hv_eq
  have hq_ge2 : 2 ≤ q := by omega
  have hvj₀_eq : v j₀ = (m : ℝ) + (r₀ : ℝ) / (q : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq_pos
    apply mul_left_cancel₀ hqne
    rw [← hrem_eq, mul_add, mul_div_cancel₀ _ hqne]
    have h1 : (rem : ℝ) = (m : ℝ) * (q : ℝ) + (r₀ : ℝ) := by
      exact_mod_cast hrem_div.symm
    linarith
  have hceil_j₀ : (m + 1 : ℤ) ≤ ⌈v j₀⌉ := by
    have hgt : (m : ℝ) < v j₀ := by
      rw [hvj₀_eq]
      have : (0 : ℝ) < (r₀ : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast hr₀_pos) (by exact_mod_cast hq_pos)
      linarith
    have hlt : ((m : ℤ) : ℝ) < v j₀ := by exact_mod_cast hgt
    have h1 : (m : ℤ) < ⌈v j₀⌉ := Int.lt_ceil.mpr hlt
    omega
  -- Max absolute entry M of b' and invoke token_bounds!
  let M : ℕ := univ.sup (fun j : Fin s => (b' j).natAbs)
  have hle_M : ∀ j : Fin s, (b' j).natAbs ≤ M :=
    fun j => Finset.le_sup (f := fun k : Fin s => (b' k).natAbs) (mem_univ j)
  have hq_le_M : q ≤ M := by
    have h1 : (b' j₀).natAbs = q := by omega
    rw [← h1]; exact hle_M j₀
  have hM_bound : (g : ℤ) * (M : ℤ) ≤ D := by
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨j₀, mem_univ j₀⟩
    obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup univ hne (fun j : Fin s => (b' j).natAbs)
    have h1 := hb'_bound jm
    have h2 : |b' jm| = ((b' jm).natAbs : ℤ) := Int.abs_eq_natAbs (b' jm)
    rw [h2, ← hjm] at h1
    exact h1
  let LP : ℕ := ∑ j ∈ Pset, a j
  let K : ℕ := (∑ j ∈ Nset.erase j₀, a j) + m
  have hLP_eq : LP = ∑ j ∈ Pset, a j := rfl
  have hK_eq : K = (∑ j ∈ Nset.erase j₀, a j) + m := rfl
  have hT_eq_SN : T = SN_int + m * q + r₀ := by omega
  obtain ⟨hbound2, hbound1, hNbox_le_M⟩ :=
    token_bounds b' a v j₀ q m r₀ T SN_int M Pset Nset
      (fun j hj => (mem_filter.mp hj).2)
      (fun j hj => (mem_filter.mp hj).2)
      hj₀_N hj₀_notP hq_b' hr₀_pos hr₀_lt rfl rfl hT_eq_SN ha_eq hceil_j₀ hle_M hb'_box
  have hmain_nat : M * LP * (q * K + r₀) ≤ q * T * (M - 1) :=
    nat_alg_bound hr₀_pos hr₀_lt hq_le_M hbound2 hbound1 hNbox_le_M
  -- Circuit identity for T * (c · v)
  have hT_pos : 0 < T := by omega
  have hLP_real : ∑ i ∈ Pset, v i = (LP : ℝ) := by
    rw [hLP_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ha_eq j (fun h => hj₀_notP (h ▸ hj))
  have hLN_real : ∑ j ∈ Nset, v j = (K : ℝ) + (r₀ : ℝ) / (q : ℝ) := by
    rw [← Finset.add_sum_erase Nset v hj₀_N, hvj₀_eq, hK_eq]
    have hsum : ∑ j ∈ Nset.erase j₀, v j = ((∑ j ∈ Nset.erase j₀, a j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ha_eq j (mem_erase.mp hj).1
    rw [hsum]; push_cast; ring
  have hTN_real : ∑ j ∈ Nset, (-(b' j : ℝ)) * v j = (T : ℝ) := by
    rw [← Finset.add_sum_erase Nset (fun j => (-(b' j : ℝ)) * v j) hj₀_N, ← hSN_real, hbal_real]
    have hqb : -(b' j₀ : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq.symm
    rw [hqb]; ring
  have hcv_split : ∑ j : Fin s, (c j : ℝ) * v j =
      (∑ i ∈ Pset, (c i : ℝ) * v i) + (∑ j ∈ Nset, (c j : ℝ) * v j) := by
    have hdisjPN : Disjoint Pset Nset := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    rw [← Finset.sum_union hdisjPN]
    symm
    refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
    have hb0 : b' j = 0 := by
      simp only [mem_union, Pset, Nset, mem_filter, mem_univ, true_and] at hnot
      omega
    have hne : j ≠ j₀ := fun h => hbj₀_ne (by
      have : sgn * b j = 0 := by simpa [b'] using hb0
      have hsgn_ne : sgn ≠ 0 := by by_cases h' : b j₀ < 0 <;> simp [sgn, h']
      rw [← h]; exact (mul_eq_zero.mp this).resolve_left hsgn_ne)
    rw [ha_eq j hne, ha_zero_of_b0 j hne hb0]; simp
  have hcircuit : (T : ℝ) * (∑ j : Fin s, (c j : ℝ) * v j) =
      ∑ i ∈ Pset, ∑ j ∈ Nset,
        v i * v j * ((c i : ℝ) * (-(b' j : ℝ)) + (c j : ℝ) * (b' i : ℝ)) := by
    rw [hcv_split, mul_add]
    have hA : (T : ℝ) * (∑ i ∈ Pset, (c i : ℝ) * v i) =
        ∑ i ∈ Pset, ∑ j ∈ Nset, v i * v j * ((c i : ℝ) * (-(b' j : ℝ))) := by
      rw [← hTN_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB : (T : ℝ) * (∑ j ∈ Nset, (c j : ℝ) * v j) =
        ∑ i ∈ Pset, ∑ j ∈ Nset, v i * v j * ((c j : ℝ) * (b' i : ℝ)) := by
      rw [hT_real, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hTcv_le : (T : ℝ) * (∑ j : Fin s, (c j : ℝ) * v j) ≤
      (D : ℝ) * (LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ)) := by
    rw [hcircuit]
    calc
      ∑ i ∈ Pset, ∑ j ∈ Nset,
          v i * v j * ((c i : ℝ) * (-(b' j : ℝ)) + (c j : ℝ) * (b' i : ℝ))
        ≤ ∑ i ∈ Pset, ∑ j ∈ Nset, v i * v j * (D : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hv0 i) (hv0 j))
          have h1 := hcb'_bound j i
          have h2 : (c i : ℝ) * (-(b' j : ℝ)) + (c j : ℝ) * (b' i : ℝ) =
              ((c j * b' i - c i * b' j : ℤ) : ℝ) := by push_cast; ring
          rw [h2]
          have h3 : c j * b' i - c i * b' j ≤ (D : ℤ) := le_trans (le_abs_self _) h1
          exact_mod_cast h3
      _ = (D : ℝ) * (∑ i ∈ Pset, v i) * (∑ j ∈ Nset, v j) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (D : ℝ) * (LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ)) := by
          rw [hLP_real, hLN_real]
  -- Finish by combining hTcv_le, hmain_nat, and hM_bound.
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hT_pos_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hmain_r : (M : ℝ) * (LP : ℝ) * ((q : ℝ) * (K : ℝ) + (r₀ : ℝ)) ≤
      (q : ℝ) * (T : ℝ) * ((M : ℝ) - 1) := by
    have hM1 : 1 ≤ M := by omega
    have h1 : ((M * LP * (q * K + r₀) : ℕ) : ℝ) ≤ ((q * T * (M - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmain_nat
    simpa [Nat.cast_sub hM1] using h1
  have hprod_le : (LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ)) ≤
      (T : ℝ) * (1 - 1 / (M : ℝ)) := by
    have hmul : (q : ℝ) * (M : ℝ) * ((LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ))) ≤
        (q : ℝ) * (M : ℝ) * ((T : ℝ) * (1 - 1 / (M : ℝ))) := by
      have hL : (q : ℝ) * (M : ℝ) * ((LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ))) =
          (M : ℝ) * (LP : ℝ) * ((q : ℝ) * (K : ℝ) + (r₀ : ℝ)) := by
        field_simp [hq_pos_r.ne']
      have hR : (q : ℝ) * (M : ℝ) * ((T : ℝ) * (1 - 1 / (M : ℝ))) =
          (q : ℝ) * (T : ℝ) * ((M : ℝ) - 1) := by
        field_simp [hM_pos.ne']
      rw [hL, hR]; exact hmain_r
    exact le_of_mul_le_mul_left hmul (mul_pos hq_pos_r hM_pos)
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hMg_r : (g : ℝ) * (M : ℝ) ≤ (D : ℝ) := by exact_mod_cast hM_bound
  have hDM_ge_g : (g : ℝ) ≤ (D : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hMg_r
  have hTcv_le2 : (T : ℝ) * (∑ j : Fin s, (c j : ℝ) * v j) ≤ (T : ℝ) * ((D : ℝ) - (g : ℝ)) := by
    calc
      (T : ℝ) * (∑ j : Fin s, (c j : ℝ) * v j)
        ≤ (D : ℝ) * ((LP : ℝ) * ((K : ℝ) + (r₀ : ℝ) / (q : ℝ))) := by
          linarith [hTcv_le]
      _ ≤ (D : ℝ) * ((T : ℝ) * (1 - 1 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_le hD_nonneg
      _ = (T : ℝ) * ((D : ℝ) - (D : ℝ) / (M : ℝ)) := by ring
      _ ≤ (T : ℝ) * ((D : ℝ) - (g : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hT_pos_r.le
          linarith
  exact le_of_mul_le_mul_left hTcv_le2 hT_pos_r

end GIPProxH3H1

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1.H1 := by
  classical
  intro r s g D B c hg hgD _ hB hcB v hker hvert hbox hr _
  subst hr
  let b : Fin s → ℤ := fun j => B 0 j
  have hb_bound : ∀ j : Fin s, (g : ℤ) * |b j| ≤ D := by
    intro j
    have h := hB (fun _ : Fin 1 => j)
    simpa [OMA.S_g_ip_proximity_delta_minus_1.minor, Matrix.det_fin_one, b] using h
  have hcb_bound : ∀ i j : Fin s, |c i * b j - c j * b i| ≤ D := by
    intro i j
    have h := hcB ![i, j]
    simpa [OMA.S_g_ip_proximity_delta_minus_1.minor, Matrix.det_fin_two, b] using h
  have hker1 : ∑ j, (b j : ℝ) * v j = 0 := hker 0
  have hvert1 : ∀ d : Fin s → ℝ, ∑ j, (b j : ℝ) * d j = 0 →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0 := by
    intro d hd hdi
    exact hvert d (fun i => by fin_cases i; exact hd) hdi
  have hbox1 : ∀ x : Fin s → ℤ, ∑ j, b j * x j = 0 →
      (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0 := by
    intro x hx hxb
    exact hbox x (fun i => by fin_cases i; exact hx) hxb
  -- Flip signs of negative coordinates of v to reduce to v' ≥ 0.
  let σ : Fin s → ℤ := fun j => if v j < 0 then -1 else 1
  have hσ_abs : ∀ j, |σ j| = 1 := fun j => by by_cases h : v j < 0 <;> simp [σ, h]
  have hσ_sq_r : ∀ j, (σ j : ℝ) * (σ j : ℝ) = 1 :=
    fun j => by by_cases h : v j < 0 <;> simp [σ, h]
  have hσ_sq_z : ∀ j, σ j * σ j = 1 :=
    fun j => by by_cases h : v j < 0 <;> simp [σ, h]
  let b' : Fin s → ℤ := fun j => σ j * b j
  let c' : Fin s → ℤ := fun j => σ j * c j
  let v' : Fin s → ℝ := fun j => (σ j : ℝ) * v j
  have hv'_nn : ∀ j, 0 ≤ v' j := by
    intro j
    by_cases h : v j < 0
    · simp [v', σ, h]; linarith
    · simp [v', σ, h]; exact not_lt.mp h
  have hcv_eq : ∑ j, (c' j : ℝ) * v' j = ∑ j, (c j : ℝ) * v j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c', v', Int.cast_mul]
    have h1 : (σ j : ℝ) * (c j : ℝ) * ((σ j : ℝ) * v j) =
        ((σ j : ℝ) * (σ j : ℝ)) * ((c j : ℝ) * v j) := by ring
    rw [h1, hσ_sq_r j, one_mul]
  rw [← hcv_eq]
  refine GIPProxH3H1.row1_nonneg_case b' c' v' hg hgD ?_ ?_ hv'_nn ?_ ?_ ?_
  · intro j
    have : |b' j| = |b j| := by simp [b', abs_mul, hσ_abs j]
    rw [this]; exact hb_bound j
  · intro i j
    have : c' i * b' j - c' j * b' i = σ i * σ j * (c i * b j - c j * b i) := by
      simp [b', c']; ring
    rw [this, abs_mul, abs_mul, hσ_abs i, hσ_abs j, one_mul, one_mul]
    exact hcb_bound i j
  · rw [← hker1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b', v', Int.cast_mul]
    have h1 : (σ j : ℝ) * (b j : ℝ) * ((σ j : ℝ) * v j) =
        ((σ j : ℝ) * (σ j : ℝ)) * ((b j : ℝ) * v j) := by ring
    rw [h1, hσ_sq_r j, one_mul]
  · intro d' hd' hdi'
    let d : Fin s → ℝ := fun j => (σ j : ℝ) * d' j
    have hd_ker : ∑ j, (b j : ℝ) * d j = 0 := by
      rw [← hd']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d, b', Int.cast_mul]; ring
    have hd_int : ∀ j, (∃ a : ℤ, v j = a) → d j = 0 := by
      intro j ⟨a, ha⟩
      have ha' : ∃ a' : ℤ, v' j = a' := ⟨σ j * a, by simp [v', ha]⟩
      simp [d, hdi' j ha']
    have hd0 := hvert1 d hd_ker hd_int
    ext j
    have h0 : (σ j : ℝ) * d' j = 0 := congrFun hd0 j
    have hne : (σ j : ℝ) ≠ 0 := by by_cases h : v j < 0 <;> simp [σ, h]
    exact (mul_eq_zero.mp h0).resolve_left hne
  · intro x' hx' hxb'
    let x : Fin s → ℤ := fun j => σ j * x' j
    have hx_ker : ∑ j, b j * x j = 0 := by
      rw [← hx']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [x, b']; ring
    have hx_box : ∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉ := by
      intro j
      obtain ⟨hlo, hhi⟩ := hxb' j
      by_cases h : v j < 0
      · have hmin : min 0 (v j) = v j := min_eq_right h.le
        have hmax : max 0 (v j) = 0 := max_eq_left h.le
        rw [hmin, hmax, Int.ceil_zero]
        have hx_eq : x j = -x' j := by simp [x, σ, h]
        have hv'_eq : v' j = -v j := by simp [v', σ, h]
        rw [hv'_eq, Int.ceil_neg] at hhi
        rw [hx_eq]
        omega
      · have hge : 0 ≤ v j := not_lt.mp h
        have hmin : min 0 (v j) = 0 := min_eq_left hge
        have hmax : max 0 (v j) = v j := max_eq_right hge
        rw [hmin, hmax, Int.floor_zero]
        have hx_eq : x j = x' j := by simp [x, σ, h]
        have hv'_eq : v' j = v j := by simp [v', σ, h]
        rw [hv'_eq] at hhi
        rw [hx_eq]
        exact ⟨hlo, hhi⟩
    have hx0 := hbox1 x hx_ker hx_box
    ext j
    have h0 : σ j * x' j = 0 := congrFun hx0 j
    have hne : σ j ≠ 0 := by by_cases h : v j < 0 <;> simp [σ, h]
    exact (mul_eq_zero.mp h0).resolve_left hne
