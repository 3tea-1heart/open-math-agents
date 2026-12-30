import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

/-!
# Proof of Erdos19 `n = 22`, `|K| = 73` (`Q.H1.H3.R1.H3`)

We prove `22`-edge-colorability of every `3`-uniform linear hypergraph `K` on `Fin 22` with `|K| = 73`:
1. Zero-boost `Fin 18` Kempe-Bridge closure (`close_k18_le54_hitD9_le45`): `|K| <= 54`, `deg <= 10`,
   and `<= 45` triples hitting `D_{9+}(K)` is `18`-edge-colorable.
2. Peel a maximal `5`-matching `M1` (`|K1| <= 68`, `|D10(K1)| <= 7`), then a `D10`-1-swap-optimal
   `5`-matching `M2` (`|K2| <= 63`, `|D10(K2)| <= 4`, `2*|D10(K2)| + |D9(K2)| <= 14`).
3. If `|K2| <= 62`, close via two lex-optimal `4`-matchings `M3, M4`.
4. If `|K2| = 63`, `sum deg^2 <= 1652 < 1701 = 63 * 27` yields a `5`-matching (`exists_m5_of_k63_E14`).
   Picking `M3` of size `5` maximizing `10*|V(M) ∩ D9| + |V(M) ∩ D10|` (`close_k2_63_col20`) and
   then a lex-optimal `4`-matching `M4` (`close_k3_le58_col19`) reaches `|K4| <= 54` with
   `<= 45` triples hitting `D_{9+}(K4)`.
-/

namespace E19N22K73

open Finset
open scoped Classical

private def U {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 18) (v : Fin n) : Finset (Fin 18) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 18)
    (γ : Fin 18) : Finset (Fin n) :=
  T.filter fun v => γ ∈ U K' c v

private def M {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 18) (γ : Fin 18) :
    Finset (Finset (Fin n)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 18)
    (v : Fin n) : Finset (Fin 18) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper18 {n : ℕ} (K : Finset (Finset (Fin n))) (c : {A // A ∈ K} → Fin 18) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    (γ : Fin 18) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
  intro hγ
  apply hfull
  refine ⟨fun A => if h : A.1 = T then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hA : A.1 = T <;> by_cases hB : B.1 = T
  · exact hAB (Subtype.ext (hA.trans hB.symm))
  · rw [dif_pos hA, dif_neg hB] at heq
    exact not_disjoint_iff_nonempty_inter.mpr (hA ▸ hmeet) (hγ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩ heq.symm)
  · rw [dif_neg hA, dif_pos hB] at heq
    have hm' : (T ∩ A.1).Nonempty := by rw [← hB, inter_comm]; exact hmeet
    exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ heq)
  · rw [dif_neg hA, dif_neg hB] at heq
    exact hc ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
      (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma no_one_move_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (unif : ∀ A ∈ K, A.card = 3)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c) :
    ¬ ∃ (α : Fin 18) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 18, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
  rintro ⟨α, B0, hcB0, _, hB0uniq, γ, hγ⟩
  apply hfull
  refine ⟨fun A => if h : A.1 = T then α else if A.1 = B0.1 then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hAT : A.1 = T <;> by_cases hBT : B.1 = T
  · exact hAB (Subtype.ext (hAT.trans hBT.symm))
  · rw [dif_pos hAT, dif_neg hBT] at heq
    by_cases hBB0 : B.1 = B0.1
    · rw [if_pos hBB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hBB0] at heq
      exact hBB0 (congrArg Subtype.val (hB0uniq ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm (hAT ▸ hmeet)))
  · rw [dif_neg hAT, dif_pos hBT] at heq
    by_cases hAB0 : A.1 = B0.1
    · rw [if_pos hAB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq.symm))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hAB0] at heq
      have hm' : (T ∩ A.1).Nonempty := by rw [← hBT, inter_comm]; exact hmeet
      exact hAB0 (congrArg Subtype.val (hB0uniq ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq hm'))
  · rw [dif_neg hAT, dif_neg hBT] at heq
    by_cases hAB0 : A.1 = B0.1 <;> by_cases hBB0 : B.1 = B0.1
    · exact hAB (Subtype.ext (hAB0.trans hBB0.symm))
    · rw [if_pos hAB0, if_neg hBB0] at heq
      exact not_disjoint_iff_nonempty_inter.mpr (hAB0 ▸ hmeet)
        (hγ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm)
    · rw [if_neg hAB0, if_pos hBB0] at heq
      have hm' : (B0.1 ∩ A.1).Nonempty := by rw [← hBB0, inter_comm]; exact hmeet
      exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq)
    · rw [if_neg hAB0, if_neg hBB0] at heq
      exact hc ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩
        (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma M_pairwiseDisjoint {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 18} (hc : Proper18 K' c) (γ : Fin 18) :
    (M K' c γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 18} (hc : Proper18 K' c) (v : Fin n) :
    (U K' c v).card = (K'.filter fun B => v ∈ B).card := by
  let inc : Finset {A // A ∈ K'} := univ.filter fun B => v ∈ B.1
  have hinc_c : inc.card = (K'.filter fun B => v ∈ B).card := by
    refine card_bij (fun B _ => B.1) (fun B hB => mem_filter.mpr ⟨B.2, (mem_filter.mp hB).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
  rw [← hinc_c]
  have hU_img : U K' c v = inc.image c := by
    ext γ; simp only [U, inc, mem_filter, mem_univ, true_and, mem_image]
  rw [hU_img, card_image_of_injOn]
  intro B₁ h1 B₂ h2 heq
  by_contra hne
  exact hc B₁ B₂ hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq

private lemma deg_avoid_T_le_9 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    {v : Fin n} (hvT : v ∈ T) :
    ((K.erase T).filter fun B => v ∈ B).card ≤ 9 := by
  have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
    ext B; simp only [mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
  have := hdeg10 v; omega

private lemma H_nonempty {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c) (γ : Fin 18) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 18} (γ : Fin 18) :
    (H (K.erase T) T c γ).card ≤ (M (K.erase T) c γ).card := by
  have hex : ∀ v : {x // x ∈ H (K.erase T) T c γ}, ∃ B ∈ M (K.erase T) c γ, v.1 ∈ B := fun v => by
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp v.2).2).2
    exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
  choose f hfM hvf using hex
  have hinj : Function.Injective (fun v : {x // x ∈ H (K.erase T) T c γ} =>
      (⟨f v, hfM v⟩ : {B // B ∈ M (K.erase T) c γ})) := by
    intro u v heq; by_contra hne
    have hfeq : f u = f v := congrArg Subtype.val heq
    have hfK' : f u ∈ K.erase T := (mem_filter.mp (hfM u)).1
    have hsub : ({u.1, v.1} : Finset (Fin n)) ⊆ f u ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
    have hle := (card_le_card hsub).trans (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
    rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

private lemma one_move_bound {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    (γ : Fin 18) {v : Fin n} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
    (Aset (K.erase T) T c v).card + (H (K.erase T) T c γ).card ≤ 3 * (M (K.erase T) c γ).card := by
  let K' := K.erase T
  have hbiU_card : ((M K' c γ).biUnion id).card = 3 * (M K' c γ).card := by
    rw [card_biUnion (M_pairwiseDisjoint hc γ)]
    calc ∑ E ∈ M K' c γ, E.card = ∑ _E ∈ M K' c γ, 3 :=
          sum_congr rfl fun E hE => unif E (erase_subset _ _ (mem_filter.mp hE).1)
      _ = 3 * (M K' c γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
  let W := ((M K' c γ).biUnion id) \ T
  have hbiU_inter : ((M K' c γ).biUnion id) ∩ T = H K' T c γ := by
    ext u; simp only [mem_inter, mem_biUnion, id_eq, H, U, M, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨E, ⟨hEK', _, hcE⟩, huE⟩, huT⟩; exact ⟨huT, ⟨E, hEK'⟩, huE, hcE⟩
    · rintro ⟨huT, E, huE, hcE⟩; exact ⟨⟨E.1, ⟨E.2, E.2, hcE⟩, huE⟩, huT⟩
  have hW_card : W.card + (H K' T c γ).card = 3 * (M K' c γ).card := by
    have h1' : W.card = ((M K' c γ).biUnion id).card - (((M K' c γ).biUnion id) ∩ T).card := by
      dsimp only [W]; rw [← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]
    rw [h1', hbiU_inter, hbiU_card]
    have hHM : (H K' T c γ).card ≤ (M K' c γ).card := H_card_le_M_card hTK linear (c := c) γ
    omega
  have hex_hit : ∀ α : {x // x ∈ Aset K' T c v}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ v ∈ B.1 ∧ ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
    intro α
    have hHα : H K' T c α.1 = {v} := (mem_filter.mp α.2).2
    have hvH : v ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self v
    have hαU : α.1 ∈ U K' c v := (mem_filter.mp hvH).2
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα] at huH
      have huv : u = v := mem_singleton.mp huH
      by_contra hne
      exact hc E B hne ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
    have hnotfree : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnotfree
    obtain ⟨E, hcE, hnd⟩ := hnotfree
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hwv : w ≠ v := fun heq => hγv (mem_filter.mpr ⟨mem_univ _, E, heq ▸ hwE, hcE⟩)
    have hwT : w ∉ T := fun hmem => by
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hmem⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwv.symm] at hle; omega
    exact ⟨B, hcB, hvB, w, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hwE⟩, hwT⟩, hwB, hwv⟩
  choose B_of hBc hBv w_of hwW hwB hwv using hex_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Aset K' T c v} => (⟨w_of α, hwW α⟩ : {x // x ∈ W})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hsub : ({v, w_of α₁} : Finset (Fin n)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBv α₁, hBv α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair (hwv α₁).symm] at hle; omega
  have hcard_le := Fintype.card_le_of_injective _ hwinj
  simp only [Fintype.card_coe] at hcard_le
  change (Aset K' T c v).card + (H K' T c γ).card ≤ 3 * (M K' c γ).card
  omega

set_option maxHeartbeats 1600000 in
private lemma kempe_bridge_bound {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 18} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 18 => γ ∉ U (K.erase T) c vi).card ≤
      4 + 6 * ((M (K.erase T) c α).card - 1) := by
  let K' := K.erase T
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hHα : H K' T c α = {vi} := (mem_filter.mp hαA).2
  have hviH : vi ∈ H K' T c α := by rw [hHα]; exact mem_singleton_self vi
  have hαU : α ∈ U K' c vi := (mem_filter.mp hviH).2
  obtain ⟨Bα, hviBα, hcBα⟩ := (mem_filter.mp hαU).2
  have hBα_uniq : ∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = Bα := by
    intro E hcE ⟨u, hu⟩
    have huH : u ∈ H K' T c α := mem_filter.mpr
      ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
    rw [hHα] at huH
    have huvi : u = vi := mem_singleton.mp huH
    by_contra hne
    exact hc E Bα hne ⟨vi, mem_inter.mpr ⟨huvi ▸ (mem_inter.mp hu).2, hviBα⟩⟩ (hcE.trans hcBα.symm)
  let Bα_out : Finset (Fin n) := Bα.1.erase vi
  have hBα_out_card : Bα_out.card = 2 := by
    rw [card_erase_of_mem hviBα, unif Bα.1 (erase_subset _ _ Bα.2)]
  have hBα_out_notT : ∀ u ∈ Bα_out, u ∉ T := by
    intro u hu huT
    have hne : u ≠ vi := (mem_erase.mp hu).1
    have hsub : ({vi, u} : Finset (Fin n)) ⊆ Bα.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hviBα, hviT⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bα.1 (erase_subset _ _ Bα.2) T hTK (mem_erase.mp Bα.2).1)
    rw [card_pair hne.symm] at hle; omega
  let Rα : Finset (Finset (Fin n)) := (M K' c α).erase Bα.1
  have hBαM : Bα.1 ∈ M K' c α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
  have hRα_card : Rα.card = (M K' c α).card - 1 := card_erase_of_mem hBαM
  let VR : Finset (Fin n) := Rα.biUnion id
  have hRα_pw : (Rα : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (M_pairwiseDisjoint hc α).subset (erase_subset _ _)
  have hVR_card : VR.card = 3 * ((M K' c α).card - 1) := by
    rw [card_biUnion hRα_pw, ← hRα_card]
    calc ∑ E ∈ Rα, E.card = ∑ _E ∈ Rα, 3 := sum_congr rfl fun E hE =>
          unif E (erase_subset _ _ (mem_filter.mp (erase_subset _ _ hE)).1)
      _ = 3 * Rα.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdisj_out_VR : Disjoint Bα_out VR := by
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨E, hER, huE⟩ := mem_biUnion.mp hu2
    exact disjoint_left.mp (M_pairwiseDisjoint hc α (erase_subset _ _ hER) hBαM (mem_erase.mp hER).1)
      huE (mem_erase.mp hu1).2
  let Copp : Finset (Fin 18) := univ.filter fun γ => γ ∉ U K' c vi
  have hdich : ∀ γ ∈ Copp,
      (∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ w ∈ E.1) := by
    intro γ hγ
    have hγU : γ ∉ U K' c vi := (mem_filter.mp hγ).2
    have hγα : γ ≠ α := fun h => hγU (h ▸ hαU)
    let kstep : {A // A ∈ K'} → {A // A ∈ K'} → Prop := fun E₁ E₂ =>
      (c E₁ = α ∨ c E₁ = γ) ∧ (c E₂ = α ∨ c E₂ = γ) ∧ (E₁.1 ∩ E₂.1).Nonempty
    let kreach := Relation.ReflTransGen kstep
    have hkreach_col : ∀ E, kreach Bα E → c E = α ∨ c E = γ := by
      intro E hr; induction hr with
      | refl => exact Or.inl hcBα
      | tail _ hst _ => exact hst.2.1
    have hexBγ : ∃ Bγ : {A // A ∈ K'}, c Bγ = γ ∧ (T ∩ Bγ.1).Nonempty ∧ kreach Bα Bγ := by
      by_contra hno; push Not at hno
      let c' : {A // A ∈ K'} → Fin 18 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper18 K' c' := by
        intro E₁ E₂ hne hmeet heq
        dsimp only [c'] at heq
        by_cases hr1 : kreach Bα E₁ <;> by_cases hr2 : kreach Bα E₂
        · rw [if_pos hr1, if_pos hr2] at heq
          rcases hkreach_col E₁ hr1 with h1' | h1' <;> rcases hkreach_col E₂ hr2 with h2' | h2'
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
          · rw [if_pos h1', if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact hγα heq
          · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1', if_pos h2'] at heq; exact hγα heq.symm
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
        · rw [if_pos hr1, if_neg hr2] at heq
          have hc2 : c E₂ = α ∨ c E₂ = γ := by
            rcases hkreach_col E₁ hr1 with h1' | h1'
            · rw [if_pos h1'] at heq; exact Or.inr heq.symm
            · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1'] at heq; exact Or.inl heq.symm
          exact hr2 (hr1.tail ⟨hkreach_col E₁ hr1, hc2, hmeet⟩)
        · rw [if_neg hr1, if_pos hr2] at heq
          have hc1 : c E₁ = α ∨ c E₁ = γ := by
            rcases hkreach_col E₂ hr2 with h2' | h2'
            · rw [if_pos h2'] at heq; exact Or.inr heq
            · rw [if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact Or.inl heq
          exact hr1 (hr2.tail ⟨hkreach_col E₂ hr2, hc1, by rw [inter_comm]; exact hmeet⟩)
        · rw [if_neg hr1, if_neg hr2] at heq; exact hc E₁ E₂ hne hmeet heq
      apply no_free_of_uncolorable hfull hc' α
      intro E hcE
      dsimp only [c'] at hcE
      by_contra hnd
      have hmeet := not_disjoint_iff_nonempty_inter.mp hnd
      by_cases hr : kreach Bα E
      · rw [if_pos hr] at hcE
        rcases hkreach_col E hr with h1' | h1'
        · rw [if_pos h1'] at hcE; exact hγα hcE
        · exact hno E h1' hmeet hr
      · rw [if_neg hr] at hcE
        exact hr ((hBα_uniq E hcE hmeet) ▸ Relation.ReflTransGen.refl)
    obtain ⟨Bγ, hcBγ, hTBγ, hreach⟩ := hexBγ
    let P : {A // A ∈ K'} → Prop := fun E =>
      E = Bα ∨ (c E = γ ∧ ∃ u ∈ Bα_out, u ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ X : {A // A ∈ K'}, c X = γ ∧ u ∈ X.1 ∧ w ∈ X.1)
    have hP_all : ∀ E, kreach Bα E → P E := by
      intro E hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail E₁ E₂ _ hst ih =>
        rcases ih with hE1_eq | ⟨hc1, u, hu_out, hu1⟩ | hbr
        · rw [hE1_eq] at hst
          rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · exact (hc E₂ Bα hEq (by rw [inter_comm]; exact hst.2.2) (hc2.trans hcBα.symm)).elim
          · obtain ⟨u, hu⟩ := hst.2.2
            have huvi : u ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, E₂, heq ▸ (mem_inter.mp hu).2, hc2⟩)
            exact Or.inr (Or.inl ⟨hc2, u, mem_erase.mpr ⟨huvi, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩)
        · rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · refine Or.inr (Or.inr ⟨u, hu_out, ?_⟩)
              obtain ⟨w, hw⟩ := hst.2.2
              have h2R : E₂.1 ∈ Rα :=
                mem_erase.mpr ⟨fun e => hEq (Subtype.ext e), mem_filter.mpr ⟨E₂.2, E₂.2, hc2⟩⟩
              exact ⟨w, mem_biUnion.mpr ⟨E₂.1, h2R, (mem_inter.mp hw).2⟩, E₁, hc1, hu1, (mem_inter.mp hw).1⟩
          · by_cases hEq : E₁ = E₂
            · subst hEq; exact Or.inr (Or.inl ⟨hc1, u, hu_out, hu1⟩)
            · exact (hc E₁ E₂ hEq hst.2.2 (hc1.trans hc2.symm)).elim
        · exact Or.inr (Or.inr hbr)
    rcases hP_all Bγ hreach with hEq | ⟨_, u, hu_out, huBγ⟩ | hbr
    · exact (hγα (hcBγ.symm.trans (by rw [hEq]; exact hcBα))).elim
    · left
      obtain ⟨z, hz⟩ := hTBγ
      have hzT : z ∈ T := (mem_inter.mp hz).1
      have hzB : z ∈ Bγ.1 := (mem_inter.mp hz).2
      have hzvi : z ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, Bγ, heq ▸ hzB, hcBγ⟩)
      rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact (hzvi rfl).elim
      · exact ⟨u, hu_out, true, Bγ, hcBγ, huBγ, hzB⟩
      · exact ⟨u, hu_out, false, Bγ, hcBγ, huBγ, hzB⟩
    · exact Or.inr hbr
  let C1 := Copp.filter fun γ =>
    ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1
  let C2 := Copp \ C1
  have hC1_le : C1.card ≤ 4 := by
    have hex1 : ∀ γ : {x // x ∈ C1}, ∃ p : {x // x ∈ Bα_out} × Bool,
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ (if p.2 then vj else vk) ∈ E.1 := fun γ => by
      obtain ⟨u, hu, b, E, hcE, huE, hbE⟩ := (mem_filter.mp γ.2).2
      exact ⟨(⟨u, hu⟩, b), E, hcE, huE, hbE⟩
    choose f E1 hEc1 hEu1 hEb1 using hex1
    have hinj1 : Function.Injective f := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E1 γ₁).1 ≠ (E1 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc1 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc1 γ₂)))
      let z := if (f γ₁).2 then vj else vk
      have hzT : z ∈ T := by dsimp only [z]; cases (f γ₁).2 <;> rw [hT3] <;> simp
      have huz : (f γ₁).1.1 ≠ z := fun h => hBα_out_notT (f γ₁).1.1 (f γ₁).1.2 (h ▸ hzT)
      have hu2 : (f γ₁).1.1 ∈ (E1 γ₂).1 := by rw [heq]; exact hEu1 γ₂
      have hz2 : z ∈ (E1 γ₂).1 := by dsimp only [z]; rw [heq]; exact hEb1 γ₂
      have hsub : ({(f γ₁).1.1, z} : Finset (Fin n)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu1 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEb1 γ₁, hz2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E1 γ₁).1 (erase_subset _ _ (E1 γ₁).2) (E1 γ₂).1 (erase_subset _ _ (E1 γ₂).2) hEne)
      rw [card_pair huz] at hle; omega
    have hc1 := Fintype.card_le_of_injective f hinj1
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc1
    rw [hBα_out_card] at hc1; omega
  have hC2_le : C2.card ≤ 6 * ((M K' c α).card - 1) := by
    have hex2 : ∀ γ : {x // x ∈ C2}, ∃ p : {x // x ∈ Bα_out} × {x // x ∈ VR},
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ p.2.1 ∈ E.1 := fun γ => by
      have hmem := mem_sdiff.mp γ.2
      rcases hdich γ.1 hmem.1 with h1' | ⟨u, hu, w, hw, E, hcE, huE, hwE⟩
      · exact (hmem.2 (mem_filter.mpr ⟨hmem.1, h1'⟩)).elim
      · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), E, hcE, huE, hwE⟩
    choose g E2 hEc2 hEu2 hEw2 using hex2
    have hinj2 : Function.Injective g := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E2 γ₁).1 ≠ (E2 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc2 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc2 γ₂)))
      have huw : (g γ₁).1.1 ≠ (g γ₁).2.1 := fun h =>
        disjoint_left.mp hdisj_out_VR (g γ₁).1.2 (h ▸ (g γ₁).2.2)
      have hu2 : (g γ₁).1.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEu2 γ₂
      have hw2 : (g γ₁).2.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEw2 γ₂
      have hsub : ({(g γ₁).1.1, (g γ₁).2.1} : Finset (Fin n)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu2 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEw2 γ₁, hw2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E2 γ₁).1 (erase_subset _ _ (E2 γ₁).2) (E2 γ₂).1 (erase_subset _ _ (E2 γ₂).2) hEne)
      rw [card_pair huw] at hle; omega
    have hc2 := Fintype.card_le_of_injective g hinj2
    simp only [Fintype.card_prod, Fintype.card_coe] at hc2
    rw [hBα_out_card, hVR_card] at hc2; omega
  have hCopp_card : Copp.card = C1.card + C2.card := by
    have hcs := card_sdiff_add_card_eq_card (filter_subset (fun γ =>
      ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) Copp)
    change C2.card + C1.card = Copp.card at hcs
    omega
  change Copp.card ≤ 4 + 6 * ((M K' c α).card - 1)
  omega

private lemma triple_swap12 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {b, a, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap23 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot2 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rev {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma pair_swap {α : Type*} [DecidableEq α] {a b : α} : ({a, b} : Finset α) = {b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto


private lemma k18_partition_bounds {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    {v0 v1 v2 : Fin n} (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2) (hT3 : T = {v0, v1, v2}) :
    let K' := K.erase T
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}
    S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 ∧
    (U K' c v0).card = S0.card + S01.card + S02.card + C3.card ∧
    (U K' c v1).card = S1.card + S01.card + S12.card + C3.card ∧
    (U K' c v2).card = S2.card + S02.card + S12.card + C3.card ∧
    (∀ δ : Fin 18, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3) ∧
    (∑ δ : Fin 18, (M K' c δ).card = K'.card) ∧
    (∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ C3, 3 ≤ (M K' c δ).card) ∧
    (S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) +
     S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) +
     S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) +
     S01.card * max 2 ((S2.card + 4) / 3) +
     S02.card * max 2 ((S1.card + 4) / 3) +
     S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card ≤ K'.card) := by
  intro K' S0 S1 S2 S01 S02 S12 C3
  have hv0T : v0 ∈ T := hT3 ▸ by simp
  have hv1T : v1 ∈ T := hT3 ▸ by simp
  have hv2T : v2 ∈ T := hT3 ▸ by simp
  have hclass : ∀ γ : Fin 18, γ ∈ S0 ∨ γ ∈ S1 ∨ γ ∈ S2 ∨ γ ∈ S01 ∨ γ ∈ S02 ∨ γ ∈ S12 ∨ γ ∈ C3 := by
    intro γ
    have hne := H_nonempty hfull hc γ
    have hsub : H K' T c γ ⊆ {v0, v1, v2} := fun w hw => by rw [← hT3]; exact (mem_filter.mp hw).1
    by_cases h0 : v0 ∈ H K' T c γ <;> by_cases h1 : v1 ∈ H K' T c γ <;> by_cases h2 : v2 ∈ H K' T c γ
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm hsub (insert_subset h0 (insert_subset h1 (singleton_subset_iff.mpr h2)))⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h0 (singleton_subset_iff.mpr h1))⟩))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; simp; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h0 (singleton_subset_iff.mpr h2))⟩)))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; exact (h1 hw).elim; simp
    · refine Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h0)⟩)
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; exact (h1 hw).elim; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h1 (singleton_subset_iff.mpr h2))⟩))))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; simp; simp
    · refine Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h1)⟩))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; simp; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h2)⟩)))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; exact (h1 hw).elim; simp
    · exfalso; obtain ⟨w, hw⟩ := hne
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact h0 hw; exact h1 hw; exact h2 hw
  have hdisj_H : ∀ {A B : Finset (Fin n)}, A ≠ B →
      Disjoint (univ.filter fun γ : Fin 18 => H K' T c γ = A)
               (univ.filter fun γ : Fin 18 => H K' T c γ = B) := fun hne =>
    disjoint_left.mpr fun γ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hne_s01 : ({v0} : Finset (Fin n)) ≠ {v1} := fun h => hv01 (singleton_injective h)
  have hne_s02 : ({v0} : Finset (Fin n)) ≠ {v2} := fun h => hv02 (singleton_injective h)
  have hne_s12 : ({v1} : Finset (Fin n)) ≠ {v2} := fun h => hv12 (singleton_injective h)
  have hne_12 : ∀ a b c : Fin n, b ≠ c → ({a} : Finset (Fin n)) ≠ {b, c} := fun a b c hbc h => by
    have := congrArg card h; rw [card_singleton, card_pair hbc] at this; omega
  have hne_13 : ∀ a : Fin n, ({a} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a h => by
    have := congrArg card h; rw [card_singleton, ← hT3, unif T hTK] at this; omega
  have hne_23 : ∀ a b : Fin n, a ≠ b → ({a, b} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a b hab h => by
    have := congrArg card h; rw [card_pair hab, ← hT3, unif T hTK] at this; omega
  have hne_p01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
    have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'.symm; exact hv12 h'
  have hne_p01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
  have hne_p02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
  have huniv_eq : (univ : Finset (Fin 18)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
    ext γ; simp only [mem_univ, mem_union, true_iff]
    rcases hclass γ with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd_S0_S1 : Disjoint S0 S1 := hdisj_H hne_s01
  have hd_01_S2 : Disjoint (S0 ∪ S1) S2 := disjoint_union_left.mpr ⟨hdisj_H hne_s02, hdisj_H hne_s12⟩
  have hd_012_S01 : Disjoint (S0 ∪ S1 ∪ S2) S01 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v1 hv01), hdisj_H (hne_12 v1 v0 v1 hv01)⟩,
     hdisj_H (hne_12 v2 v0 v1 hv01)⟩
  have hd_01201_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H (hne_12 v1 v0 v2 hv02)⟩,
      hdisj_H (hne_12 v2 v0 v2 hv02)⟩, hdisj_H hne_p01_02⟩
  have hd_prev_S12 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02) S12 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_12 v0 v1 v2 hv12), hdisj_H (hne_12 v1 v1 v2 hv12)⟩,
      hdisj_H (hne_12 v2 v1 v2 hv12)⟩, hdisj_H hne_p01_12⟩, hdisj_H hne_p02_12⟩
  have hd_prev_C3 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12) C3 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v0), hdisj_H (hne_13 v1)⟩, hdisj_H (hne_13 v2)⟩,
      hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
  have h18_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 := by
    have h := congrArg card huniv_eq
    rw [card_univ, Fintype.card_fin,
        card_union_of_disjoint hd_prev_C3, card_union_of_disjoint hd_prev_S12,
        card_union_of_disjoint hd_01201_S02, card_union_of_disjoint hd_012_S01,
        card_union_of_disjoint hd_01_S2, card_union_of_disjoint hd_S0_S1] at h
    exact h.symm
  have hU0_eq : (U K' c v0).card = S0.card + S01.card + S02.card + C3.card := by
    have heq : U K' c v0 = S0 ∪ S01 ∪ S02 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h0 : v0 ∈ H K' T c γ := mem_filter.mpr ⟨hv0T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_singleton] at h0; exact (hv01 h0).elim
        · rw [(mem_filter.mp h).2, mem_singleton] at h0; exact (hv02 h0).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_left _ (mem_union_right _ h)
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h0
          rcases h0 with h' | h'; exact (hv01 h').elim; exact (hv02 h').elim
        · exact mem_union_right _ h
      · intro hγ
        have h0 : v0 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h0).2
    have hdu1 : Disjoint S0 S01 := hdisj_H (hne_12 v0 v0 v1 hv01)
    have hdu2 : Disjoint (S0 ∪ S01) S02 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H hne_p01_02⟩
    have hdu3 : Disjoint (S0 ∪ S01 ∪ S02) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v0), hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hU1_eq : (U K' c v1).card = S1.card + S01.card + S12.card + C3.card := by
    have heq : U K' c v1 = S1 ∪ S01 ∪ S12 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h1 : v1 ∈ H K' T c γ := mem_filter.mpr ⟨hv1T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · rw [(mem_filter.mp h).2, mem_singleton] at h1; exact (hv01 h1.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_singleton] at h1; exact (hv12 h1).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h1
          rcases h1 with h' | h'; exact (hv01 h'.symm).elim; exact (hv12 h').elim
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      · intro hγ
        have h1 : v1 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h1).2
    have hdu1 : Disjoint S1 S01 := hdisj_H (hne_12 v1 v0 v1 hv01)
    have hdu2 : Disjoint (S1 ∪ S01) S12 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v1 v1 v2 hv12), hdisj_H hne_p01_12⟩
    have hdu3 : Disjoint (S1 ∪ S01 ∪ S12) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v1), hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hU2_eq : (U K' c v2).card = S2.card + S02.card + S12.card + C3.card := by
    have heq : U K' c v2 = S2 ∪ S02 ∪ S12 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h2 : v2 ∈ H K' T c γ := mem_filter.mpr ⟨hv2T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · rw [(mem_filter.mp h).2, mem_singleton] at h2; exact (hv02 h2.symm).elim
        · rw [(mem_filter.mp h).2, mem_singleton] at h2; exact (hv12 h2.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h2
          rcases h2 with h' | h'; exact (hv02 h'.symm).elim; exact (hv12 h'.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      · intro hγ
        have h2 : v2 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h2).2
    have hdu1 : Disjoint S2 S02 := hdisj_H (hne_12 v2 v0 v2 hv02)
    have hdu2 : Disjoint (S2 ∪ S02) S12 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v2 v1 v2 hv12), hdisj_H hne_p02_12⟩
    have hdu3 : Disjoint (S2 ∪ S02 ∪ S12) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v2), hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hsum_M : ∑ δ : Fin 18, (M K' c δ).card = K'.card := by
    have hbi : (univ : Finset (Fin 18)).biUnion (M K' c) = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hB, _⟩ => hB, fun hB => ⟨c ⟨B, hB⟩, hB, hB, rfl⟩⟩
    have hpwM : ((univ : Finset (Fin 18)) : Set (Fin 18)).PairwiseDisjoint (M K' c) := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨_, hc1⟩ := (mem_filter.mp h1).2; obtain ⟨_, hc2⟩ := (mem_filter.mp h2).2
        exact hne (hc1.symm.trans hc2)
    rw [← card_biUnion hpwM, hbi]
  have hcompl0 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v0).card = S1.card + S2.card + S12.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v0) = univ \ U K' c v0 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl1 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v1).card = S0.card + S2.card + S02.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v1) = univ \ U K' c v1 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl2 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v2).card = S0.card + S1.card + S01.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v2) = univ \ U K' c v2 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hlb_S0 : ∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv02 hm.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv01 hv02 hv12 hT3 hδ
    rw [hcompl0] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S1 : ∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv12 hm.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
    rw [hcompl1] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S2 : ∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ1 : δ ∉ U K' c v1 := fun h => by
      have hm : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv12 hm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hδ1
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
    rw [hcompl2] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S1.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S01 : ∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv01] at h2
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv02 h'.symm; exact hv12 h'.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_pair hv01] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S2.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S02 : ∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv02] at h2
    have hδ1 : δ ∉ U K' c v1 := fun h => by
      have hm : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv01 h'.symm; exact hv12 h'
    have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hδ1
    rw [(mem_filter.mp hδ).2, card_pair hv02] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S1.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S12 : ∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv12] at h2
    have hδ0 : δ ∉ U K' c v0 := fun h => by
      have hm : v0 ∈ H K' T c δ := mem_filter.mpr ⟨hv0T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
    have h1m := one_move_bound hTK unif linear hfull hc δ hv0T hδ0
    rw [(mem_filter.mp hδ).2, card_pair hv12] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S0.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_C3 : ∀ δ ∈ C3, 3 ≤ (M K' c δ).card := by
    intro δ hδ
    have h3 := H_card_le_M_card hTK linear (c := c) δ
    rw [(mem_filter.mp hδ).2, ← hT3, unif T hTK] at h3; exact h3
  have hlb_sum :
      S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) +
      S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) +
      S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) +
      S01.card * max 2 ((S2.card + 4) / 3) +
      S02.card * max 2 ((S1.card + 4) / 3) +
      S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card ≤ K'.card := by
    have hsplit : ∑ δ : Fin 18, (M K' c δ).card =
        (∑ δ ∈ S0, (M K' c δ).card) + (∑ δ ∈ S1, (M K' c δ).card) + (∑ δ ∈ S2, (M K' c δ).card) +
        (∑ δ ∈ S01, (M K' c δ).card) + (∑ δ ∈ S02, (M K' c δ).card) +
        (∑ δ ∈ S12, (M K' c δ).card) + (∑ δ ∈ C3, (M K' c δ).card) := by
      rw [huniv_eq, sum_union hd_prev_C3, sum_union hd_prev_S12, sum_union hd_01201_S02,
          sum_union hd_012_S01, sum_union hd_01_S2, sum_union hd_S0_S1]
    have s0 : S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ ∑ δ ∈ S0, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S0
    have s1 : S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ ∑ δ ∈ S1, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S1
    have s2 : S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ ∑ δ ∈ S2, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S2
    have s01 : S01.card * max 2 ((S2.card + 4) / 3) ≤ ∑ δ ∈ S01, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S01, max 2 ((S2.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S01
    have s02 : S02.card * max 2 ((S1.card + 4) / 3) ≤ ∑ δ ∈ S02, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S02, max 2 ((S1.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S02
    have s12 : S12.card * max 2 ((S0.card + 4) / 3) ≤ ∑ δ ∈ S12, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S12, max 2 ((S0.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S12
    have sc3 : 3 * C3.card ≤ ∑ δ ∈ C3, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ C3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum hlb_C3
    omega
  exact ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, hlb_sum⟩


/-- Decidable verifier for `Fin 18` colors, `dmax = 9`, `mmax = 10`, `|K| <= 45` (0 obstructions). -/
private def checkN18_le45 : Bool :=
  (List.range 10).all fun a0 =>
    (List.range 10).all fun a1 =>
      if a1 < a0 then true else
      (List.range 10).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 18 < c1 then true else
        (List.range 10).all fun c3 =>
          if 18 < c1 + c3 then true else
          if 9 < a2 + c3 then true else
          let c2 := 18 - c1 - c3
          let D := 36 - c1 + c3
          if (List.range 10).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * 45 < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 9 < a0 + x01 + x02 + c3 then true else
              if 9 < a1 + x01 + x12 + c3 then true else
              if 9 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              45 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN18_le45_ok : checkN18_le45 = true := by decide +kernel

private lemma checkN18_le45_sound (hok : checkN18_le45 = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 18)
    (h4 : a0 + x01 + x02 + c3 ≤ 9)
    (h5 : a1 + x01 + x12 + c3 ≤ 9)
    (h6 : a2 + x02 + x12 + c3 ≤ 9)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hm3 : 36 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hm4 : m * (36 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * 45)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 45) : False := by
  dsimp only [checkN18_le45] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_fail : ¬ (∀ x < 10,
      (if 3 * (x + 1) < 36 - (a0 + a1 + a2) + c3 + 3 then true else
       if (x + 1) * (x + 1) + 3 * 45 < (x + 1) * (36 - (a0 + a1 + a2) + c3 + 4) then true else false) = true) := by
    intro hall
    have hme := hall (m - 1) (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, if_neg (by omega), if_neg (by omega)] at hme
    exact Bool.false_ne_true hme
  rw [if_neg hm_fail] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 18 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [decide_eq_true_eq] at hs4
  omega

/-- Decidable verifier for `Fin 18` colors, `dmax = 7` (all vertices of `T` have `deg_K <= 8`),
`|K| <= 54` (`0` obstructions, no `m`-inequality and no `2`-blocker boost). -/
private def checkN18_d7_54 : Bool :=
  (List.range 8).all fun a0 =>
    (List.range 8).all fun a1 =>
      if a1 < a0 then true else
      (List.range 8).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 18 < c1 then true else
        (List.range 8).all fun c3 =>
          if 18 < c1 + c3 then true else
          if 7 < a2 + c3 then true else
          let c2 := 18 - c1 - c3
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 7 < a0 + x01 + x02 + c3 then true else
              if 7 < a1 + x01 + x12 + c3 then true else
              if 7 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              54 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN18_d7_54_ok : checkN18_d7_54 = true := by decide +kernel

private lemma checkN18_d7_54_sound (hok : checkN18_d7_54 = true)
    {a0 a1 a2 x01 x02 x12 c3 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 18)
    (h4 : a0 + x01 + x02 + c3 ≤ 7)
    (h5 : a1 + x01 + x12 + c3 ≤ 7)
    (h6 : a2 + x02 + x12 + c3 ≤ 7)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 54) : False := by
  dsimp only [checkN18_d7_54] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 18 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [decide_eq_true_eq] at hs4
  omega

/-- Closure of `|K| <= 45`, max degree `<= 10` on `Fin 18` via Kempe-Bridge (`0` obstructions). -/
private theorem close_k18_le45 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 45 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle45 hKle unif linear hdeg10
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg10
    have hKeq : K.card = M_cap + 1 := by omega
    have hKne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun A => v ∈ A).card) hKne
    have hK'_card : (K.erase T).card ≤ M_cap := by rw [card_erase_of_mem hTK]; omega
    obtain ⟨c, hc⟩ := ih (K.erase T) (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg10 v))
    by_contra hfull
    let K' := K.erase T
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTu⟩ := card_eq_three.mp (unif T hTK)
    let f : Fin n → ℕ := fun v => (Aset K' T c v).card
    have hex_ord : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧ f v0 ≤ f v1 ∧ f v1 ≤ f v2 := by
      by_cases h01 : f u0 ≤ f u1
      · by_cases h12 : f u1 ≤ f u2
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTu, h01, h12⟩
        · by_cases h02 : f u0 ≤ f u2
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, hTu.trans triple_swap23, h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, hTu.trans triple_rot2, by omega, h01⟩
      · by_cases h02 : f u0 ≤ f u2
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, hTu.trans triple_swap12, by omega, h02⟩
        · by_cases h12 : f u1 ≤ f u2
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, (hTu.trans triple_swap12).trans triple_swap23, h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, hTu.trans triple_rev, by omega, by omega⟩
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hex_ord
    have hpb := k18_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, _, _, _, _, _, _, _, _, _, hlb_sum⟩
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hd0 : (Aset K' T c v0).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv0T; rw [← U_card_eq hc v0, hU0_eq] at this; exact this
    have hd1 : (Aset K' T c v1).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv1T; rw [← U_card_eq hc v1, hU1_eq] at this; exact this
    have hd2 : (Aset K' T c v2).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv2T; rw [← U_card_eq hc v2, hU2_eq] at this; exact this
    have hUne : (univ : Finset (Fin n)).Nonempty := ⟨v0, mem_univ v0⟩
    obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin n)) (fun v => (K.filter fun B => v ∈ B).card) hUne
    let Sstar := K.filter fun B => vstar ∈ B
    let m := Sstar.card
    have hm1 : 1 ≤ m := by
      have hpos : 0 < (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
      have hle := hvmax v0 (mem_univ v0); dsimp only [m, Sstar]; omega
    have hm2 : m ≤ 10 := hdeg10 vstar
    have hT_deg_sum : ∑ v ∈ T, (K.filter fun B => v ∈ B).card =
        (U K' c v0).card + (U K' c v1).card + (U K' c v2).card + 3 := by
      have hdeg_plus : ∀ v ∈ T, (K.filter fun B => v ∈ B).card = (U K' c v).card + 1 := fun v hv => by
        rw [U_card_eq hc v]
        have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
        have hpos : 0 < (K.filter fun B => v ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv⟩⟩
        omega
      have hv0_not : v0 ∉ ({v1, v2} : Finset (Fin n)) := fun h => by
        rw [mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hv01 rfl; exact hv02 rfl
      rw [hT3, sum_insert hv0_not, sum_pair hv12,
          hdeg_plus v0 hv0T, hdeg_plus v1 hv1T, hdeg_plus v2 hv2T]; ring
    let D := (U K' c v0).card + (U K' c v1).card + (U K' c v2).card
    have hD_val : D = 36 - ((Aset K' T c v0).card + (Aset K' T c v1).card + (Aset K' T c v2).card) +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card := by
      dsimp only [D, K']; omega
    have hD_3m : D + 3 ≤ 3 * m := by
      have hle : ∑ v ∈ T, (K.filter fun B => v ∈ B).card ≤ ∑ _v ∈ T, m :=
        sum_le_sum fun v _ => hvmax v (mem_univ v)
      rw [sum_const, smul_eq_mul, unif T hTK, hT_deg_sum] at hle; dsimp only [D]; omega
    have hstar_bd : m * (D + 4) ≤ m * m + 3 * (M_cap + 1) := by
      have hmin_sum : m * (D + 3) ≤ ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card := by
        calc m * (D + 3) = ∑ _B ∈ Sstar, (∑ v ∈ T, (K.filter fun E => v ∈ E).card) := by
              rw [sum_const, smul_eq_mul, hT_deg_sum]
          _ ≤ ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card :=
              sum_le_sum fun B hB => hTmin B (mem_filter.mp hB).1
      have hpair_disj : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
        intro B₁ h1 B₂ h2 hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      have hother_sum : ∑ B ∈ Sstar, ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card ≤
          3 * K.card - m := by
        rw [← sum_biUnion hpair_disj]
        have hsub : Sstar.biUnion (fun B => B.erase vstar) ⊆ (univ : Finset (Fin n)).erase vstar := by
          intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hw').1, mem_univ w⟩
        have hle1 := sum_le_sum_of_subset (f := fun v => (K.filter fun E => v ∈ E).card) hsub
        have htot : ∑ v : Fin n, (K.filter fun E => v ∈ E).card = 3 * K.card := by
          calc ∑ v : Fin n, (K.filter fun E => v ∈ E).card
              = ∑ v : Fin n, ∑ E ∈ K, if v ∈ E then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
            _ = ∑ E ∈ K, ∑ v : Fin n, if v ∈ E then 1 else 0 := sum_comm
            _ = ∑ E ∈ K, E.card := sum_congr rfl fun E _ => by rw [← card_filter]; simp
            _ = ∑ _E ∈ K, 3 := sum_congr rfl unif
            _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have her := add_sum_erase (univ : Finset (Fin n)) (fun v => (K.filter fun E => v ∈ E).card) (mem_univ vstar)
        dsimp only [m, Sstar] at hle1 ⊢; omega
      have hsplit_star : ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
          m * m + ∑ B ∈ Sstar, ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card := by
        have h1 : ∀ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
            m + ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card := fun B hB =>
          (add_sum_erase B (fun v => (K.filter fun E => v ∈ E).card) (mem_filter.mp hB).2).symm
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul]
      have hm_leK : m ≤ K.card := card_le_card (filter_subset _ _)
      have h1 : m * (D + 3) + m ≤ m * m + 3 * K.card := by omega
      have h2 : m * (D + 4) = m * (D + 3) + m := by ring
      omega
    have hK'_eq : (K.erase T).card = M_cap := by rw [card_erase_of_mem hTK]; omega
    change (Aset (K.erase T) T c v0).card ≤ (Aset (K.erase T) T c v1).card at ha01
    change (Aset (K.erase T) T c v1).card ≤ (Aset (K.erase T) T c v2).card at ha12
    exact checkN18_le45_sound checkN18_le45_ok ha01 ha12 h18_eq hd0 hd1 hd2 hm1 hm2
      (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val]; exact hstar_bd.trans (by omega))
      (by omega)

/-- **Zero-Boost Master `Fin 18` Closure**:
Any `3`-uniform linear hypergraph with `|K| <= 54`, max degree `<= 10`, and at most `45` triples
intersecting `D_{9+}(K) = {v | deg_K(v) >= 9}` is `18`-edge-colorable. -/
theorem close_k18_le54_hitD9_le45 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 54 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      (K.filter fun B => ∃ v ∈ B, 9 ≤ (K.filter fun E => v ∈ E).card).card ≤ 45 →
      ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle54 hKle unif linear hdeg10 hhit45
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg10 hhit45
    by_cases hle45 : M_cap + 1 ≤ 45
    · exact close_k18_le45 (M_cap + 1) K hle45 hKle unif linear hdeg10
    have hKeq : K.card = M_cap + 1 := by omega
    have hsp := card_filter_add_card_filter_not (s := K)
      (p := fun B => ∃ v ∈ B, 9 ≤ (K.filter fun E => v ∈ E).card)
    have hpos : 0 < (K.filter fun B => ¬ ∃ v ∈ B, 9 ≤ (K.filter fun E => v ∈ E).card).card := by omega
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    have hTK : T ∈ K := (mem_filter.mp hT).1
    have hTdeg8 : ∀ v ∈ T, (K.filter fun B => v ∈ B).card ≤ 8 := fun v hv => by
      by_contra hgt; exact (mem_filter.mp hT).2 ⟨v, hv, by omega⟩
    let K' := K.erase T
    have hK'_card : K'.card ≤ M_cap := by dsimp only [K']; rw [card_erase_of_mem hTK]; omega
    have hhit45' : (K'.filter fun B => ∃ v ∈ B, 9 ≤ (K'.filter fun E => v ∈ E).card).card ≤ 45 := by
      refine (card_le_card fun B hB => ?_).trans hhit45
      obtain ⟨hBK', v, hvB, hv9⟩ := mem_filter.mp hB
      have hle : (K'.filter fun E => v ∈ E).card ≤ (K.filter fun E => v ∈ E).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      exact mem_filter.mpr ⟨erase_subset _ _ hBK', v, hvB, by omega⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg10 v))
      hhit45'
    by_contra hfull
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTu⟩ := card_eq_three.mp (unif T hTK)
    let f : Fin n → ℕ := fun v => (Aset K' T c v).card
    have hex_ord : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧ f v0 ≤ f v1 ∧ f v1 ≤ f v2 := by
      by_cases h01 : f u0 ≤ f u1
      · by_cases h12 : f u1 ≤ f u2
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTu, h01, h12⟩
        · by_cases h02 : f u0 ≤ f u2
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, hTu.trans triple_swap23, h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, hTu.trans triple_rot2, by omega, h01⟩
      · by_cases h02 : f u0 ≤ f u2
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, hTu.trans triple_swap12, by omega, h02⟩
        · by_cases h12 : f u1 ≤ f u2
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, (hTu.trans triple_swap12).trans triple_swap23, h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, hTu.trans triple_rev, by omega, by omega⟩
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hex_ord
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hpb := k18_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, _, _, _, _, _, _, _, _, _, hlb_sum⟩
    have hU_le7 : ∀ v ∈ T, (U K' c v).card ≤ 7 := fun v hv => by
      rw [U_card_eq hc v]
      have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
      have := hTdeg8 v hv; omega
    have hd0 : (Aset K' T c v0).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU0_eq]; exact hU_le7 v0 hv0T
    have hd1 : (Aset K' T c v1).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU1_eq]; exact hU_le7 v1 hv1T
    have hd2 : (Aset K' T c v2).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU2_eq]; exact hU_le7 v2 hv2T
    have hK'_eq : (K.erase T).card = M_cap := by rw [card_erase_of_mem hTK]; omega
    change (Aset (K.erase T) T c v0).card ≤ (Aset (K.erase T) T c v1).card at ha01
    change (Aset (K.erase T) T c v1).card ≤ (Aset (K.erase T) T c v2).card at ha12
    exact checkN18_d7_54_sound checkN18_d7_54_ok ha01 ha12 h18_eq hd0 hd1 hd2 (by omega)

/-- For any `K'` inside a `19`-vertex set `U` with `|K'| >= 25`, `K'` has a `3`-matching. -/
private lemma exists_m3_u19_ge25 {U : Finset (Fin 22)} {K' : Finset (Finset (Fin 22))}
    (hU : U.card = 19)
    (hsub : ∀ A ∈ K', A ⊆ U)
    (unif : ∀ A ∈ K', A.card = 3)
    (linear : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (h25 : 25 ≤ K'.card) :
    ∃ A B C : Finset (Fin 22), A ∈ K' ∧ B ∈ K' ∧ C ∈ K' ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨A, hAK', m, hm1, hm2, _, hDm, _, hstar⟩ :=
    E19Wave7Finite.exists_min_hitCount_star (by omega : 2 ≤ 3) (U := U) (card_pos.mp (by omega))
      hsub unif linear
  have hm9 : m ≤ 9 := by rw [hU] at hm2; omega
  have hdisj := E19Wave7Finite.card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [unif A hAK']; omega))
  let K'' := K'.filter fun B => Disjoint A B
  have hK''_gt7 : 7 < K''.card := by
    have hhit_le : ((K'.erase A).filter fun B => (A ∩ B).Nonempty).card + 9 ≤ K'.card := by
      interval_cases m <;> omega
    dsimp only [K'']; omega
  let U' := U \ A
  have hU' : U'.card = 16 := by rw [card_sdiff_of_subset (hsub A hAK'), hU, unif A hAK']
  have hex2 : ∃ B ∈ K'', ∃ C ∈ K'', Disjoint B C := by
    by_contra hno2
    have hint : ∀ B ∈ K'', ∀ C ∈ K'', (B ∩ C).Nonempty := fun B hB C hC => by
      rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨B, hB, C, hC, hd⟩
    have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3)
      (W := U') (fun B hB => unif B (mem_filter.mp hB).1)
      (fun B hB x hx => mem_sdiff.mpr ⟨hsub B (mem_filter.mp hB).1 hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) hint
    rw [hU'] at hle; change K''.card ≤ max 7 ((16 - 1) / 2) at hle; omega
  obtain ⟨B, hB, C, hC, hBC⟩ := hex2
  exact ⟨A, B, C, hAK', (mem_filter.mp hB).1, (mem_filter.mp hC).1,
    (mem_filter.mp hB).2, (mem_filter.mp hC).2, hBC⟩

/-- HitCount bound for a triple `A` in `K` in terms of its vertex degrees. -/
private lemma hitCount_le_sum_deg_sub3 {K : Finset (Finset (Fin 22))} {A : Finset (Fin 22)}
    (hAK : A ∈ K) (unif : ∀ B ∈ K, B.card = 3)
    (linear : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) :
    ((K.erase A).filter fun B => (A ∩ B).Nonempty).card + 3 =
      ∑ v ∈ A, (K.filter fun B => v ∈ B).card := by
  exact E19Wave7Finite.hitCount_add_r_eq_sum_deg unif linear hAK

/-- Degree bound inside a subset `U` of size `19`: every vertex has degree `<= 9`. -/
private lemma deg_le_9_u19 {U : Finset (Fin 22)} {K' : Finset (Finset (Fin 22))}
    (hU : U.card = 19)
    (hsub : ∀ A ∈ K', A ⊆ U)
    (unif : ∀ A ∈ K', A.card = 3)
    (linear : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 22) : (K'.filter fun B => v ∈ B).card ≤ 9 := by
  let S := K'.filter fun B => v ∈ B
  by_cases hSne : S.Nonempty
  swap
  · change S.card ≤ 9; rw [not_nonempty_iff_eq_empty.mp hSne]; simp
  obtain ⟨B₀, hB₀⟩ := hSne
  have hvU : v ∈ U := hsub B₀ (mem_filter.mp hB₀).1 (mem_filter.mp hB₀).2
  have hpw : (S : Set (Finset (Fin 22))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub2 : ({v, w} : Finset (Fin 22)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
    have hle := (card_le_card hsub2).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
  have hsubU : S.biUnion (fun B => B.erase v) ⊆ U.erase v := by
    intro w hw; obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, hsub B (mem_filter.mp hB).1 (erase_subset _ _ hwB)⟩
  have hsum : ∑ B ∈ S, (B.erase v).card = S.card * 2 := by
    calc ∑ B ∈ S, (B.erase v).card = ∑ _B ∈ S, 2 :=
          sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (mem_filter.mp hB).1]
      _ = S.card * 2 := by simp
  have hle := card_le_card hsubU
  rw [card_biUnion hpw, hsum, card_erase_of_mem hvU, hU] at hle
  change S.card ≤ 9; omega

/-- A vertex `w` of degree `10` on `Fin 22` is paired with `20` of the `21` other vertices (misses `<= 1`). -/
private lemma deg10_neighbors_card {K : Finset (Finset (Fin 22))} {w : Fin 22}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hw10 : (K.filter fun B => w ∈ B).card = 10) :
    ((K.filter fun B => w ∈ B).biUnion fun B => B.erase w).card = 20 := by
  let S := K.filter fun B => w ∈ B
  have hpw : (S : Set (Finset (Fin 22))).PairwiseDisjoint (fun B => B.erase w) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    have hsub : ({w, u} : Finset (Fin 22)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
    have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
  rw [card_biUnion hpw]
  calc ∑ B ∈ S, (B.erase w).card = ∑ _B ∈ S, 2 :=
        sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (mem_filter.mp hB).1]
    _ = 20 := by rw [sum_const, smul_eq_mul, hw10]

/-- Therefore, for any `w` with `deg_K(w) = 10` and any set `S ⊆ univ.erase w`, at least `S.card - 1`
vertices of `S` share a triple of `K` with `w`. -/
private lemma deg10_paired_in_subset {K : Finset (Finset (Fin 22))} {w : Fin 22} {S : Finset (Fin 22)}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hw10 : (K.filter fun B => w ∈ B).card = 10)
    (hwS : w ∉ S) :
    S.card - 1 ≤ (S.filter fun u => ∃ B ∈ K, w ∈ B ∧ u ∈ B).card := by
  let N := (K.filter fun B => w ∈ B).biUnion fun B => B.erase w
  have hN20 : N.card = 20 := deg10_neighbors_card unif linear hw10
  have hNsub : N ⊆ (univ : Finset (Fin 22)).erase w := by
    intro u hu; obtain ⟨_, _, hu'⟩ := mem_biUnion.mp hu; exact mem_erase.mpr ⟨(mem_erase.mp hu').1, mem_univ u⟩
  have hmiss : (((univ : Finset (Fin 22)).erase w) \ N).card = 1 := by
    rw [card_sdiff_of_subset hNsub, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin, hN20]
  have hsub_miss : S \ (S.filter fun u => ∃ B ∈ K, w ∈ B ∧ u ∈ B) ⊆ ((univ : Finset (Fin 22)).erase w) \ N := by
    intro u hu
    obtain ⟨huS, hnot⟩ := mem_sdiff.mp hu
    have huw : u ≠ w := fun h => hwS (h ▸ huS)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨huw, mem_univ u⟩, fun huN => ?_⟩
    obtain ⟨B, hB, huB⟩ := mem_biUnion.mp huN
    exact hnot (mem_filter.mpr ⟨huS, B, (mem_filter.mp hB).1, (mem_filter.mp hB).2, (mem_erase.mp huB).2⟩)
  have hle := card_le_card hsub_miss
  rw [hmiss, card_sdiff_of_subset (filter_subset _ _)] at hle
  omega


-- =========================================================================
-- Part 2: Lexicographic 1-Swap `4`-Matching Peel for `n = 22`, `|K| = 72`
-- =========================================================================

/-- Any `3`-uniform linear hypergraph `K` on `Fin 22` with `53 <= |K|` has a `4`-matching. -/
private lemma exists_m4_n22_ge53 {K : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h53 : 53 ≤ K.card) :
    ∃ M : Finset (Finset (Fin 22)), M ⊆ K ∧ M.card = 4 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < K.card)
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  let K' := K.filter fun B => Disjoint A₀ B
  have hdisj := E19Wave7Finite.card_disjoint_add_hitCount hA₀ (card_pos.mp (by rw [unif A₀ hA₀]; omega))
  have hhit := hitCount_le_sum_deg_sub3 hA₀ unif linear
  have hsum : ∑ v ∈ A₀, (K.filter fun B => v ∈ B).card ≤ 30 := by
    calc _ ≤ ∑ _v ∈ A₀, 10 := sum_le_sum fun v _ => hdeg10 v
      _ = 30 := by rw [sum_const, smul_eq_mul, unif A₀ hA₀]
  have hK'25 : 25 ≤ K'.card := by dsimp only [K']; omega
  let U := (univ : Finset (Fin 22)) \ A₀
  have hU : U.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₀ hA₀]
  have hsubU : ∀ B ∈ K', B ⊆ U := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  obtain ⟨B, C, D, hB', hC', hD', hBC, hBD, hCD⟩ := exists_m3_u19_ge25 hU hsubU
    (fun B hB => unif B (mem_filter.mp hB).1)
    (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) hK'25
  have hBK := (mem_filter.mp hB').1; have hA₀B := (mem_filter.mp hB').2
  have hCK := (mem_filter.mp hC').1; have hA₀C := (mem_filter.mp hC').2
  have hDK := (mem_filter.mp hD').1; have hA₀D := (mem_filter.mp hD').2
  have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M : Finset (Finset (Fin 22)) := {A₀, B, C, D}
  refine ⟨M, insert_subset hA₀ (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK))), ?_, ?_⟩
  · dsimp only [M]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_d C D hCK hCD]
    · simp [hne_d B C hBK hBC, hne_d B D hBK hBD]
    · simp [hne_d A₀ B hA₀ hA₀B, hne_d A₀ C hA₀ hA₀C, hne_d A₀ D hA₀ hA₀D]
  · intro X hX Y hY hne
    simp only [M, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₀B
    · exact hA₀C
    · exact hA₀D
    · exact hA₀B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hBD
    · exact hA₀C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
    · exact hCD
    · exact hA₀D.symm
    · exact hBD.symm
    · exact hCD.symm
    · exact (hne rfl).elim

/-- Helper: vertex-cover cardinality of a matching `M` intersected with a vertex set `S`. -/
private lemma card_biUnion_inter_eq_sum {M : Finset (Finset (Fin 22))} {S : Finset (Fin 22)}
    (hdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    ((M.biUnion id) ∩ S).card = ∑ E ∈ M, (E ∩ S).card := by
  have heq : (M.biUnion id) ∩ S = M.biUnion (fun E => E ∩ S) := by
    ext x; simp only [mem_inter, mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨E, hEM, hxE⟩, hxS⟩ => ⟨E, hEM, hxE, hxS⟩, fun ⟨E, hEM, hxE, hxS⟩ => ⟨⟨E, hEM, hxE⟩, hxS⟩⟩
  have hpw : (M : Set (Finset (Fin 22))).PairwiseDisjoint (fun E => E ∩ S) := fun E₁ h1 E₂ h2 hne =>
    (hdisj E₁ h1 E₂ h2 hne).mono inter_subset_left inter_subset_left
  rw [heq, card_biUnion hpw]

/-- Helper: 1-swap degree bound for a vertex `v` outside `V(M)` when every edge through `v`
cannot hit `<= 1` edge of `Bad ⊆ M` and avoid `M \ Bad`. -/
private lemma deg_le_of_no_single_hit_bad {K M Bad : Finset (Finset (Fin 22))} {v : Fin 22}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMsub : M ⊆ K) (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hBadSub : Bad ⊆ M) (hv_notM : v ∉ M.biUnion id)
    (hno_swap : ∀ F ∈ K, v ∈ F →
      ((F.erase v) ∩ ((M \ Bad).biUnion id)).Nonempty ∨
      2 ≤ (Bad.filter fun E => (F ∩ E).Nonempty).card) :
    (K.filter fun F => v ∈ F).card ≤
      3 * (M \ Bad).card + (if Bad.card ≤ 1 then 0 else (3 * Bad.card) / 2) := by
  let Sv := K.filter fun F => v ∈ F
  let GoodV := (M \ Bad).biUnion id
  let BadV := Bad.biUnion id
  let S_hit := Sv.filter fun F => ((F.erase v) ∩ GoodV).Nonempty
  let S_pair := Sv.filter fun F => ¬ ((F.erase v) ∩ GoodV).Nonempty
  have hsp := card_filter_add_card_filter_not (s := Sv) (p := fun F => ((F.erase v) ∩ GoodV).Nonempty)
  have hpw_v : (Sv : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) := by
    intro F₁ h1 F₂ h2 hne
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    have hsub : ({v, u} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
    have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
  have hGoodV_card : GoodV.card = 3 * (M \ Bad).card := by
    have hpwG : ((M \ Bad : Finset (Finset (Fin 22))) : Set (Finset (Fin 22))).PairwiseDisjoint id :=
      fun A hA B hB hne => hMdisj A (sdiff_subset hA) B (sdiff_subset hB) hne
    dsimp only [GoodV]; rw [card_biUnion hpwG]
    calc ∑ A ∈ M \ Bad, A.card = ∑ _A ∈ M \ Bad, 3 := sum_congr rfl fun A hA => unif A (hMsub (sdiff_subset hA))
      _ = 3 * (M \ Bad).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hShit_le : S_hit.card ≤ 3 * (M \ Bad).card := by
    have hex : ∀ F : {x // x ∈ S_hit}, ∃ u : {x // x ∈ GoodV}, u.1 ∈ F.1.erase v := by
      intro F; obtain ⟨u, hu⟩ := (mem_filter.mp F.2).2
      exact ⟨⟨u, (mem_inter.mp hu).2⟩, (mem_inter.mp hu).1⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro F₁ F₂ heq; by_contra hne
      have hdisj := hpw_v (mem_filter.mp F₁.2).1 (mem_filter.mp F₂.2).1 (fun e => hne (Subtype.ext e))
      exact disjoint_left.mp hdisj (hf F₁) (heq ▸ hf F₂)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; omega
  have hSpair_le : S_pair.card ≤ if Bad.card ≤ 1 then 0 else (3 * Bad.card) / 2 := by
    by_cases hB1 : Bad.card ≤ 1
    · rw [if_pos hB1]
      have hemp : S_pair = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun F hF => ?_
        have h2 := (hno_swap F (mem_filter.mp (mem_filter.mp hF).1).1 (mem_filter.mp (mem_filter.mp hF).1).2).resolve_left
          (mem_filter.mp hF).2
        have hle := card_le_card (filter_subset (fun E => (F ∩ E).Nonempty) Bad)
        omega
      rw [hemp]; simp
    · rw [if_neg hB1]
      have hsub_BadV : S_pair.biUnion (fun F => F.erase v) ⊆ BadV := by
        intro u hu
        obtain ⟨F, hF, huF⟩ := mem_biUnion.mp hu
        have hFK := (mem_filter.mp (mem_filter.mp hF).1).1
        have hvF := (mem_filter.mp (mem_filter.mp hF).1).2
        have h2 := (hno_swap F hFK hvF).resolve_left (mem_filter.mp hF).2
        obtain ⟨E₁, hE₁, E₂, hE₂, h12⟩ := one_lt_card.mp (by omega : 1 < (Bad.filter fun E => (F ∩ E).Nonempty).card)
        obtain ⟨x1, hx1⟩ := (mem_filter.mp hE₁).2
        obtain ⟨x2, hx2⟩ := (mem_filter.mp hE₂).2
        have hx1_ne_v : x1 ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨E₁, hBadSub (mem_filter.mp hE₁).1, h ▸ (mem_inter.mp hx1).2⟩)
        have hx2_ne_v : x2 ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨E₂, hBadSub (mem_filter.mp hE₂).1, h ▸ (mem_inter.mp hx2).2⟩)
        have hx12 : x1 ≠ x2 := fun h =>
          disjoint_left.mp (hMdisj E₁ (hBadSub (mem_filter.mp hE₁).1) E₂ (hBadSub (mem_filter.mp hE₂).1) h12)
            (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hx2).2)
        have hF_er_eq : F.erase v = {x1, x2} := by
          have hsub2 : ({x1, x2} : Finset (Fin 22)) ⊆ F.erase v :=
            insert_subset (mem_erase.mpr ⟨hx1_ne_v, (mem_inter.mp hx1).1⟩)
              (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx2_ne_v, (mem_inter.mp hx2).1⟩))
          exact (eq_of_subset_of_card_le hsub2 (by rw [card_erase_of_mem hvF, unif F hFK, card_pair hx12])).symm
        rw [hF_er_eq, mem_insert, mem_singleton] at huF
        rcases huF with rfl | rfl
        · exact mem_biUnion.mpr ⟨E₁, (mem_filter.mp hE₁).1, (mem_inter.mp hx1).2⟩
        · exact mem_biUnion.mpr ⟨E₂, (mem_filter.mp hE₂).1, (mem_inter.mp hx2).2⟩
      have hpw_sp : (S_pair : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) :=
        fun F₁ h1 F₂ h2 hne => hpw_v (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
      have hsum : ∑ F ∈ S_pair, (F.erase v).card = 2 * S_pair.card := by
        calc _ = ∑ _F ∈ S_pair, 2 := sum_congr rfl fun F hF =>
              by rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hF).1).2, unif F (mem_filter.mp (mem_filter.mp hF).1).1]
          _ = 2 * S_pair.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hBadV_card : BadV.card = 3 * Bad.card := by
        have hpwB : (Bad : Set (Finset (Fin 22))).PairwiseDisjoint id :=
          fun A hA B hB hne => hMdisj A (hBadSub hA) B (hBadSub hB) hne
        dsimp only [BadV]; rw [card_biUnion hpwB]
        calc ∑ A ∈ Bad, A.card = ∑ _A ∈ Bad, 3 := sum_congr rfl fun A hA => unif A (hMsub (hBadSub hA))
          _ = 3 * Bad.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle := card_le_card hsub_BadV
      rw [card_biUnion hpw_sp, hsum, hBadV_card] at hle; omega
  change Sv.card ≤ _
  change S_hit.card + S_pair.card = Sv.card at hsp
  omega

/-- **Lexicographic 1-Swap `4`-Matching Theorem on `Fin 22`**:
For any `3`-uniform linear `K` on `Fin 22` with `53 <= |K|`, a `4`-matching `M ⊆ K` maximizing
`100 * |V(M) ∩ D_9(K)| + |V(M) ∩ D_{10}(K)|` satisfies the four exact 1-swap constraints. -/
private lemma exists_m4_lex_opt_n22 {K : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h53 : 53 ≤ K.card) :
    let A := (univ : Finset (Fin 22)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    let B := (univ : Finset (Fin 22)).filter fun v => (K.filter fun E => v ∈ E).card = 9
    ∃ M : Finset (Finset (Fin 22)),
      M ⊆ K ∧ M.card = 4 ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
      ∃ m0 m1 m2 m3 : ℕ,
        m0 + m1 + m2 + m3 = 4 ∧
        ((M.biUnion id) ∩ B).card = m1 + 2 * m2 + 3 * m3 ∧
        (((M.biUnion id) ∩ A).card < A.card → m0 ≤ ((M.biUnion id) ∩ A).card) ∧
        (((M.biUnion id) ∩ B).card < B.card →
          m0 ≤ 2 ∧
          (m0 = 2 → B.card - ((M.biUnion id) ∩ B).card ≤ 3) ∧
          (0 < m0 + m1 → B.card - ((M.biUnion id) ∩ B).card ≤ 4 + 3 * (m2 + m3))) := by
  intro A B
  let AllM4 := (K.powersetCard 4).filter fun M => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
  have hAll_ne : AllM4.Nonempty := by
    obtain ⟨M₀, hsub, hcard, hdisj⟩ := exists_m4_n22_ge53 unif linear h53
    exact ⟨M₀, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, hdisj⟩⟩
  let sc : Finset (Finset (Fin 22)) → ℕ := fun M =>
    100 * ((M.biUnion id) ∩ B).card + ((M.biUnion id) ∩ A).card
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image AllM4 sc hAll_ne
  have hMsub : M ⊆ K := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).1
  have hMcard : M.card = 4 := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).2
  have hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F := (mem_filter.mp hM_mem).2
  let M0 := M.filter fun E => (E ∩ B).card = 0
  let M1 := M.filter fun E => (E ∩ B).card = 1
  let M2 := M.filter fun E => (E ∩ B).card = 2
  let M3 := M.filter fun E => (E ∩ B).card = 3
  have hM_part : M = M0 ∪ M1 ∪ M2 ∪ M3 := by
    ext E; simp only [M0, M1, M2, M3, mem_union, mem_filter]
    constructor
    · intro hEM
      have hle : (E ∩ B).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E (hMsub hEM)])
      interval_cases (E ∩ B).card <;> simp [hEM]
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hdisj_Mj : ∀ i j : ℕ, i ≠ j →
      Disjoint (M.filter fun E => (E ∩ B).card = i) (M.filter fun E => (E ∩ B).card = j) := fun i j hij =>
    disjoint_left.mpr fun E h1 h2 => hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hm_sum : M0.card + M1.card + M2.card + M3.card = 4 := by
    have hc := congrArg card hM_part
    rw [hMcard,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_Mj 0 3 (by omega), hdisj_Mj 1 3 (by omega)⟩, hdisj_Mj 2 3 (by omega)⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_Mj 0 2 (by omega), hdisj_Mj 1 2 (by omega)⟩),
        card_union_of_disjoint (hdisj_Mj 0 1 (by omega))] at hc
    change 4 = M0.card + M1.card + M2.card + M3.card at hc
    omega
  have htB_eq : ((M.biUnion id) ∩ B).card = M1.card + 2 * M2.card + 3 * M3.card := by
    rw [card_biUnion_inter_eq_sum hMdisj, hM_part,
        sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_Mj 0 3 (by omega), hdisj_Mj 1 3 (by omega)⟩, hdisj_Mj 2 3 (by omega)⟩),
        sum_union (disjoint_union_left.mpr ⟨hdisj_Mj 0 2 (by omega), hdisj_Mj 1 2 (by omega)⟩),
        sum_union (hdisj_Mj 0 1 (by omega))]
    have s0 : ∑ E ∈ M0, (E ∩ B).card = 0 := sum_eq_zero fun E hE => (mem_filter.mp hE).2
    have s1 : ∑ E ∈ M1, (E ∩ B).card = M1.card := by
      calc _ = ∑ _E ∈ M1, 1 := sum_congr rfl fun E hE => (mem_filter.mp hE).2
        _ = M1.card := by simp
    have s2 : ∑ E ∈ M2, (E ∩ B).card = 2 * M2.card := by
      calc _ = ∑ _E ∈ M2, 2 := sum_congr rfl fun E hE => (mem_filter.mp hE).2
        _ = 2 * M2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s3 : ∑ E ∈ M3, (E ∩ B).card = 3 * M3.card := by
      calc _ = ∑ _E ∈ M3, 3 := sum_congr rfl fun E hE => (mem_filter.mp hE).2
        _ = 3 * M3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change (∑ E ∈ M0, (E ∩ B).card) + (∑ E ∈ M1, (E ∩ B).card) + (∑ E ∈ M2, (E ∩ B).card) + (∑ E ∈ M3, (E ∩ B).card) =
      M1.card + 2 * M2.card + 3 * M3.card
    omega
  -- Core 1-swap helper: replacing `E ∈ M` by `F ∈ K \ M` disjoint from `M.erase E` cannot strictly increase `sc`.
  have hswap : ∀ E ∈ M, ∀ F ∈ K, F ∉ M → (∀ G ∈ M.erase E, Disjoint F G) →
      100 * (F ∩ B).card + (F ∩ A).card ≤ 100 * (E ∩ B).card + (E ∩ A).card := by
    intro E hEM F hFK hFM hFdisj
    let M' := insert F (M.erase E)
    have hM'sub : M' ⊆ K := insert_subset hFK ((erase_subset _ _).trans hMsub)
    have hF_not_er : F ∉ M.erase E := fun h => hFM (erase_subset _ _ h)
    have hM'card : M'.card = 4 := by rw [card_insert_of_notMem hF_not_er, card_erase_of_mem hEM, hMcard]
    have hM'disj : ∀ X ∈ M', ∀ Y ∈ M', X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hne
      rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
      · exact (hne rfl).elim
      · exact hFdisj Y hY'
      · exact (hFdisj X hX').symm
      · exact hMdisj X (erase_subset _ _ hX') Y (erase_subset _ _ hY') hne
    have hM'mem : M' ∈ AllM4 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hM'sub, hM'card⟩, hM'disj⟩
    have hle := hM_max M' hM'mem
    dsimp only [sc] at hle
    rw [card_biUnion_inter_eq_sum hM'disj, card_biUnion_inter_eq_sum hM'disj,
        card_biUnion_inter_eq_sum hMdisj, card_biUnion_inter_eq_sum hMdisj] at hle
    dsimp only [M'] at hle
    rw [sum_insert hF_not_er, sum_insert hF_not_er, ← add_sum_erase M _ hEM, ← add_sum_erase M _ hEM] at hle
    omega
  refine ⟨M, hMsub, hMcard, hMdisj, M0.card, M1.card, M2.card, M3.card, hm_sum, htB_eq, ?_, ?_⟩
  · -- Property 1: `tA < a → m0 ≤ tA`
    intro hRA_pos
    let M00 := M0.filter fun E => (E ∩ A).card = 0
    have hM00_diff : M0.card - M00.card ≤ ((M.biUnion id) ∩ A).card := by
      rw [card_biUnion_inter_eq_sum hMdisj]
      have hsub_M : M0 \ M00 ⊆ M := sdiff_subset.trans (filter_subset _ _)
      have hge1 : ∀ E ∈ M0 \ M00, 1 ≤ (E ∩ A).card := fun E hE => by
        have hne0 : (E ∩ A).card ≠ 0 := fun h0 => (mem_sdiff.mp hE).2 (mem_filter.mpr ⟨(mem_sdiff.mp hE).1, h0⟩)
        omega
      calc M0.card - M00.card = (M0 \ M00).card := (card_sdiff_of_subset (filter_subset _ _)).symm
        _ = ∑ _E ∈ M0 \ M00, 1 := by simp
        _ ≤ ∑ E ∈ M0 \ M00, (E ∩ A).card := sum_le_sum hge1
        _ ≤ ∑ E ∈ M, (E ∩ A).card := sum_le_sum_of_subset hsub_M
    by_cases hM00_empty : M00 = ∅
    · rw [hM00_empty, card_empty] at hM00_diff; omega
    exfalso
    obtain ⟨E₀, hE₀⟩ := nonempty_iff_ne_empty.mpr hM00_empty
    have hRA_card : 0 < (A \ M.biUnion id).card := by
      have hsd := card_sdiff_add_card_inter A (M.biUnion id)
      rw [inter_comm] at hsd; omega
    obtain ⟨v, hv⟩ := card_pos.mp hRA_card
    have hvA := (mem_sdiff.mp hv).1; have hv_notM := (mem_sdiff.mp hv).2
    have hv10 : (K.filter fun F => v ∈ F).card = 10 := (mem_filter.mp hvA).2
    have hno_swap : ∀ F ∈ K, v ∈ F →
        ((F.erase v) ∩ ((M \ M00).biUnion id)).Nonempty ∨
        2 ≤ (M00.filter fun E => (F ∩ E).Nonempty).card := by
      intro F hFK hvF
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨hnoG, hlt2⟩
      have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
      have hFA_pos : 1 ≤ (F ∩ A).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, hvA⟩⟩
      have hF_disj_G : ∀ G ∈ M \ M00, Disjoint F G := fun G hG => disjoint_left.mpr fun x hxF hxG => by
        have hxv : x ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hxG⟩)
        exact notMem_empty x (hnoG ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxF⟩, mem_biUnion.mpr ⟨G, hG, hxG⟩⟩)
      have hhitB := M00.filter fun E => (F ∩ E).Nonempty
      by_cases hhit_ne : (M00.filter fun E => (F ∩ E).Nonempty).Nonempty
      · obtain ⟨E, hE⟩ := hhit_ne
        have hEM00 := (mem_filter.mp hE).1
        have hEM0 := (mem_filter.mp hEM00).1
        have hEM := (mem_filter.mp hEM0).1
        have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG => by
          by_cases hGM00 : G ∈ M00
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            have hGhit : G ∈ M00.filter fun X => (F ∩ X).Nonempty :=
              mem_filter.mpr ⟨hGM00, nonempty_iff_ne_empty.mpr hne⟩
            have h2 : ({E, G} : Finset (Finset (Fin 22))) ⊆ M00.filter fun X => (F ∩ X).Nonempty :=
              insert_subset hE (singleton_subset_iff.mpr hGhit)
            have hle := card_le_card h2; rw [card_pair (mem_erase.mp hG).1.symm] at hle; omega
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM00⟩)
        have hle := hswap E hEM F hFK hFM hFdisj
        rw [(mem_filter.mp hEM0).2, (mem_filter.mp hEM00).2] at hle; omega
      · have hE₀M0 := (mem_filter.mp hE₀).1
        have hE₀M := (mem_filter.mp hE₀M0).1
        have hFdisj : ∀ G ∈ M.erase E₀, Disjoint F G := fun G hG => by
          by_cases hGM00 : G ∈ M00
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            exact hhit_ne ⟨G, mem_filter.mpr ⟨hGM00, nonempty_iff_ne_empty.mpr hne⟩⟩
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM00⟩)
        have hle := hswap E₀ hE₀M F hFK hFM hFdisj
        rw [(mem_filter.mp hE₀M0).2, (mem_filter.mp hE₀).2] at hle; omega
    have hM00_sub_M : M00 ⊆ M := (filter_subset _ _).trans (filter_subset _ _)
    have hbd := deg_le_of_no_single_hit_bad unif linear hMsub hMdisj hM00_sub_M hv_notM hno_swap
    have hdiff_card : (M \ M00).card = 4 - M00.card := by rw [card_sdiff_of_subset hM00_sub_M, hMcard]
    have hM00_pos : 1 ≤ M00.card := card_pos.mpr ⟨E₀, hE₀⟩
    have hM00_le4 : M00.card ≤ 4 := (card_le_card hM00_sub_M).trans (by omega)
    rw [hv10, hdiff_card] at hbd
    split_ifs at hbd <;> omega
  · -- Properties 2, 3, 4 for `RB > 0`
    intro hRB_pos
    let RB := B \ M.biUnion id
    have hRB_eq : RB.card = B.card - ((M.biUnion id) ∩ B).card := by
      have hsd := card_sdiff_add_card_inter B (M.biUnion id)
      dsimp only [RB]; rw [inter_comm] at hsd; omega
    have hRB_ne : RB.Nonempty := card_pos.mp (by omega)
    have hno_swap_M0 : M0.Nonempty → ∀ v ∈ RB, ∀ F ∈ K, v ∈ F →
        ((F.erase v) ∩ ((M \ M0).biUnion id)).Nonempty ∨
        2 ≤ (M0.filter fun E => (F ∩ E).Nonempty).card := by
      intro hM0_ne v hvRB F hFK hvF
      have hvB := (mem_sdiff.mp hvRB).1; have hv_notM := (mem_sdiff.mp hvRB).2
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨hnoG, hlt2⟩
      have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
      have hFB_pos : 1 ≤ (F ∩ B).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, hvB⟩⟩
      have hF_disj_G : ∀ G ∈ M \ M0, Disjoint F G := fun G hG => disjoint_left.mpr fun x hxF hxG => by
        have hxv : x ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hxG⟩)
        exact notMem_empty x (hnoG ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxF⟩, mem_biUnion.mpr ⟨G, hG, hxG⟩⟩)
      by_cases hhit_ne : (M0.filter fun E => (F ∩ E).Nonempty).Nonempty
      · obtain ⟨E, hE⟩ := hhit_ne
        have hEM0 := (mem_filter.mp hE).1; have hEM := (mem_filter.mp hEM0).1
        have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG => by
          by_cases hGM0 : G ∈ M0
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            have hGhit : G ∈ M0.filter fun X => (F ∩ X).Nonempty :=
              mem_filter.mpr ⟨hGM0, nonempty_iff_ne_empty.mpr hne⟩
            have h2 : ({E, G} : Finset (Finset (Fin 22))) ⊆ M0.filter fun X => (F ∩ X).Nonempty :=
              insert_subset hE (singleton_subset_iff.mpr hGhit)
            have hle := card_le_card h2; rw [card_pair (mem_erase.mp hG).1.symm] at hle; omega
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
        have hle := hswap E hEM F hFK hFM hFdisj
        have hEA_le3 : (E ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E (hMsub hEM)])
        rw [(mem_filter.mp hEM0).2] at hle; omega
      · obtain ⟨E₀, hE₀⟩ := hM0_ne
        have hE₀M := (mem_filter.mp hE₀).1
        have hFdisj : ∀ G ∈ M.erase E₀, Disjoint F G := fun G hG => by
          by_cases hGM0 : G ∈ M0
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            exact hhit_ne ⟨G, mem_filter.mpr ⟨hGM0, nonempty_iff_ne_empty.mpr hne⟩⟩
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
        have hle := hswap E₀ hE₀M F hFK hFM hFdisj
        have hEA_le3 : (E₀ ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E₀ (hMsub hE₀M)])
        rw [(mem_filter.mp hE₀).2] at hle; omega
    refine ⟨?_, ?_, ?_⟩
    · -- Property 2: `m0 <= 2`
      by_contra hgt2
      have hM0_ne : M0.Nonempty := card_pos.mp (by omega)
      obtain ⟨v, hvRB⟩ := hRB_ne
      have hv9 : (K.filter fun F => v ∈ F).card = 9 := (mem_filter.mp (mem_sdiff.mp hvRB).1).2
      have hbd := deg_le_of_no_single_hit_bad unif linear hMsub hMdisj (filter_subset _ _)
        (mem_sdiff.mp hvRB).2 (hno_swap_M0 hM0_ne v hvRB)
      have hdiff_card : (M \ M0).card = 4 - M0.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
      have hM0_le4 : M0.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
      rw [hv9, hdiff_card] at hbd
      change 9 ≤ 3 * (4 - M0.card) + (if M0.card ≤ 1 then 0 else 3 * M0.card / 2) at hbd
      split_ifs at hbd <;> omega
    · -- Property 3: `m0 = 2 -> RB <= 3`
      intro hm0_2
      rw [← hRB_eq]
      obtain ⟨E₁, E₂, hE12, hM0_eq⟩ := card_eq_two.mp hm0_2
      have hE₁M0 : E₁ ∈ M0 := hM0_eq ▸ by simp
      have hE₂M0 : E₂ ∈ M0 := hM0_eq ▸ by simp
      have hE₁M : E₁ ∈ M := (mem_filter.mp hE₁M0).1
      have hE₂M : E₂ ∈ M := (mem_filter.mp hE₂M0).1
      have hE₁E₂_disj : Disjoint E₁ E₂ := hMdisj E₁ hE₁M E₂ hE₂M hE12
      let GoodV := (M \ M0).biUnion id
      have hGoodV_card : GoodV.card = 6 := by
        have hpwG : ((M \ M0 : Finset (Finset (Fin 22))) : Set (Finset (Fin 22))).PairwiseDisjoint id :=
          fun X hX Y hY hne => hMdisj X (sdiff_subset hX) Y (sdiff_subset hY) hne
        dsimp only [GoodV]; rw [card_biUnion hpwG]
        have hdcard : (M \ M0).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard, hm0_2]
        calc ∑ X ∈ M \ M0, X.card = ∑ _X ∈ M \ M0, 3 := sum_congr rfl fun X hX => unif X (hMsub (sdiff_subset hX))
          _ = 6 := by rw [sum_const, smul_eq_mul, hdcard]
      let Pset : Fin 22 → Finset (Finset (Fin 22)) := fun v =>
        (K.filter fun F => v ∈ F).filter fun F => ¬ ((F.erase v) ∩ GoodV).Nonempty
      have hPset_ge3 : ∀ v ∈ RB, 3 ≤ (Pset v).card := by
        intro v hvRB
        let Sv := K.filter fun F => v ∈ F
        have hv9 : Sv.card = 9 := (mem_filter.mp (mem_sdiff.mp hvRB).1).2
        have hpw_v : (Sv : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) := by
          intro F₁ h1 F₂ h2 hne
          refine disjoint_left.mpr fun u hu1 hu2 => ?_
          have hsub : ({v, u} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
          have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
          rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
        let Shit := Sv.filter fun F => ((F.erase v) ∩ GoodV).Nonempty
        have hShit_le6 : Shit.card ≤ 6 := by
          have hex : ∀ F : {x // x ∈ Shit}, ∃ u : {x // x ∈ GoodV}, u.1 ∈ F.1.erase v := by
            intro F; obtain ⟨u, hu⟩ := (mem_filter.mp F.2).2
            exact ⟨⟨u, (mem_inter.mp hu).2⟩, (mem_inter.mp hu).1⟩
          choose f hf using hex
          have hinj : Function.Injective f := by
            intro F₁ F₂ heq; by_contra hne
            have hdisj := hpw_v (mem_filter.mp F₁.2).1 (mem_filter.mp F₂.2).1 (fun e => hne (Subtype.ext e))
            exact disjoint_left.mp hdisj (hf F₁) (heq ▸ hf F₂)
          have hle := Fintype.card_le_of_injective f hinj
          simp only [Fintype.card_coe] at hle; omega
        have hsp := card_filter_add_card_filter_not (s := Sv) (p := fun F => ((F.erase v) ∩ GoodV).Nonempty)
        change Shit.card + (Pset v).card = Sv.card at hsp; omega
      have hPset_hits : ∀ v ∈ RB, ∀ F ∈ Pset v, (F ∩ E₁).Nonempty ∧ (F ∩ E₂).Nonempty := by
        intro v hvRB F hFP
        have hFK := (mem_filter.mp (mem_filter.mp hFP).1).1
        have hvF := (mem_filter.mp (mem_filter.mp hFP).1).2
        have h2 := (hno_swap_M0 ⟨E₁, hE₁M0⟩ v hvRB F hFK hvF).resolve_left (mem_filter.mp hFP).2
        have hsub : M0.filter (fun E => (F ∩ E).Nonempty) ⊆ M0 := filter_subset _ _
        have heq := eq_of_subset_of_card_le hsub (by omega)
        have h1 : E₁ ∈ M0.filter (fun E => (F ∩ E).Nonempty) := heq.symm ▸ hE₁M0
        have h2' : E₂ ∈ M0.filter (fun E => (F ∩ E).Nonempty) := heq.symm ▸ hE₂M0
        exact ⟨(mem_filter.mp h1).2, (mem_filter.mp h2').2⟩
      have hPset_pw : (RB : Set (Fin 22)).PairwiseDisjoint Pset := by
        intro v₁ hv1 v₂ hv2 hne
        refine disjoint_left.mpr fun F hF1 hF2 => ?_
        have hFK := (mem_filter.mp (mem_filter.mp hF1).1).1
        have hv1F := (mem_filter.mp (mem_filter.mp hF1).1).2
        have hv2F := (mem_filter.mp (mem_filter.mp hF2).1).2
        obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := hPset_hits v₁ hv1 F hF1
        have hx1_notRB : x1 ∉ RB := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨E₁, hE₁M, (mem_inter.mp hx1).2⟩)
        have hx2_notRB : x2 ∉ RB := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨E₂, hE₂M, (mem_inter.mp hx2).2⟩)
        have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp hE₁E₂_disj (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hx2).2)
        have hsub4 : ({v₁, v₂, x1, x2} : Finset (Fin 22)) ⊆ F :=
          insert_subset hv1F (insert_subset hv2F (insert_subset (mem_inter.mp hx1).1 (singleton_subset_iff.mpr (mem_inter.mp hx2).1)))
        have h4 : ({v₁, v₂, x1, x2} : Finset (Fin 22)).card = 4 := by
          have hv1x1 : v₁ ≠ x1 := fun h => hx1_notRB (h ▸ hv1)
          have hv1x2 : v₁ ≠ x2 := fun h => hx2_notRB (h ▸ hv1)
          have hv2x1 : v₂ ≠ x1 := fun h => hx1_notRB (h ▸ hv2)
          have hv2x2 : v₂ ≠ x2 := fun h => hx2_notRB (h ▸ hv2)
          rw [card_insert_of_notMem (by simp [hne, hv1x1, hv1x2]),
              card_insert_of_notMem (by simp [hv2x1, hv2x2]), card_pair hx12]
        have hle := card_le_card hsub4; rw [h4, unif F hFK] at hle; omega
      let AllP := RB.biUnion Pset
      have hAllP_ge : 3 * RB.card ≤ AllP.card := by
        dsimp only [AllP]; rw [card_biUnion hPset_pw]
        calc 3 * RB.card = ∑ _v ∈ RB, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ RB, (Pset v).card := sum_le_sum hPset_ge3
      have hAllP_le9 : AllP.card ≤ 9 := by
        have hex : ∀ F : {x // x ∈ AllP}, ∃ p : {x // x ∈ E₁ ×ˢ E₂}, p.1.1 ∈ F.1 ∧ p.1.2 ∈ F.1 := by
          intro F
          obtain ⟨v, hvRB, hFP⟩ := mem_biUnion.mp F.2
          obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := hPset_hits v hvRB F.1 hFP
          exact ⟨⟨(x1, x2), mem_product.mpr ⟨(mem_inter.mp hx1).2, (mem_inter.mp hx2).2⟩⟩,
            (mem_inter.mp hx1).1, (mem_inter.mp hx2).1⟩
        choose f hf1 hf2 using hex
        have hinj : Function.Injective f := by
          intro F₁ F₂ heq; by_contra hne
          have hx12 : (f F₁).1.1 ≠ (f F₁).1.2 := fun h =>
            disjoint_left.mp hE₁E₂_disj (mem_product.mp (f F₁).2).1 (h ▸ (mem_product.mp (f F₁).2).2)
          have hF1K : F₁.1 ∈ K := by
            obtain ⟨_, _, hFP⟩ := mem_biUnion.mp F₁.2; exact (mem_filter.mp (mem_filter.mp hFP).1).1
          have hF2K : F₂.1 ∈ K := by
            obtain ⟨_, _, hFP⟩ := mem_biUnion.mp F₂.2; exact (mem_filter.mp (mem_filter.mp hFP).1).1
          have hsub : ({(f F₁).1.1, (f F₁).1.2} : Finset (Fin 22)) ⊆ F₁.1 ∩ F₂.1 :=
            insert_subset (mem_inter.mpr ⟨hf1 F₁, heq ▸ hf1 F₂⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hf2 F₁, heq ▸ hf2 F₂⟩))
          have hle := (card_le_card hsub).trans (linear F₁.1 hF1K F₂.1 hF2K (fun e => hne (Subtype.ext e)))
          rw [card_pair hx12] at hle; omega
        have hle := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_coe] at hle
        rw [card_product, unif E₁ (hMsub hE₁M), unif E₂ (hMsub hE₂M)] at hle; exact hle
      omega
    · -- Property 4: `0 < m0 + m1 -> RB <= 4 + 3 * (m2 + m3)`
      intro hm01_pos
      rw [← hRB_eq]
      obtain ⟨v, hvRB⟩ := hRB_ne
      have hvB := (mem_sdiff.mp hvRB).1; have hv_notM := (mem_sdiff.mp hvRB).2
      let Sv := K.filter fun F => v ∈ F
      have hv9 : Sv.card = 9 := (mem_filter.mp hvB).2
      have hpw_v : (Sv : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) := by
        intro F₁ h1 F₂ h2 hne
        refine disjoint_left.mpr fun u hu1 hu2 => ?_
        have hsub : ({v, u} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
        have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
      let Nv := Sv.biUnion (fun F => F.erase v)
      have hNv18 : Nv.card = 18 := by
        dsimp only [Nv]; rw [card_biUnion hpw_v]
        calc ∑ F ∈ Sv, (F.erase v).card = ∑ _F ∈ Sv, 2 :=
              sum_congr rfl fun F hF => by rw [card_erase_of_mem (mem_filter.mp hF).2, unif F (mem_filter.mp hF).1]
          _ = 18 := by rw [sum_const, smul_eq_mul, hv9]
      let HighV := (M2 ∪ M3).biUnion id
      have hHighV_card : HighV.card = 3 * (M2.card + M3.card) := by
        have hpwH : ((M2 ∪ M3 : Finset (Finset (Fin 22))) : Set (Finset (Fin 22))).PairwiseDisjoint id :=
          fun X hX Y hY hne => by
            have hXM : X ∈ M := by rcases mem_union.mp hX with h | h <;> exact (mem_filter.mp h).1
            have hYM : Y ∈ M := by rcases mem_union.mp hY with h | h <;> exact (mem_filter.mp h).1
            exact hMdisj X hXM Y hYM hne
        dsimp only [HighV]; rw [card_biUnion hpwH]
        have hun_card : (M2 ∪ M3).card = M2.card + M3.card := card_union_of_disjoint (hdisj_Mj 2 3 (by omega))
        calc ∑ X ∈ M2 ∪ M3, X.card = ∑ _X ∈ M2 ∪ M3, 3 := sum_congr rfl fun X hX => by
                have hXM : X ∈ M := by rcases mem_union.mp hX with h | h <;> exact (mem_filter.mp h).1
                exact unif X (hMsub hXM)
          _ = 3 * (M2.card + M3.card) := by rw [sum_const, smul_eq_mul, hun_card, mul_comm]
      have hNin_le : (Nv ∩ RB).card ≤ HighV.card := by
        have hex : ∀ u : {x // x ∈ Nv ∩ RB}, ∃ F ∈ Sv, ∃ w : {x // x ∈ HighV}, u.1 ∈ F.erase v ∧ w.1 ∈ F.erase v := by
          intro u
          have huNv := (mem_inter.mp u.2).1; have huRB := (mem_inter.mp u.2).2
          obtain ⟨F, hFSv, huF⟩ := mem_biUnion.mp huNv
          have hFK := (mem_filter.mp hFSv).1; have hvF := (mem_filter.mp hFSv).2
          have huv : u.1 ≠ v := (mem_erase.mp huF).1
          have h1w : ((F.erase v).erase u.1).card = 1 := by
            rw [card_erase_of_mem huF, card_erase_of_mem hvF, unif F hFK]
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1w
          have hw_er : w ∈ (F.erase v).erase u.1 := hw_eq ▸ mem_singleton_self w
          have hwu : w ≠ u.1 := (mem_erase.mp hw_er).1
          have hwFv : w ∈ F.erase v := (mem_erase.mp hw_er).2
          have hwv : w ≠ v := (mem_erase.mp hwFv).1
          have hwF : w ∈ F := (mem_erase.mp hwFv).2
          have hFeq : F = {v, u.1, w} := by
            have hsub : ({v, u.1, w} : Finset (Fin 22)) ⊆ F :=
              insert_subset hvF (insert_subset (mem_erase.mp huF).2 (singleton_subset_iff.mpr hwF))
            have h3 : ({v, u.1, w} : Finset (Fin 22)).card = 3 := by
              rw [card_insert_of_notMem (by simp [huv.symm, hwv.symm]), card_pair hwu.symm]
            exact (eq_of_subset_of_card_le hsub (by rw [unif F hFK, h3])).symm
          have hFB_ge2 : 2 ≤ (F ∩ B).card := by
            have hsub : ({v, u.1} : Finset (Fin 22)) ⊆ F ∩ B :=
              insert_subset (mem_inter.mpr ⟨hvF, hvB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp huF).2, (mem_sdiff.mp huRB).1⟩))
            exact (card_pair huv.symm) ▸ card_le_card hsub
          have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
          have hwHigh : w ∈ HighV := by
            by_contra hw_notH
            have hF_disj_all_except : ∀ E ∈ M, w ∉ E → Disjoint F E := fun E hEM hwE =>
              disjoint_left.mpr fun z hzF hzE => by
                rw [hFeq, mem_insert, mem_insert, mem_singleton] at hzF
                rcases hzF with rfl | rfl | rfl
                · exact hv_notM (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
                · exact (mem_sdiff.mp huRB).2 (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
                · exact hwE hzE
            by_cases hwM : w ∈ M.biUnion id
            · obtain ⟨E, hEM, hwE⟩ := mem_biUnion.mp hwM
              have hEB_le1 : (E ∩ B).card ≤ 1 := by
                have hEM' : E ∈ M0 ∪ M1 ∪ M2 ∪ M3 := hM_part ▸ hEM
                simp only [mem_union] at hEM'
                rcases hEM' with ((h0 | h1) | h2) | h3
                · rw [(mem_filter.mp h0).2]; omega
                · rw [(mem_filter.mp h1).2]
                · exact (hw_notH (mem_biUnion.mpr ⟨E, mem_union_left _ h2, hwE⟩)).elim
                · exact (hw_notH (mem_biUnion.mpr ⟨E, mem_union_right _ h3, hwE⟩)).elim
              have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG =>
                hF_disj_all_except G (erase_subset _ _ hG) (fun hwG =>
                  disjoint_left.mp (hMdisj E hEM G (erase_subset _ _ hG) (mem_erase.mp hG).1.symm) hwE hwG)
              have hle := hswap E hEM F hFK hFM hFdisj
              have hEA_le3 : (E ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E (hMsub hEM)])
              omega
            · obtain ⟨E, hEM01⟩ := card_pos.mp (by rw [card_union_of_disjoint (hdisj_Mj 0 1 (by omega))]; omega : 0 < (M0 ∪ M1).card)
              have hEM : E ∈ M := by rcases mem_union.mp hEM01 with h | h <;> exact (mem_filter.mp h).1
              have hEB_le1 : (E ∩ B).card ≤ 1 := by
                rcases mem_union.mp hEM01 with h0 | h1
                · rw [(mem_filter.mp h0).2]; omega
                · rw [(mem_filter.mp h1).2]
              have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG =>
                hF_disj_all_except G (erase_subset _ _ hG) (fun hwG => hwM (mem_biUnion.mpr ⟨G, erase_subset _ _ hG, hwG⟩))
              have hle := hswap E hEM F hFK hFM hFdisj
              have hEA_le3 : (E ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E (hMsub hEM)])
              omega
          exact ⟨F, hFSv, ⟨w, hwHigh⟩, huF, hwFv⟩
        choose Ff hFSv f huF hwF using hex
        have hinj : Function.Injective f := by
          intro u₁ u₂ heq; by_contra hne
          have hFeq : Ff u₁ = Ff u₂ := by
            by_contra hFne
            exact disjoint_left.mp (hpw_v (hFSv u₁) (hFSv u₂) hFne) (hwF u₁) (heq ▸ hwF u₂)
          have h12 : u₁.1 ≠ u₂.1 := fun e => hne (Subtype.ext e)
          have hw_notRB : (f u₁).1 ∉ RB := fun h => by
            obtain ⟨E, hEH, hwE⟩ := mem_biUnion.mp (f u₁).2
            have hEM : E ∈ M := by rcases mem_union.mp hEH with h' | h' <;> exact (mem_filter.mp h').1
            exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨E, hEM, hwE⟩)
          have hwu1 : (f u₁).1 ≠ u₁.1 := fun h => hw_notRB (h ▸ (mem_inter.mp u₁.2).2)
          have hwu2 : (f u₁).1 ≠ u₂.1 := fun h => hw_notRB (h ▸ (mem_inter.mp u₂.2).2)
          have hsub3 : ({u₁.1, u₂.1, (f u₁).1} : Finset (Fin 22)) ⊆ (Ff u₁).erase v :=
            insert_subset (huF u₁) (insert_subset (hFeq ▸ huF u₂) (singleton_subset_iff.mpr (hwF u₁)))
          have h3 : ({u₁.1, u₂.1, (f u₁).1} : Finset (Fin 22)).card = 3 := by
            rw [card_insert_of_notMem (by simp [h12, hwu1.symm]), card_pair hwu2.symm]
          have hle := card_le_card hsub3
          rw [h3, card_erase_of_mem (mem_filter.mp (hFSv u₁)).2, unif (Ff u₁) (mem_filter.mp (hFSv u₁)).1] at hle
          omega
        have hle := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_coe] at hle; exact hle
      have hNout_le : (Nv \ RB).card ≤ 22 - RB.card := by
        have hsub : Nv \ RB ⊆ (univ : Finset (Fin 22)) \ RB := fun x hx =>
          mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; exact hle
      have hsp := card_sdiff_add_card_inter Nv RB
      omega

/-- Exact vertex-degree update after peeling a matching `M ⊆ K` on `Fin 22`. -/
private lemma peel_D10_D9_exact {K M : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMsub : M ⊆ K) (hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) :
    let K' := K \ M
    let A := (univ : Finset (Fin 22)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    let B := (univ : Finset (Fin 22)).filter fun v => (K.filter fun E => v ∈ E).card = 9
    let A' := (univ : Finset (Fin 22)).filter fun v => (K'.filter fun E => v ∈ E).card = 10
    let B' := (univ : Finset (Fin 22)).filter fun v => (K'.filter fun E => v ∈ E).card = 9
    A'.card = A.card - ((M.biUnion id) ∩ A).card ∧
    B'.card = (B.card - ((M.biUnion id) ∩ B).card) + ((M.biUnion id) ∩ A).card := by
  intro K' A B A' B'
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  have hdeg_drop : ∀ v : Fin 22,
      (K'.filter fun E => v ∈ E).card =
        if v ∈ M.biUnion id then (K.filter fun E => v ∈ E).card - 1 else (K.filter fun E => v ∈ E).card := by
    intro v
    by_cases hv : v ∈ M.biUnion id
    · rw [if_pos hv]
      obtain ⟨E₀, hE₀M, hvE₀⟩ := mem_biUnion.mp hv
      have heq : K'.filter (fun E => v ∈ E) = (K.filter fun E => v ∈ E).erase E₀ := by
        ext E; simp only [K', mem_filter, mem_sdiff, mem_erase]
        constructor
        · rintro ⟨⟨hEK, hEnM⟩, hvE⟩
          exact ⟨fun h => hEnM (h ▸ hE₀M), hEK, hvE⟩
        · rintro ⟨hEne, hEK, hvE⟩
          exact ⟨⟨hEK, fun hEM => disjoint_left.mp (hMdisj E hEM E₀ hE₀M hEne) hvE hvE₀⟩, hvE⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hMsub hE₀M, hvE₀⟩)]
    · rw [if_neg hv]
      have heq : K'.filter (fun E => v ∈ E) = K.filter fun E => v ∈ E := by
        ext E; simp only [K', mem_filter, mem_sdiff]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun hEM => hv (mem_biUnion.mpr ⟨E, hEM, h2⟩)⟩, h2⟩⟩
      rw [heq]
  have hA'_eq : A' = A \ M.biUnion id := by
    ext v; simp only [A', A, mem_filter, mem_sdiff, mem_univ, true_and]
    rw [hdeg_drop v]; split_ifs with hv
    · have := hdeg10 v; exact ⟨fun h => by omega, fun h => (h.2 hv).elim⟩
    · simp [hv]
  have hB'_eq : B' = (B \ M.biUnion id) ∪ ((M.biUnion id) ∩ A) := by
    ext v; simp only [B', B, A, mem_filter, mem_union, mem_sdiff, mem_inter, mem_univ, true_and]
    rw [hdeg_drop v]; split_ifs with hv
    · have := hdeg10 v
      constructor
      · intro h9; exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨_, hnot⟩ | ⟨_, h10⟩); exact (hnot hv).elim; omega
    · constructor
      · intro h9; exact Or.inl ⟨h9, hv⟩
      · rintro (⟨h9, _⟩ | ⟨hmem, _⟩); exact h9; exact (hv hmem).elim
  have hdisj : Disjoint (B \ M.biUnion id) ((M.biUnion id) ∩ A) :=
    disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have hsdA := card_sdiff_add_card_inter A (M.biUnion id)
  have hsdB := card_sdiff_add_card_inter B (M.biUnion id)
  rw [inter_comm] at hsdA hsdB
  rw [hA'_eq, hB'_eq, card_union_of_disjoint hdisj]
  omega

/-- Decidable check of Step 1 (`M3` on `K2`): `2*a2 + b2 <= 14` implies `2*a3 + b3 <= 10` and `(a3, b3) != (0, 10)`. -/
private def checkStepM3 : Bool :=
  (List.range 8).all fun a2 =>
    (List.range 15).all fun b2 =>
      if 14 < 2 * a2 + b2 then true else
      (List.range (a2 + 1)).all fun tA =>
        (List.range 5).all fun m0 =>
          (List.range (5 - m0)).all fun m1 =>
            (List.range (5 - m0 - m1)).all fun m2 =>
              let m3 := 4 - m0 - m1 - m2
              let tB := m1 + 2 * m2 + 3 * m3
              if b2 < tB then true else
              if 12 < tA + tB then true else
              let RA := a2 - tA
              let RB := b2 - tB
              if 0 < RA && tA < m0 then true else
              if 0 < RB && 2 < m0 then true else
              if 0 < RB && m0 == 2 && 3 < RB then true else
              if 0 < RB && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < RB then true else
              let a3 := a2 - tA
              let b3 := b2 - tB + tA
              decide (2 * a3 + b3 ≤ 10 ∧ ¬ (a3 = 0 ∧ b3 = 10))

set_option maxHeartbeats 2000000 in
private theorem checkStepM3_ok : checkStepM3 = true := by decide +kernel

private lemma checkStepM3_sound (hok : checkStepM3 = true)
    {a2 b2 tA m0 m1 m2 m3 : ℕ}
    (hE : 2 * a2 + b2 ≤ 14)
    (hm : m0 + m1 + m2 + m3 = 4)
    (htA : tA ≤ a2) (htB : m1 + 2 * m2 + 3 * m3 ≤ b2) (ht12 : tA + (m1 + 2 * m2 + 3 * m3) ≤ 12)
    (hRA : tA < a2 → m0 ≤ tA)
    (hRB : m1 + 2 * m2 + 3 * m3 < b2 →
      m0 ≤ 2 ∧ (m0 = 2 → b2 - (m1 + 2 * m2 + 3 * m3) ≤ 3) ∧
      (0 < m0 + m1 → b2 - (m1 + 2 * m2 + 3 * m3) ≤ 4 + 3 * (m2 + m3))) :
    2 * (a2 - tA) + (b2 - (m1 + 2 * m2 + 3 * m3) + tA) ≤ 10 ∧
    ¬ (a2 - tA = 0 ∧ b2 - (m1 + 2 * m2 + 3 * m3) + tA = 10) := by
  dsimp only [checkStepM3] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h1 := hok a2 (by omega) b2 (by omega)
  rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 tA (by omega) m0 (by omega) m1 (by omega) m2 (by omega)
  have hm3 : 4 - m0 - m1 - m2 = m3 := by omega
  rw [hm3] at h2
  rw [if_neg (by omega), if_neg (by omega)] at h2
  have hc1 : ¬ ((0 < a2 - tA && tA < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hlt⟩; have := hRA (by omega); omega
  have hc2 : ¬ ((0 < b2 - (m1 + 2 * m2 + 3 * m3) && 2 < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hgt⟩; have := (hRB (by omega)).1; omega
  have hc3 : ¬ ((0 < b2 - (m1 + 2 * m2 + 3 * m3) && m0 == 2 && 3 < b2 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨hpos, hm2⟩, hgt⟩; have := (hRB (by omega)).2.1 hm2; omega
  have hc4 : ¬ ((0 < b2 - (m1 + 2 * m2 + 3 * m3) && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < b2 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hpos, hm01⟩, hgt⟩; have := (hRB (by omega)).2.2 hm01; omega
  rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4] at h2
  simp only [decide_eq_true_eq] at h2
  exact h2

/-- Decidable check of Step 2 (`M4` on `K3`): `2*a3 + b3 <= 10` and `(a3, b3) != (0, 10)` implies
`score(a4, b4) <= 45`, where `score(a4, b4) = 10*a4 + 9*b4 - (if 1 <= a4 ∧ 2 <= b4 then b4 - 1 else 0)`. -/
private def checkStepM4 : Bool :=
  (List.range 6).all fun a3 =>
    (List.range 11).all fun b3 =>
      if 10 < 2 * a3 + b3 then true else
      if a3 == 0 && b3 == 10 then true else
      (List.range (a3 + 1)).all fun tA =>
        (List.range 5).all fun m0 =>
          (List.range (5 - m0)).all fun m1 =>
            (List.range (5 - m0 - m1)).all fun m2 =>
              let m3 := 4 - m0 - m1 - m2
              let tB := m1 + 2 * m2 + 3 * m3
              if b3 < tB then true else
              if 12 < tA + tB then true else
              let RA := a3 - tA
              let RB := b3 - tB
              if 0 < RA && tA < m0 then true else
              if 0 < RB && 2 < m0 then true else
              if 0 < RB && m0 == 2 && 3 < RB then true else
              if 0 < RB && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < RB then true else
              let a4 := a3 - tA
              let b4 := b3 - tB + tA
              let sc := if 1 ≤ a4 && 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4
              decide (sc ≤ 45)

set_option maxHeartbeats 2000000 in
private theorem checkStepM4_ok : checkStepM4 = true := by decide +kernel

private lemma checkStepM4_sound (hok : checkStepM4 = true)
    {a3 b3 tA m0 m1 m2 m3 : ℕ}
    (hE : 2 * a3 + b3 ≤ 10) (hne010 : ¬ (a3 = 0 ∧ b3 = 10))
    (hm : m0 + m1 + m2 + m3 = 4)
    (htA : tA ≤ a3) (htB : m1 + 2 * m2 + 3 * m3 ≤ b3) (ht12 : tA + (m1 + 2 * m2 + 3 * m3) ≤ 12)
    (hRA : tA < a3 → m0 ≤ tA)
    (hRB : m1 + 2 * m2 + 3 * m3 < b3 →
      m0 ≤ 2 ∧ (m0 = 2 → b3 - (m1 + 2 * m2 + 3 * m3) ≤ 3) ∧
      (0 < m0 + m1 → b3 - (m1 + 2 * m2 + 3 * m3) ≤ 4 + 3 * (m2 + m3))) :
    let a4 := a3 - tA
    let b4 := b3 - (m1 + 2 * m2 + 3 * m3) + tA
    (if 1 ≤ a4 ∧ 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4) ≤ 45 := by
  dsimp only [checkStepM4] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h1 := hok a3 (by omega) b3 (by omega)
  have hne_b : ¬ ((a3 == 0 && b3 == 10) = true) := by
    simp only [Bool.and_eq_true, beq_iff_eq]; exact hne010
  rw [if_neg (by omega), if_neg hne_b] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 tA (by omega) m0 (by omega) m1 (by omega) m2 (by omega)
  have hm3 : 4 - m0 - m1 - m2 = m3 := by omega
  rw [hm3, if_neg (by omega), if_neg (by omega)] at h2
  have hc1 : ¬ ((0 < a3 - tA && tA < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hlt⟩; have := hRA (by omega); omega
  have hc2 : ¬ ((0 < b3 - (m1 + 2 * m2 + 3 * m3) && 2 < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hgt⟩; have := (hRB (by omega)).1; omega
  have hc3 : ¬ ((0 < b3 - (m1 + 2 * m2 + 3 * m3) && m0 == 2 && 3 < b3 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨hpos, hm2⟩, hgt⟩; have := (hRB (by omega)).2.1 hm2; omega
  have hc4 : ¬ ((0 < b3 - (m1 + 2 * m2 + 3 * m3) && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < b3 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hpos, hm01⟩, hgt⟩; have := (hRB (by omega)).2.2 hm01; omega
  rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4] at h2
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
  dsimp only
  by_cases hcond : 1 ≤ a3 - tA ∧ 2 ≤ b3 - (m1 + 2 * m2 + 3 * m3) + tA
  · rw [if_pos hcond]; rw [if_pos hcond] at h2; exact h2
  · rw [if_neg hcond]; rw [if_neg hcond] at h2; exact h2

/-- Convert `score(a4, b4) <= 45` into `|{B ∈ K4 | ∃ v ∈ B, 9 <= deg(v)}| <= 45` using
`deg10_paired_in_subset` (inclusion-exclusion on a vertex of degree `10`). -/
private lemma hitD9_le_45_of_score {K₄ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₄, A.card = 3)
    (linear : ∀ A ∈ K₄, ∀ B ∈ K₄, A ≠ B → (A ∩ B).card ≤ 1)
    (hscore :
      let a4 := ((univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 10).card
      let b4 := ((univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 9).card
      (if 1 ≤ a4 ∧ 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4) ≤ 45) :
    (K₄.filter fun B => ∃ v ∈ B, 9 ≤ (K₄.filter fun E => v ∈ E).card).card ≤ 45 := by
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  let A4 := (univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 10
  let B4 := (univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 9
  let D := A4 ∪ B4
  have hAB_disj : Disjoint A4 B4 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  let Hit := K₄.filter fun E => ∃ v ∈ E, 9 ≤ (K₄.filter fun F => v ∈ F).card
  have hHit_eq : Hit = D.biUnion (fun v => K₄.filter fun E => v ∈ E) := by
    ext E; simp only [Hit, D, A4, B4, mem_filter, mem_biUnion, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨hEK, v, hvE, hv9⟩
      have hv10 := hdeg10 v
      exact ⟨v, by omega, hEK, hvE⟩
    · rintro ⟨v, h910, hEK, hvE⟩
      exact ⟨hEK, v, hvE, by omega⟩
  have hsum_D : ∑ v ∈ D, (K₄.filter fun E => v ∈ E).card = 10 * A4.card + 9 * B4.card := by
    dsimp only [D]; rw [sum_union hAB_disj]
    have sA : ∑ v ∈ A4, (K₄.filter fun E => v ∈ E).card = 10 * A4.card := by
      calc _ = ∑ _v ∈ A4, 10 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 10 * A4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have sB : ∑ v ∈ B4, (K₄.filter fun E => v ∈ E).card = 9 * B4.card := by
      calc _ = ∑ _v ∈ B4, 9 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 9 * B4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  dsimp only at hscore
  change (if 1 ≤ A4.card ∧ 2 ≤ B4.card then 10 * A4.card + 9 * B4.card - (B4.card - 1) else 10 * A4.card + 9 * B4.card) ≤ 45 at hscore
  by_cases hcond : 1 ≤ A4.card ∧ 2 ≤ B4.card
  · rw [if_pos hcond] at hscore
    obtain ⟨w, hwA4⟩ := card_pos.mp (by omega : 0 < A4.card)
    have hw_notB4 : w ∉ B4 := disjoint_left.mp hAB_disj hwA4
    have hpair := deg10_paired_in_subset unif linear (mem_filter.mp hwA4).2 hw_notB4
    -- Exact double-count: `Hit.card + ∑_{E ∈ Hit} ((E ∩ D).card - 1) = ∑_{v ∈ D} deg(v)`.
    have hdc : ∑ E ∈ Hit, (E ∩ D).card = 10 * A4.card + 9 * B4.card := by
      rw [← hsum_D]
      calc ∑ E ∈ Hit, (E ∩ D).card
          = ∑ E ∈ Hit, ∑ v ∈ D, if v ∈ E then 1 else 0 := sum_congr rfl fun E _ => by
              rw [← card_filter]; congr 1; ext v; simp [mem_inter, mem_filter]; tauto
        _ = ∑ v ∈ D, ∑ E ∈ Hit, if v ∈ E then 1 else 0 := sum_comm
        _ = ∑ v ∈ D, (K₄.filter fun E => v ∈ E).card := sum_congr rfl fun v hv => by
              rw [← card_filter]; congr 1; ext E
              simp only [Hit, mem_filter]
              exact ⟨fun ⟨⟨hEK, _⟩, hvE⟩ => ⟨hEK, hvE⟩, fun ⟨hEK, hvE⟩ => ⟨⟨hEK, v, hvE, by
                rcases mem_union.mp hv with h | h <;> have := (mem_filter.mp h).2 <;> omega⟩, hvE⟩⟩
    have hge1 : ∀ E ∈ Hit, 1 ≤ (E ∩ D).card := fun E hE => by
      obtain ⟨v, hvD, hEv⟩ := mem_biUnion.mp (hHit_eq ▸ hE)
      exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_filter.mp hEv).2, hvD⟩⟩
    let Sw := K₄.filter fun E => w ∈ E
    have hSw_sub : Sw ⊆ Hit := fun E hE => hHit_eq ▸ mem_biUnion.mpr ⟨w, mem_union_left _ hwA4, hE⟩
    have hpw_w : (Sw : Set (Finset (Fin 22))).PairwiseDisjoint (fun E => (E.erase w) ∩ B4) := by
      intro E₁ h1 E₂ h2 hne
      refine disjoint_left.mpr fun u hu1 hu2 => ?_
      have hsub : ({w, u} : Finset (Fin 22)) ⊆ E₁ ∩ E₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hu1).1).2, (mem_erase.mp (mem_inter.mp hu2).1).2⟩))
      have hle := (card_le_card hsub).trans (linear E₁ (mem_filter.mp h1).1 E₂ (mem_filter.mp h2).1 hne)
      rw [card_pair (mem_erase.mp (mem_inter.mp hu1).1).1.symm] at hle; omega
    have hbi_sub : (B4.filter fun u => ∃ E ∈ K₄, w ∈ E ∧ u ∈ E) ⊆ Sw.biUnion (fun E => (E.erase w) ∩ B4) := by
      intro u hu
      obtain ⟨huB4, E, hEK, hwE, huE⟩ := mem_filter.mp hu
      have huw : u ≠ w := fun h => hw_notB4 (h ▸ huB4)
      exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hEK, hwE⟩, mem_inter.mpr ⟨mem_erase.mpr ⟨huw, huE⟩, huB4⟩⟩
    have hSw_save : B4.card - 1 ≤ ∑ E ∈ Sw, ((E ∩ D).card - 1) := by
      have h1 : B4.card - 1 ≤ ∑ E ∈ Sw, ((E.erase w) ∩ B4).card := by
        rw [← card_biUnion hpw_w]; exact hpair.trans (card_le_card hbi_sub)
      refine h1.trans (sum_le_sum fun E hE => ?_)
      have hwE : w ∈ E := (mem_filter.mp hE).2
      have hsub : insert w ((E.erase w) ∩ B4) ⊆ E ∩ D :=
        insert_subset (mem_inter.mpr ⟨hwE, mem_union_left _ hwA4⟩)
          (fun u hu => mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hu).1).2, mem_union_right _ (mem_inter.mp hu).2⟩)
      have hw_not : w ∉ (E.erase w) ∩ B4 := fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl
      have hle := card_le_card hsub; rw [card_insert_of_notMem hw_not] at hle; omega
    have htot_save : ∑ E ∈ Hit, (E ∩ D).card = Hit.card + ∑ E ∈ Hit, ((E ∩ D).card - 1) := by
      calc ∑ E ∈ Hit, (E ∩ D).card
          = ∑ E ∈ Hit, (1 + ((E ∩ D).card - 1)) := sum_congr rfl fun E hE => by have := hge1 E hE; omega
        _ = (∑ _E ∈ Hit, 1) + ∑ E ∈ Hit, ((E ∩ D).card - 1) := sum_add_distrib
        _ = Hit.card + ∑ E ∈ Hit, ((E ∩ D).card - 1) := by simp
    have hsub_sum : ∑ E ∈ Sw, ((E ∩ D).card - 1) ≤ ∑ E ∈ Hit, ((E ∩ D).card - 1) := sum_le_sum_of_subset hSw_sub
    change Hit.card ≤ 45
    omega
  · rw [if_neg hcond] at hscore
    have hle : Hit.card ≤ ∑ v ∈ D, (K₄.filter fun E => v ∈ E).card := by
      rw [hHit_eq]; exact card_biUnion_le
    change Hit.card ≤ 45
    omega

/-- For any `K'` inside a `19`-vertex set `U` with `|K'| >= 39`, `K'` has a `4`-matching. -/
private lemma exists_m4_u19_ge39 {U : Finset (Fin 22)} {K' : Finset (Finset (Fin 22))}
    (hU : U.card = 19)
    (hsub : ∀ A ∈ K', A ⊆ U)
    (unif : ∀ A ∈ K', A.card = 3)
    (linear : ∀ A ∈ K', ∀ B ∈ K', A ≠ B → (A ∩ B).card ≤ 1)
    (h39 : 39 ≤ K'.card) :
    ∃ A B C D : Finset (Fin 22), A ∈ K' ∧ B ∈ K' ∧ C ∈ K' ∧ D ∈ K' ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
  obtain ⟨A, hAK', m, hm1, hm2, _, hDm, _, hstar⟩ :=
    E19Wave7Finite.exists_min_hitCount_star (by omega : 2 ≤ 3) (U := U) (card_pos.mp (by omega))
      hsub unif linear
  have hm9 : m ≤ 9 := by rw [hU] at hm2; omega
  have hdisj := E19Wave7Finite.card_disjoint_add_hitCount hAK' (card_pos.mp (by rw [unif A hAK']; omega))
  let K'' := K'.filter fun B => Disjoint A B
  have hK''_gt19 : 19 < K''.card := by
    have hhit_le : ((K'.erase A).filter fun B => (A ∩ B).Nonempty).card + 21 ≤ K'.card := by
      interval_cases m <;> omega
    dsimp only [K'']; omega
  let U' := U \ A
  have hU' : U'.card = 16 := by rw [card_sdiff_of_subset (hsub A hAK'), hU, unif A hAK']
  have hex3 : ∃ B ∈ K'', ∃ C ∈ K'', ∃ D ∈ K'', Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
    by_contra hno3
    have hle19 := E19N22K6770.nu_le_2_r3_card_le_19_u16 (U := U') (by omega)
      (fun B hB x hx => mem_sdiff.mpr ⟨hsub B (mem_filter.mp hB).1 hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B hB => unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) hno3
    change K''.card ≤ 19 at hle19; omega
  obtain ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD⟩ := hex3
  exact ⟨A, B, C, D, hAK', (mem_filter.mp hB).1, (mem_filter.mp hC).1, (mem_filter.mp hD).1,
    (mem_filter.mp hB).2, (mem_filter.mp hC).2, (mem_filter.mp hD).2, hBC, hBD, hCD⟩


-- =========================================================================
-- Part 3: Five-Matching + Four-Matching 1-Swap Peel for `n = 22`, `|K| = 73`
-- =========================================================================

/-- Helper: general 1-swap injection bounding `|(Nv ∩ Target)| <= 3 * High.card` for `v ∉ V(M)`
whenever every edge `F ∈ K` with `v ∈ F` hitting `Target \ {v}` must have its 3rd vertex in `V(High)`. -/
private lemma card_inter_target_le_high {K M High : Finset (Finset (Fin 22))} {Target : Finset (Fin 22)} {v : Fin 22}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMsub : M ⊆ K) (hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F)
    (hHighSub : High ⊆ M) (hTdisj : Disjoint Target (M.biUnion id))
    (hforce : ∀ u ∈ Target, ∀ F ∈ K, v ∈ F → u ∈ F → u ≠ v →
      ∀ w ∈ (F.erase v).erase u, w ∈ High.biUnion id) :
    let Sv := K.filter fun F => v ∈ F
    ((Sv.biUnion fun F => F.erase v) ∩ Target).card ≤ 3 * High.card := by
  intro Sv
  have hpw_v : (Sv : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) := by
    intro F₁ h1 F₂ h2 hne
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    have hsub : ({v, u} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
    have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
  let Nv := Sv.biUnion fun F => F.erase v
  let HighV := High.biUnion id
  have hHighV_card : HighV.card = 3 * High.card := by
    have hpwH : (High : Set (Finset (Fin 22))).PairwiseDisjoint id :=
      fun X hX Y hY hne => hMdisj X (hHighSub hX) Y (hHighSub hY) hne
    dsimp only [HighV]; rw [card_biUnion hpwH]
    calc ∑ X ∈ High, X.card = ∑ _X ∈ High, 3 := sum_congr rfl fun X hX => unif X (hMsub (hHighSub hX))
      _ = 3 * High.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hex : ∀ u : {x // x ∈ Nv ∩ Target}, ∃ F ∈ Sv, ∃ w : {x // x ∈ HighV}, u.1 ∈ F.erase v ∧ w.1 ∈ F.erase v := by
    intro u
    obtain ⟨F, hFSv, huF⟩ := mem_biUnion.mp (mem_inter.mp u.2).1
    have hFK := (mem_filter.mp hFSv).1; have hvF := (mem_filter.mp hFSv).2
    have h1w : ((F.erase v).erase u.1).card = 1 := by
      rw [card_erase_of_mem huF, card_erase_of_mem hvF, unif F hFK]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1w
    have hw_er : w ∈ (F.erase v).erase u.1 := hw_eq ▸ mem_singleton_self w
    have hwHigh : w ∈ HighV := hforce u.1 (mem_inter.mp u.2).2 F hFK hvF (mem_erase.mp huF).2 (mem_erase.mp huF).1 w hw_er
    exact ⟨F, hFSv, ⟨w, hwHigh⟩, huF, (mem_erase.mp hw_er).2⟩
  choose Ff hFSv f huF hwF using hex
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq; by_contra hne
    have hFeq : Ff u₁ = Ff u₂ := by
      by_contra hFne
      exact disjoint_left.mp (hpw_v (hFSv u₁) (hFSv u₂) hFne) (hwF u₁) (heq ▸ hwF u₂)
    have h12 : u₁.1 ≠ u₂.1 := fun e => hne (Subtype.ext e)
    have hw_notT : (f u₁).1 ∉ Target := fun h => by
      obtain ⟨E, hEH, hwE⟩ := mem_biUnion.mp (f u₁).2
      exact disjoint_left.mp hTdisj h (mem_biUnion.mpr ⟨E, hHighSub hEH, hwE⟩)
    have hwu1 : (f u₁).1 ≠ u₁.1 := fun h => hw_notT (h ▸ (mem_inter.mp u₁.2).2)
    have hwu2 : (f u₁).1 ≠ u₂.1 := fun h => hw_notT (h ▸ (mem_inter.mp u₂.2).2)
    have hsub3 : ({u₁.1, u₂.1, (f u₁).1} : Finset (Fin 22)) ⊆ (Ff u₁).erase v :=
      insert_subset (huF u₁) (insert_subset (hFeq ▸ huF u₂) (singleton_subset_iff.mpr (hwF u₁)))
    have h3 : ({u₁.1, u₂.1, (f u₁).1} : Finset (Fin 22)).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, hwu1.symm]), card_pair hwu2.symm]
    have hle := card_le_card hsub3
    rw [h3, card_erase_of_mem (mem_filter.mp (hFSv u₁)).2, unif (Ff u₁) (mem_filter.mp (hFSv u₁)).1] at hle
    omega
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hle
  change (Nv ∩ Target).card ≤ 3 * High.card; omega

/-- Step 0 for `n = 22`, `|K| = 73`: in `K₁` (`|K₁| >= 65`, `|D10(K₁)| <= 7`), a `5`-matching
maximizing `|V(M) ∩ D10(K₁)|` leaves at most `4` vertices of `D10(K₁)` uncovered. -/
private lemma exists_m5_d10_opt_n22 {K : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h65 : 65 ≤ K.card)
    (hD7 : ((univ : Finset (Fin 22)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 7) :
    let D := (univ : Finset (Fin 22)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    ∃ M : Finset (Finset (Fin 22)),
      M ⊆ K ∧ M.card = 5 ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
      (D \ M.biUnion id).card ≤ 4 := by
  intro D
  change D.card ≤ 7 at hD7
  let AllM5 := (K.powersetCard 5).filter fun M => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
  have hAll_ne : AllM5.Nonempty := by
    obtain ⟨M₀, hM₀, hM₀5⟩ := E19N22K6770.exists_maximal_m5_n22 unif linear h65
    obtain ⟨M₅, hsub5, hcard5⟩ := exists_subset_card_eq hM₀5
    exact ⟨M₅, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub5.trans hM₀.1.1, hcard5⟩,
      fun E hE F hF => hM₀.1.2 E (hsub5 hE) F (hsub5 hF)⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image AllM5 (fun M => ((M.biUnion id) ∩ D).card) hAll_ne
  have hMsub : M ⊆ K := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).1
  have hMcard : M.card = 5 := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).2
  have hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F := (mem_filter.mp hM_mem).2
  refine ⟨M, hMsub, hMcard, hMdisj, ?_⟩
  let R := D \ M.biUnion id
  by_cases hR_empty : R = ∅
  · change R.card ≤ 4; rw [hR_empty]; simp
  obtain ⟨v, hvR⟩ := nonempty_iff_ne_empty.mpr hR_empty
  have hvD := (mem_sdiff.mp hvR).1; have hv_notM := (mem_sdiff.mp hvR).2
  have hv10 : (K.filter fun F => v ∈ F).card = 10 := (mem_filter.mp hvD).2
  have hswap : ∀ E ∈ M, ∀ F ∈ K, F ∉ M → (∀ G ∈ M.erase E, Disjoint F G) →
      (F ∩ D).card ≤ (E ∩ D).card := by
    intro E hEM F hFK hFM hFdisj
    let M' := insert F (M.erase E)
    have hM'sub : M' ⊆ K := insert_subset hFK ((erase_subset _ _).trans hMsub)
    have hF_not_er : F ∉ M.erase E := fun h => hFM (erase_subset _ _ h)
    have hM'card : M'.card = 5 := by rw [card_insert_of_notMem hF_not_er, card_erase_of_mem hEM, hMcard]
    have hM'disj : ∀ X ∈ M', ∀ Y ∈ M', X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hne
      rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
      · exact (hne rfl).elim
      · exact hFdisj Y hY'
      · exact (hFdisj X hX').symm
      · exact hMdisj X (erase_subset _ _ hX') Y (erase_subset _ _ hY') hne
    have hM'mem : M' ∈ AllM5 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hM'sub, hM'card⟩, hM'disj⟩
    have hle := hM_max M' hM'mem
    rw [card_biUnion_inter_eq_sum hM'disj, card_biUnion_inter_eq_sum hMdisj] at hle
    dsimp only [M'] at hle
    rw [sum_insert hF_not_er, ← add_sum_erase M _ hEM] at hle; omega
  let M0 := M.filter fun E => (E ∩ D).card = 0
  have hM0_le3 : M0.card ≤ 3 := by
    by_contra hgt3
    obtain ⟨E₀, hE₀⟩ := card_pos.mp (by omega : 0 < M0.card)
    have hno_swap : ∀ F ∈ K, v ∈ F →
        ((F.erase v) ∩ ((M \ M0).biUnion id)).Nonempty ∨
        2 ≤ (M0.filter fun E => (F ∩ E).Nonempty).card := by
      intro F hFK hvF; by_contra hboth; push Not at hboth
      rcases hboth with ⟨hnoG, hlt2⟩
      have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
      have hFD_pos : 1 ≤ (F ∩ D).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, hvD⟩⟩
      have hF_disj_G : ∀ G ∈ M \ M0, Disjoint F G := fun G hG => disjoint_left.mpr fun x hxF hxG => by
        have hxv : x ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hxG⟩)
        exact notMem_empty x (hnoG ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxF⟩, mem_biUnion.mpr ⟨G, hG, hxG⟩⟩)
      by_cases hhit_ne : (M0.filter fun E => (F ∩ E).Nonempty).Nonempty
      · obtain ⟨E, hE⟩ := hhit_ne
        have hEM0 := (mem_filter.mp hE).1; have hEM := (mem_filter.mp hEM0).1
        have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG => by
          by_cases hGM0 : G ∈ M0
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            have h2 : ({E, G} : Finset (Finset (Fin 22))) ⊆ M0.filter fun X => (F ∩ X).Nonempty :=
              insert_subset hE (singleton_subset_iff.mpr (mem_filter.mpr ⟨hGM0, nonempty_iff_ne_empty.mpr hne⟩))
            have hle := card_le_card h2; rw [card_pair (mem_erase.mp hG).1.symm] at hle; omega
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
        have hle := hswap E hEM F hFK hFM hFdisj; rw [(mem_filter.mp hEM0).2] at hle; omega
      · have hE₀M := (mem_filter.mp hE₀).1
        have hFdisj : ∀ G ∈ M.erase E₀, Disjoint F G := fun G hG => by
          by_cases hGM0 : G ∈ M0
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            exact hhit_ne ⟨G, mem_filter.mpr ⟨hGM0, nonempty_iff_ne_empty.mpr hne⟩⟩
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
        have hle := hswap E₀ hE₀M F hFK hFM hFdisj; rw [(mem_filter.mp hE₀).2] at hle; omega
    have hbd := deg_le_of_no_single_hit_bad unif linear hMsub hMdisj (filter_subset _ _) hv_notM hno_swap
    have hdiff : (M \ M0).card = 5 - M0.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
    have hM0_le5 : M0.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
    rw [hv10, hdiff] at hbd
    change 10 ≤ 3 * (5 - M0.card) + (if M0.card ≤ 1 then 0 else (3 * M0.card) / 2) at hbd
    split_ifs at hbd <;> omega
  have hsdR := card_sdiff_add_card_inter D (M.biUnion id); rw [inter_comm] at hsdR
  by_cases ht3 : 3 ≤ ((M.biUnion id) ∩ D).card
  · change R.card ≤ 4; dsimp only [R]; omega
  -- Now `t <= 2` and `m0 <= 3`, so `M \ M0` has size `2` and EVERY edge of `M` has `(E ∩ D).card <= 1`!
  have hge1 : ∀ E ∈ M \ M0, 1 ≤ (E ∩ D).card := fun E hE => by
    have hne : (E ∩ D).card ≠ 0 := fun h0 => (mem_sdiff.mp hE).2 (mem_filter.mpr ⟨(mem_sdiff.mp hE).1, h0⟩)
    omega
  have ht_ge : (M \ M0).card ≤ ((M.biUnion id) ∩ D).card := by
    rw [card_biUnion_inter_eq_sum hMdisj]
    calc (M \ M0).card = ∑ _E ∈ M \ M0, 1 := by simp
      _ ≤ ∑ E ∈ M \ M0, (E ∩ D).card := sum_le_sum hge1
      _ ≤ ∑ E ∈ M, (E ∩ D).card := sum_le_sum_of_subset sdiff_subset
  have hdiff : (M \ M0).card = 5 - M0.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
  have hM0_eq3 : M0.card = 3 := by omega
  have ht_eq2 : ((M.biUnion id) ∩ D).card = 2 := by omega
  have hle1 : ∀ E ∈ M, (E ∩ D).card ≤ 1 := by
    intro E hEM; by_contra hgt1
    have hE_notM0 : E ∉ M0 := fun h => by have := (mem_filter.mp h).2; omega
    have hEM_diff : E ∈ M \ M0 := mem_sdiff.mpr ⟨hEM, hE_notM0⟩
    have hsum3 : 3 ≤ ∑ X ∈ M \ M0, (X ∩ D).card := by
      rw [← add_sum_erase (M \ M0) _ hEM_diff]
      have hrest : 1 ≤ ∑ X ∈ (M \ M0).erase E, (X ∩ D).card := by
        calc 1 = ∑ _X ∈ (M \ M0).erase E, 1 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hEM_diff, hdiff, hM0_eq3]
          _ ≤ _ := sum_le_sum fun X hX => hge1 X (erase_subset _ _ hX)
      omega
    have hle_all := sum_le_sum_of_subset (f := fun X => (X ∩ D).card) (sdiff_subset : M \ M0 ⊆ M)
    rw [← card_biUnion_inter_eq_sum hMdisj] at hle_all; omega
  have hNv_empty : (((K.filter fun F => v ∈ F).biUnion fun F => F.erase v) ∩ R).card ≤ 0 := by
    have hle := card_inter_target_le_high (High := ∅) (Target := R) (v := v) unif linear hMsub hMdisj
      (empty_subset _) (disjoint_sdiff_self_left) (by
        intro u huR F hFK hvF huF huv w hw_er
        exfalso
        have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
        have hFD_ge2 : 2 ≤ (F ∩ D).card := by
          have hsub : ({v, u} : Finset (Fin 22)) ⊆ F ∩ D :=
            insert_subset (mem_inter.mpr ⟨hvF, hvD⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huF, (mem_sdiff.mp huR).1⟩))
          exact (card_pair huv.symm) ▸ card_le_card hsub
        have hwFv := (mem_erase.mp hw_er).2
        have hFeq : F = {v, u, w} := by
          have hsub : ({v, u, w} : Finset (Fin 22)) ⊆ F :=
            insert_subset hvF (insert_subset huF (singleton_subset_iff.mpr (mem_erase.mp hwFv).2))
          have h3 : ({v, u, w} : Finset (Fin 22)).card = 3 := by
            rw [card_insert_of_notMem (by simp [huv.symm, (mem_erase.mp hwFv).1.symm]), card_pair (mem_erase.mp hw_er).1.symm]
          exact (eq_of_subset_of_card_le hsub (by rw [unif F hFK, h3])).symm
        have hF_disj_except : ∀ E ∈ M, w ∉ E → Disjoint F E := fun E hEM hwE =>
          disjoint_left.mpr fun z hzF hzE => by
            rw [hFeq, mem_insert, mem_insert, mem_singleton] at hzF
            rcases hzF with rfl | rfl | rfl
            · exact hv_notM (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
            · exact (mem_sdiff.mp huR).2 (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
            · exact hwE hzE
        by_cases hwM : w ∈ M.biUnion id
        · obtain ⟨E, hEM, hwE⟩ := mem_biUnion.mp hwM
          have hle := hswap E hEM F hFK hFM (fun G hG => hF_disj_except G (erase_subset _ _ hG)
            (fun hwG => disjoint_left.mp (hMdisj E hEM G (erase_subset _ _ hG) (mem_erase.mp hG).1.symm) hwE hwG))
          have := hle1 E hEM; omega
        · obtain ⟨E, hEM⟩ := card_pos.mp (by omega : 0 < M.card)
          have hle := hswap E hEM F hFK hFM (fun G hG => hF_disj_except G (erase_subset _ _ hG)
            (fun hwG => hwM (mem_biUnion.mpr ⟨G, erase_subset _ _ hG, hwG⟩)))
          have := hle1 E hEM; omega)
    simpa using hle
  have hNv20 : ((K.filter fun F => v ∈ F).biUnion fun F => F.erase v).card = 20 := deg10_neighbors_card unif linear hv10
  have hsp := card_sdiff_add_card_inter ((K.filter fun F => v ∈ F).biUnion fun F => F.erase v) R
  have hNout : (((K.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ R).card ≤ 22 - R.card := by
    have hsub : ((K.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ R ⊆ (univ : Finset (Fin 22)) \ R :=
      fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; exact hle
  change R.card ≤ 4; omega

private lemma sum_ite_one_eq_card_n22 (S : Finset (Fin 22)) :
    ∑ v : Fin 22, (if v ∈ S then (1 : ℕ) else 0) = S.card := by
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]

/-- Every `K₂` on `Fin 22` with `|K₂| = 63` and `2*|D10(K₂)| + |D9(K₂)| <= 14` contains a `5`-matching:
`∑ deg^2 <= 8 * 189 + 140 = 1652 < 1701 = 63 * 27` yields an edge `A₀` with `|K₂'| >= 39`,
and `exists_m4_u19_ge39` completes the `5`-matching. -/
private lemma exists_m5_of_k63_E14 {K₂ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₂, A.card = 3)
    (linear : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1)
    (h63 : K₂.card = 63)
    (hE14 : 2 * ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10).card +
            ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9).card ≤ 14) :
    ∃ M : Finset (Finset (Fin 22)), M ⊆ K₂ ∧ M.card = 5 ∧ ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F := by
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  let A2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10
  let B2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9
  change 2 * A2.card + B2.card ≤ 14 at hE14
  have hsum_deg : ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card = 189 := by
    calc ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card
        = ∑ v : Fin 22, ∑ B ∈ K₂, if v ∈ B then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ B ∈ K₂, ∑ v : Fin 22, if v ∈ B then 1 else 0 := sum_comm
      _ = ∑ B ∈ K₂, B.card := sum_congr rfl fun B _ => sum_ite_one_eq_card_n22 B
      _ = ∑ _B ∈ K₂, 3 := sum_congr rfl unif
      _ = 189 := by rw [sum_const, smul_eq_mul, h63]
  have hsum_sq : ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card ≤ 1652 := by
    have hpt : ∀ v : Fin 22, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card ≤
        8 * (K₂.filter fun B => v ∈ B).card + (if v ∈ A2 then 20 else 0) + (if v ∈ B2 then 10 else 0) := by
      intro v; have h10 := hdeg10 v
      by_cases hA : v ∈ A2
      · rw [if_pos hA]; have hd := (mem_filter.mp hA).2; rw [hd]; omega
      · rw [if_neg hA]
        by_cases hB : v ∈ B2
        · rw [if_pos hB]; have hd := (mem_filter.mp hB).2; rw [hd]; omega
        · rw [if_neg hB]
          have hne10 : (K₂.filter fun B => v ∈ B).card ≠ 10 := fun h => hA (mem_filter.mpr ⟨mem_univ v, h⟩)
          have hne9 : (K₂.filter fun B => v ∈ B).card ≠ 9 := fun h => hB (mem_filter.mpr ⟨mem_univ v, h⟩)
          have hle8 : (K₂.filter fun B => v ∈ B).card ≤ 8 := by omega
          have hmul : (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card ≤ 8 * (K₂.filter fun B => v ∈ B).card :=
            Nat.mul_le_mul_right _ hle8
          omega
    calc ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card
        ≤ ∑ v : Fin 22, (8 * (K₂.filter fun B => v ∈ B).card + (if v ∈ A2 then 20 else 0) + (if v ∈ B2 then 10 else 0)) :=
          sum_le_sum fun v _ => hpt v
      _ = 8 * (∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card) +
          (∑ v : Fin 22, if v ∈ A2 then 20 else 0) + (∑ v : Fin 22, if v ∈ B2 then 10 else 0) := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum]
      _ ≤ 1652 := by
          have sA : ∑ v : Fin 22, (if v ∈ A2 then 20 else 0) = 20 * A2.card := by
            rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
          have sB : ∑ v : Fin 22, (if v ∈ B2 then 10 else 0) = 10 * B2.card := by
            rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
          omega
  have hsum_edges : ∑ E ∈ K₂, ∑ v ∈ E, (K₂.filter fun B => v ∈ B).card =
      ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card := by
    calc ∑ E ∈ K₂, ∑ v ∈ E, (K₂.filter fun B => v ∈ B).card
        = ∑ E ∈ K₂, ∑ v : Fin 22, if v ∈ E then (K₂.filter fun B => v ∈ B).card else 0 :=
          sum_congr rfl fun E _ => by rw [sum_ite_mem, univ_inter]
      _ = ∑ v : Fin 22, ∑ E ∈ K₂, if v ∈ E then (K₂.filter fun B => v ∈ B).card else 0 := sum_comm
      _ = ∑ v : Fin 22, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card :=
          sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul]
  have hex_A0 : ∃ A₀ ∈ K₂, ∑ v ∈ A₀, (K₂.filter fun B => v ∈ B).card ≤ 26 := by
    by_contra hno; push Not at hno
    have hge : 63 * 27 ≤ ∑ E ∈ K₂, ∑ v ∈ E, (K₂.filter fun B => v ∈ B).card := by
      calc 63 * 27 = ∑ _E ∈ K₂, 27 := by rw [sum_const, smul_eq_mul, h63]
        _ ≤ _ := sum_le_sum fun E hE => hno E hE
    omega
  obtain ⟨A₀, hA₀, hsum26⟩ := hex_A0
  let K₂' := K₂.filter fun B => Disjoint A₀ B
  have hdisj := E19Wave7Finite.card_disjoint_add_hitCount hA₀ (card_pos.mp (by rw [unif A₀ hA₀]; omega))
  have hhit := hitCount_le_sum_deg_sub3 hA₀ unif linear
  have hK₂'_ge39 : 39 ≤ K₂'.card := by dsimp only [K₂']; omega
  let U₁ := (univ : Finset (Fin 22)) \ A₀
  have hU₁ : U₁.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₀ hA₀]
  have hsub1 : ∀ B ∈ K₂', B ⊆ U₁ := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  obtain ⟨A₂, B, C, D, hA₂', hB', hC', hD', hA₂B, hA₂C, hA₂D, hBC, hBD, hCD⟩ := exists_m4_u19_ge39 hU₁ hsub1
    (fun B hB => unif B (mem_filter.mp hB).1)
    (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) hK₂'_ge39
  have hA₂K := (mem_filter.mp hA₂').1; have hA₀A₂ := (mem_filter.mp hA₂').2
  have hBK := (mem_filter.mp hB').1; have hA₀B := (mem_filter.mp hB').2
  have hCK := (mem_filter.mp hC').1; have hA₀C := (mem_filter.mp hC').2
  have hDK := (mem_filter.mp hD').1; have hA₀D := (mem_filter.mp hD').2
  have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K₂ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M : Finset (Finset (Fin 22)) := {A₀, A₂, B, C, D}
  refine ⟨M, insert_subset hA₀ (insert_subset hA₂K (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK)))), ?_, ?_⟩
  · dsimp only [M]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_d C D hCK hCD]
    · simp [hne_d B C hBK hBC, hne_d B D hBK hBD]
    · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C, hne_d A₂ D hA₂K hA₂D]
    · simp [hne_d A₀ A₂ hA₀ hA₀A₂, hne_d A₀ B hA₀ hA₀B, hne_d A₀ C hA₀ hA₀C, hne_d A₀ D hA₀ hA₀D]
  · intro X hX Y hY hne
    simp only [M, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₀A₂
    · exact hA₀B
    · exact hA₀C
    · exact hA₀D
    · exact hA₀A₂.symm
    · exact (hne rfl).elim
    · exact hA₂B
    · exact hA₂C
    · exact hA₂D
    · exact hA₀B.symm
    · exact hA₂B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hBD
    · exact hA₀C.symm
    · exact hA₂C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
    · exact hCD
    · exact hA₀D.symm
    · exact hA₂D.symm
    · exact hBD.symm
    · exact hCD.symm
    · exact (hne rfl).elim

/-- Decidable check of Step 1 for `n = 22`, `|K| = 73`: from `a2 <= 4`, `2*a2 + b2 <= 14`, a
`w = 10*|E ∩ B| + |E ∩ A|` 1-swap-optimal `5`-matching `M₃` always reaches `(2*a3 + b3 <= 10 ∧ (a3, b3) != (0, 10)) ∨ (a3 = 4 ∧ b3 = 3)`. -/
private def checkStepM3_73 : Bool :=
  (List.range 5).all fun a2 =>
    (List.range 15).all fun b2 =>
      if 14 < 2 * a2 + b2 then true else
      (List.range 6).all fun c0 =>
        (List.range (6 - c0)).all fun c1 =>
          (List.range (6 - c0 - c1)).all fun c23 =>
            (List.range (6 - c0 - c1 - c23)).all fun c10 =>
              (List.range (6 - c0 - c1 - c23 - c10)).all fun c11 =>
                let c20 := 5 - c0 - c1 - c23 - c10 - c11
                let m_lt2 := c0 + c1
                let m_ge2 := c23 + c10 + c11 + c20
                let m_lt10 := c0 + c1 + c23
                let m_ge10 := c10 + c11 + c20
                let m_ge11 := c11 + c20
                let m_lt20 := 5 - c20
                let m_ge20 := c20
                (List.range (a2 + 1)).all fun tA =>
                  if tA < c1 + 2 * c23 + c11 then true else
                  if c1 + 3 * c23 + 2 * c11 + c20 < tA then true else
                  (List.range (b2 + 1)).all fun tB =>
                    if tB < c10 + c11 + 2 * c20 then true else
                    if c10 + c11 + 3 * c20 < tB then true else
                    let RA := a2 - tA
                    let RB := b2 - tB
                    if 7 < RA + RB then true else
                    if 0 < RA && 0 < c0 && 3 * (5 - c0) + (if c0 ≤ 1 then 0 else (3 * c0) / 2) < 10 then true else
                    if 0 < RA && 0 < m_lt2 && 2 + 3 * m_ge2 < RA + RB then true else
                    if 0 < RB && 0 < m_lt10 && 3 * m_ge10 + (if m_lt10 ≤ 1 then 0 else (3 * m_lt10) / 2) < 9 then true else
                    if 0 < RB && 0 < m_lt20 && 4 + 3 * m_ge20 < RB then true else
                    if RB == 4 && m_ge20 == 0 && 0 < RA && m_ge11 ≤ 1 then true else
                    let a3 := a2 - tA
                    let b3 := b2 - tB + tA
                    decide ((2 * a3 + b3 ≤ 10 ∧ ¬ (a3 = 0 ∧ b3 = 10)) ∨ (a3 = 4 ∧ b3 = 3))

set_option maxHeartbeats 4000000 in
private theorem checkStepM3_73_ok : checkStepM3_73 = true := by decide +kernel

private lemma checkStepM3_73_sound (hok : checkStepM3_73 = true)
    {a2 b2 c0 c1 c23 c10 c11 c20 tA tB : ℕ}
    (ha2 : a2 ≤ 4) (hE : 2 * a2 + b2 ≤ 14)
    (hc_sum : c0 + c1 + c23 + c10 + c11 + c20 = 5)
    (htA_lo : c1 + 2 * c23 + c11 ≤ tA) (htA_hi : tA ≤ c1 + 3 * c23 + 2 * c11 + c20) (htA_le : tA ≤ a2)
    (htB_lo : c10 + c11 + 2 * c20 ≤ tB) (htB_hi : tB ≤ c10 + c11 + 3 * c20) (htB_le : tB ≤ b2)
    (hR7 : (a2 - tA) + (b2 - tB) ≤ 7)
    (hRA_deg : 0 < a2 - tA → 0 < c0 → 10 ≤ 3 * (5 - c0) + (if c0 ≤ 1 then 0 else (3 * c0) / 2))
    (hRA_cross : 0 < a2 - tA → 0 < c0 + c1 → (a2 - tA) + (b2 - tB) ≤ 2 + 3 * (c23 + c10 + c11 + c20))
    (hRB_deg : 0 < b2 - tB → 0 < c0 + c1 + c23 →
      9 ≤ 3 * (c10 + c11 + c20) + (if c0 + c1 + c23 ≤ 1 then 0 else (3 * (c0 + c1 + c23)) / 2))
    (hRB_cross : 0 < b2 - tB → 0 < 5 - c20 → b2 - tB ≤ 4 + 3 * c20)
    (hRB4 : b2 - tB = 4 → c20 = 0 → 0 < a2 - tA → 2 ≤ c11 + c20) :
    (2 * (a2 - tA) + (b2 - tB + tA) ≤ 10 ∧ ¬ (a2 - tA = 0 ∧ b2 - tB + tA = 10)) ∨
    (a2 - tA = 4 ∧ b2 - tB + tA = 3) := by
  dsimp only [checkStepM3_73] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h1 := hok a2 (by omega) b2 (by omega)
  rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c0 (by omega) c1 (by omega) c23 (by omega) c10 (by omega) c11 (by omega)
  have hc20 : 5 - c0 - c1 - c23 - c10 - c11 = c20 := by omega
  rw [hc20] at h2
  have h3 := h2 tA (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at h3
  simp only [List.all_eq_true, List.mem_range] at h3
  have h4 := h3 tB (by omega)
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h4
  have g1 : ¬ ((0 < a2 - tA && 0 < c0 && 3 * (5 - c0) + (if c0 ≤ 1 then 0 else (3 * c0) / 2) < 10) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hA, h0⟩, hlt⟩; have := hRA_deg hA h0; omega
  have g2 : ¬ ((0 < a2 - tA && 0 < c0 + c1 && 2 + 3 * (c23 + c10 + c11 + c20) < a2 - tA + (b2 - tB)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hA, h01⟩, hlt⟩; have := hRA_cross hA h01; omega
  have g3 : ¬ ((0 < b2 - tB && 0 < c0 + c1 + c23 &&
      3 * (c10 + c11 + c20) + (if c0 + c1 + c23 ≤ 1 then 0 else (3 * (c0 + c1 + c23)) / 2) < 9) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hB, hlt10⟩, hlt⟩; have := hRB_deg hB hlt10; omega
  have g4 : ¬ ((0 < b2 - tB && 0 < 5 - c20 && 4 + 3 * c20 < b2 - tB) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hB, hlt20⟩, hlt⟩; have := hRB_cross hB hlt20; omega
  have g5 : ¬ ((b2 - tB == 4 && c20 == 0 && 0 < a2 - tA && c11 + c20 ≤ 1) = true) := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro ⟨⟨⟨hb4, hc0'⟩, hA⟩, hle1⟩; have := hRB4 hb4 hc0' hA; omega
  rw [if_neg g1, if_neg g2, if_neg g3, if_neg g4, if_neg g5] at h4
  simp only [decide_eq_true_eq] at h4
  exact h4

/-- Decidable check of Step 2 for `n = 22`, `|K| = 73`: handles `(a3 = 4 ∧ b3 = 3)` in addition to `checkStepM4`. -/
private def checkStepM4_43 : Bool :=
  (List.range 5).all fun tA =>
    (List.range 5).all fun m0 =>
      (List.range (5 - m0)).all fun m1 =>
        (List.range (5 - m0 - m1)).all fun m2 =>
          let m3 := 4 - m0 - m1 - m2
          let tB := m1 + 2 * m2 + 3 * m3
          if 3 < tB then true else
          if 12 < tA + tB then true else
          let RA := 4 - tA
          let RB := 3 - tB
          if 0 < RA && tA < m0 then true else
          if 0 < RB && 2 < m0 then true else
          if 0 < RB && m0 == 2 && 3 < RB then true else
          if 0 < RB && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < RB then true else
          let a4 := 4 - tA
          let b4 := 3 - tB + tA
          let sc := if 1 ≤ a4 && 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4
          decide (sc ≤ 45)

private theorem checkStepM4_43_ok : checkStepM4_43 = true := by decide

private lemma checkStepM4_43_sound (hok : checkStepM4_43 = true)
    {tA m0 m1 m2 m3 : ℕ}
    (hm : m0 + m1 + m2 + m3 = 4)
    (htA : tA ≤ 4) (htB : m1 + 2 * m2 + 3 * m3 ≤ 3) (ht12 : tA + (m1 + 2 * m2 + 3 * m3) ≤ 12)
    (hRA : tA < 4 → m0 ≤ tA)
    (hRB : m1 + 2 * m2 + 3 * m3 < 3 →
      m0 ≤ 2 ∧ (m0 = 2 → 3 - (m1 + 2 * m2 + 3 * m3) ≤ 3) ∧
      (0 < m0 + m1 → 3 - (m1 + 2 * m2 + 3 * m3) ≤ 4 + 3 * (m2 + m3))) :
    let a4 := 4 - tA
    let b4 := 3 - (m1 + 2 * m2 + 3 * m3) + tA
    (if 1 ≤ a4 ∧ 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4) ≤ 45 := by
  dsimp only [checkStepM4_43] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h2 := hok tA (by omega) m0 (by omega) m1 (by omega) m2 (by omega)
  have hm3 : 4 - m0 - m1 - m2 = m3 := by omega
  rw [hm3, if_neg (by omega), if_neg (by omega)] at h2
  have hc1 : ¬ ((0 < 4 - tA && tA < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hlt⟩; have := hRA (by omega); omega
  have hc2 : ¬ ((0 < 3 - (m1 + 2 * m2 + 3 * m3) && 2 < m0) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨hpos, hgt⟩; have := (hRB (by omega)).1; omega
  have hc3 : ¬ ((0 < 3 - (m1 + 2 * m2 + 3 * m3) && m0 == 2 && 3 < 3 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; intro ⟨⟨hpos, hm2⟩, hgt⟩; have := (hRB (by omega)).2.1 hm2; omega
  have hc4 : ¬ ((0 < 3 - (m1 + 2 * m2 + 3 * m3) && 0 < m0 + m1 && 4 + 3 * (m2 + m3) < 3 - (m1 + 2 * m2 + 3 * m3)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; intro ⟨⟨hpos, hm01⟩, hgt⟩; have := (hRB (by omega)).2.2 hm01; omega
  rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4] at h2
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
  dsimp only
  by_cases hcond : 1 ≤ 4 - tA ∧ 2 ≤ 3 - (m1 + 2 * m2 + 3 * m3) + tA
  · rw [if_pos hcond]; rw [if_pos hcond] at h2; exact h2
  · rw [if_neg hcond]; rw [if_neg hcond] at h2; exact h2

/-- Close any `K₃` on `Fin 22` with `53 <= |K₃| <= 58` and `(2*a3 + b3 <= 10 ∧ (a3, b3) != (0, 10)) ∨ (a3 = 4 ∧ b3 = 3)`
in `Fin 19` via one lex-optimal `4`-matching `M₄` + `close_k18_le54_hitD9_le45`. -/
private lemma close_k3_le58_col19 {K₃ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₃, A.card = 3)
    (linear : ∀ A ∈ K₃, ∀ B ∈ K₃, A ≠ B → (A ∩ B).card ≤ 1)
    (hge53 : 53 ≤ K₃.card) (hle58 : K₃.card ≤ 58)
    (hcond3 :
      let a3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card
      let b3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9).card
      (2 * a3 + b3 ≤ 10 ∧ ¬ (a3 = 0 ∧ b3 = 10)) ∨ (a3 = 4 ∧ b3 = 3)) :
    ∃ c : {A // A ∈ K₃} → Fin 19, ∀ A B : {A // A ∈ K₃}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let A3 := (univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10
  let B3 := (univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9
  obtain ⟨M₄, hM₄sub, hM₄card, hM₄disj, n0, n1, n2, n3, hn_sum, htB4_eq, hRA4, hRB4⟩ :=
    exists_m4_lex_opt_n22 unif linear hge53
  let K₄ := K₃ \ M₄
  have hK₄_unif : ∀ A ∈ K₄, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₄_lin : ∀ A ∈ K₄, ∀ B ∈ K₄, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₄_le54 : K₄.card ≤ 54 := by dsimp only [K₄]; rw [card_sdiff_of_subset hM₄sub, hM₄card]; omega
  obtain ⟨hA4_eq, hB4_eq⟩ := peel_D10_D9_exact unif linear hM₄sub hM₄disj
  have htA4_le : ((M₄.biUnion id) ∩ A3).card ≤ A3.card := card_le_card inter_subset_right
  have htB4_le : ((M₄.biUnion id) ∩ B3).card ≤ B3.card := card_le_card inter_subset_right
  have ht12_4 : ((M₄.biUnion id) ∩ A3).card + ((M₄.biUnion id) ∩ B3).card ≤ 12 := by
    have hAB3_disj : Disjoint ((M₄.biUnion id) ∩ A3) ((M₄.biUnion id) ∩ B3) :=
      disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp (mem_inter.mp h1).2).2
        have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
    have hsub : ((M₄.biUnion id) ∩ A3) ∪ ((M₄.biUnion id) ∩ B3) ⊆ M₄.biUnion id :=
      union_subset inter_subset_left inter_subset_left
    have hV4 : (M₄.biUnion id).card = 12 := by
      have hpw : (M₄ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hM₄disj X hX Y hY hne
      rw [card_biUnion hpw]
      calc ∑ X ∈ M₄, X.card = ∑ _X ∈ M₄, 3 := sum_congr rfl fun X hX => unif X (hM₄sub hX)
        _ = 12 := by rw [sum_const, smul_eq_mul, hM₄card]
    rw [← card_union_of_disjoint hAB3_disj]; exact (card_le_card hsub).trans (by omega)
  change ((M₄.biUnion id) ∩ B3).card = n1 + 2 * n2 + 3 * n3 at htB4_eq
  change ((M₄.biUnion id) ∩ A3).card < A3.card → n0 ≤ ((M₄.biUnion id) ∩ A3).card at hRA4
  change ((M₄.biUnion id) ∩ B3).card < B3.card →
    n0 ≤ 2 ∧ (n0 = 2 → B3.card - ((M₄.biUnion id) ∩ B3).card ≤ 3) ∧
    (0 < n0 + n1 → B3.card - ((M₄.biUnion id) ∩ B3).card ≤ 4 + 3 * (n2 + n3)) at hRB4
  have hscore4 :
      let a4 := ((univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 10).card
      let b4 := ((univ : Finset (Fin 22)).filter fun v => (K₄.filter fun B => v ∈ B).card = 9).card
      (if 1 ≤ a4 ∧ 2 ≤ b4 then 10 * a4 + 9 * b4 - (b4 - 1) else 10 * a4 + 9 * b4) ≤ 45 := by
    dsimp only
    rw [hA4_eq, hB4_eq, htB4_eq]
    change (2 * A3.card + B3.card ≤ 10 ∧ ¬ (A3.card = 0 ∧ B3.card = 10)) ∨ (A3.card = 4 ∧ B3.card = 3) at hcond3
    rcases hcond3 with ⟨hE3, hne010⟩ | ⟨hA3_4, hB3_3⟩
    · exact checkStepM4_sound checkStepM4_ok hE3 hne010 hn_sum htA4_le
        (by rw [← htB4_eq]; exact htB4_le) (by rw [← htB4_eq]; exact ht12_4) hRA4
        (by rw [← htB4_eq]; exact hRB4)
    · have hA3_4' : ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card = 4 := hA3_4
      have hB3_3' : ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun E => v ∈ E).card = 9).card = 3 := hB3_3
      rw [hA3_4] at htA4_le hRA4
      rw [hB3_3] at htB4_le hRB4
      rw [hA3_4', hB3_3']
      exact checkStepM4_43_sound checkStepM4_43_ok hn_sum htA4_le
        (by rw [← htB4_eq]; exact htB4_le) (by rw [← htB4_eq]; exact ht12_4) hRA4
        (by rw [← htB4_eq]; exact hRB4)
  have hhit45 := hitD9_le_45_of_score hK₄_unif hK₄_lin hscore4
  obtain ⟨c18, hc18⟩ := close_k18_le54_hitD9_le45 54 K₄ le_rfl hK₄_le54 hK₄_unif hK₄_lin
    (E19N22K6770.vertex_deg_le_10_n22 hK₄_unif hK₄_lin) hhit45
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 18) ⟨hM₄sub, hM₄disj⟩ ⟨c18, hc18⟩

/-- Close `K₂` (`|K₂| = 63`, `|D10(K₂)| <= 4`, `2*|D10(K₂)| + |D9(K₂)| <= 14`) in `Fin 20` via a
`w = 10*|E ∩ B| + |E ∩ A|` 1-swap-optimal `5`-matching `M₃` + `close_k3_le58_col19`. -/
private lemma close_k2_63_col20 {K₂ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₂, A.card = 3)
    (linear : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1)
    (h63 : K₂.card = 63)
    (ha2_le4 : ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10).card ≤ 4)
    (hE14 : 2 * ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10).card +
            ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9).card ≤ 14) :
    ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let A2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10
  let B2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9
  change A2.card ≤ 4 at ha2_le4
  change 2 * A2.card + B2.card ≤ 14 at hE14
  have hAB_disj : Disjoint A2 B2 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  let AllM5 := (K₂.powersetCard 5).filter fun M => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
  have hAll_ne : AllM5.Nonempty := by
    obtain ⟨M₀, hsub, hcard, hdisj⟩ := exists_m5_of_k63_E14 unif linear h63 hE14
    exact ⟨M₀, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, hdisj⟩⟩
  let wE : Finset (Fin 22) → ℕ := fun E => 10 * (E ∩ B2).card + (E ∩ A2).card
  let sc : Finset (Finset (Fin 22)) → ℕ := fun M => 10 * ((M.biUnion id) ∩ B2).card + ((M.biUnion id) ∩ A2).card
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image AllM5 sc hAll_ne
  have hMsub : M ⊆ K₂ := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).1
  have hMcard : M.card = 5 := (mem_powersetCard.mp (mem_filter.mp hM_mem).1).2
  have hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F := (mem_filter.mp hM_mem).2
  have hswap : ∀ E ∈ M, ∀ F ∈ K₂, F ∉ M → (∀ G ∈ M.erase E, Disjoint F G) → wE F ≤ wE E := by
    intro E hEM F hFK hFM hFdisj
    let M' := insert F (M.erase E)
    have hM'sub : M' ⊆ K₂ := insert_subset hFK ((erase_subset _ _).trans hMsub)
    have hF_not_er : F ∉ M.erase E := fun h => hFM (erase_subset _ _ h)
    have hM'card : M'.card = 5 := by rw [card_insert_of_notMem hF_not_er, card_erase_of_mem hEM, hMcard]
    have hM'disj : ∀ X ∈ M', ∀ Y ∈ M', X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hne
      rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
      · exact (hne rfl).elim
      · exact hFdisj Y hY'
      · exact (hFdisj X hX').symm
      · exact hMdisj X (erase_subset _ _ hX') Y (erase_subset _ _ hY') hne
    have hle := hM_max M' (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hM'sub, hM'card⟩, hM'disj⟩)
    dsimp only [sc] at hle
    rw [card_biUnion_inter_eq_sum hM'disj, card_biUnion_inter_eq_sum hM'disj,
        card_biUnion_inter_eq_sum hMdisj, card_biUnion_inter_eq_sum hMdisj] at hle
    dsimp only [M'] at hle
    rw [sum_insert hF_not_er, sum_insert hF_not_er, ← add_sum_erase M _ hEM, ← add_sum_erase M _ hEM] at hle
    dsimp only [wE]; omega
  -- Partition `M` into the 6 weight buckets.
  let W0 := M.filter fun E => wE E = 0
  let W1 := M.filter fun E => wE E = 1
  let W23 := M.filter fun E => 2 ≤ wE E ∧ wE E ≤ 3
  let W10 := M.filter fun E => wE E = 10
  let W11 := M.filter fun E => 11 ≤ wE E ∧ wE E ≤ 12
  let W20 := M.filter fun E => 20 ≤ wE E
  have hE_cases : ∀ E ∈ M, wE E = 0 ∨ wE E = 1 ∨ (2 ≤ wE E ∧ wE E ≤ 3) ∨ wE E = 10 ∨ (11 ≤ wE E ∧ wE E ≤ 12) ∨ 20 ≤ wE E := by
    intro E hEM
    have hsum3 : (E ∩ A2).card + (E ∩ B2).card ≤ 3 := by
      have hd : Disjoint (E ∩ A2) (E ∩ B2) := hAB_disj.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hd]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (by rw [unif E (hMsub hEM)])
    dsimp only [wE]; omega
  have hW_part : M = W0 ∪ W1 ∪ W23 ∪ W10 ∪ W11 ∪ W20 := by
    ext E; simp only [W0, W1, W23, W10, W11, W20, mem_union, mem_filter]
    constructor
    · intro hEM
      rcases hE_cases E hEM with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hEM, h⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hEM, h⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hEM, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hEM, h⟩))
      · exact Or.inl (Or.inr ⟨hEM, h⟩)
      · exact Or.inr ⟨hEM, h⟩
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  have hd01 : Disjoint W0 W1 := disjoint_left.mpr fun E h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd01_23 : Disjoint (W0 ∪ W1) W23 := disjoint_left.mpr fun E h1 h2 => by
    have := (mem_filter.mp h2).2; rcases mem_union.mp h1 with h | h <;> have := (mem_filter.mp h).2 <;> omega
  have hd_10 : Disjoint (W0 ∪ W1 ∪ W23) W10 := disjoint_left.mpr fun E h1 h2 => by
    have := (mem_filter.mp h2).2
    simp only [mem_union] at h1; rcases h1 with (h | h) | h <;> have := (mem_filter.mp h).2 <;> omega
  have hd_11 : Disjoint (W0 ∪ W1 ∪ W23 ∪ W10) W11 := disjoint_left.mpr fun E h1 h2 => by
    have := (mem_filter.mp h2).2
    simp only [mem_union] at h1; rcases h1 with ((h | h) | h) | h <;> have := (mem_filter.mp h).2 <;> omega
  have hd_20 : Disjoint (W0 ∪ W1 ∪ W23 ∪ W10 ∪ W11) W20 := disjoint_left.mpr fun E h1 h2 => by
    have := (mem_filter.mp h2).2
    simp only [mem_union] at h1; rcases h1 with (((h | h) | h) | h) | h <;> have := (mem_filter.mp h).2 <;> omega
  have hc_sum : W0.card + W1.card + W23.card + W10.card + W11.card + W20.card = 5 := by
    have hc := congrArg card hW_part
    rw [hMcard, card_union_of_disjoint hd_20, card_union_of_disjoint hd_11, card_union_of_disjoint hd_10,
        card_union_of_disjoint hd01_23, card_union_of_disjoint hd01] at hc; omega
  have hEA_bds : ∀ E ∈ M, (E ∩ A2).card + (E ∩ B2).card ≤ 3 := fun E hEM => by
    have hd : Disjoint (E ∩ A2) (E ∩ B2) := hAB_disj.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (by rw [unif E (hMsub hEM)])
  have htA_bounds : W1.card + 2 * W23.card + W11.card ≤ ((M.biUnion id) ∩ A2).card ∧
      ((M.biUnion id) ∩ A2).card ≤ W1.card + 3 * W23.card + 2 * W11.card + W20.card := by
    rw [card_biUnion_inter_eq_sum hMdisj, hW_part, sum_union hd_20, sum_union hd_11, sum_union hd_10,
        sum_union hd01_23, sum_union hd01]
    have s0 : ∑ E ∈ W0, (E ∩ A2).card = 0 := sum_eq_zero fun E hE => by have := (mem_filter.mp hE).2; dsimp only [wE] at this; omega
    have s1 : ∑ E ∈ W1, (E ∩ A2).card = W1.card := by
      calc _ = ∑ _E ∈ W1, 1 := sum_congr rfl fun E hE => by
            have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
        _ = W1.card := by simp
    have s23_lo : 2 * W23.card ≤ ∑ E ∈ W23, (E ∩ A2).card := by
      calc 2 * W23.card = ∑ _E ∈ W23, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun E hE => by have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
    have s23_hi : ∑ E ∈ W23, (E ∩ A2).card ≤ 3 * W23.card := by
      calc _ ≤ ∑ _E ∈ W23, 3 := sum_le_sum fun E hE => by have := hEA_bds E (mem_filter.mp hE).1; omega
        _ = 3 * W23.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s10 : ∑ E ∈ W10, (E ∩ A2).card = 0 := sum_eq_zero fun E hE => by
      have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
    have s11_lo : W11.card ≤ ∑ E ∈ W11, (E ∩ A2).card := by
      calc W11.card = ∑ _E ∈ W11, 1 := by simp
        _ ≤ _ := sum_le_sum fun E hE => by have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
    have s11_hi : ∑ E ∈ W11, (E ∩ A2).card ≤ 2 * W11.card := by
      calc _ ≤ ∑ _E ∈ W11, 2 := sum_le_sum fun E hE => by have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
        _ = 2 * W11.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have s20_hi : ∑ E ∈ W20, (E ∩ A2).card ≤ W20.card := by
      calc _ ≤ ∑ _E ∈ W20, 1 := sum_le_sum fun E hE => by have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
        _ = W20.card := by simp
    omega
  have htB_bounds : W10.card + W11.card + 2 * W20.card ≤ ((M.biUnion id) ∩ B2).card ∧
      ((M.biUnion id) ∩ B2).card ≤ W10.card + W11.card + 3 * W20.card := by
    rw [card_biUnion_inter_eq_sum hMdisj, hW_part, sum_union hd_20, sum_union hd_11, sum_union hd_10,
        sum_union hd01_23, sum_union hd01]
    have s0 : ∑ E ∈ W0, (E ∩ B2).card = 0 := sum_eq_zero fun E hE => by have := (mem_filter.mp hE).2; dsimp only [wE] at this; omega
    have s1 : ∑ E ∈ W1, (E ∩ B2).card = 0 := sum_eq_zero fun E hE => by have := (mem_filter.mp hE).2; dsimp only [wE] at this; omega
    have s23 : ∑ E ∈ W23, (E ∩ B2).card = 0 := sum_eq_zero fun E hE => by have := (mem_filter.mp hE).2; dsimp only [wE] at this; omega
    have s10 : ∑ E ∈ W10, (E ∩ B2).card = W10.card := by
      calc _ = ∑ _E ∈ W10, 1 := sum_congr rfl fun E hE => by
            have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
        _ = W10.card := by simp
    have s11 : ∑ E ∈ W11, (E ∩ B2).card = W11.card := by
      calc _ = ∑ _E ∈ W11, 1 := sum_congr rfl fun E hE => by
            have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
        _ = W11.card := by simp
    have s20_lo : 2 * W20.card ≤ ∑ E ∈ W20, (E ∩ B2).card := by
      calc 2 * W20.card = ∑ _E ∈ W20, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun E hE => by have := (mem_filter.mp hE).2; have := hEA_bds E (mem_filter.mp hE).1; dsimp only [wE] at *; omega
    have s20_hi : ∑ E ∈ W20, (E ∩ B2).card ≤ 3 * W20.card := by
      calc _ ≤ ∑ _E ∈ W20, 3 := sum_le_sum fun E hE => by have := hEA_bds E (mem_filter.mp hE).1; omega
        _ = 3 * W20.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  -- Helper: general `Bad = {E ∈ M | wE E < thresh}` single-vertex degree bound.
  have hbad_deg_bd : ∀ (thresh : ℕ) (v : Fin 22), v ∉ M.biUnion id →
      (∀ F ∈ K₂, v ∈ F → thresh ≤ wE F) →
      let Bad := M.filter fun E => wE E < thresh
      Bad.Nonempty →
      (K₂.filter fun F => v ∈ F).card ≤ 3 * (5 - Bad.card) + (if Bad.card ≤ 1 then 0 else (3 * Bad.card) / 2) := by
    intro thresh v hv_notM hv_w Bad hBad_ne
    have hno_swap : ∀ F ∈ K₂, v ∈ F →
        ((F.erase v) ∩ ((M \ Bad).biUnion id)).Nonempty ∨
        2 ≤ (Bad.filter fun E => (F ∩ E).Nonempty).card := by
      intro F hFK hvF; by_contra hboth; push Not at hboth
      rcases hboth with ⟨hnoG, hlt2⟩
      have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
      have hFw : thresh ≤ wE F := hv_w F hFK hvF
      have hF_disj_G : ∀ G ∈ M \ Bad, Disjoint F G := fun G hG => disjoint_left.mpr fun x hxF hxG => by
        have hxv : x ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hxG⟩)
        exact notMem_empty x (hnoG ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxF⟩, mem_biUnion.mpr ⟨G, hG, hxG⟩⟩)
      by_cases hhit_ne : (Bad.filter fun E => (F ∩ E).Nonempty).Nonempty
      · obtain ⟨E, hE⟩ := hhit_ne
        have hEB := (mem_filter.mp hE).1; have hEM := (mem_filter.mp hEB).1
        have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG => by
          by_cases hGB : G ∈ Bad
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            have h2 : ({E, G} : Finset (Finset (Fin 22))) ⊆ Bad.filter fun X => (F ∩ X).Nonempty :=
              insert_subset hE (singleton_subset_iff.mpr (mem_filter.mpr ⟨hGB, nonempty_iff_ne_empty.mpr hne⟩))
            have hle := card_le_card h2; rw [card_pair (mem_erase.mp hG).1.symm] at hle; omega
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGB⟩)
        have hle := hswap E hEM F hFK hFM hFdisj; have := (mem_filter.mp hEB).2; omega
      · obtain ⟨E₀, hE₀⟩ := hBad_ne; have hE₀M := (mem_filter.mp hE₀).1
        have hFdisj : ∀ G ∈ M.erase E₀, Disjoint F G := fun G hG => by
          by_cases hGB : G ∈ Bad
          · rw [disjoint_iff_inter_eq_empty]; by_contra hne
            exact hhit_ne ⟨G, mem_filter.mpr ⟨hGB, nonempty_iff_ne_empty.mpr hne⟩⟩
          · exact hF_disj_G G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGB⟩)
        have hle := hswap E₀ hE₀M F hFK hFM hFdisj; have := (mem_filter.mp hE₀).2; omega
    have hbd := deg_le_of_no_single_hit_bad unif linear hMsub hMdisj (filter_subset _ _) hv_notM hno_swap
    have hdiff : (M \ Bad).card = 5 - Bad.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
    rw [hdiff] at hbd; exact hbd
  -- Helper: general `High = {E ∈ M | thresh <= wE E}` pair-forcing lemma.
  have hpair_force : ∀ (thresh : ℕ) {Target : Finset (Fin 22)} {v : Fin 22},
      v ∉ M.biUnion id → Disjoint Target (M.biUnion id) →
      (M.filter fun E => wE E < thresh).Nonempty →
      (∀ u ∈ Target, ∀ F ∈ K₂, v ∈ F → u ∈ F → u ≠ v → thresh ≤ wE F) →
      ∀ u ∈ Target, ∀ F ∈ K₂, v ∈ F → u ∈ F → u ≠ v →
        ∀ w ∈ (F.erase v).erase u, w ∈ (M.filter fun E => thresh ≤ wE E).biUnion id := by
    intro thresh Target v hv_notM hTdisj hLow_ne hpair_w u huT F hFK hvF huF huv w hw_er
    by_contra hw_notH
    have hwFv := (mem_erase.mp hw_er).2
    have hFeq : F = {v, u, w} := by
      have hsub : ({v, u, w} : Finset (Fin 22)) ⊆ F :=
        insert_subset hvF (insert_subset huF (singleton_subset_iff.mpr (mem_erase.mp hwFv).2))
      have h3 : ({v, u, w} : Finset (Fin 22)).card = 3 := by
        rw [card_insert_of_notMem (by simp [huv.symm, (mem_erase.mp hwFv).1.symm]), card_pair (mem_erase.mp hw_er).1.symm]
      exact (eq_of_subset_of_card_le hsub (by rw [unif F hFK, h3])).symm
    have hFM : F ∉ M := fun hFM => hv_notM (mem_biUnion.mpr ⟨F, hFM, hvF⟩)
    have hFw : thresh ≤ wE F := hpair_w u huT F hFK hvF huF huv
    have hF_disj_except : ∀ E ∈ M, w ∉ E → Disjoint F E := fun E hEM hwE =>
      disjoint_left.mpr fun z hzF hzE => by
        rw [hFeq, mem_insert, mem_insert, mem_singleton] at hzF
        rcases hzF with rfl | rfl | rfl
        · exact hv_notM (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
        · exact disjoint_left.mp hTdisj huT (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
        · exact hwE hzE
    by_cases hwM : w ∈ M.biUnion id
    · obtain ⟨E, hEM, hwE⟩ := mem_biUnion.mp hwM
      have hEw_lt : wE E < thresh := by
        by_contra hge; exact hw_notH (mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hEM, by omega⟩, hwE⟩)
      have hle := hswap E hEM F hFK hFM (fun G hG => hF_disj_except G (erase_subset _ _ hG)
        (fun hwG => disjoint_left.mp (hMdisj E hEM G (erase_subset _ _ hG) (mem_erase.mp hG).1.symm) hwE hwG))
      omega
    · obtain ⟨E, hEL⟩ := hLow_ne; have hEM := (mem_filter.mp hEL).1
      have hle := hswap E hEM F hFK hFM (fun G hG => hF_disj_except G (erase_subset _ _ hG)
        (fun hwG => hwM (mem_biUnion.mpr ⟨G, erase_subset _ _ hG, hwG⟩)))
      have := (mem_filter.mp hEL).2; omega
  let RA_set := A2 \ M.biUnion id
  let RB_set := B2 \ M.biUnion id
  have hRA_eq : RA_set.card = A2.card - ((M.biUnion id) ∩ A2).card := by
    have hsd := card_sdiff_add_card_inter A2 (M.biUnion id); dsimp only [RA_set]; rw [inter_comm] at hsd; omega
  have hRB_eq : RB_set.card = B2.card - ((M.biUnion id) ∩ B2).card := by
    have hsd := card_sdiff_add_card_inter B2 (M.biUnion id); dsimp only [RB_set]; rw [inter_comm] at hsd; omega
  have hR_disj : Disjoint RA_set RB_set := hAB_disj.mono sdiff_subset sdiff_subset
  have hR7 : RA_set.card + RB_set.card ≤ 7 := by
    have hV : (M.biUnion id).card = 15 := by
      have hpw : (M : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hMdisj X hX Y hY hne
      rw [card_biUnion hpw]
      calc ∑ X ∈ M, X.card = ∑ _X ∈ M, 3 := sum_congr rfl fun X hX => unif X (hMsub hX)
        _ = 15 := by rw [sum_const, smul_eq_mul, hMcard]
    have hsub : RA_set ∪ RB_set ⊆ (univ : Finset (Fin 22)) \ M.biUnion id :=
      union_subset (fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩)
        (fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hR_disj, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hV] at hle
    exact hle
  -- Check the 5 minimal 1-swap properties for `checkStepM3_73_sound`.
  have hRA_deg : 0 < A2.card - ((M.biUnion id) ∩ A2).card → 0 < W0.card →
      10 ≤ 3 * (5 - W0.card) + (if W0.card ≤ 1 then 0 else (3 * W0.card) / 2) := by
    intro hRApos hW0pos
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < RA_set.card)
    have hW0_eq : M.filter (fun E => wE E < 1) = W0 := by
      ext E; simp only [W0, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have hbd := hbad_deg_bd 1 v (mem_sdiff.mp hv).2 (fun F _ hvF => by
      have h1 : 1 ≤ (F ∩ A2).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, (mem_sdiff.mp hv).1⟩⟩
      dsimp only [wE]; omega) (by rw [hW0_eq]; exact card_pos.mp hW0pos)
    rw [hW0_eq, (mem_filter.mp (mem_sdiff.mp hv).1).2] at hbd; exact hbd
  have hRA_cross : 0 < A2.card - ((M.biUnion id) ∩ A2).card → 0 < W0.card + W1.card →
      (A2.card - ((M.biUnion id) ∩ A2).card) + (B2.card - ((M.biUnion id) ∩ B2).card) ≤
        2 + 3 * (W23.card + W10.card + W11.card + W20.card) := by
    intro hRApos h01pos
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < RA_set.card)
    have hlt2_eq : M.filter (fun E => wE E < 2) = W0 ∪ W1 := by
      ext E; simp only [W0, W1, mem_filter, mem_union]; constructor
      · intro ⟨hEM, hlt⟩
        rcases hE_cases E hEM with h | h | h | h | h | h <;> try omega
        · exact Or.inl ⟨hEM, h⟩
        · exact Or.inr ⟨hEM, h⟩
      · rintro (⟨hEM, h0⟩ | ⟨hEM, h1⟩) <;> exact ⟨hEM, by omega⟩
    have hge2_eq : M.filter (fun E => 2 ≤ wE E) = W23 ∪ W10 ∪ W11 ∪ W20 := by
      ext E; simp only [W23, W10, W11, W20, mem_filter, mem_union]; constructor
      · intro ⟨hEM, hge⟩
        rcases hE_cases E hEM with h | h | h | h | h | h
        · omega
        · omega
        · exact Or.inl (Or.inl (Or.inl ⟨hEM, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hEM, h⟩))
        · exact Or.inl (Or.inr ⟨hEM, h⟩)
        · exact Or.inr ⟨hEM, h⟩
      · rintro (((h | h) | h) | h) <;> exact ⟨h.1, by omega⟩
    have hge2_card : (M.filter fun E => 2 ≤ wE E).card = W23.card + W10.card + W11.card + W20.card := by
      have hsp := card_filter_add_card_filter_not (s := M) (p := fun E => wE E < 2)
      have hnot : M.filter (fun E => ¬ wE E < 2) = M.filter (fun E => 2 ≤ wE E) := by
        ext E; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hlt2_eq, card_union_of_disjoint hd01, hnot, hMcard] at hsp; omega
    have hforce := hpair_force 2 (Target := RA_set ∪ RB_set) (v := v) (mem_sdiff.mp hv).2
      (disjoint_union_left.mpr ⟨disjoint_sdiff_self_left, disjoint_sdiff_self_left⟩)
      (by rw [hlt2_eq, nonempty_iff_ne_empty]; intro hemp; have := congrArg card hemp; rw [card_union_of_disjoint hd01, card_empty] at this; omega)
      (fun u hu F _ hvF huF huv => by
        rcases mem_union.mp hu with huA | huB
        · have h2 : 2 ≤ (F ∩ A2).card := (card_pair huv.symm) ▸ card_le_card
            (insert_subset (mem_inter.mpr ⟨hvF, (mem_sdiff.mp hv).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huF, (mem_sdiff.mp huA).1⟩)))
          dsimp only [wE]; omega
        · have h1B : 1 ≤ (F ∩ B2).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨huF, (mem_sdiff.mp huB).1⟩⟩
          dsimp only [wE]; omega)
    have hin := card_inter_target_le_high unif linear hMsub hMdisj (filter_subset _ _)
      (disjoint_union_left.mpr ⟨disjoint_sdiff_self_left, disjoint_sdiff_self_left⟩) hforce
    change (((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) ∩ (RA_set ∪ RB_set)).card ≤
      3 * (M.filter fun E => 2 ≤ wE E).card at hin
    rw [hge2_card] at hin
    have hNv20 : ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v).card = 20 :=
      deg10_neighbors_card unif linear (mem_filter.mp (mem_sdiff.mp hv).1).2
    have hsp := card_sdiff_add_card_inter ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) (RA_set ∪ RB_set)
    have hout : (((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ (RA_set ∪ RB_set)).card ≤ 22 - (RA_set ∪ RB_set).card := by
      have hsub : ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ (RA_set ∪ RB_set) ⊆ (univ : Finset (Fin 22)) \ (RA_set ∪ RB_set) :=
        fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
      have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; exact hle
    rw [card_union_of_disjoint hR_disj] at hout
    rw [← hRA_eq, ← hRB_eq]; omega
  have hRB_deg : 0 < B2.card - ((M.biUnion id) ∩ B2).card → 0 < W0.card + W1.card + W23.card →
      9 ≤ 3 * (W10.card + W11.card + W20.card) +
        (if W0.card + W1.card + W23.card ≤ 1 then 0 else (3 * (W0.card + W1.card + W23.card)) / 2) := by
    intro hRBpos hlt10pos
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < RB_set.card)
    have hlt10_eq : M.filter (fun E => wE E < 10) = W0 ∪ W1 ∪ W23 := by
      ext E; simp only [W0, W1, W23, mem_filter, mem_union]; constructor
      · intro ⟨hEM, hlt⟩
        rcases hE_cases E hEM with h | h | h | h | h | h <;> try omega
        · exact Or.inl (Or.inl ⟨hEM, h⟩)
        · exact Or.inl (Or.inr ⟨hEM, h⟩)
        · exact Or.inr ⟨hEM, h⟩
      · rintro ((⟨hEM, h⟩ | ⟨hEM, h⟩) | ⟨hEM, h⟩) <;> exact ⟨hEM, by omega⟩
    have hlt10_card : (M.filter fun E => wE E < 10).card = W0.card + W1.card + W23.card := by
      rw [hlt10_eq, card_union_of_disjoint hd01_23, card_union_of_disjoint hd01]
    have hbd := hbad_deg_bd 10 v (mem_sdiff.mp hv).2 (fun F _ hvF => by
      have h1 : 1 ≤ (F ∩ B2).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, (mem_sdiff.mp hv).1⟩⟩
      dsimp only [wE]; omega) (card_pos.mp (by omega))
    rw [hlt10_card, (mem_filter.mp (mem_sdiff.mp hv).1).2] at hbd
    have h5sub : 5 - (W0.card + W1.card + W23.card) = W10.card + W11.card + W20.card := by omega
    rw [h5sub] at hbd; exact hbd
  have hRB_cross : 0 < B2.card - ((M.biUnion id) ∩ B2).card → 0 < 5 - W20.card →
      B2.card - ((M.biUnion id) ∩ B2).card ≤ 4 + 3 * W20.card := by
    intro hRBpos hlt20pos
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < RB_set.card)
    have hlt20_card : (M.filter fun E => wE E < 20).card = 5 - W20.card := by
      have hsp := card_filter_add_card_filter_not (s := M) (p := fun E => wE E < 20)
      have hnot : M.filter (fun E => ¬ wE E < 20) = W20 := by
        ext E; simp only [W20, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hnot, hMcard] at hsp; omega
    have hge20_eq : M.filter (fun E => 20 ≤ wE E) = W20 := rfl
    have hforce := hpair_force 20 (Target := RB_set) (v := v) (mem_sdiff.mp hv).2 disjoint_sdiff_self_left
      (card_pos.mp (by omega))
      (fun u hu F _ hvF huF huv => by
        have h2 : 2 ≤ (F ∩ B2).card := (card_pair huv.symm) ▸ card_le_card
          (insert_subset (mem_inter.mpr ⟨hvF, (mem_sdiff.mp hv).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huF, (mem_sdiff.mp hu).1⟩)))
        dsimp only [wE]; omega)
    have hin := card_inter_target_le_high unif linear hMsub hMdisj (filter_subset _ _) disjoint_sdiff_self_left hforce
    change (((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) ∩ RB_set).card ≤
      3 * (M.filter fun E => 20 ≤ wE E).card at hin
    rw [hge20_eq] at hin
    have hNv18 : ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v).card = 18 := by
      let Sv := K₂.filter fun F => v ∈ F
      have hpw_v : (Sv : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase v) := by
        intro F₁ h1 F₂ h2 hne
        refine disjoint_left.mpr fun u hu1 hu2 => ?_
        have hsub : ({v, u} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
        have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
      change (Sv.biUnion fun F => F.erase v).card = 18; rw [card_biUnion hpw_v]
      have hv9 : Sv.card = 9 := (mem_filter.mp (mem_sdiff.mp hv).1).2
      calc ∑ F ∈ Sv, (F.erase v).card = ∑ _F ∈ Sv, 2 :=
            sum_congr rfl fun F hF => by rw [card_erase_of_mem (mem_filter.mp hF).2, unif F (mem_filter.mp hF).1]
        _ = 18 := by rw [sum_const, smul_eq_mul, hv9]
    have hsp := card_sdiff_add_card_inter ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) RB_set
    have hout : (((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ RB_set).card ≤ 22 - RB_set.card := by
      have hsub : ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) \ RB_set ⊆ (univ : Finset (Fin 22)) \ RB_set :=
        fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
      have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; exact hle
    rw [← hRB_eq]; omega
  -- Our 5-line lemma: `RB = 4 ∧ W20 = 0 ∧ RA > 0 → 2 ≤ W11 + W20`!
  have hRB4 : B2.card - ((M.biUnion id) ∩ B2).card = 4 → W20.card = 0 →
      0 < A2.card - ((M.biUnion id) ∩ A2).card → 2 ≤ W11.card + W20.card := by
    intro hRB_eq4 hW20_0 hRApos
    by_contra hlt2
    obtain ⟨v, hvRA⟩ := card_pos.mp (by omega : 0 < RA_set.card)
    have hW20_empty : W20 = ∅ := card_eq_zero.mp hW20_0
    have hge11_eq : M.filter (fun E => 11 ≤ wE E) = W11 ∪ W20 := by
      ext E; simp only [W11, W20, mem_filter, mem_union]; constructor
      · intro ⟨hEM, hge⟩
        rcases hE_cases E hEM with h | h | h | h | h | h <;> try omega
        · exact Or.inl ⟨hEM, h⟩
        · exact Or.inr ⟨hEM, h⟩
      · rintro (⟨hEM, h⟩ | ⟨hEM, h⟩) <;> exact ⟨hEM, by omega⟩
    have hlt11_ne : (M.filter fun E => wE E < 11).Nonempty := by
      have hsp := card_filter_add_card_filter_not (s := M) (p := fun E => wE E < 11)
      have hnot : M.filter (fun E => ¬ wE E < 11) = W11 ∪ W20 := by
        rw [← hge11_eq]; ext E; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      have hd1120 : Disjoint W11 W20 := disjoint_left.mpr fun E h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [hnot, card_union_of_disjoint hd1120, hMcard] at hsp
      exact card_pos.mp (by omega)
    -- For every `u ∈ RB_set`, `Nu = univ \ RB_set`, so `v ∈ RA_set ⊆ Nu`, hence `v` is paired with `u`!
    have hpair_vu : ∀ u ∈ RB_set, ∃ F ∈ K₂, v ∈ F ∧ u ∈ F := by
      intro u huRB
      let Su := K₂.filter fun F => u ∈ F
      have hpw_u : (Su : Set (Finset (Fin 22))).PairwiseDisjoint (fun F => F.erase u) := by
        intro F₁ h1 F₂ h2 hne
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have hsub : ({u, x} : Finset (Fin 22)) ⊆ F₁ ∩ F₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
        have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hx1).1.symm] at hle; omega
      let Nu := Su.biUnion fun F => F.erase u
      have hNu18 : Nu.card = 18 := by
        dsimp only [Nu]; rw [card_biUnion hpw_u]
        have hu9 : Su.card = 9 := (mem_filter.mp (mem_sdiff.mp huRB).1).2
        calc ∑ F ∈ Su, (F.erase u).card = ∑ _F ∈ Su, 2 :=
              sum_congr rfl fun F hF => by rw [card_erase_of_mem (mem_filter.mp hF).2, unif F (mem_filter.mp hF).1]
          _ = 18 := by rw [sum_const, smul_eq_mul, hu9]
      have hNu_disj_RB : Nu ⊆ (univ : Finset (Fin 22)) \ RB_set := by
        intro u' hu'Nu
        refine mem_sdiff.mpr ⟨mem_univ u', fun hu'RB => ?_⟩
        obtain ⟨F, hFSu, hu'F⟩ := mem_biUnion.mp hu'Nu
        have hFK := (mem_filter.mp hFSu).1; have huF := (mem_filter.mp hFSu).2
        have h1w : ((F.erase u).erase u').card = 1 := by
          rw [card_erase_of_mem hu'F, card_erase_of_mem huF, unif F hFK]
        obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1w
        have hw_er : w ∈ (F.erase u).erase u' := hw_eq ▸ mem_singleton_self w
        have hlt20_ne : (M.filter fun E => wE E < 20).Nonempty := by
          have hsp := card_filter_add_card_filter_not (s := M) (p := fun E => wE E < 20)
          have hnot : M.filter (fun E => ¬ wE E < 20) = W20 := by
            ext E; simp only [W20, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          rw [hnot, hW20_0, hMcard] at hsp; exact card_pos.mp (by omega)
        have hwH := hpair_force 20 (Target := RB_set) (v := u) (mem_sdiff.mp huRB).2 disjoint_sdiff_self_left hlt20_ne
          (fun z hz G _ huG hzG hzu => by
            have h2 : 2 ≤ (G ∩ B2).card := (card_pair hzu.symm) ▸ card_le_card
              (insert_subset (mem_inter.mpr ⟨huG, (mem_sdiff.mp huRB).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzG, (mem_sdiff.mp hz).1⟩)))
            dsimp only [wE]; omega)
          u' hu'RB F hFK huF (mem_erase.mp hu'F).2 (mem_erase.mp hu'F).1 w hw_er
        have hge20_empty : (M.filter fun E => 20 ≤ wE E) = ∅ := hW20_empty
        rw [hge20_empty, biUnion_empty] at hwH; exact notMem_empty _ hwH
      have hNu_eq : Nu = (univ : Finset (Fin 22)) \ RB_set :=
        eq_of_subset_of_card_le hNu_disj_RB (by rw [hNu18, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
      have hv_in_Nu : v ∈ Nu := by rw [hNu_eq]; exact mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hR_disj hvRA⟩
      obtain ⟨F, hFSu, hvF⟩ := mem_biUnion.mp hv_in_Nu
      exact ⟨F, (mem_filter.mp hFSu).1, (mem_erase.mp hvF).2, (mem_filter.mp hFSu).2⟩
    -- Therefore `RB_set ⊆ Nv ∩ RB_set`, whose cardinality is `<= 3 * (W11 ∪ W20).card <= 3 < 4`!
    have hforce11 := hpair_force 11 (Target := RB_set) (v := v) (mem_sdiff.mp hvRA).2 disjoint_sdiff_self_left hlt11_ne
      (fun u hu F _ hvF huF _ => by
        have h1A : 1 ≤ (F ∩ A2).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, (mem_sdiff.mp hvRA).1⟩⟩
        have h1B : 1 ≤ (F ∩ B2).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨huF, (mem_sdiff.mp hu).1⟩⟩
        dsimp only [wE]; omega)
    have hin := card_inter_target_le_high unif linear hMsub hMdisj (filter_subset _ _) disjoint_sdiff_self_left hforce11
    have hsub_RB : RB_set ⊆ ((K₂.filter fun F => v ∈ F).biUnion fun F => F.erase v) ∩ RB_set := by
      intro u huRB
      obtain ⟨F, hFK, hvF, huF⟩ := hpair_vu u huRB
      have huv : u ≠ v := fun h => disjoint_left.mp hR_disj hvRA (h ▸ huRB)
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨F, mem_filter.mpr ⟨hFK, hvF⟩, mem_erase.mpr ⟨huv, huF⟩⟩, huRB⟩
    have hd1120 : Disjoint W11 W20 := disjoint_left.mpr fun E h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hle4 := (card_le_card hsub_RB).trans hin
    rw [hge11_eq, card_union_of_disjoint hd1120] at hle4; omega
  have hstep3 := checkStepM3_73_sound checkStepM3_73_ok ha2_le4 hE14 hc_sum
    htA_bounds.1 htA_bounds.2 (card_le_card inter_subset_right)
    htB_bounds.1 htB_bounds.2 (card_le_card inter_subset_right)
    (by rw [← hRA_eq, ← hRB_eq]; exact hR7)
    hRA_deg hRA_cross hRB_deg hRB_cross hRB4
  let K₃ := K₂ \ M
  have hK₃_unif : ∀ A ∈ K₃, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₃_lin : ∀ A ∈ K₃, ∀ B ∈ K₃, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₃_card : K₃.card = 58 := by dsimp only [K₃]; rw [card_sdiff_of_subset hMsub, hMcard]; omega
  obtain ⟨hA3_eq, hB3_eq⟩ := peel_D10_D9_exact unif linear hMsub hMdisj
  have hcond3 :
      let a3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card
      let b3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9).card
      (2 * a3 + b3 ≤ 10 ∧ ¬ (a3 = 0 ∧ b3 = 10)) ∨ (a3 = 4 ∧ b3 = 3) := by
    dsimp only; rw [hA3_eq, hB3_eq]; exact hstep3
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 19) ⟨hMsub, hMdisj⟩
    (close_k3_le58_col19 hK₃_unif hK₃_lin (by rw [hK₃_card]; omega) hK₃_card.le hcond3)

set_option maxHeartbeats 1600000 in
/-- **Main Theorem for `n = 22`, `|K| = 73`**:
Peel a maximal `5`-matching `M₁` (`|K₁| <= 68`, `|D10(K₁)| <= 7`), then peel a `D10`-1-swap-optimal
`5`-matching `M₂` (`|K₂| <= 63`, `|D10(K₂)| <= 4`, `2*|D10(K₂)| + |D9(K₂)| <= 14`).
If `|K₂| <= 62`, close via two lex-optimal `4`-matchings (`M₃, M₄`).
If `|K₂| = 63`, close via `close_k2_63_col20` (`M₃` of size `5` + `M₄` of size `4` + `Fin 18` zero-boost). -/
theorem close_n22_k73 (K : Finset (Finset (Fin 22)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h73 : K.card = 73) :
    ∃ c : {A // A ∈ K} → Fin 22,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨M₁, hM₁, hM₁5⟩ := E19N22K6770.exists_maximal_m5_n22 unif linear (by omega)
  let K₁ := K \ M₁
  have hK₁_unif : ∀ A ∈ K₁, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₁_lin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₁_le68 : K₁.card ≤ 68 := by dsimp only [K₁]; rw [card_sdiff_of_subset hM₁.1.1]; omega
  by_cases hle65 : K₁.card ≤ 65
  · exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 21) hM₁.1
      (E19N22K6770.close_n22_le65_col21 K₁ hK₁_unif hK₁_lin hle65)
  have hD₁_le7 : ((univ : Finset (Fin 22)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10).card ≤ 7 := by
    have hV1 : 15 ≤ (M₁.biUnion id).card := by
      have hpw : (M₁ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hM₁.1.2 X hX Y hY hne
      rw [card_biUnion hpw]
      calc 15 ≤ 3 * M₁.card := by omega
        _ = ∑ _X ∈ M₁, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ X ∈ M₁, X.card := sum_congr rfl fun X hX => (unif X (hM₁.1.1 hX)).symm
    have hsub : ((univ : Finset (Fin 22)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10) ⊆
        (univ : Finset (Fin 22)) \ M₁.biUnion id := by
      intro v hvD
      refine mem_sdiff.mpr ⟨mem_univ v, fun hvM => ?_⟩
      obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hvM
      have h10 := (mem_filter.mp hvD).2
      have hsub' : K₁.filter (fun B => v ∈ B) ⊆ (K.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'
      rw [card_erase_of_mem (mem_filter.mpr ⟨hM₁.1.1 hEM, hvE⟩)] at hle
      have h10K := E19N22K6770.vertex_deg_le_10_n22 unif linear v; omega
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨M₂, hM₂sub, hM₂card, hM₂disj, hR4⟩ := exists_m5_d10_opt_n22 hK₁_unif hK₁_lin (by omega) hD₁_le7
  let K₂ := K₁ \ M₂
  have hK₂_unif : ∀ A ∈ K₂, A.card = 3 := fun A hA => hK₁_unif A (sdiff_subset hA)
  have hK₂_lin : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₂_ge61 : 61 ≤ K₂.card := by dsimp only [K₂]; rw [card_sdiff_of_subset hM₂sub, hM₂card]; omega
  have hK₂_le63 : K₂.card ≤ 63 := by dsimp only [K₂]; rw [card_sdiff_of_subset hM₂sub, hM₂card]; omega
  let A2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10
  let B2 := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9
  have ha2_le4 : A2.card ≤ 4 := by
    refine (card_le_card fun v hv => ?_).trans hR4
    have h10_2 := (mem_filter.mp hv).2
    have hle1 : (K₂.filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have h10_1 : (K₁.filter fun B => v ∈ B).card = 10 := by have := E19N22K6770.vertex_deg_le_10_n22 hK₁_unif hK₁_lin v; omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, h10_1⟩, fun hvM₂ => ?_⟩
    obtain ⟨E, hEM₂, hvE⟩ := mem_biUnion.mp hvM₂
    have hsub' : K₂.filter (fun B => v ∈ B) ⊆ (K₁.filter fun B => v ∈ B).erase E := fun B hB =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM₂),
        mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
    have hle := card_le_card hsub'
    rw [card_erase_of_mem (mem_filter.mpr ⟨hM₂sub hEM₂, hvE⟩)] at hle; omega
  have hE2_le14 : 2 * A2.card + B2.card ≤ 14 := by
    have hdeg10_K := E19N22K6770.vertex_deg_le_10_n22 unif linear
    have hV1 : (M₁.biUnion id).card = 3 * M₁.card := by
      have hpw : (M₁ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hM₁.1.2 X hX Y hY hne
      rw [card_biUnion hpw]
      calc ∑ X ∈ M₁, X.card = ∑ _X ∈ M₁, 3 := sum_congr rfl fun X hX => unif X (hM₁.1.1 hX)
        _ = 3 * M₁.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hV2 : (M₂.biUnion id).card = 15 := by
      have hpw : (M₂ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hM₂disj X hX Y hY hne
      rw [card_biUnion hpw]
      calc ∑ X ∈ M₂, X.card = ∑ _X ∈ M₂, 3 := sum_congr rfl fun X hX => hK₁_unif X (hM₂sub hX)
        _ = 15 := by rw [sum_const, smul_eq_mul, hM₂card]
    let cov : Fin 22 → ℕ := fun v =>
      (if v ∈ M₁.biUnion id then 1 else 0) + (if v ∈ M₂.biUnion id then 1 else 0)
    have hsum_cov : ∑ v : Fin 22, cov v = 3 * M₁.card + 15 := by
      dsimp only [cov]; rw [sum_add_distrib, sum_ite_one_eq_card_n22, sum_ite_one_eq_card_n22, hV1, hV2]
    have hdeg_cov : ∀ v : Fin 22, (K₂.filter fun B => v ∈ B).card + cov v ≤ 10 := by
      intro v
      have hdrop1 : (K₁.filter fun B => v ∈ B).card + (if v ∈ M₁.biUnion id then 1 else 0) ≤
          (K.filter fun B => v ∈ B).card := by
        split_ifs with hv
        · obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hv
          have hsub : K₁.filter (fun B => v ∈ B) ⊆ (K.filter fun B => v ∈ B).erase E := fun B hB =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
              mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_filter.mpr ⟨hM₁.1.1 hEM, hvE⟩)] at hle
          have hpos : 0 < (K.filter fun B => v ∈ B).card := card_pos.mpr ⟨E, mem_filter.mpr ⟨hM₁.1.1 hEM, hvE⟩⟩
          omega
        · have := card_le_card (filter_subset_filter (fun B => v ∈ B) (sdiff_subset : K₁ ⊆ K)); omega
      have hdrop2 : (K₂.filter fun B => v ∈ B).card + (if v ∈ M₂.biUnion id then 1 else 0) ≤
          (K₁.filter fun B => v ∈ B).card := by
        split_ifs with hv
        · obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hv
          have hsub : K₂.filter (fun B => v ∈ B) ⊆ (K₁.filter fun B => v ∈ B).erase E := fun B hB =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
              mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_filter.mpr ⟨hM₂sub hEM, hvE⟩)] at hle
          have hpos : 0 < (K₁.filter fun B => v ∈ B).card := card_pos.mpr ⟨E, mem_filter.mpr ⟨hM₂sub hEM, hvE⟩⟩
          omega
        · have := card_le_card (filter_subset_filter (fun B => v ∈ B) (sdiff_subset : K₂ ⊆ K₁)); omega
      have h10 := hdeg10_K v; dsimp only [cov]; omega
    have hpt : ∀ v : Fin 22, (if v ∈ A2 then 2 else if v ∈ B2 then 1 else 0) + cov v ≤ 2 := by
      intro v; have hdc := hdeg_cov v
      by_cases hA : v ∈ A2
      · rw [if_pos hA]; have h10 := (mem_filter.mp hA).2; omega
      · rw [if_neg hA]
        by_cases hB : v ∈ B2
        · rw [if_pos hB]; have h9 := (mem_filter.mp hB).2; omega
        · rw [if_neg hB]; dsimp only [cov]; split_ifs <;> omega
    have hAB_disj : Disjoint A2 B2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsum_pt : ∑ v : Fin 22, ((if v ∈ A2 then 2 else if v ∈ B2 then 1 else 0) + cov v) ≤ 44 := by
      calc _ ≤ ∑ _v : Fin 22, 2 := sum_le_sum fun v _ => hpt v
        _ = 44 := by simp
    rw [sum_add_distrib] at hsum_pt
    have hsum_AB : ∑ v : Fin 22, (if v ∈ A2 then 2 else if v ∈ B2 then 1 else 0) = 2 * A2.card + B2.card := by
      have h1 : ∀ v : Fin 22, (if v ∈ A2 then 2 else if v ∈ B2 then 1 else 0) =
          (if v ∈ A2 then 2 else 0) + (if v ∈ B2 then 1 else 0) := fun v => by
        by_cases hA : v ∈ A2
        · have hB : v ∉ B2 := disjoint_left.mp hAB_disj hA
          simp [hA, hB]
        · simp [hA]
      rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib]
      have sA : ∑ v : Fin 22, (if v ∈ A2 then 2 else 0) = 2 * A2.card := by
        rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
      have sB : ∑ v : Fin 22, (if v ∈ B2 then 1 else 0) = B2.card := sum_ite_one_eq_card_n22 B2
      omega
    omega
  have hcol20 : ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    by_cases h63eq : K₂.card = 63
    · exact close_k2_63_col20 hK₂_unif hK₂_lin h63eq ha2_le4 hE2_le14
    · -- `61 <= |K₂| <= 62`: same 2-step lex-optimal `4`-matching peel as `|K| = 72`.
      obtain ⟨M₃, hM₃sub, hM₃card, hM₃disj, m0, m1, m2, m3, hm_sum, htB3_eq, hRA3, hRB3⟩ :=
        exists_m4_lex_opt_n22 hK₂_unif hK₂_lin (by omega)
      let K₃ := K₂ \ M₃
      have hK₃_unif : ∀ A ∈ K₃, A.card = 3 := fun A hA => hK₂_unif A (sdiff_subset hA)
      have hK₃_lin : ∀ A ∈ K₃, ∀ B ∈ K₃, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
        hK₂_lin A (sdiff_subset hA) B (sdiff_subset hB)
      have hK₃_le58 : K₃.card ≤ 58 := by dsimp only [K₃]; rw [card_sdiff_of_subset hM₃sub, hM₃card]; omega
      have hK₃_ge57 : 57 ≤ K₃.card := by dsimp only [K₃]; rw [card_sdiff_of_subset hM₃sub, hM₃card]; omega
      obtain ⟨hA3_eq, hB3_eq⟩ := peel_D10_D9_exact hK₂_unif hK₂_lin hM₃sub hM₃disj
      have htA3_le : ((M₃.biUnion id) ∩ A2).card ≤ A2.card := card_le_card inter_subset_right
      have htB3_le : ((M₃.biUnion id) ∩ B2).card ≤ B2.card := card_le_card inter_subset_right
      have ht12_3 : ((M₃.biUnion id) ∩ A2).card + ((M₃.biUnion id) ∩ B2).card ≤ 12 := by
        have hAB2_disj : Disjoint ((M₃.biUnion id) ∩ A2) ((M₃.biUnion id) ∩ B2) :=
          disjoint_left.mpr fun v h1 h2 => by
            have := (mem_filter.mp (mem_inter.mp h1).2).2
            have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
        have hsub : ((M₃.biUnion id) ∩ A2) ∪ ((M₃.biUnion id) ∩ B2) ⊆ M₃.biUnion id :=
          union_subset inter_subset_left inter_subset_left
        have hV3 : (M₃.biUnion id).card = 12 := by
          have hpw : (M₃ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun X hX Y hY hne => hM₃disj X hX Y hY hne
          rw [card_biUnion hpw]
          calc ∑ X ∈ M₃, X.card = ∑ _X ∈ M₃, 3 := sum_congr rfl fun X hX => hK₂_unif X (hM₃sub hX)
            _ = 12 := by rw [sum_const, smul_eq_mul, hM₃card]
        rw [← card_union_of_disjoint hAB2_disj]; exact (card_le_card hsub).trans (by omega)
      change ((M₃.biUnion id) ∩ B2).card = m1 + 2 * m2 + 3 * m3 at htB3_eq
      change ((M₃.biUnion id) ∩ A2).card < A2.card → m0 ≤ ((M₃.biUnion id) ∩ A2).card at hRA3
      change ((M₃.biUnion id) ∩ B2).card < B2.card →
        m0 ≤ 2 ∧ (m0 = 2 → B2.card - ((M₃.biUnion id) ∩ B2).card ≤ 3) ∧
        (0 < m0 + m1 → B2.card - ((M₃.biUnion id) ∩ B2).card ≤ 4 + 3 * (m2 + m3)) at hRB3
      have hstep3 := checkStepM3_sound checkStepM3_ok hE2_le14 hm_sum htA3_le
        (by rw [← htB3_eq]; exact htB3_le) (by rw [← htB3_eq]; exact ht12_3) hRA3
        (by rw [← htB3_eq]; exact hRB3)
      have hcond3 :
          let a3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card
          let b3 := ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9).card
          (2 * a3 + b3 ≤ 10 ∧ ¬ (a3 = 0 ∧ b3 = 10)) ∨ (a3 = 4 ∧ b3 = 3) := by
        dsimp only; rw [hA3_eq, hB3_eq, htB3_eq]; exact Or.inl hstep3
      exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 19) ⟨hM₃sub, hM₃disj⟩
        (close_k3_le58_col19 hK₃_unif hK₃_lin (by rw [card_sdiff_of_subset hM₃sub, hM₃card]; omega) hK₃_le58 hcond3)
  have hcol21 := MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 20) ⟨hM₂sub, hM₂disj⟩ hcol20
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 21) hM₁.1 hcol21

end E19N22K73

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro K unif linear _ h73
  exact E19N22K73.close_n22_k73 K unif linear h73
