import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-!
# Proof `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3.R1.H1` (`r = 3` Uniform `n = 22`, `|K| = 71`)

Proves 22-edge-colorability of every `3`-uniform linear hypergraph `K` on `Fin 22` with `|K| = 71`.

Method (Degree-10 Targeted Three-Peel + `Fin 19` 2-Blocker Kempe-Transfer):
1. Prove `close_k19_le57_deg10_le1`: any `3`-uniform linear hypergraph with `|K| <= 57`, max vertex
   degree `<= 10`, and at most `1` vertex of degree `10` is `19`-edge-colorable:
   - `|K| <= 49` closes directly by `Kempe-Bridge` on `Fin 19` (`checkN19_le49`);
   - `50 <= |K| <= 57` has a triple `T` completely avoiding the `<= 1` vertex of degree `10`, giving
     `d0, d1, d2 <= 8` in `K' = K.erase T`. All `10` surviving tuples (`checkN19_d8_57`) force a
     2-blocker `gamma` whose opposite singleton class has size `4`, and `|D10| <= 1` guarantees a
     degree-`<= 9` vertex in both `P = Bj \ {vj}` and `Q = Bk \ {vk}`, boosting `1` or `2` colors
     to size `>= 4` (`sum |M| >= 57 > 56`).
2. Given `K` on `Fin 22` with `|K| = 71`:
   - Peel a maximal `5`-matching `M1` (`|K1| <= 66`). If `|K1| <= 65`, close via `close_n22_le65_col21`.
   - At `|K1| = 66` (`|D10(K1)| <= 7`), peel a `5`-matching `M2` targeting `D10(K1)` so either
     `|K2| <= 60` (closed by `close_k20_le60_of_drop`), or `|K2| = 61` with `|D10(K2)| <= 5`,
     or `D10(K1)` is a 7-vertex Fano plane and `|D10(K2)| = 6` retains all Fano triples inside `D10(K2)`.
   - Peel a `4`-matching `M3` from `K2` covering at least `|D10(K2)| - 1` vertices of `D10(K2)`
     (using the 5-vertex disjoint-pair lemma for `|D10| = 5` and a Fano-triple + 4-vs-3 lemma for `|D10| = 6`),
     leaving `|K3| <= 57` and `|D10(K3)| <= 1`, closed by `close_k19_le57_deg10_le1`.
-/

namespace E19N22K71

open Finset
open scoped Classical

private def U {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 19) (v : Fin n) : Finset (Fin 19) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 19)
    (γ : Fin 19) : Finset (Fin n) :=
  T.filter fun v => γ ∈ U K' c v

private def M {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 19) (γ : Fin 19) :
    Finset (Finset (Fin n)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 19)
    (v : Fin n) : Finset (Fin 19) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper19 {n : ℕ} (K : Finset (Finset (Fin n))) (c : {A // A ∈ K} → Fin 19) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    (γ : Fin 19) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c) :
    ¬ ∃ (α : Fin 19) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 19, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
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
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper19 K' c) (γ : Fin 19) :
    (M K' c γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper19 K' c) (v : Fin n) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c) (γ : Fin 19) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 19} (γ : Fin 19) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    (γ : Fin 19) {v : Fin n} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card ≤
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
  let Copp : Finset (Fin 19) := univ.filter fun γ => γ ∉ U K' c vi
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
      let c' : {A // A ∈ K'} → Fin 19 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper19 K' c' := by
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

private lemma singleton_card_ge_3 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    3 ≤ (M (K.erase T) c α).card := by
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hU8 : (U (K.erase T) c vi).card ≤ 8 := by
    rw [U_card_eq hc vi]
    have heq : (K.erase T).filter (fun B => vi ∈ B) = (K.filter fun B => vi ∈ B).erase T := by
      ext B; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hviT⟩)]; omega
  have hcomp : 11 ≤ (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi) = univ \ U (K.erase T) c vi := by
      ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hkb := kempe_bridge_bound hTK unif linear hfull hc hvij hvik hvjk hT3 hαA
  have hpos : 1 ≤ (M (K.erase T) c α).card := by
    have h1 := H_card_le_M_card hTK linear (c := c) α
    rw [(mem_filter.mp hαA).2, card_singleton] at h1; exact h1
  omega

set_option maxHeartbeats 1600000 in
private lemma two_blocker_kempe_transfer {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9) (hdeg9_vk : (K.filter fun B => vk ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    {β : Fin 19} (hβvj : β ∉ U (K.erase T) c vj)
    (hno1 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1))
    (hno2 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (E.1 ∩ Bk.1.erase vk).Nonempty) :
    ((M (K.erase T) c β).filter fun E => (E ∩ Bj.1.erase vj).Nonempty).card = 2 ∧
    (β ∈ Aset (K.erase T) T c vi → (Aset (K.erase T) T c vk).card + 6 ≤ 3 * (M (K.erase T) c β).card) := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hγU_vj : γ ∈ U K' c vj := mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩
  have hβneγ : β ≠ γ := fun h => hβvj (h ▸ hγU_vj)
  have hBj_notT : ∀ z ∈ T, z ∈ Bj.1 → z = vj := by
    intro z hzT hzBj; by_contra hne
    have hsub : ({vj, z} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBj, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hBk_notT : ∀ z ∈ T, z ∈ Bk.1 → z = vk := by
    intro z hzT hzBk; by_contra hne
    have hsub : ({vk, z} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBk, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  let c' : {A // A ∈ K'} → Fin 19 := fun E =>
    if E = Bj then β else if c E = β ∧ (E.1 ∩ P).Nonempty then γ else c E
  have hCβ_disj_Bk : ∀ E : {A // A ∈ K'}, c E = β → (E.1 ∩ P).Nonempty → Disjoint E.1 Bk.1 := by
    intro E hcE hEP
    refine disjoint_left.mpr fun w hwE hwBk => ?_
    by_cases hwvk : w = vk
    · exact hno1 ⟨E, hcE, hEP, Or.inr (hwvk ▸ hwE)⟩
    · exact hno2 ⟨E, hcE, hEP, ⟨w, mem_inter.mpr ⟨hwE, mem_erase.mpr ⟨hwvk, hwBk⟩⟩⟩⟩
  have hc' : Proper19 K' c' := by
    intro E₁ E₂ hne hmeet heq
    dsimp only [c'] at heq
    by_cases h1j : E₁ = Bj <;> by_cases h2j : E₂ = Bj
    · exact hne (h1j.trans h2j.symm)
    · rw [if_pos h1j, if_neg h2j] at heq
      by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · rw [if_pos h2c] at heq; exact hβneγ heq
      · rw [if_neg h2c] at heq
        apply h2c; refine ⟨heq.symm, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hwBj : w ∈ Bj.1 := h1j ▸ (mem_inter.mp hw).1
        have hw2 : w ∈ E₂.1 := (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₂, h ▸ hw2, heq.symm⟩)
        exact ⟨w, mem_inter.mpr ⟨hw2, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_pos h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty
      · rw [if_pos h1c] at heq; exact hβneγ heq.symm
      · rw [if_neg h1c] at heq
        apply h1c; refine ⟨heq, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hw1 : w ∈ E₁.1 := (mem_inter.mp hw).1
        have hwBj : w ∈ Bj.1 := h2j ▸ (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₁, h ▸ hw1, heq⟩)
        exact ⟨w, mem_inter.mpr ⟨hw1, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_neg h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty <;> by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · exact hc E₁ E₂ hne hmeet (h1c.1.trans h2c.1.symm)
      · rw [if_pos h1c, if_neg h2c] at heq
        have h2M : E₂.1 ∈ M K' c γ := mem_filter.mpr ⟨E₂.2, E₂.2, heq.symm⟩
        rw [hMγ, mem_insert, mem_singleton] at h2M
        rcases h2M with hEq | hEq
        · exact h2j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr (hEq ▸ hmeet) (hCβ_disj_Bk E₁ h1c.1 h1c.2)
      · rw [if_neg h1c, if_pos h2c] at heq
        have h1M : E₁.1 ∈ M K' c γ := mem_filter.mpr ⟨E₁.2, E₁.2, heq⟩
        rw [hMγ, mem_insert, mem_singleton] at h1M
        rcases h1M with hEq | hEq
        · exact h1j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr
            (by rw [inter_comm]; exact hEq ▸ hmeet) (hCβ_disj_Bk E₂ h2c.1 h2c.2)
      · rw [if_neg h1c, if_neg h2c] at heq; exact hc E₁ E₂ hne hmeet heq
  let S_hit := (M K' c β).filter fun E => (E ∩ P).Nonempty
  have hBk_not_Shit : Bk.1 ∉ S_hit := by
    intro hmem
    obtain ⟨_, _, hcB⟩ := mem_filter.mp (mem_filter.mp hmem).1
    exact hβneγ (hcB.symm.trans hcBk)
  have hM'γ : M K' c' γ = insert Bk.1 S_hit := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · rw [if_pos hEj] at hcE'; exact (hβneγ hcE').elim
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · exact Or.inr ⟨⟨hEK', hEK', hEc.1⟩, hEc.2⟩
        · rw [if_neg hEc] at hcE'
          have hEM : E ∈ M K' c γ := mem_filter.mpr ⟨hEK', hEK', hcE'⟩
          rw [hMγ, mem_insert, mem_singleton] at hEM
          rcases hEM with hEq | hEq
          · exact (hEj (Subtype.ext hEq)).elim
          · exact Or.inl hEq
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hEP⟩)
      · refine ⟨Bk.2, Bk.2, ?_⟩
        dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_pos ⟨hcE, hEP⟩]
  have hH'γ : H K' T c' γ = {vk} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' γ := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'γ, mem_insert] at hEM
      rcases hEM with hEq | hmem
      · exact hBk_notT u huT (hEq ▸ huE)
      · obtain ⟨h1M, hEP⟩ := mem_filter.mp hmem
        obtain ⟨_, _, hcE⟩ := mem_filter.mp h1M
        rw [hT3] at huT; simp only [mem_insert, mem_singleton] at huT
        rcases huT with rfl | rfl | rfl
        · exact (hno1 ⟨E, hcE, hEP, Or.inl huE⟩).elim
        · exact (hβvj (mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩)).elim
        · exact (hno1 ⟨E, hcE, hEP, Or.inr huE⟩).elim
    · rintro rfl
      refine ⟨hvkT, Bk, hvkBk, ?_⟩
      dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
  have hγA' : γ ∈ Aset K' T c' vk := mem_filter.mpr ⟨mem_univ _, hH'γ⟩
  have hM'γ_ge3 : 3 ≤ (M K' c' γ).card :=
    singleton_card_ge_3 hTK unif linear hfull hc' hdeg9_vk hvjk.symm hvik.symm hvij.symm
      (hT3.trans triple_rev) hγA'
  have hShit_le2 : S_hit.card ≤ 2 := by
    have hex : ∀ E : {X // X ∈ S_hit}, ∃ w : {x // x ∈ P}, w.1 ∈ E.1 := fun E => by
      obtain ⟨w, hw⟩ := (mem_filter.mp E.2).2
      exact ⟨⟨w, (mem_inter.mp hw).2⟩, (mem_inter.mp hw).1⟩
    choose f hfE using hex
    have hinj : Function.Injective f := by
      intro E₁ E₂ heq; by_contra hne
      have hdisj := M_pairwiseDisjoint hc β (mem_filter.mp E₁.2).1 (mem_filter.mp E₂.2).1
        (fun e => hne (Subtype.ext e))
      exact disjoint_left.mp hdisj (hfE E₁) (heq ▸ hfE E₂)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hShit_eq2 : S_hit.card = 2 := by
    rw [hM'γ, card_insert_of_notMem hBk_not_Shit] at hM'γ_ge3; omega
  refine ⟨hShit_eq2, ?_⟩
  intro hβAi
  have hHβ : H K' T c β = {vi} := (mem_filter.mp hβAi).2
  have hβM_ge3 : 3 ≤ (M K' c β).card :=
    singleton_card_ge_3 hTK unif linear hfull hc hdeg9_vi hvij hvik hvjk hT3 hβAi
  have hBj_not_Mβ : Bj.1 ∉ M K' c β := by
    intro hmem; obtain ⟨_, _, hcB⟩ := mem_filter.mp hmem; exact hβneγ (hcB.symm.trans hcBj)
  have hM'β : M K' c' β = insert Bj.1 ((M K' c β) \ S_hit) := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · exact Or.inl (congrArg Subtype.val hEj)
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · rw [if_pos hEc] at hcE'; exact (hβneγ hcE'.symm).elim
        · rw [if_neg hEc] at hcE'
          refine Or.inr ⟨⟨hEK', hEK', hcE'⟩, fun h => hEc ⟨hcE', h.2⟩⟩
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hnot⟩)
      · refine ⟨Bj.2, Bj.2, ?_⟩; dsimp only [c']; rw [if_pos rfl]
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hnot ⟨⟨hEK', hEK', hcE⟩, h.2⟩)]; exact hcE
  have hM'β_card : (M K' c' β).card = (M K' c β).card - 1 := by
    have hnot : Bj.1 ∉ (M K' c β) \ S_hit := fun h => hBj_not_Mβ (mem_sdiff.mp h).1
    rw [hM'β, card_insert_of_notMem hnot, card_sdiff_of_subset (filter_subset _ _), hShit_eq2]
    omega
  have hH'β : H K' T c' β = {vi, vj} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' β := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'β, mem_insert, mem_sdiff] at hEM
      rcases hEM with hEq | ⟨hEMβ, _⟩
      · exact Or.inr (hBj_notT u huT (hEq ▸ huE))
      · obtain ⟨_, _, hcE⟩ := mem_filter.mp hEMβ
        have huH : u ∈ H K' T c β := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩⟩
        rw [hHβ, mem_singleton] at huH; exact Or.inl huH
    · rintro (hu | hu)
      · rw [hu]
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        obtain ⟨Bβ, hviBβ, hcBβ⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
        refine ⟨hviT, Bβ, hviBβ, ?_⟩
        have hne : Bβ ≠ Bj := fun h => hβneγ (hcBβ.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hne, if_neg (fun h => hno1 ⟨Bβ, h.1, h.2, Or.inl hviBβ⟩)]; exact hcBβ
      · rw [hu]; refine ⟨hvjT, Bj, hvjBj, ?_⟩; dsimp only [c']; rw [if_pos rfl]
  have hβ_not_U'vk : β ∉ U K' c' vk := by
    intro hmem
    have hvkH : vk ∈ H K' T c' β := mem_filter.mpr ⟨hvkT, hmem⟩
    rw [hH'β, mem_insert, mem_singleton] at hvkH
    rcases hvkH with h | h
    · exact hvik h.symm
    · exact hvjk h.symm
  have hAset_sub : insert γ (Aset K' T c vk) ⊆ Aset K' T c' vk := by
    intro δ hδ
    rw [mem_insert] at hδ
    rcases hδ with rfl | hδAk
    · exact hγA'
    · have hHδ : H K' T c δ = {vk} := (mem_filter.mp hδAk).2
      have hδneγ : δ ≠ γ := by
        intro h; rw [h] at hHδ
        have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
        rw [hHδ, mem_singleton] at hvjH; exact hvjk hvjH
      have hδneβ : δ ≠ β := by
        intro h; rw [h] at hHδ
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        rw [hHδ, mem_singleton] at hviH; exact hvik hviH
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨huT, E, huE, hcE'⟩
        dsimp only [c'] at hcE'
        by_cases hEj : E = Bj
        · rw [if_pos hEj] at hcE'; exact (hδneβ hcE'.symm).elim
        · rw [if_neg hEj] at hcE'
          by_cases hEc : c E = β ∧ (E.1 ∩ P).Nonempty
          · rw [if_pos hEc] at hcE'; exact (hδneγ hcE'.symm).elim
          · rw [if_neg hEc] at hcE'
            have huH : u ∈ H K' T c δ := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE'⟩⟩
            rw [hHδ, mem_singleton] at huH; exact huH
      · intro hu; rw [hu]
        have hvkH : vk ∈ H K' T c δ := by rw [hHδ]; exact mem_singleton_self vk
        obtain ⟨E, hvkE, hcE⟩ := (mem_filter.mp (mem_filter.mp hvkH).2).2
        refine ⟨hvkT, E, hvkE, ?_⟩
        have hEj : E ≠ Bj := fun h => hδneγ (hcE.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hδneβ (hcE.symm.trans h.1))]; exact hcE
  have hγ_not_Ak : γ ∉ Aset K' T c vk := by
    intro hmem
    have hHγ : H K' T c γ = {vk} := (mem_filter.mp hmem).2
    have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
    rw [hHγ, mem_singleton] at hvjH; exact hvjk hvjH
  have hAk_lt : (Aset K' T c vk).card + 1 ≤ (Aset K' T c' vk).card := by
    have hle := card_le_card hAset_sub
    rw [card_insert_of_notMem hγ_not_Ak] at hle; exact hle
  have h1m := one_move_bound hTK unif linear hfull hc' β hvkT hβ_not_U'vk
  change (Aset K' T c' vk).card + (H K' T c' β).card ≤ 3 * (M K' c' β).card at h1m
  rw [hH'β, card_pair hvij, hM'β_card] at h1m
  change (Aset K' T c vk).card + 6 ≤ 3 * (M K' c β).card
  omega

set_option maxHeartbeats 2400000 in
/-- **2-Blocker Boost on `Fin 19`**:
If `M(γ) = {Bj, Bk}`, `deg_K(vj) <= 9`, `deg_K(vk) <= 9`, `|Aset vi| = 4`, and `Bj \ {vj}` contains
a vertex of degree `<= 9` in `K`, then some `α ∈ Aset vi` hits `Bj \ {vj}` and satisfies
`|Aset vj| + 6 <= 3 * |M(α)|`. -/
private lemma two_blocker_boost_k19 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n}
    (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9)
    (hdeg9_vj : (K.filter fun B => vj ∈ B).card ≤ 9)
    (hdeg9_vk : (K.filter fun B => vk ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    (hPdrop : ∃ w ∈ Bj.1.erase vj, (K.filter fun A => w ∈ A).card ≤ 9)
    (hAi4 : (Aset (K.erase T) T c vi).card = 4) :
    ∃ α ∈ Aset (K.erase T) T c vi,
      (∃ E ∈ M (K.erase T) c α, vi ∈ E ∧ (E ∩ Bj.1.erase vj).Nonempty) ∧
      (Aset (K.erase T) T c vj).card + 6 ≤ 3 * (M (K.erase T) c α).card := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  have hQcard : Q.card = 2 := by rw [card_erase_of_mem hvkBk, unif Bk.1 (erase_subset _ _ Bk.2)]
  have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    exact hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
  have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
  have hP_notT : ∀ u ∈ P, u ∉ T := by
    intro u hu huT
    have hsub : ({vj, u} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hQ_notT : ∀ u ∈ Q, u ∉ T := by
    intro u hu huT
    have hsub : ({vk, u} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hγ_not_Uvi : γ ∉ U K' c vi := by
    intro hmem; obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  let Si := Aset K' T c vi
  have hSi_hit : ∀ α : {x // x ∈ Si}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ P ∪ Q, w ∈ B.1 := by
    intro α
    have hHα : H K' T c α.1 = {vi} := (mem_filter.mp α.2).2
    have hviH : vi ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
    have hαU : α.1 ∈ U K' c vi := (mem_filter.mp hviH).2
    obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα, mem_singleton] at huH
      by_contra hne
      exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
    have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnf
    obtain ⟨E, hcE, hnd⟩ := hnf
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    have hw_notT : w ∉ T := fun hwT => by
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hsub : ({vi, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwvi.symm] at hle; omega
    rcases hEM with hEq | hEq
    · exact ⟨B, hcB, hviB, w, mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩), hwB⟩
    · exact ⟨B, hcB, hviB, w, mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩), hwB⟩
  choose B_of hBc hBvi w_of hwPQ hwB using hSi_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hwvi : w_of α₁ ≠ vi := fun h => by
      rcases mem_union.mp (hwPQ α₁) with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w_of α₁} : Finset (Fin n)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBvi α₁, hBvi α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hPQ_card : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint hPQ_disj, hPcard, hQcard]
  have hwbij : Function.Bijective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hwinj, ?_⟩
    simp only [Fintype.card_coe]; rw [hAi4, hPQ_card]
  have h_vi_w_uniq : ∀ (E : {A // A ∈ K'}) (w : Fin n) (hw : w ∈ P ∪ Q),
      vi ∈ E.1 → w ∈ E.1 → ∃ α : {x // x ∈ Si}, E = B_of α ∧ w_of α = w := by
    intro E w hw hviE hwE
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    refine ⟨α, ?_, hwa⟩
    by_contra hne
    have hwvi : w ≠ vi := fun h => by
      rcases mem_union.mp hw with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w} : Finset (Fin n)) ⊆ E.1 ∩ (B_of α).1 :=
      insert_subset (mem_inter.mpr ⟨hviE, hBvi α⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE, hwa ▸ hwB α⟩))
    have hle := (card_le_card hsub).trans
      (linear E.1 (erase_subset _ _ E.2) (B_of α).1 (erase_subset _ _ (B_of α).2) (fun e => hne (Subtype.ext e)))
    rw [card_pair hwvi.symm] at hle; omega
  let Si_j := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ P).Nonempty
  let Si_k := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ Q).Nonempty
  have hSij_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_j ↔ w_of α ∈ P := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_left _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := Subtype.ext ((hBc α').symm.trans (hEeq ▸ hcE))
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwP
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwP⟩⟩
  have hSik_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_k ↔ w_of α ∈ Q := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_right _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := Subtype.ext ((hBc α').symm.trans (hEeq ▸ hcE))
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwQ
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwQ⟩⟩
  have hSij_disj_Sik : Disjoint Si_j Si_k := by
    refine disjoint_left.mpr fun α h1 h2 => ?_
    have hαSi : α ∈ Si := (mem_filter.mp h1).1
    exact disjoint_left.mp hPQ_disj ((hSij_iff ⟨α, hαSi⟩).mp h1) ((hSik_iff ⟨α, hαSi⟩).mp h2)
  have hSij_card : Si_j.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSij_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hPcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_left _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSij_iff α).mpr (hwa ▸ hw), hwa⟩
  have hSik_card : Si_k.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSik_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hQcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_right _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSik_iff α).mpr (hwa ▸ hw), hwa⟩
  let Br := K'.filter fun E => (E ∩ P).Nonempty ∧ (E ∩ Q).Nonempty
  have hBr_le4 : Br.card ≤ 4 := by
    have hex : ∀ E : {X // X ∈ Br}, ∃ pq : {x // x ∈ P} × {x // x ∈ Q}, pq.1.1 ∈ E.1 ∧ pq.2.1 ∈ E.1 := fun E => by
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_filter.mp E.2).2
      exact ⟨(⟨p, (mem_inter.mp hp).2⟩, ⟨q, (mem_inter.mp hq).2⟩), (mem_inter.mp hp).1, (mem_inter.mp hq).1⟩
    choose g hg1 hg2 using hex
    have hinj : Function.Injective g := by
      intro E₁ E₂ heq; by_contra hne
      have hpq : (g E₁).1.1 ≠ (g E₁).2.1 := fun h => disjoint_left.mp hPQ_disj (g E₁).1.2 (h ▸ (g E₁).2.2)
      have h12 : (g E₁).1.1 ∈ E₂.1 := by rw [heq]; exact hg1 E₂
      have h22 : (g E₁).2.1 ∈ E₂.1 := by rw [heq]; exact hg2 E₂
      have hsub : ({(g E₁).1.1, (g E₁).2.1} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
        insert_subset (mem_inter.mpr ⟨hg1 E₁, h12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg2 E₁, h22⟩))
      have hle := (card_le_card hsub).trans
        (linear E₁.1 (erase_subset _ _ (mem_filter.mp E₁.2).1)
                E₂.1 (erase_subset _ _ (mem_filter.mp E₂.2).1) (fun e => hne (Subtype.ext e)))
      rw [card_pair hpq] at hle; omega
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_prod, Fintype.card_coe] at hle; rw [hPcard, hQcard] at hle; exact hle
  have hBr_disj_T : ∀ E ∈ Br, Disjoint E T := by
    intro E hE
    obtain ⟨hEK', ⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_filter.mp hE
    have hpE : p ∈ E := (mem_inter.mp hp).1
    have hpP : p ∈ P := (mem_inter.mp hp).2
    have hqE : q ∈ E := (mem_inter.mp hq).1
    have hqQ : q ∈ Q := (mem_inter.mp hq).2
    refine disjoint_left.mpr fun z hzE hzT => ?_
    rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
    rcases hzT with hz | hz | hz
    · rw [hz] at hzE
      obtain ⟨α1, hE1, hw1⟩ := h_vi_w_uniq ⟨E, hEK'⟩ p (mem_union_left _ hpP) hzE hpE
      obtain ⟨α2, hE2, hw2⟩ := h_vi_w_uniq ⟨E, hEK'⟩ q (mem_union_right _ hqQ) hzE hqE
      have hαeq : α1 = α2 := Subtype.ext ((hBc α1).symm.trans (by rw [← hE1, hE2]; exact hBc α2))
      exact disjoint_left.mp hPQ_disj (hw1 ▸ hpP) (hαeq ▸ hw2 ▸ hqQ)
    · rw [hz] at hzE
      have hEne : E ≠ Bj.1 := fun h => disjoint_left.mp hBj_disj_Bk (h ▸ hqE) (mem_erase.mp hqQ).2
      have hsub : ({vj, p} : Finset (Fin n)) ⊆ E ∩ Bj.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvjBj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpE, (mem_erase.mp hpP).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bj.1 (erase_subset _ _ Bj.2) hEne)
      rw [card_pair (mem_erase.mp hpP).1.symm] at hle; omega
    · rw [hz] at hzE
      have hEne : E ≠ Bk.1 := fun h => disjoint_left.mp hBj_disj_Bk (mem_erase.mp hpP).2 (h ▸ hpE)
      have hsub : ({vk, q} : Finset (Fin n)) ⊆ E ∩ Bk.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvkBk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqE, (mem_erase.mp hqQ).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bk.1 (erase_subset _ _ Bk.2) hEne)
      rw [card_pair (mem_erase.mp hqQ).1.symm] at hle; omega
  by_contra hno_boost
  push Not at hno_boost
  have hSij_in_Br : ∀ α ∈ Si_j, (M K' c α ∩ Br).Nonempty := by
    intro α hα
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hαSi : α ∈ Si := (mem_filter.mp hα).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvk : α ∉ U K' c vk := fun h => by
      have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, h⟩
      rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (vi ∈ E.1 ∨ vj ∈ E.1) := by
      rintro ⟨E, hcE, hEQ, hvi | hvj⟩
      · have hαSik : α ∈ Si_k := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEQ⟩
        exact disjoint_left.mp hSij_disj_Sik hα hαSik
      · have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, mem_filter.mpr ⟨mem_univ _, E, hvj, hcE⟩⟩
        rw [hHα, mem_singleton] at hj; exact hvij hj.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (E.1 ∩ P).Nonempty := by
      rintro ⟨E, hcE, hEQ, hEP⟩
      have hmem : E.1 ∈ M K' c α ∩ Br := mem_inter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩
      rw [hemp] at hmem; exact notMem_empty _ hmem
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vj hvik hvij hvjk.symm
      (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ.trans pair_swap) hα_not_Uvk hno1 hno2).2 hαSi
    have hlt := hno_boost α hαSi (mem_filter.mp hα).2
    omega
  -- Degree-drop on Bj = {vj} ∪ P yields: 2 * |Coppj| > |Tj| + 4!
  let Tj := (K'.erase Bj.1).filter fun E => (E ∩ P).Nonempty
  let Coppj := univ.filter fun β : Fin 19 => β ∉ U K' c vj
  have hTj_vs_Coppj : Tj.card + 4 < 2 * Coppj.card := by
    have hCopp_eq : Coppj.card = 19 - (K'.filter fun B => vj ∈ B).card := by
      have hs : Coppj = univ \ U K' c vj := by ext β; simp [Coppj]
      rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, U_card_eq hc vj]
    have hTj_sum : Tj.card ≤ ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) := by
      have hsub : Tj ⊆ P.biUnion (fun p => (K'.erase Bj.1).filter fun E => p ∈ E) := by
        intro E hE
        obtain ⟨hE1, p, hp⟩ := mem_filter.mp hE
        exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).2, mem_filter.mpr ⟨hE1, (mem_inter.mp hp).1⟩⟩
      refine ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum fun p hp => ?_)
      have hpK : ((K'.erase Bj.1).filter fun E => p ∈ E) ⊆ (K.filter fun E => p ∈ E).erase Bj.1 := by
        intro E hE
        obtain ⟨hE1, hpE⟩ := mem_filter.mp hE
        exact mem_erase.mpr ⟨(mem_erase.mp hE1).1, mem_filter.mpr ⟨erase_subset _ _ (mem_erase.mp hE1).2, hpE⟩⟩
      have hle := card_le_card hpK
      rw [card_erase_of_mem (mem_filter.mpr ⟨erase_subset _ _ Bj.2, (mem_erase.mp hp).2⟩)] at hle
      exact hle
    obtain ⟨w, hwP, hwdeg9⟩ := hPdrop
    have hTj_le17 : Tj.card ≤ 17 := by
      have hlt : ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) ≤ 17 := by
        rw [← add_sum_erase P (fun p => (K.filter fun E => p ∈ E).card - 1) hwP]
        have hrest : ∑ p ∈ P.erase w, ((K.filter fun E => p ∈ E).card - 1) ≤ ∑ _p ∈ P.erase w, 9 :=
          sum_le_sum fun p _ => by have := hdeg10 p; omega
        rw [sum_const, smul_eq_mul, card_erase_of_mem hwP, hPcard] at hrest
        omega
      omega
    have hdvj' : (K'.filter fun B => vj ∈ B).card ≤ 8 := by
      have heq : K'.filter (fun B => vj ∈ B) = (K.filter fun B => vj ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvjT⟩)]; omega
    omega
  have hSi_sub_Coppj : Si ⊆ Coppj := by
    intro α hα; refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
    have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, hmem⟩
    rw [(mem_filter.mp hα).2, mem_singleton] at hj; exact hvij hj.symm
  let Rest := Coppj \ Si
  let Tcol : Fin 19 → Finset (Finset (Fin n)) := fun β => (M K' c β) ∩ Tj
  have hTcol_pw : (Coppj : Set (Fin 19)).PairwiseDisjoint Tcol := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hTcol_sub : Coppj.biUnion Tcol ⊆ Tj := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hsum_leTj : ∑ β ∈ Coppj, (Tcol β).card ≤ Tj.card := by
    have hle := card_le_card hTcol_sub
    rw [card_biUnion hTcol_pw] at hle; exact hle
  have hBr_sub_Tj : Br ⊆ Tj := by
    intro E hE
    obtain ⟨hEK', hEP, hEQ⟩ := mem_filter.mp hE
    have hEne : E ≠ Bj.1 := by
      intro h; obtain ⟨q, hq⟩ := hEQ
      exact disjoint_left.mp hBj_disj_Bk (h ▸ (mem_inter.mp hq).1) (mem_erase.mp (mem_inter.mp hq).2).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hEne, hEK'⟩, hEP⟩
  have hM_Tj_eq : ∀ β ∈ Coppj, Tcol β = (M K' c β).filter fun E => (E ∩ P).Nonempty := by
    intro β hβ
    have hβne : β ≠ γ := fun h => (mem_filter.mp hβ).2 (h ▸ mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩)
    ext E; simp only [Tcol, Tj, mem_inter, mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, ⟨_, _⟩, hEP⟩; exact ⟨h1, hEP⟩
    · rintro ⟨h1, hEP⟩
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp h1
      have hEne : E ≠ Bj.1 := fun h => hβne (hcE.symm.trans (by subst h; exact hcBj))
      exact ⟨h1, ⟨hEne, hEK'⟩, hEP⟩
  have hSij_lb : ∀ α ∈ Si_j, 1 + (M K' c α ∩ Br).card ≤ (Tcol α).card := by
    intro α hα
    obtain ⟨B, hBM, hviB, hBP⟩ := (mem_filter.mp hα).2
    have hB_not_Br : B ∉ M K' c α ∩ Br := fun h =>
      disjoint_left.mp (hBr_disj_T B (mem_inter.mp h).2) hviB hviT
    have hsub : insert B (M K' c α ∩ Br) ⊆ Tcol α := by
      intro E hE; rw [mem_insert] at hE
      rcases hE with rfl | hmem
      · rw [hM_Tj_eq α (hSi_sub_Coppj (mem_filter.mp hα).1)]; exact mem_filter.mpr ⟨hBM, hBP⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hmem).1, hBr_sub_Tj (mem_inter.mp hmem).2⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hB_not_Br] at hle; omega
  let Sik_br := Si_k.filter fun α => (M K' c α ∩ Br).Nonempty
  let Sik_no := Si_k \ Sik_br
  have hSik_br_lb : ∀ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ (Tcol α).card := fun α _ =>
    card_le_card (fun E hE => mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩)
  have hSik_no_lb : ∀ α ∈ Sik_no, 2 ≤ (Tcol α).card := by
    intro α hα
    have hαSik : α ∈ Si_k := (mem_sdiff.mp hα).1
    have hαSi : α ∈ Si := (mem_filter.mp hαSik).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvj : α ∉ U K' c vj := (mem_filter.mp (hSi_sub_Coppj hαSi)).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, hEP, hvi | hvk⟩
      · have hαSij : α ∈ Si_j := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEP⟩
        exact disjoint_left.mp hSij_disj_Sik hαSij hαSik
      · have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, mem_filter.mpr ⟨mem_univ _, E, hvk, hcE⟩⟩
        rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hα).2 (mem_filter.mpr ⟨hαSik, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vk hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hα_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq α (hSi_sub_Coppj hαSi), htr]
  let A1 := Rest.filter fun β => ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ vk ∈ E.1
  let A2 := (Rest \ A1).filter fun β => (M K' c β ∩ Br).Nonempty
  let A3 := (Rest \ A1) \ A2
  have hA1_le2 : A1.card ≤ 2 := by
    have hex : ∀ β : {x // x ∈ A1}, ∃ p : {x // x ∈ P}, ∃ E : {A // A ∈ K'}, c E = β.1 ∧ p.1 ∈ E.1 ∧ vk ∈ E.1 := by
      intro β; obtain ⟨E, hcE, ⟨p, hp⟩, hvkE⟩ := (mem_filter.mp β.2).2
      exact ⟨⟨p, (mem_inter.mp hp).2⟩, E, hcE, (mem_inter.mp hp).1, hvkE⟩
    choose f Ef hEc hEp hEvk using hex
    have hinj : Function.Injective f := by
      intro β₁ β₂ heq; by_contra hne
      have hEne : (Ef β₁).1 ≠ (Ef β₂).1 := fun e =>
        hne (Subtype.ext ((hEc β₁).symm.trans (by rw [Subtype.ext e]; exact hEc β₂)))
      have hpvk : (f β₁).1 ≠ vk := fun h => hP_notT _ (f β₁).2 (h ▸ hvkT)
      have hp2 : (f β₁).1 ∈ (Ef β₂).1 := by rw [heq]; exact hEp β₂
      have hsub : ({(f β₁).1, vk} : Finset (Fin n)) ⊆ (Ef β₁).1 ∩ (Ef β₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEp β₁, hp2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEvk β₁, hEvk β₂⟩))
      have hle := (card_le_card hsub).trans
        (linear (Ef β₁).1 (erase_subset _ _ (Ef β₁).2) (Ef β₂).1 (erase_subset _ _ (Ef β₂).2) hEne)
      rw [card_pair hpvk] at hle; omega
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hA1_lb : ∀ β ∈ A1, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hcE, hEP, _⟩ := (mem_filter.mp hβ).2
    rw [hM_Tj_eq β (mem_sdiff.mp (mem_filter.mp hβ).1).1]
    exact card_pos.mpr ⟨E.1, mem_filter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, hEP⟩⟩
  have hA2_lb : ∀ β ∈ A2, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hE⟩ := (mem_filter.mp hβ).2
    exact card_pos.mpr ⟨E, mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩⟩
  have hA3_lb : ∀ β ∈ A3, 2 ≤ (Tcol β).card := by
    intro β hβ
    have hβR : β ∈ Rest := (mem_sdiff.mp (mem_sdiff.mp hβ).1).1
    have hβCopp : β ∈ Coppj := (mem_sdiff.mp hβR).1
    have hβ_not_Si : β ∉ Si := (mem_sdiff.mp hβR).2
    have hβ_not_Uvj : β ∉ U K' c vj := (mem_filter.mp hβCopp).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, ⟨p, hp⟩, hvi | hvk⟩
      · obtain ⟨α, hEeq, _⟩ := h_vi_w_uniq E p (mem_union_left _ (mem_inter.mp hp).2) hvi (mem_inter.mp hp).1
        exact hβ_not_Si ((hcE.symm.trans (hEeq ▸ hBc α)) ▸ α.2)
      · exact (mem_sdiff.mp (mem_sdiff.mp hβ).1).2 (mem_filter.mpr ⟨hβR, E, hcE, ⟨p, hp⟩, hvk⟩)
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hβ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hβ).1, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vk hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hβ_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq β hβCopp, htr]
  let br_col : Fin 19 → Finset (Finset (Fin n)) := fun β => M K' c β ∩ Br
  have hbr_pw : ((Si ∪ A2 : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint br_col := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hbr_sub : (Si ∪ A2).biUnion br_col ⊆ Br := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hSi_disj_A2 : Disjoint Si A2 := by
    refine disjoint_left.mpr fun β h1 h2 =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2 h1
  have hSi_eq : Si = Si_j ∪ Si_k := by
    ext α; constructor
    · intro hα
      rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
      · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
      · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
    · intro hα; rcases mem_union.mp hα with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hbr_sum_le4 : (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) + A2.card ≤ 4 := by
    have h1 := (card_le_card hbr_sub).trans hBr_le4
    rw [card_biUnion hbr_pw, sum_union hSi_disj_A2] at h1
    have hA2_br : A2.card ≤ ∑ β ∈ A2, (br_col β).card := by
      calc A2.card = ∑ _β ∈ A2, 1 := by simp
        _ ≤ ∑ β ∈ A2, (br_col β).card := sum_le_sum fun β hβ => card_pos.mpr (mem_filter.mp hβ).2
    have hSik_le : ∑ α ∈ Sik_br, (br_col α).card ≤ ∑ α ∈ Si_k, (br_col α).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [hSi_eq, sum_union hSij_disj_Sik] at h1
    dsimp only [br_col] at h1 hA2_br hSik_le
    omega
  have hbi_ge : 2 + Sik_br.card ≤ (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) := by
    have h1 : 2 ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := by
      calc 2 = ∑ _α ∈ Si_j, 1 := by simp [hSij_card]
        _ ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (hSij_in_Br α hα)
    have h2 : Sik_br.card ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := by
      calc Sik_br.card = ∑ _α ∈ Sik_br, 1 := by simp
        _ ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (mem_filter.mp hα).2
    omega
  have hCoppj_eq : Coppj = Si ∪ Rest := (union_sdiff_of_subset hSi_sub_Coppj).symm
  have hRest_eq : Rest = A1 ∪ (Rest \ A1) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hRA1_eq : Rest \ A1 = A2 ∪ A3 := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hSik_eq : Si_k = Sik_br ∪ Sik_no := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hsum_Coppj : ∑ β ∈ Coppj, (Tcol β).card =
      (∑ α ∈ Si_j, (Tcol α).card) + (∑ α ∈ Sik_br, (Tcol α).card) + (∑ α ∈ Sik_no, (Tcol α).card) +
      (∑ β ∈ A1, (Tcol β).card) + (∑ β ∈ A2, (Tcol β).card) + (∑ β ∈ A3, (Tcol β).card) := by
    rw [hCoppj_eq, sum_union disjoint_sdiff_self_right, hSi_eq, sum_union hSij_disj_Sik,
        hSik_eq, sum_union disjoint_sdiff_self_right, hRest_eq, sum_union disjoint_sdiff_self_right,
        hRA1_eq, sum_union disjoint_sdiff_self_right]
    ring
  have hs1 : 2 + ∑ α ∈ Si_j, (M K' c α ∩ Br).card ≤ ∑ α ∈ Si_j, (Tcol α).card := by
    have := sum_le_sum hSij_lb
    rw [sum_add_distrib, sum_const, smul_eq_mul, hSij_card] at this; omega
  have hs2 : ∑ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ ∑ α ∈ Sik_br, (Tcol α).card := sum_le_sum hSik_br_lb
  have hs3 : 2 * Sik_no.card ≤ ∑ α ∈ Sik_no, (Tcol α).card := by
    calc 2 * Sik_no.card = ∑ _α ∈ Sik_no, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ α ∈ Sik_no, (Tcol α).card := sum_le_sum hSik_no_lb
  have hs4 : A1.card ≤ ∑ β ∈ A1, (Tcol β).card := by
    calc A1.card = ∑ _β ∈ A1, 1 := by simp
      _ ≤ ∑ β ∈ A1, (Tcol β).card := sum_le_sum hA1_lb
  have hs5 : A2.card ≤ ∑ β ∈ A2, (Tcol β).card := by
    calc A2.card = ∑ _β ∈ A2, 1 := by simp
      _ ≤ ∑ β ∈ A2, (Tcol β).card := sum_le_sum hA2_lb
  have hs6 : 2 * A3.card ≤ ∑ β ∈ A3, (Tcol β).card := by
    calc 2 * A3.card = ∑ _β ∈ A3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ β ∈ A3, (Tcol β).card := sum_le_sum hA3_lb
  have hSik_sum : Sik_br.card + Sik_no.card = 2 := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hSik_eq, hSik_card]
  have hRest_sum : A1.card + A2.card + A3.card = Coppj.card - 4 := by
    have h1 : (Rest \ A1).card = A2.card + A3.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRA1_eq]
    have h2 : Rest.card = A1.card + (Rest \ A1).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRest_eq]
    have h3 : Rest.card = Coppj.card - 4 := by
      dsimp only [Rest]; rw [card_sdiff_of_subset hSi_sub_Coppj, hAi4]
    omega
  omega
/-- Decidable verifier for `Fin 19` colors, `dmax = 9`, `mmax = 10`, `|K| <= 49` (0 obstructions). -/
private def checkN19_le49 : Bool :=
  (List.range 10).all fun a0 =>
    (List.range 10).all fun a1 =>
      if a1 < a0 then true else
      (List.range 10).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 19 < c1 then true else
        (List.range 10).all fun c3 =>
          if 19 < c1 + c3 then true else
          if 9 < a2 + c3 then true else
          let c2 := 19 - c1 - c3
          let D := 38 - c1 + c3
          if (List.range 10).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * 49 < m * (D + 4) then true else false) then true else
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
              49 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN19_le49_ok : checkN19_le49 = true := by decide +kernel

private lemma checkN19_le49_sound (hok : checkN19_le49 = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 19)
    (h4 : a0 + x01 + x02 + c3 ≤ 9)
    (h5 : a1 + x01 + x12 + c3 ≤ 9)
    (h6 : a2 + x02 + x12 + c3 ≤ 9)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hD3 : 38 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (38 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * 49)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 49) : False := by
  dsimp only [checkN19_le49] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_neg : ¬ ∀ x < 10,
      (if 3 * (x + 1) < 38 - (a0 + a1 + a2) + c3 + 3 then true
        else if (x + 1) * (x + 1) + 3 * 49 < (x + 1) * (38 - (a0 + a1 + a2) + c3 + 4) then true
        else false) = true := by
    intro htr
    have hm' := htr (m - 1) (by omega)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq, if_neg (by omega), if_neg (by omega)] at hm'
    exact Bool.noConfusion hm'
  rw [if_neg hm_neg] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 19 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  have hgt : 49 < a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 := of_decide_eq_true hs4
  omega

/-- Decidable verifier for `Fin 19` colors, `dmax = 8` (no `m`-inequality needed!), `|K| <= 57`. -/
private def checkN19_d8_57 : Bool :=
  (List.range 9).all fun a0 =>
    (List.range 9).all fun a1 =>
      if a1 < a0 then true else
      (List.range 9).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 19 < c1 then true else
        (List.range 9).all fun c3 =>
          if 19 < c1 + c3 then true else
          if 8 < a2 + c3 then true else
          let c2 := 19 - c1 - c3
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 8 < a0 + x01 + x02 + c3 then true else
              if 8 < a1 + x01 + x12 + c3 then true else
              if 8 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 3 ((a2 + 3) / 3) +
                a1 * max 3 ((a2 + 3) / 3) +
                a2 * max 3 ((a1 + 3) / 3) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if 57 < lb then true
              else
                (a0 == 4 && 5 <= a1 && 5 <= a2 && x12 == 1) ||
                (a0 == 4 && a1 == 4 && 6 <= a2 && x02 + x12 <= 2) ||
                (a0 == 3 && a1 == 4 && a2 == 7 && x02 == 1 && x12 == 0)

set_option maxHeartbeats 4000000 in
private theorem checkN19_d8_57_ok : checkN19_d8_57 = true := by decide +kernel

private lemma checkN19_d8_57_sound (hok : checkN19_d8_57 = true)
    {a0 a1 a2 x01 x02 x12 c3 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 19)
    (h4 : a0 + x01 + x02 + c3 ≤ 8)
    (h5 : a1 + x01 + x12 + c3 ≤ 8)
    (h6 : a2 + x02 + x12 + c3 ≤ 8)
    (hlb : a0 * max 3 ((a2 + 3) / 3) +
      a1 * max 3 ((a2 + 3) / 3) +
      a2 * max 3 ((a1 + 3) / 3) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 57) :
    (a0 = 4 ∧ 5 ≤ a1 ∧ 5 ≤ a2 ∧ x12 = 1) ∨
    (a0 = 4 ∧ a1 = 4 ∧ 6 ≤ a2 ∧ x02 + x12 ≤ 2) ∨
    (a0 = 3 ∧ a1 = 4 ∧ a2 = 7 ∧ x02 = 1 ∧ x12 = 0) := by
  dsimp only [checkN19_d8_57] at hok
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
  have hx12 : 19 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs4
  rcases hs4 with (⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ | ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩) | ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩
  · exact Or.inl ⟨hA, hB, hC, hD⟩
  · exact Or.inr (Or.inl ⟨hA, hB, hC, hD⟩)
  · exact Or.inr (Or.inr ⟨hA, hB, hC, hD, hE⟩)

/-- Helper: given a `2`-element set `P` and `|D10| <= 1`, some vertex in `P` has `deg_K <= 9`. -/
private lemma exists_deg9_in_pair {n : ℕ} {K : Finset (Finset (Fin n))} {P : Finset (Fin n)}
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hD10 : ((univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 1)
    (hP2 : P.card = 2) :
    ∃ w ∈ P, (K.filter fun A => w ∈ A).card ≤ 9 := by
  by_contra hno
  push Not at hno
  have hsub : P ⊆ (univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10 := by
    intro w hw
    have hgt := hno w hw
    have hle := hdeg10 w
    exact mem_filter.mpr ⟨mem_univ w, by omega⟩
  have hle := card_le_card hsub
  omega

/-- Helper: distinctness of two boosted colors in `Aset vi` when `|Aset vi| = 4`. -/
private lemma boost_pair_ne {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    (hAi4 : (Aset (K.erase T) T c vi).card = 4)
    {α1 α2 : Fin 19}
    (hα1 : α1 ∈ Aset (K.erase T) T c vi)
    (hα1hit : ∃ E ∈ M (K.erase T) c α1, vi ∈ E ∧ (E ∩ Bj.1.erase vj).Nonempty)
    (hα2hit : ∃ E ∈ M (K.erase T) c α2, vi ∈ E ∧ (E ∩ Bk.1.erase vk).Nonempty) :
    α1 ≠ α2 := by
  let K' := K.erase T
  let Si := Aset K' T c vi
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  intro heq; subst heq
  obtain ⟨E1, hE1M, hviE1, p, hp⟩ := hα1hit
  obtain ⟨E2, hE2M, hviE2, q, hq⟩ := hα2hit
  obtain ⟨hE1K', _, hcE1⟩ := mem_filter.mp hE1M
  obtain ⟨hE2K', _, hcE2⟩ := mem_filter.mp hE2M
  have hEeq : E1 = E2 := by
    by_contra hne
    exact hc ⟨E1, hE1K'⟩ ⟨E2, hE2K'⟩ (fun e => hne (congrArg Subtype.val e))
      ⟨vi, mem_inter.mpr ⟨hviE1, hviE2⟩⟩ (hcE1.trans hcE2.symm)
  subst hEeq
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := disjoint_left.mpr fun w hw1 hw2 =>
    hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
  have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
  have hPQ_card : (P ∪ Q).card = 4 := by
    rw [card_union_of_disjoint hPQ_disj, card_erase_of_mem hvjBj, card_erase_of_mem hvkBk,
        unif Bj.1 (erase_subset _ _ Bj.2), unif Bk.1 (erase_subset _ _ Bk.2)]
  have hpPQ : p ∈ P ∪ Q := mem_union_left _ (mem_inter.mp hp).2
  have hqPQ : q ∈ P ∪ Q := mem_union_right _ (mem_inter.mp hq).2
  have hpq_ne : p ≠ q := fun h => disjoint_left.mp hPQ_disj (mem_inter.mp hp).2 (h ▸ (mem_inter.mp hq).2)
  let Rem := ((P ∪ Q).erase p).erase q
  have hRem_card : Rem.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqPQ⟩), card_erase_of_mem hpPQ, hPQ_card]
  have hγ_not_Uvi : γ ∉ U K' c vi := fun hmem => by
    obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  have hex_rem : ∀ α : {x // x ∈ Si.erase α1}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ Rem, w ∈ B.1 := by
    intro α
    have hαSi : α.1 ∈ Si := (mem_erase.mp α.2).2
    have hαne : α.1 ≠ α1 := (mem_erase.mp α.2).1
    have hHα : H K' T c α.1 = {vi} := (mem_filter.mp hαSi).2
    have hviH : vi ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
    obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα, mem_singleton] at huH
      by_contra hne
      exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
    have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnf
    obtain ⟨E, hcE, hnd⟩ := hnf
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    have hw_notT : w ∉ T := fun hwT => by
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hsub : ({vi, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwvi.symm] at hle; omega
    have hwPQ' : w ∈ P ∪ Q := by
      rcases hEM with hEq | hEq
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩)
    have hBneE1 : B.1 ≠ E1 := fun h => by
      have hBeq : B = ⟨E1, hE1K'⟩ := Subtype.ext h
      exact hαne (hcB.symm.trans (hBeq ▸ hcE1))
    have hwp : w ≠ p := fun h => by
      have hpvi : p ≠ vi := fun e => by
        have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hp).2).2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvij.symm] at hle; omega
      have hsub : ({vi, p} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
        insert_subset (mem_inter.mpr ⟨hviB, hviE1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hp).1⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
      rw [card_pair hpvi.symm] at hle; omega
    have hwq : w ≠ q := fun h => by
      have hqvi : q ≠ vi := fun e => by
        have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hq).2).2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
        rw [card_pair hvik.symm] at hle; omega
      have hsub : ({vi, q} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
        insert_subset (mem_inter.mpr ⟨hviB, hviE1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hq).1⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
      rw [card_pair hqvi.symm] at hle; omega
    exact ⟨B, hcB, hviB, w, mem_erase.mpr ⟨hwq, mem_erase.mpr ⟨hwp, hwPQ'⟩⟩, hwB⟩
  choose B_r hBrc hBrvi w_r hwRem hwBr using hex_rem
  have hrinj : Function.Injective (fun α : {x // x ∈ Si.erase α1} => (⟨w_r α, hwRem α⟩ : {x // x ∈ Rem})) := by
    intro αa αb heq; by_contra hne
    have hweq : w_r αa = w_r αb := congrArg Subtype.val heq
    have hBne : (B_r αa).1 ≠ (B_r αb).1 := fun e => by
      have hBeq : B_r αa = B_r αb := Subtype.ext e
      exact hne (Subtype.ext ((hBrc αa).symm.trans (hBeq ▸ hBrc αb)))
    have hwvi : w_r αa ≠ vi := fun h => by
      have hwPQ' : w_r αa ∈ P ∪ Q := erase_subset _ _ (erase_subset _ _ (hwRem αa))
      rcases mem_union.mp hwPQ' with hp' | hq'
      · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hp').2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvij.symm] at hle; omega
      · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hq').2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
        rw [card_pair hvik.symm] at hle; omega
    have hsub : ({vi, w_r αa} : Finset (Fin n)) ⊆ (B_r αa).1 ∩ (B_r αb).1 :=
      insert_subset (mem_inter.mpr ⟨hBrvi αa, hBrvi αb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwBr αa, hweq ▸ hwBr αb⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_r αa).1 (erase_subset _ _ (B_r αa).2) (B_r αb).1 (erase_subset _ _ (B_r αb).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hle := Fintype.card_le_of_injective _ hrinj
  simp only [Fintype.card_coe] at hle
  rw [card_erase_of_mem hα1, hAi4, hRem_card] at hle; omega

set_option maxHeartbeats 2400000 in
private lemma k19_partition_bounds {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {v0 v1 v2 : Fin n} (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2) (hT3 : T = {v0, v1, v2}) :
    let K' := K.erase T
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}
    S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 ∧
    (U K' c v0).card = S0.card + S01.card + S02.card + C3.card ∧
    (U K' c v1).card = S1.card + S01.card + S12.card + C3.card ∧
    (U K' c v2).card = S2.card + S02.card + S12.card + C3.card ∧
    (∀ δ : Fin 19, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3) ∧
    (∑ δ : Fin 19, (M K' c δ).card = K'.card) ∧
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
  have hclass : ∀ γ : Fin 19, γ ∈ S0 ∨ γ ∈ S1 ∨ γ ∈ S2 ∨ γ ∈ S01 ∨ γ ∈ S02 ∨ γ ∈ S12 ∨ γ ∈ C3 := by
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
      Disjoint (univ.filter fun γ : Fin 19 => H K' T c γ = A)
               (univ.filter fun γ : Fin 19 => H K' T c γ = B) := fun hne =>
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
  have huniv_eq : (univ : Finset (Fin 19)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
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
  have h19_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 := by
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
  have hsum_M : ∑ δ : Fin 19, (M K' c δ).card = K'.card := by
    have hbi : (univ : Finset (Fin 19)).biUnion (M K' c) = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hB, _⟩ => hB, fun hB => ⟨c ⟨B, hB⟩, hB, hB, rfl⟩⟩
    have hpwM : ((univ : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint (M K' c) := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨_, hc1⟩ := (mem_filter.mp h1).2; obtain ⟨_, hc2⟩ := (mem_filter.mp h2).2
        exact hne (hc1.symm.trans hc2)
    rw [← card_biUnion hpwM, hbi]
  have hcompl0 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v0).card = S1.card + S2.card + S12.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v0) = univ \ U K' c v0 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl1 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v1).card = S0.card + S2.card + S02.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v1) = univ \ U K' c v1 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl2 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v2).card = S0.card + S1.card + S01.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v2) = univ \ U K' c v2 := by ext γ; simp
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
    have hsplit : ∑ δ : Fin 19, (M K' c δ).card =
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
  exact ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, hlb_sum⟩

/-- Closure of `|K| <= 49`, max degree `<= 10` on `Fin 19` via Kempe-Bridge (`0` obstructions). -/
private theorem close_k19_le49 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 49 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle49 hKle unif linear hdeg10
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
    have hpb := k19_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, _, _, _, _, _, _, _, _, _, hlb_sum⟩
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hd0 : (Aset K' T c v0).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv0T; rw [← U_card_eq hc v0, hU0_eq] at this; exact this
    have hd1 : (Aset K' T c v1).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv1T; rw [← U_card_eq hc v1, hU1_eq] at this; exact this
    have hd2 : (Aset K' T c v2).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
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
    have hD_val : D = 38 - ((Aset K' T c v0).card + (Aset K' T c v1).card + (Aset K' T c v2).card) +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card := by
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
    exact checkN19_le49_sound checkN19_le49_ok ha01 ha12 h19_eq hd0 hd1 hd2 hm1 hm2
      (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val]; exact hstar_bd.trans (by omega))
      (by omega)

set_option maxHeartbeats 3200000 in
/-- **Master `Fin 19` Closure (`|K| <= 57`, `<= 1` vertex of degree `10`)**:
Any `3`-uniform linear hypergraph with `|K| <= 57`, max degree `<= 10`, and at most `1` vertex
of degree `10` is `19`-edge-colorable. -/
theorem close_k19_le57_deg10_le1 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 57 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      ((univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 1 →
      ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle57 hKle unif linear hdeg10 hD10
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg10 hD10
    by_cases hle49 : M_cap + 1 ≤ 49
    · exact close_k19_le49 (M_cap + 1) K hle49 hKle unif linear hdeg10
    have hKeq : K.card = M_cap + 1 := by omega
    let D10 := (univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    have hexT : ∃ T ∈ K, ∀ v ∈ T, (K.filter fun B => v ∈ B).card ≤ 9 := by
      have hhit_le10 : (K.filter fun B => (B ∩ D10).Nonempty).card ≤ 10 := by
        have hsub : K.filter (fun B => (B ∩ D10).Nonempty) ⊆ D10.biUnion (fun v => K.filter fun B => v ∈ B) := by
          intro B hB
          obtain ⟨hBK, v, hv⟩ := mem_filter.mp hB
          exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨hBK, (mem_inter.mp hv).1⟩⟩
        calc (K.filter fun B => (B ∩ D10).Nonempty).card
            ≤ (D10.biUnion (fun v => K.filter fun B => v ∈ B)).card := card_le_card hsub
          _ ≤ ∑ v ∈ D10, (K.filter fun B => v ∈ B).card := card_biUnion_le
          _ ≤ ∑ _v ∈ D10, 10 := sum_le_sum fun v _ => hdeg10 v
          _ = D10.card * 10 := by rw [sum_const, smul_eq_mul]
          _ ≤ 10 := by have : D10.card ≤ 1 := hD10; omega
      have hsp := card_filter_add_card_filter_not (s := K) (p := fun B => (B ∩ D10).Nonempty)
      have hpos : 0 < (K.filter fun B => ¬ (B ∩ D10).Nonempty).card := by omega
      obtain ⟨T, hT⟩ := card_pos.mp hpos
      refine ⟨T, (mem_filter.mp hT).1, fun v hvT => ?_⟩
      have hv_not : v ∉ D10 := fun hvD => (mem_filter.mp hT).2 ⟨v, mem_inter.mpr ⟨hvT, hvD⟩⟩
      have hle := hdeg10 v
      have hne10 : (K.filter fun B => v ∈ B).card ≠ 10 := fun h => hv_not (mem_filter.mpr ⟨mem_univ v, h⟩)
      omega
    obtain ⟨T, hTK, hTdeg9⟩ := hexT
    let K' := K.erase T
    have hK'_card : K'.card ≤ M_cap := by dsimp only [K']; rw [card_erase_of_mem hTK]; omega
    have hD10' : ((univ : Finset (Fin n)).filter fun v => (K'.filter fun B => v ∈ B).card = 10).card ≤ 1 := by
      refine (card_le_card fun v hv => ?_).trans hD10
      have h10 := (mem_filter.mp hv).2
      have hle1 : (K'.filter fun B => v ∈ B).card ≤ (K.filter fun B => v ∈ B).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have hle2 := hdeg10 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg10 v))
      hD10'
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
    have hdeg9_0 : (K.filter fun B => v0 ∈ B).card ≤ 9 := hTdeg9 v0 hv0T
    have hdeg9_1 : (K.filter fun B => v1 ∈ B).card ≤ 9 := hTdeg9 v1 hv1T
    have hdeg9_2 : (K.filter fun B => v2 ∈ B).card ≤ 9 := hTdeg9 v2 hv2T
    have hpb := k19_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, _⟩
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}
    change ∀ δ : Fin 19, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3 at hclass
    change ∑ δ : Fin 19, (M K' c δ).card = K'.card at hsum_M
    change ∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S0
    change ∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S1
    change ∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S2
    change ∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card at hlb_S01
    change ∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card at hlb_S02
    change ∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card at hlb_S12
    change ∀ δ ∈ C3, 3 ≤ (M K' c δ).card at hlb_C3
    have hU_le8 : ∀ v ∈ T, (U K' c v).card ≤ 8 := fun v hv => by
      rw [U_card_eq hc v]
      have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
      have := hTdeg9 v hv; omega
    have hd0 : S0.card + S01.card + S02.card + C3.card ≤ 8 := by rw [← hU0_eq]; exact hU_le8 v0 hv0T
    have hd1 : S1.card + S01.card + S12.card + C3.card ≤ 8 := by rw [← hU1_eq]; exact hU_le8 v1 hv1T
    have hd2 : S2.card + S02.card + S12.card + C3.card ≤ 8 := by rw [← hU2_eq]; exact hU_le8 v2 hv2T
    have hS0_ge3 : ∀ δ ∈ S0, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_0 hv01 hv02 hv12 hT3 hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S0 δ hδ; omega
    have hS1_ge3 : ∀ δ ∈ S1, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_1 hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S1 δ hδ; omega
    have hS2_ge3 : ∀ δ ∈ S2, max 3 ((S1.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_2 hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S2 δ hδ; omega
    have hlb_d8 : S0.card * max 3 ((S2.card + 3) / 3) + S1.card * max 3 ((S2.card + 3) / 3) +
        S2.card * max 3 ((S1.card + 3) / 3) + S01.card * max 2 ((S2.card + 4) / 3) +
        S02.card * max 2 ((S1.card + 4) / 3) + S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card + 1 ≤ 57 := by
      have hdisj_H : ∀ {A B : Finset (Fin n)}, A ≠ B →
          Disjoint (univ.filter fun γ : Fin 19 => H K' T c γ = A)
                   (univ.filter fun γ : Fin 19 => H K' T c γ = B) := fun hne =>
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
      have huniv_eq : (univ : Finset (Fin 19)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
        ext γ; simp only [mem_univ, mem_union, true_iff]
        rcases hclass γ with h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hsplit : ∑ δ : Fin 19, (M K' c δ).card =
          (∑ δ ∈ S0, (M K' c δ).card) + (∑ δ ∈ S1, (M K' c δ).card) + (∑ δ ∈ S2, (M K' c δ).card) +
          (∑ δ ∈ S01, (M K' c δ).card) + (∑ δ ∈ S02, (M K' c δ).card) +
          (∑ δ ∈ S12, (M K' c δ).card) + (∑ δ ∈ C3, (M K' c δ).card) := by
        have hd_S0_S1 : Disjoint S0 S1 := hdisj_H hne_s01
        have hd_01_S2 : Disjoint (S0 ∪ S1) S2 := disjoint_union_left.mpr ⟨hdisj_H hne_s02, hdisj_H hne_s12⟩
        have hd_012_S01 : Disjoint (S0 ∪ S1 ∪ S2) S01 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v1 hv01), hdisj_H (hne_12 v1 v0 v1 hv01)⟩,
            hdisj_H (hne_12 v2 v0 v1 hv01)⟩
        have hd_01201_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H (hne_12 v1 v0 v2 hv02)⟩, hdisj_H (hne_12 v2 v0 v2 hv02)⟩,
            hdisj_H hne_p01_02⟩
        have hd_prev_S12 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02) S12 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨hdisj_H (hne_12 v0 v1 v2 hv12), hdisj_H (hne_12 v1 v1 v2 hv12)⟩, hdisj_H (hne_12 v2 v1 v2 hv12)⟩,
            hdisj_H hne_p01_12⟩, hdisj_H hne_p02_12⟩
        have hd_prev_C3 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12) C3 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_13 v0), hdisj_H (hne_13 v1)⟩, hdisj_H (hne_13 v2)⟩,
            hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
        rw [huniv_eq, sum_union hd_prev_C3, sum_union hd_prev_S12, sum_union hd_01201_S02,
            sum_union hd_012_S01, sum_union hd_01_S2, sum_union hd_S0_S1]
      have s0 : S0.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S0, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S0, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS0_ge3
      have s1 : S1.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S1, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S1, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS1_ge3
      have s2 : S2.card * max 3 ((S1.card + 3) / 3) ≤ ∑ δ ∈ S2, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S2, max 3 ((S1.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS2_ge3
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
    change S0.card ≤ S1.card at ha01
    change S1.card ≤ S2.card at ha12
    change S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 at h19_eq
    have hcases := checkN19_d8_57_sound checkN19_d8_57_ok ha01 ha12 h19_eq hd0 hd1 hd2 hlb_d8
    let Two := univ.filter fun δ : Fin 19 => (M K' c δ).card = 2
    have hge3_notTwo : ∀ δ : Fin 19, δ ∉ Two → 3 ≤ (M K' c δ).card := by
      intro δ hnot
      have hne2 : (M K' c δ).card ≠ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ δ, h⟩)
      rcases hclass δ with h | h | h | h | h | h | h
      · have := hS0_ge3 δ h; omega
      · have := hS1_ge3 δ h; omega
      · have := hS2_ge3 δ h; omega
      · have := hlb_S01 δ h; omega
      · have := hlb_S02 δ h; omega
      · have := hlb_S12 δ h; omega
      · exact hlb_C3 δ h
    have hTwo_ne : Two.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have h57 : 57 ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        calc 57 = ∑ _δ : Fin 19, 3 := by simp
          _ ≤ ∑ δ : Fin 19, (M K' c δ).card := sum_le_sum fun δ _ => hge3_notTwo δ (by rw [hemp]; simp)
      omega
    have hex_2b : ∀ {vj vk : Fin n} (hvjk : vj ≠ vk) {γ : Fin 19},
        H K' T c γ = {vj, vk} → (M K' c γ).card = 2 →
        ∃ Bj Bk : {A // A ∈ K'}, Bj ≠ Bk ∧ c Bj = γ ∧ c Bk = γ ∧ vj ∈ Bj.1 ∧ vk ∈ Bk.1 ∧
          M K' c γ = {Bj.1, Bk.1} := by
      intro vj vk hvjk γ hHγ hM2
      have hvjH : vj ∈ H K' T c γ := by rw [hHγ]; simp
      have hvkH : vk ∈ H K' T c γ := by rw [hHγ]; simp
      have hvjT' : vj ∈ T := (mem_filter.mp hvjH).1
      have hvkT' : vk ∈ T := (mem_filter.mp hvkH).1
      obtain ⟨Bj, hvjBj, hcBj⟩ := (mem_filter.mp (mem_filter.mp hvjH).2).2
      obtain ⟨Bk, hvkBk, hcBk⟩ := (mem_filter.mp (mem_filter.mp hvkH).2).2
      have hne : Bj ≠ Bk := fun heq => by
        have hsub : ({vj, vk} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hvkBk, hvkT'⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvjk] at hle; omega
      have hMeq : M K' c γ = {Bj.1, Bk.1} := by
        have hsub : ({Bj.1, Bk.1} : Finset (Finset (Fin n))) ⊆ M K' c γ :=
          insert_subset (mem_filter.mpr ⟨Bj.2, Bj.2, hcBj⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bk.2, Bk.2, hcBk⟩))
        have h2 : ({Bj.1, Bk.1} : Finset (Finset (Fin n))).card = 2 := card_pair (fun h => hne (Subtype.ext h))
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      exact ⟨Bj, Bk, hne, hcBj, hcBk, hvjBj, hvkBk, hMeq⟩
    have hkill_one : ∀ (α : Fin 19), 4 ≤ (M K' c α).card → Two.card ≤ 1 → False := by
      intro α hα4 hTwo1
      have hα_notTwo : α ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      let Other := (univ : Finset (Fin 19)) \ insert α Two
      have hPart : (univ : Finset (Fin 19)) = insert α Two ∪ Other := (union_sdiff_of_subset (subset_univ _)).symm
      have hO_card : Other.card = 18 - Two.card := by
        dsimp only [Other]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hα_notTwo]; omega
      have hsum57 : 58 - Two.card ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        rw [hPart, sum_union disjoint_sdiff_self_right, sum_insert hα_notTwo]
        have hsT : 2 * Two.card ≤ ∑ δ ∈ Two, (M K' c δ).card := by
          calc 2 * Two.card = ∑ _δ ∈ Two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have hsO : 3 * Other.card ≤ ∑ δ ∈ Other, (M K' c δ).card := by
          calc 3 * Other.card = ∑ _δ ∈ Other, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => hge3_notTwo δ (fun h => (mem_sdiff.mp hδ).2 (mem_insert_of_mem h))
        omega
      omega
    have hkill_two : ∀ (α1 α2 : Fin 19), α1 ≠ α2 → 4 ≤ (M K' c α1).card → 4 ≤ (M K' c α2).card → Two.card ≤ 2 → False := by
      intro α1 α2 hne h1 h2 hTwo2
      have h1nt : α1 ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      have h2nt : α2 ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      let Big : Finset (Fin 19) := {α1, α2}
      have hDisj : Disjoint Two Big := disjoint_right.mpr fun δ hδ => by
        simp only [Big, mem_insert, mem_singleton] at hδ; rcases hδ with rfl | rfl; exact h1nt; exact h2nt
      let Other := (univ : Finset (Fin 19)) \ (Two ∪ Big)
      have hPart : (univ : Finset (Fin 19)) = (Two ∪ Big) ∪ Other := (union_sdiff_of_subset (subset_univ _)).symm
      have hO_card : Other.card = 17 - Two.card := by
        dsimp only [Other]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_union_of_disjoint hDisj, card_pair hne]; omega
      have hsum57 : 59 - Two.card ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        rw [hPart, sum_union disjoint_sdiff_self_right, sum_union hDisj]
        have hsT : 2 * Two.card ≤ ∑ δ ∈ Two, (M K' c δ).card := by
          calc 2 * Two.card = ∑ _δ ∈ Two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have hsB : 8 ≤ ∑ δ ∈ Big, (M K' c δ).card := by dsimp only [Big]; rw [sum_pair hne]; omega
        have hsO : 3 * Other.card ≤ ∑ δ ∈ Other, (M K' c δ).card := by
          calc 3 * Other.card = ∑ _δ ∈ Other, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => hge3_notTwo δ (fun h => (mem_sdiff.mp hδ).2 (mem_union_left _ h))
        omega
      omega
    rcases hcases with ⟨ha0_4, ha1_5, ha2_5, hx12_1⟩ | ⟨ha0_4, ha1_4, ha2_6, hx0212⟩ | ⟨ha0_3, ha1_4, ha2_7, hx02_1, hx12_0⟩
    · have hTwo_sub : Two ⊆ S12 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · have := hlb_S02 δ h; omega
        · exact h
        · have := hlb_C3 δ h; omega
      have hTwo_le1 : Two.card ≤ 1 := (card_le_card hTwo_sub).trans (by omega)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      obtain ⟨Bj, Bk, hne, hcBj, hcBk, hv1Bj, hv2Bk, hMγ⟩ :=
        hex_2b hv12 (mem_filter.mp (hTwo_sub hγTwo)).2 (mem_filter.mp hγTwo).2
      have hQdrop : ∃ w ∈ Bk.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
        exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv2Bk, unif Bk.1 (erase_subset _ _ Bk.2)])
      obtain ⟨α, _, _, hboost⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_2 hdeg9_1
        hv02 hv01 hv12.symm (hT3.trans triple_swap23) hne.symm hcBk hcBj hv2Bk hv1Bj (hMγ.trans pair_swap) hQdrop ha0_4
      change S2.card + 6 ≤ 3 * (M K' c α).card at hboost
      exact hkill_one α (by omega) hTwo_le1
    · have hTwo_sub : Two ⊆ S02 ∪ S12 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · exact mem_union_left _ h
        · exact mem_union_right _ h
        · have := hlb_C3 δ h; omega
      have hTwo_le2 : Two.card ≤ 2 := (card_le_card hTwo_sub).trans ((card_union_le _ _).trans hx0212)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      rcases mem_union.mp (hTwo_sub hγTwo) with hγ02 | hγ12
      · obtain ⟨B0, B2, hne, hcB0, hcB2, hv0B0, hv2B2, hMγ⟩ :=
          hex_2b hv02 (mem_filter.mp hγ02).2 (mem_filter.mp hγTwo).2
        have hP0 : ∃ w ∈ B0.1.erase v0, (K.filter fun A => w ∈ A).card ≤ 9 :=
          exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv0B0, unif B0.1 (erase_subset _ _ B0.2)])
        have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
          exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv2B2, unif B2.1 (erase_subset _ _ B2.2)])
        obtain ⟨α1, hα1S1, hα1hit, hb1⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_0 hdeg9_2
          hv01.symm hv12 hv02 (hT3.trans triple_swap12) hne hcB0 hcB2 hv0B0 hv2B2 hMγ hP0 ha1_4
        obtain ⟨α2, _, hα2hit, hb2⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_2 hdeg9_0
          hv12 hv01.symm hv02.symm ((hT3.trans triple_swap12).trans triple_swap23) hne.symm hcB2 hcB0 hv2B2 hv0B0
          (hMγ.trans pair_swap) hP2 ha1_4
        have hne_α : α1 ≠ α2 := boost_pair_ne hTK unif linear hfull hc hv01.symm hv12 hv02
          (hT3.trans triple_swap12) hne hcB0 hcB2 hv0B0 hv2B2 hMγ ha1_4 hα1S1 hα1hit hα2hit
        change S0.card + 6 ≤ 3 * (M K' c α1).card at hb1
        change S2.card + 6 ≤ 3 * (M K' c α2).card at hb2
        exact hkill_two α1 α2 hne_α (by omega) (by omega) hTwo_le2
      · obtain ⟨B1, B2, hne, hcB1, hcB2, hv1B1, hv2B2, hMγ⟩ :=
          hex_2b hv12 (mem_filter.mp hγ12).2 (mem_filter.mp hγTwo).2
        have hP1 : ∃ w ∈ B1.1.erase v1, (K.filter fun A => w ∈ A).card ≤ 9 :=
          exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv1B1, unif B1.1 (erase_subset _ _ B1.2)])
        have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
          exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv2B2, unif B2.1 (erase_subset _ _ B2.2)])
        obtain ⟨α1, hα1S0, hα1hit, hb1⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_1 hdeg9_2
          hv01 hv02 hv12 hT3 hne hcB1 hcB2 hv1B1 hv2B2 hMγ hP1 ha0_4
        obtain ⟨α2, _, hα2hit, hb2⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_2 hdeg9_1
          hv02 hv01 hv12.symm (hT3.trans triple_swap23) hne.symm hcB2 hcB1 hv2B2 hv1B1
          (hMγ.trans pair_swap) hP2 ha0_4
        have hne_α : α1 ≠ α2 := boost_pair_ne hTK unif linear hfull hc hv01 hv02 hv12
          hT3 hne hcB1 hcB2 hv1B1 hv2B2 hMγ ha0_4 hα1S0 hα1hit hα2hit
        change S1.card + 6 ≤ 3 * (M K' c α1).card at hb1
        change S2.card + 6 ≤ 3 * (M K' c α2).card at hb2
        exact hkill_two α1 α2 hne_α (by omega) (by omega) hTwo_le2
    · have hTwo_sub : Two ⊆ S02 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · exact h
        · have := card_pos.mpr ⟨δ, h⟩; omega
        · have := hlb_C3 δ h; omega
      have hTwo_le1 : Two.card ≤ 1 := (card_le_card hTwo_sub).trans (by omega)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      obtain ⟨B0, B2, hne, hcB0, hcB2, hv0B0, hv2B2, hMγ⟩ :=
        hex_2b hv02 (mem_filter.mp (hTwo_sub hγTwo)).2 (mem_filter.mp hγTwo).2
      have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
        exists_deg9_in_pair hdeg10 hD10 (by rw [card_erase_of_mem hv2B2, unif B2.1 (erase_subset _ _ B2.2)])
      obtain ⟨α, _, _, hboost⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_2 hdeg9_0
        hv12 hv01.symm hv02.symm ((hT3.trans triple_swap12).trans triple_swap23) hne.symm hcB2 hcB0 hv2B2 hv0B0
        (hMγ.trans pair_swap) hP2 ha1_4
      change S2.card + 6 ≤ 3 * (M K' c α).card at hboost
      exact hkill_one α (by omega) hTwo_le1

-- =========================================================================
-- Part 2: Degree-10 Targeted Three-Peel for `n = 22`, `|K| = 71`
-- =========================================================================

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

/-- For any `w` and any triple `A` not containing `w`, at most `3` triples of `K` through `w` intersect `A`. -/
private lemma deg_hitting_triple_le_3 {K : Finset (Finset (Fin 22))} {w : Fin 22} {A : Finset (Fin 22)}
    (linear : ∀ B₁ ∈ K, ∀ B₂ ∈ K, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1)
    (hA3 : A.card = 3) (hwA : w ∉ A) :
    ((K.filter fun B => w ∈ B).filter fun B => (A ∩ B).Nonempty).card ≤ 3 := by
  let H := (K.filter fun B => w ∈ B).filter fun B => (A ∩ B).Nonempty
  have hsub : H ⊆ A.biUnion (fun a => (K.filter fun B => w ∈ B).filter fun B => a ∈ B) := by
    intro B hB
    obtain ⟨hBw, a, ha⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨a, (mem_inter.mp ha).1, mem_filter.mpr ⟨hBw, (mem_inter.mp ha).2⟩⟩
  calc H.card ≤ (A.biUnion (fun a => (K.filter fun B => w ∈ B).filter fun B => a ∈ B)).card := card_le_card hsub
    _ ≤ ∑ a ∈ A, ((K.filter fun B => w ∈ B).filter fun B => a ∈ B).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, 1 := sum_le_sum fun a ha => by
        refine card_le_one.mpr fun B₁ h1 B₂ h2 => ?_
        by_contra hne
        have haw : a ≠ w := fun h => hwA (h ▸ ha)
        have hsub2 : ({w, a} : Finset (Fin 22)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩))
        have hle := (card_le_card hsub2).trans
          (linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1 hne)
        rw [card_pair haw.symm] at hle; omega
    _ = 3 := by rw [sum_const, smul_eq_mul, hA3]

/-- **5-Vertex Disjoint Pair Lemma**:
Given `D` of size `5` where every `w ∈ D` has `deg_K(w) = 10`, there exist `2` disjoint triples
`A₁, A₂ ∈ K` such that `4 <= ((A₁ ∪ A₂) ∩ D).card`. -/
private lemma exists_two_disj_cov4_of_d5 {K : Finset (Finset (Fin 22))} {D : Finset (Fin 22)}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hD5 : D.card = 5)
    (hD10 : ∀ w ∈ D, (K.filter fun B => w ∈ B).card = 10) :
    ∃ A₁ ∈ K, ∃ A₂ ∈ K, Disjoint A₁ A₂ ∧ 4 ≤ ((A₁ ∪ A₂) ∩ D).card := by
  by_cases hex3 : ∃ A₁ ∈ K, A₁ ⊆ D
  · obtain ⟨A₁, hA₁K, hA₁D⟩ := hex3
    have hrem_pos : 0 < (D \ A₁).card := by rw [card_sdiff_of_subset hA₁D, hD5, unif A₁ hA₁K]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hrem_pos
    have hwD := (mem_sdiff.mp hw).1; have hwA₁ := (mem_sdiff.mp hw).2
    have hhit := deg_hitting_triple_le_3 linear (unif A₁ hA₁K) hwA₁
    have hsp := card_filter_add_card_filter_not (s := K.filter fun B => w ∈ B) (p := fun B => (A₁ ∩ B).Nonempty)
    have hpos : 0 < ((K.filter fun B => w ∈ B).filter fun B => ¬ (A₁ ∩ B).Nonempty).card := by
      rw [hD10 w hwD] at hsp; omega
    obtain ⟨A₂, hA₂⟩ := card_pos.mp hpos
    have hA₂K := (mem_filter.mp (mem_filter.mp hA₂).1).1
    have hwA₂ := (mem_filter.mp (mem_filter.mp hA₂).1).2
    have hdisj : Disjoint A₁ A₂ := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hA₂).2)
    refine ⟨A₁, hA₁K, A₂, hA₂K, hdisj, ?_⟩
    have hsub : insert w A₁ ⊆ (A₁ ∪ A₂) ∩ D :=
      insert_subset (mem_inter.mpr ⟨mem_union_right _ hwA₂, hwD⟩)
        (fun x hx => mem_inter.mpr ⟨mem_union_left _ hx, hA₁D hx⟩)
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hwA₁, unif A₁ hA₁K] at hle; omega
  · push Not at hex3
    have hno3 : ∀ A ∈ K, ∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ∈ A → v ∈ A → (A.erase u).erase v ⊆ univ \ D := by
      intro A hAK u huD v hvD huv huA hvA x hx
      refine mem_sdiff.mpr ⟨mem_univ x, fun hxD => ?_⟩
      have hA3 := unif A hAK
      have hxne_v := (mem_erase.mp hx).1
      have hxne_u := (mem_erase.mp (mem_erase.mp hx).2).1
      have hxA := (mem_erase.mp (mem_erase.mp hx).2).2
      have hsub3 : ({u, v, x} : Finset (Fin 22)) ⊆ A :=
        insert_subset huA (insert_subset hvA (singleton_subset_iff.mpr hxA))
      have h3 : ({u, v, x} : Finset (Fin 22)).card = 3 := by
        rw [card_insert_of_notMem (by simp [huv, hxne_u.symm]), card_pair hxne_v.symm]
      have hAeq : A = {u, v, x} := (eq_of_subset_of_card_le hsub3 (by omega)).symm
      exact hex3 A hAK (by rw [hAeq]; exact insert_subset huD (insert_subset hvD (singleton_subset_iff.mpr hxD)))
    obtain ⟨v0, hv0D⟩ := card_pos.mp (by omega : 0 < D.card)
    have hv0_nb := deg10_paired_in_subset unif linear (hD10 v0 hv0D) (notMem_erase v0 D)
    rw [card_erase_of_mem hv0D, hD5] at hv0_nb
    let N0 := (D.erase v0).filter fun u => ∃ B ∈ K, v0 ∈ B ∧ u ∈ B
    have hN0_ge3 : 3 ≤ N0.card := hv0_nb
    obtain ⟨v1, hv1N, v2, hv2N, v3, hv3N, h12, h13, h23⟩ :
        ∃ v1 ∈ N0, ∃ v2 ∈ N0, ∃ v3 ∈ N0, v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
      obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < N0.card)
      have h2 : 2 ≤ (N0.erase v1).card := by rw [card_erase_of_mem hv1]; omega
      obtain ⟨v2, hv2, v3, hv3, h23⟩ := one_lt_card.mp (by omega : 1 < (N0.erase v1).card)
      exact ⟨v1, hv1, v2, (mem_erase.mp hv2).2, v3, (mem_erase.mp hv3).2,
        (mem_erase.mp hv2).1.symm, (mem_erase.mp hv3).1.symm, h23⟩
    have hv1D := (mem_erase.mp (mem_filter.mp hv1N).1).2; have h01 : v0 ≠ v1 := (mem_erase.mp (mem_filter.mp hv1N).1).1.symm
    have hv2D := (mem_erase.mp (mem_filter.mp hv2N).1).2; have h02 : v0 ≠ v2 := (mem_erase.mp (mem_filter.mp hv2N).1).1.symm
    have hv3D := (mem_erase.mp (mem_filter.mp hv3N).1).2; have h03 : v0 ≠ v3 := (mem_erase.mp (mem_filter.mp hv3N).1).1.symm
    let F4 : Finset (Fin 22) := {v0, v1, v2, v3}
    have hF4sub : F4 ⊆ D := insert_subset hv0D (insert_subset hv1D (insert_subset hv2D (singleton_subset_iff.mpr hv3D)))
    have hF4card : F4.card = 4 := by
      dsimp only [F4]
      rw [card_insert_of_notMem (by simp [h01, h02, h03]),
          card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    obtain ⟨v4, hv4⟩ := card_pos.mp (by rw [card_sdiff_of_subset hF4sub, hD5, hF4card]; omega : 0 < (D \ F4).card)
    have hv4D := (mem_sdiff.mp hv4).1; have hv4nF4 := (mem_sdiff.mp hv4).2
    have h40 : v4 ≠ v0 := fun h => hv4nF4 (by simp [F4, h])
    have h41 : v4 ≠ v1 := fun h => hv4nF4 (by simp [F4, h])
    have h42 : v4 ≠ v2 := fun h => hv4nF4 (by simp [F4, h])
    have h43 : v4 ≠ v3 := fun h => hv4nF4 (by simp [F4, h])
    let S3 : Finset (Fin 22) := {v1, v2, v3}
    have hS3card : S3.card = 3 := by dsimp only [S3]; rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have hv4_notS3 : v4 ∉ S3 := fun h => by
      simp only [S3, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl; exact h41 rfl; exact h42 rfl; exact h43 rfl
    have hv4_nb := deg10_paired_in_subset unif linear (hD10 v4 hv4D) hv4_notS3
    rw [hS3card] at hv4_nb
    let N4 := S3.filter fun u => ∃ B ∈ K, v4 ∈ B ∧ u ∈ B
    change 2 ≤ N4.card at hv4_nb
    obtain ⟨a, haN4, b, hbN4, hab⟩ := one_lt_card.mp (by omega : 1 < N4.card)
    have haS3 := (mem_filter.mp haN4).1; have hbS3 := (mem_filter.mp hbN4).1
    obtain ⟨Sa, hSaK, hv4Sa, haSa⟩ := (mem_filter.mp haN4).2
    obtain ⟨Sb, hSbK, hv4Sb, hbSb⟩ := (mem_filter.mp hbN4).2
    have hS3_rem : 0 < ((S3.erase a).erase b).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbS3⟩), card_erase_of_mem haS3, hS3card]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hS3_rem
    have hcb : c ≠ b := (mem_erase.mp hc).1
    have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcS3 : c ∈ S3 := (mem_erase.mp (mem_erase.mp hc).2).2
    have hcN0 : c ∈ N0 := by
      simp only [S3, mem_insert, mem_singleton] at hcS3
      rcases hcS3 with rfl | rfl | rfl; exact hv1N; exact hv2N; exact hv3N
    obtain ⟨Tc, hTcK, hv0Tc, hcTc⟩ := (mem_filter.mp hcN0).2
    have hcD : c ∈ D := (mem_erase.mp (mem_filter.mp hcN0).1).2
    have h0c : v0 ≠ c := (mem_erase.mp (mem_filter.mp hcN0).1).1.symm
    have h4c : v4 ≠ c := fun h => hv4nF4 (by simp only [F4, mem_insert, mem_singleton]; simp only [S3, mem_insert, mem_singleton] at hcS3; rcases hcS3 with rfl | rfl | rfl <;> simp [h])
    have haD : a ∈ D := by simp only [S3, mem_insert, mem_singleton] at haS3; rcases haS3 with rfl | rfl | rfl; exact hv1D; exact hv2D; exact hv3D
    have hbD : b ∈ D := by simp only [S3, mem_insert, mem_singleton] at hbS3; rcases hbS3 with rfl | rfl | rfl; exact hv1D; exact hv2D; exact hv3D
    have h4a : v4 ≠ a := fun h => by simp only [S3, mem_insert, mem_singleton] at haS3; rcases haS3 with rfl | rfl | rfl; exact h41 h; exact h42 h; exact h43 h
    have h4b : v4 ≠ b := fun h => by simp only [S3, mem_insert, mem_singleton] at hbS3; rcases hbS3 with rfl | rfl | rfl; exact h41 h; exact h42 h; exact h43 h
    have h0a : v0 ≠ a := fun h => by simp only [S3, mem_insert, mem_singleton] at haS3; rcases haS3 with rfl | rfl | rfl; exact h01 h; exact h02 h; exact h03 h
    have h0b : v0 ≠ b := fun h => by simp only [S3, mem_insert, mem_singleton] at hbS3; rcases hbS3 with rfl | rfl | rfl; exact h01 h; exact h02 h; exact h03 h
    obtain ⟨xc, hxc⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h0c.symm, hcTc⟩), card_erase_of_mem hv0Tc, unif Tc hTcK] : ((Tc.erase v0).erase c).card = 1)
    obtain ⟨ya, hya⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h4a.symm, haSa⟩), card_erase_of_mem hv4Sa, unif Sa hSaK] : ((Sa.erase v4).erase a).card = 1)
    obtain ⟨yb, hyb⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h4b.symm, hbSb⟩), card_erase_of_mem hv4Sb, unif Sb hSbK] : ((Sb.erase v4).erase b).card = 1)
    have hxc_notD : xc ∉ D := (mem_sdiff.mp (hno3 Tc hTcK v0 hv0D c hcD h0c hv0Tc hcTc (by rw [hxc]; simp))).2
    have hya_notD : ya ∉ D := (mem_sdiff.mp (hno3 Sa hSaK v4 hv4D a haD h4a hv4Sa haSa (by rw [hya]; simp))).2
    have hyb_notD : yb ∉ D := (mem_sdiff.mp (hno3 Sb hSbK v4 hv4D b hbD h4b hv4Sb hbSb (by rw [hyb]; simp))).2
    have hTc_eq : Tc = {v0, c, xc} := by
      ext z; constructor
      · intro hz
        by_cases h1 : z = v0; · simp [h1]
        by_cases h2 : z = c; · simp [h2]
        have hm : z ∈ (Tc.erase v0).erase c := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hz⟩⟩
        rw [hxc, mem_singleton] at hm; simp [hm]
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv0Tc
        · exact hcTc
        · exact erase_subset _ _ (erase_subset _ _ (by rw [hxc]; exact mem_singleton_self z))
    have hSa_eq : Sa = {v4, a, ya} := by
      ext z; constructor
      · intro hz
        by_cases h1 : z = v4; · simp [h1]
        by_cases h2 : z = a; · simp [h2]
        have hm : z ∈ (Sa.erase v4).erase a := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hz⟩⟩
        rw [hya, mem_singleton] at hm; simp [hm]
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv4Sa
        · exact haSa
        · exact erase_subset _ _ (erase_subset _ _ (by rw [hya]; exact mem_singleton_self z))
    have hSb_eq : Sb = {v4, b, yb} := by
      ext z; constructor
      · intro hz
        by_cases h1 : z = v4; · simp [h1]
        by_cases h2 : z = b; · simp [h2]
        have hm : z ∈ (Sb.erase v4).erase b := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hz⟩⟩
        rw [hyb, mem_singleton] at hm; simp [hm]
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv4Sb
        · exact hbSb
        · exact erase_subset _ _ (erase_subset _ _ (by rw [hyb]; exact mem_singleton_self z))
    have hSa_ne_Sb : Sa ≠ Sb := fun h => by
      have haSb : a ∈ Sb := h ▸ haSa
      rw [hSb_eq] at haSb; simp only [mem_insert, mem_singleton] at haSb
      rcases haSb with rfl | rfl | rfl
      · exact h4a rfl
      · exact hab rfl
      · exact hyb_notD haD
    have hyab_ne : ya ≠ yb := fun h => by
      have hya_ne4 : ya ≠ v4 := fun e => hya_notD (e ▸ hv4D)
      have hsub : ({v4, ya} : Finset (Fin 22)) ⊆ Sa ∩ Sb :=
        insert_subset (mem_inter.mpr ⟨hv4Sa, hv4Sb⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hSa_eq]; simp, by rw [hSb_eq, h]; simp⟩))
      have hle := (card_le_card hsub).trans (linear Sa hSaK Sb hSbK hSa_ne_Sb)
      rw [card_pair hya_ne4.symm] at hle; omega
    by_cases hya_xc : ya ≠ xc
    · refine ⟨Tc, hTcK, Sa, hSaK, ?_, ?_⟩
      · refine disjoint_left.mpr fun z hz1 hz2 => ?_
        rw [hTc_eq] at hz1; rw [hSa_eq] at hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
        · exact h40 h.symm
        · exact h0a h
        · exact hya_notD (h ▸ hv0D)
        · exact h4c h.symm
        · exact hca h
        · exact hya_notD (h ▸ hcD)
        · exact hxc_notD (h ▸ hv4D)
        · exact hxc_notD (h ▸ haD)
        · exact hya_xc h.symm
      · have hsub : ({v0, c, v4, a} : Finset (Fin 22)) ⊆ (Tc ∪ Sa) ∩ D := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_union_left _ hv0Tc, hv0D⟩
          · exact mem_inter.mpr ⟨mem_union_left _ hcTc, hcD⟩
          · exact mem_inter.mpr ⟨mem_union_right _ hv4Sa, hv4D⟩
          · exact mem_inter.mpr ⟨mem_union_right _ haSa, haD⟩
        have h4 : ({v0, c, v4, a} : Finset (Fin 22)).card = 4 := by
          rw [card_insert_of_notMem (by simp [h0c, h40.symm, h0a]),
              card_insert_of_notMem (by simp [h4c.symm, hca]), card_pair h4a]
        exact h4 ▸ card_le_card hsub
    · have hyb_xc : yb ≠ xc := fun h => hyab_ne (by push Not at hya_xc; exact hya_xc.trans h.symm)
      refine ⟨Tc, hTcK, Sb, hSbK, ?_, ?_⟩
      · refine disjoint_left.mpr fun z hz1 hz2 => ?_
        rw [hTc_eq] at hz1; rw [hSb_eq] at hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
        · exact h40 h.symm
        · exact h0b h
        · exact hyb_notD (h ▸ hv0D)
        · exact h4c h.symm
        · exact hcb h
        · exact hyb_notD (h ▸ hcD)
        · exact hxc_notD (h ▸ hv4D)
        · exact hxc_notD (h ▸ hbD)
        · exact hyb_xc h.symm
      · have hsub : ({v0, c, v4, b} : Finset (Fin 22)) ⊆ (Tc ∪ Sb) ∩ D := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_union_left _ hv0Tc, hv0D⟩
          · exact mem_inter.mpr ⟨mem_union_left _ hcTc, hcD⟩
          · exact mem_inter.mpr ⟨mem_union_right _ hv4Sb, hv4D⟩
          · exact mem_inter.mpr ⟨mem_union_right _ hbSb, hbD⟩
        have h4 : ({v0, c, v4, b} : Finset (Fin 22)).card = 4 := by
          rw [card_insert_of_notMem (by simp [h0c, h40.symm, h0b]),
              card_insert_of_notMem (by simp [h4c.symm, hcb]), card_pair h4b]
        exact h4 ▸ card_le_card hsub

/-- Close `K₂` (`|K₂| = 61`) with `Fin 20` whenever `|D10(K₂)| <= 5`. -/
private lemma close_k2_61_of_d10_le5 {K₂ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₂, A.card = 3)
    (linear : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1)
    (h61 : K₂.card = 61)
    (hD5 : ((univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10).card ≤ 5) :
    ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let D := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10
  change D.card ≤ 5 at hD5
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  have hfinish : ∀ M₃ : Finset (Finset (Fin 22)),
      M₃ ⊆ K₂ → (∀ A ∈ M₃, ∀ B ∈ M₃, A ≠ B → Disjoint A B) → 4 ≤ M₃.card →
      (D.filter fun v => ∀ E ∈ M₃, v ∉ E).card ≤ 1 →
      ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro M₃ hMsub hMdisj hM4 hDrem
    let K₃ := K₂ \ M₃
    have hK₃_le57 : K₃.card ≤ 57 := by dsimp only [K₃]; rw [card_sdiff_of_subset hMsub]; omega
    have hD10_3 : ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card ≤ 1 := by
      refine (card_le_card fun v hv => ?_).trans hDrem
      have h10_3 := (mem_filter.mp hv).2
      have hle1 : (K₃.filter fun B => v ∈ B).card ≤ (K₂.filter fun B => v ∈ B).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      have h10_2 : (K₂.filter fun B => v ∈ B).card = 10 := by have := hdeg10 v; omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ v, h10_2⟩, fun E hEM hvE => ?_⟩
      have hEin : E ∈ K₂.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hMsub hEM, hvE⟩
      have hsub' : K₃.filter (fun B => v ∈ B) ⊆ (K₂.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_filter.mp hB).1).2 (heq ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'; rw [card_erase_of_mem hEin] at hle; omega
    obtain ⟨c19, hc19⟩ := close_k19_le57_deg10_le1 57 K₃ le_rfl hK₃_le57
      (fun A hA => unif A (sdiff_subset hA))
      (fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB))
      (fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg10 v)) hD10_3
    exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 19) ⟨hMsub, hMdisj⟩ ⟨c19, hc19⟩
  have hext2 : ∀ A₁ ∈ K₂, ∀ A₂ ∈ K₂, Disjoint A₁ A₂ → D.card - 1 ≤ ((A₁ ∪ A₂) ∩ D).card →
      ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro A₁ hA₁ A₂ hA₂ h12 hcov
    let K₂' := K₂.filter fun B => Disjoint A₁ B
    have hdisj1 := E19Wave7Finite.card_disjoint_add_hitCount hA₁ (card_pos.mp (by rw [unif A₁ hA₁]; omega))
    have hhit1 := hitCount_le_sum_deg_sub3 hA₁ unif linear
    have hsum1 : ∑ v ∈ A₁, (K₂.filter fun B => v ∈ B).card ≤ 30 := by
      calc _ ≤ ∑ _v ∈ A₁, 10 := sum_le_sum fun v _ => hdeg10 v
        _ = 30 := by rw [sum_const, smul_eq_mul, unif A₁ hA₁]
    have hK₂'_ge33 : 33 ≤ K₂'.card := by dsimp only [K₂']; omega
    let U₁ := (univ : Finset (Fin 22)) \ A₁
    have hU₁ : U₁.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₁ hA₁]
    have hsub1 : ∀ B ∈ K₂', B ⊆ U₁ := fun B hB x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
    have hA₂' : A₂ ∈ K₂' := mem_filter.mpr ⟨hA₂, h12⟩
    let K₂'' := K₂'.filter fun B => Disjoint A₂ B
    have hdisj2 := E19Wave7Finite.card_disjoint_add_hitCount hA₂' (card_pos.mp (by rw [unif A₂ hA₂]; omega))
    have hhit2 := hitCount_le_sum_deg_sub3 hA₂' (fun B hB => unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
    have hsum2 : ∑ v ∈ A₂, (K₂'.filter fun B => v ∈ B).card ≤ 27 := by
      calc _ ≤ ∑ _v ∈ A₂, 9 := sum_le_sum fun v _ => deg_le_9_u19 hU₁ hsub1
            (fun B hB => unif B (mem_filter.mp hB).1) (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) v
        _ = 27 := by rw [sum_const, smul_eq_mul, unif A₂ hA₂]
    have hK₂''_gt7 : 7 < K₂''.card := by dsimp only [K₂'']; omega
    let U₂ := U₁ \ A₂
    have hU₂ : U₂.card = 16 := by rw [card_sdiff_of_subset (hsub1 A₂ hA₂'), hU₁, unif A₂ hA₂]
    have hexBC : ∃ B ∈ K₂'', ∃ C ∈ K₂'', Disjoint B C := by
      by_contra hno2
      have hint : ∀ B ∈ K₂'', ∀ C ∈ K₂'', (B ∩ C).Nonempty := fun B hB C hC => by
        rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨B, hB, C, hC, hd⟩
      have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3)
        (W := U₂) (fun B hB => unif B (mem_filter.mp (mem_filter.mp hB).1).1)
        (fun B hB x hx => mem_sdiff.mpr ⟨hsub1 B (mem_filter.mp hB).1 hx,
          fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
        (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1) hint
      rw [hU₂] at hle; change K₂''.card ≤ max 7 ((16 - 1) / 2) at hle; omega
    obtain ⟨B, hB'', C, hC'', hBC⟩ := hexBC
    have hB' := (mem_filter.mp hB'').1; have hA₂B := (mem_filter.mp hB'').2
    have hBK := (mem_filter.mp hB').1; have hA₁B := (mem_filter.mp hB').2
    have hC' := (mem_filter.mp hC'').1; have hA₂C := (mem_filter.mp hC'').2
    have hCK := (mem_filter.mp hC').1; have hA₁C := (mem_filter.mp hC').2
    have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K₂ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
      have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
    let M₃ : Finset (Finset (Fin 22)) := {A₁, A₂, B, C}
    have hM₃_card : M₃.card = 4 := by
      dsimp only [M₃]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne_d B C hBK hBC]
      · simp [hne_d A₂ B hA₂ hA₂B, hne_d A₂ C hA₂ hA₂C]
      · simp [hne_d A₁ A₂ hA₁ h12, hne_d A₁ B hA₁ hA₁B, hne_d A₁ C hA₁ hA₁C]
    have hM₃_sub : M₃ ⊆ K₂ := insert_subset hA₁ (insert_subset hA₂ (insert_subset hBK (singleton_subset_iff.mpr hCK)))
    have hM₃_disj : ∀ X ∈ M₃, ∀ Y ∈ M₃, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hne
      simp only [M₃, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact h12
      · exact hA₁B
      · exact hA₁C
      · exact h12.symm
      · exact (hne rfl).elim
      · exact hA₂B
      · exact hA₂C
      · exact hA₁B.symm
      · exact hA₂B.symm
      · exact (hne rfl).elim
      · exact hBC
      · exact hA₁C.symm
      · exact hA₂C.symm
      · exact hBC.symm
      · exact (hne rfl).elim
    have hDrem : (D.filter fun v => ∀ E ∈ M₃, v ∉ E).card ≤ 1 := by
      have hsub_rem : D.filter (fun v => ∀ E ∈ M₃, v ∉ E) ⊆ D \ ((A₁ ∪ A₂) ∩ D) := by
        intro v hv
        refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hmem => ?_⟩
        rcases mem_union.mp (mem_inter.mp hmem).1 with hv1 | hv2
        · exact (mem_filter.mp hv).2 A₁ (by simp [M₃]) hv1
        · exact (mem_filter.mp hv).2 A₂ (by simp [M₃]) hv2
      have hle := card_le_card hsub_rem
      rw [card_sdiff_of_subset inter_subset_right] at hle; omega
    exact hfinish M₃ hM₃_sub hM₃_disj (by omega) hDrem
  have hext1 : ∀ A₁ ∈ K₂, D.card - 1 ≤ (A₁ ∩ D).card →
      ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro A₁ hA₁ hcov
    let K₂' := K₂.filter fun B => Disjoint A₁ B
    have hdisj1 := E19Wave7Finite.card_disjoint_add_hitCount hA₁ (card_pos.mp (by rw [unif A₁ hA₁]; omega))
    have hhit1 := hitCount_le_sum_deg_sub3 hA₁ unif linear
    have hsum1 : ∑ v ∈ A₁, (K₂.filter fun B => v ∈ B).card ≤ 30 := by
      calc _ ≤ ∑ _v ∈ A₁, 10 := sum_le_sum fun v _ => hdeg10 v
        _ = 30 := by rw [sum_const, smul_eq_mul, unif A₁ hA₁]
    have hK₂'_ge33 : 33 ≤ K₂'.card := by dsimp only [K₂']; omega
    let U₁ := (univ : Finset (Fin 22)) \ A₁
    have hU₁ : U₁.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₁ hA₁]
    have hsub1 : ∀ B ∈ K₂', B ⊆ U₁ := fun B hB x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
    obtain ⟨A₂, B, C, hA₂', hB', hC', hA₂B, hA₂C, hBC⟩ := exists_m3_u19_ge25 hU₁ hsub1
      (fun B hB => unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) (by omega)
    have hA₂K := (mem_filter.mp hA₂').1; have hA₁A₂ := (mem_filter.mp hA₂').2
    have hBK := (mem_filter.mp hB').1; have hA₁B := (mem_filter.mp hB').2
    have hCK := (mem_filter.mp hC').1; have hA₁C := (mem_filter.mp hC').2
    have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K₂ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
      have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
    let M₃ : Finset (Finset (Fin 22)) := {A₁, A₂, B, C}
    have hM₃_card : M₃.card = 4 := by
      dsimp only [M₃]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne_d B C hBK hBC]
      · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C]
      · simp [hne_d A₁ A₂ hA₁ hA₁A₂, hne_d A₁ B hA₁ hA₁B, hne_d A₁ C hA₁ hA₁C]
    have hM₃_sub : M₃ ⊆ K₂ := insert_subset hA₁ (insert_subset hA₂K (insert_subset hBK (singleton_subset_iff.mpr hCK)))
    have hM₃_disj : ∀ X ∈ M₃, ∀ Y ∈ M₃, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hne
      simp only [M₃, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hA₁A₂
      · exact hA₁B
      · exact hA₁C
      · exact hA₁A₂.symm
      · exact (hne rfl).elim
      · exact hA₂B
      · exact hA₂C
      · exact hA₁B.symm
      · exact hA₂B.symm
      · exact (hne rfl).elim
      · exact hBC
      · exact hA₁C.symm
      · exact hA₂C.symm
      · exact hBC.symm
      · exact (hne rfl).elim
    have hDrem : (D.filter fun v => ∀ E ∈ M₃, v ∉ E).card ≤ 1 := by
      have hsub_rem : D.filter (fun v => ∀ E ∈ M₃, v ∉ E) ⊆ D \ (A₁ ∩ D) := fun v hv =>
        mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hmem => (mem_filter.mp hv).2 A₁ (by simp [M₃]) (mem_inter.mp hmem).1⟩
      have hle := card_le_card hsub_rem; rw [card_sdiff_of_subset inter_subset_right] at hle; omega
    exact hfinish M₃ hM₃_sub hM₃_disj (by omega) hDrem
  by_cases hD1 : D.card ≤ 1
  · obtain ⟨M₃, hM₃, hM₃4⟩ := E19N22K6770.exists_maximal_m4_n22 unif linear (by omega)
    exact hfinish M₃ hM₃.1.1 hM₃.1.2 hM₃4 ((card_le_card (filter_subset _ _)).trans hD1)
  by_cases hD2 : D.card = 2
  · obtain ⟨w, hwD⟩ := card_pos.mp (by omega : 0 < D.card)
    obtain ⟨A₁, hA₁⟩ := card_pos.mp (by rw [(mem_filter.mp hwD).2]; omega : 0 < (K₂.filter fun B => w ∈ B).card)
    have hcov : 1 ≤ (A₁ ∩ D).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_filter.mp hA₁).2, hwD⟩⟩
    exact hext1 A₁ (mem_filter.mp hA₁).1 (by omega)
  by_cases hD3 : D.card = 3
  · obtain ⟨w1, hw1D⟩ := card_pos.mp (by omega : 0 < D.card)
    have hnb := deg10_paired_in_subset unif linear (mem_filter.mp hw1D).2 (notMem_erase w1 D)
    rw [card_erase_of_mem hw1D, hD3] at hnb
    obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < ((D.erase w1).filter fun u => ∃ B ∈ K₂, w1 ∈ B ∧ u ∈ B).card)
    have hw2D := (mem_erase.mp (mem_filter.mp hw2).1).2
    have h12 : w1 ≠ w2 := (mem_erase.mp (mem_filter.mp hw2).1).1.symm
    obtain ⟨A₁, hA₁K, hw1A₁, hw2A₁⟩ := (mem_filter.mp hw2).2
    have hcov : 2 ≤ (A₁ ∩ D).card := by
      have hsub : ({w1, w2} : Finset (Fin 22)) ⊆ A₁ ∩ D :=
        insert_subset (mem_inter.mpr ⟨hw1A₁, hw1D⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2A₁, hw2D⟩))
      exact (card_pair h12) ▸ card_le_card hsub
    exact hext1 A₁ hA₁K (by omega)
  by_cases hD4 : D.card = 4
  · obtain ⟨w1, hw1D⟩ := card_pos.mp (by omega : 0 < D.card)
    have hnb := deg10_paired_in_subset unif linear (mem_filter.mp hw1D).2 (notMem_erase w1 D)
    rw [card_erase_of_mem hw1D, hD4] at hnb
    obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < ((D.erase w1).filter fun u => ∃ B ∈ K₂, w1 ∈ B ∧ u ∈ B).card)
    have hw2D := (mem_erase.mp (mem_filter.mp hw2).1).2
    have h12 : w1 ≠ w2 := (mem_erase.mp (mem_filter.mp hw2).1).1.symm
    obtain ⟨A₁, hA₁K, hw1A₁, hw2A₁⟩ := (mem_filter.mp hw2).2
    by_cases hcov3 : 3 ≤ (A₁ ∩ D).card
    · exact hext1 A₁ hA₁K (by omega)
    · have hrem : 0 < (D \ A₁).card := by
        have hle : (A₁ ∩ D).card ≤ 2 := by omega
        have hsd := card_sdiff_add_card_inter D A₁
        rw [inter_comm] at hsd; omega
      obtain ⟨w3, hw3⟩ := card_pos.mp hrem
      have hw3D := (mem_sdiff.mp hw3).1; have hw3A₁ := (mem_sdiff.mp hw3).2
      have hhit := deg_hitting_triple_le_3 linear (unif A₁ hA₁K) hw3A₁
      have hsp := card_filter_add_card_filter_not (s := K₂.filter fun B => w3 ∈ B) (p := fun B => (A₁ ∩ B).Nonempty)
      rw [(mem_filter.mp hw3D).2] at hsp
      obtain ⟨A₂, hA₂⟩ := card_pos.mp (by omega : 0 < ((K₂.filter fun B => w3 ∈ B).filter fun B => ¬ (A₁ ∩ B).Nonempty).card)
      have hA₂K := (mem_filter.mp (mem_filter.mp hA₂).1).1
      have hw3A₂ := (mem_filter.mp (mem_filter.mp hA₂).1).2
      have hdisj : Disjoint A₁ A₂ := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hA₂).2)
      have hsub : ({w1, w2, w3} : Finset (Fin 22)) ⊆ (A₁ ∪ A₂) ∩ D := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨mem_union_left _ hw1A₁, hw1D⟩
        · exact mem_inter.mpr ⟨mem_union_left _ hw2A₁, hw2D⟩
        · exact mem_inter.mpr ⟨mem_union_right _ hw3A₂, hw3D⟩
      have h13 : w1 ≠ w3 := fun h => hw3A₁ (h ▸ hw1A₁)
      have h23 : w2 ≠ w3 := fun h => hw3A₁ (h ▸ hw2A₁)
      have h3 : ({w1, w2, w3} : Finset (Fin 22)).card = 3 := by
        rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      exact hext2 A₁ hA₁K A₂ hA₂K hdisj (by have := card_le_card hsub; omega)
  · have hD5eq : D.card = 5 := by omega
    obtain ⟨A₁, hA₁, A₂, hA₂, hdisj, hcov⟩ := exists_two_disj_cov4_of_d5 unif linear hD5eq (fun w hw => (mem_filter.mp hw).2)
    exact hext2 A₁ hA₁ A₂ hA₂ hdisj (by omega)

/-- Close `K₂` (`|K₂| = 61`) in the 7-vertex Fano subcase (`|D10(K₂)| = 6`). -/
private lemma close_k2_61_of_fano {K₂ : Finset (Finset (Fin 22))}
    (unif : ∀ A ∈ K₂, A.card = 3)
    (linear : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1)
    (h61 : K₂.card = 61)
    {D : Finset (Fin 22)}
    (hDeq : D = (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10)
    (hD6 : D.card = 6)
    (hpairD : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∃ B ∈ K₂, u ∈ B ∧ v ∈ B)
    (hA₁_ex : ∃ A₁ ∈ K₂, A₁ ⊆ D) :
    ∃ c : {A // A ∈ K₂} → Fin 20, ∀ A B : {A // A ∈ K₂}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hdeg10 := E19N22K6770.vertex_deg_le_10_n22 unif linear
  obtain ⟨A₁, hA₁K, hA₁D⟩ := hA₁_ex
  let K₂' := K₂.filter fun B => Disjoint A₁ B
  have hdisj1 := E19Wave7Finite.card_disjoint_add_hitCount hA₁K (card_pos.mp (by rw [unif A₁ hA₁K]; omega))
  have hhit1 := hitCount_le_sum_deg_sub3 hA₁K unif linear
  have hsum1 : ∑ v ∈ A₁, (K₂.filter fun B => v ∈ B).card ≤ 30 := by
    calc _ ≤ ∑ _v ∈ A₁, 10 := sum_le_sum fun v _ => hdeg10 v
      _ = 30 := by rw [sum_const, smul_eq_mul, unif A₁ hA₁K]
  have hK₂'_ge33 : 33 ≤ K₂'.card := by dsimp only [K₂']; omega
  let U₁ := (univ : Finset (Fin 22)) \ A₁
  have hU₁ : U₁.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₁ hA₁K]
  have hsub1 : ∀ B ∈ K₂', B ⊆ U₁ := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  have hdeg7_rem : ∀ w ∈ D \ A₁, (K₂'.filter fun B => w ∈ B).card = 7 := by
    intro w hw
    have hwD := (mem_sdiff.mp hw).1; have hwA₁ := (mem_sdiff.mp hw).2
    have hw10 : (K₂.filter fun B => w ∈ B).card = 10 := by rw [hDeq] at hwD; exact (mem_filter.mp hwD).2
    have hhit_ge3 : 3 ≤ ((K₂.filter fun B => w ∈ B).filter fun B => (A₁ ∩ B).Nonempty).card := by
      have hex_a : ∀ a : {x // x ∈ A₁}, ∃ B ∈ K₂, w ∈ B ∧ a.1 ∈ B := fun a =>
        hpairD w hwD a.1 (hA₁D a.2) (fun h => hwA₁ (h ▸ a.2))
      choose Ba hBaK hwBa haBa using hex_a
      have hinj : Function.Injective (fun a : {x // x ∈ A₁} =>
          (⟨Ba a, mem_filter.mpr ⟨mem_filter.mpr ⟨hBaK a, hwBa a⟩, ⟨a.1, mem_inter.mpr ⟨a.2, haBa a⟩⟩⟩⟩ :
            {B // B ∈ (K₂.filter fun B => w ∈ B).filter fun B => (A₁ ∩ B).Nonempty})) := by
        intro a1 a2 heq; by_contra hne
        have hBeq : Ba a1 = Ba a2 := congrArg Subtype.val heq
        have hBneA₁ : Ba a1 ≠ A₁ := fun h => hwA₁ (h ▸ hwBa a1)
        have hsub : ({a1.1, a2.1} : Finset (Fin 22)) ⊆ Ba a1 ∩ A₁ :=
          insert_subset (mem_inter.mpr ⟨haBa a1, a1.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hBeq ▸ haBa a2, a2.2⟩))
        have hle := (card_le_card hsub).trans (linear (Ba a1) (hBaK a1) A₁ hA₁K hBneA₁)
        rw [card_pair (fun h => hne (Subtype.ext h))] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle; rw [unif A₁ hA₁K] at hle; exact hle
    have hhit_le3 := deg_hitting_triple_le_3 linear (unif A₁ hA₁K) hwA₁
    have hsp := card_filter_add_card_filter_not (s := K₂.filter fun B => w ∈ B) (p := fun B => (A₁ ∩ B).Nonempty)
    have heq : K₂'.filter (fun B => w ∈ B) = (K₂.filter fun B => w ∈ B).filter fun B => ¬ (A₁ ∩ B).Nonempty := by
      ext B; simp only [K₂', mem_filter, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; omega
  have hrem3 : (D \ A₁).card = 3 := by rw [card_sdiff_of_subset hA₁D, hD6, unif A₁ hA₁K]
  obtain ⟨w5, hw5, w6, hw6, h56⟩ := one_lt_card.mp (by omega : 1 < (D \ A₁).card)
  have hw5deg7 := hdeg7_rem w5 hw5
  obtain ⟨A₂, hA₂w5⟩ := card_pos.mp (by omega : 0 < (K₂'.filter fun B => w5 ∈ B).card)
  have hA₂' := (mem_filter.mp hA₂w5).1; have hw5A₂ := (mem_filter.mp hA₂w5).2
  have hA₂K := (mem_filter.mp hA₂').1; have hA₁A₂ := (mem_filter.mp hA₂').2
  let K₂'' := K₂'.filter fun B => Disjoint A₂ B
  have hdisj2 := E19Wave7Finite.card_disjoint_add_hitCount hA₂' (card_pos.mp (by rw [unif A₂ hA₂K]; omega))
  have hhit2 := hitCount_le_sum_deg_sub3 hA₂' (fun B hB => unif B (mem_filter.mp hB).1)
    (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
  have hsum2 : ∑ v ∈ A₂, (K₂'.filter fun B => v ∈ B).card ≤ 25 := by
    rw [← add_sum_erase A₂ _ hw5A₂, hw5deg7]
    have hrest : ∑ v ∈ A₂.erase w5, (K₂'.filter fun B => v ∈ B).card ≤ ∑ _v ∈ A₂.erase w5, 9 :=
      sum_le_sum fun v _ => deg_le_9_u19 hU₁ hsub1 (fun B hB => unif B (mem_filter.mp hB).1)
        (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) v
    rw [sum_const, smul_eq_mul, card_erase_of_mem hw5A₂, unif A₂ hA₂K] at hrest; omega
  have hK₂''_ge10 : 10 ≤ K₂''.card := by dsimp only [K₂'']; omega
  have hexBC : ∃ B ∈ K₂'', ∃ C ∈ K₂'', Disjoint B C ∧ 5 ≤ ((A₁ ∪ A₂ ∪ B ∪ C) ∩ D).card := by
    by_cases hw6A₂ : w6 ∈ A₂
    · let U₂ := U₁ \ A₂
      have hU₂ : U₂.card = 16 := by rw [card_sdiff_of_subset (hsub1 A₂ hA₂'), hU₁, unif A₂ hA₂K]
      have hex2 : ∃ B ∈ K₂'', ∃ C ∈ K₂'', Disjoint B C := by
        by_contra hno2
        have hint : ∀ B ∈ K₂'', ∀ C ∈ K₂'', (B ∩ C).Nonempty := fun B hB C hC => by
          rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨B, hB, C, hC, hd⟩
        have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3)
          (W := U₂) (fun B hB => unif B (mem_filter.mp (mem_filter.mp hB).1).1)
          (fun B hB x hx => mem_sdiff.mpr ⟨hsub1 B (mem_filter.mp hB).1 hx,
            fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
          (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1) hint
        rw [hU₂] at hle; change K₂''.card ≤ max 7 ((16 - 1) / 2) at hle; omega
      obtain ⟨B, hB, C, hC, hBC⟩ := hex2
      refine ⟨B, hB, C, hC, hBC, ?_⟩
      have hsub : insert w5 (insert w6 A₁) ⊆ (A₁ ∪ A₂ ∪ B ∪ C) ∩ D :=
        insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw5A₂)), (mem_sdiff.mp hw5).1⟩)
          (insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw6A₂)), (mem_sdiff.mp hw6).1⟩)
            (fun x hx => mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ hx)), hA₁D hx⟩))
      have h5 : (insert w5 (insert w6 A₁)).card = 5 := by
        rw [card_insert_of_notMem (by simp [h56, (mem_sdiff.mp hw5).2]),
            card_insert_of_notMem (mem_sdiff.mp hw6).2, unif A₁ hA₁K]
      exact h5 ▸ card_le_card hsub
    · have hw6deg7 := hdeg7_rem w6 hw6
      have hhitA₂ := deg_hitting_triple_le_3 (K := K₂')
        (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) (unif A₂ hA₂K) hw6A₂
      have hsp6 := card_filter_add_card_filter_not (s := K₂'.filter fun B => w6 ∈ B) (p := fun B => (A₂ ∩ B).Nonempty)
      have heq6 : K₂''.filter (fun B => w6 ∈ B) = (K₂'.filter fun B => w6 ∈ B).filter fun B => ¬ (A₂ ∩ B).Nonempty := by
        ext B; simp only [K₂'', mem_filter, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      have hdeg6_ge4 : 4 ≤ (K₂''.filter fun B => w6 ∈ B).card := by rw [heq6]; omega
      have hdeg6_le7 : (K₂''.filter fun B => w6 ∈ B).card ≤ 7 := by
        exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (by omega)
      have hspC := card_filter_add_card_filter_not (s := K₂'') (p := fun B => w6 ∈ B)
      obtain ⟨C, hC⟩ := card_pos.mp (by omega : 0 < (K₂''.filter fun B => w6 ∉ B).card)
      have hCK'' := (mem_filter.mp hC).1; have hw6C : w6 ∉ C := (mem_filter.mp hC).2
      have hhitC := deg_hitting_triple_le_3 (K := K₂'')
        (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1)
        (unif C (mem_filter.mp (mem_filter.mp hCK'').1).1) hw6C
      have hspB := card_filter_add_card_filter_not (s := K₂''.filter fun B => w6 ∈ B) (p := fun B => (C ∩ B).Nonempty)
      obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < ((K₂''.filter fun B => w6 ∈ B).filter fun B => ¬ (C ∩ B).Nonempty).card)
      have hBK'' := (mem_filter.mp (mem_filter.mp hB).1).1
      have hw6B := (mem_filter.mp (mem_filter.mp hB).1).2
      have hBC : Disjoint B C := (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hB).2)).symm
      refine ⟨B, hBK'', C, hCK'', hBC, ?_⟩
      have hsub : insert w5 (insert w6 A₁) ⊆ (A₁ ∪ A₂ ∪ B ∪ C) ∩ D :=
        insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw5A₂)), (mem_sdiff.mp hw5).1⟩)
          (insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ hw6B), (mem_sdiff.mp hw6).1⟩)
            (fun x hx => mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ hx)), hA₁D hx⟩))
      have h5 : (insert w5 (insert w6 A₁)).card = 5 := by
        rw [card_insert_of_notMem (by simp [h56, (mem_sdiff.mp hw5).2]),
            card_insert_of_notMem (mem_sdiff.mp hw6).2, unif A₁ hA₁K]
      exact h5 ▸ card_le_card hsub
  obtain ⟨B, hB'', C, hC'', hBC, hcov5⟩ := hexBC
  have hB' := (mem_filter.mp hB'').1; have hA₂B := (mem_filter.mp hB'').2
  have hBK := (mem_filter.mp hB').1; have hA₁B := (mem_filter.mp hB').2
  have hC' := (mem_filter.mp hC'').1; have hA₂C := (mem_filter.mp hC'').2
  have hCK := (mem_filter.mp hC').1; have hA₁C := (mem_filter.mp hC').2
  have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K₂ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M₃ : Finset (Finset (Fin 22)) := {A₁, A₂, B, C}
  have hM₃_card : M₃.card = 4 := by
    dsimp only [M₃]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_d B C hBK hBC]
    · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C]
    · simp [hne_d A₁ A₂ hA₁K hA₁A₂, hne_d A₁ B hA₁K hA₁B, hne_d A₁ C hA₁K hA₁C]
  have hM₃_sub : M₃ ⊆ K₂ := insert_subset hA₁K (insert_subset hA₂K (insert_subset hBK (singleton_subset_iff.mpr hCK)))
  have hM₃_disj : ∀ X ∈ M₃, ∀ Y ∈ M₃, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hne
    simp only [M₃, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₁A₂
    · exact hA₁B
    · exact hA₁C
    · exact hA₁A₂.symm
    · exact (hne rfl).elim
    · exact hA₂B
    · exact hA₂C
    · exact hA₁B.symm
    · exact hA₂B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hA₁C.symm
    · exact hA₂C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
  let K₃ := K₂ \ M₃
  have hK₃_le57 : K₃.card ≤ 57 := by dsimp only [K₃]; rw [card_sdiff_of_subset hM₃_sub]; omega
  have hD10_3 : ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10).card ≤ 1 := by
    have hsub_rem : ((univ : Finset (Fin 22)).filter fun v => (K₃.filter fun B => v ∈ B).card = 10) ⊆
        D \ ((A₁ ∪ A₂ ∪ B ∪ C) ∩ D) := by
      intro v hv
      have h10_3 := (mem_filter.mp hv).2
      have hle1 : (K₃.filter fun E => v ∈ E).card ≤ (K₂.filter fun E => v ∈ E).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      have h10_2 : (K₂.filter fun E => v ∈ E).card = 10 := by have := hdeg10 v; omega
      have hvD : v ∈ D := by rw [hDeq]; exact mem_filter.mpr ⟨mem_univ v, h10_2⟩
      refine mem_sdiff.mpr ⟨hvD, fun hmem => ?_⟩
      have hvM : ∃ E ∈ M₃, v ∈ E := by
        have hvU := (mem_inter.mp hmem).1
        simp only [mem_union] at hvU
        rcases hvU with ((h | h) | h) | h
        · exact ⟨A₁, by simp [M₃], h⟩
        · exact ⟨A₂, by simp [M₃], h⟩
        · exact ⟨B, by simp [M₃], h⟩
        · exact ⟨C, by simp [M₃], h⟩
      obtain ⟨E, hEM, hvE⟩ := hvM
      have hEin : E ∈ K₂.filter (fun X => v ∈ X) := mem_filter.mpr ⟨hM₃_sub hEM, hvE⟩
      have hsub' : K₃.filter (fun X => v ∈ X) ⊆ (K₂.filter fun X => v ∈ X).erase E := fun X hX =>
        mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_filter.mp hX).1).2 (heq ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hX).1, (mem_filter.mp hX).2⟩⟩
      have hle := card_le_card hsub'; rw [card_erase_of_mem hEin] at hle; omega
    have hle := card_le_card hsub_rem
    rw [card_sdiff_of_subset inter_subset_right] at hle; omega
  obtain ⟨c19, hc19⟩ := close_k19_le57_deg10_le1 57 K₃ le_rfl hK₃_le57
    (fun A hA => unif A (sdiff_subset hA))
    (fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB))
    (fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg10 v)) hD10_3
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 19) ⟨hM₃_sub, hM₃_disj⟩ ⟨c19, hc19⟩

/-- Main theorem for `n = 22`, `|K| = 71`. -/
theorem close_n22_k71 (K : Finset (Finset (Fin 22)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h71 : K.card = 71) :
    ∃ c : {A // A ∈ K} → Fin 22, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨M₁, hM₁, hM₁5⟩ := E19N22K6770.exists_maximal_m5_n22 unif linear (by omega)
  let K₁ := K \ M₁
  have hK₁_unif : ∀ A ∈ K₁, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₁_lin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₁_le66 : K₁.card ≤ 66 := by dsimp only [K₁]; rw [card_sdiff_of_subset hM₁.1.1]; omega
  by_cases hle65 : K₁.card ≤ 65
  · exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 21) hM₁.1
      (E19N22K6770.close_n22_le65_col21 K₁ hK₁_unif hK₁_lin hle65)
  have hK₁_66 : K₁.card = 66 := by omega
  have hM₁_eq5 : M₁.card = 5 := by
    have h := card_sdiff_of_subset hM₁.1.1; dsimp only [K₁] at hK₁_66; omega
  have hdeg10_1 := E19N22K6770.vertex_deg_le_10_n22 hK₁_unif hK₁_lin
  let D₁ := (univ : Finset (Fin 22)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10
  have hD₁_le7 : D₁.card ≤ 7 := by
    have hV_card : (M₁.biUnion id).card = 15 := by
      have hpwM₁ : (M₁ : Set (Finset (Fin 22))).PairwiseDisjoint id := fun A hA B hB hne => hM₁.1.2 A hA B hB hne
      rw [card_biUnion hpwM₁]
      calc ∑ A ∈ M₁, A.card = ∑ _A ∈ M₁, 3 := sum_congr rfl fun A hA => unif A (hM₁.1.1 hA)
        _ = 15 := by rw [sum_const, smul_eq_mul, hM₁_eq5]
    have hdisj : Disjoint D₁ (M₁.biUnion id) := disjoint_left.mpr fun v hvD hvM => by
      obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hvM
      have h10 := (mem_filter.mp hvD).2
      have hEin : E ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hM₁.1.1 hEM, hvE⟩
      have hsub : K₁.filter (fun B => v ∈ B) ⊆ (K.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_filter.mp hB).1).2 (heq ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hEin] at hle
      have h10K := E19N22K6770.vertex_deg_le_10_n22 unif linear v; omega
    have hsub : D₁ ⊆ (univ : Finset (Fin 22)) \ (M₁.biUnion id) := fun v hv =>
      mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hdisj hv⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hV_card] at hle; exact hle
  have hpeel_M2_of_A0 : ∀ A₀ ∈ K₁, ∑ v ∈ A₀, (K₁.filter fun B => v ∈ B).card ≤ 29 →
      ∃ M₂ : Finset (Finset (Fin 22)),
        ((M₂ ⊆ K₁ ∧ ∀ A ∈ M₂, ∀ B ∈ M₂, A ≠ B → Disjoint A B) ∧
         ∀ A ∈ K₁ \ M₂, ∃ E ∈ M₂, (A ∩ E).Nonempty) ∧ 5 ≤ M₂.card ∧ A₀ ∈ M₂ := by
    intro A₀ hA₀ hsum29
    let K₁' := K₁.filter fun B => Disjoint A₀ B
    have hdisj := E19Wave7Finite.card_disjoint_add_hitCount hA₀ (card_pos.mp (by rw [hK₁_unif A₀ hA₀]; omega))
    have hhit := hitCount_le_sum_deg_sub3 hA₀ hK₁_unif hK₁_lin
    have hK₁'_ge39 : 39 ≤ K₁'.card := by dsimp only [K₁']; omega
    let U₁ := (univ : Finset (Fin 22)) \ A₀
    have hU₁ : U₁.card = 19 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hK₁_unif A₀ hA₀]
    have hsub1 : ∀ B ∈ K₁', B ⊆ U₁ := fun B hB x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
    obtain ⟨A₂, B, C, D, hA₂', hB', hC', hD', hA₂B, hA₂C, hA₂D, hBC, hBD, hCD⟩ := exists_m4_u19_ge39 hU₁ hsub1
      (fun B hB => hK₁_unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => hK₁_lin B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1) hK₁'_ge39
    have hA₂K := (mem_filter.mp hA₂').1; have hA₀A₂ := (mem_filter.mp hA₂').2
    have hBK := (mem_filter.mp hB').1; have hA₀B := (mem_filter.mp hB').2
    have hCK := (mem_filter.mp hC').1; have hA₀C := (mem_filter.mp hC').2
    have hDK := (mem_filter.mp hD').1; have hA₀D := (mem_filter.mp hD').2
    have hne_d : ∀ X Y : Finset (Fin 22), X ∈ K₁ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
      have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := hK₁_unif X hX; rw [this] at hc; simp at hc
    let M₀ : Finset (Finset (Fin 22)) := {A₀, A₂, B, C, D}
    have hM₀_card : M₀.card = 5 := by
      dsimp only [M₀]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne_d C D hCK hCD]
      · simp [hne_d B C hBK hBC, hne_d B D hBK hBD]
      · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C, hne_d A₂ D hA₂K hA₂D]
      · simp [hne_d A₀ A₂ hA₀ hA₀A₂, hne_d A₀ B hA₀ hA₀B, hne_d A₀ C hA₀ hA₀C, hne_d A₀ D hA₀ hA₀D]
    have hM₀ : M₀ ⊆ K₁ ∧ ∀ X ∈ M₀, ∀ Y ∈ M₀, X ≠ Y → Disjoint X Y := by
      refine ⟨insert_subset hA₀ (insert_subset hA₂K (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK)))), ?_⟩
      intro X hX Y hY hne
      simp only [M₀, mem_insert, mem_singleton] at hX hY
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
    obtain ⟨M₂, hM₂max, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K₁ (K₁.card - 5) M₀
      (by rw [hM₀_card]) hM₀
    exact ⟨M₂, hM₂max, hM₀_card ▸ card_le_card hsub, hsub (by simp [M₀])⟩
  have hK₁_col21 : ∃ c₁ : {A // A ∈ K₁} → Fin 21,
      ∀ A B : {A // A ∈ K₁}, A ≠ B → (A.1 ∩ B.1).Nonempty → c₁ A ≠ c₁ B := by
    by_cases hD₁5 : D₁.card ≤ 5
    · obtain ⟨M₂, hM₂, hM₂5⟩ := E19N22K6770.exists_maximal_m5_n22 hK₁_unif hK₁_lin (by omega)
      by_cases hle60 : (K₁ \ M₂).card ≤ 60
      · exact E19N22K6770.colorable_21_of_peel_to_60_n22 hK₁_unif hK₁_lin hM₂ hle60
      · have h61 : (K₁ \ M₂).card = 61 := by rw [card_sdiff_of_subset hM₂.1.1] at hle60 ⊢; omega
        have hD₂5 : ((univ : Finset (Fin 22)).filter fun v => ((K₁ \ M₂).filter fun B => v ∈ B).card = 10).card ≤ 5 := by
          refine (card_le_card fun v hv => ?_).trans hD₁5
          have h10 := (mem_filter.mp hv).2
          have hle1 : ((K₁ \ M₂).filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have hle2 := hdeg10_1 v
          exact mem_filter.mpr ⟨mem_univ v, by omega⟩
        exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 20) hM₂.1
          (close_k2_61_of_d10_le5 (fun A hA => hK₁_unif A (sdiff_subset hA))
            (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)) h61 hD₂5)
    by_cases hex_cross : ∃ A₀ ∈ K₁, 2 ≤ (A₀ ∩ D₁).card ∧ (A₀ \ D₁).Nonempty
    · obtain ⟨A₀, hA₀, hA₀D2, x, hx⟩ := hex_cross
      have hxA₀ := (mem_sdiff.mp hx).1; have hxD₁ := (mem_sdiff.mp hx).2
      have hx9 : (K₁.filter fun B => x ∈ B).card ≤ 9 := by
        have hle := hdeg10_1 x
        have hne : (K₁.filter fun B => x ∈ B).card ≠ 10 := fun h => hxD₁ (mem_filter.mpr ⟨mem_univ x, h⟩)
        omega
      have hsum29 : ∑ v ∈ A₀, (K₁.filter fun B => v ∈ B).card ≤ 29 := by
        rw [← add_sum_erase A₀ _ hxA₀]
        have hrest : ∑ v ∈ A₀.erase x, (K₁.filter fun B => v ∈ B).card ≤ ∑ _v ∈ A₀.erase x, 10 :=
          sum_le_sum fun v _ => hdeg10_1 v
        rw [sum_const, smul_eq_mul, card_erase_of_mem hxA₀, hK₁_unif A₀ hA₀] at hrest; omega
      obtain ⟨M₂, hM₂, hM₂5, hA₀M₂⟩ := hpeel_M2_of_A0 A₀ hA₀ hsum29
      by_cases hle60 : (K₁ \ M₂).card ≤ 60
      · exact E19N22K6770.colorable_21_of_peel_to_60_n22 hK₁_unif hK₁_lin hM₂ hle60
      · have h61 : (K₁ \ M₂).card = 61 := by rw [card_sdiff_of_subset hM₂.1.1] at hle60 ⊢; omega
        have hD₂5 : ((univ : Finset (Fin 22)).filter fun v => ((K₁ \ M₂).filter fun B => v ∈ B).card = 10).card ≤ 5 := by
          have hsub : ((univ : Finset (Fin 22)).filter fun v => ((K₁ \ M₂).filter fun B => v ∈ B).card = 10) ⊆
              D₁ \ (A₀ ∩ D₁) := by
            intro v hv
            have h10 := (mem_filter.mp hv).2
            have hle1 : ((K₁ \ M₂).filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card :=
              card_le_card (filter_subset_filter _ sdiff_subset)
            have h10_1 : (K₁.filter fun B => v ∈ B).card = 10 := by have := hdeg10_1 v; omega
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, h10_1⟩, fun hmem => ?_⟩
            have hvA₀ := (mem_inter.mp hmem).1
            have hEin : A₀ ∈ K₁.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hA₀, hvA₀⟩
            have hsub' : (K₁ \ M₂).filter (fun B => v ∈ B) ⊆ (K₁.filter fun B => v ∈ B).erase A₀ := fun B hB =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_filter.mp hB).1).2 (heq ▸ hA₀M₂),
                mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
            have hle := card_le_card hsub'; rw [card_erase_of_mem hEin] at hle; omega
          have hle := card_le_card hsub; rw [card_sdiff_of_subset inter_subset_right] at hle; omega
        exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 20) hM₂.1
          (close_k2_61_of_d10_le5 (fun A hA => hK₁_unif A (sdiff_subset hA))
            (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)) h61 hD₂5)
    · push Not at hex_cross
      have hclosed_D₁ : ∀ A ∈ K₁, 2 ≤ (A ∩ D₁).card → A ⊆ D₁ := fun A hA h2 => by
        have hemp := hex_cross A hA h2; rw [sdiff_eq_empty_iff_subset] at hemp; exact hemp
      obtain ⟨w1, hw1D₁⟩ := card_pos.mp (by omega : 0 < D₁.card)
      have hex_A0 : ∃ A₀ ∈ K₁, w1 ∈ A₀ ∧ A₀ ∩ D₁ = {w1} := by
        let Sw := K₁.filter fun B => w1 ∈ B
        let S_in := Sw.filter fun B => B ⊆ D₁
        have hSin_le3 : S_in.card ≤ 3 := by
          have hpw : (S_in : Set (Finset (Fin 22))).PairwiseDisjoint (fun B => B.erase w1) := by
            intro B₁ h1 B₂ h2 hne
            refine disjoint_left.mpr fun u hu1 hu2 => ?_
            have hsub : ({w1, u} : Finset (Fin 22)) ⊆ B₁ ∩ B₂ :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
            have hle := (card_le_card hsub).trans
              (hK₁_lin B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1 hne)
            rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
          have hsub : S_in.biUnion (fun B => B.erase w1) ⊆ D₁.erase w1 := by
            intro u hu; obtain ⟨B, hB, huB⟩ := mem_biUnion.mp hu
            exact mem_erase.mpr ⟨(mem_erase.mp huB).1, (mem_filter.mp hB).2 (erase_subset _ _ huB)⟩
          have hsum : ∑ B ∈ S_in, (B.erase w1).card = S_in.card * 2 := by
            calc _ = ∑ _B ∈ S_in, 2 := sum_congr rfl fun B hB =>
                  by rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hB).1).2, hK₁_unif B (mem_filter.mp (mem_filter.mp hB).1).1]
              _ = S_in.card * 2 := by simp
          have hle := card_le_card hsub; rw [card_biUnion hpw, hsum, card_erase_of_mem hw1D₁] at hle; omega
        have hsp := card_filter_add_card_filter_not (s := Sw) (p := fun B => B ⊆ D₁)
        change S_in.card + (Sw.filter fun B => ¬ B ⊆ D₁).card = Sw.card at hsp
        have hSw10 : Sw.card = 10 := (mem_filter.mp hw1D₁).2
        obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < (Sw.filter fun B => ¬ B ⊆ D₁).card)
        have hA₀K := (mem_filter.mp (mem_filter.mp hA₀).1).1
        have hw1A₀ := (mem_filter.mp (mem_filter.mp hA₀).1).2
        have hA₀notD := (mem_filter.mp hA₀).2
        refine ⟨A₀, hA₀K, hw1A₀, ?_⟩
        have hle1 : (A₀ ∩ D₁).card ≤ 1 := by
          by_contra hgt; exact hA₀notD (hclosed_D₁ A₀ hA₀K (by omega))
        exact eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hw1A₀, hw1D₁⟩, fun x hx => by
          by_contra hne
          have h2 : ({w1, x} : Finset (Fin 22)) ⊆ A₀ ∩ D₁ :=
            insert_subset (mem_inter.mpr ⟨hw1A₀, hw1D₁⟩) (singleton_subset_iff.mpr hx)
          have := card_le_card h2; rw [card_pair (Ne.symm hne)] at this; omega⟩
      obtain ⟨A₀, hA₀K, hw1A₀, hA₀inter⟩ := hex_A0
      have hsum28 : ∑ v ∈ A₀, (K₁.filter fun B => v ∈ B).card ≤ 29 := by
        rw [← add_sum_erase A₀ _ hw1A₀]
        have hrest : ∑ v ∈ A₀.erase w1, (K₁.filter fun B => v ∈ B).card ≤ ∑ _v ∈ A₀.erase w1, 9 :=
          sum_le_sum fun v hv => by
            have hv_notD : v ∉ D₁ := fun hvD => by
              have hm : v ∈ A₀ ∩ D₁ := mem_inter.mpr ⟨(mem_erase.mp hv).2, hvD⟩
              rw [hA₀inter, mem_singleton] at hm; exact (mem_erase.mp hv).1 hm
            have hle := hdeg10_1 v
            have hne : (K₁.filter fun B => v ∈ B).card ≠ 10 := fun h => hv_notD (mem_filter.mpr ⟨mem_univ v, h⟩)
            omega
        rw [sum_const, smul_eq_mul, card_erase_of_mem hw1A₀, hK₁_unif A₀ hA₀K] at hrest
        have h10 := hdeg10_1 w1; omega
      obtain ⟨M₂, hM₂, hM₂5, hA₀M₂⟩ := hpeel_M2_of_A0 A₀ hA₀K hsum28
      by_cases hle60 : (K₁ \ M₂).card ≤ 60
      · exact E19N22K6770.colorable_21_of_peel_to_60_n22 hK₁_unif hK₁_lin hM₂ hle60
      · have h61 : (K₁ \ M₂).card = 61 := by rw [card_sdiff_of_subset hM₂.1.1] at hle60 ⊢; omega
        let K₂ := K₁ \ M₂
        let D₂ := (univ : Finset (Fin 22)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10
        have hD₂_sub : D₂ ⊆ D₁.erase w1 := by
          intro v hv
          have h10 := (mem_filter.mp hv).2
          have hle1 : (K₂.filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have h10_1 : (K₁.filter fun B => v ∈ B).card = 10 := by have := hdeg10_1 v; omega
          refine mem_erase.mpr ⟨fun heq => ?_, mem_filter.mpr ⟨mem_univ v, h10_1⟩⟩
          rw [heq] at h10 h10_1
          have hEin : A₀ ∈ K₁.filter (fun B => w1 ∈ B) := mem_filter.mpr ⟨hA₀K, hw1A₀⟩
          have hsub' : K₂.filter (fun B => w1 ∈ B) ⊆ (K₁.filter fun B => w1 ∈ B).erase A₀ := fun B hB =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hA₀M₂),
              mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
          have hle := card_le_card hsub'; rw [card_erase_of_mem hEin] at hle; omega
        by_cases hD₂5 : D₂.card ≤ 5
        · exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 20) hM₂.1
            (close_k2_61_of_d10_le5 (fun A hA => hK₁_unif A (sdiff_subset hA))
              (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)) h61 hD₂5)
        · have hD₂_6 : D₂.card = 6 := by
            have := card_le_card hD₂_sub; rw [card_erase_of_mem hw1D₁] at this; omega
          have hD₁_7 : D₁.card = 7 := by
            have := card_le_card hD₂_sub; rw [card_erase_of_mem hw1D₁] at this; omega
          have hD₂_eq : D₂ = D₁.erase w1 := eq_of_subset_of_card_le hD₂_sub (by rw [card_erase_of_mem hw1D₁]; omega)
          have hpairD₁ : ∀ u ∈ D₁, ∀ v ∈ D₁, u ≠ v → ∃ B ∈ K₁, B ⊆ D₁ ∧ u ∈ B ∧ v ∈ B := by
            intro u huD₁ v hvD₁ huv
            let Su := (K₁.filter fun B => u ∈ B).filter fun B => B ⊆ D₁
            have hpw : (Su : Set (Finset (Fin 22))).PairwiseDisjoint (fun B => B.erase u) := by
              intro B₁ h1 B₂ h2 hne
              refine disjoint_left.mpr fun x hx1 hx2 => ?_
              have hsub : ({u, x} : Finset (Fin 22)) ⊆ B₁ ∩ B₂ :=
                insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
              have hle := (card_le_card hsub).trans
                (hK₁_lin B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1 hne)
              rw [card_pair (mem_erase.mp hx1).1.symm] at hle; omega
            have hsub_u : Su.biUnion (fun B => B.erase u) ⊆ D₁.erase u := by
              intro x hx; obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
              exact mem_erase.mpr ⟨(mem_erase.mp hxB).1, (mem_filter.mp hB).2 (erase_subset _ _ hxB)⟩
            have hbi_eq : Su.biUnion (fun B => B.erase u) = (D₁.erase u).filter fun x => ∃ B ∈ K₁, u ∈ B ∧ x ∈ B := by
              ext x; constructor
              · intro hx; obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
                exact mem_filter.mpr ⟨hsub_u hx, B, (mem_filter.mp (mem_filter.mp hB).1).1,
                  (mem_filter.mp (mem_filter.mp hB).1).2, (mem_erase.mp hxB).2⟩
              · intro hx; obtain ⟨hxD, B, hBK, huB, hxB⟩ := mem_filter.mp hx
                have h2 : 2 ≤ (B ∩ D₁).card := by
                  have hsub2 : ({u, x} : Finset (Fin 22)) ⊆ B ∩ D₁ :=
                    insert_subset (mem_inter.mpr ⟨huB, huD₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxB, (mem_erase.mp hxD).2⟩))
                  exact (card_pair (mem_erase.mp hxD).1.symm) ▸ card_le_card hsub2
                exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨hBK, huB⟩, hclosed_D₁ B hBK h2⟩,
                  mem_erase.mpr ⟨(mem_erase.mp hxD).1, hxB⟩⟩
            have hsum_even : (Su.biUnion fun B => B.erase u).card = 2 * Su.card := by
              rw [card_biUnion hpw]
              calc ∑ B ∈ Su, (B.erase u).card = ∑ _B ∈ Su, 2 := sum_congr rfl fun B hB =>
                    by rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hB).1).2, hK₁_unif B (mem_filter.mp (mem_filter.mp hB).1).1]
                _ = 2 * Su.card := by rw [sum_const, smul_eq_mul, mul_comm]
            have hge5 := deg10_paired_in_subset hK₁_unif hK₁_lin (mem_filter.mp huD₁).2 (notMem_erase u D₁)
            rw [card_erase_of_mem huD₁, hD₁_7, ← hbi_eq] at hge5
            have hle6 := card_le_card hsub_u; rw [card_erase_of_mem huD₁, hD₁_7] at hle6
            have h6 : (Su.biUnion fun B => B.erase u).card = 6 := by omega
            have heq_all : Su.biUnion (fun B => B.erase u) = D₁.erase u :=
              eq_of_subset_of_card_le hsub_u (by rw [card_erase_of_mem huD₁, hD₁_7, h6])
            have hv_in : v ∈ Su.biUnion (fun B => B.erase u) := by rw [heq_all]; exact mem_erase.mpr ⟨huv.symm, hvD₁⟩
            obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv_in
            exact ⟨B, (mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp hB).2,
              (mem_filter.mp (mem_filter.mp hB).1).2, (mem_erase.mp hvB).2⟩
          have hmem_K₂_of_D₂ : ∀ B ∈ K₁, ∀ v ∈ D₂, v ∈ B → B ∈ K₂ := by
            intro B hBK₁ v hvD₂ hvB
            by_contra hnot
            have hBM₂ : B ∈ M₂ := by
              by_contra hnotM; exact hnot (mem_sdiff.mpr ⟨hBK₁, hnotM⟩)
            have h10_2 : (K₂.filter fun E => v ∈ E).card = 10 := (mem_filter.mp hvD₂).2
            have hEin : B ∈ K₁.filter (fun E => v ∈ E) := mem_filter.mpr ⟨hBK₁, hvB⟩
            have hsub' : K₂.filter (fun E => v ∈ E) ⊆ (K₁.filter fun E => v ∈ E).erase B := fun E hE =>
              mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hE).1).2 (h ▸ hBM₂),
                mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hE).1, (mem_filter.mp hE).2⟩⟩
            have hle := card_le_card hsub'; rw [card_erase_of_mem hEin] at hle
            have h10_1 := hdeg10_1 v; omega
          have hpairD₂ : ∀ u ∈ D₂, ∀ v ∈ D₂, u ≠ v → ∃ B ∈ K₂, u ∈ B ∧ v ∈ B := by
            intro u hu v hv huv
            obtain ⟨B, hBK₁, _, huB, hvB⟩ := hpairD₁ u (erase_subset _ _ (hD₂_sub hu)) v (erase_subset _ _ (hD₂_sub hv)) huv
            exact ⟨B, hmem_K₂_of_D₂ B hBK₁ u hu huB, huB, hvB⟩
          have hA₁_ex : ∃ A₁ ∈ K₂, A₁ ⊆ D₂ := by
            obtain ⟨w2, hw2D₂⟩ := card_pos.mp (by omega : 0 < D₂.card)
            have hw2D₁ : w2 ∈ D₁ := erase_subset _ _ (hD₂_sub hw2D₂)
            have h12 : w1 ≠ w2 := (mem_erase.mp (hD₂_sub hw2D₂)).1.symm
            obtain ⟨Bw1, hBw1K, hBw1D, hw1Bw1, hw2Bw1⟩ := hpairD₁ w1 hw1D₁ w2 hw2D₁ h12
            have hrem_pos : 0 < (D₂ \ Bw1).card := by
              have hle : (D₂ ∩ Bw1).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [hK₁_unif Bw1 hBw1K])
              have hsd := card_sdiff_add_card_inter D₂ Bw1; omega
            obtain ⟨w3, hw3⟩ := card_pos.mp hrem_pos
            have hw3D₂ := (mem_sdiff.mp hw3).1; have hw3nB := (mem_sdiff.mp hw3).2
            have hw3D₁ : w3 ∈ D₁ := erase_subset _ _ (hD₂_sub hw3D₂)
            have h23 : w2 ≠ w3 := fun h => hw3nB (h ▸ hw2Bw1)
            obtain ⟨A₁, hA₁K₁, hA₁D₁, hw2A₁, hw3A₁⟩ := hpairD₁ w2 hw2D₁ w3 hw3D₁ h23
            have hw1nA₁ : w1 ∉ A₁ := fun hw1A₁ => by
              have hne : A₁ ≠ Bw1 := fun h => hw3nB (h ▸ hw3A₁)
              have hsub : ({w1, w2} : Finset (Fin 22)) ⊆ A₁ ∩ Bw1 :=
                insert_subset (mem_inter.mpr ⟨hw1A₁, hw1Bw1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2A₁, hw2Bw1⟩))
              have hle := (card_le_card hsub).trans (hK₁_lin A₁ hA₁K₁ Bw1 hBw1K hne)
              rw [card_pair h12] at hle; omega
            refine ⟨A₁, hmem_K₂_of_D₂ A₁ hA₁K₁ w2 hw2D₂ hw2A₁, fun x hx => ?_⟩
            rw [hD₂_eq]; exact mem_erase.mpr ⟨fun h => hw1nA₁ (h ▸ hx), hA₁D₁ hx⟩
          exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 20) hM₂.1
            (close_k2_61_of_fano (fun A hA => hK₁_unif A (sdiff_subset hA))
              (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB))
              h61 rfl hD₂_6 hpairD₂ hA₁_ex)
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 22) (k := 21) hM₁.1 hK₁_col21

end E19N22K71

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro K unif linear _ h71
  exact E19N22K71.close_n22_k71 K unif linear h71
