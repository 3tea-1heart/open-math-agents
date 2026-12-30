import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (A1H2.H2 Wave 6):
Applies our Wave 6 Unified `n`-Colorable `S3*` (subsuming all `K_r`-packings) +
Bidirectional Bondy-Boppana-Siegel Kernel-Perfect Orientation + Subcubic 4-List `E*` Engine,
and unconditionally proves Conway/De Bruijn-Erdos strict clique cap (`α(H) ≤ n - 1`),
matching lower bound (`|S0| ≤ 2 * ν(H) + n - 1`, `3 ≤ ν(H)`), and color-criticality on any
non-`n`-colorable subcore `S0 ⊆ L_3`:
- `H1` (proved in `.H1`): `S3*` is `n`-colorable and `E*` is closed by Bidirectional Kernel-Perfect + Subcubic 4-List.
- `H2`: Inclusion-minimal color-critical non-`n`-colorable `n`-core `S0 ⊆ L_3` with `α(H) ≤ n - 1` and `|S0| ≤ 2 * ν(H) + n - 1`.
- `H3`: `S3*` is `n`-colorable and nonempty High-Slack `E*` fails Bidirectional Kernel-Perfect + Subcubic 4-List. -/

open Finset
open scoped Classical


namespace E19ConwayDBE

open Finset
open scoped Classical
/-- **Disjoint-Matching `n`-Coloring Theorem (`color_linear_ncore_of_disj_matching`)**:
For ANY family `S` with `n ≤ S.card` and a vertex-disjoint matching `M ⊆ S ×ˢ S` of disjoint block pairs
(`∀ p ∈ M, Disjoint p.1 p.2`) of size `S.card - n ≤ M.card`, `S` is unconditionally `n`-colorable! -/
private theorem color_linear_ncore_of_disj_matching {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Finset (Fin n))) (hSn : n ≤ S.card)
    (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (hM_sub : M ⊆ S ×ˢ S)
    (hM_disj : ∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2)
    (hM_vdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hM_card : S.card - n ≤ M.card) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let k := M.card
  let eM := M.equivFin
  let u (i : Fin k) : Finset (Fin n) := (eM.symm i).1.1
  let v (i : Fin k) : Finset (Fin n) := (eM.symm i).1.2
  have huS : ∀ i : Fin k, u i ∈ S := fun i => (Finset.mem_product.mp (hM_sub (eM.symm i).2)).1
  have hvS : ∀ i : Fin k, v i ∈ S := fun i => (Finset.mem_product.mp (hM_sub (eM.symm i).2)).2
  have hu_inj : Function.Injective u := fun i j heq => by
    by_contra hne
    have hpq : (eM.symm i).1 ≠ (eM.symm j).1 := fun h => hne (eM.symm.injective (Subtype.ext h))
    exact (hM_vdisj _ (eM.symm i).2 _ (eM.symm j).2 hpq).1 heq
  have hv_inj : Function.Injective v := fun i j heq => by
    by_contra hne
    have hpq : (eM.symm i).1 ≠ (eM.symm j).1 := fun h => hne (eM.symm.injective (Subtype.ext h))
    exact (hM_vdisj _ (eM.symm i).2 _ (eM.symm j).2 hpq).2.2.2 heq
  have huv_disj : Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
    refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    by_cases hij : i = j
    · subst hij; exact (hM_disj _ (eM.symm i).2).1 heq.symm
    · have hpq : (eM.symm i).1 ≠ (eM.symm j).1 := fun h => hij (eM.symm.injective (Subtype.ext h))
      exact (hM_vdisj _ (eM.symm i).2 _ (eM.symm j).2 hpq).2.1 heq.symm
  let matched := Finset.univ.image u ∪ Finset.univ.image v
  have hmatched_sub : matched ⊆ S := Finset.union_subset
    (fun a ha => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact huS i)
    (fun a ha => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hvS i)
  have hmatched_card : matched.card = 2 * k := by
    rw [Finset.card_union_of_disjoint huv_disj, Finset.card_image_of_injective _ hu_inj,
        Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]; omega
  -- If k > n, we only need k' = S.card - n pairs (note 2*k <= S.card and S.card - n <= k imply k <= n when k = S.card - n!)
  -- Even better: take k' := min k n! Wait: if k > n, we take a subset of M of size S.card - n?
  -- Notice S.card - n <= k and 2 * k <= S.card => S.card - 2 * k >= 0 => if k <= n, k + (S.card - 2*k) = S.card - k <= n!
  -- What if k > n? Then 2 * k <= S.card and S.card - n <= k, wait: S.card >= 2 * k > 2 * n, so we can't have k > n with only 2-cliques!
  -- Wait: if k >= S.card - n AND 2 * k <= S.card, then S.card - n <= k <= S.card / 2 => S.card <= 2 * n => k <= n?
  -- CHECK: S.card - n <= k <= S.card / 2 => 2 * S.card - 2 * n <= S.card => S.card <= 2 * n => k <= S.card / 2 <= n!
  -- OH!! YES!! k <= n IS AUTOMATICALLY IMPLIED BY 2 * k <= S.card AND S.card - n <= k!
  have h2k_le_S : 2 * k ≤ S.card := hmatched_card ▸ Finset.card_le_card hmatched_sub
  have hkn : k ≤ n := by omega
  let rem := S \ matched
  have hrem_card : rem.card = S.card - 2 * k := by
    have := Finset.card_sdiff_add_card_eq_card hmatched_sub; dsimp only [rem] at *; omega
  let erem := rem.equivFin
  let c (a : Finset (Fin n)) : Fin n :=
    if h1 : ∃ i : Fin k, a = u i then ⟨h1.choose.val, lt_of_lt_of_le h1.choose.isLt hkn⟩
    else if h2 : ∃ i : Fin k, a = v i then ⟨h2.choose.val, lt_of_lt_of_le h2.choose.isLt hkn⟩
    else if h3 : a ∈ rem then ⟨k + (erem ⟨a, h3⟩).val, by have := (erem ⟨a, h3⟩).isLt; omega⟩
    else ⟨0, by omega⟩
  refine ⟨c, fun a ha b hb hab hmeet heq => ?_⟩
  have hrem_mem : ∀ x ∈ S, (¬ ∃ i : Fin k, x = u i) → (¬ ∃ i : Fin k, x = v i) → x ∈ rem :=
    fun x hx hu' hv' => Finset.mem_sdiff.mpr ⟨hx, fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hu' ⟨i, hi.symm⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hv' ⟨i, hi.symm⟩⟩
  dsimp only [c] at heq
  by_cases ha1 : ∃ i : Fin k, a = u i <;> by_cases hb1 : ∃ i : Fin k, b = u i
  · rw [dif_pos ha1, dif_pos hb1] at heq
    have hi : ha1.choose = hb1.choose := Fin.ext (Fin.mk.inj heq)
    exact hab (ha1.choose_spec.trans (hi ▸ hb1.choose_spec.symm))
  · rw [dif_pos ha1, dif_neg hb1] at heq
    by_cases hb2 : ∃ i : Fin k, b = v i
    · rw [dif_pos hb2] at heq
      have hi : ha1.choose = hb2.choose := Fin.ext (Fin.mk.inj heq)
      have hda : Disjoint a b := ha1.choose_spec ▸ hb2.choose_spec ▸ hi ▸ (hM_disj _ (eM.symm ha1.choose).2).2
      exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hda)
    · rw [dif_neg hb2, dif_pos (hrem_mem b hb hb1 hb2)] at heq
      have h1 := Fin.mk.inj heq; have h2 := ha1.choose.isLt; omega
  · rw [dif_neg ha1, dif_pos hb1] at heq
    by_cases ha2 : ∃ i : Fin k, a = v i
    · rw [dif_pos ha2] at heq
      have hi : ha2.choose = hb1.choose := Fin.ext (Fin.mk.inj heq)
      have hda : Disjoint a b := ha2.choose_spec ▸ hb1.choose_spec ▸ hi ▸ (hM_disj _ (eM.symm ha2.choose).2).2.symm
      exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hda)
    · rw [dif_neg ha2, dif_pos (hrem_mem a ha ha1 ha2)] at heq
      have h1 := Fin.mk.inj heq; have h2 := hb1.choose.isLt; omega
  · rw [dif_neg ha1, dif_neg hb1] at heq
    by_cases ha2 : ∃ i : Fin k, a = v i <;> by_cases hb2 : ∃ i : Fin k, b = v i
    · rw [dif_pos ha2, dif_pos hb2] at heq
      have hi : ha2.choose = hb2.choose := Fin.ext (Fin.mk.inj heq)
      exact hab (ha2.choose_spec.trans (hi ▸ hb2.choose_spec.symm))
    · rw [dif_pos ha2, dif_neg hb2, dif_pos (hrem_mem b hb hb1 hb2)] at heq
      have h1 := Fin.mk.inj heq; have h2 := ha2.choose.isLt; omega
    · rw [dif_neg ha2, dif_pos (hrem_mem a ha ha1 ha2), dif_pos hb2] at heq
      have h1 := Fin.mk.inj heq; have h2 := hb2.choose.isLt; omega
    · rw [dif_neg ha2, dif_pos (hrem_mem a ha ha1 ha2), dif_neg hb2, dif_pos (hrem_mem b hb hb1 hb2)] at heq
      have hval : (erem ⟨a, hrem_mem a ha ha1 ha2⟩).val = (erem ⟨b, hrem_mem b hb hb1 hb2⟩).val := by
        have := Fin.mk.inj heq; omega
      exact hab (congrArg Subtype.val (erem.injective (Fin.ext hval)))

/-- **Local-Degree Sum-of-Squares `ℚ`-Rank Theorem (`exists_disj_matching_local_deg`)**:
For ANY linear family `S` of `≥ 2`-blocks on `Fin n` with `n + 1 ≤ S.card` and
`∀ a ∈ S, S.card - a.card ≤ deg_S(a)` (equivalently `deg_H(a) ≤ |a| - 1`, requiring ZERO `k ≤ |a|` and ZERO `k ≤ n`!),
the disjointness graph `H` on `S` unconditionally contains a matching `M ⊆ S ×ˢ S` of size `S.card - n`! -/
private theorem exists_disj_matching_local_deg {n : ℕ}
    (S : Finset (Finset (Fin n)))
    (hSn : n + 1 ≤ S.card)
    (hsize : ∀ a ∈ S, 2 ≤ a.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hlocal : ∀ a ∈ S, S.card - a.card ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    ∃ M : Finset (Finset (Fin n) × Finset (Fin n)),
      M ⊆ S ×ˢ S ∧
      (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      S.card - n ≤ M.card := by
  classical
  let k := S.card - n
  let NH (a : Finset (Fin n)) : Finset (Finset (Fin n)) := (S.erase a).filter (fun b => Disjoint a b)
  have hNH_le : ∀ a ∈ S, (NH a).card ≤ a.card - 1 := by
    intro a haS
    have hdisj : Disjoint ((S.erase a).filter fun b => (a ∩ b).Nonempty) (NH a) :=
      Finset.disjoint_filter.mpr fun _ _ hne hd => hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
    have hunion : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ∪ NH a ⊆ S.erase a :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h1 := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion)
    have h2 := Finset.card_erase_of_mem haS
    have h3 := hlocal a haS
    have h4 := hsize a haS
    omega
  let f : (↥S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x v => ∑ a : ↥S, if v ∈ a.1 then x a else 0
      map_add' := fun x y => by
        ext v; dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h]
      map_smul' := fun r x => by
        ext v; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h] }
  have hker_props : ∀ x : ↥S → ℚ, f x = 0 →
      (∀ a : ↥S, (NH a.1).card < a.1.card - 1 → x a = 0) ∧
      (∀ a b : ↥S, a ≠ b → Disjoint a.1 b.1 → x a = x b) := by
    intro x hx
    have hsq0 : (2 : ℚ) * ∑ v : Fin n, (f x v) ^ 2 = 0 := by simp [hx]
    have hgram : ∑ v : Fin n, (f x v) ^ 2 =
        ∑ a : ↥S, ∑ b : ↥S, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) := by
      have h1 : ∀ v : Fin n, (f x v) ^ 2 =
          ∑ a : ↥S, ∑ b : ↥S, if v ∈ a.1 ∩ b.1 then x a * x b else 0 := by
        intro v
        rw [sq, show f x v = ∑ a : ↥S, if v ∈ a.1 then x a else 0 from rfl, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : v ∈ a.1 <;> by_cases hb : v ∈ b.1 <;> simp [ha, hb]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : Finset.univ.filter (fun v => v ∈ a.1 ∩ b.1) = a.1 ∩ b.1 := by ext v; simp
      rw [this]
    let disjInd (a b : ↥S) : ℚ := if a ≠ b ∧ Disjoint a.1 b.1 then 1 else 0
    have hgram2 : ∑ a : ↥S, ∑ b : ↥S, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) =
        (∑ a : ↥S, x a) ^ 2 + ∑ a : ↥S, ((a.1.card : ℚ) - 1) * (x a) ^ 2 -
        ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a * x b) := by
      have hsq : (∑ a : ↥S, x a) ^ 2 = ∑ a : ↥S, ∑ b : ↥S, x a * x b := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hdiag : ((a.1 ∩ a.1).card : ℚ) * (x a * x a) =
          x a * x a + ((a.1.card : ℚ) - 1) * (x a) ^ 2 - disjInd a a * (x a * x a) := by
        rw [Finset.inter_self]; simp [disjInd, sq]; ring
      have hoff : ∑ b ∈ Finset.univ.erase a, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) =
          ∑ b ∈ Finset.univ.erase a, x a * x b -
          ∑ b ∈ Finset.univ.erase a, disjInd a b * (x a * x b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne_sub : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hne : a.1 ≠ b.1 := fun h => hne_sub (Subtype.ext h)
        by_cases hd : Disjoint a.1 b.1
        · rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp [disjInd, hne_sub, hd]
        · have hpos : 1 ≤ (a.1 ∩ b.1).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
          have hle1 := hlin a.1 a.2 b.1 b.2 hne
          have h1 : (a.1 ∩ b.1).card = 1 := by omega
          rw [h1]; simp [disjInd, hne_sub, hd]
      linarith
    have hdeg_sum : ∀ a : ↥S, ∑ b : ↥S, disjInd a b = ((NH a.1).card : ℚ) := by
      intro a
      trans ((Finset.univ.filter fun b : ↥S => a ≠ b ∧ Disjoint a.1 b.1).card : ℚ)
      · simp [disjInd]
      · congr 1
        refine Finset.card_bij (fun (b : ↥S) _ => b.1) ?_ ?_ ?_
        · intro b hb
          obtain ⟨_, hne, hd⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), b.2⟩, hd⟩
        · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
        · intro c hc
          obtain ⟨hcer, hd⟩ := Finset.mem_filter.mp hc
          obtain ⟨hca, hcS⟩ := Finset.mem_erase.mp hcer
          exact ⟨⟨c, hcS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hca (congrArg Subtype.val h.symm), hd⟩, rfl⟩
    have hsym_sq : ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a - x b) ^ 2 =
        2 * ∑ a : ↥S, ((NH a.1).card : ℚ) * (x a) ^ 2 -
        2 * ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a * x b) := by
      have hexp : ∀ a b : ↥S, disjInd a b * (x a - x b) ^ 2 =
          disjInd a b * (x a) ^ 2 + disjInd a b * (x b) ^ 2 - 2 * (disjInd a b * (x a * x b)) := by
        intro a b; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a) ^ 2 =
          ∑ a : ↥S, ((NH a.1).card : ℚ) * (x a) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hdeg_sum a]
      have h2 : ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x b) ^ 2 =
          ∑ b : ↥S, ((NH b.1).card : ℚ) * (x b) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hsym : ∀ a : ↥S, disjInd a b = disjInd b a := fun a => by
          dsimp only [disjInd]
          by_cases h : a ≠ b ∧ Disjoint a.1 b.1
          · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
          · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
        simp_rw [hsym]
        rw [← Finset.sum_mul, hdeg_sum b]
      rw [h1, h2]; ring
    have ha_cast : ∀ a : ↥S, ((a.1.card - 1 : ℕ) : ℚ) = (a.1.card : ℚ) - 1 := fun a => by
      have h2 := hsize a.1 a.2
      have h1 : (a.1.card - 1) + 1 = a.1.card := by omega
      have hq : ((a.1.card - 1 : ℕ) : ℚ) + 1 = (a.1.card : ℚ) := by exact_mod_cast h1
      linarith
    have hsos : (2 : ℚ) * ∑ v : Fin n, (f x v) ^ 2 =
        2 * (∑ a : ↥S, x a) ^ 2 +
        2 * ∑ a : ↥S, (((a.1.card - 1 : ℕ) : ℚ) - ((NH a.1).card : ℚ)) * (x a) ^ 2 +
        ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a - x b) ^ 2 := by
      rw [hgram, hgram2, hsym_sq]
      have hcomb : ∑ a : ↥S, (((a.1.card - 1 : ℕ) : ℚ) - ((NH a.1).card : ℚ)) * (x a) ^ 2 +
          ∑ a : ↥S, ((NH a.1).card : ℚ) * (x a) ^ 2 =
          ∑ a : ↥S, ((a.1.card : ℚ) - 1) * (x a) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [ha_cast a]; ring
      linarith
    rw [hsos] at hsq0
    have hnn1 : 0 ≤ 2 * (∑ a : ↥S, x a) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hnn2 : 0 ≤ 2 * ∑ a : ↥S, (((a.1.card - 1 : ℕ) : ℚ) - ((NH a.1).card : ℚ)) * (x a) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (by have : ((NH a.1).card : ℚ) ≤ ((a.1.card - 1 : ℕ) : ℚ) := (by exact_mod_cast hNH_le a.1 a.2); linarith) (sq_nonneg _))
    have hnn3 : 0 ≤ ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a - x b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (by dsimp only [disjInd]; split_ifs <;> norm_num) (sq_nonneg _)
    have hzero2 : ∑ a : ↥S, (((a.1.card - 1 : ℕ) : ℚ) - ((NH a.1).card : ℚ)) * (x a) ^ 2 = 0 := by linarith
    have hzero3 : ∑ a : ↥S, ∑ b : ↥S, disjInd a b * (x a - x b) ^ 2 = 0 := by linarith
    refine ⟨?_, ?_⟩
    · intro a hlt
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        mul_nonneg (by have : ((NH c.1).card : ℚ) ≤ ((c.1.card - 1 : ℕ) : ℚ) := (by exact_mod_cast hNH_le c.1 c.2); linarith) (sq_nonneg _))).mp
        hzero2 a (Finset.mem_univ a)
      have hpos : (0 : ℚ) < ((a.1.card - 1 : ℕ) : ℚ) - ((NH a.1).card : ℚ) := by
        have : ((NH a.1).card : ℚ) < ((a.1.card - 1 : ℕ) : ℚ) := (by exact_mod_cast hlt)
        linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ha0).resolve_left (ne_of_gt hpos))
    · intro a b hne hd
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        Finset.sum_nonneg fun d _ => mul_nonneg (by dsimp only [disjInd]; split_ifs <;> norm_num) (sq_nonneg _))).mp
        hzero3 a (Finset.mem_univ a)
      have hab0 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
        mul_nonneg (by dsimp only [disjInd]; split_ifs <;> norm_num) (sq_nonneg _))).mp
        ha0 b (Finset.mem_univ b)
      have hind : disjInd a b = 1 := if_pos ⟨hne, hd⟩
      rw [hind, one_mul] at hab0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  have hmatch_ex : ∀ m : ℕ, m ≤ k →
      ∃ (u v : Fin m → ↥S),
        (∀ i : Fin m, u i ≠ v i ∧ Disjoint (u i).1 (v i).1) ∧
        (∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hmk
      obtain ⟨u, v, hpair, hdisj⟩ := ih (by omega)
      let used : Finset ↥S := Finset.univ.image u ∪ Finset.univ.image v
      have hnew_ex : ∃ a b : ↥S, a ∉ used ∧ b ∉ used ∧ a ≠ b ∧ Disjoint a.1 b.1 := by
        by_contra hno
        push Not at hno
        let g : (↥S → ℚ) →ₗ[ℚ] (Fin n → ℚ) × (Fin m → ℚ) :=
          { toFun := fun x => (f x, fun i => x (u i))
            map_add' := fun x y => by ext <;> simp [map_add]
            map_smul' := fun r x => by ext <;> simp [map_smul] }
        have hinj : Function.Injective g := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          have hfx : f x = 0 := congrArg Prod.fst hx
          have hxu : ∀ i : Fin m, x (u i) = 0 := fun i => congrFun (congrArg Prod.snd hx) i
          obtain ⟨hlt0, heq_edge⟩ := hker_props x hfx
          have hxv : ∀ i : Fin m, x (v i) = 0 := fun i =>
            (heq_edge (u i) (v i) (hpair i).1 (hpair i).2).symm.trans (hxu i)
          have hx_used : ∀ w ∈ used, x w = 0 := fun w hw => by
            rcases Finset.mem_union.mp hw with hu' | hv'
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'; exact hxu i
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'; exact hxv i
          ext w
          by_cases hw_u : w ∈ used
          · exact hx_used w hw_u
          · by_cases hw_lt : (NH w.1).card < w.1.card - 1
            · exact hlt0 w hw_lt
            · have hw2 := hsize w.1 w.2
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (NH w.1).card)
              obtain ⟨hzer, hdwz⟩ := Finset.mem_filter.mp hz
              obtain ⟨hzw, hzS⟩ := Finset.mem_erase.mp hzer
              have hz_used : (⟨z, hzS⟩ : ↥S) ∈ used := by
                by_contra hz_not
                exact hno w ⟨z, hzS⟩ hw_u hz_not (fun h => hzw (congrArg Subtype.val h.symm)) hdwz
              exact (heq_edge w ⟨z, hzS⟩ (fun h => hzw (congrArg Subtype.val h.symm)) hdwz).trans (hx_used _ hz_used)
        have hrank := LinearMap.finrank_le_finrank_of_injective hinj
        have hdom : Module.finrank ℚ (↥S → ℚ) = S.card := by simp [Fintype.card_coe]
        have hcod : Module.finrank ℚ ((Fin n → ℚ) × (Fin m → ℚ)) = n + m := by simp [Module.finrank_prod]
        rw [hdom, hcod] at hrank; omega
      obtain ⟨a, b, ha_not, hb_not, hab, hdab⟩ := hnew_ex
      let u' (i : Fin (m + 1)) : ↥S := Fin.lastCases a u i
      let v' (i : Fin (m + 1)) : ↥S := Fin.lastCases b v i
      refine ⟨u', v', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [u', v', Fin.lastCases_last]; exact ⟨hab, hdab⟩
        · simp only [u', v', Fin.lastCases_castSucc]; exact hpair j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
        · exact (hij rfl).elim
        · simp only [u', v', Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ⟨fun h => ha_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)),
                 fun h => ha_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)),
                 fun h => hb_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)),
                 fun h => hb_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩))⟩
        · simp only [u', v', Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ⟨fun h => ha_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)),
                 fun h => hb_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)),
                 fun h => ha_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)),
                 fun h => hb_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩))⟩
        · simp only [u', v', Fin.lastCases_castSucc]
          exact hdisj i' j' (fun h => hij (congrArg Fin.castSucc h))
  obtain ⟨u, v, hpair, hdisj⟩ := hmatch_ex k le_rfl
  let M : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ.image (fun i : Fin k => ((u i).1, (v i).1))
  have hinj : Function.Injective (fun i : Fin k => ((u i).1, (v i).1)) := fun i j heq => by
    by_contra hne
    exact (hdisj i j hne).1 (Subtype.ext (congrArg Prod.fst heq))
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(u i).2, (v i).2⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨fun h => (hpair i).1 (Subtype.ext h), (hpair i).2⟩
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h => hpq (h ▸ rfl)
    have hd := hdisj i j hij
    exact ⟨fun h => hd.1 (Subtype.ext h), fun h => hd.2.1 (Subtype.ext h),
           fun h => hd.2.2.1 (Subtype.ext h), fun h => hd.2.2.2 (Subtype.ext h)⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]



/-- Fisher / De Bruijn-Erdos upper bound (`|I| ≤ n`) for any pairwise-intersecting linear family
of `≥ 2`-blocks on `Fin n` (via positive definiteness of the incidence Gram matrix over `ℚ`). -/
private theorem pairwise_inter_card_le_n {n : ℕ} (I : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ I, 2 ≤ a.card)
    (hlin : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).card ≤ 1)
    (hinter : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) :
    I.card ≤ n := by
  classical
  let f : (↥I → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x v => ∑ a : ↥I, if v ∈ a.1 then x a else 0
      map_add' := fun x y => by
        ext v; dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h]
      map_smul' := fun r x => by
        ext v; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : v ∈ a.1 <;> simp [h] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hfx : f x = 0 := LinearMap.mem_ker.mp hx
    have hsq0 : ∑ v : Fin n, (f x v) ^ 2 = 0 := by simp [hfx]
    have hgram : ∑ v : Fin n, (f x v) ^ 2 =
        (∑ a : ↥I, x a) ^ 2 + ∑ a : ↥I, ((a.1.card : ℚ) - 1) * (x a) ^ 2 := by
      have h1 : ∑ v : Fin n, (f x v) ^ 2 =
          ∑ a : ↥I, ∑ b : ↥I, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) := by
        have hv : ∀ v : Fin n, (f x v) ^ 2 =
            ∑ a : ↥I, ∑ b : ↥I, if v ∈ a.1 ∩ b.1 then x a * x b else 0 := by
          intro v; rw [sq, show f x v = ∑ a : ↥I, if v ∈ a.1 then x a else 0 from rfl, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases ha : v ∈ a.1 <;> by_cases hb : v ∈ b.1 <;> simp [ha, hb]
        simp_rw [hv]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; have : Finset.univ.filter (fun v => v ∈ a.1 ∩ b.1) = a.1 ∩ b.1 := by ext v; simp
        rw [this]
      rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hdiag : ((a.1 ∩ a.1).card : ℚ) * (x a * x a) = x a * x a + ((a.1.card : ℚ) - 1) * (x a) ^ 2 := by
        rw [Finset.inter_self]; ring
      have hoff : ∑ b ∈ Finset.univ.erase a, ((a.1 ∩ b.1).card : ℚ) * (x a * x b) =
          ∑ b ∈ Finset.univ.erase a, x a * x b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h.symm)
        have hpos : 1 ≤ (a.1 ∩ b.1).card := Finset.card_pos.mpr (hinter a.1 a.2 b.1 b.2 hne)
        have hle1 : (a.1 ∩ b.1).card ≤ 1 := hlin a.1 a.2 b.1 b.2 hne
        have h1' : (a.1 ∩ b.1).card = 1 := by omega
        rw [h1']; simp
      linarith
    rw [hgram] at hsq0
    have hnonneg : ∀ a : ↥I, (0 : ℚ) ≤ ((a.1.card : ℚ) - 1) * (x a) ^ 2 := fun a => by
      have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ a : ↥I, ((a.1.card : ℚ) - 1) * (x a) ^ 2 := Finset.sum_nonneg fun a _ => hnonneg a
    have hsum0 : ∑ a : ↥I, ((a.1.card : ℚ) - 1) * (x a) ^ 2 = 0 := by nlinarith [sq_nonneg (∑ a : ↥I, x a)]
    ext a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnonneg b).mp hsum0 a (Finset.mem_univ a)
    have h2 : (2 : ℚ) ≤ (a.1.card : ℚ) := by exact_mod_cast hsize a.1 a.2
    have hpos : (0 : ℚ) < (a.1.card : ℚ) - 1 := by linarith
    have hx2 : (x a) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hx2
  have hfr := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] using hfr

/-- **Conway / De Bruijn-Erdos Strict Clique Cap (`conway_dbe_strict_clique_cap`)**:
If `I ⊆ L` is a pairwise-intersecting linear family of `≥ 3`-blocks on `Fin n` (`2 ≤ n`) and
there exists ANY external block `b ∈ L \ I` with `2 ≤ b.card`, then **`I.card ≤ n - 1`**!
(Because `|I| = n` forces `∀ v, 2 ≤ t v`, Conway's reciprocal sum `∑_{v ∉ a} 1/(n - t v) = n = ∑_{v ∉ a} 1/(n - |a|)`
forces `t v = |a|` for every `v ∉ a`, so `I` covers every pair of `Fin n`, contradicting linearity with `b`!) -/
private theorem conway_dbe_strict_clique_cap {n : ℕ} (hn : 2 ≤ n)
    (L I : Finset (Finset (Fin n))) (hIL : I ⊆ L)
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hsizeI : ∀ a ∈ I, 3 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hinter : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty)
    (hext : ∃ b ∈ L, b ∉ I) :
    I.card ≤ n - 1 := by
  classical
  have hle_n : I.card ≤ n := pairwise_inter_card_le_n I
    (fun a ha => by have := hsizeI a ha; omega)
    (fun a ha b hb => hlin a (hIL ha) b (hIL hb)) hinter
  by_contra hgt
  have hI_eq : I.card = n := by omega
  let t (v : Fin n) : ℕ := (I.filter fun a => v ∈ a).card
  -- Step 1: ∀ v : Fin n, 2 ≤ t v (otherwise deleting v embeds I into Fin (n - 1) with PD Gram matrix!)
  have ht_ge2 : ∀ v : Fin n, 2 ≤ t v := by
    intro v
    by_contra hlt2
    have htv1 : t v ≤ 1 := by omega
    let f' : (↥I → ℚ) →ₗ[ℚ] ({w : Fin n // w ≠ v} → ℚ) :=
      { toFun := fun x w => ∑ a : ↥I, if w.1 ∈ a.1 then x a else 0
        map_add' := fun x y => by
          ext w; dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by by_cases h : w.1 ∈ a.1 <;> simp [h]
        map_smul' := fun r x => by
          ext w; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by by_cases h : w.1 ∈ a.1 <;> simp [h] }
    have hinj : Function.Injective f' := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hfx : f' x = 0 := LinearMap.mem_ker.mp hx
      have hsq0 : ∑ w : {w : Fin n // w ≠ v}, (f' x w) ^ 2 = 0 := by simp [hfx]
      have hgram : ∑ w : {w : Fin n // w ≠ v}, (f' x w) ^ 2 =
          (∑ a : ↥I, x a) ^ 2 + ∑ a : ↥I, (((a.1.erase v).card : ℚ) - 1) * (x a) ^ 2 := by
        have h1 : ∑ w : {w : Fin n // w ≠ v}, (f' x w) ^ 2 =
            ∑ a : ↥I, ∑ b : ↥I, (((a.1.erase v) ∩ (b.1.erase v)).card : ℚ) * (x a * x b) := by
          have hw : ∀ w : {w : Fin n // w ≠ v}, (f' x w) ^ 2 =
              ∑ a : ↥I, ∑ b : ↥I, if w.1 ∈ (a.1.erase v) ∩ (b.1.erase v) then x a * x b else 0 := by
            intro w; rw [sq, show f' x w = ∑ a : ↥I, if w.1 ∈ a.1 then x a else 0 from rfl, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hwa : w.1 ∈ a.1.erase v ↔ w.1 ∈ a.1 := by simp [Finset.mem_erase, w.2]
            have hwb : w.1 ∈ b.1.erase v ↔ w.1 ∈ b.1 := by simp [Finset.mem_erase, w.2]
            by_cases ha : w.1 ∈ a.1 <;> by_cases hb : w.1 ∈ b.1 <;> simp [ha, hb, hwb]
          simp_rw [hw]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact_mod_cast Finset.card_bij (fun (w : {w : Fin n // w ≠ v}) _ => w.1)
            (fun w hw => (Finset.mem_filter.mp hw).2)
            (fun w₁ _ w₂ _ heq => Subtype.ext heq)
            (fun z hz => ⟨⟨z, (Finset.mem_erase.mp (Finset.mem_inter.mp hz).1).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
        rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : (((a.1.erase v) ∩ (a.1.erase v)).card : ℚ) * (x a * x a) =
            x a * x a + (((a.1.erase v).card : ℚ) - 1) * (x a) ^ 2 := by
          rw [Finset.inter_self]; ring
        have hoff : ∑ b ∈ Finset.univ.erase a, (((a.1.erase v) ∩ (b.1.erase v)).card : ℚ) * (x a * x b) =
            ∑ b ∈ Finset.univ.erase a, x a * x b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h.symm)
          have hv_not_both : v ∉ a.1 ∩ b.1 := fun h => by
            have hsub : ({a.1, b.1} : Finset (Finset (Fin n))) ⊆ I.filter fun c => v ∈ c := fun c hc => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_inter.mp h).1⟩
              · exact Finset.mem_filter.mpr ⟨b.2, (Finset.mem_inter.mp h).2⟩
            have h2 : 2 ≤ t v := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
            omega
          have heq_int : (a.1.erase v) ∩ (b.1.erase v) = a.1 ∩ b.1 := by
            ext z; simp only [Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, ha⟩, ⟨_, hb⟩⟩; exact ⟨ha, hb⟩
            · rintro ⟨ha, hb⟩; have hzv : z ≠ v := fun h => hv_not_both (Finset.mem_inter.mpr ⟨h ▸ ha, h ▸ hb⟩)
              exact ⟨⟨hzv, ha⟩, ⟨hzv, hb⟩⟩
          rw [heq_int]
          have hpos : 1 ≤ (a.1 ∩ b.1).card := Finset.card_pos.mpr (hinter a.1 a.2 b.1 b.2 hne)
          have hle1 : (a.1 ∩ b.1).card ≤ 1 := hlin a.1 (hIL a.2) b.1 (hIL b.2) hne
          have h1' : (a.1 ∩ b.1).card = 1 := by omega
          rw [h1']; simp
        linarith
      rw [hgram] at hsq0
      have hge2 : ∀ a : ↥I, 2 ≤ (a.1.erase v).card := fun a => by
        have h3 := hsizeI a.1 a.2
        by_cases hv : v ∈ a.1
        · rw [Finset.card_erase_of_mem hv]; omega
        · rw [Finset.erase_eq_of_notMem hv]; omega
      have hnonneg : ∀ a : ↥I, (0 : ℚ) ≤ (((a.1.erase v).card : ℚ) - 1) * (x a) ^ 2 := fun a => by
        have h2 : (2 : ℚ) ≤ ((a.1.erase v).card : ℚ) := by exact_mod_cast hge2 a
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hsum_nn : 0 ≤ ∑ a : ↥I, (((a.1.erase v).card : ℚ) - 1) * (x a) ^ 2 := Finset.sum_nonneg fun a _ => hnonneg a
      have hsum0 : ∑ a : ↥I, (((a.1.erase v).card : ℚ) - 1) * (x a) ^ 2 = 0 := by nlinarith [sq_nonneg (∑ a : ↥I, x a)]
      ext a
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnonneg b).mp hsum0 a (Finset.mem_univ a)
      have h2 : (2 : ℚ) ≤ ((a.1.erase v).card : ℚ) := by exact_mod_cast hge2 a
      have hpos : (0 : ℚ) < ((a.1.erase v).card : ℚ) - 1 := by linarith
      have hx2 : (x a) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hx2
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hfr
    have hcard_sub : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  -- Step 2: For any a ∈ I and v ∉ a, the intersection map B_v → a is injective, so t v ≤ a.card
  have hnoninc_inj : ∀ a ∈ I, ∀ v : Fin n, v ∉ a →
      ∃ φ : Finset (Fin n) → Fin n,
        (∀ c ∈ I.filter (fun c => v ∈ c), φ c ∈ a ∧ φ c ∈ c) ∧
        Set.InjOn φ (I.filter (fun c => v ∈ c) : Set (Finset (Fin n))) := by
    intro a haI v hva
    have hex : ∀ c ∈ I.filter (fun c => v ∈ c), ∃ w, w ∈ a ∧ w ∈ c := by
      intro c hc
      have hcI : c ∈ I := (Finset.mem_filter.mp hc).1
      have hvc : v ∈ c := (Finset.mem_filter.mp hc).2
      have hca : c ≠ a := fun h => hva (h ▸ hvc)
      obtain ⟨w, hw⟩ := hinter a haI c hcI hca.symm
      exact ⟨w, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩
    let φ (c : Finset (Fin n)) : Fin n := if h : c ∈ I.filter (fun c => v ∈ c) then (hex c h).choose else v
    refine ⟨φ, fun c hc => by dsimp only [φ]; rw [dif_pos hc]; exact (hex c hc).choose_spec, ?_⟩
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 : c₁ ∈ I.filter (fun c => v ∈ c) := Finset.mem_coe.mp hc₁
    have h2 : c₂ ∈ I.filter (fun c => v ∈ c) := Finset.mem_coe.mp hc₂
    have hw1 : φ c₁ ∈ a ∧ φ c₁ ∈ c₁ := by dsimp only [φ]; rw [dif_pos h1]; exact (hex c₁ h1).choose_spec
    have hw2 : φ c₂ ∈ a ∧ φ c₂ ∈ c₂ := by dsimp only [φ]; rw [dif_pos h2]; exact (hex c₂ h2).choose_spec
    by_contra hne
    have hne_wv : φ c₁ ≠ v := fun h => hva (h ▸ hw1.1)
    have hsub : ({φ c₁, v} : Finset (Fin n)) ⊆ c₁ ∩ c₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hw1.2, heq ▸ hw2.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have h2c : 2 ≤ (c₁ ∩ c₂).card := (Finset.card_pair hne_wv).symm.trans_le (Finset.card_le_card hsub)
    have := hlin c₁ (hIL (Finset.mem_filter.mp h1).1) c₂ (hIL (Finset.mem_filter.mp h2).1) hne
    omega
  have htv_le : ∀ a ∈ I, ∀ v : Fin n, v ∉ a → t v ≤ a.card := by
    intro a haI v hva
    obtain ⟨φ, hφ_mem, hφ_inj⟩ := hnoninc_inj a haI v hva
    calc t v = ((I.filter fun c => v ∈ c).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ a.card := Finset.card_le_card fun w hw => by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw; exact (hφ_mem c hc).1
  -- Step 3: ∀ a ∈ I, a.card < n and ∀ v : Fin n, t v < n
  have ha_lt_n : ∀ a ∈ I, a.card < n := by
    intro a haI
    have hle : a.card ≤ n := (Finset.card_le_univ a).trans_eq (Fintype.card_fin n)
    by_contra hge
    have ha_eq : a = Finset.univ := Finset.eq_univ_of_card a (by rw [Fintype.card_fin]; omega)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haI, hI_eq]; omega : 0 < (I.erase a).card)
    obtain ⟨hca, hcI⟩ := Finset.mem_erase.mp hc
    have h1 := hlin a (hIL haI) c (hIL hcI) hca.symm
    have h3 := hsizeI c hcI
    rw [ha_eq, Finset.univ_inter] at h1; omega
  have ht_lt_n : ∀ v : Fin n, t v < n := by
    intro v
    have hle : t v ≤ n := (Finset.card_filter_le _ _).trans_eq hI_eq
    by_contra hge
    have hall : ∀ a ∈ I, v ∈ a := fun a ha => by
      have hfeq : I.filter (fun a => v ∈ a) = I := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by dsimp only [t] at hge; omega)
      have ha' : a ∈ I.filter (fun a => v ∈ a) := hfeq.symm ▸ ha
      exact (Finset.mem_filter.mp ha').2
    have hpw : (I : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.erase v) := by
      intro a₁ h1 a₂ h2 hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwv : w ≠ v := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, v} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₂).2⟩
          · exact Finset.mem_inter.mpr ⟨hall a₁ h1, hall a₂ h2⟩
        have h2c : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwv).symm.trans_le (Finset.card_le_card hsub)
        have := hlin a₁ (hIL h1) a₂ (hIL h2) hne; omega
    have hsum : 2 * n ≤ (I.biUnion fun a => a.erase v).card := by
      rw [Finset.card_biUnion hpw]
      calc 2 * n = ∑ _a ∈ I, 2 := by simp [hI_eq, mul_comm]
        _ ≤ ∑ a ∈ I, (a.erase v).card := Finset.sum_le_sum fun a ha => by
            rw [Finset.card_erase_of_mem (hall a ha)]; have := hsizeI a ha; omega
    have hsubU : I.biUnion (fun a => a.erase v) ⊆ Finset.univ.erase v :=
      Finset.biUnion_subset.mpr fun a _ w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩
    have hcardU := Finset.card_le_card hsubU
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcardU
    omega
  -- Step 4: Conway's reciprocal sum proves ∀ a ∈ I, ∀ v ∉ a, t v = a.card!
  let P : Finset (Fin n × Finset (Fin n)) := (Finset.univ ×ˢ I).filter fun p => p.1 ∉ p.2
  have hterm_le : ∀ p ∈ P, (1 : ℚ) / ((n - t p.1 : ℕ) : ℚ) ≤ (1 : ℚ) / ((n - p.2.card : ℕ) : ℚ) := by
    intro p hp
    obtain ⟨hp_pr, hnot⟩ := Finset.mem_filter.mp hp
    have haI : p.2 ∈ I := (Finset.mem_product.mp hp_pr).2
    have h1 := htv_le p.2 haI p.1 hnot
    have h2 := ha_lt_n p.2 haI
    have hpos : (0 : ℚ) < ((n - p.2.card : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - p.2.card by omega)
    have hle_q : ((n - p.2.card : ℕ) : ℚ) ≤ ((n - t p.1 : ℕ) : ℚ) := by exact_mod_cast (show n - p.2.card ≤ n - t p.1 by omega)
    exact one_div_le_one_div_of_le hpos hle_q
  have hlhs_sum : ∑ p ∈ P, (1 : ℚ) / ((n - t p.1 : ℕ) : ℚ) = (n : ℚ) := by
    have hpart : ∑ p ∈ P, (1 : ℚ) / ((n - t p.1 : ℕ) : ℚ) =
        ∑ v : Fin n, ∑ a ∈ I.filter (fun a => v ∉ a), (1 : ℚ) / ((n - t v : ℕ) : ℚ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_pr, hnot⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp_pr).2, hnot⟩⟩
      · intro p₁ _ p₂ _ heq; cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; exact Prod.ext heq.1 heq.2
      · intro s hs
        obtain ⟨_, hs2⟩ := Finset.mem_sigma.mp hs
        obtain ⟨haI, hnot⟩ := Finset.mem_filter.mp hs2
        exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, haI⟩, hnot⟩, rfl⟩
      · intro _ _; rfl
    rw [hpart]
    have hrow : ∀ v : Fin n, ∑ _a ∈ I.filter (fun a => v ∉ a), (1 : ℚ) / ((n - t v : ℕ) : ℚ) = 1 := by
      intro v
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcnt : (I.filter fun a => v ∉ a).card = n - t v := by
        have hdisj : Disjoint (I.filter fun a => v ∈ a) (I.filter fun a => v ∉ a) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hun : (I.filter fun a => v ∈ a) ∪ (I.filter fun a => v ∉ a) = I := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : v ∈ a <;> simp [h]
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, hI_eq] at hsum; dsimp only [t]; omega
      rw [hcnt]
      have hne0 : ((n - t v : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - t v ≠ 0 by have := ht_lt_n v; omega)
      field_simp [hne0]
    simp_rw [hrow]; simp
  have hrhs_sum : ∑ p ∈ P, (1 : ℚ) / ((n - p.2.card : ℕ) : ℚ) = (n : ℚ) := by
    have hpart : ∑ p ∈ P, (1 : ℚ) / ((n - p.2.card : ℕ) : ℚ) =
        ∑ a ∈ I, ∑ _v ∈ Finset.univ.filter (fun v : Fin n => v ∉ a), (1 : ℚ) / ((n - a.card : ℕ) : ℚ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_pr, hnot⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hp_pr).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      · intro p₁ _ p₂ _ heq; cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; exact Prod.ext heq.2 heq.1
      · intro s hs
        obtain ⟨haI, hs2⟩ := Finset.mem_sigma.mp hs
        obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hs2
        exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, haI⟩, hnot⟩, rfl⟩
      · intro _ _; rfl
    rw [hpart]
    have hcol : ∀ a ∈ I, ∑ _v ∈ Finset.univ.filter (fun v : Fin n => v ∉ a), (1 : ℚ) / ((n - a.card : ℕ) : ℚ) = 1 := by
      intro a haI
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun v : Fin n => v ∉ a).card = n - a.card := by
        have : Finset.univ.filter (fun v : Fin n => v ∉ a) = Finset.univ \ a := by ext v; simp
        rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ a), Finset.card_univ, Fintype.card_fin]
      rw [hcnt]
      have hne0 : ((n - a.card : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - a.card ≠ 0 by have := ha_lt_n a haI; omega)
      field_simp [hne0]
    rw [Finset.sum_congr rfl hcol]; simp [hI_eq]
  have hdiff_zero : ∑ p ∈ P, ((1 : ℚ) / ((n - p.2.card : ℕ) : ℚ) - (1 : ℚ) / ((n - t p.1 : ℕ) : ℚ)) = 0 := by
    rw [Finset.sum_sub_distrib, hrhs_sum, hlhs_sum, sub_self]
  have htv_eq : ∀ a ∈ I, ∀ v : Fin n, v ∉ a → t v = a.card := by
    intro a haI v hva
    have hpP : (v, a) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ v, haI⟩, hva⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p hp => sub_nonneg.mpr (hterm_le p hp)).mp hdiff_zero (v, a) hpP
    have heq_div : (1 : ℚ) / ((n - a.card : ℕ) : ℚ) = (1 : ℚ) / ((n - t v : ℕ) : ℚ) := sub_eq_zero.mp h0
    have hne1 : ((n - a.card : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - a.card ≠ 0 by have := ha_lt_n a haI; omega)
    have hne2 : ((n - t v : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - t v ≠ 0 by have := ht_lt_n v; omega)
    have hq_eq : ((n - a.card : ℕ) : ℚ) = ((n - t v : ℕ) : ℚ) := by
      field_simp [hne1, hne2] at heq_div; linarith
    have hnat : n - a.card = n - t v := by exact_mod_cast hq_eq
    have ha' := ha_lt_n a haI; have ht' := ht_lt_n v; omega
  -- Step 5: Contradiction with external block b ∈ L \ I!
  obtain ⟨b, hbL, hb_nI⟩ := hext
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by have := hsizeL b hbL; omega : 1 < b.card)
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by have := ht_ge2 u; dsimp only [t] at this; omega : 0 < (I.filter fun a => u ∈ a).card)
  obtain ⟨haI, hua⟩ := Finset.mem_filter.mp ha_mem
  have hcov_uv : ∃ c ∈ I, u ∈ c ∧ v ∈ c := by
    by_cases hva : v ∈ a
    · exact ⟨a, haI, hua, hva⟩
    · obtain ⟨φ, hφ_mem, hφ_inj⟩ := hnoninc_inj a haI v hva
      have hcard_img : ((I.filter fun c => v ∈ c).image φ).card = a.card := by
        rw [Finset.card_image_of_injOn hφ_inj]; exact htv_eq a haI v hva
      have hsub_img : (I.filter fun c => v ∈ c).image φ ⊆ a := fun w hw => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw; exact (hφ_mem c hc).1
      have heq_img : (I.filter fun c => v ∈ c).image φ = a :=
        Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
      obtain ⟨c, hc, hφc⟩ := Finset.mem_image.mp (heq_img.symm ▸ hua)
      exact ⟨c, (Finset.mem_filter.mp hc).1, hφc ▸ (hφ_mem c hc).2, (Finset.mem_filter.mp hc).2⟩
  obtain ⟨c, hcI, huc, hvc⟩ := hcov_uv
  have hcb : c ≠ b := fun h => hb_nI (h ▸ hcI)
  have hsub2 : ({u, v} : Finset (Fin n)) ⊆ c ∩ b := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨huc, hu⟩
    · exact Finset.mem_inter.mpr ⟨hvc, hv⟩
  have h2c : 2 ≤ (c ∩ b).card := (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub2)
  have := hlin c (hIL hcI) b hbL hcb
  omega

/-- **Unconditional Matching Lower Bound (`exists_matching_from_clique_cap`)**:
Any `S ⊆ L3` with `n + 1 ≤ S.card` admits a disjoint matching `M ⊆ S ×ˢ S` with `S.card ≤ 2 * M.card + n - 1`
(by maximizing `M` and applying Conway's strict clique cap to the pairwise-intersecting uncovered set `I = S \ V(M)`). -/
private theorem exists_matching_from_clique_cap {n : ℕ} (hn : 2 ≤ n)
    (L S : Finset (Finset (Fin n))) (hSL : S ⊆ L)
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hsizeS : ∀ a ∈ S, 3 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hSn : n + 1 ≤ S.card) :
    ∃ M ⊆ S ×ˢ S,
      (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      S.card ≤ 2 * M.card + (n - 1) := by
  classical
  let isMatch (M : Finset (Finset (Fin n) × Finset (Fin n))) : Prop :=
    M ⊆ S ×ˢ S ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
  let cands := (S ×ˢ S).powerset.filter isMatch
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp, by simp⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hMsub, hMdisj, hMvdisj⟩ := (Finset.mem_filter.mp hM_mem).2
  let VM : Finset (Finset (Fin n)) := M.image Prod.fst ∪ M.image Prod.snd
  let I : Finset (Finset (Fin n)) := S \ VM
  have hI_inter : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty := by
    intro a haI b hbI hab
    by_contra hnot
    have hd : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    have haS : a ∈ S := (Finset.mem_sdiff.mp haI).1
    have hbS : b ∈ S := (Finset.mem_sdiff.mp hbI).1
    have ha_nVM : a ∉ VM := (Finset.mem_sdiff.mp haI).2
    have hb_nVM : b ∉ VM := (Finset.mem_sdiff.mp hbI).2
    have hnotM : (a, b) ∉ M := fun h => ha_nVM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩))
    let M' := insert (a, b) M
    have hM'is : isMatch M' := by
      refine ⟨Finset.insert_subset (Finset.mem_product.mpr ⟨haS, hbS⟩) hMsub, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpM
        · exact ⟨hab, hd⟩
        · exact hMdisj p hpM
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
        · exact (hpq rfl).elim
        · exact ⟨fun h => ha_nVM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩)),
                 fun h => ha_nVM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩)),
                 fun h => hb_nVM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩)),
                 fun h => hb_nVM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩))⟩
        · exact ⟨fun h => ha_nVM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hpM, h⟩)),
                 fun h => hb_nVM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hpM, h⟩)),
                 fun h => ha_nVM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpM, h⟩)),
                 fun h => hb_nVM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpM, h⟩))⟩
        · exact hMvdisj p hpM q hqM hpq
    have hle := hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'is.1, hM'is⟩)
    rw [Finset.card_insert_of_notMem hnotM] at hle; omega
  have hI_le_n : I.card ≤ n := pairwise_inter_card_le_n I
    (fun a ha => by have := hsizeS a (Finset.mem_sdiff.mp ha).1; omega)
    (fun a ha b hb => hlin a (hSL (Finset.mem_sdiff.mp ha).1) b (hSL (Finset.mem_sdiff.mp hb).1)) hI_inter
  have hext : ∃ b ∈ L, b ∉ I := by
    have hne_diff : (S \ I).Nonempty := by
      by_contra h
      have hSe : S ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h)
      have := Finset.card_le_card hSe; omega
    obtain ⟨b, hb⟩ := hne_diff
    exact ⟨b, hSL (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
  have hI_cap : I.card ≤ n - 1 := conway_dbe_strict_clique_cap hn L I
    (Finset.sdiff_subset.trans hSL) hsizeL (fun a ha => hsizeS a (Finset.mem_sdiff.mp ha).1) hlin hI_inter hext
  have hVM_le : VM.card ≤ 2 * M.card := by
    have h1 := Finset.card_union_le (M.image Prod.fst) (M.image Prod.snd)
    have h2 : (M.image Prod.fst).card ≤ M.card := Finset.card_image_le
    have h3 : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
    dsimp only [VM]; omega
  have hS_le : S.card ≤ I.card + VM.card := by
    have hsub : S ⊆ I ∪ VM := fun a ha => by
      by_cases h : a ∈ VM
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact ⟨M, hMsub, hMdisj, hMvdisj, by omega⟩

/-- **Inclusion-Minimal Color-Critical `n`-Core Extraction (`exists_color_critical_subcore`)**:
Given any non-`n`-colorable linear family `S3 ⊆ L3` on `Fin n` (`2 ≤ n`), extracts an inclusion-minimal
non-`n`-colorable subcore `S0 ⊆ S3` satisfying ALL FIVE properties:
1. `n + 4 ≤ S0.card` (via Wave 5 Local-Degree Sum-of-Squares `ℚ`-Rank),
2. `∀ a ∈ S0, n ≤ deg_{S0}(a)` (`n`-core),
3. `∃ a ∈ S0, deg_{S0}(a) + a.card < S0.card`,
4. Color-criticality (`∀ a ∈ S0, S0.erase a` is `n`-colorable, while `S0` is not),
5. Conway/De Bruijn-Erdos strict clique cap `α(H[S0]) ≤ n - 1` and matching lower bound `S0.card ≤ 2 * ν(H[S0]) + n - 1`. -/
private theorem exists_color_critical_subcore {n : ℕ} (hn : 2 ≤ n)
    (L S3 : Finset (Finset (Fin n))) (hS3L3 : S3 ⊆ L.filter fun a => 3 ≤ a.card)
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hnotcol : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card),
      n + 4 ≤ S0.card ∧
      (∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      (∃ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card + a.card < S0.card) ∧
      (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧
      (∃ M ⊆ S0 ×ˢ S0, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
        S0.card ≤ 2 * M.card + (n - 1)) ∧
      (∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) ∧
      ¬ (∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) := by
  classical
  let bad (T : Finset (Finset (Fin n))) : Prop :=
    ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
  let cands := S3.powerset.filter bad
  have hne : cands.Nonempty := ⟨S3, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hnotcol⟩⟩
  obtain ⟨S0, hS0_mem, hS0_min⟩ := Finset.exists_min_image cands Finset.card hne
  have hS0S3 : S0 ⊆ S3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS0_mem).1
  have hS0L3 : S0 ⊆ L.filter (fun a => 3 ≤ a.card) := hS3L3.trans' hS0S3
  have hS0L : S0 ⊆ L := hS0L3.trans (Finset.filter_subset _ _)
  have hS0_bad : bad S0 := (Finset.mem_filter.mp hS0_mem).2
  have hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y := by
    intro a ha0
    by_contra hbad_er
    have hmem_er : S0.erase a ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a S0).trans hS0S3), hbad_er⟩
    have hle := hS0_min (S0.erase a) hmem_er
    have hcard := Finset.card_erase_add_one ha0
    omega
  have hdeg : ∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card := by
    intro a ha0
    by_contra hlt
    obtain ⟨c, hc⟩ := hcrit a ha0
    let neigh := (S0.erase a).filter (fun b => (a ∩ b).Nonempty)
    have hforb : (neigh.image c).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt (by dsimp only [neigh]; omega)
    obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb
    apply hS0_bad
    refine ⟨fun x => if x = a then γ else c x, fun x hx y hy hxy hmeet heq => ?_⟩
    dsimp only at heq
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxy (hxa.trans hya.symm)
    · subst hxa; simp only [↓reduceIte, hya] at heq
      exact hγ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, hy⟩, hmeet⟩, heq.symm⟩)
    · subst hya; simp only [hxa, ↓reduceIte] at heq
      exact hγ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, by rwa [Finset.inter_comm]⟩, heq⟩)
    · simp only [hxa, hya, ↓reduceIte] at heq
      exact hc x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hmeet heq
  have hS0_ge : n + 1 ≤ S0.card := by
    by_contra hle
    let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S0 = S0.card from Fintype.card_coe S0)
    apply hS0_bad
    refine ⟨fun a => if h : a ∈ S0 then ⟨(e ⟨a, h⟩).val, by have := (e ⟨a, h⟩).isLt; omega⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy hxy _ heq
    dsimp only at heq
    rw [dif_pos hx, dif_pos hy] at heq
    have hval := Fin.mk.inj heq
    exact hxy (congrArg Subtype.val (e.injective (Fin.ext hval)))
  have hloc_fail : ∃ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card + a.card < S0.card := by
    by_contra hno; push Not at hno
    obtain ⟨M, hMsub, hMdisj, hMvdisj, hMcard⟩ := exists_disj_matching_local_deg S0 hS0_ge
      (fun a ha => by have := (Finset.mem_filter.mp (hS0L3 ha)).2; omega)
      (fun a ha b hb => hlin a (hS0L ha) b (hS0L hb))
      (fun a ha => by have := hno a ha; omega)
    exact hS0_bad (color_linear_ncore_of_disj_matching (by omega) S0 (by omega) M hMsub hMdisj hMvdisj hMcard)
  have hS0_ge4 : n + 4 ≤ S0.card := by
    obtain ⟨a, ha0, hlt⟩ := hloc_fail
    have hd := hdeg a ha0
    have h3 := (Finset.mem_filter.mp (hS0L3 ha0)).2
    omega
  have hcap : ∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1 := by
    intro I hIS0 hinter
    have hI_le : I.card ≤ n := pairwise_inter_card_le_n I
      (fun a ha => by have := (Finset.mem_filter.mp (hS0L3 (hIS0 ha))).2; omega)
      (fun a ha b hb => hlin a (hS0L (hIS0 ha)) b (hS0L (hIS0 hb))) hinter
    have hext : ∃ b ∈ L, b ∉ I := by
      have hne_d : (S0 \ I).Nonempty := by
        by_contra h
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h)
        have := Finset.card_le_card hsub; omega
      obtain ⟨b, hb⟩ := hne_d
      exact ⟨b, hS0L (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
    exact conway_dbe_strict_clique_cap hn L I (hIS0.trans hS0L) hsizeL
      (fun a ha => (Finset.mem_filter.mp (hS0L3 (hIS0 ha))).2) hlin hinter hext
  have hmatch := exists_matching_from_clique_cap hn L S0 hS0L hsizeL
    (fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2) hlin hS0_ge
  exact ⟨S0, hS0L3, hS0_ge4, hdeg, hloc_fail, hcap, hmatch, hcrit, hS0_bad⟩

end E19ConwayDBE


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: Closed by `n`-colorable maximal `n`-core `S3*` + Bidirectional Kernel-Perfect + Subcubic 4-List `E*`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card; let t := deg L3
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S3 ⊆ L3, (∃ cS : Finset (Fin n) → Fin n, ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b) ∧
    (∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, nb (S3 ∪ S) a < n)) →
  (∃ E0 ⊆ L2, (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
    deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1) ∧ (∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Inclusion-minimal color-critical non-`n`-colorable `n`-core `S0 ⊆ L_3` with Conway clique cap `α(H) ≤ n - 1` and `|S0| ≤ 2 * ν(H) + n - 1`. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  let col (T : Finset (Finset (Fin n))) := ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card), n + 4 ≤ S0.card ∧
    (∀ a ∈ S0, n ≤ nb S0 a) ∧ (∃ a ∈ S0, nb S0 a + a.card < S0.card) ∧
    (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧
    (∃ M ⊆ S0 ×ˢ S0, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S0.card ≤ 2 * M.card + (n - 1)) ∧
    (∀ a ∈ S0, col (S0.erase a)) ∧ ¬ col S0) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H3: `n`-colorable `S3*` with nonempty High-Slack `E*` failing Bidirectional Kernel-Perfect + Subcubic 4-List. -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card; let t := deg L3
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S3 ⊆ L3, (∃ cS : Finset (Fin n) → Fin n, ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b) ∧
    (∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, nb (S3 ∪ S) a < n)) →
  (∃ E0 ⊆ L2, E0.Nonempty ∧ (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E0 u + deg E0 v + t u + t v) ∧
    (∃ v, 4 ≤ deg E0 v) ∧ ¬ (∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n L hn_min hsize hlin hcov; dsimp only; intro hcore hsmall hS3_ex
  let L3 := L.filter fun a => 3 ≤ a.card
  let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card
  let t := deg L3
  obtain ⟨S3_0, hS30L3, _, _, hS30_deg, _, _⟩ := hS3_ex
  let cands3 := L3.powerset.filter (fun S => ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card)
  have hc3_ne : cands3.Nonempty := ⟨S3_0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS30L3, hS30_deg⟩⟩
  obtain ⟨S3, hS3_mem, hS3_max⟩ := Finset.exists_max_image cands3 Finset.card hc3_ne
  have hS3L3 : S3 ⊆ L3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS3_mem).1
  have hS3_deg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card := (Finset.mem_filter.mp hS3_mem).2
  have hS3_peel : ∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, (((S3 ∪ S).erase a).filter fun b => (a ∩ b).Nonempty).card < n := by
    intro S hS hSne
    by_contra hno; push Not at hno
    have hUS_L3 : S3 ∪ S ⊆ L3 := Finset.union_subset hS3L3 (hS.trans Finset.sdiff_subset)
    have hUS_deg : ∀ a ∈ S3 ∪ S, n ≤ (((S3 ∪ S).erase a).filter fun b => (a ∩ b).Nonempty).card := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha3 | haS
      · exact (hS3_deg a ha3).trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.erase_subset_erase a Finset.subset_union_left)))
      · exact hno a haS
    have hlt : S3.card < (S3 ∪ S).card := by
      obtain ⟨a, haS⟩ := hSne
      have ha_not : a ∉ S3 := (Finset.mem_sdiff.mp (hS haS)).2
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => ha_not (h ▸ Finset.mem_union_right _ haS)⟩)
    have hle := hS3_max (S3 ∪ S) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS_L3, hUS_deg⟩)
    omega
  by_cases hS3_col : ∃ cS : Finset (Fin n) → Fin n, ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b
  · let P_hs (S : Finset (Finset (Fin n))) :=
      S ⊆ L2 ∧ ∀ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg S u + deg S v + t u + t v
    let cands2 := L2.powerset.filter P_hs
    have hc2_ne : cands2.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp⟩⟩
    obtain ⟨E0, hE0_mem, hE0_max⟩ := Finset.exists_max_image cands2 Finset.card hc2_ne
    obtain ⟨hE0L2, hE0_hs⟩ := (Finset.mem_filter.mp hE0_mem).2
    have hE0_peel : ∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1 := by
      intro S hS hSne
      by_contra hno; push Not at hno
      have hES_L2 : E0 ∪ S ⊆ L2 := Finset.union_subset hE0L2 (hS.trans Finset.sdiff_subset)
      have hES_hs : P_hs (E0 ∪ S) := by
        refine ⟨hES_L2, fun e he u hu v hv huv => ?_⟩
        rcases Finset.mem_union.mp he with he0 | heS
        · have h1 := hE0_hs e he0 u hu v hv huv
          have hdu : deg E0 u ≤ deg (E0 ∪ S) u := Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
          have hdv : deg E0 v ≤ deg (E0 ∪ S) v := Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
          omega
        · obtain ⟨u', hu', v', hv', huv', hgt⟩ := hno e heS
          have he2 : e.card = 2 := (Finset.mem_filter.mp (hES_L2 he)).2
          have hpair : e = {u', v'} := by
            have hsub : ({u', v'} : Finset (Fin n)) ⊆ e := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv', he2])).symm
          have hu_in : u ∈ ({u', v'} : Finset (Fin n)) := hpair ▸ hu
          have hv_in : v ∈ ({u', v'} : Finset (Fin n)) := hpair ▸ hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
          rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
          · exact (huv rfl).elim
          · omega
          · omega
          · exact (huv rfl).elim
      have hlt : E0.card < (E0 ∪ S).card := by
        obtain ⟨e, heS⟩ := hSne
        have he_not : e ∉ E0 := (Finset.mem_sdiff.mp (hS heS)).2
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun h => he_not (h ▸ Finset.mem_union_right _ heS)⟩)
      have hle := hE0_max (E0 ∪ S) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hES_L2, hES_hs⟩)
      omega
    by_cases hkp_cond : ∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n))
    · exact h1 n L hn_min hsize hlin hcov ⟨S3, hS3L3, hS3_col, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hkp_cond⟩
    · have hE0_deg4 : ∃ v, 4 ≤ deg E0 v := by
        by_contra hsub3; push Not at hsub3; apply hkp_cond
        refine ⟨∅, Finset.empty_subset _, fun _ _ => False, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
        · intro S hS hSne; obtain ⟨a, ha⟩ := hSne; exact (Finset.notMem_empty a (hS ha)).elim
        · intro e he; exact (Finset.notMem_empty e he).elim
        · intro v; rw [Finset.sdiff_empty]; have := hsub3 v; dsimp only [deg] at this ⊢; omega
        · intro e he u hu v hv huv
          rw [Finset.sdiff_empty] at he ⊢
          have hdeg_le : ∀ w : Fin n, deg E0 w + 2 * t w ≤ n - 1 := by
            intro w
            let S2 := E0.filter (fun f => w ∈ f)
            let S3' := L3.filter (fun a => w ∈ a)
            have hdisj : Disjoint S2 S3' := Finset.disjoint_left.mpr fun a h1 h2 => by
              have := (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h1).1)).2
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
            have hpw : ((S2 ∪ S3' : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
                (fun a => a.erase w) := by
              intro a₁ h1 a₂ h2 hne
              exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
                have hxw : x ≠ w := (Finset.mem_erase.mp hx1).1
                have ha1L : a₁ ∈ L := by
                  rcases Finset.mem_union.mp h1 with h | h
                  · exact (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h).1)).1
                  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
                have ha2L : a₂ ∈ L := by
                  rcases Finset.mem_union.mp h2 with h | h
                  · exact (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h).1)).1
                  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
                have hw1 : w ∈ a₁ := by rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2
                have hw2 : w ∈ a₂ := by rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2
                have hsub2 : ({x, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
                  · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
                have h2c : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hxw).symm ▸ Finset.card_le_card hsub2
                have := hlin a₁ ha1L a₂ ha2L hne; omega
            have hsum : S2.card + 2 * S3'.card ≤ ((S2 ∪ S3').biUnion fun a => a.erase w).card := by
              rw [Finset.card_biUnion hpw, Finset.sum_union hdisj]
              refine Nat.add_le_add ?_ ?_
              · calc S2.card = ∑ _a ∈ S2, 1 := by simp
                  _ ≤ ∑ a ∈ S2, (a.erase w).card := Finset.sum_le_sum fun a ha => by
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2,
                          (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).2]
              · calc 2 * S3'.card = ∑ _a ∈ S3', 2 := by simp [mul_comm]
                  _ ≤ ∑ a ∈ S3', (a.erase w).card := Finset.sum_le_sum fun a ha => by
                      have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
            have hsubU : (S2 ∪ S3').biUnion (fun a => a.erase w) ⊆ Finset.univ.erase w :=
              Finset.biUnion_subset.mpr fun a _ x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
            have hcard := Finset.card_le_card hsubU
            rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at hcard
            change S2.card + 2 * S3'.card ≤ n - 1; omega
          have h1 := hdeg_le u; have h2 := hdeg_le v
          have h3u := hsub3 u; have h3v := hsub3 v
          have h0u : deg ∅ u = 0 := by simp [deg]
          have h0v : deg ∅ v = 0 := by simp [deg]
          dsimp only [deg, t] at h1 h2 h3u h3v h0u h0v ⊢; omega
      have hE0_ne : E0.Nonempty := by
        obtain ⟨v, hv⟩ := hE0_deg4
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by dsimp only [deg] at hv; omega : 0 < (E0.filter fun f => v ∈ f).card)
        exact ⟨e, (Finset.mem_filter.mp he).1⟩
      exact h3 n L hn_min hsize hlin hcov hcore hsmall ⟨S3, hS3L3, hS3_col, hS3_peel⟩
        ⟨E0, hE0L2, hE0_ne, hE0_hs, hE0_deg4, hkp_cond⟩
  · exact h2 n L hn_min hsize hlin hcov hcore hsmall
      (E19ConwayDBE.exists_color_critical_subcore (by omega) L S3 hS3L3 hsize hlin hS3_col)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
