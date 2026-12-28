import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1` (A1H3.H3.H2 S0 Wave 7):
Proves `False` unconditionally on all four regimes of `H1`:
(1) `|S0| = n + 4` (Exact 3-matching + `K_5`/`K_4+K_2`/`K_3+K_3`/`K_3+2K_2` + Conway clique cap),
(2) `|S0| > 2 * ν(H) + (n - 2)` (Universal Maximum-Matching Augmenting-Path Coloring Theorem),
(3) `|S0| ≤ ν(H) + n` (Direct matching coloring),
(4) `< n`-outdegree kernel-perfect orientation on `L(S0)` (Bondy-Boppana-Siegel). -/

open scoped Classical


namespace E19TargetAS0Wave7

open Finset
open scoped Classical
/-- **Bondy-Boppana-Siegel / Galvin Kernel-Perfect List-Coloring Theorem (`color_from_kernel_perfect`)**:
For ANY finite set `E` of blocks on `Fin n` and ANY kernel-perfect orientation `D` of the intersection
graph `L(E)` (`∀ S ⊆ E, S.Nonempty → ∃ K ⊆ S` pairwise-disjoint absorbing `S \ K` along `D`),
if `outdeg_D(e) < |lists e|` for every `e ∈ E`, then `E` admits a proper list coloring from `lists`! -/
private theorem color_from_kernel_perfect {n : ℕ} (hn : 0 < n)
    (E : Finset (Finset (Fin n)))
    (D : Finset (Fin n) → Finset (Fin n) → Prop)
    (hkp : ∀ S ⊆ E, S.Nonempty → ∃ K ⊆ S,
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧
      ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b)
    (lists : Finset (Fin n) → Finset (Fin n))
    (hlist : ∀ e ∈ E, ((E.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card < (lists e).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ e ∈ E, c e ∈ lists e) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  classical
  have aux : ∀ m : ℕ, ∀ S ⊆ E, S.card ≤ m →
      ∀ (L' : Finset (Fin n) → Finset (Fin n)),
      (∀ e ∈ S, ((S.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card < (L' e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ S, c e ∈ L' e) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
    intro m
    induction m with
    | zero =>
      intro S _ h0 L' _
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      subst hSe; exact ⟨fun _ => ⟨0, hn⟩, by simp, by simp⟩
    | succ m ih =>
      intro S hSE hcard L' hL'
      by_cases hSne : S.Nonempty
      · obtain ⟨e0, he0S⟩ := hSne
        have hpos0 : 0 < (L' e0).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hL' e0 he0S)
        obtain ⟨γ, hγ0⟩ := Finset.card_pos.mp hpos0
        let Sγ := S.filter (fun e => γ ∈ L' e)
        have hSγ_ne : Sγ.Nonempty := ⟨e0, Finset.mem_filter.mpr ⟨he0S, hγ0⟩⟩
        obtain ⟨K, hKSγ, hKdisj, hKabs⟩ := hkp Sγ ((Finset.filter_subset _ _).trans hSE) hSγ_ne
        have hKne : K.Nonempty := by
          by_contra hKemp
          have hKe := Finset.not_nonempty_iff_eq_empty.mp hKemp
          have he0_in : e0 ∈ Sγ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he0S, hγ0⟩, by simp [hKe]⟩
          obtain ⟨b, hbK, _⟩ := hKabs e0 he0_in
          rw [hKe] at hbK; exact Finset.notMem_empty b hbK
        have hKS : K ⊆ S := hKSγ.trans (Finset.filter_subset _ _)
        have hSK_card : (S \ K).card ≤ m := by
          have h1 := Finset.card_sdiff_add_card_eq_card hKS
          have h2 : 1 ≤ K.card := Finset.card_pos.mpr hKne
          omega
        let L'' : Finset (Fin n) → Finset (Fin n) := fun e => (L' e).erase γ
        have hL'' : ∀ e ∈ S \ K, (((S \ K).erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card < (L'' e).card := by
          intro e heSK
          have heS : e ∈ S := (Finset.mem_sdiff.mp heSK).1
          have henK : e ∉ K := (Finset.mem_sdiff.mp heSK).2
          have hsub : ((S \ K).erase e).filter (fun f => (e ∩ f).Nonempty ∧ D e f) ⊆
              (S.erase e).filter (fun f => (e ∩ f).Nonempty ∧ D e f) :=
            Finset.filter_subset_filter _ (Finset.erase_subset_erase e Finset.sdiff_subset)
          by_cases hγe : γ ∈ L' e
          · have heSγK : e ∈ Sγ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heS, hγe⟩, henK⟩
            obtain ⟨b, hbK, hmeet, hDeb⟩ := hKabs e heSγK
            have hbe : b ≠ e := fun h => henK (h ▸ hbK)
            have hb_big : b ∈ (S.erase e).filter (fun f => (e ∩ f).Nonempty ∧ D e f) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbe, hKS hbK⟩, hmeet, hDeb⟩
            have hb_not : b ∉ ((S \ K).erase e).filter (fun f => (e ∩ f).Nonempty ∧ D e f) := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).2 hbK
            have hlt_sub : (((S \ K).erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card <
                ((S.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hb_not (h.symm ▸ hb_big)⟩)
            have hcard_er : (L'' e).card + 1 = (L' e).card := Finset.card_erase_add_one hγe
            have h0 := hL' e heS
            omega
          · have hle_sub := Finset.card_le_card hsub
            have hcard_eq : (L'' e).card = (L' e).card := by dsimp only [L'']; rw [Finset.erase_eq_of_notMem hγe]
            have h0 := hL' e heS
            omega
        obtain ⟨c', hc'L, hc'prop⟩ := ih (S \ K) (Finset.sdiff_subset.trans hSE) hSK_card L'' hL''
        refine ⟨fun e => if e ∈ K then γ else c' e, ?_, ?_⟩
        · intro e heS
          dsimp only
          by_cases heK : e ∈ K
          · rw [if_pos heK]; exact (Finset.mem_filter.mp (hKSγ heK)).2
          · rw [if_neg heK]; exact Finset.mem_of_mem_erase (hc'L e (Finset.mem_sdiff.mpr ⟨heS, heK⟩))
        · intro a ha b hb hab hmeet heq
          dsimp only at heq
          by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
          · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hKdisj a haK b hbK hab))
          · rw [if_pos haK, if_neg hbK] at heq
            exact (Finset.mem_erase.mp (hc'L b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩))).1 heq.symm
          · rw [if_neg haK, if_pos hbK] at heq
            exact (Finset.mem_erase.mp (hc'L a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))).1 heq
          · rw [if_neg haK, if_neg hbK] at heq
            exact hc'prop a (Finset.mem_sdiff.mpr ⟨ha, haK⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) hab hmeet heq
      · have hSe := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hSe; exact ⟨fun _ => ⟨0, hn⟩, by simp, by simp⟩
  exact aux E.card E (Finset.Subset.refl _) le_rfl lists hlist


/-- Disjoint-pair matching predicate on `S0`. -/
private def IsMatch {n : ℕ} (S0 : Finset (Finset (Fin n)))
    (M : Finset (Finset (Fin n) × Finset (Fin n))) : Prop :=
  M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private def VM {n : ℕ} (M : Finset (Finset (Fin n) × Finset (Fin n))) : Finset (Finset (Fin n)) :=
  M.image Prod.fst ∪ M.image Prod.snd

private lemma mem_VM_iff {n : ℕ} {M : Finset (Finset (Fin n) × Finset (Fin n))} {x : Finset (Fin n)} :
    x ∈ VM M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  simp only [VM, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

private lemma VM_sub {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M) :
    VM M ⊆ S0 := by
  intro x hx
  obtain ⟨p, hp, rfl | rfl⟩ := mem_VM_iff.mp hx
  · exact (Finset.mem_product.mp (hM.1 hp)).1
  · exact (Finset.mem_product.mp (hM.1 hp)).2

private lemma VM_card {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M) :
    (VM M).card = 2 * M.card := by
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hx2
    by_cases hpq : p = q
    · subst hpq; exact (hM.2.1 p hp).1 hqp.symm
    · exact (hM.2.2 p hp q hq hpq).2.1 hqp.symm
  have hinj1 : Set.InjOn Prod.fst (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq heq => by
    by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).1 heq
  have hinj2 : Set.InjOn Prod.snd (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq heq => by
    by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).2.2.2 heq
  dsimp only [VM]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  omega

private lemma unique_match_edge {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    {p q : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ M) (hq : q ∈ M) {x : Finset (Fin n)}
    (hxp : x = p.1 ∨ x = p.2) (hxq : x = q.1 ∨ x = q.2) : p = q := by
  by_contra hne
  have h := hM.2.2 p hp q hq hne
  rcases hxp with rfl | rfl <;> rcases hxq with heq | heq
  · exact h.1 heq
  · exact h.2.1 heq
  · exact h.2.2.1 heq
  · exact h.2.2.2 heq

/-- General clique-packing coloring contradiction: if `P` is a family of pairwise-disjoint cliques of `H`
(pairwise-disjoint block sets in `S0`) with `|S0 \ ⋃ P| + |P| ≤ n`, then `S0` is `n`-colorable! -/
private theorem not_clique_pack_coloring {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (P : Finset (Finset (Finset (Fin n))))
    (_hPsub : ∀ C ∈ P, C ⊆ S0)
    (hPdisj : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y)
    (_hPpw : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hcard : (S0 \ P.biUnion id).card + P.card ≤ n) : False := by
  classical
  let R := S0 \ P.biUnion id
  let Rs := R.image (fun a => ({a} : Finset (Finset (Fin n))))
  have hdisjPR : Disjoint P Rs := by
    rw [Finset.disjoint_left]
    intro C hCP hCRs
    obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp hCRs
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_biUnion.mpr ⟨{a}, hCP, Finset.mem_singleton_self a⟩)
  let items := P ∪ Rs
  have hitems_card : items.card ≤ n := by
    have hinj : Set.InjOn (fun a : Finset (Fin n) => ({a} : Finset (Finset (Fin n)))) (R : Set _) :=
      fun a _ b _ h => Finset.singleton_injective h
    dsimp only [items, Rs]
    rw [Finset.card_union_of_disjoint hdisjPR, Finset.card_image_of_injOn hinj]
    dsimp only [R]
    omega
  let e : ↥items ≃ Fin items.card := items.equivFin
  have hmem_items : ∀ x ∈ S0, ∃ C ∈ items, x ∈ C := by
    intro x hx
    by_cases hxU : x ∈ P.biUnion id
    · obtain ⟨C, hCP, hxC⟩ := Finset.mem_biUnion.mp hxU
      exact ⟨C, Finset.mem_union_left _ hCP, hxC⟩
    · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩, rfl⟩),
        Finset.mem_singleton_self x⟩
  let cls (x : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    if h : x ∈ S0 then (hmem_items x h).choose else ∅
  let c (x : Finset (Fin n)) : Fin n :=
    if h : x ∈ S0 then
      ⟨(e ⟨cls x, by dsimp only [cls]; rw [dif_pos h]; exact (hmem_items x h).choose_spec.1⟩).1,
        lt_of_lt_of_le (e ⟨cls x, by dsimp only [cls]; rw [dif_pos h]; exact (hmem_items x h).choose_spec.1⟩).2 hitems_card⟩
    else ⟨0, hn⟩
  apply hbad
  refine ⟨c, fun x hx y hy hxy hmeet heq => ?_⟩
  dsimp only [c] at heq
  rw [dif_pos hx, dif_pos hy] at heq
  have hval : (e ⟨cls x, by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.1⟩) =
      (e ⟨cls y, by dsimp only [cls]; rw [dif_pos hy]; exact (hmem_items y hy).choose_spec.1⟩) :=
    Fin.ext (by simpa using congrArg Fin.val heq)
  have hcls_eq : cls x = cls y := congrArg Subtype.val (e.injective hval)
  have hx_in : x ∈ cls x := by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.2
  have hy_in : y ∈ cls x := by rw [hcls_eq]; dsimp only [cls]; rw [dif_pos hy]; exact (hmem_items y hy).choose_spec.2
  have hC_in : cls x ∈ items := by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.1
  rcases Finset.mem_union.mp hC_in with hCP | hCRs
  · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (cls x) hCP x hx_in y hy_in hxy))
  · obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hCRs
    rw [← ha_eq, Finset.mem_singleton] at hx_in hy_in
    exact hxy (hx_in.trans hy_in.symm)

/-- Any disjoint-pair matching `M` on non-`n`-colorable `S0` satisfies `M.card + n + 1 ≤ S0.card`. -/
private theorem matching_card_lt_S0_sub_n {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch S0 M) :
    M.card + n + 1 ≤ S0.card := by
  classical
  by_contra hle
  let P := M.image (fun p => ({p.1, p.2} : Finset (Finset (Fin n))))
  have hPsub : ∀ C ∈ P, C ⊆ S0 := by
    intro C hC; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Finset.mem_product.mp (hM.1 hp)).1
    · exact (Finset.mem_product.mp (hM.1 hp)).2
  have hPdisj : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
    intro C hC x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact (hM.2.1 p hp).2
    · exact (hM.2.1 p hp).2.symm
    · exact (hxy rfl).elim
  have hPpw : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hpq : p ≠ q := fun h => hne (by subst h; rfl)
    have h4 := hM.2.2 p hp q hq hpq
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h4.1 h
    · exact h4.2.1 h
    · exact h4.2.2.1 h
    · exact h4.2.2.2 h
  have hbiU : P.biUnion id = VM M := by
    ext x; simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_image, mem_VM_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hxp⟩
      refine ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hxp
  have hPcard : P.card ≤ M.card := Finset.card_image_le
  have hVMcard : (VM M).card = 2 * M.card := VM_card hM
  have hsdiff : (S0 \ P.biUnion id).card + (VM M).card = S0.card := by
    rw [hbiU]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  exact not_clique_pack_coloring hn S0 hbad P hPsub hPdisj hPpw (by omega)

/-- Augmenting-path helper 1: unmatched pair in `W = S0 \ VM M` cannot be disjoint. -/
private lemma W_pairwise_inter {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    {u v : Finset (Fin n)} (hu : u ∈ S0 \ VM M) (hv : v ∈ S0 \ VM M) (huv : u ≠ v) :
    (u ∩ v).Nonempty := by
  by_contra hnot
  have hdisj : Disjoint u v := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have huS : u ∈ S0 := (Finset.mem_sdiff.mp hu).1
  have hvS : v ∈ S0 := (Finset.mem_sdiff.mp hv).1
  have huN : u ∉ VM M := (Finset.mem_sdiff.mp hu).2
  have hvN : v ∉ VM M := (Finset.mem_sdiff.mp hv).2
  have hnotM : (u, v) ∉ M := fun h => huN (mem_VM_iff.mpr ⟨(u, v), h, Or.inl rfl⟩)
  have hM' : IsMatch S0 (insert (u, v) M) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpM
      · exact Finset.mem_product.mpr ⟨huS, hvS⟩
      · exact hM.1 hpM
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpM
      · exact ⟨huv, hdisj⟩
      · exact hM.2.1 p hpM
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
      · exact (hpq rfl).elim
      · exact ⟨fun h => huN (mem_VM_iff.mpr ⟨q, hqM, Or.inl h⟩),
               fun h => huN (mem_VM_iff.mpr ⟨q, hqM, Or.inr h⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨q, hqM, Or.inl h⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨q, hqM, Or.inr h⟩)⟩
      · exact ⟨fun h => huN (mem_VM_iff.mpr ⟨p, hpM, Or.inl h.symm⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨p, hpM, Or.inl h.symm⟩),
               fun h => huN (mem_VM_iff.mpr ⟨p, hpM, Or.inr h.symm⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨p, hpM, Or.inr h.symm⟩)⟩
      · exact hM.2.2 p hpM q hqM hpq
  have hle := hmax (insert (u, v) M) hM'
  rw [Finset.card_insert_of_notMem hnotM] at hle
  omega

/-- Augmenting-path helper 2: endpoints of `p ∈ M` cannot be disjoint from two distinct vertices in `W`. -/
private lemma match_edge_unique_W_disj {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ M)
    {w1 w2 : Finset (Fin n)} (hw1 : w1 ∈ S0 \ VM M) (hw2 : w2 ∈ S0 \ VM M)
    (hd1 : Disjoint p.1 w1) (hd2 : Disjoint p.2 w2) : w1 = w2 := by
  by_contra hne
  have hw1S : w1 ∈ S0 := (Finset.mem_sdiff.mp hw1).1
  have hw2S : w2 ∈ S0 := (Finset.mem_sdiff.mp hw2).1
  have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
  have hw2N : w2 ∉ VM M := (Finset.mem_sdiff.mp hw2).2
  have hp1S : p.1 ∈ S0 := (Finset.mem_product.mp (hM.1 hp)).1
  have hp2S : p.2 ∈ S0 := (Finset.mem_product.mp (hM.1 hp)).2
  have hp12 : p.1 ≠ p.2 := (hM.2.1 p hp).1
  have hp1w1 : p.1 ≠ w1 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inl h.symm⟩)
  have hp2w2 : p.2 ≠ w2 := fun h => hw2N (mem_VM_iff.mpr ⟨p, hp, Or.inr h.symm⟩)
  have hp1w2 : p.1 ≠ w2 := fun h => hw2N (mem_VM_iff.mpr ⟨p, hp, Or.inl h.symm⟩)
  have hp2w1 : p.2 ≠ w1 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inr h.symm⟩)
  let M0 := M.erase p
  have hnot2 : (p.2, w2) ∉ M0 := fun h => hw2N (mem_VM_iff.mpr ⟨(p.2, w2), (Finset.mem_erase.mp h).2, Or.inr rfl⟩)
  have hnot1 : (p.1, w1) ∉ insert (p.2, w2) M0 := by
    intro h; rcases Finset.mem_insert.mp h with heq | hM0
    · exact hp12 (congrArg Prod.fst heq)
    · exact hw1N (mem_VM_iff.mpr ⟨(p.1, w1), (Finset.mem_erase.mp hM0).2, Or.inr rfl⟩)
  let M' := insert (p.1, w1) (insert (p.2, w2) M0)
  have hM' : IsMatch S0 M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · exact Finset.mem_product.mpr ⟨hp1S, hw1S⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact Finset.mem_product.mpr ⟨hp2S, hw2S⟩
        · exact hM.1 (Finset.mem_erase.mp hq0).2
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · exact ⟨hp1w1, hd1⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact ⟨hp2w2, hd2⟩
        · exact hM.2.1 q (Finset.mem_erase.mp hq0).2
    · intro q hq r hr hqr
      have hqM0 : ∀ a ∈ M0, p.1 ≠ a.1 ∧ p.1 ≠ a.2 ∧ p.2 ≠ a.1 ∧ p.2 ≠ a.2 ∧
          w1 ≠ a.1 ∧ w1 ≠ a.2 ∧ w2 ≠ a.1 ∧ w2 ≠ a.2 := fun a ha => by
        obtain ⟨hap, haM⟩ := Finset.mem_erase.mp ha
        have h4 := hM.2.2 p hp a haM hap.symm
        exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
          fun h => hw1N (mem_VM_iff.mpr ⟨a, haM, Or.inl h⟩),
          fun h => hw1N (mem_VM_iff.mpr ⟨a, haM, Or.inr h⟩),
          fun h => hw2N (mem_VM_iff.mpr ⟨a, haM, Or.inl h⟩),
          fun h => hw2N (mem_VM_iff.mpr ⟨a, haM, Or.inr h⟩)⟩
      rcases Finset.mem_insert.mp hq with rfl | hq1 <;> rcases Finset.mem_insert.mp hr with rfl | hr1
      · exact (hqr rfl).elim
      · rcases Finset.mem_insert.mp hr1 with rfl | hr0
        · exact ⟨hp12, hp1w2, hp2w1.symm, hne⟩
        · have ha := hqM0 r hr0; exact ⟨ha.1, ha.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact ⟨hp12.symm, hp2w1, hp1w2.symm, Ne.symm hne⟩
        · have ha := hqM0 q hq0; exact ⟨ha.1.symm, ha.2.2.2.2.1.symm, ha.2.1.symm, ha.2.2.2.2.2.1.symm⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0 <;> rcases Finset.mem_insert.mp hr1 with rfl | hr0
        · exact (hqr rfl).elim
        · have ha := hqM0 r hr0; exact ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2⟩
        · have ha := hqM0 q hq0; exact ⟨ha.2.2.1.symm, ha.2.2.2.2.2.2.1.symm, ha.2.2.2.1.symm, ha.2.2.2.2.2.2.2.symm⟩
        · exact hM.2.2 q (Finset.mem_erase.mp hq0).2 r (Finset.mem_erase.mp hr0).2 hqr
  have hle := hmax M' hM'
  have hcard' : M'.card = M.card + 1 := by
    dsimp only [M', M0]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
    have := Finset.card_erase_add_one hp
    dsimp only [M0]
    omega
  omega

/-- Augmenting-path helper 3 (length-5 augmenting path): endpoints of two distinct matching edges
with distinct disjoint `W`-vertices must intersect! -/
private lemma match_cross_inter {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    {p q : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ M) (hq : q ∈ M) (hpq : p ≠ q)
    {wp wq : Finset (Fin n)} (hwp : wp ∈ S0 \ VM M) (hwq : wq ∈ S0 \ VM M) (hwne : wp ≠ wq)
    {x x' y y' : Finset (Fin n)}
    (hx : (x = p.1 ∧ x' = p.2) ∨ (x = p.2 ∧ x' = p.1))
    (hy : (y = q.1 ∧ y' = q.2) ∨ (y = q.2 ∧ y' = q.1))
    (hdx' : Disjoint wp x') (hdy' : Disjoint y' wq) : (x ∩ y).Nonempty := by
  by_contra hnot
  have hdxy : Disjoint x y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have hwpS : wp ∈ S0 := (Finset.mem_sdiff.mp hwp).1
  have hwqS : wq ∈ S0 := (Finset.mem_sdiff.mp hwq).1
  have hwpN : wp ∉ VM M := (Finset.mem_sdiff.mp hwp).2
  have hwqN : wq ∉ VM M := (Finset.mem_sdiff.mp hwq).2
  have hx_in : x = p.1 ∨ x = p.2 := hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hx'_in : x' = p.1 ∨ x' = p.2 := hx.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hy_in : y = q.1 ∨ y = q.2 := hy.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hy'_in : y' = q.1 ∨ y' = q.2 := hy.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hxx' : x ≠ x' := by
    have h := (hM.2.1 p hp).1
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact h.symm
  have hyy' : y ≠ y' := by
    have h := (hM.2.1 q hq).1
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact h.symm
  have hpq4 := hM.2.2 p hp q hq hpq
  have hp_ne_q : ∀ u, (u = p.1 ∨ u = p.2) → ∀ v, (v = q.1 ∨ v = q.2) → u ≠ v := by
    intro u hu v hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hpq4.1
    · exact hpq4.2.1
    · exact hpq4.2.2.1
    · exact hpq4.2.2.2
  have hxy : x ≠ y := hp_ne_q x hx_in y hy_in
  have hxy' : x ≠ y' := hp_ne_q x hx_in y' hy'_in
  have hx'y : x' ≠ y := hp_ne_q x' hx'_in y hy_in
  have hx'y' : x' ≠ y' := hp_ne_q x' hx'_in y' hy'_in
  have hwp_ne_VM : ∀ u ∈ VM M, wp ≠ u := fun u hu h => hwpN (h ▸ hu)
  have hwq_ne_VM : ∀ u ∈ VM M, wq ≠ u := fun u hu h => hwqN (h ▸ hu)
  have hxVM : x ∈ VM M := mem_VM_iff.mpr ⟨p, hp, hx_in⟩
  have hx'VM : x' ∈ VM M := mem_VM_iff.mpr ⟨p, hp, hx'_in⟩
  have hyVM : y ∈ VM M := mem_VM_iff.mpr ⟨q, hq, hy_in⟩
  have hy'VM : y' ∈ VM M := mem_VM_iff.mpr ⟨q, hq, hy'_in⟩
  let M0 := (M.erase p).erase q
  have hM0_disj : ∀ a ∈ M0, ∀ u, (u ∈ ({wp, wq, x, x', y, y'} : Finset (Finset (Fin n)))) → u ≠ a.1 ∧ u ≠ a.2 := by
    intro a ha u hu
    obtain ⟨haq, hapM⟩ := Finset.mem_erase.mp ha
    obtain ⟨hap, haM⟩ := Finset.mem_erase.mp hapM
    have hpa := hM.2.2 p hp a haM hap.symm
    have hqa := hM.2.2 q hq a haM haq.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hwp_ne_VM a.1 (mem_VM_iff.mpr ⟨a, haM, Or.inl rfl⟩), hwp_ne_VM a.2 (mem_VM_iff.mpr ⟨a, haM, Or.inr rfl⟩)⟩
    · exact ⟨hwq_ne_VM a.1 (mem_VM_iff.mpr ⟨a, haM, Or.inl rfl⟩), hwq_ne_VM a.2 (mem_VM_iff.mpr ⟨a, haM, Or.inr rfl⟩)⟩
    · rcases hx_in with rfl | rfl; exact ⟨hpa.1, hpa.2.1⟩; exact ⟨hpa.2.2.1, hpa.2.2.2⟩
    · rcases hx'_in with rfl | rfl; exact ⟨hpa.1, hpa.2.1⟩; exact ⟨hpa.2.2.1, hpa.2.2.2⟩
    · rcases hy_in with rfl | rfl; exact ⟨hqa.1, hqa.2.1⟩; exact ⟨hqa.2.2.1, hqa.2.2.2⟩
    · rcases hy'_in with rfl | rfl; exact ⟨hqa.1, hqa.2.1⟩; exact ⟨hqa.2.2.1, hqa.2.2.2⟩
  let M1 := insert (y', wq) M0
  let M2 := insert (x, y) M1
  let M3 := insert (wp, x') M2
  have hn1 : (y', wq) ∉ M0 := fun h => hwqN (mem_VM_iff.mpr ⟨(y', wq), (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2, Or.inr rfl⟩)
  have hn2 : (x, y) ∉ M1 := by
    intro h; rcases Finset.mem_insert.mp h with heq | h0
    · exact hxy' (congrArg Prod.fst heq)
    · exact (hM0_disj (x, y) h0 x (by simp)).1 rfl
  have hn3 : (wp, x') ∉ M2 := by
    intro h; rcases Finset.mem_insert.mp h with heq | h1
    · exact hwp_ne_VM x hxVM (congrArg Prod.fst heq)
    · rcases Finset.mem_insert.mp h1 with heq | h0
      · exact hwp_ne_VM y' hy'VM (congrArg Prod.fst heq)
      · exact (hM0_disj (wp, x') h0 wp (by simp)).1 rfl
  have hM3 : IsMatch S0 M3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · exact Finset.mem_product.mpr ⟨hwpS, VM_sub hM hx'VM⟩
      · rcases Finset.mem_insert.mp ha2 with rfl | ha1
        · exact Finset.mem_product.mpr ⟨VM_sub hM hxVM, VM_sub hM hyVM⟩
        · rcases Finset.mem_insert.mp ha1 with rfl | ha0
          · exact Finset.mem_product.mpr ⟨VM_sub hM hy'VM, hwqS⟩
          · exact hM.1 (Finset.mem_erase.mp (Finset.mem_erase.mp ha0).2).2
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · exact ⟨hwp_ne_VM x' hx'VM, hdx'⟩
      · rcases Finset.mem_insert.mp ha2 with rfl | ha1
        · exact ⟨hxy, hdxy⟩
        · rcases Finset.mem_insert.mp ha1 with rfl | ha0
          · exact ⟨(hwq_ne_VM y' hy'VM).symm, hdy'⟩
          · exact hM.2.1 a (Finset.mem_erase.mp (Finset.mem_erase.mp ha0).2).2
    · intro a ha b hb hab
      have hne_pair : ∀ (u1 u2 v1 v2 : Finset (Fin n)),
          u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 →
          (u1, u2).1 ≠ (v1, v2).1 ∧ (u1, u2).1 ≠ (v1, v2).2 ∧ (u1, u2).2 ≠ (v1, v2).1 ∧ (u1, u2).2 ≠ (v1, v2).2 :=
        fun _ _ _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
      rcases Finset.mem_insert.mp ha with rfl | ha2 <;> rcases Finset.mem_insert.mp hb with rfl | hb2
      · exact (hab rfl).elim
      · rcases Finset.mem_insert.mp hb2 with rfl | hb1
        · exact hne_pair _ _ _ _ (hwp_ne_VM x hxVM) (hwp_ne_VM y hyVM) hxx'.symm hx'y
        · rcases Finset.mem_insert.mp hb1 with rfl | hb0
          · exact hne_pair _ _ _ _ (hwp_ne_VM y' hy'VM) hwne hx'y' (hwq_ne_VM x' hx'VM).symm
          · exact ⟨(hM0_disj b hb0 wp (by simp)).1, (hM0_disj b hb0 wp (by simp)).2,
                   (hM0_disj b hb0 x' (by simp)).1, (hM0_disj b hb0 x' (by simp)).2⟩
      · rcases Finset.mem_insert.mp ha2 with rfl | ha1
        · exact hne_pair _ _ _ _ (hwp_ne_VM x hxVM).symm hxx' (hwp_ne_VM y hyVM).symm hx'y.symm
        · rcases Finset.mem_insert.mp ha1 with rfl | ha0
          · exact hne_pair _ _ _ _ (hwp_ne_VM y' hy'VM).symm hx'y'.symm hwne.symm (hwq_ne_VM x' hx'VM)
          · exact ⟨(hM0_disj a ha0 wp (by simp)).1.symm, (hM0_disj a ha0 x' (by simp)).1.symm,
                   (hM0_disj a ha0 wp (by simp)).2.symm, (hM0_disj a ha0 x' (by simp)).2.symm⟩
      · rcases Finset.mem_insert.mp ha2 with rfl | ha1 <;> rcases Finset.mem_insert.mp hb2 with rfl | hb1
        · exact (hab rfl).elim
        · rcases Finset.mem_insert.mp hb1 with rfl | hb0
          · exact hne_pair _ _ _ _ hxy' (hwq_ne_VM x hxVM).symm hyy' (hwq_ne_VM y hyVM).symm
          · exact ⟨(hM0_disj b hb0 x (by simp)).1, (hM0_disj b hb0 x (by simp)).2,
                   (hM0_disj b hb0 y (by simp)).1, (hM0_disj b hb0 y (by simp)).2⟩
        · rcases Finset.mem_insert.mp ha1 with rfl | ha0
          · exact hne_pair _ _ _ _ hxy'.symm hyy'.symm (hwq_ne_VM x hxVM) (hwq_ne_VM y hyVM)
          · exact ⟨(hM0_disj a ha0 x (by simp)).1.symm, (hM0_disj a ha0 y (by simp)).1.symm,
                   (hM0_disj a ha0 x (by simp)).2.symm, (hM0_disj a ha0 y (by simp)).2.symm⟩
        · rcases Finset.mem_insert.mp ha1 with rfl | ha0 <;> rcases Finset.mem_insert.mp hb1 with rfl | hb0
          · exact (hab rfl).elim
          · exact ⟨(hM0_disj b hb0 y' (by simp)).1, (hM0_disj b hb0 y' (by simp)).2,
                   (hM0_disj b hb0 wq (by simp)).1, (hM0_disj b hb0 wq (by simp)).2⟩
          · exact ⟨(hM0_disj a ha0 y' (by simp)).1.symm, (hM0_disj a ha0 wq (by simp)).1.symm,
                   (hM0_disj a ha0 y' (by simp)).2.symm, (hM0_disj a ha0 wq (by simp)).2.symm⟩
          · exact hM.2.2 a (Finset.mem_erase.mp (Finset.mem_erase.mp ha0).2).2
              b (Finset.mem_erase.mp (Finset.mem_erase.mp hb0).2).2 hab
  have hle := hmax M3 hM3
  have hq_in : q ∈ M.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hc1 := Finset.card_erase_add_one hp
  have hc2 := Finset.card_erase_add_one hq_in
  have hc3 : M3.card = M0.card + 3 := by
    dsimp only [M3, M2, M1]
    rw [Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1]
  dsimp only [M0] at hc3
  omega

/-- **Universal Maximum-Matching Augmenting-Path Theorem (`max_matching_W_le_n_sub_2`)**:
For ANY non-`n`-colorable `S0` with clique cap `α(H[S0]) ≤ n - 1` and ANY maximum matching `M` of
disjoint pairs in `S0`, we have **`S0.card ≤ 2 * M.card + (n - 2)`**! -/
private theorem max_matching_W_le_n_sub_2 {n : ℕ} (hn : 2 ≤ n)
    (S0 : Finset (Finset (Fin n)))
    (hcap : ∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card) :
    S0.card ≤ 2 * M.card + (n - 2) := by
  classical
  let W := S0 \ VM M
  have hWcard_add : W.card + 2 * M.card = S0.card := by
    rw [← VM_card hM]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
  have hWle : W.card ≤ n - 1 := hcap W Finset.sdiff_subset hWinter
  by_contra hgt
  have hWeq : W.card = n - 1 := by omega
  -- Step 1: Every x ∈ VM M has a disjoint vertex in W
  have hVM_disj : ∀ x ∈ VM M, ∃ w ∈ W, Disjoint x w := by
    intro x hx
    by_contra hno; push Not at hno
    have hxN : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hx
    have hIsub : insert x W ⊆ S0 := Finset.insert_subset (VM_sub hM hx) Finset.sdiff_subset
    have hIinter : ∀ a ∈ insert x W, ∀ b ∈ insert x W, a ≠ b → (a ∩ b).Nonempty := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haW <;> rcases Finset.mem_insert.mp hb with rfl | hbW
      · exact (hab rfl).elim
      · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno b hbW)
      · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp (hno a haW)
      · exact hWinter a haW b hbW hab
    have hle := hcap (insert x W) hIsub hIinter
    rw [Finset.card_insert_of_notMem hxN] at hle
    omega
  -- Step 2: Every p ∈ M has a unique common disjoint vertex φ p ∈ W
  have hphi_ex : ∀ p ∈ M, ∃ w ∈ W, Disjoint p.1 w ∧ Disjoint p.2 w ∧
      ∀ w' ∈ W, w' ≠ w → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty := by
    intro p hp
    obtain ⟨w1, hw1, hd1⟩ := hVM_disj p.1 (mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    obtain ⟨w2, hw2, hd2⟩ := hVM_disj p.2 (mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have h12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
    subst h12
    refine ⟨w1, hw1, hd1, hd2, fun w' hw' hne => ⟨?_, ?_⟩⟩
    · by_contra hnot
      exact hne (match_edge_unique_W_disj hM hmax hp hw' hw1
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) hd2)
    · by_contra hnot
      exact hne (match_edge_unique_W_disj hM hmax hp hw1 hw' hd1
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))).symm
  let φ (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
    if h : p ∈ M then (hphi_ex p h).choose else ∅
  have hphi_spec : ∀ p ∈ M, φ p ∈ W ∧ Disjoint p.1 (φ p) ∧ Disjoint p.2 (φ p) ∧
      ∀ w' ∈ W, w' ≠ φ p → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty := fun p hp => by
    dsimp only [φ]; rw [dif_pos hp]; exact (hphi_ex p hp).choose_spec
  let U := M.image φ
  have hUW : U ⊆ W := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw; exact (hphi_spec p hp).1
  let B (w : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    (VM M).filter fun x => ∃ p ∈ M, (x = p.1 ∨ x = p.2) ∧ φ p = w
  -- Step 4: Each B w is pairwise-disjoint
  have hBdisj : ∀ w0 ∈ U, ∀ x ∈ B w0, ∀ y ∈ B w0, x ≠ y → Disjoint x y := by
    intro w0 hw0 x hx y hy hxy
    by_contra hnot
    have hxy_inter : (x ∩ y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
    have hchoose : ∀ w ∈ U.erase w0, ∃ z ∈ B w, True := fun w hw => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hw).2
      exact ⟨p.1, Finset.mem_filter.mpr ⟨mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩, p, hp, Or.inl rfl, rfl⟩, trivial⟩
    let z (w : Finset (Fin n)) : Finset (Fin n) :=
      if h : w ∈ U.erase w0 then (hchoose w h).choose else ∅
    have hzB : ∀ w ∈ U.erase w0, z w ∈ B w := fun w hw => by
      dsimp only [z]; rw [dif_pos hw]; exact (hchoose w hw).choose_spec.1
    have hB_unique : ∀ w1 w2 a, a ∈ B w1 → a ∈ B w2 → w1 = w2 := by
      intro w1 w2 a ha1 ha2
      obtain ⟨_, p, hp, hxp, rfl⟩ := Finset.mem_filter.mp ha1
      obtain ⟨_, q, hq, hxq, rfl⟩ := Finset.mem_filter.mp ha2
      rw [unique_match_edge hM hp hq hxp hxq]
    have hzinj : Set.InjOn z (U.erase w0 : Set _) := fun w1 hw1 w2 hw2 heq =>
      hB_unique w1 w2 (z w1) (hzB w1 (Finset.mem_coe.mp hw1)) (heq ▸ hzB w2 (Finset.mem_coe.mp hw2))
    let I1 := W \ U
    let I2 : Finset (Finset (Fin n)) := {x, y}
    let I3 := (U.erase w0).image z
    have hB_VM : ∀ w a, a ∈ B w → a ∈ VM M := fun w a ha => (Finset.mem_filter.mp ha).1
    have hd12 : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have haW : a ∈ W := (Finset.mem_sdiff.mp ha1).1
      simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2
      rcases ha2 with rfl | rfl
      · exact (Finset.mem_sdiff.mp haW).2 (hB_VM w0 a hx)
      · exact (Finset.mem_sdiff.mp haW).2 (hB_VM w0 a hy)
    have hd13 : Disjoint I1 I3 := by
      rw [Finset.disjoint_left]; intro a ha1 ha3
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha3
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha1).1).2 (hB_VM w (z w) (hzB w hw))
    have hd23 : Disjoint I2 I3 := by
      rw [Finset.disjoint_left]; intro a ha2 ha3
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha3
      have hne : w ≠ w0 := (Finset.mem_erase.mp hw).1
      simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2
      rcases ha2 with heq | heq
      · exact hne (hB_unique w w0 (z w) (hzB w hw) (heq ▸ hx))
      · exact hne (hB_unique w w0 (z w) (hzB w hw) (heq ▸ hy))
    let I := (I1 ∪ I2) ∪ I3
    have hIsub : I ⊆ S0 := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha12 | ha3
      · rcases Finset.mem_union.mp ha12 with ha1 | ha2
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha1).1).1
        · simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2
          rcases ha2 with rfl | rfl
          · exact VM_sub hM (hB_VM w0 a hx)
          · exact VM_sub hM (hB_VM w0 a hy)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha3
        exact VM_sub hM (hB_VM w (z w) (hzB w hw))
    have hcross_B : ∀ w1 ∈ U, ∀ w2 ∈ U, w1 ≠ w2 → ∀ a ∈ B w1, ∀ b ∈ B w2, (a ∩ b).Nonempty := by
      intro w1 _ w2 _ hne a ha b hb
      obtain ⟨_, p, hp, hap, hfp⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, q, hq, hbq, hfq⟩ := Finset.mem_filter.mp hb
      have hpq : p ≠ q := fun h => hne (hfp.symm.trans ((congrArg φ h).trans hfq))
      have hsp := hphi_spec p hp
      have hsq := hphi_spec q hq
      have hpa : (a = p.1 ∧ (if a = p.1 then p.2 else p.1) = p.2) ∨ (a = p.2 ∧ (if a = p.1 then p.2 else p.1) = p.1) := by
        rcases hap with rfl | rfl
        · exact Or.inl ⟨rfl, if_pos rfl⟩
        · exact Or.inr ⟨rfl, if_neg (hM.2.1 p hp).1.symm⟩
      have hqb : (b = q.1 ∧ (if b = q.1 then q.2 else q.1) = q.2) ∨ (b = q.2 ∧ (if b = q.1 then q.2 else q.1) = q.1) := by
        rcases hbq with rfl | rfl
        · exact Or.inl ⟨rfl, if_pos rfl⟩
        · exact Or.inr ⟨rfl, if_neg (hM.2.1 q hq).1.symm⟩
      have hda' : Disjoint (φ p) (if a = p.1 then p.2 else p.1) := by
        rcases hpa with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact hsp.2.2.1.symm
        · exact hsp.2.1.symm
      have hdb' : Disjoint (if b = q.1 then q.2 else q.1) (φ q) := by
        rcases hqb with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact hsq.2.2.1
        · exact hsq.2.1
      exact match_cross_inter hM hmax hp hq hpq hsp.1 hsq.1 (by rw [hfp, hfq]; exact hne) hpa hqb hda' hdb'
    have hI1_B : ∀ u ∈ I1, ∀ w ∈ U, ∀ a ∈ B w, (u ∩ a).Nonempty := by
      intro u hu w _ a ha
      obtain ⟨huW, huN⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨_, p, hp, hap, hfp⟩ := Finset.mem_filter.mp ha
      have hne : u ≠ φ p := fun h => huN (h ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hsp := (hphi_spec p hp).2.2.2 u huW hne
      rw [Finset.inter_comm]
      rcases hap with rfl | rfl; exact hsp.1; exact hsp.2
    have hIinter : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha12 | ha3 <;> rcases Finset.mem_union.mp hb with hb12 | hb3
      · rcases Finset.mem_union.mp ha12 with ha1 | ha2 <;> rcases Finset.mem_union.mp hb12 with hb1 | hb2
        · exact hWinter a (Finset.mem_sdiff.mp ha1).1 b (Finset.mem_sdiff.mp hb1).1 hab
        · simp only [I2, Finset.mem_insert, Finset.mem_singleton] at hb2
          rcases hb2 with rfl | rfl
          · exact hI1_B a ha1 w0 hw0 b hx
          · exact hI1_B a ha1 w0 hw0 b hy
        · rw [Finset.inter_comm]
          simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2
          rcases ha2 with rfl | rfl
          · exact hI1_B b hb1 w0 hw0 a hx
          · exact hI1_B b hb1 w0 hw0 a hy
        · simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
          rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact (hab rfl).elim
          · exact hxy_inter
          · rw [Finset.inter_comm]; exact hxy_inter
          · exact (hab rfl).elim
      · obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hb3
        have hwbU : wb ∈ U := (Finset.mem_erase.mp hwb).2
        have hwb_ne : wb ≠ w0 := (Finset.mem_erase.mp hwb).1
        rcases Finset.mem_union.mp ha12 with ha1 | ha2
        · exact hI1_B a ha1 wb hwbU (z wb) (hzB wb hwb)
        · simp only [I2, Finset.mem_insert, Finset.mem_singleton] at ha2
          rcases ha2 with rfl | rfl
          · exact hcross_B w0 hw0 wb hwbU hwb_ne.symm a hx (z wb) (hzB wb hwb)
          · exact hcross_B w0 hw0 wb hwbU hwb_ne.symm a hy (z wb) (hzB wb hwb)
      · obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp ha3
        have hwaU : wa ∈ U := (Finset.mem_erase.mp hwa).2
        have hwa_ne : wa ≠ w0 := (Finset.mem_erase.mp hwa).1
        rcases Finset.mem_union.mp hb12 with hb1 | hb2
        · rw [Finset.inter_comm]; exact hI1_B b hb1 wa hwaU (z wa) (hzB wa hwa)
        · simp only [I2, Finset.mem_insert, Finset.mem_singleton] at hb2
          rcases hb2 with rfl | rfl
          · exact hcross_B wa hwaU w0 hw0 hwa_ne (z wa) (hzB wa hwa) b hx
          · exact hcross_B wa hwaU w0 hw0 hwa_ne (z wa) (hzB wa hwa) b hy
      · obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp ha3
        obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hb3
        have hwab : wa ≠ wb := fun h => hab (by rw [h])
        exact hcross_B wa (Finset.mem_erase.mp hwa).2 wb (Finset.mem_erase.mp hwb).2 hwab
          (z wa) (hzB wa hwa) (z wb) (hzB wb hwb)
    have hIcard : I.card = n := by
      have hd12_3 : Disjoint (I1 ∪ I2) I3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      dsimp only [I]
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
      have h1 : I1.card + U.card = W.card := Finset.card_sdiff_add_card_eq_card hUW
      have h2 : I2.card = 2 := Finset.card_pair hxy
      have h3 : I3.card = (U.erase w0).card := Finset.card_image_of_injOn hzinj
      have h4 : (U.erase w0).card + 1 = U.card := Finset.card_erase_add_one hw0
      omega
    have hle := hcap I hIsub hIinter
    omega
  -- Step 5: Color S0 using the |W| = n - 1 pairwise-disjoint classes {w} ∪ B w!
  let P := U.image (fun w => insert w (B w))
  have hPsub : ∀ C ∈ P, C ⊆ S0 := by
    intro C hC; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | haB
    · exact (Finset.mem_sdiff.mp (hUW hw)).1
    · exact VM_sub hM (Finset.mem_filter.mp haB).1
  have hPdisj : ∀ C ∈ P, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b := by
    intro C hC a ha b hb hab
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    rcases Finset.mem_insert.mp ha with rfl | haB <;> rcases Finset.mem_insert.mp hb with rfl | hbB
    · exact (hab rfl).elim
    · obtain ⟨_, p, hp, hbp, hfp⟩ := Finset.mem_filter.mp hbB
      rw [← hfp]; rcases hbp with rfl | rfl
      · exact (hphi_spec p hp).2.1.symm
      · exact (hphi_spec p hp).2.2.1.symm
    · obtain ⟨_, p, hp, hap, hfp⟩ := Finset.mem_filter.mp haB
      rw [← hfp]; rcases hap with rfl | rfl
      · exact (hphi_spec p hp).2.1
      · exact (hphi_spec p hp).2.2.1
    · exact hBdisj w hw a haB b hbB hab
  have hPpw : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp h2
    have hw12 : w1 ≠ w2 := fun h => hne (by subst h; rfl)
    rw [Finset.disjoint_left]; intro a ha1 ha2
    rcases Finset.mem_insert.mp ha1 with rfl | ha1B <;> rcases Finset.mem_insert.mp ha2 with heq | ha2B
    · exact hw12 heq
    · exact (Finset.mem_sdiff.mp (hUW hw1)).2 (Finset.mem_filter.mp ha2B).1
    · exact (Finset.mem_sdiff.mp (hUW hw2)).2 (heq ▸ (Finset.mem_filter.mp ha1B).1)
    · obtain ⟨_, p, hp, h1p, hfp⟩ := Finset.mem_filter.mp ha1B
      obtain ⟨_, q, hq, h2q, hfq⟩ := Finset.mem_filter.mp ha2B
      exact hw12 (hfp.symm.trans ((congrArg φ (unique_match_edge hM hp hq h1p h2q)).trans hfq))
  have hbiU : P.biUnion id = U ∪ VM M := by
    ext a; simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, ha⟩
      rcases Finset.mem_insert.mp ha with rfl | haB
      · exact Or.inl hw
      · exact Or.inr (Finset.mem_filter.mp haB).1
    · rintro (haU | haVM)
      · exact ⟨insert a (B a), ⟨a, haU, rfl⟩, Finset.mem_insert_self a _⟩
      · obtain ⟨p, hp, hap⟩ := mem_VM_iff.mp haVM
        exact ⟨insert (φ p) (B (φ p)), ⟨φ p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haVM, p, hp, hap, rfl⟩)⟩
  have hsdiff_eq : S0 \ P.biUnion id = W \ U := by
    rw [hbiU]; ext a; simp only [W, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hcard_le : (S0 \ P.biUnion id).card + P.card ≤ n := by
    rw [hsdiff_eq]
    have h1 : (W \ U).card + U.card = W.card := Finset.card_sdiff_add_card_eq_card hUW
    have h2 : P.card ≤ U.card := Finset.card_image_le
    omega
  exact not_clique_pack_coloring (by omega) S0 hbad P hPsub hPdisj hPpw hcard_le

/-- Helper: build a clique-packing contradiction from 2 or 3 explicitly given pairwise-disjoint subsets of `S0`. -/
private theorem not_pack_1 {n : ℕ} (hn : 0 < n) (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (C1 : Finset (Finset (Fin n))) (h1 : C1 ⊆ S0)
    (hd1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → Disjoint x y)
    (hsz : S0.card ≤ n + C1.card - 1) (hC1pos : 1 ≤ C1.card) : False := by
  have hs : (S0 \ C1).card + C1.card = S0.card := Finset.card_sdiff_add_card_eq_card h1
  have hbiU : ({C1} : Finset (Finset (Finset (Fin n)))).biUnion id = C1 := by ext x; simp
  refine not_clique_pack_coloring hn S0 hbad {C1} (by simp [h1]) (by simp only [Finset.mem_singleton]; rintro C rfl; exact hd1) (by simp) ?_
  rw [hbiU, Finset.card_singleton]
  omega

private theorem not_pack_2 {n : ℕ} (hn : 0 < n) (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (C1 C2 : Finset (Finset (Fin n))) (h1 : C1 ⊆ S0) (h2 : C2 ⊆ S0)
    (hd1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → Disjoint x y)
    (hd2 : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → Disjoint x y)
    (h12 : Disjoint C1 C2) (h1ne : C1.Nonempty) (h2ne : C2.Nonempty)
    (hsz : S0.card + 2 ≤ n + C1.card + C2.card) : False := by
  have hne : C1 ≠ C2 := fun h => by
    subst h; obtain ⟨x, hx⟩ := h1ne
    exact Finset.disjoint_left.mp h12 hx hx
  have hbiU : ({C1, C2} : Finset (Finset (Finset (Fin n)))).biUnion id = C1 ∪ C2 := by
    ext x; simp
  have hs : (S0 \ (C1 ∪ C2)).card + (C1 ∪ C2).card = S0.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.union_subset h1 h2)
  have hu : (C1 ∪ C2).card = C1.card + C2.card := Finset.card_union_of_disjoint h12
  refine not_clique_pack_coloring hn S0 hbad {C1, C2} ?_ ?_ ?_ ?_
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC; rcases hC with rfl | rfl <;> assumption
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC; rcases hC with rfl | rfl <;> assumption
  · intro A hA B hB hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hAB rfl).elim
    · exact h12
    · exact h12.symm
    · exact (hAB rfl).elim
  · rw [hbiU, Finset.card_pair hne]; omega

private theorem not_pack_3 {n : ℕ} (hn : 0 < n) (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (C1 C2 C3 : Finset (Finset (Fin n))) (h1 : C1 ⊆ S0) (h2 : C2 ⊆ S0) (h3 : C3 ⊆ S0)
    (hd1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → Disjoint x y)
    (hd2 : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → Disjoint x y)
    (hd3 : ∀ x ∈ C3, ∀ y ∈ C3, x ≠ y → Disjoint x y)
    (h12 : Disjoint C1 C2) (h13 : Disjoint C1 C3) (h23 : Disjoint C2 C3)
    (h1ne : C1.Nonempty) (h2ne : C2.Nonempty) (h3ne : C3.Nonempty)
    (hsz : S0.card + 3 ≤ n + C1.card + C2.card + C3.card) : False := by
  have hne12 : C1 ≠ C2 := fun h => by subst h; obtain ⟨x, hx⟩ := h1ne; exact Finset.disjoint_left.mp h12 hx hx
  have hne13 : C1 ≠ C3 := fun h => by subst h; obtain ⟨x, hx⟩ := h1ne; exact Finset.disjoint_left.mp h13 hx hx
  have hne23 : C2 ≠ C3 := fun h => by subst h; obtain ⟨x, hx⟩ := h2ne; exact Finset.disjoint_left.mp h23 hx hx
  have hbiU : ({C1, C2, C3} : Finset (Finset (Finset (Fin n)))).biUnion id = C1 ∪ (C2 ∪ C3) := by
    ext x; simp
  have hs : (S0 \ (C1 ∪ (C2 ∪ C3))).card + (C1 ∪ (C2 ∪ C3)).card = S0.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.union_subset h1 (Finset.union_subset h2 h3))
  have hu : (C1 ∪ (C2 ∪ C3)).card = C1.card + C2.card + C3.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h12, h13⟩),
      Finset.card_union_of_disjoint h23]; omega
  have hPcard : ({C1, C2, C3} : Finset (Finset (Finset (Fin n)))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  refine not_clique_pack_coloring hn S0 hbad {C1, C2, C3} ?_ ?_ ?_ ?_
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC; rcases hC with rfl | rfl | rfl <;> assumption
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC; rcases hC with rfl | rfl | rfl <;> assumption
  · intro A hA B hB hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact (hAB rfl).elim
    · exact h12
    · exact h13
    · exact h12.symm
    · exact (hAB rfl).elim
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact (hAB rfl).elim
  · rw [hbiU, hPcard]; omega

/-- **Exact Elimination of `|S0| = n + 4` (`not_S0_card_eq_n_add_4`)**:
For ANY `n ≥ 4`, ANY non-`n`-colorable `S0` with clique cap `α(H[S0]) ≤ n - 1` cannot have `S0.card = n + 4`! -/
private theorem not_S0_card_eq_n_add_4 {n : ℕ} (hn : 4 ≤ n)
    (S0 : Finset (Finset (Fin n))) (hcard4 : S0.card = n + 4)
    (hcap : ∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card) : False := by
  classical
  have hge3 : S0.card ≤ 2 * M.card + (n - 2) := max_matching_W_le_n_sub_2 (by omega) S0 hcap hbad M hM hmax
  have hle3 : M.card + n + 1 ≤ S0.card := matching_card_lt_S0_sub_n (by omega) S0 hbad M hM
  have hM3 : M.card = 3 := by omega
  let W := S0 \ VM M
  have hWcard : W.card = n - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (VM_sub hM)
    rw [VM_card hM] at h1; dsimp only [W]; omega
  have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
  obtain ⟨p1, p2, p3, h12, h13, h23, hMeq⟩ := Finset.card_eq_three.mp hM3
  have hp1 : p1 ∈ M := hMeq ▸ Finset.mem_insert_self p1 _
  have hp2 : p2 ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p2 _)
  have hp3 : p3 ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p3))
  -- For each p ∈ M, at least one endpoint intersects every w ∈ W
  have horient : ∀ p q r : Finset (Fin n) × Finset (Fin n), p ∈ M → q ∈ M → r ∈ M → p ≠ q → p ≠ r → q ≠ r →
      ∃ a b : Finset (Fin n), ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧ ∀ w ∈ W, (b ∩ w).Nonempty := by
    intro p q r hp hq hr hpq hpr hqr
    by_cases h1 : ∀ w ∈ W, (p.1 ∩ w).Nonempty
    · exact ⟨p.2, p.1, Or.inr ⟨rfl, rfl⟩, h1⟩
    · by_cases h2 : ∀ w ∈ W, (p.2 ∩ w).Nonempty
      · exact ⟨p.1, p.2, Or.inl ⟨rfl, rfl⟩, h2⟩
      · push Not at h1 h2
        obtain ⟨w1, hw1, hd1'⟩ := h1
        obtain ⟨w2, hw2, hd2'⟩ := h2
        have hd1 : Disjoint p.1 w1 := Finset.disjoint_iff_inter_eq_empty.mpr hd1'
        have hd2 : Disjoint p.2 w2 := Finset.disjoint_iff_inter_eq_empty.mpr hd2'
        have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
        subst hw12
        -- {w1, p.1, p.2} (K_3) + {q.1, q.2} (K_2) + {r.1, r.2} (K_2) saves 4!
        have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
        have hp12 := (hM.2.1 p hp).1
        have hq12 := (hM.2.1 q hq).1
        have hr12 := (hM.2.1 r hr).1
        have hwp1 : w1 ≠ p.1 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inl h⟩)
        have hwp2 : w1 ≠ p.2 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inr h⟩)
        have hc1 : ({w1, p.1, p.2} : Finset (Finset (Fin n))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwp1, hwp2]), Finset.card_pair hp12]
        have hc2 : ({q.1, q.2} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hq12
        have hc3 : ({r.1, r.2} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hr12
        have h4pq := hM.2.2 p hp q hq hpq
        have h4pr := hM.2.2 p hp r hr hpr
        have h4qr := hM.2.2 q hq r hr hqr
        exfalso
        refine not_pack_3 (by omega) S0 hbad {w1, p.1, p.2} {q.1, q.2} {r.1, r.2} ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          (by simp) (by simp) (by simp) (by omega)
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hw1).1
          · exact (Finset.mem_product.mp (hM.1 hp)).1
          · exact (Finset.mem_product.mp (hM.1 hp)).2
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_product.mp (hM.1 hq)).1
          · exact (Finset.mem_product.mp (hM.1 hq)).2
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_product.mp (hM.1 hr)).1
          · exact (Finset.mem_product.mp (hM.1 hr)).2
        · intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact hd1.symm
          · exact hd2.symm
          · exact hd1
          · exact (hxy rfl).elim
          · exact (hM.2.1 p hp).2
          · exact hd2
          · exact (hM.2.1 p hp).2.symm
          · exact (hxy rfl).elim
        · intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact (hM.2.1 q hq).2
          · exact (hM.2.1 q hq).2.symm
          · exact (hxy rfl).elim
        · intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact (hM.2.1 r hr).2
          · exact (hM.2.1 r hr).2.symm
          · exact (hxy rfl).elim
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h
          · exact hw1N (mem_VM_iff.mpr ⟨q, hq, Or.inl h⟩)
          · exact hw1N (mem_VM_iff.mpr ⟨q, hq, Or.inr h⟩)
          · exact h4pq.1 h
          · exact h4pq.2.1 h
          · exact h4pq.2.2.1 h
          · exact h4pq.2.2.2 h
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h
          · exact hw1N (mem_VM_iff.mpr ⟨r, hr, Or.inl h⟩)
          · exact hw1N (mem_VM_iff.mpr ⟨r, hr, Or.inr h⟩)
          · exact h4pr.1 h
          · exact h4pr.2.1 h
          · exact h4pr.2.2.1 h
          · exact h4pr.2.2.2 h
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact h4qr.1 h
          · exact h4qr.2.1 h
          · exact h4qr.2.2.1 h
          · exact h4qr.2.2.2 h
  obtain ⟨a1, b1, hab1, hb1W⟩ := horient p1 p2 p3 hp1 hp2 hp3 h12 h13 h23
  obtain ⟨a2, b2, hab2, hb2W⟩ := horient p2 p1 p3 hp2 hp1 hp3 h12.symm h23 h13
  obtain ⟨a3, b3, hab3, hb3W⟩ := horient p3 p1 p2 hp3 hp1 hp2 h13.symm h23.symm h12
  -- Extract pairwise distinctness and S0 membership of the 6 vertices {a1, b1, a2, b2, a3, b3}
  have hVM6 : a1 ∈ VM M ∧ b1 ∈ VM M ∧ a2 ∈ VM M ∧ b2 ∈ VM M ∧ a3 ∈ VM M ∧ b3 ∈ VM M := by
    refine ⟨mem_VM_iff.mpr ⟨p1, hp1, ?_⟩, mem_VM_iff.mpr ⟨p1, hp1, ?_⟩,
            mem_VM_iff.mpr ⟨p2, hp2, ?_⟩, mem_VM_iff.mpr ⟨p2, hp2, ?_⟩,
            mem_VM_iff.mpr ⟨p3, hp3, ?_⟩, mem_VM_iff.mpr ⟨p3, hp3, ?_⟩⟩
    · rcases hab1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    · rcases hab1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr rfl; exact Or.inl rfl
    · rcases hab2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    · rcases hab2 with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr rfl; exact Or.inl rfl
    · rcases hab3 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
    · rcases hab3 with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inr rfl; exact Or.inl rfl
  have hne_of_diff_p : ∀ {p q : Finset (Fin n) × Finset (Fin n)}, p ∈ M → q ∈ M → p ≠ q →
      ∀ {x y}, (x = p.1 ∨ x = p.2) → (y = q.1 ∨ y = q.2) → x ≠ y := by
    intro p q hp hq hpq x y hx hy
    have h4 := hM.2.2 p hp q hq hpq
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
  have ha1p : a1 = p1.1 ∨ a1 = p1.2 := hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb1p : b1 = p1.1 ∨ b1 = p1.2 := hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha2p : a2 = p2.1 ∨ a2 = p2.2 := hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb2p : b2 = p2.1 ∨ b2 = p2.2 := hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha3p : a3 = p3.1 ∨ a3 = p3.2 := hab3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb3p : b3 = p3.1 ∨ b3 = p3.2 := hab3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha1b1 : a1 ≠ b1 := by rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p1 hp1).1; exact (hM.2.1 p1 hp1).1.symm
  have ha2b2 : a2 ≠ b2 := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p2 hp2).1; exact (hM.2.1 p2 hp2).1.symm
  have ha3b3 : a3 ≠ b3 := by rcases hab3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p3 hp3).1; exact (hM.2.1 p3 hp3).1.symm
  have ha1a2 : a1 ≠ a2 := hne_of_diff_p hp1 hp2 h12 ha1p ha2p
  have ha1a3 : a1 ≠ a3 := hne_of_diff_p hp1 hp3 h13 ha1p ha3p
  have ha2a3 : a2 ≠ a3 := hne_of_diff_p hp2 hp3 h23 ha2p ha3p
  have hb1b2 : b1 ≠ b2 := hne_of_diff_p hp1 hp2 h12 hb1p hb2p
  have hb1b3 : b1 ≠ b3 := hne_of_diff_p hp1 hp3 h13 hb1p hb3p
  have hb2b3 : b2 ≠ b3 := hne_of_diff_p hp2 hp3 h23 hb2p hb3p
  have ha1b2 : a1 ≠ b2 := hne_of_diff_p hp1 hp2 h12 ha1p hb2p
  have ha1b3 : a1 ≠ b3 := hne_of_diff_p hp1 hp3 h13 ha1p hb3p
  have ha2b1 : a2 ≠ b1 := hne_of_diff_p hp2 hp1 h12.symm ha2p hb1p
  have ha2b3 : a2 ≠ b3 := hne_of_diff_p hp2 hp3 h23 ha2p hb3p
  have ha3b1 : a3 ≠ b1 := hne_of_diff_p hp3 hp1 h13.symm ha3p hb1p
  have ha3b2 : a3 ≠ b2 := hne_of_diff_p hp3 hp2 h23.symm ha3p hb2p
  -- Key lemma: ANY two distinct x, y ∈ VM M that both intersect all of W MUST be disjoint!
  have hallW_disj : ∀ x ∈ VM M, ∀ y ∈ VM M, x ≠ y →
      (∀ w ∈ W, (x ∩ w).Nonempty) → (∀ w ∈ W, (y ∩ w).Nonempty) → Disjoint x y := by
    intro x hx y hy hxy hxW hyW
    by_contra hnot
    have hxy_int : (x ∩ y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
    have hxN : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hx
    have hyN : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hy
    let I := insert x (insert y W)
    have hIsub : I ⊆ S0 := Finset.insert_subset (VM_sub hM hx) (Finset.insert_subset (VM_sub hM hy) Finset.sdiff_subset)
    have hIint : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (u ∩ v).Nonempty := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact (huv rfl).elim
      · rcases Finset.mem_insert.mp hv1 with rfl | hvW; exact hxy_int; exact hxW v hvW
      · rcases Finset.mem_insert.mp hu1 with rfl | huW
        · rw [Finset.inter_comm]; exact hxy_int
        · rw [Finset.inter_comm]; exact hxW u huW
      · rcases Finset.mem_insert.mp hu1 with rfl | huW <;> rcases Finset.mem_insert.mp hv1 with rfl | hvW
        · exact (huv rfl).elim
        · exact hyW v hvW
        · rw [Finset.inter_comm]; exact hyW u huW
        · exact hWinter u huW v hvW huv
    have hIcard : I.card = n := by
      dsimp only [I]
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxN]), Finset.card_insert_of_notMem hyN]
      omega
    have hle := hcap I hIsub hIint
    omega
  -- Helper for Case A: two of {a1, a2, a3} intersect all of W -> K_5 on {u, v, b1, b2, b3}!
  have case_two_zero : ∀ u v : Finset (Fin n),
      u ∈ VM M → v ∈ VM M → u ≠ v →
      u ≠ b1 → u ≠ b2 → u ≠ b3 → v ≠ b1 → v ≠ b2 → v ≠ b3 →
      (∀ w ∈ W, (u ∩ w).Nonempty) → (∀ w ∈ W, (v ∩ w).Nonempty) → False := by
    intro u v hu hv huv hub1 hub2 hub3 hvb1 hvb2 hvb3 huW hvW
    let C5 : Finset (Finset (Fin n)) := {u, v, b1, b2, b3}
    have hC5sub : C5 ⊆ S0 := by
      intro x hx; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact VM_sub hM hu
      · exact VM_sub hM hv
      · exact VM_sub hM hVM6.2.1
      · exact VM_sub hM hVM6.2.2.2.1
      · exact VM_sub hM hVM6.2.2.2.2.2
    have hC5disj : ∀ x ∈ C5, ∀ y ∈ C5, x ≠ y → Disjoint x y := by
      have hall : ∀ x ∈ C5, x ∈ VM M ∧ ∀ w ∈ W, (x ∩ w).Nonempty := by
        intro x hx; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hu, huW⟩
        · exact ⟨hv, hvW⟩
        · exact ⟨hVM6.2.1, hb1W⟩
        · exact ⟨hVM6.2.2.2.1, hb2W⟩
        · exact ⟨hVM6.2.2.2.2.2, hb3W⟩
      exact fun x hx y hy hxy => hallW_disj x (hall x hx).1 y (hall y hy).1 hxy (hall x hx).2 (hall y hy).2
    have hC5card : C5.card = 5 := by
      dsimp only [C5]
      rw [Finset.card_insert_of_notMem (by simp [huv, hub1, hub2, hub3]),
          Finset.card_insert_of_notMem (by simp [hvb1, hvb2, hvb3]),
          Finset.card_insert_of_notMem (by simp [hb1b2, hb1b3]),
          Finset.card_pair hb2b3]
    exact not_pack_1 (by omega) S0 hbad C5 hC5sub hC5disj (by omega) (by omega)
  -- Helper for Case B: two of {a1, a2, a3} have disjoint vertices in W, and third is ak!
  have case_two_hit : ∀ u v z : Finset (Fin n),
      u ∈ VM M → v ∈ VM M → z ∈ VM M →
      u ≠ v → u ≠ z → v ≠ z →
      u ≠ b1 → u ≠ b2 → u ≠ b3 →
      v ≠ b1 → v ≠ b2 → v ≠ b3 →
      z ≠ b1 → z ≠ b2 → z ≠ b3 →
      (∃ w ∈ W, Disjoint u w) → (∃ w ∈ W, Disjoint v w) → False := by
    intro u v z hu hv hz huv huz hvz hub1 hub2 hub3 hvb1 hvb2 hvb3 hzb1 hzb2 hzb3 ⟨w1, hw1, hdu1⟩ ⟨w2, hw2, hdv2⟩
    let B3 : Finset (Finset (Fin n)) := {b1, b2, b3}
    have hB3sub : B3 ⊆ S0 := by
      intro x hx; simp only [B3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact VM_sub hM hVM6.2.1
      · exact VM_sub hM hVM6.2.2.2.1
      · exact VM_sub hM hVM6.2.2.2.2.2
    have hB3disj : ∀ x ∈ B3, ∀ y ∈ B3, x ≠ y → Disjoint x y := by
      have hall : ∀ x ∈ B3, x ∈ VM M ∧ ∀ w ∈ W, (x ∩ w).Nonempty := by
        intro x hx; simp only [B3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hVM6.2.1, hb1W⟩
        · exact ⟨hVM6.2.2.2.1, hb2W⟩
        · exact ⟨hVM6.2.2.2.2.2, hb3W⟩
      exact fun x hx y hy hxy => hallW_disj x (hall x hx).1 y (hall y hy).1 hxy (hall x hx).2 (hall y hy).2
    have hB3card : B3.card = 3 := by
      dsimp only [B3]; rw [Finset.card_insert_of_notMem (by simp [hb1b2, hb1b3]), Finset.card_pair hb2b3]
    have hK3_2K2 : ∀ (x y wx wy : Finset (Fin n)),
        x ∈ VM M → y ∈ VM M → x ≠ y →
        x ≠ b1 → x ≠ b2 → x ≠ b3 → y ≠ b1 → y ≠ b2 → y ≠ b3 →
        wx ∈ W → wy ∈ W → wx ≠ wy → Disjoint x wx → Disjoint y wy → False := by
      intro x y wx wy hx hy hxy hxb1 hxb2 hxb3 hyb1 hyb2 hyb3 hwx hwy hwxy hdx hdy
      have hwxN : wx ∉ VM M := (Finset.mem_sdiff.mp hwx).2
      have hwyN : wy ∉ VM M := (Finset.mem_sdiff.mp hwy).2
      have hxwx : x ≠ wx := fun h => hwxN (h ▸ hx)
      have hywy : y ≠ wy := fun h => hwyN (h ▸ hy)
      have h12' : Disjoint B3 {x, wx} := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [B3, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h
        · exact hxb1 h.symm
        · exact hwxN (h ▸ hVM6.2.1)
        · exact hxb2 h.symm
        · exact hwxN (h ▸ hVM6.2.2.2.1)
        · exact hxb3 h.symm
        · exact hwxN (h ▸ hVM6.2.2.2.2.2)
      have h13' : Disjoint B3 {y, wy} := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [B3, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h
        · exact hyb1 h.symm
        · exact hwyN (h ▸ hVM6.2.1)
        · exact hyb2 h.symm
        · exact hwyN (h ▸ hVM6.2.2.2.1)
        · exact hyb3 h.symm
        · exact hwyN (h ▸ hVM6.2.2.2.2.2)
      have h23' : Disjoint ({x, wx} : Finset (Finset (Fin n))) {y, wy} := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl <;> rcases ht2 with h | h
        · exact hxy h
        · exact hwyN (h ▸ hx)
        · exact hwxN (h.symm ▸ hy)
        · exact hwxy h
      have hc2 : ({x, wx} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hxwx
      have hc3 : ({y, wy} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hywy
      refine not_pack_3 (by omega) S0 hbad B3 {x, wx} {y, wy} hB3sub ?_ ?_ hB3disj ?_ ?_ h12' h13' h23'
        (by simp [B3]) (by simp) (by simp) (by omega)
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact VM_sub hM hx; exact (Finset.mem_sdiff.mp hwx).1
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact VM_sub hM hy; exact (Finset.mem_sdiff.mp hwy).1
      · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hdx
        · exact hdx.symm
        · exact (hab rfl).elim
      · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hdy
        · exact hdy.symm
        · exact (hab rfl).elim
    by_cases hw12 : w1 = w2
    · subst hw12
      -- Both u and v are disjoint from w1; neither can be disjoint from any w' ∈ W.erase w1
      have hu_other : ∀ w' ∈ W.erase w1, (u ∩ w').Nonempty := fun w' hw' => by
        by_contra hnot
        exact hK3_2K2 u v w' w1 hu hv huv hub1 hub2 hub3 hvb1 hvb2 hvb3
          (Finset.mem_erase.mp hw').2 hw1 (Finset.mem_erase.mp hw').1
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) hdv2
      have hv_other : ∀ w' ∈ W.erase w1, (v ∩ w').Nonempty := fun w' hw' => by
        by_contra hnot
        exact hK3_2K2 u v w1 w' hu hv huv hub1 hub2 hub3 hvb1 hvb2 hvb3
          hw1 (Finset.mem_erase.mp hw').2 (Finset.mem_erase.mp hw').1.symm
          hdu1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
      have hK3_K3 : ∀ (x y : Finset (Fin n)), x ∈ VM M → y ∈ VM M → x ≠ y →
          x ≠ b1 → x ≠ b2 → x ≠ b3 → y ≠ b1 → y ≠ b2 → y ≠ b3 →
          Disjoint x w1 → Disjoint y w1 → Disjoint x y → False := by
        intro x y hx hy hxy hxb1 hxb2 hxb3 hyb1 hyb2 hyb3 hdx hdy hdxy
        have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
        have hwx : w1 ≠ x := fun h => hw1N (h ▸ hx)
        have hwy : w1 ≠ y := fun h => hw1N (h ▸ hy)
        have hc2 : ({w1, x, y} : Finset (Finset (Fin n))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwx, hwy]), Finset.card_pair hxy]
        have h12' : Disjoint B3 {w1, x, y} := by
          rw [Finset.disjoint_left]; intro t ht1 ht2
          simp only [B3, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
          rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h
          · exact hw1N (h ▸ hVM6.2.1)
          · exact hxb1 h.symm
          · exact hyb1 h.symm
          · exact hw1N (h ▸ hVM6.2.2.2.1)
          · exact hxb2 h.symm
          · exact hyb2 h.symm
          · exact hw1N (h ▸ hVM6.2.2.2.2.2)
          · exact hxb3 h.symm
          · exact hyb3 h.symm
        refine not_pack_2 (by omega) S0 hbad B3 {w1, x, y} hB3sub ?_ hB3disj ?_ h12' (by simp [B3]) (by simp) (by omega)
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hw1).1
          · exact VM_sub hM hx
          · exact VM_sub hM hy
        · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact hdx.symm
          · exact hdy.symm
          · exact hdx
          · exact (hab rfl).elim
          · exact hdxy
          · exact hdy
          · exact hdxy.symm
          · exact (hab rfl).elim
      have huv_int : (u ∩ v).Nonempty := by
        by_contra hnot
        exact hK3_K3 u v hu hv huv hub1 hub2 hub3 hvb1 hvb2 hvb3 hdu1 hdv2
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
      -- Now check z against W.erase w1
      by_cases hz_other : ∀ w' ∈ W.erase w1, (z ∩ w').Nonempty
      · by_cases hzw1 : Disjoint z w1
        · have hzu_int : (z ∩ u).Nonempty := by
            by_contra hnot
            exact hK3_K3 z u hz hu huz.symm hzb1 hzb2 hzb3 hub1 hub2 hub3 hzw1 hdu1
              (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
          have hzv_int : (z ∩ v).Nonempty := by
            by_contra hnot
            exact hK3_K3 z v hz hv hvz.symm hzb1 hzb2 hzb3 hvb1 hvb2 hvb3 hzw1 hdv2
              (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
          -- (W.erase w1) ∪ {u, v, z} is pairwise-intersecting of size (n - 3) + 3 = n!
          let W' := W.erase w1
          have hW'card : W'.card = n - 3 := by
            have := Finset.card_erase_add_one hw1; dsimp only [W']; omega
          have huN : u ∉ W' := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hu
          have hvN : v ∉ W' := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hv
          have hzN : z ∉ W' := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hz
          let I := insert u (insert v (insert z W'))
          have hIsub : I ⊆ S0 := Finset.insert_subset (VM_sub hM hu)
            (Finset.insert_subset (VM_sub hM hv) (Finset.insert_subset (VM_sub hM hz)
              ((Finset.erase_subset _ _).trans Finset.sdiff_subset)))
          have hIint : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty := by
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
            · exact (hab rfl).elim
            · rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact huv_int
              · rcases Finset.mem_insert.mp hb2 with rfl | hbW
                · rw [Finset.inter_comm]; exact hzu_int
                · exact hu_other b hbW
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · rw [Finset.inter_comm]; exact huv_int
              · rcases Finset.mem_insert.mp ha2 with rfl | haW
                · exact hzu_int
                · rw [Finset.inter_comm]; exact hu_other a haW
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;> rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact (hab rfl).elim
              · rcases Finset.mem_insert.mp hb2 with rfl | hbW
                · rw [Finset.inter_comm]; exact hzv_int
                · exact hv_other b hbW
              · rcases Finset.mem_insert.mp ha2 with rfl | haW
                · exact hzv_int
                · rw [Finset.inter_comm]; exact hv_other a haW
              · rcases Finset.mem_insert.mp ha2 with rfl | haW <;> rcases Finset.mem_insert.mp hb2 with rfl | hbW
                · exact (hab rfl).elim
                · exact hz_other b hbW
                · rw [Finset.inter_comm]; exact hz_other a haW
                · exact hWinter a (Finset.mem_erase.mp haW).2 b (Finset.mem_erase.mp hbW).2 hab
          have hIcard : I.card = n := by
            dsimp only [I]
            rw [Finset.card_insert_of_notMem (by simp [huv, huz, huN]),
                Finset.card_insert_of_notMem (by simp [hvz, hvN]),
                Finset.card_insert_of_notMem hzN]
            omega
          have hle := hcap I hIsub hIint
          omega
        · -- z intersects w1 as well, so z intersects ALL of W -> {z, b1, b2, b3} (K_4) + {u, w1} (K_2)!
          have hzW : ∀ w ∈ W, (z ∩ w).Nonempty := fun w hw => by
            by_cases hww1 : w = w1
            · subst hww1; exact Finset.not_disjoint_iff_nonempty_inter.mp hzw1
            · exact hz_other w (Finset.mem_erase.mpr ⟨hww1, hw⟩)
          let C4 : Finset (Finset (Fin n)) := {z, b1, b2, b3}
          have hC4sub : C4 ⊆ S0 := Finset.insert_subset (VM_sub hM hz) hB3sub
          have hC4disj : ∀ x ∈ C4, ∀ y ∈ C4, x ≠ y → Disjoint x y := by
            have hall : ∀ x ∈ C4, x ∈ VM M ∧ ∀ w ∈ W, (x ∩ w).Nonempty := by
              intro x hx; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨hz, hzW⟩
              · exact ⟨hVM6.2.1, hb1W⟩
              · exact ⟨hVM6.2.2.2.1, hb2W⟩
              · exact ⟨hVM6.2.2.2.2.2, hb3W⟩
            exact fun x hx y hy hxy => hallW_disj x (hall x hx).1 y (hall y hy).1 hxy (hall x hx).2 (hall y hy).2
          have hC4card : C4.card = 4 := by
            dsimp only [C4]
            rw [Finset.card_insert_of_notMem (by simp [hzb1, hzb2, hzb3]),
                Finset.card_insert_of_notMem (by simp [hb1b2, hb1b3]),
                Finset.card_pair hb2b3]
          have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
          have huw1 : u ≠ w1 := fun h => hw1N (h ▸ hu)
          have hc2 : ({u, w1} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair huw1
          have h12' : Disjoint C4 {u, w1} := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [C4, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
            rcases ht1 with rfl | rfl | rfl | rfl <;> rcases ht2 with h | h
            · exact huz h.symm
            · exact hw1N (h ▸ hz)
            · exact hub1 h.symm
            · exact hw1N (h ▸ hVM6.2.1)
            · exact hub2 h.symm
            · exact hw1N (h ▸ hVM6.2.2.2.1)
            · exact hub3 h.symm
            · exact hw1N (h ▸ hVM6.2.2.2.2.2)
          refine not_pack_2 (by omega) S0 hbad C4 {u, w1} hC4sub ?_ hC4disj ?_ h12' (by simp [C4]) (by simp) (by omega)
          · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl; exact VM_sub hM hu; exact (Finset.mem_sdiff.mp hw1).1
          · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hdu1
            · exact hdu1.symm
            · exact (hab rfl).elim
      · push Not at hz_other
        obtain ⟨w', hw', hdz'⟩ := hz_other
        exact hK3_2K2 u z w1 w' hu hz huz hub1 hub2 hub3 hzb1 hzb2 hzb3
          hw1 (Finset.mem_erase.mp hw').2 (Finset.mem_erase.mp hw').1.symm
          hdu1 (Finset.disjoint_iff_inter_eq_empty.mpr hdz')
    · exact hK3_2K2 u v w1 w2 hu hv huv hub1 hub2 hub3 hvb1 hvb2 hvb3 hw1 hw2 hw12 hdu1 hdv2
  -- Pigeonhole on the 3 booleans (∃ w ∈ W, Disjoint a_i w): either ≥ 2 hit W or ≥ 2 miss W!
  by_cases h1 : ∃ w ∈ W, Disjoint a1 w
  · by_cases h2 : ∃ w ∈ W, Disjoint a2 w
    · exact case_two_hit a1 a2 a3 hVM6.1 hVM6.2.2.1 hVM6.2.2.2.2.1 ha1a2 ha1a3 ha2a3
        ha1b1 ha1b2 ha1b3 ha2b1 ha2b2 ha2b3 ha3b1 ha3b2 ha3b3 h1 h2
    · by_cases h3 : ∃ w ∈ W, Disjoint a3 w
      · exact case_two_hit a1 a3 a2 hVM6.1 hVM6.2.2.2.2.1 hVM6.2.2.1 ha1a3 ha1a2 ha2a3.symm
          ha1b1 ha1b2 ha1b3 ha3b1 ha3b2 ha3b3 ha2b1 ha2b2 ha2b3 h1 h3
      · push Not at h2 h3
        exact case_two_zero a2 a3 hVM6.2.2.1 hVM6.2.2.2.2.1 ha2a3 ha2b1 ha2b2 ha2b3 ha3b1 ha3b2 ha3b3
          (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h2 w hw))
          (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h3 w hw))
  · by_cases h2 : ∃ w ∈ W, Disjoint a2 w
    · by_cases h3 : ∃ w ∈ W, Disjoint a3 w
      · exact case_two_hit a2 a3 a1 hVM6.2.2.1 hVM6.2.2.2.2.1 hVM6.1 ha2a3 ha1a2.symm ha1a3.symm
          ha2b1 ha2b2 ha2b3 ha3b1 ha3b2 ha3b3 ha1b1 ha1b2 ha1b3 h2 h3
      · push Not at h1 h3
        exact case_two_zero a1 a3 hVM6.1 hVM6.2.2.2.2.1 ha1a3 ha1b1 ha1b2 ha1b3 ha3b1 ha3b2 ha3b3
          (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h1 w hw))
          (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h3 w hw))
    · push Not at h1 h2
      exact case_two_zero a1 a2 hVM6.1 hVM6.2.2.1 ha1a2 ha1b1 ha1b2 ha1b3 ha2b1 ha2b2 ha2b3
        (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h1 w hw))
        (fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (h2 w hw))

/-- **Bondy-Boppana-Siegel Kernel-Perfect Orientation Obstruction on `L(S0)` (`not_kp_orientation_S0`)**:
If `L(S0)` admits a kernel-perfect orientation `D` with `outdeg_D(a) < n` for all `a ∈ S0`, then
`S0` is `n`-colorable, contradicting `¬ col S0`! -/
private theorem not_kp_orientation_S0 {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (D : Finset (Fin n) → Finset (Fin n) → Prop)
    (hkp : ∀ S ⊆ S0, S.Nonempty → ∃ K ⊆ S,
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧
      ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y)
    (hout : ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < n) : False := by
  have hlist : ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < (Finset.univ : Finset (Fin n)).card := by
    intro a ha; rw [Finset.card_univ, Fintype.card_fin]; exact hout a ha
  obtain ⟨c, _, hcprop⟩ := color_from_kernel_perfect hn S0 D hkp (fun _ => Finset.univ) hlist
  exact hbad ⟨c, hcprop⟩

end E19TargetAS0Wave7


open Finset E19TargetAS0Wave7 in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n L hn_min
  rintro ⟨S0, _, hcap, hbad, M, hM, hmax, hdisj⟩
  exfalso
  rcases hdisj with h4 | hgt | hle | ⟨D, hkp, hout⟩
  · exact not_S0_card_eq_n_add_4 (by omega) S0 h4 hcap hbad M hM hmax
  · have hle2 := max_matching_W_le_n_sub_2 (by omega) S0 hcap hbad M hM hmax
    omega
  · have hlt := matching_card_lt_S0_sub_n (by omega) S0 hbad M hM
    omega
  · exact not_kp_orientation_S0 (by omega) S0 hbad D hkp hout
