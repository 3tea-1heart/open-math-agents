import OMAReductions.R_opg_double_critical_graph_conjecture_R3_H2_R1

namespace DCSmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type} (G : SimpleGraph V)

noncomputable def U (O : Finset V) (x y : V) : Finset V :=
  O.filter (fun v => ¬ G.Adj x v ∨ ¬ G.Adj y v)

lemma U_bound [Fintype V] {k : ℕ} (I : Finset V) (hI : G.IsClique I)
    (hs : ∀ x y, G.Adj x y → k < Nat.card {z : V // G.Adj x z ∧ G.Adj z y})
    {x y : V} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    (U G (univ \ I) x y).card + k + 3 ≤ Fintype.card V := by
  have h := hs x y (hI hx hy hxy)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  set C := univ.filter (fun z => G.Adj x z ∧ G.Adj z y)
  have hd : Disjoint C (U G (univ \ I) x y) := by
    rw [Finset.disjoint_left]
    intro z hz hu
    simp only [C, mem_filter, mem_univ, true_and] at hz
    simp only [U, mem_filter] at hu
    rcases hu.2 with h1 | h1
    · exact h1 hz.1
    · exact h1 hz.2.symm
  have hsub : C ∪ U G (univ \ I) x y ⊆ (univ.erase x).erase y := by
    intro z hz
    simp only [mem_erase, mem_univ, and_true]
    rcases mem_union.mp hz with hz | hz
    · simp only [C, mem_filter, mem_univ, true_and] at hz
      exact ⟨hz.2.ne, hz.1.ne.symm⟩
    · simp only [U, mem_filter, mem_sdiff, mem_univ, true_and] at hz
      exact ⟨fun e => hz.1 (e ▸ hy), fun e => hz.1 (e ▸ hx)⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd, card_erase_of_mem (by simp [hxy.symm]),
    card_erase_of_mem (mem_univ x), card_univ] at hc
  have h2 : 2 ≤ Fintype.card V := by
    have : ({x, y} : Finset V).card = 2 := card_pair hxy
    rw [← this]; exact card_le_univ _
  omega

lemma swap (I O : Finset V) :
    ∑ p ∈ I.offDiag, (U G O p.1 p.2).card =
      ∑ v ∈ O, (I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v)).card := by
  simp only [U, card_filter]
  exact Finset.sum_comm

lemma touch (I : Finset V) {x : V} (hx : x ∈ I) (v : V) (hv : ¬ G.Adj x v) :
    2 * (I.card - 1) ≤ (I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v)).card := by
  have h1 : ((I.erase x).image (fun y => (x, y))) ⊆
      I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v) := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    rw [mem_erase] at hy
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy.2, hy.1.symm⟩, Or.inl hv⟩
  have h2 : ((I.erase x).image (fun y => (y, x))) ⊆
      I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v) := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    rw [mem_erase] at hy
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy.2, hx, hy.1⟩, Or.inr hv⟩
  have hd : Disjoint ((I.erase x).image (fun y => (x, y))) ((I.erase x).image (fun y => (y, x))) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, e⟩ := mem_image.mp hq
    simp only [Prod.mk.injEq] at e
    exact (mem_erase.mp hz).1 e.1
  have := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b e => (Prod.mk.inj e).2),
    card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1), card_erase_of_mem hx] at this
  omega

lemma touch2 (I : Finset V) (hm : 3 ≤ I.card) {x x' : V} (hx : x ∈ I) (hx' : x' ∈ I)
    (hne : x ≠ x') (v : V) (hv : ¬ G.Adj x v) (hv' : ¬ G.Adj x' v) :
    2 * (I.card - 1) < (I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v)).card := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ I, y ≠ x ∧ y ≠ x' := by
    by_contra h
    push Not at h
    have : I ⊆ {x, x'} := fun z hz => by
      by_cases e : z = x
      · simp [e]
      · simp [h z hz e]
    have := (card_le_card this).trans card_le_two
    omega
  let S := (I.erase x).image (fun y => (x, y)) ∪ (I.erase x).image (fun y => (y, x))
  have hS : S ⊆ I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v) := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      rw [mem_erase] at hz
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hz.2, hz.1.symm⟩, Or.inl hv⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      rw [mem_erase] at hz
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hz.2, hx, hz.1⟩, Or.inr hv⟩
  have hd : Disjoint ((I.erase x).image (fun y => (x, y))) ((I.erase x).image (fun y => (y, x))) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hw, e⟩ := mem_image.mp hq
    simp only [Prod.mk.injEq] at e
    exact (mem_erase.mp hw).1 e.1
  have hc : S.card = 2 * (I.card - 1) := by
    simp only [S]
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b e => (Prod.mk.inj e).2),
      card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1), card_erase_of_mem hx]
    omega
  have hn : (x', y) ∉ S := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨z, _, e⟩ := mem_image.mp h
      exact hne (Prod.mk.inj e).1
    · obtain ⟨z, _, e⟩ := mem_image.mp h
      exact hyx.1 (Prod.mk.inj e).2.symm
  have hm' : (x', y) ∈ I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v) :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx', hy, hyx.2.symm⟩, Or.inl hv'⟩
  have := card_le_card (insert_subset hm' hS)
  rw [card_insert_of_notMem hn, hc] at this
  omega

end DCSmall

open SimpleGraph Finset DCSmall in
open scoped Classical in
theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R3_H2_R1.H1 := by
  intro V _ G k hn _ hchi hfree _ hs
  classical
  have gap : ¬ G.Colorable (k + 1) := by
    intro c
    have h := c.chromaticNumber_le
    rw [hchi] at h
    have e : (↑k : ℕ∞) + 2 = ↑(k + 2 : ℕ) := by simp
    rw [e] at h
    exact Nat.not_succ_le_self (k + 1) (ENat.natCast_le_natCast.mp h)
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    by_contra h
    push Not at h
    exact gap ((Coloring.mk (G := G) (fun _ => ()) (fun e => (h _ _ e).elim)).colorable.mono
      (by simp))
  obtain ⟨I, hIm, hmax⟩ := Finset.exists_max_image
    ((univ : Finset V).powerset.filter (fun I : Finset V => G.IsClique I)) card
    ⟨{a, b}, by
      simp only [mem_filter, mem_powerset, subset_univ, true_and, coe_pair]
      exact isClique_pair.mpr (fun _ => hab)⟩
  have hI : G.IsClique I := (mem_filter.mp hIm).2
  have hm2 : 2 ≤ I.card := by
    have := hmax {a, b} (by
      simp only [mem_filter, mem_powerset, subset_univ, true_and, coe_pair]
      exact isClique_pair.mpr (fun _ => hab))
    rwa [card_pair hab.ne] at this
  have hmk : I.card ≤ k := by
    by_contra h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show k + 1 ≤ I.card by omega)
    exact hfree (t := T) ⟨hI.subset (coe_subset.mpr hT), hTc⟩
  set O := (univ : Finset V) \ I with hO
  have hOc : O.card + I.card = Fintype.card V := by
    rw [hO, card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ I; omega
  have hout : ∀ v ∈ O, ∃ x ∈ I, ¬ G.Adj x v := by
    intro v hv
    have hvI : v ∉ I := (mem_sdiff.mp hv).2
    by_contra h
    push Not at h
    have hc : G.IsClique (insert v I : Finset V) := by
      rw [coe_insert, isClique_insert]
      exact ⟨hI, fun x hx _ => (h x hx).symm⟩
    have := hmax (insert v I) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hc⟩)
    rw [card_insert_of_notMem hvI] at this
    omega
  have hP : I.offDiag.card = I.card * (I.card - 1) := by
    rw [offDiag_card, Nat.mul_sub_one]
  have hub : ∀ p ∈ I.offDiag, (U G O p.1 p.2).card + (k + 3) ≤ Fintype.card V := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
    have := U_bound G I hI hs h1 h2 h3
    rw [← hO] at this
    omega
  have hup := sum_le_sum hub
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hP] at hup
  have hlow : ∀ v ∈ O, 2 * (I.card - 1) ≤
      (I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v)).card := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := hout v hv
    exact touch G I hx v hxv
  have hlo := sum_le_sum hlow
  rw [sum_const, smul_eq_mul, ← swap] at hlo
  set n := Fintype.card V
  set m := I.card
  set S := ∑ p ∈ I.offDiag, (U G O p.1 p.2).card
  have key : 2 * O.card + m * (k + 3) ≤ m * n := by
    have : (m - 1) * (2 * O.card + m * (k + 3)) ≤ (m - 1) * (m * n) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hk3 : k + 3 ≤ n := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < I.card by omega)
    have := U_bound G I hI hs hx hy hxy
    omega
  have hcase : n = 10 ∧ m = k ∧ (k = 4 ∨ k = 5) := by
    have hkn : k ≤ n := by omega
    interval_cases n <;> interval_cases k <;> interval_cases m <;> omega
  obtain ⟨hn10, hmk', hk45⟩ := hcase
  have heq : 2 * O.card + m * (k + 3) = m * n := by
    rw [hmk']; rcases hk45 with h | h <;> subst h <;> omega
  have hS1 : S = O.card * (2 * (m - 1)) := by
    have : O.card * (2 * (m - 1)) + m * (m - 1) * (k + 3) = m * (m - 1) * n := by
      nlinarith
    omega
  have hS2 : S + m * (m - 1) * (k + 3) = m * (m - 1) * n := by
    rw [hS1]; nlinarith
  have hfull : ∀ p ∈ I.offDiag, (U G O p.1 p.2).card + (k + 3) = n := by
    have := (sum_eq_sum_iff_of_le hub).mp (by
      rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hP]; exact hS2)
    exact this
  have hone : ∀ v ∈ O, (I.offDiag.filter (fun p => ¬ G.Adj p.1 v ∨ ¬ G.Adj p.2 v)).card =
      2 * (m - 1) := by
    have := (sum_eq_sum_iff_of_le hlow).mp (by
      rw [sum_const, smul_eq_mul, ← swap]; exact hS1.symm)
    exact fun v hv => (this v hv).symm
  have uniq : ∀ v ∈ O, ∀ x ∈ I, ∀ x' ∈ I, ¬ G.Adj x v → ¬ G.Adj x' v → x = x' := by
    intro v hv x hx x' hx' h1 h2
    by_contra hne
    have := touch2 G I (by omega) hx hx' hne v h1 h2
    rw [hone v hv] at this
    omega
  let B := fun x => O.filter (fun v => ¬ G.Adj x v)
  have hB : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (B x).card + (B y).card + (k + 3) = n := by
    intro x hx y hy hxy
    have e : U G O x y = B x ∪ B y := by
      ext v; simp only [U, B, mem_union, mem_filter]; tauto
    have hd : Disjoint (B x) (B y) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [B, mem_filter] at h1 h2
      exact hxy (uniq v h1.1 x hx y hy h1.2 h2.2)
    have := hfull (x, y) (mem_offDiag.mpr ⟨hx, hy, hxy⟩)
    simp only at this
    rwa [e, card_union_of_disjoint hd] at this
  have hall : ∀ x ∈ I, 2 * (B x).card + (k + 3) = n := by
    intro x hx
    obtain ⟨y, hy⟩ : (I.erase x).Nonempty := by
      rw [← card_pos, card_erase_of_mem hx]; omega
    obtain ⟨z, hz⟩ : ((I.erase x).erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem hy, card_erase_of_mem hx]; omega
    obtain ⟨hyx, hyI⟩ := mem_erase.mp hy
    obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx, hzI⟩ := mem_erase.mp hz'
    have h1 := hB x hx y hyI hyx.symm
    have h2 := hB x hx z hzI hzx.symm
    have h3 := hB y hyI z hzI hzy.symm
    omega
  rcases hk45 with rfl | rfl
  · obtain ⟨x, hx⟩ : I.Nonempty := card_pos.mp (by omega)
    have := hall x hx
    omega
  · let f : V → I := fun v =>
      if hv : v ∈ I then ⟨v, hv⟩ else
        ⟨(hout v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)).choose,
          (hout v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)).choose_spec.1⟩
    have hfI : ∀ v (hv : v ∈ I), (f v).val = v := fun v hv => by simp [f, hv]
    have hfO : ∀ v (hv : v ∉ I), ¬ G.Adj (f v).val v := fun v hv => by
      simp only [f, hv, dif_neg, not_false_eq_true]
      exact (hout v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)).choose_spec.2
    have proper : ∀ {u v}, G.Adj u v → f u ≠ f v := by
      intro u v e eq
      have eq' : (f u).val = (f v).val := congrArg Subtype.val eq
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · rw [hfI u hu, hfI v hv] at eq'; exact e.ne eq'
      · have := hfO v hv
        rw [← eq', hfI u hu] at this
        exact this e
      · have := hfO u hu
        rw [eq', hfI v hv] at this
        exact this e.symm
      · have h1 := hfO u hu
        have h2 := hfO v hv
        rw [← eq'] at h2
        have hc := hall (f u).val (f u).property
        have : 1 < (B (f u).val).card := one_lt_card.mpr
          ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hu⟩, h1⟩,
           v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv⟩, h2⟩, e.ne⟩
        omega
    have c := (Coloring.mk (G := G) f proper).colorable
    rw [Fintype.card_coe] at c
    exact gap (c.mono (by omega))
