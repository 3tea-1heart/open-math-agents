import OMAReductions.R_oeis_a109385_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a109385

namespace OMA.P_oeis_a109385_R1_H2_R1_H2_R1_H1

private def IsImp {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) : Prop :=
  lo ⊆ hi ∧ ∀ x : Assignment n, lo ⊆ x → x ⊆ hi → x ∈ f

private def IsPrimeFace {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) : Prop :=
  IsImp f lo hi ∧
  (∀ i ∈ lo, ¬ IsImp f (lo.erase i) hi) ∧
  (∀ i ∉ hi, ¬ IsImp f lo (insert i hi))

open scoped Classical in
private noncomputable def primeSet {n : ℕ} (f : TruthSet n) :
    Finset (Assignment n × Assignment n) :=
  ((assignments n) ×ˢ (assignments n)).filter fun p => IsPrimeFace f p.1 p.2

private lemma mem_assignments_univ {n : ℕ} (x : Assignment n) : x ∈ assignments n := by
  simp [assignments]

private lemma implicant_eq_true_iff {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) :
    implicant f lo hi = true ↔ IsImp f lo hi := by
  simp only [implicant, decide_eq_true_eq, IsImp, mem_powerset]
  constructor
  · rintro ⟨hsub, h⟩
    exact ⟨hsub, fun x hlo hhi => h x hhi hlo⟩
  · rintro ⟨hsub, h⟩
    exact ⟨hsub, fun x hhi hlo => h x hlo hhi⟩

private lemma implicant_eq_false_iff {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) :
    implicant f lo hi = false ↔ ¬ IsImp f lo hi := by
  rw [← Bool.not_eq_true, implicant_eq_true_iff]

private lemma mem_primeSet_iff {n : ℕ} (f : TruthSet n) (p : Assignment n × Assignment n) :
    p ∈ primeSet f ↔ IsPrimeFace f p.1 p.2 := by
  classical
  simp [primeSet, mem_assignments_univ]

private lemma primeCount_eq_card_primeSet {n : ℕ} (f : TruthSet n) :
    primeCount f = (primeSet f).card := by
  classical
  unfold primeCount
  rw [show (primeSet f).card =
      ∑ hi ∈ assignments n, ((primeSet f).filter fun p => p.2 = hi).card by
    rw [← card_eq_sum_card_fiberwise (f := Prod.snd) (t := assignments n)]
    intro p _
    exact mem_assignments_univ p.2]
  refine sum_congr rfl fun hi _ => ?_
  refine card_bij (fun lo _ => (lo, hi)) ?_ ?_ ?_
  · intro lo hlo
    rw [mem_filter] at hlo ⊢
    rcases hlo with ⟨hlo_pow, himp, hdown, hup⟩
    refine ⟨(mem_primeSet_iff f (lo, hi)).mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · exact (implicant_eq_true_iff f lo hi).mp himp
    · intro i hi_mem
      exact (implicant_eq_false_iff f (lo.erase i) hi).mp (hdown i hi_mem)
    · intro i hi_not
      exact (implicant_eq_false_iff f lo (insert i hi)).mp
        (hup i (mem_sdiff.mpr ⟨mem_univ i, hi_not⟩))
  · intro lo₁ _ lo₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨lo, hi'⟩ hp
    rw [mem_filter] at hp
    rcases hp with ⟨hp', hhi⟩
    dsimp only at hhi
    rw [hhi] at hp'
    rw [mem_primeSet_iff] at hp'
    rcases hp' with ⟨himp, hdown, hup⟩
    refine ⟨lo, ?_, Prod.ext rfl hhi.symm⟩
    rw [mem_filter, mem_powerset]
    refine ⟨himp.1, (implicant_eq_true_iff f lo hi).mpr himp, ?_, ?_⟩
    · intro i hi_mem
      exact (implicant_eq_false_iff f (lo.erase i) hi).mpr (hdown i hi_mem)
    · intro i hi_mem
      exact (implicant_eq_false_iff f lo (insert i hi)).mpr (hup i (mem_sdiff.mp hi_mem).2)

private lemma symmetric_iff {n : ℕ} (g : TruthSet n) :
    symmetric g = true ↔ ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g) := by
  simp [symmetric, mem_assignments_univ]

private lemma exists_between_card {n : ℕ} {A B : Assignment n} (hAB : A ⊆ B)
    {m : ℕ} (hlo : A.card ≤ m) (hhi : m ≤ B.card) :
    ∃ y : Assignment n, A ⊆ y ∧ y ⊆ B ∧ y.card = m := by
  have hdiff : m - A.card ≤ (B \ A).card := by
    rw [card_sdiff_of_subset hAB]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hdiff
  refine ⟨A ∪ S, subset_union_left, union_subset hAB (hS_sub.trans sdiff_subset), ?_⟩
  have hdisj : Disjoint A S :=
    disjoint_sdiff_self_right.mono_right hS_sub
  rw [card_union_of_disjoint hdisj, hS_card]
  omega

private lemma isImp_of_symm_card {n : ℕ} {g : TruthSet n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    {lo hi : Assignment n} (himp : IsImp g lo hi) {x : Assignment n}
    (hlo : lo.card ≤ x.card) (hhi : x.card ≤ hi.card) : x ∈ g := by
  obtain ⟨y, hy1, hy2, hyc⟩ := exists_between_card himp.1 hlo hhi
  exact (hsym x y hyc.symm).mpr (himp.2 y hy1 hy2)

private lemma primeCount_le_sup_of_symm {n : ℕ} {t : TruthSet n}
    (ht : symmetric t = true) :
    primeCount t ≤ ((functionsOn n).filter (fun s => symmetric s = true)).sup primeCount := by
  apply Finset.le_sup (f := primeCount)
  rw [mem_filter]
  refine ⟨?_, ht⟩
  simp only [functionsOn, mem_powerset]
  intro x _
  exact mem_assignments_univ x

private lemma card_add_gt_of_symm_gap {n : ℕ} {g : TruthSet n} {z : Assignment n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    (hzg : z ∉ g)
    (hprev : ∀ y ∈ g, y.card + 1 ≠ z.card)
    (hnext : ∀ y ∈ g, y.card ≠ z.card + 1) :
    primeCount g < ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount := by
  classical
  let g' : TruthSet n := g ∪ (assignments n).filter (fun x => x.card = z.card)
  have hsym' : symmetric g' = true := by
    rw [symmetric_iff]
    intro x y hxy
    simp only [g', mem_union, mem_filter, mem_assignments_univ, true_and]
    rw [hsym x y hxy, hxy]
  have hsub : primeSet g ⊆ primeSet g' := by
    intro p hp
    rw [mem_primeSet_iff] at hp ⊢
    rcases hp with ⟨himp, hdown, hup⟩
    refine ⟨⟨himp.1, fun x hx1 hx2 => mem_union_left _ (himp.2 x hx1 hx2)⟩, ?_, ?_⟩
    · intro i hi hbad
      have hmem : p.1.erase i ∈ g' := hbad.2 (p.1.erase i) Subset.rfl ((erase_subset i p.1).trans himp.1)
      have hcard_ne : (p.1.erase i).card ≠ z.card := by
        have hp1g : p.1 ∈ g := himp.2 p.1 Subset.rfl himp.1
        have h1 := hnext p.1 hp1g
        have hc : (p.1.erase i).card + 1 = p.1.card := card_erase_add_one hi
        omega
      apply hdown i hi
      refine ⟨hbad.1, fun x hx1 hx2 => ?_⟩
      have hxg' := hbad.2 x hx1 hx2
      simp only [g', mem_union, mem_filter, mem_assignments_univ, true_and] at hxg'
      rcases hxg' with hxg | hxz
      · exact hxg
      · exfalso
        have hlo_le : (p.1.erase i).card ≤ x.card := card_le_card hx1
        have hhi_le : x.card ≤ p.2.card := card_le_card hx2
        have hlt : p.1.card ≤ x.card := by
          have hc : (p.1.erase i).card + 1 = p.1.card := card_erase_add_one hi
          omega
        have hzg' := isImp_of_symm_card hsym himp (x := z) (by omega) (by omega)
        exact hzg hzg'
    · intro i hi hbad
      have hcard_ne : (insert i p.2).card ≠ z.card := by
        have hp2g : p.2 ∈ g := himp.2 p.2 himp.1 Subset.rfl
        have h1 := hprev p.2 hp2g
        have hc : (insert i p.2).card = p.2.card + 1 := card_insert_of_notMem hi
        omega
      apply hup i hi
      refine ⟨hbad.1, fun x hx1 hx2 => ?_⟩
      have hxg' := hbad.2 x hx1 hx2
      simp only [g', mem_union, mem_filter, mem_assignments_univ, true_and] at hxg'
      rcases hxg' with hxg | hxz
      · exact hxg
      · exfalso
        have hlo_le : p.1.card ≤ x.card := card_le_card hx1
        have hhi_le : x.card ≤ (insert i p.2).card := card_le_card hx2
        have hc : (insert i p.2).card = p.2.card + 1 := card_insert_of_notMem hi
        have hzg' := isImp_of_symm_card hsym himp (x := z) (by omega) (by omega)
        exact hzg hzg'
  have hz_in : (z, z) ∈ primeSet g' := by
    rw [mem_primeSet_iff]
    refine ⟨⟨Subset.rfl, fun x hx1 hx2 => ?_⟩, ?_, ?_⟩
    · have hxz : x = z := Subset.antisymm hx2 hx1
      subst hxz
      simp [g', mem_assignments_univ]
    · intro i hi hbad
      have hmem := hbad.2 (z.erase i) Subset.rfl (erase_subset i z)
      simp only [g', mem_union, mem_filter, mem_assignments_univ, true_and] at hmem
      have hc : (z.erase i).card + 1 = z.card := card_erase_add_one hi
      rcases hmem with hg_mem | hceq
      · exact hprev (z.erase i) hg_mem hc
      · omega
    · intro i hi hbad
      have hmem := hbad.2 (insert i z) (subset_insert i z) Subset.rfl
      simp only [g', mem_union, mem_filter, mem_assignments_univ, true_and] at hmem
      have hc : (insert i z).card = z.card + 1 := card_insert_of_notMem hi
      rcases hmem with hg_mem | hceq
      · exact hnext (insert i z) hg_mem hc
      · omega
  have hz_not : (z, z) ∉ primeSet g := by
    rw [mem_primeSet_iff]
    intro h
    exact hzg (h.1.2 z Subset.rfl Subset.rfl)
  have hlt : (primeSet g).card < (primeSet g').card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hz_not (heq ▸ hz_in)⟩)
  rw [primeCount_eq_card_primeSet g]
  calc
    (primeSet g).card < (primeSet g').card := hlt
    _ = primeCount g' := (primeCount_eq_card_primeSet g').symm
    _ ≤ _ := primeCount_le_sup_of_symm hsym'

private lemma case_add {n : ℕ} {f g : TruthSet n} {z : Assignment n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    (hopt : primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount)
    (hdiff : ∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g))
    (hzg : z ∉ g) (hzf : z ∈ f) :
    primeCount f ≤ primeCount g := by
  classical
  have hgf : ∀ x ∈ g, x ∈ f := by
    intro x hxg
    have hxz : x ≠ z := fun h => hzg (h ▸ hxg)
    exact (hdiff x hxz).mpr hxg
  have hnbr : (∃ y ∈ g, y.card + 1 = z.card) ∨ (∃ y ∈ g, y.card = z.card + 1) := by
    by_contra hnone
    have hprev : ∀ y ∈ g, y.card + 1 ≠ z.card := fun y hy heq => hnone (Or.inl ⟨y, hy, heq⟩)
    have hnext : ∀ y ∈ g, y.card ≠ z.card + 1 := fun y hy heq => hnone (Or.inr ⟨y, hy, heq⟩)
    have hlt := card_add_gt_of_symm_gap hsym hzg hprev hnext
    omega
  rw [primeCount_eq_card_primeSet f, primeCount_eq_card_primeSet g]
  let Pkeep := (primeSet f).filter fun p => ¬ (p.1 ⊆ z ∧ z ⊆ p.2)
  let Pnew := (primeSet f).filter fun p => p.1 ⊆ z ∧ z ⊆ p.2
  have hsplit : (primeSet f).card = Pkeep.card + Pnew.card := by
    have h := card_filter_add_card_filter_not (s := primeSet f) (p := fun p => p.1 ⊆ z ∧ z ⊆ p.2)
    dsimp only [Pkeep, Pnew]
    omega
  have hkeep_sub : Pkeep ⊆ primeSet g := by
    intro p hp
    rw [mem_filter, mem_primeSet_iff] at hp
    rcases hp with ⟨⟨himp, hdown, hup⟩, hnz⟩
    rw [mem_primeSet_iff]
    refine ⟨⟨himp.1, fun x hx1 hx2 => ?_⟩, ?_, ?_⟩
    · have hxz : x ≠ z := fun h => hnz ⟨h ▸ hx1, h ▸ hx2⟩
      exact (hdiff x hxz).mp (himp.2 x hx1 hx2)
    · intro i hi hbad
      exact hdown i hi ⟨hbad.1, fun x hx1 hx2 => hgf x (hbad.2 x hx1 hx2)⟩
    · intro i hi hbad
      exact hup i hi ⟨hbad.1, fun x hx1 hx2 => hgf x (hbad.2 x hx1 hx2)⟩
  have hkeep_disj : Disjoint Pkeep (primeSet g \ primeSet f) := by
    rw [disjoint_left]
    intro p hp1 hp2
    exact (mem_sdiff.mp hp2).2 (mem_filter.mp hp1).1
  have hnew_endpoints : ∀ p ∈ Pnew, (p.1 = z ∧ p.1 ≠ p.2) ∨ (p.2 = z ∧ p.1 ≠ p.2) := by
    intro p hp
    rw [mem_filter, mem_primeSet_iff] at hp
    rcases hp with ⟨⟨himp, hdown, hup⟩, hloz, hzhi⟩
    have hne : p.1 ≠ p.2 := by
      intro heq
      have h1 : p.1 = z := Subset.antisymm hloz (heq ▸ hzhi)
      have h2 : p.2 = z := heq.symm.trans h1
      rcases hnbr with ⟨y, hyg, hyc⟩ | ⟨y, hyg, hyc⟩
      · have hzpos : 0 < z.card := by omega
        obtain ⟨i, hi⟩ := card_pos.mp hzpos
        apply hdown i (h1.symm ▸ hi)
        refine ⟨h1.symm ▸ h2.symm ▸ erase_subset i z, fun x hx1 hx2 => ?_⟩
        rw [h1] at hx1
        rw [h2] at hx2
        by_cases hxz : x = z
        · exact hxz ▸ hzf
        · have hxlt : x.card < z.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx2, hxz⟩)
          have hge : (z.erase i).card ≤ x.card := card_le_card hx1
          have hce : (z.erase i).card + 1 = z.card := card_erase_add_one hi
          have hxc : x.card = y.card := by omega
          exact hgf x ((hsym x y hxc).mpr hyg)
      · have hzlt : z.card < n := by
          have hy_le : y.card ≤ n := by simpa using card_le_univ y
          omega
        have hne_univ : z ≠ univ := by
          intro hu
          have : z.card = n := by simp [hu]
          omega
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ z := by
          by_contra hall
          apply hne_univ
          ext j
          simp only [mem_univ, iff_true]
          by_contra hnj
          exact hall ⟨j, hnj⟩
        apply hup j (h2.symm ▸ hj)
        refine ⟨h1.symm ▸ h2.symm ▸ subset_insert j z, fun x hx1 hx2 => ?_⟩
        rw [h1] at hx1
        rw [h2] at hx2
        by_cases hxz : x = z
        · exact hxz ▸ hzf
        · have hxgt : z.card < x.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx1, Ne.symm hxz⟩)
          have hle : x.card ≤ (insert j z).card := card_le_card hx2
          have hci : (insert j z).card = z.card + 1 := card_insert_of_notMem hj
          have hxc : x.card = y.card := by omega
          exact hgf x ((hsym x y hxc).mpr hyg)
    by_cases h1 : p.1 = z
    · exact Or.inl ⟨h1, hne⟩
    · by_cases h2 : p.2 = z
      · exact Or.inr ⟨h2, hne⟩
      · exfalso
        obtain ⟨i, hiz, hilo⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hloz, h1⟩)
        obtain ⟨j, hjhi, hjz⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hzhi, Ne.symm h2⟩)
        let z' : Assignment n := insert j (z.erase i)
        have hj_not_er : j ∉ z.erase i := fun h => hjz (mem_of_mem_erase h)
        have hz'card : z'.card = z.card := by
          rw [card_insert_of_notMem hj_not_er]
          exact card_erase_add_one hiz
        have hz'ne : z' ≠ z := by
          intro h
          have : j ∈ z := h ▸ mem_insert_self j (z.erase i)
          exact hjz this
        have hlo_sub : p.1 ⊆ z' := by
          intro k hk
          apply mem_insert_of_mem
          exact mem_erase.mpr ⟨fun hki => hilo (hki ▸ hk), hloz hk⟩
        have hhi_sub : z' ⊆ p.2 :=
          insert_subset hjhi ((erase_subset i z).trans hzhi)
        have hz'f : z' ∈ f := himp.2 z' hlo_sub hhi_sub
        have hz'g : z' ∈ g := (hdiff z' hz'ne).mp hz'f
        exact hzg ((hsym z z' hz'card.symm).mpr hz'g)
  let phi : Assignment n × Assignment n → Assignment n × Assignment n := fun p =>
    if h1 : p.1 = z ∧ (p.2 \ z).Nonempty then
      (insert ((p.2 \ z).min' h1.2) z, p.2)
    else if h2 : p.2 = z ∧ (z \ p.1).Nonempty then
      (p.1, z.erase ((z \ p.1).min' h2.2))
    else p
  have hmaps : Set.MapsTo phi (Pnew : Set (Assignment n × Assignment n))
      ((primeSet g \ primeSet f : Finset _) : Set (Assignment n × Assignment n)) := by
    intro p hp
    have hp' : p ∈ Pnew := hp
    have hcase := hnew_endpoints p hp'
    rw [mem_filter, mem_primeSet_iff] at hp'
    rcases hp' with ⟨⟨himp, hdown, hup⟩, hloz, hzhi⟩
    change phi p ∈ primeSet g \ primeSet f
    rw [mem_sdiff, mem_primeSet_iff, mem_primeSet_iff]
    rcases hcase with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · have hne_diff : (p.2 \ z).Nonempty := by
        rw [sdiff_nonempty]
        intro hsub
        exact hne (h1.trans (Subset.antisymm hzhi hsub))
      have hphi : phi p = (insert ((p.2 \ z).min' hne_diff) z, p.2) := by
        simp [phi, h1, hne_diff]
      rw [hphi]
      set i := (p.2 \ z).min' hne_diff
      have hi_mem : i ∈ p.2 \ z := min'_mem (p.2 \ z) hne_diff
      have hi_hi : i ∈ p.2 := (mem_sdiff.mp hi_mem).1
      have hi_nz : i ∉ z := (mem_sdiff.mp hi_mem).2
      have hins_sub : insert i z ⊆ p.2 := insert_subset hi_hi hzhi
      have hins_imp_g : IsImp g (insert i z) p.2 := by
        refine ⟨hins_sub, fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := fun h => hi_nz (h ▸ hx1 (mem_insert_self i z))
        exact (hdiff x hxz).mp (himp.2 x (h1.symm ▸ (subset_insert i z).trans hx1) hx2)
      constructor
      · refine ⟨hins_imp_g, ?_, ?_⟩
        · intro k hk hbad
          have hkc : ((insert i z).erase k).card = z.card := by
            have hc1 : (insert i z).card = z.card + 1 := card_insert_of_notMem hi_nz
            have hc2 : ((insert i z).erase k).card + 1 = (insert i z).card := card_erase_add_one hk
            omega
          have hmem : (insert i z).erase k ∈ g :=
            hbad.2 ((insert i z).erase k) Subset.rfl ((erase_subset k _).trans hins_sub)
          exact hzg ((hsym z _ hkc.symm).mpr hmem)
        · intro j hj hbad
          apply hup j hj
          refine ⟨h1.symm ▸ hzhi.trans (subset_insert j p.2), fun x hx1 hx2 => ?_⟩
          rw [h1] at hx1
          by_cases hxz : x = z
          · exact hxz ▸ hzf
          · have hlt : z.card < x.card :=
              card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx1, Ne.symm hxz⟩)
            have hle : x.card ≤ (insert j p.2).card := card_le_card hx2
            have hc_ins : (insert i z).card = z.card + 1 := card_insert_of_notMem hi_nz
            dsimp only at hbad
            exact hgf x (isImp_of_symm_card hsym hbad (by omega) hle)
      · intro hpf
        have her : (insert i z).erase i = z := erase_insert hi_nz
        exact hpf.2.1 i (mem_insert_self i z) (by rw [her, ← h1]; exact himp)
    · have hne1 : ¬ (p.1 = z ∧ (p.2 \ z).Nonempty) := by
        rintro ⟨h1, _⟩
        exact hne (h1.trans h2.symm)
      have hne_diff : (z \ p.1).Nonempty := by
        rw [sdiff_nonempty]
        intro hsub
        exact hne ((Subset.antisymm hloz hsub).trans h2.symm)
      have hphi : phi p = (p.1, z.erase ((z \ p.1).min' hne_diff)) := by
        simp [phi, h2, hne_diff]
      rw [hphi]
      set i := (z \ p.1).min' hne_diff
      have hi_mem : i ∈ z \ p.1 := min'_mem (z \ p.1) hne_diff
      have hi_z : i ∈ z := (mem_sdiff.mp hi_mem).1
      have hi_nlo : i ∉ p.1 := (mem_sdiff.mp hi_mem).2
      have hsub_er : p.1 ⊆ z.erase i := fun k hk =>
        mem_erase.mpr ⟨fun hki => hi_nlo (hki ▸ hk), hloz hk⟩
      have her_imp_g : IsImp g p.1 (z.erase i) := by
        refine ⟨hsub_er, fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := fun h => (notMem_erase i z) (hx2 (h ▸ hi_z))
        exact (hdiff x hxz).mp (himp.2 x hx1 (hx2.trans ((erase_subset i z).trans (h2 ▸ Subset.rfl))))
      constructor
      · refine ⟨her_imp_g, ?_, ?_⟩
        · intro j hj hbad
          apply hdown j hj
          refine ⟨(erase_subset j p.1).trans (hloz.trans (h2 ▸ Subset.rfl)), fun x hx1 hx2 => ?_⟩
          rw [h2] at hx2
          by_cases hxz : x = z
          · exact hxz ▸ hzf
          · have hlt : x.card < z.card :=
              card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx2, hxz⟩)
            have hge : (p.1.erase j).card ≤ x.card := card_le_card hx1
            have hc_er : (z.erase i).card + 1 = z.card := card_erase_add_one hi_z
            dsimp only at hbad
            exact hgf x (isImp_of_symm_card hsym hbad hge (by omega))
        · intro k hk hbad
          have hkc : (insert k (z.erase i)).card = z.card := by
            have hc1 : (z.erase i).card + 1 = z.card := card_erase_add_one hi_z
            have hc2 : (insert k (z.erase i)).card = (z.erase i).card + 1 := card_insert_of_notMem hk
            omega
          have hmem : insert k (z.erase i) ∈ g :=
            hbad.2 (insert k (z.erase i)) (hsub_er.trans (subset_insert k _)) Subset.rfl
          exact hzg ((hsym z _ hkc.symm).mpr hmem)
      · intro hpf
        have hins : insert i (z.erase i) = z := insert_erase hi_z
        exact hpf.2.2 i (notMem_erase i z) (by rw [hins, ← h2]; exact himp)
  have hinj : Set.InjOn phi (Pnew : Set (Assignment n × Assignment n)) := by
    intro p hp q hq heq
    have hp' : p ∈ Pnew := hp
    have hq' : q ∈ Pnew := hq
    have hcp := hnew_endpoints p hp'
    have hcq := hnew_endpoints q hq'
    have hloz_p : p.1 ⊆ z := (mem_filter.mp hp').2.1
    have hzhi_p : z ⊆ p.2 := (mem_filter.mp hp').2.2
    have hloz_q : q.1 ⊆ z := (mem_filter.mp hq').2.1
    have hzhi_q : z ⊆ q.2 := (mem_filter.mp hq').2.2
    rcases hcp with ⟨hp1, hpne⟩ | ⟨hp2, hpne⟩
    · have hdp : (p.2 \ z).Nonempty := by
        rw [sdiff_nonempty]; intro h; exact hpne (hp1.trans (Subset.antisymm hzhi_p h))
      have hpp : phi p = (insert ((p.2 \ z).min' hdp) z, p.2) := by simp [phi, hp1, hdp]
      rcases hcq with ⟨hq1, hqne⟩ | ⟨hq2, hqne⟩
      · have hdq : (q.2 \ z).Nonempty := by
          rw [sdiff_nonempty]; intro h; exact hqne (hq1.trans (Subset.antisymm hzhi_q h))
        have hqq : phi q = (insert ((q.2 \ z).min' hdq) z, q.2) := by simp [phi, hq1, hdq]
        rw [hpp, hqq] at heq
        exact Prod.ext (hp1.trans hq1.symm) (Prod.mk.inj heq).2
      · exfalso
        have hnq1 : ¬ (q.1 = z ∧ (q.2 \ z).Nonempty) := fun h => hqne (h.1.trans hq2.symm)
        have hdq : (z \ q.1).Nonempty := by
          rw [sdiff_nonempty]; intro h; exact hqne ((Subset.antisymm hloz_q h).trans hq2.symm)
        have hqq : phi q = (q.1, z.erase ((z \ q.1).min' hdq)) := by simp [phi, hq2, hdq]
        rw [hpp, hqq] at heq
        have heq1 := (Prod.mk.inj heq).1
        have him : (p.2 \ z).min' hdp ∉ z := (mem_sdiff.mp (min'_mem _ hdp)).2
        have hc1 : (insert ((p.2 \ z).min' hdp) z).card = z.card + 1 := card_insert_of_notMem him
        have hc2 : q.1.card ≤ z.card := card_le_card hloz_q
        rw [heq1] at hc1
        omega
    · have hnp1 : ¬ (p.1 = z ∧ (p.2 \ z).Nonempty) := fun h => hpne (h.1.trans hp2.symm)
      have hdp : (z \ p.1).Nonempty := by
        rw [sdiff_nonempty]; intro h; exact hpne ((Subset.antisymm hloz_p h).trans hp2.symm)
      have hpp : phi p = (p.1, z.erase ((z \ p.1).min' hdp)) := by simp [phi, hp2, hdp]
      rcases hcq with ⟨hq1, hqne⟩ | ⟨hq2, hqne⟩
      · exfalso
        have hdq : (q.2 \ z).Nonempty := by
          rw [sdiff_nonempty]; intro h; exact hqne (hq1.trans (Subset.antisymm hzhi_q h))
        have hqq : phi q = (insert ((q.2 \ z).min' hdq) z, q.2) := by simp [phi, hq1, hdq]
        rw [hpp, hqq] at heq
        have heq1 := (Prod.mk.inj heq).1
        have him : (q.2 \ z).min' hdq ∉ z := (mem_sdiff.mp (min'_mem _ hdq)).2
        have hc1 : (insert ((q.2 \ z).min' hdq) z).card = z.card + 1 := card_insert_of_notMem him
        have hc2 : p.1.card ≤ z.card := card_le_card hloz_p
        rw [← heq1] at hc1
        omega
      · have hnq1 : ¬ (q.1 = z ∧ (q.2 \ z).Nonempty) := fun h => hqne (h.1.trans hq2.symm)
        have hdq : (z \ q.1).Nonempty := by
          rw [sdiff_nonempty]; intro h; exact hqne ((Subset.antisymm hloz_q h).trans hq2.symm)
        have hqq : phi q = (q.1, z.erase ((z \ q.1).min' hdq)) := by simp [phi, hq2, hdq]
        rw [hpp, hqq] at heq
        exact Prod.ext (Prod.mk.inj heq).1 (hp2.trans hq2.symm)
  have hnew_le : Pnew.card ≤ (primeSet g \ primeSet f).card :=
    card_le_card_of_injOn phi hmaps hinj
  have hunion_sub : Pkeep ∪ (primeSet g \ primeSet f) ⊆ primeSet g :=
    union_subset hkeep_sub sdiff_subset
  have hsum_le : Pkeep.card + (primeSet g \ primeSet f).card ≤ (primeSet g).card := by
    rw [← card_union_of_disjoint hkeep_disj]
    exact card_le_card hunion_sub
  omega

private lemma no_zero_run_ge_two {n : ℕ} {g : TruthSet n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    (hopt : primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount)
    {hi : Assignment n} (himp : IsImp g ∅ hi) (hcard : 2 ≤ hi.card) : False := by
  classical
  let Bset := (range (n + 1)).filter fun m => ∀ y : Assignment n, y.card ≤ m → y ∈ g
  have hhi_in : hi.card ∈ Bset := by
    rw [mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (by simpa using card_le_univ hi), fun y hy => ?_⟩
    exact isImp_of_symm_card hsym himp (by simp) hy
  let b := Bset.max' ⟨hi.card, hhi_in⟩
  have hb_mem : b ∈ Bset := max'_mem Bset ⟨hi.card, hhi_in⟩
  have hb_le_n : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb_mem).1)
  have hb_all : ∀ y : Assignment n, y.card ≤ b → y ∈ g := (mem_filter.mp hb_mem).2
  have hb_ge2 : 2 ≤ b := hcard.trans (le_max' Bset hi.card hhi_in)
  have hb_max : ∀ m, b < m → m ≤ n → ¬ ∀ y : Assignment n, y.card ≤ m → y ∈ g := by
    intro m hlt hmn hall
    have hm : m ∈ Bset := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hmn), hall⟩
    have := le_max' Bset m hm
    omega
  let g' : TruthSet n := g.erase ∅
  have hsym' : symmetric g' = true := by
    rw [symmetric_iff]
    intro x y hxy
    simp only [g', mem_erase]
    constructor
    · rintro ⟨hx0, hxg⟩
      refine ⟨fun hy0 => hx0 (card_eq_zero.mp (hxy.trans (by simp [hy0]))), (hsym x y hxy).mp hxg⟩
    · rintro ⟨hy0, hyg⟩
      refine ⟨fun hx0 => hy0 (card_eq_zero.mp (hxy.symm.trans (by simp [hx0]))), (hsym x y hxy).mpr hyg⟩
  let P0 := (primeSet g).filter fun p => p.1 = ∅
  have hkeep : primeSet g \ P0 ⊆ primeSet g' := by
    intro p hp
    rw [mem_sdiff, mem_filter] at hp
    have hp_mem : p ∈ primeSet g := hp.1
    have hp_ne : p.1 ≠ ∅ := fun h => hp.2 ⟨hp_mem, h⟩
    rw [mem_primeSet_iff] at hp_mem ⊢
    rcases hp_mem with ⟨himp1, hdown1, hup1⟩
    refine ⟨⟨himp1.1, fun x hx1 hx2 => ?_⟩, ?_, ?_⟩
    · refine mem_erase.mpr ⟨fun hx0 => hp_ne (subset_empty.mp (hx0 ▸ hx1)), himp1.2 x hx1 hx2⟩
    · intro i hi hbad
      exact hdown1 i hi ⟨hbad.1, fun x hx1 hx2 => mem_of_mem_erase (hbad.2 x hx1 hx2)⟩
    · intro i hi hbad
      exact hup1 i hi ⟨hbad.1, fun x hx1 hx2 => mem_of_mem_erase (hbad.2 x hx1 hx2)⟩
  have hP0_card_b : ∀ p ∈ P0, p.1 = ∅ ∧ p.2.card = b := by
    intro p hp
    rw [mem_filter, mem_primeSet_iff] at hp
    rcases hp with ⟨⟨himp1, _, hup1⟩, hp1⟩
    refine ⟨hp1, ?_⟩
    have hle : p.2.card ≤ b := by
      have hm : p.2.card ∈ Bset := by
        rw [mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (by simpa using card_le_univ p.2), fun y hy => ?_⟩
        exact isImp_of_symm_card hsym himp1 (by simp [hp1]) hy
      exact le_max' Bset p.2.card hm
    by_contra hne
    have hlt : p.2.card < b := lt_of_le_of_ne hle hne
    have hne_u : p.2 ≠ univ := by
      intro hu
      have : p.2.card = n := by simp [hu]
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ p.2 := by
      by_contra hall
      apply hne_u; ext j; simp only [mem_univ, iff_true]
      by_contra hnj; exact hall ⟨j, hnj⟩
    apply hup1 j hj
    refine ⟨hp1.symm ▸ empty_subset _, fun x _ hx2 => hb_all x ?_⟩
    have h1 := card_le_card hx2
    rw [card_insert_of_notMem hj] at h1
    omega
  have hP0_nonempty : P0.Nonempty := by
    obtain ⟨H, _, hHc⟩ := exists_subset_card_eq (s := (univ : Assignment n)) (by simpa using hb_le_n)
    refine ⟨(∅, H), mem_filter.mpr ⟨(mem_primeSet_iff g (∅, H)).mpr ?_, rfl⟩⟩
    refine ⟨⟨empty_subset H, fun x _ hx2 => hb_all x ((card_le_card hx2).trans_eq hHc)⟩, ?_, ?_⟩
    · intro i hi; exact absurd hi (notMem_empty i)
    · intro j hj hbad
      have hcard_ins : (insert j H).card = b + 1 := by rw [card_insert_of_notMem hj, hHc]
      have hbn : b + 1 ≤ n := by
        have := card_le_univ (insert j H)
        simp only [Fintype.card_fin] at this
        omega
      refine hb_max (b + 1) (Nat.lt_succ_self b) hbn fun y hy => ?_
      dsimp only at hbad
      exact isImp_of_symm_card hsym hbad (by simp) (by omega)
  let mk1 : Assignment n × Assignment n → Assignment n × Assignment n := fun p =>
    if h : p.2.Nonempty then ({p.2.min' h}, p.2) else p
  let mk2 : Assignment n × Assignment n → Assignment n × Assignment n := fun p =>
    if h1 : p.2.Nonempty then
      if h2 : (p.2.erase (p.2.min' h1)).Nonempty then
        ({(p.2.erase (p.2.min' h1)).min' h2}, p.2)
      else p
    else p
  have hmk_mem : ∀ (p : Assignment n × Assignment n) (x : Fin n),
      p ∈ P0 → x ∈ p.2 → ({x}, p.2) ∈ primeSet g' \ primeSet g := by
    intro p x hp hx
    obtain ⟨hp1, hpb⟩ := hP0_card_b p hp
    rw [mem_sdiff, mem_primeSet_iff, mem_primeSet_iff]
    constructor
    · refine ⟨⟨singleton_subset_iff.mpr hx, fun y hy1 hy2 => ?_⟩, ?_, ?_⟩
      · refine mem_erase.mpr ⟨fun hy0 => ?_, hb_all y ((card_le_card hy2).trans_eq hpb)⟩
        have : x ∈ (∅ : Assignment n) := hy0 ▸ singleton_subset_iff.mp hy1
        exact notMem_empty x this
      · intro i hi hbad
        have hix : i = x := mem_singleton.mp hi
        subst hix
        have her : ({i} : Assignment n).erase i = ∅ := by simp
        rw [her] at hbad
        exact notMem_erase ∅ g (hbad.2 ∅ Subset.rfl (empty_subset p.2))
      · intro j hj hbad
        have hcard_ins : (insert j p.2).card = b + 1 := by rw [card_insert_of_notMem hj, hpb]
        have hbn : b + 1 ≤ n := by
          have := card_le_univ (insert j p.2)
          simp only [Fintype.card_fin] at this
          omega
        refine hb_max (b + 1) (Nat.lt_succ_self b) hbn fun y hy => ?_
        by_cases hyb : y.card ≤ b
        · exact hb_all y hyb
        · have hyb1 : y.card = b + 1 := by omega
          have hmem' : insert j p.2 ∈ g' :=
            hbad.2 (insert j p.2) (singleton_subset_iff.mpr (mem_insert_of_mem hx)) Subset.rfl
          exact (hsym y (insert j p.2) (hyb1.trans hcard_ins.symm)).mpr (mem_of_mem_erase hmem')
    · intro hpg
      apply hpg.2.1 x (mem_singleton_self x)
      have her : ({x} : Assignment n).erase x = ∅ := by simp
      rw [her]
      exact ⟨empty_subset p.2, fun y _ hy2 => hb_all y ((card_le_card hy2).trans_eq hpb)⟩
  let S1 := P0.image mk1
  let S2 := P0.image mk2
  have hS1_sub : S1 ⊆ primeSet g' \ primeSet g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpb := (hP0_card_b p hp).2
    have hne : p.2.Nonempty := card_pos.mp (by omega)
    simp only [mk1, dif_pos hne]
    exact hmk_mem p (p.2.min' hne) hp (min'_mem p.2 hne)
  have hS2_sub : S2 ⊆ primeSet g' \ primeSet g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpb := (hP0_card_b p hp).2
    have hne1 : p.2.Nonempty := card_pos.mp (by omega)
    have hne2 : (p.2.erase (p.2.min' hne1)).Nonempty := by
      apply card_pos.mp
      have hc := card_erase_add_one (min'_mem p.2 hne1)
      omega
    simp only [mk2, dif_pos hne1, dif_pos hne2]
    exact hmk_mem p _ hp (mem_of_mem_erase (min'_mem _ hne2))
  have hS1_card : S1.card = P0.card := by
    refine card_image_of_injOn fun p hp q hq heq => ?_
    have hne_p : p.2.Nonempty := card_pos.mp (by have := (hP0_card_b p hp).2; omega)
    have hne_q : q.2.Nonempty := card_pos.mp (by have := (hP0_card_b q hq).2; omega)
    simp only [mk1, dif_pos hne_p, dif_pos hne_q] at heq
    exact Prod.ext ((hP0_card_b p hp).1.trans (hP0_card_b q hq).1.symm) (Prod.mk.inj heq).2
  have hS2_card : S2.card = P0.card := by
    refine card_image_of_injOn fun p hp q hq heq => ?_
    have hne_p1 : p.2.Nonempty := card_pos.mp (by have := (hP0_card_b p hp).2; omega)
    have hne_q1 : q.2.Nonempty := card_pos.mp (by have := (hP0_card_b q hq).2; omega)
    have hne_p2 : (p.2.erase (p.2.min' hne_p1)).Nonempty := card_pos.mp (by
      have := (hP0_card_b p hp).2; have := card_erase_add_one (min'_mem p.2 hne_p1); omega)
    have hne_q2 : (q.2.erase (q.2.min' hne_q1)).Nonempty := card_pos.mp (by
      have := (hP0_card_b q hq).2; have := card_erase_add_one (min'_mem q.2 hne_q1); omega)
    simp only [mk2, dif_pos hne_p1, dif_pos hne_p2, dif_pos hne_q1, dif_pos hne_q2] at heq
    exact Prod.ext ((hP0_card_b p hp).1.trans (hP0_card_b q hq).1.symm) (Prod.mk.inj heq).2
  have hS12_disj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro r hr1 hr2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr1
    obtain ⟨q, hq, hreq⟩ := mem_image.mp hr2
    have hne_p : p.2.Nonempty := card_pos.mp (by have := (hP0_card_b p hp).2; omega)
    have hne_q1 : q.2.Nonempty := card_pos.mp (by have := (hP0_card_b q hq).2; omega)
    have hne_q2 : (q.2.erase (q.2.min' hne_q1)).Nonempty := card_pos.mp (by
      have := (hP0_card_b q hq).2; have := card_erase_add_one (min'_mem q.2 hne_q1); omega)
    simp only [mk1, mk2, dif_pos hne_p, dif_pos hne_q1, dif_pos hne_q2] at hreq
    have h2eq : q.2 = p.2 := (Prod.mk.inj hreq).2
    have h1eq : ({(q.2.erase (q.2.min' hne_q1)).min' hne_q2} : Assignment n) = {p.2.min' hne_p} :=
      (Prod.mk.inj hreq).1
    have hmin_eq : (q.2.erase (q.2.min' hne_q1)).min' hne_q2 = p.2.min' hne_p :=
      singleton_injective h1eq
    have hmin_qp : q.2.min' hne_q1 = p.2.min' hne_p := by
      congr 1
    have hmem_er := min'_mem (q.2.erase (q.2.min' hne_q1)) hne_q2
    rw [hmin_eq, ← hmin_qp] at hmem_er
    exact notMem_erase _ _ hmem_er
  have hkeep_disj : Disjoint (primeSet g \ P0) (S1 ∪ S2) := by
    rw [disjoint_left]
    intro r hr1 hr2
    have hr_in_g : r ∈ primeSet g := (mem_sdiff.mp hr1).1
    have hr_not_g : r ∉ primeSet g := (mem_sdiff.mp (union_subset hS1_sub hS2_sub hr2)).2
    exact hr_not_g hr_in_g
  have htotal_sub : (primeSet g \ P0) ∪ (S1 ∪ S2) ⊆ primeSet g' :=
    union_subset hkeep ((union_subset hS1_sub hS2_sub).trans sdiff_subset)
  have hP0_sub : P0 ⊆ primeSet g := filter_subset _ _
  have hlt : (primeSet g).card < (primeSet g').card := by
    have h1 := card_le_card htotal_sub
    rw [card_union_of_disjoint hkeep_disj, card_union_of_disjoint hS12_disj,
      card_sdiff_of_subset hP0_sub, hS1_card, hS2_card] at h1
    have hpos : 0 < P0.card := hP0_nonempty.card_pos
    have hle_pg : P0.card ≤ (primeSet g).card := card_le_card hP0_sub
    omega
  have hle_sup := primeCount_le_sup_of_symm hsym'
  rw [primeCount_eq_card_primeSet g] at hopt
  rw [primeCount_eq_card_primeSet g'] at hle_sup
  omega

private lemma no_univ_run_le_sub_two {n : ℕ} {g : TruthSet n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    (hopt : primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount)
    {lo : Assignment n} (himp : IsImp g lo univ) (hcard : lo.card + 2 ≤ n) : False := by
  classical
  let Aset := (range (n + 1)).filter fun m => ∀ y : Assignment n, m ≤ y.card → y ∈ g
  have hlo_in : lo.card ∈ Aset := by
    rw [mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (by omega), fun y hy => ?_⟩
    exact isImp_of_symm_card hsym himp hy (by simpa using card_le_univ y)
  let a := Aset.min' ⟨lo.card, hlo_in⟩
  have ha_mem : a ∈ Aset := min'_mem Aset ⟨lo.card, hlo_in⟩
  have ha_all : ∀ y : Assignment n, a ≤ y.card → y ∈ g := (mem_filter.mp ha_mem).2
  have ha_le : a ≤ lo.card := min'_le Aset lo.card hlo_in
  have ha_sub2 : a + 2 ≤ n := by omega
  have ha_min : ∀ m, m < a → ¬ ∀ y : Assignment n, m ≤ y.card → y ∈ g := by
    intro m hlt hall
    have hm : m ∈ Aset := mem_filter.mpr ⟨mem_range.mpr (by omega), hall⟩
    have := min'_le Aset m hm
    omega
  let g' : TruthSet n := g.erase univ
  have hsym' : symmetric g' = true := by
    rw [symmetric_iff]
    intro x y hxy
    simp only [g', mem_erase]
    have hu : ∀ t : Assignment n, t = univ ↔ t.card = n := fun t => by
      constructor
      · intro h; simp [h]
      · intro hc
        exact eq_univ_of_card t (by simpa using hc)
    simp only [ne_eq, hu x, hu y, hxy, hsym x y hxy]
  let Pu := (primeSet g).filter fun p => p.2 = univ
  have hkeep : primeSet g \ Pu ⊆ primeSet g' := by
    intro p hp
    rw [mem_sdiff, mem_filter] at hp
    have hp_mem : p ∈ primeSet g := hp.1
    have hp_ne : p.2 ≠ univ := fun h => hp.2 ⟨hp_mem, h⟩
    rw [mem_primeSet_iff] at hp_mem ⊢
    rcases hp_mem with ⟨himp1, hdown1, hup1⟩
    refine ⟨⟨himp1.1, fun x hx1 hx2 => ?_⟩, ?_, ?_⟩
    · refine mem_erase.mpr ⟨fun hxu => hp_ne (eq_univ_iff_forall.mpr fun k => hx2 (hxu ▸ mem_univ k)),
        himp1.2 x hx1 hx2⟩
    · intro i hi hbad
      exact hdown1 i hi ⟨hbad.1, fun x hx1 hx2 => mem_of_mem_erase (hbad.2 x hx1 hx2)⟩
    · intro i hi hbad
      exact hup1 i hi ⟨hbad.1, fun x hx1 hx2 => mem_of_mem_erase (hbad.2 x hx1 hx2)⟩
  have hPu_card_a : ∀ p ∈ Pu, p.1.card = a ∧ p.2 = univ := by
    intro p hp
    rw [mem_filter, mem_primeSet_iff] at hp
    rcases hp with ⟨⟨himp1, hdown1, _⟩, hp2⟩
    refine ⟨?_, hp2⟩
    have hge : a ≤ p.1.card := by
      have hm : p.1.card ∈ Aset := by
        rw [mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (by simpa using card_le_univ p.1), fun y hy => ?_⟩
        exact isImp_of_symm_card hsym himp1 hy (by rw [hp2]; simpa using card_le_univ y)
      exact min'_le Aset p.1.card hm
    by_contra hne
    have hgt : a < p.1.card := lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < p.1.card)
    apply hdown1 i hi
    refine ⟨hp2.symm ▸ subset_univ _, fun x hx1 _ => ha_all x ?_⟩
    have h1 := card_le_card hx1
    have h2 := card_erase_add_one hi
    omega
  have hPu_nonempty : Pu.Nonempty := by
    obtain ⟨L, _, hLc⟩ := exists_subset_card_eq (s := (univ : Assignment n)) (by simpa using (by omega : a ≤ n))
    refine ⟨(L, univ), mem_filter.mpr ⟨(mem_primeSet_iff g (L, univ)).mpr ?_, rfl⟩⟩
    refine ⟨⟨subset_univ L, fun x hx1 _ => ha_all x (hLc.symm.trans_le (card_le_card hx1))⟩, ?_, ?_⟩
    · intro i hi hbad
      have hcard_er : (L.erase i).card + 1 = a := by rw [← hLc]; exact card_erase_add_one hi
      refine ha_min (L.erase i).card (by omega) fun y hy => ?_
      dsimp only at hbad; exact isImp_of_symm_card hsym hbad hy (by simpa using card_le_univ y)
    · intro j hj; exact absurd (mem_univ j) hj
  let mk1 : Assignment n × Assignment n → Assignment n × Assignment n := fun p =>
    if h : (univ \ p.1).Nonempty then (p.1, univ.erase ((univ \ p.1).min' h)) else p
  let mk2 : Assignment n × Assignment n → Assignment n × Assignment n := fun p =>
    if h1 : (univ \ p.1).Nonempty then
      if h2 : ((univ \ p.1).erase ((univ \ p.1).min' h1)).Nonempty then
        (p.1, univ.erase (((univ \ p.1).erase ((univ \ p.1).min' h1)).min' h2))
      else p
    else p
  have hmk_mem : ∀ (p : Assignment n × Assignment n) (x : Fin n),
      p ∈ Pu → x ∈ univ \ p.1 → (p.1, univ.erase x) ∈ primeSet g' \ primeSet g := by
    intro p x hp hx
    obtain ⟨hpa, hp2⟩ := hPu_card_a p hp
    have hx_nlo : x ∉ p.1 := (mem_sdiff.mp hx).2
    have hsub : p.1 ⊆ univ.erase x := fun k hk =>
      mem_erase.mpr ⟨fun hkx => hx_nlo (hkx ▸ hk), mem_univ k⟩
    rw [mem_sdiff, mem_primeSet_iff, mem_primeSet_iff]
    constructor
    · refine ⟨⟨hsub, fun y hy1 hy2 => ?_⟩, ?_, ?_⟩
      · refine mem_erase.mpr ⟨fun hyu => ?_, ha_all y (hpa.symm.trans_le (card_le_card hy1))⟩
        exact notMem_erase x univ (hy2 (hyu ▸ mem_univ x))
      · intro i hi hbad
        have hcard_er : (p.1.erase i).card + 1 = a := by rw [← hpa]; exact card_erase_add_one hi
        refine ha_min (p.1.erase i).card (by omega) fun y hy => ?_
        by_cases hya : a ≤ y.card
        · exact ha_all y hya
        · have hyc : y.card = (p.1.erase i).card := by omega
          have hmem' : p.1.erase i ∈ g' :=
            hbad.2 (p.1.erase i) Subset.rfl ((erase_subset i p.1).trans hsub)
          exact (hsym y (p.1.erase i) hyc).mpr (mem_of_mem_erase hmem')
      · intro j hj hbad
        have hjx : j = x := by
          by_contra hne
          exact hj (mem_erase.mpr ⟨hne, mem_univ j⟩)
        subst hjx
        rw [insert_erase (mem_univ j)] at hbad
        exact notMem_erase univ g (hbad.2 univ (subset_univ p.1) Subset.rfl)
    · intro hpg
      apply hpg.2.2 x (notMem_erase x univ)
      rw [insert_erase (mem_univ x)]
      exact ⟨subset_univ p.1, fun y hy1 _ => ha_all y (hpa.symm.trans_le (card_le_card hy1))⟩
  let S1 := Pu.image mk1
  let S2 := Pu.image mk2
  have hcomp_card : ∀ p ∈ Pu, (univ \ p.1).card = n - a := by
    intro p hp
    rw [card_sdiff_of_subset (subset_univ p.1), card_univ, Fintype.card_fin, (hPu_card_a p hp).1]
  have hS1_sub : S1 ⊆ primeSet g' \ primeSet g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hc := hcomp_card p hp
    have hne : (univ \ p.1).Nonempty := card_pos.mp (by omega)
    simp only [mk1, dif_pos hne]
    exact hmk_mem p _ hp (min'_mem _ hne)
  have hS2_sub : S2 ⊆ primeSet g' \ primeSet g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hc := hcomp_card p hp
    have hne1 : (univ \ p.1).Nonempty := card_pos.mp (by omega)
    have hne2 : ((univ \ p.1).erase ((univ \ p.1).min' hne1)).Nonempty := card_pos.mp (by
      have := card_erase_add_one (min'_mem _ hne1); omega)
    simp only [mk2, dif_pos hne1, dif_pos hne2]
    exact hmk_mem p _ hp (mem_of_mem_erase (min'_mem _ hne2))
  have hS1_card : S1.card = Pu.card := by
    refine card_image_of_injOn fun p hp q hq heq => ?_
    have hne_p : (univ \ p.1).Nonempty := card_pos.mp (by have := hcomp_card p hp; omega)
    have hne_q : (univ \ q.1).Nonempty := card_pos.mp (by have := hcomp_card q hq; omega)
    simp only [mk1, dif_pos hne_p, dif_pos hne_q] at heq
    exact Prod.ext (Prod.mk.inj heq).1 ((hPu_card_a p hp).2.trans (hPu_card_a q hq).2.symm)
  have hS2_card : S2.card = Pu.card := by
    refine card_image_of_injOn fun p hp q hq heq => ?_
    have hne_p1 : (univ \ p.1).Nonempty := card_pos.mp (by have := hcomp_card p hp; omega)
    have hne_q1 : (univ \ q.1).Nonempty := card_pos.mp (by have := hcomp_card q hq; omega)
    have hne_p2 : ((univ \ p.1).erase ((univ \ p.1).min' hne_p1)).Nonempty := card_pos.mp (by
      have := hcomp_card p hp; have := card_erase_add_one (min'_mem _ hne_p1); omega)
    have hne_q2 : ((univ \ q.1).erase ((univ \ q.1).min' hne_q1)).Nonempty := card_pos.mp (by
      have := hcomp_card q hq; have := card_erase_add_one (min'_mem _ hne_q1); omega)
    simp only [mk2, dif_pos hne_p1, dif_pos hne_p2, dif_pos hne_q1, dif_pos hne_q2] at heq
    exact Prod.ext (Prod.mk.inj heq).1 ((hPu_card_a p hp).2.trans (hPu_card_a q hq).2.symm)
  have hS12_disj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro r hr1 hr2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr1
    obtain ⟨q, hq, hreq⟩ := mem_image.mp hr2
    have hne_p : (univ \ p.1).Nonempty := card_pos.mp (by have := hcomp_card p hp; omega)
    have hne_q1 : (univ \ q.1).Nonempty := card_pos.mp (by have := hcomp_card q hq; omega)
    have hne_q2 : ((univ \ q.1).erase ((univ \ q.1).min' hne_q1)).Nonempty := card_pos.mp (by
      have := hcomp_card q hq; have := card_erase_add_one (min'_mem _ hne_q1); omega)
    simp only [mk1, mk2, dif_pos hne_p, dif_pos hne_q1, dif_pos hne_q2] at hreq
    have h1eq : q.1 = p.1 := (Prod.mk.inj hreq).1
    have h2eq : univ.erase (((univ \ q.1).erase ((univ \ q.1).min' hne_q1)).min' hne_q2) =
        univ.erase ((univ \ p.1).min' hne_p) := (Prod.mk.inj hreq).2
    have hmin_eq : ((univ \ q.1).erase ((univ \ q.1).min' hne_q1)).min' hne_q2 =
        (univ \ p.1).min' hne_p := by
      by_contra hne
      have hmem : (univ \ p.1).min' hne_p ∈ univ.erase (((univ \ q.1).erase ((univ \ q.1).min' hne_q1)).min' hne_q2) :=
        mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩
      rw [h2eq] at hmem
      exact notMem_erase _ _ hmem
    have hmin_qp : (univ \ q.1).min' hne_q1 = (univ \ p.1).min' hne_p := by
      congr 1; rw [h1eq]
    have hmem_er := min'_mem ((univ \ q.1).erase ((univ \ q.1).min' hne_q1)) hne_q2
    rw [hmin_eq, ← hmin_qp] at hmem_er
    exact notMem_erase _ _ hmem_er
  have hkeep_disj : Disjoint (primeSet g \ Pu) (S1 ∪ S2) := by
    rw [disjoint_left]
    intro r hr1 hr2
    exact (mem_sdiff.mp (union_subset hS1_sub hS2_sub hr2)).2 (mem_sdiff.mp hr1).1
  have htotal_sub : (primeSet g \ Pu) ∪ (S1 ∪ S2) ⊆ primeSet g' :=
    union_subset hkeep ((union_subset hS1_sub hS2_sub).trans sdiff_subset)
  have hPu_sub : Pu ⊆ primeSet g := filter_subset _ _
  have hlt : (primeSet g).card < (primeSet g').card := by
    have h1 := card_le_card htotal_sub
    rw [card_union_of_disjoint hkeep_disj, card_union_of_disjoint hS12_disj,
      card_sdiff_of_subset hPu_sub, hS1_card, hS2_card] at h1
    have hpos : 0 < Pu.card := hPu_nonempty.card_pos
    have hle_pg : Pu.card ≤ (primeSet g).card := card_le_card hPu_sub
    omega
  have hle_sup := primeCount_le_sup_of_symm hsym'
  rw [primeCount_eq_card_primeSet g] at hopt
  rw [primeCount_eq_card_primeSet g'] at hle_sup
  omega

private lemma case_del {n : ℕ} {f g : TruthSet n} {z : Assignment n}
    (hsym : ∀ x y : Assignment n, x.card = y.card → (x ∈ g ↔ y ∈ g))
    (hopt : primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount)
    (hdiff : ∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g))
    (hzg : z ∈ g) (hzf : z ∉ f) :
    primeCount f ≤ ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount := by
  by_cases hz_end : z.card = 0 ∨ z.card = n
  · apply primeCount_le_sup_of_symm
    rw [symmetric_iff]
    intro x y hxy
    by_cases hxz : x = z
    · subst hxz
      have hyz : y = x := by
        rcases hz_end with h0 | hn
        · rw [card_eq_zero.mp (hxy.symm.trans h0), card_eq_zero.mp h0]
        · rw [eq_univ_of_card y (by simpa using hxy.symm.trans hn),
            eq_univ_of_card x (by simpa using hn)]
      rw [hyz]
    · have hyz : y ≠ z := by
        intro hy
        apply hxz
        rcases hz_end with h0 | hn
        · rw [card_eq_zero.mp (hxy.trans (hy.symm ▸ h0)), card_eq_zero.mp h0]
        · rw [eq_univ_of_card x (by simpa using hxy.trans (hy.symm ▸ hn)),
            eq_univ_of_card z (by simpa using hn)]
      rw [hdiff x hxz, hdiff y hyz, hsym x y hxy]
  · have hz_pos : 1 ≤ z.card := by omega
    have hz_lt : z.card < n := by
      have hle : z.card ≤ n := by simpa using card_le_univ z
      omega
    have hfg : ∀ x ∈ f, x ∈ g := by
      intro x hxf
      have hxz : x ≠ z := fun h => hzf (h ▸ hxf)
      exact (hdiff x hxz).mp hxf
    rw [← hopt, primeCount_eq_card_primeSet f, primeCount_eq_card_primeSet g]
    refine card_le_card fun p hp => ?_
    rw [mem_primeSet_iff] at hp ⊢
    rcases hp with ⟨himp, hdown, hup⟩
    have hnz : ¬ (p.1 ⊆ z ∧ z ⊆ p.2) := fun h => hzf (himp.2 z h.1 h.2)
    refine ⟨⟨himp.1, fun x hx1 hx2 => hfg x (himp.2 x hx1 hx2)⟩, ?_, ?_⟩
    · intro i hi hbad
      have hhit : p.1.erase i ⊆ z ∧ z ⊆ p.2 := by
        by_contra hnot
        apply hdown i hi
        refine ⟨hbad.1, fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := fun h => hnot ⟨h ▸ hx1, h ▸ hx2⟩
        exact (hdiff x hxz).mpr (hbad.2 x hx1 hx2)
      have hinz : i ∉ z := fun hiz =>
        hnz ⟨fun k hk => if hki : k = i then hki ▸ hiz else hhit.1 (mem_erase.mpr ⟨hki, hk⟩), hhit.2⟩
      by_cases hother : ∃ k ∈ p.1, k ≠ i
      · obtain ⟨k, hk, hki⟩ := hother
        apply hdown k hk
        refine ⟨(erase_subset k p.1).trans himp.1, fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := fun h =>
          hinz (h ▸ hx1 (mem_erase.mpr ⟨Ne.symm hki, hi⟩))
        have hcard_eq : (p.1.erase k).card = (p.1.erase i).card := by
          have hc1 := card_erase_add_one hk
          have hc2 := card_erase_add_one hi
          omega
        have hge : (p.1.erase i).card ≤ x.card := hcard_eq ▸ card_le_card hx1
        have hle : x.card ≤ p.2.card := card_le_card hx2
        exact (hdiff x hxz).mpr (isImp_of_symm_card hsym hbad hge hle)
      · have hp1_eq : p.1.erase i = ∅ := by
          ext k
          simp only [mem_erase, notMem_empty, iff_false, not_and]
          intro hki hk
          exact hother ⟨k, hk, hki⟩
        rw [hp1_eq] at hbad
        have hlt_hi : z.card < p.2.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hhit.2, fun h => hinz (h ▸ himp.1 hi)⟩)
        exact no_zero_run_ge_two hsym hopt hbad (by omega)
    · intro j hj hbad
      have hhit : p.1 ⊆ z ∧ z ⊆ insert j p.2 := by
        by_contra hnot
        apply hup j hj
        refine ⟨hbad.1, fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := fun h => hnot ⟨h ▸ hx1, h ▸ hx2⟩
        exact (hdiff x hxz).mpr (hbad.2 x hx1 hx2)
      have hjz : j ∈ z := by
        by_contra hjnz
        refine hnz ⟨hhit.1, fun k hk => ?_⟩
        rcases mem_insert.mp (hhit.2 hk) with rfl | hkp
        · exact absurd hk hjnz
        · exact hkp
      by_cases hother : ∃ k : Fin n, k ∉ p.2 ∧ k ≠ j
      · obtain ⟨k, hk, hkj⟩ := hother
        apply hup k hk
        refine ⟨himp.1.trans (subset_insert k p.2), fun x hx1 hx2 => ?_⟩
        have hxz : x ≠ z := by
          intro h
          have hjx : j ∈ insert k p.2 := hx2 (h ▸ hjz)
          rcases mem_insert.mp hjx with hjk | hjp
          · exact hkj hjk.symm
          · exact hj hjp
        have hcard_eq : (insert k p.2).card = (insert j p.2).card := by
          rw [card_insert_of_notMem hk, card_insert_of_notMem hj]
        have hge : p.1.card ≤ x.card := card_le_card hx1
        have hle : x.card ≤ (insert j p.2).card := hcard_eq ▸ card_le_card hx2
        exact (hdiff x hxz).mpr (isImp_of_symm_card hsym hbad hge hle)
      · have hp2_eq : insert j p.2 = univ := by
          ext k
          simp only [mem_insert, mem_univ, iff_true]
          by_cases hkj : k = j
          · exact Or.inl hkj
          · right
            by_contra hnk
            exact hother ⟨k, hnk, hkj⟩
        rw [hp2_eq] at hbad
        have hlt_lo : p.1.card < z.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hhit.1, fun h => hj (himp.1 (h ▸ hjz))⟩)
        exact no_univ_run_le_sub_two hsym hopt hbad (by omega)

end OMA.P_oeis_a109385_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a109385_R1_H2_R1_H2_R1.H1 := by
  intro n f g z hsym_b hopt hdiff
  have hsym := (OMA.P_oeis_a109385_R1_H2_R1_H2_R1_H1.symmetric_iff g).mp hsym_b
  by_cases hzg : z ∈ g
  · by_cases hzf : z ∈ f
    · have heq : f = g := by
        ext x
        by_cases hxz : x = z
        · subst hxz; exact iff_of_true hzf hzg
        · exact hdiff x hxz
      rw [heq, hopt]
    · exact OMA.P_oeis_a109385_R1_H2_R1_H2_R1_H1.case_del hsym hopt hdiff hzg hzf
  · by_cases hzf : z ∈ f
    · rw [← hopt]
      exact OMA.P_oeis_a109385_R1_H2_R1_H2_R1_H1.case_add hsym hopt hdiff hzg hzf
    · have heq : f = g := by
        ext x
        by_cases hxz : x = z
        · subst hxz; exact iff_of_false hzf hzg
        · exact hdiff x hxz
      rw [heq, hopt]
