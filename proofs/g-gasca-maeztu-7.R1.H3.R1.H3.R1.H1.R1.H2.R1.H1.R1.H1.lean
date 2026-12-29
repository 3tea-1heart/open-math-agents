import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Coordinate normalization for the parallel 7-7-6-6 grid

Enumerates the two seven-node traces and the two six-node parallel families,
aligns the matchings against the first matching `h = 0`, recovers the additive
permutations `S h` from the constant sum of intercepts, and rules out a
globally fixed index by comparing the first and second power sums of the
omitted-target intercepts.
-/

namespace GascaMaeztuH1Norm
open Finset
open scoped Classical

private lemma decompose_fin7_hits (g : Fin 7 → ℝ) (d : Fin 6 → ℝ)
    (hd : Function.Injective d) (hhit : ∀ k : Fin 6, ∃ i : Fin 7, g i = d k) :
    ∃ (e : Option (Fin 6) ≃ Fin 7),
      (∀ k : Fin 6, g (e (some k)) = d k) ∧
      ∑ i : Fin 7, g i = (∑ k : Fin 6, d k) + g (e none) := by
  let φ : Fin 6 → Fin 7 := fun k => Classical.choose (hhit k)
  have hφ : ∀ k : Fin 6, g (φ k) = d k := fun k => Classical.choose_spec (hhit k)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    apply hd
    rw [← hφ k₁, ← hφ k₂, h]
  let J : Finset (Fin 7) := Finset.univ.image φ
  have hJ_card : J.card = 6 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
  let rem : Finset (Fin 7) := Finset.univ \ J
  have hrem_union : rem ∪ J = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ J)
  have hrem_disj : Disjoint rem J := disjoint_sdiff_self_left
  have hrem_card : rem.card = 1 := by
    have hc := Finset.card_union_of_disjoint hrem_disj
    rw [hrem_union, Finset.card_univ, Fintype.card_fin, hJ_card] at hc
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hrem_card
  have ha_not_J : a ∉ J := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
  let f : Option (Fin 6) → Fin 7 := fun x => match x with
    | some k => φ k
    | none => a
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some k =>
        exfalso
        change a = φ k at hxy
        exact ha_not_J (hxy ▸ Finset.mem_image_of_mem φ (Finset.mem_univ k))
    | some k₁ =>
      cases y with
      | none =>
        exfalso
        change φ k₁ = a at hxy
        exact ha_not_J (hxy.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ k₁))
      | some k₂ =>
        exact congrArg some (hφ_inj hxy)
  let e : Option (Fin 6) ≃ Fin 7 :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨e, fun k => hφ k, ?_⟩
  have hsum : ∑ i : Fin 7, g i = g a + ∑ i ∈ J, g i := by
    calc ∑ i : Fin 7, g i
        = ∑ i ∈ rem ∪ J, g i := by rw [hrem_union]
      _ = (∑ i ∈ rem, g i) + ∑ i ∈ J, g i := Finset.sum_union hrem_disj
      _ = g a + ∑ i ∈ J, g i := by rw [ha, Finset.sum_singleton]
  have hJsum : ∑ i ∈ J, g i = ∑ k : Fin 6, d k := by
    rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
    exact Finset.sum_congr rfl (fun k _ => hφ k)
  change ∑ i : Fin 7, g i = (∑ k : Fin 6, d k) + g a
  linarith

private lemma fin7_perm_of_hits (g₀ g₁ : Fin 7 → ℝ) (d : Fin 6 → ℝ)
    (hd : Function.Injective d)
    (h0 : ∀ k : Fin 6, ∃ i : Fin 7, g₀ i = d k)
    (h1 : ∀ k : Fin 6, ∃ i : Fin 7, g₁ i = d k)
    (hsum : ∑ i : Fin 7, g₁ i = ∑ i : Fin 7, g₀ i) :
    ∃ S : Equiv.Perm (Fin 7), ∀ i : Fin 7, g₁ i = g₀ (S i) := by
  obtain ⟨e₀, he₀, hs₀⟩ := decompose_fin7_hits g₀ d hd h0
  obtain ⟨e₁, he₁, hs₁⟩ := decompose_fin7_hits g₁ d hd h1
  have hnone : g₁ (e₁ none) = g₀ (e₀ none) := by linarith
  refine ⟨e₁.symm.trans e₀, fun i => ?_⟩
  obtain ⟨x, rfl⟩ := e₁.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | none => exact hnone
  | some k => rw [he₁ k, he₀ k]

private lemma no_fixed_point (X Y : Fin 7 → ℝ) (c : Fin 6 → ℝ) (t : ℝ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (hc : Function.Injective c)
    (hsum_eq : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (hmiss : ∀ h j, (∃ i, t * X i + Y (P h i) = c j) ↔ j ≠ h) :
    ∀ i₀ : Fin 7, ∃ h : Fin 6, P h i₀ ≠ i₀ := by
  intro i₀
  by_contra hno
  have hfix : ∀ h : Fin 6, P h i₀ = i₀ :=
    fun h => Classical.not_not.mp (fun hne => hno ⟨h, hne⟩)
  let I : Finset (Fin 7) := Finset.univ.erase i₀
  have hI_card : I.card = 6 := by simp [I]
  have hP_sum (h : Fin 6) (F : Fin 7 → ℝ) : ∑ i ∈ I, F (P h i) = ∑ i ∈ I, F i := by
    have hall : ∑ i : Fin 7, F (P h i) = ∑ i : Fin 7, F i := Equiv.sum_comp (P h) F
    have h1 : ∑ i : Fin 7, F (P h i) = F (P h i₀) + ∑ i ∈ I, F (P h i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have h2 : ∑ i : Fin 7, F i = F i₀ + ∑ i ∈ I, F i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hfix h] at h1
    linarith
  have hXY_const (h : Fin 6) : ∑ i ∈ I, X i * Y (P h i) = ∑ i ∈ I, X i * Y i := by
    have hsq_all : ∑ i : Fin 7, (X i + Y (P h i)) ^ 2 = ∑ i : Fin 7, (X i + Y i) ^ 2 := by
      calc ∑ i : Fin 7, (X i + Y (P h i)) ^ 2
          = ∑ i : Fin 7, (X (S h i) + Y (S h i)) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by rw [hsum_eq h i])
        _ = ∑ i : Fin 7, (X i + Y i) ^ 2 :=
            Equiv.sum_comp (S h) (fun i => (X i + Y i) ^ 2)
    have h1 : ∑ i : Fin 7, (X i + Y (P h i)) ^ 2 =
        (X i₀ + Y (P h i₀)) ^ 2 + ∑ i ∈ I, (X i + Y (P h i)) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have h2 : ∑ i : Fin 7, (X i + Y i) ^ 2 =
        (X i₀ + Y i₀) ^ 2 + ∑ i ∈ I, (X i + Y i) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hfix h] at h1
    have hsq_I : ∑ i ∈ I, (X i + Y (P h i)) ^ 2 = ∑ i ∈ I, (X i + Y i) ^ 2 := by linarith
    have hexp_h : ∑ i ∈ I, (X i + Y (P h i)) ^ 2 =
        (∑ i ∈ I, (X i) ^ 2) + 2 * (∑ i ∈ I, X i * Y (P h i)) + ∑ i ∈ I, (Y (P h i)) ^ 2 := by
      have hpt : ∀ i ∈ I, (X i + Y (P h i)) ^ 2 =
          (X i) ^ 2 + 2 * (X i * Y (P h i)) + (Y (P h i)) ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hexp_0 : ∑ i ∈ I, (X i + Y i) ^ 2 =
        (∑ i ∈ I, (X i) ^ 2) + 2 * (∑ i ∈ I, X i * Y i) + ∑ i ∈ I, (Y i) ^ 2 := by
      have hpt : ∀ i ∈ I, (X i + Y i) ^ 2 =
          (X i) ^ 2 + 2 * (X i * Y i) + (Y i) ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hY2 := hP_sum h (fun i => (Y i) ^ 2)
    linarith
  let u : Fin 6 → Fin 7 → ℝ := fun h i => t * X i + Y (P h i)
  have hu1 (h : Fin 6) : ∑ i ∈ I, u h i = t * (∑ i ∈ I, X i) + ∑ i ∈ I, Y i := by
    have hpt : ∑ i ∈ I, u h i = t * (∑ i ∈ I, X i) + ∑ i ∈ I, Y (P h i) := by
      simp only [u, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hpt, hP_sum h Y]
  have hu2 (h : Fin 6) : ∑ i ∈ I, (u h i) ^ 2 =
      t ^ 2 * (∑ i ∈ I, (X i) ^ 2) + 2 * t * (∑ i ∈ I, X i * Y i) + ∑ i ∈ I, (Y i) ^ 2 := by
    have hpt : ∀ i ∈ I, (u h i) ^ 2 =
        t ^ 2 * (X i) ^ 2 + 2 * t * (X i * Y (P h i)) + (Y (P h i)) ^ 2 := fun i _ => by
      dsimp only [u]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hXY_const h, hP_sum h (fun i => (Y i) ^ 2)]
  have hi₀_ne (h j : Fin 6) : u h i₀ ≠ c j := by
    intro heq
    have hmem : ∃ i, t * X i + Y (P j i) = c j := ⟨i₀, by
      change u j i₀ = c j
      have hsame : u j i₀ = u h i₀ := by simp only [u, hfix j, hfix h]
      rw [hsame, heq]⟩
    exact ((hmiss j j).mp hmem) rfl
  have hextra (h : Fin 6) : ∃ e : ℝ, e ≠ c h ∧
      ∑ i ∈ I, u h i = (∑ j : Fin 6, c j) - c h + e ∧
      ∑ i ∈ I, (u h i) ^ 2 = (∑ j : Fin 6, (c j) ^ 2) - (c h) ^ 2 + e ^ 2 := by
    let Jc : Finset (Fin 6) := Finset.univ.erase h
    have hJc_card : Jc.card = 5 := by simp [Jc]
    let φ : Fin 6 → Fin 7 := fun j =>
      if hj : j ≠ h then Classical.choose ((hmiss h j).mpr hj) else i₀
    have hφ_val : ∀ j ∈ Jc, u h (φ j) = c j := by
      intro j hj
      have hne : j ≠ h := Finset.ne_of_mem_erase hj
      simp only [φ, dif_pos hne]
      exact Classical.choose_spec ((hmiss h j).mpr hne)
    have hφ_mem : ∀ j ∈ Jc, φ j ∈ I := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact hi₀_ne h j (heq ▸ hφ_val j hj)
    have hφ_inj : Set.InjOn φ ↑Jc := by
      intro j₁ hj₁ j₂ hj₂ hEq
      apply hc
      rw [← hφ_val j₁ hj₁, ← hφ_val j₂ hj₂, hEq]
    let K : Finset (Fin 7) := Jc.image φ
    have hKI : K ⊆ I := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact hφ_mem j hj
    have hK_card : K.card = 5 := by
      rw [Finset.card_image_of_injOn hφ_inj, hJc_card]
    let rem : Finset (Fin 7) := I \ K
    have hrem_union : rem ∪ K = I := Finset.sdiff_union_of_subset hKI
    have hrem_disj : Disjoint rem K := disjoint_sdiff_self_left
    have hrem_card : rem.card = 1 := by
      have hc' := Finset.card_union_of_disjoint hrem_disj
      rw [hrem_union, hI_card, hK_card] at hc'
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hrem_card
    have hsum_F (F : ℝ → ℝ) :
        ∑ i ∈ I, F (u h i) = (∑ j : Fin 6, F (c j)) - F (c h) + F (u h a) := by
      have hsplit : ∑ i ∈ I, F (u h i) = F (u h a) + ∑ i ∈ K, F (u h i) := by
        calc ∑ i ∈ I, F (u h i)
            = ∑ i ∈ rem ∪ K, F (u h i) := by rw [hrem_union]
          _ = (∑ i ∈ rem, F (u h i)) + ∑ i ∈ K, F (u h i) := Finset.sum_union hrem_disj
          _ = F (u h a) + ∑ i ∈ K, F (u h i) := by rw [ha, Finset.sum_singleton]
      have hKsum : ∑ i ∈ K, F (u h i) = ∑ j ∈ Jc, F (c j) := by
        rw [Finset.sum_image hφ_inj]
        exact Finset.sum_congr rfl (fun j hj => by rw [hφ_val j hj])
      have hJc_sum : F (c h) + ∑ j ∈ Jc, F (c j) = ∑ j : Fin 6, F (c j) :=
        Finset.add_sum_erase Finset.univ (fun j => F (c j)) (Finset.mem_univ h)
      linarith
    refine ⟨u h a, ?_, hsum_F id, hsum_F (fun x => x ^ 2)⟩
    intro heq
    exact ((hmiss h h).mp ⟨a, heq⟩) rfl
  obtain ⟨e₀, he₀_ne, h0_1, h0_2⟩ := hextra (0 : Fin 6)
  obtain ⟨e₁, he₁_ne, h1_1, h1_2⟩ := hextra (1 : Fin 6)
  have hs1 : (∑ j : Fin 6, c j) - c 0 + e₀ = (∑ j : Fin 6, c j) - c 1 + e₁ := by
    rw [← h0_1, ← h1_1, hu1 0, hu1 1]
  have hs2 : (∑ j : Fin 6, (c j) ^ 2) - (c 0) ^ 2 + e₀ ^ 2 =
      (∑ j : Fin 6, (c j) ^ 2) - (c 1) ^ 2 + e₁ ^ 2 := by
    rw [← h0_2, ← h1_2, hu2 0, hu2 1]
  have he1_eq : e₁ = e₀ - c 0 + c 1 := by linarith
  have hsq_eq : e₁ ^ 2 - (c 1) ^ 2 = e₀ ^ 2 - (c 0) ^ 2 := by linarith
  rw [he1_eq] at hsq_eq
  have hid : 2 * (e₀ - c 0) * (c 1 - c 0) =
      (e₀ - c 0 + c 1) ^ 2 - (c 1) ^ 2 - (e₀ ^ 2 - (c 0) ^ 2) := by ring
  have hprod : 2 * (e₀ - c 0) * (c 1 - c 0) = 0 := by linarith
  have hzero : e₀ - c 0 = 0 ∨ c 1 - c 0 = 0 := by
    rcases mul_eq_zero.mp hprod with h2 | hc01
    · rcases mul_eq_zero.mp h2 with h20 | he
      · norm_num at h20
      · exact Or.inl he
    · exact Or.inr hc01
  rcases hzero with he | hc01
  · exact he₀_ne (sub_eq_zero.mp he)
  · have h10 : (1 : Fin 6) = (0 : Fin 6) := hc (sub_eq_zero.mp hc01)
    exact (by decide : (1 : Fin 6) ≠ (0 : Fin 6)) h10

private theorem main_impl : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B C D U s t u v r w hA hB hC hD hCU hDU hCD hs ht huv hu_nz hcov hC_iff hD_u
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hr_eq : u x₀ = r := (hC_iff x₀ (hCU hx₀)).mp hx₀
  have hr_ne : r ≠ 0 := hr_eq ▸ hu_nz x₀ (hCU hx₀)
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y₀, hy₀⟩ := hD_ne
  have hw_eq : u y₀ = w := hD_u y₀ hy₀
  have hw_ne : w ≠ 0 := hw_eq ▸ hu_nz y₀ (hDU hy₀)
  have hy₀_not_C : y₀ ∉ C := Finset.disjoint_right.mp hCD hy₀
  have hrw_ne : r ≠ w := fun h => hy₀_not_C ((hC_iff y₀ (hDU hy₀)).mpr (hw_eq.trans h.symm))
  let t_val : ℝ := r / w
  have ht_ne0 : t_val ≠ 0 := div_ne_zero hr_ne hw_ne
  have ht_ne1 : t_val ≠ 1 := fun h => hrw_ne ((div_eq_one_iff_eq hw_ne).mp h)
  have hA_card : Fintype.card A = 7 := by rw [Fintype.card_coe, hA]
  have hC_card : Fintype.card C = 6 := by rw [Fintype.card_coe, hC]
  have hD_card : Fintype.card D = 6 := by rw [Fintype.card_coe, hD]
  let eA : Fin 7 ≃ A := (Fintype.equivFinOfCardEq hA_card).symm
  let eC : Fin 6 ≃ C := (Fintype.equivFinOfCardEq hC_card).symm
  let eD : Fin 6 ≃ D := (Fintype.equivFinOfCardEq hD_card).symm
  let f : Fin 6 → (ℝ × ℝ → ℝ × ℝ) := fun h => Classical.choose (hcov (eC h).1 (eC h).2)
  have hf_spec (h : Fin 6) : A.image (f h) = B ∧
      ∀ y ∈ U, (∃ p ∈ A, t (f h p) = u y * s p + v y) ↔ y ≠ (eC h).1 :=
    Classical.choose_spec (hcov (eC h).1 (eC h).2)
  have hf_img (h : Fin 6) : A.image (f h) = B := (hf_spec h).1
  have hf_cov (h : Fin 6) : ∀ y ∈ U, (∃ p ∈ A, t (f h p) = u y * s p + v y) ↔ y ≠ (eC h).1 :=
    (hf_spec h).2
  have hf_inj (h : Fin 6) : Set.InjOn (f h) ↑A :=
    Finset.injOn_of_card_image_eq (by rw [hf_img h, hA, hB])
  have hf_mem (h : Fin 6) (p : A) : f h p.1 ∈ B := by
    rw [← hf_img h]
    exact Finset.mem_image_of_mem (f h) p.2
  let eB (h : Fin 6) : Fin 7 ≃ B :=
    Equiv.ofBijective (fun i => ⟨f h (eA i).1, hf_mem h (eA i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
        fun i j hij => by
          have hval : f h (eA i).1 = f h (eA j).1 := congrArg Subtype.val hij
          exact eA.injective (Subtype.ext (hf_inj h (eA i).2 (eA j).2 hval)),
        by rw [Fintype.card_fin, Fintype.card_coe, hB]⟩)
  let P : Fin 6 → Equiv.Perm (Fin 7) := fun h => (eB h).trans (eB 0).symm
  have hP0 : P 0 = Equiv.refl _ := Equiv.self_trans_symm (eB 0)
  have hP_eq (h : Fin 6) (i : Fin 7) : f 0 (eA (P h i)).1 = f h (eA i).1 :=
    congrArg Subtype.val (Equiv.apply_symm_apply (eB 0) (eB h i))
  let X : Fin 7 → ℝ := fun i => w * s (eA i).1
  let Y : Fin 7 → ℝ := fun i => - t (f 0 (eA i).1)
  let c : Fin 6 → ℝ := fun j => - v (eC j).1
  let d : Fin 6 → ℝ := fun k => - v (eD k).1
  have hX_inj : Function.Injective X := by
    intro i j hij
    have hs_eq : s (eA i).1 = s (eA j).1 := mul_left_cancel₀ hw_ne hij
    exact eA.injective (Subtype.ext (hs (eA i).2 (eA j).2 hs_eq))
  have hY_inj : Function.Injective Y := by
    intro i j hij
    have ht_eq : t (f 0 (eA i).1) = t (f 0 (eA j).1) := neg_injective hij
    have hf_eq : f 0 (eA i).1 = f 0 (eA j).1 := ht (hf_mem 0 (eA i)) (hf_mem 0 (eA j)) ht_eq
    exact eA.injective (Subtype.ext (hf_inj 0 (eA i).2 (eA j).2 hf_eq))
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ hjj
    have hv_eq : v (eC j₁).1 = v (eC j₂).1 := neg_injective hjj
    have hu_eq : u (eC j₁).1 = u (eC j₂).1 := by
      rw [(hC_iff (eC j₁).1 (hCU (eC j₁).2)).mp (eC j₁).2,
          (hC_iff (eC j₂).1 (hCU (eC j₂).2)).mp (eC j₂).2]
    have hp_eq : (u (eC j₁).1, v (eC j₁).1) = (u (eC j₂).1, v (eC j₂).1) := Prod.ext hu_eq hv_eq
    exact eC.injective (Subtype.ext (huv (hCU (eC j₁).2) (hCU (eC j₂).2) hp_eq))
  have hd_inj : Function.Injective d := by
    intro k₁ k₂ hkk
    have hv_eq : v (eD k₁).1 = v (eD k₂).1 := neg_injective hkk
    have hu_eq : u (eD k₁).1 = u (eD k₂).1 := by
      rw [hD_u (eD k₁).1 (eD k₁).2, hD_u (eD k₂).1 (eD k₂).2]
    have hp_eq : (u (eD k₁).1, v (eD k₁).1) = (u (eD k₂).1, v (eD k₂).1) := Prod.ext hu_eq hv_eq
    exact eD.injective (Subtype.ext (huv (hDU (eD k₁).2) (hDU (eD k₂).2) hp_eq))
  have hhit_d (h : Fin 6) (k : Fin 6) : ∃ i : Fin 7, X i + Y (P h i) = d k := by
    have hne : (eD k).1 ≠ (eC h).1 := fun heq =>
      Finset.disjoint_left.mp hCD (eC h).2 (heq ▸ (eD k).2)
    obtain ⟨p, hp, heq⟩ := (hf_cov h (eD k).1 (hDU (eD k).2)).mpr hne
    refine ⟨eA.symm ⟨p, hp⟩, ?_⟩
    have hp_val : (eA (eA.symm ⟨p, hp⟩)).1 = p := congrArg Subtype.val (eA.apply_symm_apply ⟨p, hp⟩)
    dsimp only [X, Y, d]
    rw [hP_eq, hp_val]
    rw [hD_u (eD k).1 (eD k).2] at heq
    linarith
  have hhit_d0 (k : Fin 6) : ∃ i : Fin 7, X i + Y i = d k := by
    obtain ⟨i, hi⟩ := hhit_d 0 k
    rw [hP0] at hi
    exact ⟨i, hi⟩
  have hcard6 : 6 ≤ (Finset.univ.image (fun i : Fin 7 => X i + Y i)).card := by
    have hsub : Finset.univ.image d ⊆ Finset.univ.image (fun i : Fin 7 => X i + Y i) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi⟩ := hhit_d0 k
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hdc : (Finset.univ.image d).card = 6 := by
      rw [Finset.card_image_of_injective _ hd_inj, Finset.card_fin]
    exact hdc ▸ Finset.card_le_card hsub
  have hS_ex (h : Fin 6) : ∃ S_h : Equiv.Perm (Fin 7),
      ∀ i : Fin 7, X i + Y (P h i) = X (S_h i) + Y (S_h i) := by
    apply GascaMaeztuH1Norm.fin7_perm_of_hits (fun i => X i + Y i) (fun i => X i + Y (P h i)) d
      hd_inj hhit_d0 (hhit_d h)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp (P h) Y]
  let S : Fin 6 → Equiv.Perm (Fin 7) := fun h =>
    if h = 0 then Equiv.refl _ else Classical.choose (hS_ex h)
  have hS0 : S 0 = Equiv.refl _ := if_pos rfl
  have hS_eq (h : Fin 6) (i : Fin 7) : X i + Y (P h i) = X (S h i) + Y (S h i) := by
    by_cases hh : h = 0
    · subst hh
      simp only [hP0, hS0, Equiv.refl_apply]
    · simp only [S, if_neg hh]
      exact Classical.choose_spec (hS_ex h) i
  have hmiss (h j : Fin 6) : (∃ i : Fin 7, t_val * X i + Y (P h i) = c j) ↔ j ≠ h := by
    have hstep : (∃ i : Fin 7, t_val * X i + Y (P h i) = c j) ↔
        (∃ p ∈ A, t (f h p) = u (eC j).1 * s p + v (eC j).1) := by
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨(eA i).1, (eA i).2, ?_⟩
        dsimp only [t_val, X, Y, c] at hi
        rw [hP_eq] at hi
        have hmul : r / w * (w * s (eA i).1) = r * s (eA i).1 := by
          calc r / w * (w * s (eA i).1) = (r / w * w) * s (eA i).1 := by ring
            _ = r * s (eA i).1 := by rw [div_mul_cancel₀ r hw_ne]
        rw [hmul] at hi
        rw [(hC_iff (eC j).1 (hCU (eC j).2)).mp (eC j).2]
        linarith
      · rintro ⟨p, hp, heq⟩
        refine ⟨eA.symm ⟨p, hp⟩, ?_⟩
        have hp_val : (eA (eA.symm ⟨p, hp⟩)).1 = p :=
          congrArg Subtype.val (eA.apply_symm_apply ⟨p, hp⟩)
        dsimp only [t_val, X, Y, c]
        rw [hP_eq, hp_val]
        have hmul : r / w * (w * s p) = r * s p := by
          calc r / w * (w * s p) = (r / w * w) * s p := by ring
            _ = r * s p := by rw [div_mul_cancel₀ r hw_ne]
        rw [hmul]
        rw [(hC_iff (eC j).1 (hCU (eC j).2)).mp (eC j).2] at heq
        linarith
    rw [hstep, hf_cov h (eC j).1 (hCU (eC j).2)]
    constructor
    · intro hne heq
      exact hne (congrArg (fun k => (eC k).1) heq)
    · intro hne heq
      exact hne (eC.injective (Subtype.ext heq))
  have hnofix : ∀ i : Fin 7, ∃ h : Fin 6, P h i ≠ i :=
    GascaMaeztuH1Norm.no_fixed_point X Y c t_val P S hc_inj hS_eq hmiss
  exact ⟨X, Y, c, t_val, P, S, hX_inj, hY_inj, hc_inj, ht_ne0, ht_ne1, hP0, hS0,
    hcard6, hS_eq, hmiss, hnofix⟩

end GascaMaeztuH1Norm

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  GascaMaeztuH1Norm.main_impl

