import OMAReductions.R_erdos_866_R1

section
open Finset OMA.R_erdos_866_R1 OMA.S_erdos_866

lemma u45_free (u : ℕ) (A D : Finset ℕ) (hD : D ⊆ Icc (u + 1) (u + 2 ^ 132))
    (hA : ∀ x ∈ D, 2 * x ∈ A) (hc : 2 ^ 126 ≤ D.card) : HasPairwiseSums 4 A := by
  have key : ∀ n ≤ 4, ∃ S T : Finset ℕ, S ⊆ D ∧ T.card = n ∧ 2 ^ (134 - 2 ^ (n + 3)) ≤ S.card ∧
      ∀ x ∈ S, ∀ U ⊆ T, x + ∑ i ∈ U, i ∈ D := by
    intro n hn
    induction n with
    | zero => exact ⟨D, ∅, Subset.rfl, rfl, hc, fun x hx U hU => by simpa [subset_empty.mp hU]⟩
    | succ n ih =>
      obtain ⟨S, T, hS, hT, hc, h⟩ := ih (by omega)
      replace hn : n < 4 := hn
      have hsize : 4 * T.card + 4 ≤ S.card := le_trans (by rw [hT]; interval_cases n <;> norm_num) hc
      have hpow : 4 * 2 ^ 132 * 2 ^ (134 - 2 ^ (n + 4)) ≤ S.card ^ 2 :=
        le_trans (by interval_cases n <;> norm_num) (Nat.pow_le_pow_left hc 2)
      obtain ⟨d, hd, hB⟩ : ∃ d ∉ T, 2 ^ (134 - 2 ^ (n + 4)) ≤ (S.filter (fun x => x + d ∈ S)).card := by
        by_contra! hh
        have hP : (S ×ˢ S).filter (fun p => p.1 < p.2) ⊆ (T ∪ Icc 1 (2 ^ 132) \ T).biUnion
            (fun d => (S.filter (fun x => x + d ∈ S)).image (fun x => (x, x + d))) := by
          intro p hp
          simp only [mem_filter, mem_product] at hp
          have := mem_Icc.mp (hD (hS hp.1.1))
          have := mem_Icc.mp (hD (hS hp.1.2))
          have he : p.1 + (p.2 - p.1) = p.2 := by omega
          refine mem_biUnion.mpr ⟨p.2 - p.1, ?_,
            mem_image.mpr ⟨p.1, mem_filter.mpr ⟨hp.1.1, he.symm ▸ hp.1.2⟩, by rw [he]⟩⟩
          rw [union_sdiff_self_eq_union]
          exact mem_union_right _ (mem_Icc.mpr (by omega))
        have h1 := card_le_card hP
        rw [card_product_filter_lt, Nat.choose_two_right, Nat.mul_sub_one, union_biUnion] at h1
        have h2 := h1.trans ((card_union_le _ _).trans (add_le_add
          (card_biUnion_le_card_mul _ _ S.card fun _ _ => card_image_le.trans (card_filter_le _ _))
          (card_biUnion_le_card_mul _ _ _ fun d hd => card_image_le.trans (hh d (mem_sdiff.mp hd).2).le)))
        have h5 : (Icc 1 (2 ^ 132) \ T).card ≤ 2 ^ 132 := (card_le_card sdiff_subset).trans (by simp)
        have := Nat.mul_le_mul_right (2 ^ (134 - 2 ^ (n + 4))) h5
        have := Nat.mul_le_mul_right S.card hsize
        rw [add_mul, mul_assoc] at this
        rw [sq] at hpow
        omega
      refine ⟨S.filter (fun x => x + d ∈ S), insert d T, (filter_subset _ _).trans hS,
        by rw [card_insert_of_notMem hd, hT], hB, fun x hx U hU => ?_⟩
      obtain ⟨hx, hxd⟩ := mem_filter.mp hx
      by_cases hdU : d ∈ U
      · rw [← add_sum_erase U _ hdU, ← add_assoc]
        exact h _ hxd _ (subset_insert_iff.mp hU)
      · exact h _ hx _ ((subset_insert_iff_of_notMem hdU).mp hU)
  obtain ⟨S, T, hS, hT, hc', h⟩ := key 4 le_rfl
  obtain ⟨c, hcS⟩ := card_pos.mp (hc'.trans_lt' (by positivity))
  have := mem_Icc.mp (hD (hS hcS))
  let d := T.orderEmbOfFin hT
  refine ⟨fun i => c + 2 * d i, fun i j e => d.injective (by dsimp at e; omega), fun i => by dsimp; omega,
    fun i j hij => ?_⟩
  convert hA _ (h c hcS {d i, d j} (by simp [insert_subset_iff, d, orderEmbOfFin_mem])) using 1
  rw [sum_pair (d.injective.ne hij.ne)]
  ring

lemma u45_sparse (A E : Finset ℕ) (hA : ∀ x ∈ E, 2 * x ∈ A) (hn : ¬ HasPairwiseSums 4 A) (n : ℕ) :
    ∀ u, 64 * (E ∩ Icc (u + 1) (u + n * 2 ^ 132)).card ≤ n * 2 ^ 132 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro u
    have hb : (E ∩ Icc (u + 1) (u + 2 ^ 132)).card < 2 ^ 126 := lt_of_not_ge fun h =>
      hn (u45_free u A _ inter_subset_right (fun x hx => hA x (mem_inter.mp hx).1) h)
    have hs : E ∩ Icc (u + 1) (u + (n + 1) * 2 ^ 132) ⊆
        E ∩ Icc (u + 1) (u + 2 ^ 132) ∪ E ∩ Icc (u + 2 ^ 132 + 1) (u + 2 ^ 132 + n * 2 ^ 132) := by
      intro x hx
      simp only [mem_union, mem_inter, mem_Icc] at hx ⊢
      simp only [hx.1, true_and]
      omega
    have := (card_le_card hs).trans (card_union_le _ _)
    have := ih (u + 2 ^ 132)
    omega

theorem OMA.solution : OMA.R_erdos_866_R1.H1 := by
  refine ⟨4 * 2 ^ 132 + 1, fun N => Nat.sInf_le fun A hA hc => ?_⟩
  by_contra hn
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  let M := (range N).image (fun i => 2 * i + 1) \ A
  have hE : ∀ e ∈ E, (1 ≤ e ∧ e ≤ N) ∧ 2 * e ∈ A := fun e he => by simpa [E] using he
  have hpar : A.card + M.card ≤ N + E.card := by
    have hs : A ⊆ (range N).image (fun i => 2 * i + 1) ∩ A ∪ E.image (2 * ·) := by
      intro x hx
      have hb := mem_Icc.mp (hA hx)
      by_cases h : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨(odd_image N x).mpr ⟨hb.1, hb.2, h⟩, hx⟩)
      · have he : 2 * (x / 2) = x := by omega
        exact mem_union_right _ (mem_image.mpr
          ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rwa [he]⟩, he⟩)
    have := (card_le_card hs).trans (card_union_le _ _)
    have := card_image_le (s := E) (f := (2 * ·))
    have := card_sdiff_add_card_inter ((range N).image (fun i => 2 * i + 1)) A
    rw [odd_card] at this
    simp only [M]
    omega
  have hsp := u45_sparse A E (fun x hx => (hE x hx).2) hn
  obtain ⟨L, hLE, hmax⟩ := E.exists_max_image id (card_pos.mp (by omega))
  have hall : 64 * E.card ≤ (L / 2 ^ 132 + 1) * 2 ^ 132 := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)) (hsp _ 0)
    have := hE x hx
    have : x ≤ L := hmax x hx
    exact mem_inter.mpr ⟨hx, mem_Icc.mpr (by omega)⟩
  obtain ⟨T, hT⟩ : ∃ T, T + 16 * E.card = L := ⟨L - 16 * E.card, by omega⟩
  have htail : 64 * (E.filter (fun x => ¬ x ≤ T)).card ≤ (16 * E.card / 2 ^ 132 + 1) * 2 ^ 132 := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)) (hsp _ T)
    obtain ⟨hx, hxT⟩ := mem_filter.mp hx
    have : x ≤ L := hmax x hx
    exact mem_inter.mpr ⟨hx, mem_Icc.mpr (by omega)⟩
  have hsplit := card_filter_add_card_filter_not (s := E) (fun x => x ≤ T)
  obtain ⟨e, heF, he⟩ := exists_mem_notMem_of_card_lt_card (s := {1, T}) (t := E.filter (fun x => x ≤ T))
    (card_le_two.trans_lt (by omega))
  obtain ⟨heE, heT⟩ := mem_filter.mp heF
  simp only [mem_insert, mem_singleton, not_or] at he
  have := hE e heE
  have := hE L hLE
  obtain ⟨s, hs⟩ : ∃ s, s = L + e := ⟨_, rfl⟩
  let P := (range (8 * E.card)).image (fun j => 2 * j + 2 - s % 2)
  have hPc : P.card = 8 * E.card := by
    rw [card_image_of_injective _ (fun a b h => by omega), card_range]
  obtain ⟨d, hdP, hd⟩ := exists_mem_notMem_of_card_lt_card
    (show (M.image (Nat.dist (s - 1)) ∪ M.image (Nat.dist (s + 1))).card < P.card from
      (card_union_le _ _).trans_lt ((add_le_add card_image_le card_image_le).trans_lt (by omega)))
  have hdb : d % 2 = s % 2 ∧ 1 ≤ d ∧ d ≤ 16 * E.card := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hdP
    rw [mem_range] at hj
    omega
  simp at hd
  have key (m : ℕ) (h1 : m % 2 = 1 ∧ m ≤ 2 * N) (h2 : Nat.dist (s - 1) m = d ∨ Nat.dist (s + 1) m = d) :
      m ∈ A := by
    by_contra hmA
    have : m ∈ M := mem_sdiff.mpr ⟨(odd_image N m).mpr ⟨by omega, h1.2, h1.1⟩, hmA⟩
    exact h2.elim (hd.1 m this) (hd.2 m this)
  apply hn
  refine ⟨![e - 1, e + 1, L - d, L + d], ?_, ?_, ?_⟩
  · refine (Fin.strictMono_iff_lt_succ.mpr fun i => ?_).injective
    fin_cases i <;> simp <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact key _ (by omega) (by unfold Nat.dist; omega)
      | (convert (hE e heE).2 using 1; omega)
      | (convert (hE L hLE).2 using 1; omega)

end
