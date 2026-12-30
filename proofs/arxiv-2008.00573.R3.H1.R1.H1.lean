import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H1

open OMA.S_arxiv_2008_00573 Finset

private lemma card_filter_four_blocks {M : ℕ} {α : Type*} [DecidableEq α]
    (g : Fin M → α) (c : α) :
    (univ.filter fun x : Fin (4 * M) => g ⟨x.val / 4, by have := x.isLt; omega⟩ = c).card =
      4 * (univ.filter fun i : Fin M => g i = c).card := by
  have hbij : (univ.filter fun x : Fin (4 * M) =>
      g ⟨x.val / 4, by have := x.isLt; omega⟩ = c).card =
      ((univ.filter fun i : Fin M => g i = c) ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_bij
      (fun x _ => (⟨x.val / 4, by have := x.isLt; omega⟩, ⟨x.val % 4, by omega⟩)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hx ⊢
      exact hx
    · intro x1 _ x2 _ heq
      have h1 := congrArg (fun p : Fin M × Fin 4 => p.1.val) heq
      have h2 := congrArg (fun p : Fin M × Fin 4 => p.2.val) heq
      dsimp only at h1 h2
      ext
      omega
    · intro y hy
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hy
      refine ⟨⟨4 * y.1.val + y.2.val, by have := y.1.isLt; have := y.2.isLt; omega⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hdiv : (⟨(4 * y.1.val + y.2.val) / 4,
            by have := y.1.isLt; have := y.2.isLt; omega⟩ : Fin M) = y.1 := by
          ext; dsimp only; have := y.2.isLt; omega
        rw [hdiv]
        exact hy
      · ext
        · dsimp only; have := y.2.isLt; omega
        · dsimp only; have := y.2.isLt; omega
  rw [hbij, card_product, card_univ, Fintype.card_fin, mul_comm]

private lemma h1_proof :
    ∀ (n m : ℕ),
      let W := fun (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) =>
        ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
          Function.Involutive p ∧ Function.Involutive q ∧
          (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
          (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
          (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
          (∀ c : Fin n × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
          (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
            ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
            ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
          (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
            (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
      ∀ (k e : ℕ) (a d : Fin n → ℕ) (b t : Fin m → ℕ),
        (∑ i, a i) = 2 * k → (∑ j, b j) = 2 * k →
        (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
        (∀ i, a i ≤ d i ∧ Even (d i - a i)) →
        (∀ j, b j ≤ t j ∧ Even (t j - b j)) →
        (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
          (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
          (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) →
        W k a b → W e d t := by
  classical
  intro n m W k e a d b t hsa hsb hsd hst had hbt hhall hW
  obtain ⟨p, q, v, f, hp, hq, hmov, hlab, hv, hf, hev, hloc, hglob⟩ := hW
  have hke : k ≤ e := by
    have hle : ∑ i : Fin n, a i ≤ ∑ i : Fin n, d i :=
      sum_le_sum fun i _ => (had i).1
    omega
  let r : Fin n → ℕ := fun i => (d i - a i) / 2
  let s : Fin m → ℕ := fun j => (t j - b j) / 2
  have hdr : ∀ i, d i = a i + 2 * r i := by
    intro i
    obtain ⟨hle, ⟨c, hc⟩⟩ := had i
    dsimp only [r]
    omega
  have hts : ∀ j, t j = b j + 2 * s j := by
    intro j
    obtain ⟨hle, ⟨c, hc⟩⟩ := hbt j
    dsimp only [s]
    omega
  have hsr : (∑ i, r i) = e - k := by
    have h1 : ∑ i, d i = (∑ i, a i) + 2 * ∑ i, r i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdr i
    omega
  have hss : (∑ j, s j) = e - k := by
    have h1 : ∑ j, t j = (∑ j, b j) + 2 * ∑ j, s j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => hts j
    omega
  let ι := Σ i : Fin n, Fin (r i)
  let α := Σ j : Fin m, Fin (s j)
  let adj : Fin n → Finset (Fin m) := fun i =>
    univ.filter fun j => ∃ x : Flag k, v x = i ∧ f x = j
  let nbr : ι → Finset α := fun p =>
    (adj p.1).sigma fun j => (univ : Finset (Fin (s j)))
  have hHall_cond : ∀ A : Finset ι, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let I : Finset (Fin n) := A.image Sigma.fst
    let J : Finset (Fin m) := I.biUnion adj
    have hA_le : A.card ≤ ∑ i ∈ I, r i := by
      have hsub : A ⊆ I.sigma fun i => (univ : Finset (Fin (r i))) := by
        intro x hx
        exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst hx, mem_univ _⟩
      calc A.card ≤ (I.sigma fun i => (univ : Finset (Fin (r i)))).card := card_le_card hsub
        _ = ∑ i ∈ I, (univ : Finset (Fin (r i))).card := card_sigma _ _
        _ = ∑ i ∈ I, r i := sum_congr rfl fun i _ => by simp
    have hU_eq : A.biUnion nbr = J.sigma fun j => (univ : Finset (Fin (s j))) := by
      ext y
      rw [mem_biUnion, mem_sigma]
      constructor
      · rintro ⟨x, hxA, hy⟩
        rw [mem_sigma] at hy
        exact ⟨mem_biUnion.mpr ⟨x.1, mem_image_of_mem Sigma.fst hxA, hy.1⟩, hy.2⟩
      · rintro ⟨hyJ, hy2⟩
        obtain ⟨i, hiI, hy1⟩ := mem_biUnion.mp hyJ
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hiI
        exact ⟨x, hxA, mem_sigma.mpr ⟨hy1, hy2⟩⟩
    have hU_card : (A.biUnion nbr).card = ∑ j ∈ J, s j := by
      rw [hU_eq, card_sigma]
      exact sum_congr rfl fun j _ => by simp
    have hIJ_ab : (∑ i ∈ I, a i) ≤ ∑ j ∈ J, b j := by
      have h1 : 2 * ∑ i ∈ I, a i = (univ.filter fun x : Flag k => v x ∈ I).card := by
        rw [mul_sum]
        have hpart : (univ.filter fun x : Flag k => v x ∈ I) =
            I.biUnion (fun i => univ.filter fun x : Flag k => v x = i) := by
          ext x; simp
        rw [hpart, card_biUnion]
        · exact sum_congr rfl fun i _ => (hv i).symm
        · intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro x hx1 hx2
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      have h2 : 2 * ∑ j ∈ J, b j = (univ.filter fun x : Flag k => f x ∈ J).card := by
        rw [mul_sum]
        have hpart : (univ.filter fun x : Flag k => f x ∈ J) =
            J.biUnion (fun j => univ.filter fun x : Flag k => f x = j) := by
          ext x; simp
        rw [hpart, card_biUnion]
        · exact sum_congr rfl fun j _ => (hf j).symm
        · intro j1 _ j2 _ hne
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro x hx1 hx2
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      have hsub : (univ.filter fun x : Flag k => v x ∈ I) ⊆
          (univ.filter fun x : Flag k => f x ∈ J) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact mem_biUnion.mpr ⟨v x, hx, mem_filter.mpr ⟨mem_univ _, x, rfl, rfl⟩⟩
      have hle := card_le_card hsub
      omega
    have hIJ_rs : (∑ i ∈ I, r i) ≤ ∑ j ∈ J, s j := by
      have hdt := hhall I J hIJ_ab
      have h1 : ∑ i ∈ I, d i = (∑ i ∈ I, a i) + 2 * ∑ i ∈ I, r i := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => hdr i
      have h2 : ∑ j ∈ J, t j = (∑ j ∈ J, b j) + 2 * ∑ j ∈ J, s j := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => hts j
      omega
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall_cond
  have hcard_ι : Fintype.card ι = e - k := by
    simp [ι, Fintype.card_sigma, hsr]
  have hcard_α : Fintype.card α = e - k := by
    simp [α, Fintype.card_sigma, hss]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_ι.trans hcard_α.symm⟩
  let e_ι : Fin (e - k) ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  let l : Fin (e - k) → Fin n := fun idx => (e_ι idx).1
  let g : Fin (e - k) → Fin m := fun idx => (φ (e_ι idx)).1
  have hlg_hit : ∀ idx : Fin (e - k), ∃ x : Flag k, v x = l idx ∧ f x = g idx := by
    intro idx
    have hm := hφ_mem (e_ι idx)
    dsimp only [nbr, adj] at hm
    rw [mem_sigma] at hm
    have hm1 := hm.1
    rw [mem_filter] at hm1
    exact hm1.2
  have hl_card : ∀ i : Fin n, (univ.filter fun idx : Fin (e - k) => l idx = i).card = r i := by
    intro i
    have hbij : (univ : Finset (Fin (r i))).card =
        (univ.filter fun idx : Fin (e - k) => l idx = i).card := by
      refine card_bij (fun c _ => e_ι.symm ⟨i, c⟩) ?_ ?_ ?_
      · intro c _
        simp only [mem_filter, mem_univ, true_and, l]
        simp
      · intro c1 _ c2 _ heq
        have h := e_ι.symm.injective heq
        exact eq_of_heq (Sigma.mk.inj h).2
      · intro idx hidx
        have hi : (e_ι idx).1 = i := (mem_filter.mp hidx).2
        rcases h : e_ι idx with ⟨i1, c1⟩
        have hii : i1 = i := by rw [← hi, h]
        subst hii
        exact ⟨c1, mem_univ _, by rw [← h, Equiv.symm_apply_apply]⟩
    rw [← hbij, card_univ, Fintype.card_fin]
  have hg_card : ∀ j : Fin m, (univ.filter fun idx : Fin (e - k) => g idx = j).card = s j := by
    intro j
    let e_α : Fin (e - k) ≃ α := e_ι.trans (Equiv.ofBijective φ hφ_bij)
    have hbij : (univ : Finset (Fin (s j))).card =
        (univ.filter fun idx : Fin (e - k) => g idx = j).card := by
      refine card_bij (fun c _ => e_α.symm ⟨j, c⟩) ?_ ?_ ?_
      · intro c _
        simp only [mem_filter, mem_univ, true_and]
        change (e_α (e_α.symm ⟨j, c⟩)).1 = j
        simp
      · intro c1 _ c2 _ heq
        have h := e_α.symm.injective heq
        exact eq_of_heq (Sigma.mk.inj h).2
      · intro idx hidx
        have hj : (e_α idx).1 = j := (mem_filter.mp hidx).2
        rcases h : e_α idx with ⟨j1, c1⟩
        have hjj : j1 = j := by rw [← hj, h]
        subst hjj
        exact ⟨c1, mem_univ _, by rw [← h, Equiv.symm_apply_apply]⟩
    rw [← hbij, card_univ, Fintype.card_fin]
  let p' : Flag e → Flag e := fun x =>
    if hx : x.val < 4 * k then ⟨(p ⟨x.val, hx⟩).val, by have := (p ⟨x.val, hx⟩).isLt; omega⟩
    else
      let y := x.val - 4 * k
      ⟨4 * k + 4 * (y / 4) + (if y % 2 = 0 then y % 4 + 1 else y % 4 - 1), by
        have := x.isLt; dsimp only [y]; split_ifs <;> omega⟩
  let q' : Flag e → Flag e := fun x =>
    if hx : x.val < 4 * k then ⟨(q ⟨x.val, hx⟩).val, by have := (q ⟨x.val, hx⟩).isLt; omega⟩
    else
      let y := x.val - 4 * k
      ⟨4 * k + 4 * (y / 4) + (if y % 4 < 2 then y % 4 + 2 else y % 4 - 2), by
        have := x.isLt; dsimp only [y]; split_ifs <;> omega⟩
  let v' : Flag e → Fin n := fun x =>
    if hx : x.val < 4 * k then v ⟨x.val, hx⟩
    else l ⟨(x.val - 4 * k) / 4, by have := x.isLt; omega⟩
  let f' : Flag e → Fin m := fun x =>
    if hx : x.val < 4 * k then f ⟨x.val, hx⟩
    else g ⟨(x.val - 4 * k) / 4, by have := x.isLt; omega⟩
  have hsplit_card : ∀ (P : Flag e → Prop) [DecidablePred P],
      (univ.filter P).card =
      (univ.filter fun x : Flag k => P ⟨x.val, by have := x.isLt; omega⟩).card +
      (univ.filter fun y : Fin (4 * (e - k)) => P ⟨4 * k + y.val, by have := y.isLt; omega⟩).card := by
    intro P _
    have hpart := (card_filter_add_card_filter_not (s := univ.filter P)
      (p := fun x : Flag e => x.val < 4 * k)).symm
    rw [hpart]
    congr 1
    · refine card_bij (fun x hx => ⟨x.val, (mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.1
      · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (Fin.val : Flag k → ℕ) heq)
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        refine ⟨⟨x.val, by have := x.isLt; omega⟩, ?_, by ext; rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hx, x.isLt⟩
    · refine card_bij (fun x hx =>
        ⟨x.val - 4 * k, by have := x.isLt; have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        have heq_x : (⟨4 * k + (x.val - 4 * k), by have := x.isLt; omega⟩ : Flag e) = x := by
          ext; dsimp only; omega
        rw [heq_x]
        exact hx.1
      · intro x1 hx1 x2 hx2 heq
        have h1' := (mem_filter.mp hx1).2
        have h2' := (mem_filter.mp hx2).2
        have := congrArg Fin.val heq
        dsimp only at this
        ext; omega
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨⟨4 * k + y.val, by have := y.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hy, by omega⟩
  have hnew_hit : ∀ x : Flag e, ∃ z : Flag k, v z = v' x ∧ f z = f' x := by
    intro x
    by_cases hx : x.val < 4 * k
    · exact ⟨⟨x.val, hx⟩, by simp [v', hx], by simp [f', hx]⟩
    · simpa [v', f', hx] using hlg_hit ⟨(x.val - 4 * k) / 4, by have := x.isLt; omega⟩
  have hp'_ge : ∀ (x : Flag e), ¬ x.val < 4 * k →
      (p' x).val = 4 * k + 4 * ((x.val - 4 * k) / 4) +
        (if (x.val - 4 * k) % 2 = 0 then (x.val - 4 * k) % 4 + 1 else (x.val - 4 * k) % 4 - 1) := by
    intro x hx; simp only [p', hx, dite_false]
  have hq'_ge : ∀ (x : Flag e), ¬ x.val < 4 * k →
      (q' x).val = 4 * k + 4 * ((x.val - 4 * k) / 4) +
        (if (x.val - 4 * k) % 4 < 2 then (x.val - 4 * k) % 4 + 2 else (x.val - 4 * k) % 4 - 2) := by
    intro x hx; simp only [q', hx, dite_false]
  have hp'_nlt : ∀ (x : Flag e), ¬ x.val < 4 * k → ¬ (p' x).val < 4 * k := by
    intro x hx; rw [hp'_ge x hx]; split_ifs <;> omega
  have hq'_nlt : ∀ (x : Flag e), ¬ x.val < 4 * k → ¬ (q' x).val < 4 * k := by
    intro x hx; rw [hq'_ge x hx]; split_ifs <;> omega
  refine ⟨p', q', v', f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x.val < 4 * k
    · ext
      simp only [p', hx, dite_true, (p ⟨x.val, hx⟩).isLt]
      exact congrArg Fin.val (hp ⟨x.val, hx⟩)
    · ext
      rw [hp'_ge _ (hp'_nlt x hx), hp'_ge x hx]
      split_ifs <;> omega
  · intro x
    by_cases hx : x.val < 4 * k
    · ext
      simp only [q', hx, dite_true, (q ⟨x.val, hx⟩).isLt]
      exact congrArg Fin.val (hq ⟨x.val, hx⟩)
    · ext
      rw [hq'_ge _ (hq'_nlt x hx), hq'_ge x hx]
      split_ifs <;> omega
  · intro x
    by_cases hx : x.val < 4 * k
    · have hm := hmov ⟨x.val, hx⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; apply hm.1; ext; have := congrArg Fin.val h; simpa [p', hx] using this
      · intro h; apply hm.2.1; ext; have := congrArg Fin.val h; simpa [q', hx] using this
      · ext
        simp only [p', q', hx, dite_true, (p ⟨x.val, hx⟩).isLt, (q ⟨x.val, hx⟩).isLt]
        exact congrArg Fin.val hm.2.2.1
      · intro h; apply hm.2.2.2; ext; have := congrArg Fin.val h
        simpa [p', q', hx, (q ⟨x.val, hx⟩).isLt] using this
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; rw [hp'_ge x hx] at this; split_ifs at this <;> omega
      · intro h; have := congrArg Fin.val h; rw [hq'_ge x hx] at this; split_ifs at this <;> omega
      · ext
        rw [hp'_ge _ (hq'_nlt x hx), hq'_ge _ (hp'_nlt x hx), hq'_ge x hx, hp'_ge x hx]
        split_ifs <;> omega
      · intro h; have := congrArg Fin.val h
        rw [hp'_ge _ (hq'_nlt x hx), hq'_ge x hx] at this
        split_ifs at this <;> omega
  · intro x
    by_cases hx : x.val < 4 * k
    · exact ⟨by simpa [v', p', hx, (p ⟨x.val, hx⟩).isLt] using (hlab ⟨x.val, hx⟩).1,
        by simpa [f', q', hx, (q ⟨x.val, hx⟩).isLt] using (hlab ⟨x.val, hx⟩).2⟩
    · refine ⟨?_, ?_⟩
      · simp only [v', hx, hp'_nlt x hx, dite_false]
        congr 1; ext; dsimp only; rw [hp'_ge x hx]; split_ifs <;> omega
      · simp only [f', hx, hq'_nlt x hx, dite_false]
        congr 1; ext; dsimp only; rw [hq'_ge x hx]; split_ifs <;> omega
  · intro i
    rw [hsplit_card]
    have h1 : (univ.filter fun x : Flag k => v' ⟨x.val, by have := x.isLt; omega⟩ = i).card = 2 * a i := by
      simpa [v'] using hv i
    have h2 : (univ.filter fun y : Fin (4 * (e - k)) =>
        v' ⟨4 * k + y.val, by have := y.isLt; omega⟩ = i).card = 4 * r i := by
      have heq : (univ.filter fun y : Fin (4 * (e - k)) =>
          v' ⟨4 * k + y.val, by have := y.isLt; omega⟩ = i) =
          (univ.filter fun y : Fin (4 * (e - k)) =>
            l ⟨y.val / 4, by have := y.isLt; omega⟩ = i) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, v', show ¬ (4 * k + y.val < 4 * k) by omega,
          dite_false, show 4 * k + y.val - 4 * k = y.val by omega]
      rw [heq, card_filter_four_blocks, hl_card i]
    rw [h1, h2, hdr i]
    omega
  · intro j
    rw [hsplit_card]
    have h1 : (univ.filter fun x : Flag k => f' ⟨x.val, by have := x.isLt; omega⟩ = j).card = 2 * b j := by
      simpa [f'] using hf j
    have h2 : (univ.filter fun y : Fin (4 * (e - k)) =>
        f' ⟨4 * k + y.val, by have := y.isLt; omega⟩ = j).card = 4 * s j := by
      have heq : (univ.filter fun y : Fin (4 * (e - k)) =>
          f' ⟨4 * k + y.val, by have := y.isLt; omega⟩ = j) =
          (univ.filter fun y : Fin (4 * (e - k)) =>
            g ⟨y.val / 4, by have := y.isLt; omega⟩ = j) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, f', show ¬ (4 * k + y.val < 4 * k) by omega,
          dite_false, show 4 * k + y.val - 4 * k = y.val by omega]
      rw [heq, card_filter_four_blocks, hg_card j]
    rw [h1, h2, hts j]
    omega
  · intro c
    rw [hsplit_card]
    have h1 : Even (univ.filter fun x : Flag k =>
        (v' ⟨x.val, by have := x.isLt; omega⟩, f' ⟨x.val, by have := x.isLt; omega⟩) = c).card := by
      simpa [v', f'] using hev c
    have h2 : (univ.filter fun y : Fin (4 * (e - k)) =>
        (v' ⟨4 * k + y.val, by have := y.isLt; omega⟩, f' ⟨4 * k + y.val, by have := y.isLt; omega⟩) = c).card =
        4 * (univ.filter fun idx : Fin (e - k) => (l idx, g idx) = c).card := by
      have heq : (univ.filter fun y : Fin (4 * (e - k)) =>
          (v' ⟨4 * k + y.val, by have := y.isLt; omega⟩, f' ⟨4 * k + y.val, by have := y.isLt; omega⟩) = c) =
          (univ.filter fun y : Fin (4 * (e - k)) =>
            (l ⟨y.val / 4, by have := y.isLt; omega⟩, g ⟨y.val / 4, by have := y.isLt; omega⟩) = c) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, v', f',
          show ¬ (4 * k + y.val < 4 * k) by omega, dite_false,
          show 4 * k + y.val - 4 * k = y.val by omega]
      rw [heq]
      exact card_filter_four_blocks (fun idx => (l idx, g idx)) c
    rw [h2]
    obtain ⟨c1, hc1⟩ := h1
    exact ⟨c1 + 2 * (univ.filter fun idx : Fin (e - k) => (l idx, g idx) = c).card, by omega⟩
  · intro u hu
    let u0 : Flag k → Bool := fun z => u ⟨z.val, by have := z.isLt; omega⟩
    have hu0 : ∀ z1 z2 : Flag k, (v z1, f z1) = (v z2, f z2) → u0 z1 = u0 z2 := by
      intro z1 z2 hvf
      exact hu ⟨z1.val, by have := z1.isLt; omega⟩ ⟨z2.val, by have := z2.isLt; omega⟩
        (by simpa [v', f'] using hvf)
    have hloc0 := hloc u0 hu0
    refine ⟨?_, ?_⟩
    · intro hp' x y hvxy
      have hp0 : ∀ z : Flag k, u0 (p z) = u0 z := by
        intro z
        have := hp' ⟨z.val, by have := z.isLt; omega⟩
        simpa [u0, p', z.isLt] using this
      obtain ⟨zx, hzxv, hzxf⟩ := hnew_hit x
      obtain ⟨zy, hzyv, hzyf⟩ := hnew_hit y
      have hux : u x = u0 zx :=
        hu x ⟨zx.val, by have := zx.isLt; omega⟩
          (by simp only [v', f', zx.isLt, dite_true, hzxv, hzxf])
      have huy : u y = u0 zy :=
        hu y ⟨zy.val, by have := zy.isLt; omega⟩
          (by simp only [v', f', zy.isLt, dite_true, hzyv, hzyf])
      rw [hux, huy]
      exact hloc0.1 hp0 zx zy (hzxv.trans (hvxy.trans hzyv.symm))
    · intro hq' x y hfxy
      have hq0 : ∀ z : Flag k, u0 (q z) = u0 z := by
        intro z
        have := hq' ⟨z.val, by have := z.isLt; omega⟩
        simpa [u0, q', z.isLt] using this
      obtain ⟨zx, hzxv, hzxf⟩ := hnew_hit x
      obtain ⟨zy, hzyv, hzyf⟩ := hnew_hit y
      have hux : u x = u0 zx :=
        hu x ⟨zx.val, by have := zx.isLt; omega⟩
          (by simp only [v', f', zx.isLt, dite_true, hzxv, hzxf])
      have huy : u y = u0 zy :=
        hu y ⟨zy.val, by have := zy.isLt; omega⟩
          (by simp only [v', f', zy.isLt, dite_true, hzyv, hzyf])
      rw [hux, huy]
      exact hloc0.2 hq0 zx zy (hzxf.trans (hfxy.trans hzyf.symm))
  · intro u huv huf x y
    let u0 : Flag k → Bool := fun z => u ⟨z.val, by have := z.isLt; omega⟩
    have huv0 : ∀ z1 z2 : Flag k, v z1 = v z2 → u0 z1 = u0 z2 := fun z1 z2 h =>
      huv ⟨z1.val, by have := z1.isLt; omega⟩ ⟨z2.val, by have := z2.isLt; omega⟩
        (by simpa [v'] using h)
    have huf0 : ∀ z1 z2 : Flag k, f z1 = f z2 → u0 z1 = u0 z2 := fun z1 z2 h =>
      huf ⟨z1.val, by have := z1.isLt; omega⟩ ⟨z2.val, by have := z2.isLt; omega⟩
        (by simpa [f'] using h)
    obtain ⟨zx, hzxv, _⟩ := hnew_hit x
    obtain ⟨zy, hzyv, _⟩ := hnew_hit y
    have hux : u x = u0 zx :=
      huv x ⟨zx.val, by have := zx.isLt; omega⟩ (by simpa [v'] using hzxv.symm)
    have huy : u y = u0 zy :=
      huv y ⟨zy.val, by have := zy.isLt; omega⟩ (by simpa [v'] using hzyv.symm)
    rw [hux, huy]
    exact hglob u0 huv0 huf0 zx zy

end OMA.P_arxiv_2008_00573_R3_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H1 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H1.h1_proof
