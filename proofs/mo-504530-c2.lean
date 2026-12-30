import OMAStatements.S_mo_504530_c2

namespace OMA.P_mo_504530_c2
open OMA.S_mo_504530_c2

/-- cards not on view below `a i`, plus the rank of `a i` in the row, is `a i` -/
theorem key {n k : ℕ} (a : Fin (k+1) → Fin n) (ha : Function.Injective a) (i : Fin (k+1)) :
    (Finset.univ.filter fun d : Fin n => d < a i ∧ ∀ j, a (i.succAbove j) ≠ d).card
      + (Finset.univ.filter fun j => a j < a i).card = (a i : ℕ) := by
  have h1 : (Finset.univ.filter fun j => a j < a i).card
      = ((Finset.univ.filter fun j => a j < a i).image a).card :=
    (Finset.card_image_of_injective _ ha).symm
  rw [h1, ← Finset.card_union_of_disjoint]
  · rw [← Fin.card_Iio (a i)]
    congr 1
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro (h | ⟨j, h, rfl⟩)
      · exact h.1
      · exact h
    · intro h
      by_cases hd : ∃ j, a j = d
      · obtain ⟨j, rfl⟩ := hd; exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl ⟨h, fun j hj => hd ⟨_, hj⟩⟩
  · rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hd hd'
    obtain ⟨j, hj, rfl⟩ := hd'
    have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    exact hd.2 l rfl

/-- number of smaller elements inside a set, strictly monotone on the set -/
theorem count_lt {α : Type*} [Fintype α] [LinearOrder α] (P : α → Prop) [DecidablePred P]
    {c c' : α} (hc : P c) (h : c < c') :
    (Finset.univ.filter fun d => d < c ∧ P d).card
      < (Finset.univ.filter fun d => d < c' ∧ P d).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c, by simp [hc, h], by simp⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨hd.1.trans h, hd.2⟩

/-- some position has any prescribed rank -/
theorem exists_rank {n k : ℕ} (a : Fin (k+1) → Fin n) (ha : Function.Injective a) (r : ℕ)
    (hr : r < k + 1) : ∃ j, (Finset.univ.filter fun i => a i < a j).card = r := by
  have hlt : ∀ j, (Finset.univ.filter fun i => a i < a j).card < k + 1 := by
    intro j
    have : (Finset.univ.filter fun i => a i < a j).card < (Finset.univ : Finset (Fin (k+1))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨j, by simp, by simp⟩
    simpa using this
  have hmono : ∀ j j', a j < a j' → (Finset.univ.filter fun i => a i < a j).card
      < (Finset.univ.filter fun i => a i < a j').card := by
    intro j j' h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, by simp [h], by simp⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd.trans h
  let f : Fin (k+1) → Fin (k+1) := fun j => ⟨_, hlt j⟩
  have hf : Function.Injective f := by
    intro j j' h
    have h' := congrArg Fin.val h
    simp only [f] at h'
    rcases lt_trichotomy (a j) (a j') with h1 | h1 | h1
    · have := hmono _ _ h1; omega
    · exact ha h1
    · have := hmono _ _ h1; omega
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf) ⟨r, hr⟩
  exact ⟨j, congrArg Fin.val hj⟩

theorem assistant_spec {n k : ℕ} (a : Fin (k+1) → Fin n) (ha : Function.Injective a) :
    (Finset.univ.filter fun i => a i < a (assistant a)).card = (∑ i, (a i : ℕ)) % (k + 1) := by
  obtain ⟨j, hj⟩ := exists_rank a ha _ (Nat.mod_lt (∑ i, (a i : ℕ)) (Nat.succ_pos k))
  unfold assistant
  cases h : (List.finRange (k + 1)).find? (fun j =>
      decide ((Finset.univ.filter fun i => a i < a j).card = (∑ i, (a i : ℕ)) % (k + 1))) with
  | none =>
    have := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp [hj] at this
  | some i =>
    have := List.find?_some h
    simpa using this

theorem works (n k : ℕ) (hn : n ≤ 2 * k + 1) (a : Fin (k + 1) → Fin n)
    (ha : Function.Injective a) :
    magician (fun j => a ((assistant a).succAbove j)) = some (a (assistant a)) := by
  have hr := assistant_spec a ha
  generalize assistant a = i at hr ⊢
  have hk := key a ha i
  have hs : (∑ i, (a i : ℕ)) = a i + ∑ j, (a (i.succAbove j) : ℕ) :=
    Fin.sum_univ_succAbove _ i
  have hnot : ∀ j, a (i.succAbove j) ≠ a i := fun j h => Fin.succAbove_ne i j (ha h)
  -- at most `k` cards not on view are below `a i`
  have hle : (Finset.univ.filter fun d : Fin n => d < a i ∧ ∀ j, a (i.succAbove j) ≠ d).card
      < k + 1 := by
    have hd : Disjoint (Finset.univ.filter fun d : Fin n => d < a i ∧ ∀ j, a (i.succAbove j) ≠ d)
        (Finset.univ.image a) := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hd hd'
      obtain ⟨j, rfl⟩ := hd'
      have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hd.1
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
      exact hd.2 l rfl
    have h1 := Finset.card_le_univ ((Finset.univ.filter fun d : Fin n =>
      d < a i ∧ ∀ j, a (i.succAbove j) ≠ d) ∪ Finset.univ.image a)
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ ha] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have htest : (Finset.univ.filter fun d : Fin n => d < a i ∧ ∀ j, a (i.succAbove j) ≠ d).card
      = (k + 1 - (∑ j, (a (i.succAbove j) : ℕ)) % (k + 1)) % (k + 1) := by
    rw [hs] at hr
    generalize (Finset.univ.filter fun d : Fin n => d < a i ∧ ∀ j, a (i.succAbove j) ≠ d).card = R at *
    generalize (∑ j, (a (i.succAbove j) : ℕ)) = T at *
    rw [hr] at hk
    have h0 : (R + T) % (k + 1) = 0 := by
      have h2 := Nat.div_add_mod ((a i : ℕ) + T) (k + 1)
      have h3 : R + T = (k + 1) * (((a i : ℕ) + T) / (k + 1)) := by omega
      rw [h3]; exact Nat.mul_mod_right _ _
    have hT : T % (k + 1) < k + 1 := Nat.mod_lt T (Nat.succ_pos k)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hle] at h0
    rcases Nat.eq_zero_or_pos (T % (k + 1)) with h4 | h4
    · rw [h4] at h0 ⊢
      rw [Nat.add_zero, Nat.mod_eq_of_lt hle] at h0
      simp [h0]
    · rw [Nat.mod_eq_of_lt (show k + 1 - T % (k + 1) < k + 1 by omega)]
      have h5 := Nat.div_add_mod (R + T % (k + 1)) (k + 1)
      have h6 : (R + T % (k + 1)) / (k + 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]; omega
      have h7 : (R + T % (k + 1)) / (k + 1) ≠ 0 := by
        intro h; rw [h, h0] at h5; omega
      have h8 : (R + T % (k + 1)) / (k + 1) = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp h6) (Nat.one_le_iff_ne_zero.mpr h7)
      rw [h8, h0] at h5
      omega
  unfold magician
  cases h : (List.finRange n).find? (fun c => decide ((∀ j, a (i.succAbove j) ≠ c) ∧
      (Finset.univ.filter fun d : Fin n => d < c ∧ ∀ j, a (i.succAbove j) ≠ d).card =
        (k + 1 - (∑ j, (a (i.succAbove j) : ℕ)) % (k + 1)) % (k + 1))) with
  | none =>
    have := List.find?_eq_none.mp h (a i) (List.mem_finRange _)
    exact absurd (decide_eq_true ⟨hnot, htest⟩) this
  | some c =>
    have hc := List.find?_some h
    simp only [decide_eq_true_eq] at hc
    rw [← htest] at hc
    congr 1
    rcases lt_trichotomy c (a i) with h1 | h1 | h1
    · have := count_lt (fun d => ∀ j, a (i.succAbove j) ≠ d) hc.1 h1
      have := hc.2; omega
    · exact h1
    · have := count_lt (fun d => ∀ j, a (i.succAbove j) ≠ d) hnot h1
      have := hc.2; omega

theorem impossible (n k : ℕ) (hn : 2 * k + 1 < n)
    (A : (Fin (k + 1) → Fin n) → Fin (k + 1)) (M : Fin (k + 1) → (Fin k → Fin n) → Fin n)
    (h : ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
      M (A a) (fun j => a ((A a).succAbove j)) = a (A a)) : False := by
  let F : (Fin (k + 1) ↪ Fin n) → Fin (k + 1) × (Fin k ↪ Fin n) := fun a =>
    (A a, ⟨fun j => a ((A a).succAbove j), a.injective.comp Fin.succAbove_right_injective⟩)
  have hF : Function.Injective F := by
    intro a b hab
    have h1 : A a = A b := congrArg Prod.fst hab
    have h2 : (fun j => a ((A a).succAbove j)) = fun j => b ((A b).succAbove j) :=
      congrArg (fun p : Fin (k + 1) × (Fin k ↪ Fin n) => (p.2 : Fin k → Fin n)) hab
    have h3 : a (A a) = b (A b) := by
      rw [← h a a.injective, ← h b b.injective, h2, h1]
    ext j
    congr 1
    by_cases hj : j = A a
    · rw [hj, h3, h1]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      have : a ((A a).succAbove l) = b ((A b).succAbove l) := congrFun h2 l
      rw [this, h1]
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq] at hcard
  simp only [Fintype.card_fin] at hcard
  rw [Nat.descFactorial_succ] at hcard
  have hpos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have := Nat.le_of_mul_le_mul_right hcard hpos
  omega

end OMA.P_mo_504530_c2

theorem OMA.solution : type_of% @OMA.S_mo_504530_c2.main :=
  ⟨fun a ha => OMA.P_mo_504530_c2.works 52 26 (by norm_num) a ha,
    OMA.P_mo_504530_c2.works,
    fun n k hn ⟨A, M, h⟩ => OMA.P_mo_504530_c2.impossible n k hn A M h⟩
