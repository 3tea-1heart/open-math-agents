import OMAStatements.S_mo_201635_c2

namespace OMA.P_mo_201635_c2
open OMA.S_mo_201635_c2

lemma greedy_unique {P : Set ℕ → Prop} {g G : ℕ → ℕ} (hG : IsGreedy P G) :
    IsGreedy P g ↔ ∀ n, g n = G n := by
  constructor
  · intro hg n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := hg n
      have h2 := hG n
      have e : g '' {i | i < n} = G '' {i | i < n} := Set.image_congr (fun i hi => ih i hi)
      have e2 : {k : ℕ | 0 < k ∧ (∀ i < n, g i < k) ∧ P (insert k (g '' {i | i < n}))} =
          {k : ℕ | 0 < k ∧ (∀ i < n, G i < k) ∧ P (insert k (G '' {i | i < n}))} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        rw [e]
        have : (∀ i < n, g i < k) ↔ (∀ i < n, G i < k) :=
          forall₂_congr (fun i hi => by rw [ih i hi])
        rw [this]
      rw [e2] at h1
      exact h1.unique h2
  · intro h
    have : g = G := funext h
    rwa [this]

lemma least_iff {P : Set ℕ → Prop} {n k m : ℕ} (h : IsLeastRange P n m) :
    IsLeastRange P n k ↔ k = m :=
  ⟨fun h' => IsLeast.unique h' h, fun e => e ▸ h⟩

lemma greedy_odd : IsGreedy Avoids (fun n => 2 * n + 1) := by
  intro n
  refine ⟨⟨by positivity, fun i hi => by first | omega | (dsimp; omega), ?_⟩, ?_⟩
  · have key : ∀ x ∈ insert (2 * n + 1) ((fun n => 2 * n + 1) '' {i | i < n}), x % 2 = 1 := by
      rintro x (rfl | ⟨i, _, rfl⟩) <;> (try dsimp) <;> omega
    intro a ha b hb c hc
    have := key a ha
    have := key b hb
    have := key c hc
    omega
  · rintro k ⟨hk, hlt, hP⟩
    by_contra hcon
    have hcon : k < 2 * n + 1 := by simpa using hcon
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · omega
    have h1 := hlt (n - 1) (by omega)
    dsimp at h1
    have hk2 : k = 2 * n := by omega
    exact hP 1 (Or.inr ⟨0, hn, rfl⟩) (2 * n - 1) (Or.inr ⟨n - 1, by simp; omega, by dsimp; omega⟩)
      k (Or.inl rfl) (by omega)

def G : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 3 * n + 4

lemma greedy_G : IsGreedy AvoidsDistinct G := by
  intro n
  have key : ∀ i, G i = 2 ∨ G i % 3 = 1 := by
    intro i
    match i with
    | 0 => right; rfl
    | 1 => left; rfl
    | i + 2 => right; simp only [G]; omega
  have mono : ∀ i < n, G i < G n := by
    intro i hi
    match i, n with
    | 0, 1 => decide
    | 0, n + 2 => simp only [G]; omega
    | 1, n + 2 => simp only [G]; omega
    | i + 2, n + 2 => simp only [G]; omega
    | 1, 1 => omega
    | i + 2, 1 => omega
  refine ⟨⟨?_, mono, ?_⟩, ?_⟩
  · have := key n
    omega
  · have key2 : ∀ x ∈ insert (G n) (G '' {i | i < n}), x = 2 ∨ x % 3 = 1 := by
      rintro x (rfl | ⟨i, _, rfl⟩) <;> exact key _
    intro a ha b hb c hc hab h
    have := key2 a ha
    have := key2 b hb
    have := key2 c hc
    by_cases h2 : c = 2
    · omega
    · omega
  · rintro k ⟨hk, hlt, hP⟩
    match n with
    | 0 => exact hk
    | 1 => have := hlt 0 (by omega); simp only [G] at *; omega
    | 2 =>
      have h1 := hlt 1 (by omega)
      by_contra hcon
      simp only [G] at h1 hcon
      exact hP 1 (Or.inr ⟨0, by simp, rfl⟩) 2 (Or.inr ⟨1, by simp, rfl⟩) k (Or.inl rfl)
        (by omega) (by omega)
    | n + 3 =>
      have h1 := hlt (n + 2) (by omega)
      by_contra hcon
      simp only [G] at h1 hcon
      have m1 : (3 * n + 4) ∈ insert k (G '' {i | i < n + 3}) :=
        Or.inr ⟨n + 2, by simp, rfl⟩
      obtain h | h : k = 3 * n + 5 ∨ k = 3 * n + 6 := by omega
      · exact hP 1 (Or.inr ⟨0, by simp, rfl⟩) _ m1 k (Or.inl rfl) (by omega) (by omega)
      · exact hP 2 (Or.inr ⟨1, by simp, rfl⟩) _ m1 k (Or.inl rfl) (by omega) (by omega)

/-- reflection in the maximum `m` -/
lemma refl_bound {s T B : Finset ℕ} {m : ℕ} (hm : m ∈ s) (hTs : T ⊆ s)
    (hB : ∀ a ∈ T, a ∈ B ∧ m - a ∈ B) (hlt : ∀ a ∈ T, a < m)
    (hav : ∀ a ∈ T, ∀ b ∈ T, a + b ≠ m) : 2 * T.card ≤ B.card := by
  have hinj : (T.image (fun a => m - a)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have := hlt a ha
    have := hlt b hb
    dsimp at h
    omega
  have hd : Disjoint T (T.image (fun a => m - a)) := by
    rw [Finset.disjoint_left]
    intro a ha h
    obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h
    have := hlt b hb
    exact hav a ha b hb (by omega)
  have := Finset.card_le_card (s := T ∪ T.image (fun a => m - a)) (t := B) (by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (hB x h).1
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      exact (hB b hb).2)
  rw [Finset.card_union_of_disjoint hd, hinj] at this
  omega

lemma range_avoids (n : ℕ) (hn : 1 ≤ n) : IsLeastRange Avoids n (2 * n - 1) := by
  constructor
  · refine ⟨(Finset.range n).image (fun i => 2 * i + 1), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at *
      omega
    · rw [Finset.card_image_of_injective _ (fun a b h => by first | omega | (dsimp at h; omega)), Finset.card_range]
    · intro a ha b hb c hc
      simp only [Finset.coe_image, Set.mem_image] at ha hb hc
      omega
  · rintro k ⟨s, hs, hc, hP⟩
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hle⟩ : ∃ m ∈ s, ∀ a ∈ s, a ≤ m :=
      ⟨s.max' hne, s.max'_mem hne, fun a ha => s.le_max' a ha⟩
    have hmk := Finset.mem_Icc.1 (hs hm)
    have hT : ∀ a ∈ s.erase m, a < m ∧ 1 ≤ a := by
      intro a ha
      have h1 := Finset.mem_erase.1 ha
      have := hle a h1.2
      have := Finset.mem_Icc.1 (hs h1.2)
      omega
    have := refl_bound (B := Finset.Icc 1 (m - 1)) hm (Finset.erase_subset m s)
      (fun a ha => by have := hT a ha; simp only [Finset.mem_Icc]; omega)
      (fun a ha => (hT a ha).1)
      (fun a ha b hb => hP a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) m hm)
    rw [Finset.card_erase_of_mem hm, Nat.card_Icc] at this
    omega

lemma lower_distinct {n k : ℕ} (hn : 1 ≤ n)
    (h : ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 k ∧ s.card = n ∧ AvoidsDistinct (s : Set ℕ)) :
    1 ≤ k ∧ 2 * n - 2 ≤ k := by
  obtain ⟨s, hs, hc, hP⟩ := h
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨m, hm, hle⟩ : ∃ m ∈ s, ∀ a ∈ s, a ≤ m :=
    ⟨s.max' hne, s.max'_mem hne, fun a ha => s.le_max' a ha⟩
  have hmk := Finset.mem_Icc.1 (hs hm)
  refine ⟨by omega, ?_⟩
  have hT : ∀ a ∈ s.erase m, a < m ∧ 1 ≤ a := by
    intro a ha
    have h1 := Finset.mem_erase.1 ha
    have := hle a h1.2
    have := Finset.mem_Icc.1 (hs h1.2)
    omega
  have hce := Finset.card_erase_of_mem hm
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · have hT2 : ∀ a ∈ (s.erase m).erase r, a ≠ r ∧ a ∈ s.erase m := fun a ha =>
      Finset.mem_erase.1 ha
    have := refl_bound (B := (Finset.Icc 1 (m - 1)).erase r) (T := (s.erase m).erase r) hm
      ((Finset.erase_subset _ _).trans (Finset.erase_subset m s))
      (fun a ha => by
        have h2 := hT2 a ha
        have := hT a h2.2
        simp only [Finset.mem_Icc, Finset.mem_erase]; omega)
      (fun a ha => (hT a (hT2 a ha).2).1)
      (fun a ha b hb h => by
        have h2 := hT2 a ha
        have h3 := hT2 b hb
        exact hP a (Finset.mem_of_mem_erase h2.2) b (Finset.mem_of_mem_erase h3.2) m hm
          (by omega) h)
    rw [Finset.card_erase_of_mem (s := Finset.Icc 1 (m - 1))
      (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc] at this
    have := Finset.pred_card_le_card_erase (s := s.erase m) (a := r)
    omega
  · have := refl_bound (B := Finset.Icc 1 (m - 1)) hm (Finset.erase_subset m s)
      (fun a ha => by have := hT a ha; simp only [Finset.mem_Icc]; omega)
      (fun a ha => (hT a ha).1)
      (fun a ha b hb h => hP a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) m hm
        (by omega) h)
    rw [hce, Nat.card_Icc] at this
    omega

lemma range_one : IsLeastRange AvoidsDistinct 1 1 := by
  constructor
  · refine ⟨{1}, by simp, by simp, ?_⟩
    intro a ha b hb c hc
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb hc
    omega
  · intro k hk
    exact (lower_distinct le_rfl hk).1

lemma range_distinct (n : ℕ) (hn : 2 ≤ n) : IsLeastRange AvoidsDistinct n (2 * n - 2) := by
  constructor
  · refine ⟨Finset.Icc (n - 1) (2 * n - 2), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_Icc] at *
      omega
    · rw [Nat.card_Icc]; omega
    · intro a ha b hb c hc
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb hc
      omega
  · intro k hk
    exact (lower_distinct (by omega) hk).2

end OMA.P_mo_201635_c2

open OMA.P_mo_201635_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201635_c2.main := by
  refine ⟨fun g => greedy_unique greedy_odd, fun n k hn => least_iff (range_avoids n hn),
    fun g => (greedy_unique greedy_G).trans ⟨fun h => ⟨h 0, h 1, fun n => h (n + 2)⟩, ?_⟩,
    fun k => least_iff range_one, fun n k hn => least_iff (range_distinct n hn)⟩
  rintro ⟨h0, h1, h2⟩ n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | n + 2 => exact h2 n
