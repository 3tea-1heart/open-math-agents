import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3

-- Proof of Green69.green_69.variants.elekes_szabo.R1.H2.R3.H1
-- Credit: @benfavre

section Green69R1H2R3H1

open Finset
open scoped Classical

private lemma greedy_cover {α β : Type} [DecidableEq α]
    (A P : Finset α) (L : α → Finset β) (f : α → β → α)
    (D k b : ℕ) (hk : 0 < k) (hbk : b ≤ k)
    (hL : ∀ p ∈ P, 2 * k ≤ (L p).card)
    (hA : ∀ p ∈ P, ∀ l ∈ L p, f p l ∈ A)
    (hinj : ∀ p ∈ P, Set.InjOn (f p) (L p)) :
    ∀ n : ℕ, ∀ S : Finset α, S ⊆ A → A.card - S.card ≤ n →
      k * S.card ≤ D * ∑ p ∈ P, min b ((L p).filter fun l => f p l ∈ S).card →
      ∃ T ⊆ A, k * T.card ≤ D * b * P.card ∧
        D * (P.filter fun p => ((L p).filter fun l => f p l ∈ T).card < b).card ≤ A.card := by
  intro n
  induction n with
  | zero =>
    intro S hSA hdiff hpot
    have hcard_eq : A.card ≤ S.card := by omega
    have hSA_eq : S = A := Finset.eq_of_subset_of_card_le hSA hcard_eq
    subst hSA_eq
    refine ⟨S, Finset.Subset.rfl, ?_, ?_⟩
    · have hsum : ∑ p ∈ P, min b ((L p).filter fun l => f p l ∈ S).card ≤ b * P.card := by
        calc
          ∑ p ∈ P, min b ((L p).filter fun l => f p l ∈ S).card
            ≤ ∑ _p ∈ P, b := Finset.sum_le_sum fun p _ => Nat.min_le_left _ _
          _ = P.card * b := by simp
          _ = b * P.card := Nat.mul_comm _ _
      calc
        k * S.card ≤ D * ∑ p ∈ P, min b ((L p).filter fun l => f p l ∈ S).card := hpot
        _ ≤ D * (b * P.card) := Nat.mul_le_mul_left D hsum
        _ = D * b * P.card := (Nat.mul_assoc D b P.card).symm
    · have hempty : P.filter (fun p => ((L p).filter fun l => f p l ∈ S).card < b) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hp
        have hall : (L p).filter (fun l => f p l ∈ S) = L p :=
          Finset.filter_true_of_mem fun l hl => hA p hp l hl
        rw [hall]
        have := hL p hp
        omega
      rw [hempty, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
  | succ n ih =>
    intro S hSA hdiff hpot
    let hits : Finset α → α → Finset β := fun U p => (L p).filter fun l => f p l ∈ U
    let bad : Finset α := P.filter fun p => (hits S p).card < b
    by_cases hdone : D * bad.card ≤ A.card
    · refine ⟨S, hSA, ?_, hdone⟩
      have hsum : ∑ p ∈ P, min b (hits S p).card ≤ b * P.card := by
        calc
          ∑ p ∈ P, min b (hits S p).card
            ≤ ∑ _p ∈ P, b := Finset.sum_le_sum fun p _ => Nat.min_le_left _ _
          _ = P.card * b := by simp
          _ = b * P.card := Nat.mul_comm _ _
      calc
        k * S.card ≤ D * ∑ p ∈ P, min b (hits S p).card := hpot
        _ ≤ D * (b * P.card) := Nat.mul_le_mul_left D hsum
        _ = D * b * P.card := (Nat.mul_assoc D b P.card).symm
    · have hlt : A.card < D * bad.card := Nat.lt_of_not_ge hdone
      have hbad_pos : 0 < bad.card := by
        by_contra h0
        have : bad.card = 0 := by omega
        rw [this, Nat.mul_zero] at hlt
        omega
      let N : α → Finset α := fun p => (L p).image (f p)
      have hdeg_p : ∀ p ∈ bad, k ≤ (N p \ S).card := by
        intro p hp
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        have hltb : (hits S p).card < b := (Finset.mem_filter.mp hp).2
        have hNcard : (N p).card = (L p).card := Finset.card_image_of_injOn (hinj p hpP)
        have hmiss_card : ((L p).filter fun l => f p l ∉ S).card = (L p).card - (hits S p).card := by
          have heq : ((L p).filter fun l => f p l ∉ S) = L p \ hits S p := by
            ext l
            simp only [hits, Finset.mem_filter, Finset.mem_sdiff]
            tauto
          rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have himg : ((L p).filter fun l => f p l ∉ S).image (f p) = N p \ S := by
          ext a
          simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨l, ⟨hl, hns⟩, rfl⟩
            exact ⟨⟨l, hl, rfl⟩, hns⟩
          · rintro ⟨⟨l, hl, rfl⟩, hns⟩
            exact ⟨l, ⟨hl, hns⟩, rfl⟩
        have hinj_sub : Set.InjOn (f p) ((L p).filter fun l => f p l ∉ S : Set β) :=
          (hinj p hpP).mono (by intro l hl; exact (Finset.mem_filter.mp hl).1)
        have hcard_eq : (N p \ S).card = ((L p).filter fun l => f p l ∉ S).card := by
          rw [← himg, Finset.card_image_of_injOn hinj_sub]
        have h2k := hL p hpP
        omega
      have hsub_rem : ∀ p ∈ bad, N p \ S ⊆ A \ S := by
        intro p hp a ha
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_sdiff.mp ha with ⟨haN, haS⟩
        rcases Finset.mem_image.mp haN with ⟨l, hl, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hA p hpP l hl, haS⟩
      let deg : α → ℕ := fun a => (bad.filter fun p => a ∈ N p).card
      have hdouble : ∑ a ∈ A \ S, deg a = ∑ p ∈ bad, (N p \ S).card := by
        have h1 : ∑ a ∈ A \ S, deg a =
            ∑ a ∈ A \ S, ∑ p ∈ bad, if a ∈ N p then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [deg, Finset.sum_boole]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hf : (A \ S).filter (fun a => a ∈ N p) = N p \ S := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨_, haS⟩, haN⟩
            exact ⟨haN, haS⟩
          · rintro ⟨haN, haS⟩
            have haAS := hsub_rem p hp (Finset.mem_sdiff.mpr ⟨haN, haS⟩)
            exact ⟨Finset.mem_sdiff.mp haAS, haN⟩
        rw [Finset.sum_boole, Nat.cast_id, hf]
      have hsum_ge : k * bad.card ≤ ∑ a ∈ A \ S, deg a := by
        rw [hdouble]
        calc
          k * bad.card = bad.card * k := Nat.mul_comm _ _
          _ = ∑ _p ∈ bad, k := by simp
          _ ≤ ∑ p ∈ bad, (N p \ S).card := Finset.sum_le_sum hdeg_p
      have hAS_ne : (A \ S).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        rw [hem, Finset.sum_empty] at hsum_ge
        have : 0 < k * bad.card := Nat.mul_pos hk hbad_pos
        omega
      obtain ⟨a, haAS, hmax⟩ := Finset.exists_max_image (A \ S) deg hAS_ne
      have haA : a ∈ A := (Finset.mem_sdiff.mp haAS).1
      have haS : a ∉ S := (Finset.mem_sdiff.mp haAS).2
      have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
      have hmul_ge : k * bad.card ≤ A.card * deg a := by
        calc
          k * bad.card ≤ ∑ x ∈ A \ S, deg x := hsum_ge
          _ ≤ ∑ _x ∈ A \ S, deg a := Finset.sum_le_sum fun x hx => hmax x hx
          _ = (A \ S).card * deg a := by simp
          _ ≤ A.card * deg a := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      have hstep_gain : k ≤ D * deg a := by
        have h1 : A.card * k < D * (k * bad.card) := by
          calc
            A.card * k < (D * bad.card) * k := Nat.mul_lt_mul_of_pos_right hlt hk
            _ = D * (k * bad.card) := by ring
        have h2 : D * (k * bad.card) ≤ A.card * (D * deg a) := by
          calc
            D * (k * bad.card) ≤ D * (A.card * deg a) := Nat.mul_le_mul_left D hmul_ge
            _ = A.card * (D * deg a) := by ring
        have h3 : A.card * k < A.card * (D * deg a) := lt_of_lt_of_le h1 h2
        exact (Nat.lt_of_mul_lt_mul_left h3).le
      let S' : Finset α := insert a S
      have hS'A : S' ⊆ A := Finset.insert_subset_iff.mpr ⟨haA, hSA⟩
      have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem haS
      have hdiff' : A.card - S'.card ≤ n := by
        have hleA : S'.card ≤ A.card := Finset.card_le_card hS'A
        omega
      have hphi_step : (∑ p ∈ P, min b (hits S p).card) + deg a ≤
          ∑ p ∈ P, min b (hits S' p).card := by
        have hdeg_sum : deg a = ∑ p ∈ P, if p ∈ bad ∧ a ∈ N p then 1 else 0 := by
          have hf : P.filter (fun p => p ∈ bad ∧ a ∈ N p) = bad.filter (fun p => a ∈ N p) := by
            ext p
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h.1).1, h⟩⟩
          rw [Finset.sum_boole, Nat.cast_id, hf]
        rw [hdeg_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have hsub_hits : hits S p ⊆ hits S' p := by
          intro l hl
          rw [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1, Finset.mem_insert_of_mem hl.2⟩
        by_cases hhit : p ∈ bad ∧ a ∈ N p
        · rw [if_pos hhit]
          have hltb : (hits S p).card < b := (Finset.mem_filter.mp hhit.1).2
          rcases Finset.mem_image.mp hhit.2 with ⟨l₀, hl₀, hfl₀⟩
          have hl₀_not : l₀ ∉ hits S p := by
            intro hm
            rw [Finset.mem_filter] at hm
            exact haS (hfl₀ ▸ hm.2)
          have hl₀_in : l₀ ∈ hits S' p :=
            Finset.mem_filter.mpr ⟨hl₀, hfl₀ ▸ Finset.mem_insert_self a S⟩
          have hinc : (hits S p).card + 1 ≤ (hits S' p).card := by
            have hss : insert l₀ (hits S p) ⊆ hits S' p :=
              Finset.insert_subset_iff.mpr ⟨hl₀_in, hsub_hits⟩
            have hc := Finset.card_le_card hss
            rwa [Finset.card_insert_of_notMem hl₀_not] at hc
          omega
        · rw [if_neg hhit, Nat.add_zero]
          have hle := Finset.card_le_card hsub_hits
          omega
      have hpot' : k * S'.card ≤ D * ∑ p ∈ P, min b (hits S' p).card := by
        calc
          k * S'.card = k * S.card + k := by rw [hS'card]; ring
          _ ≤ D * (∑ p ∈ P, min b (hits S p).card) + D * deg a := Nat.add_le_add hpot hstep_gain
          _ = D * ((∑ p ∈ P, min b (hits S p).card) + deg a) := by ring
          _ ≤ D * ∑ p ∈ P, min b (hits S' p).card := Nat.mul_le_mul_left D hphi_step
      exact ih S' hS'A hdiff' hpot'

end Green69R1H2R3H1

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3.H1 := by
  intro α β _ A P L f D k b hk hbk hL hA hinj
  exact greedy_cover A P L f D k b hk hbk hL hA hinj A.card ∅ (Finset.empty_subset A)
    (by simp) (by simp)
