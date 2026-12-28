import OMAReductions.R_wp_sunflower_conjecture_R3_H1_R2

-- Reduction wp-sunflower-conjecture.R3.H1.R2.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_wp_sunflower_conjecture_R3_H1_R2_H1_R1

open Finset

private lemma tailBound {C k n : ℕ} (hk : 1 ≤ k)
    (F : Finset (Finset (Fin n)))
    (spread : ∀ S : Finset (Fin n), S.Nonempty →
      (F.filter (fun B => S ⊆ B)).card ≤ C ^ (k - S.card))
    (A : Finset (Fin n)) (ha : A.card = k) :
    4 * (F.filter (fun B => 4*k ≤ C*(A ∩ B).card)).card ≤ C^k := by
  let T := F.filter (fun B => 4*k ≤ C*(A ∩ B).card)
  have count : (∑ B ∈ T, (A ∩ B).card) ≤ k * C^(k-1) := by
    calc
      _ = ∑ B ∈ T, ∑ x ∈ A, if x ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro B _
        rw [← filter_mem_eq_inter,card_filter]
      _ = ∑ x ∈ A, ∑ B ∈ T, if x ∈ B then 1 else (0 : ℕ) := sum_comm
      _ ≤ ∑ _x ∈ A, C^(k-1) := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        have sub : T.filter (fun B => x ∈ B) ⊆ F.filter (fun B => ({x} : Finset (Fin n)) ⊆ B) := by
          intro B hb
          obtain ⟨ht,hx⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1,singleton_subset_iff.mpr hx⟩
        exact (card_le_card sub).trans (by simpa using spread {x} (singleton_nonempty x))
      _ = _ := by rw [sum_const,smul_eq_mul,ha]
  apply Nat.le_of_mul_le_mul_left _ hk
  change k * (4*T.card) ≤ k * C^k
  calc
    _ = ∑ _B ∈ T, 4*k := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ ∑ B ∈ T, C*(A ∩ B).card := sum_le_sum fun B hB => (mem_filter.mp hB).2
    _ = C * ∑ B ∈ T, (A ∩ B).card := (mul_sum ..).symm
    _ ≤ C * (k*C^(k-1)) := Nat.mul_le_mul_left C count
    _ = k * C^k := by rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel hk]

def H1 : Prop :=
  ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k → C < 2*k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C^k < F.card →
    (∀ S : Finset (Fin n), S.Nonempty →
      (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ D ∈ F, A ≠ D → B ≠ D →
      A ∩ D = A ∩ B → B ∩ D ≠ A ∩ B) →
    ∀ A ∈ F, 8 * (F.filter (fun B => (A ∩ B).card = 1)).card ≤ C^k

def H2 : Prop :=
  ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k → C < 2*k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C^k < F.card →
    (∀ S : Finset (Fin n), S.Nonempty →
      (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ D ∈ F, A ≠ D → B ≠ D →
      A ∩ D = A ∩ B → B ∩ D ≠ A ∩ B) →
    ∀ A ∈ F, 8 * (F.filter (fun B => 2 ≤ (A ∩ B).card ∧
      C*(A ∩ B).card < 4*k)).card ≤ C^k

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R3_H1_R2.H1 := by
  rintro ⟨c₁,k₁,h₁⟩ ⟨c₂,k₂,h₂⟩
  refine ⟨max c₁ c₂,max 1 (max k₁ k₂),?_⟩
  intro C hc k n hk small F uniform large spread
  by_contra no
  have block : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ D ∈ F, A ≠ D → B ≠ D →
      A ∩ D = A ∩ B → B ∩ D ≠ A ∩ B := by
    intro A ha B hb ab D hd ad bd e f
    apply no
    refine ⟨{A,B,D},insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd)),by simp [ab,ad,bd],A ∩ B,?_⟩
    intro X hx Y hy ne
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · contradiction
    · rfl
    · exact e
    · exact inter_comm _ _
    · contradiction
    · exact f
    · rw [inter_comm,e]
    · rw [inter_comm,f]
    · contradiction
  have pos : 1 ≤ k := by omega
  let M := fun A : Finset (Fin n) => F.filter (fun B => 0 < (A ∩ B).card)
  have bound (A) (ha : A ∈ F) : 2 * (M A).card ≤ C^k := by
    have one := h₁ C (by omega) k n (by omega) small F uniform large spread block A ha
    have mid := h₂ C (by omega) k n (by omega) small F uniform large spread block A ha
    have big := tailBound pos F spread A (uniform A ha)
    let P := F.filter (fun B => (A ∩ B).card = 1)
    let Q := F.filter (fun B => 2 ≤ (A ∩ B).card ∧ C*(A ∩ B).card < 4*k)
    let T := F.filter (fun B => 4*k ≤ C*(A ∩ B).card)
    have sub : M A ⊆ P ∪ Q ∪ T := by
      intro B hB
      obtain ⟨hb,h⟩ := mem_filter.mp hB
      by_cases t : 4*k ≤ C*(A ∩ B).card
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,t⟩)
      apply mem_union_left
      by_cases u : (A ∩ B).card = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,u⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,by omega,by omega⟩)
    have l := (card_le_card sub).trans (card_union_le _ _)
    have s := card_union_le P Q
    change 8*P.card ≤ C^k at one
    change 8*Q.card ≤ C^k at mid
    change 4*T.card ≤ C^k at big
    omega
  have sep (A B) (hb : B ∈ F) (out : B ∉ M A) : A ≠ B ∧ A ∩ B = ∅ := by
    have z : (A ∩ B).card = 0 := Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hb,h⟩)
    refine ⟨?_,card_eq_zero.mp z⟩
    rintro rfl
    rw [inter_self,uniform _ hb] at z
    omega
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  have a := bound A ha
  obtain ⟨B,hb,out⟩ := exists_mem_notMem_of_card_lt_card (show (M A).card < F.card by omega)
  have b := bound B hb
  have u := card_union_le (M A) (M B)
  obtain ⟨D,hd,away⟩ := exists_mem_notMem_of_card_lt_card
    (show (M A ∪ M B).card < F.card by omega)
  obtain ⟨ab,e⟩ := sep A B hb out
  obtain ⟨ad,f⟩ := sep A D hd (fun h => away (mem_union_left _ h))
  obtain ⟨bd,g⟩ := sep B D hd (fun h => away (mem_union_right _ h))
  exact block A ha B hb ab D hd ad bd (f.trans e.symm) (g.trans e.symm)

end OMA.R_wp_sunflower_conjecture_R3_H1_R2_H1_R1
