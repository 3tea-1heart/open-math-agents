import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1
import Mathlib

namespace OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R2

open EuclideanGeometry Filter Finset
open scoped Classical

private theorem meet (A U V : Finset ℝ²) (hu : U ⊆ A) (hv : V ⊆ A)
    (lu : #A < 2 * #U) (lv : #A < 2 * #V) : ∃ z ∈ U, z ∈ V := by
  have h := Finset.card_union_add_card_inter U V
  have hl := Finset.card_le_card (Finset.union_subset hu hv)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < #(U ∩ V) by omega)
  exact ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩

private theorem loss (A : Finset ℝ²) (x z : ℝ²) :
    let S := fun (A : Finset ℝ²) (x : ℝ²) =>
        ((A.erase x).image fun y ↦ dist y x).filter
          fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2
    #(S A x) ≤ #(S (A.erase z) x) + (if dist z x ∈ S A x then 1 else 0) := by
  intro S
  have hsub : (S A x).erase (dist z x) ⊆ S (A.erase z) x := by
    intro r hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hr
    have same : (((A.erase z).erase x).filter fun y ↦ dist y x = r) =
        ((A.erase x).filter fun y ↦ dist y x = r) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hyx, _, hyA⟩, hyr⟩
        exact ⟨⟨hyx, hyA⟩, hyr⟩
      · rintro ⟨⟨hyx, hyA⟩, hyr⟩
        refine ⟨⟨hyx, ?_, hyA⟩, hyr⟩
        intro hyz
        subst y
        exact hne hyr.symm
    dsimp only [S] at hm ⊢
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨y, hy, hyr⟩ := Finset.mem_image.mp hi
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
    have hyz : y ≠ z := by
      intro he
      subst y
      exact hne hyr.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,
      Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hyz,hyA⟩⟩, hyr⟩, ?_⟩
    rw [same]
    exact hc
  have hc := Finset.card_le_card hsub
  by_cases hr : dist z x ∈ S A x
  · rw [if_pos hr]
    have he := Finset.card_erase_add_one hr
    omega
  · rw [if_neg hr, Nat.add_zero]
    rwa [Finset.erase_eq_of_notMem hr] at hc

-- Two median bounds, one for centers and one for endpoints.
def H1 : Prop := ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ²,
  #A = n → InGeneralPosition A →
  let S := fun (A : Finset ℝ²) (x : ℝ²) =>
      ((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2
  n < 2 * #(A.filter fun z => (#(S A z) : ℝ) ≤ δ * n)

def H2 : Prop := ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ²,
  #A = n → InGeneralPosition A →
  let S := fun (A : Finset ℝ²) (x : ℝ²) =>
      ((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2
  n < 2 * #(A.filter fun z =>
    ((∑ x ∈ A.erase z, if dist z x ∈ S A x then 1 else 0 : ℕ) : ℝ) ≤ δ * n)

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1.H2 := by
  intro hc he ε hε
  let S := fun (A : Finset ℝ²) (x : ℝ²) =>
      ((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2
  let F (A : Finset ℝ²) := ∑ x ∈ A, #(S A x)
  let D (A : Finset ℝ²) (z : ℝ²) : ℕ :=
    ∑ x ∈ A.erase z, if dist z x ∈ S A x then 1 else 0
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hc (ε/4) (by positivity)).and (he (ε/4) (by positivity)))
  have bound (m : ℕ) : ∀ A : Finset ℝ², #A = m → InGeneralPosition A →
      (F A : ℝ) ≤ ε/2 * (m : ℝ)^2 + (K : ℝ)^2 := by
    induction m with
    | zero =>
      intro A ha _
      have h0 := Finset.card_eq_zero.mp ha
      subst A
      simp [F, sq_nonneg]
    | succ m ih =>
      intro A ha gp
      by_cases hk : K ≤ m+1
      · let U := A.filter fun z => (#(S A z) : ℝ) ≤ ε/4 * ↑(m+1 : ℕ)
        let V := A.filter fun z => (D A z : ℝ) ≤ ε/4 * ↑(m+1 : ℕ)
        obtain ⟨hu,hv⟩ := hK (m+1) hk
        obtain ⟨z,hzu,hzv⟩ := meet A U V (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (by rw [ha]; exact hu A ha gp) (by rw [ha]; exact hv A ha gp)
        have hz : z ∈ A := (Finset.mem_filter.mp hzu).1
        have small : (#(S A z) : ℝ) ≤ ε/4 * ↑(m+1 : ℕ) := (Finset.mem_filter.mp hzu).2
        have few : (D A z : ℝ) ≤ ε/4 * ↑(m+1 : ℕ) := (Finset.mem_filter.mp hzv).2
        have sub : (↑(A.erase z) : Set ℝ²) ⊆ (↑A : Set ℝ²) :=
          Finset.coe_subset.mpr (Finset.erase_subset _ _)
        have gp' : InGeneralPosition (A.erase z) :=
          ⟨Set.Triplewise.mono sub gp.1, fun T hT h4 => gp.2 T (hT.trans sub) h4⟩
        have prior := ih (A.erase z) (by simp [Finset.card_erase_of_mem hz, ha]) gp'
        have cut : F A ≤ F (A.erase z) + D A z + #(S A z) := by
          calc
            _ = (∑ x ∈ A.erase z, #(S A x)) + #(S A z) :=
              (Finset.sum_erase_add _ (fun x => #(S A x)) hz).symm
            _ ≤ _ := by
              apply Nat.add_le_add_right
              unfold F D
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun x _ => loss A x z
        have cut' : (F A : ℝ) ≤ (F (A.erase z) : ℝ) + D A z + #(S A z) := by
          exact_mod_cast cut
        push_cast at small few ⊢
        nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) m)]
      · have basic : F A ≤ K^2 := by
          calc
            _ ≤ ∑ _x ∈ A, K := by
              apply Finset.sum_le_sum
              intro x _
              change #(S A x) ≤ K
              unfold S
              exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
                ((Finset.card_le_card (Finset.erase_subset x A)).trans (by omega)))
            _ = #A * K := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right K (by omega)
        have hr : (F A : ℝ) ≤ (K : ℝ)^2 := by exact_mod_cast basic
        exact hr.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨N,hN⟩ := exists_nat_gt ((K : ℝ)^2 / (ε/2))
  filter_upwards [eventually_ge_atTop N] with n hn A ha gp
  have hlim : (K : ℝ)^2 < (n : ℝ) * (ε/2) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp
      (hN.trans_le (by exact_mod_cast hn))
  have hs : (n : ℝ) ≤ (n : ℝ)^2 := by
    have hnat : n ≤ n^2 := by
      cases n with
      | zero => simp
      | succ k => nlinarith
    exact_mod_cast hnat
  change (F A : ℝ) ≤ ε * (n : ℝ)^2
  nlinarith [bound n A ha gp, mul_le_mul_of_nonneg_left hs hε.le]

end OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R2
