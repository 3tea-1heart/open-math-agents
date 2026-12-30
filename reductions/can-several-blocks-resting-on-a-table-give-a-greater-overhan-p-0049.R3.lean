import OMAStatements.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
import Mathlib

-- Reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R3
-- Credit: @TheBeems
-- The height ceiling and supremum comparison below adapt @0thomas's
-- reduction R1 (PR 354715). We use a different obstruction: a pair of
-- bases a distance d apart forces total center sum at most 1/2 - d.

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset

private theorem loss {N : ℕ} (hN : 0 < N) (s : Stack N) (hs : IsBalanced s) :
    (∃ i, s.layer i = 1) ∧
    ∀ i j, s.layer i = 1 → s.layer j = 1 → s.x i + 1 ≤ s.x j →
      (∑ k, s.x k) ≤ 1/2 - (s.x j - s.x i) := by
  obtain ⟨valid, F, p, nn, edge, bal, mom⟩ := hs
  have total : ∑ i, F i none = (N : ℝ) := by
    have h := congrArg (fun g : Fin N → ℝ => ∑ i, g i) (funext bal)
    simp only [Fintype.sum_option, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have swap : (∑ a, ∑ b : Fin N, F a (some b)) = ∑ b : Fin N, ∑ a, F a (some b) := sum_comm
    rw [swap] at h
    exact add_right_cancel h
  have bottom (i : Fin N) (hi : s.layer i = 1) (j : Fin N) :
      F i (some j) = 0 := by
    by_contra nz
    have e : s.layer i = s.layer j + 1 := (edge i _ nz).1
    have := (valid.1 j).1
    omega
  constructor
  · by_contra! missing
    have z (i : Fin N) : F i none = 0 := by
      by_contra nz
      exact missing i (by simpa [supportLayer] using (edge i none nz).1)
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [z, sum_const_zero] at total
    exact hp.ne total
  intro i j hi hj sep
  have weight : 0 < F j none := by
    have h := bal j
    rw [Fintype.sum_option] at h
    simp only [bottom j hj, sum_const_zero, add_zero] at h
    have pos : 0 ≤ ∑ k, F k (some j) := sum_nonneg fun k _ => nn _ _
    linarith
  have bound : s.x j ≤ 1/2 := by
    obtain ⟨_, a, b⟩ := edge j none weight.ne'
    have h : s.x j - 1/2 ≤ p j none := a.1
    have g : p j none ≤ 0 := b
    linarith
  have lower : F i none * p i none ≤ s.x i := by
    have h := mom i
    rw [Fintype.sum_option] at h
    simp only [bottom i hi, zero_mul, sum_const_zero, add_zero] at h
    have neg : ∑ k, F k (some i) * p k (some i) ≤ 0 := by
      apply sum_nonpos
      intro k _
      by_cases z : F k (some i) = 0
      · simp [z]
      have hki : p k (some i) ≤ s.x i + 1/2 := (edge k _ z).2.2.2
      exact mul_nonpos_of_nonneg_of_nonpos (nn _ _) (by linarith)
    linarith
  let t := fun a => F a none * p a none
  have net : ∑ a, t a = ∑ a, s.x a := by
    have h := congrArg (fun g : Fin N → ℝ => ∑ i, g i) (funext mom)
    simp only [Fintype.sum_option, sum_add_distrib] at h
    have swap : (∑ a, ∑ b : Fin N, F a (some b) * p a (some b)) =
        ∑ b : Fin N, ∑ a, F a (some b) * p a (some b) := sum_comm
    rw [swap] at h
    exact add_right_cancel h
  have rest : ∑ a ∈ univ.erase i, t a ≤ 0 := by
    apply sum_nonpos
    intro a _
    by_cases z : F a none = 0
    · simp [t, z]
    have h : p a none ≤ 0 := (edge a none z).2.2
    exact mul_nonpos_of_nonneg_of_nonpos (nn _ _) h
  rw [← net, ← sum_erase_add _ t (mem_univ i)]
  change (∑ a ∈ univ.erase i, t a) + F i none * p i none ≤ _
  linarith

private theorem ceiling {N : ℕ} {s : Stack N} (hN : 0 < N) (hs : IsBalanced s) : overhang hN s ≤ (N:ℝ) := by
  obtain ⟨hv,F,P,nn,edge,force,_⟩ := hs
  have bound : ∀ n : ℕ, ∀ j, s.layer j = n → s.x j + 1/2 ≤ (n:ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have := (hv.1 j).1
      omega
    | succ n ih =>
      intro j hj
      have has : ∃ k, F j k ≠ 0 := by
        by_contra hf
        have hz : ∀ k, F j k = 0 := fun k => by by_contra hn; exact hf ⟨k,hn⟩
        have le : 0 ≤ ∑ k, F k (some j) := sum_nonneg fun k _ => nn k _
        have eq := force j
        simp only [hz,sum_const_zero] at eq
        linarith
      obtain ⟨k,nz⟩ := has
      obtain ⟨e,hi,hk⟩ := edge j k nz
      have lo : s.x j - 1/2 ≤ P j k := hi.1
      rw [Nat.cast_succ]
      cases k with
      | none =>
        have up : P j none ≤ 0 := hk
        linarith [Nat.cast_nonneg (α := ℝ) n]
      | some k =>
        change s.layer j = s.layer k + 1 at e
        have up : P j (some k) ≤ s.x k + 1/2 := hk.2
        linarith [ih k (by omega)]
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => (bound _ j rfl).trans (Nat.cast_le.mpr (hv.1 j).2)


def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N), IsBalanced s →
    (∀ i j, s.layer i = 1 → s.layer j = 1 → s.x i + 2 > s.x j) →
    (∃ i j, s.layer i = 1 ∧ s.layer j = 1 ∧ s.x i + 1 ≤ s.x j ∧
      (∑ k, s.x k) ≤ 1/2 - (s.x j - s.x i)) →
    ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s - ε ≤ overhang hN t

def H2 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N), IsBalanced s →
    (∃ i j, s.layer i = 1 ∧ s.layer j = 1 ∧ s.x i + 2 ≤ s.x j ∧
      (∑ k, s.x k) ≤ 1/2 - (s.x j - s.x i)) →
    ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s - ε ≤ overhang hN t

theorem main : H1 → H2 → type_of% @OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049.main := by
  intro narrow wide N hN
  have cofinal : ∀ s : Stack N, IsBalanced s →
      ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s - ε ≤ overhang hN t := by
    intro s hs ε pos
    obtain ⟨⟨i, hi⟩, cut⟩ := loss hN s hs
    by_cases one : HasSingleBase s
    · exact ⟨s, hs, one, by linarith⟩
    by_cases small : ∀ a b, s.layer a = 1 → s.layer b = 1 → s.x a + 2 > s.x b
    · refine narrow N hN s hs small ?_ ε pos
      have other : ∃ j, s.layer j = 1 ∧ j ≠ i := by
        by_contra! h
        exact one ⟨i, hi, h⟩
      obtain ⟨j, hj, ne⟩ := other
      have sep := hs.1.2 j i ne (hj.trans hi.symm)
      rcases le_or_gt (s.x i) (s.x j) with l | l
      · rw [abs_of_nonneg (sub_nonneg.mpr l)] at sep
        exact ⟨i,j,hi,hj,by linarith,cut i j hi hj (by linarith)⟩
      · rw [abs_of_neg (sub_neg.mpr l)] at sep
        exact ⟨j,i,hj,hi,by linarith,cut j i hj hi (by linarith)⟩
    push Not at small
    obtain ⟨a,b,ha,hb,sp⟩ := small
    exact wide N hN s hs ⟨a,b,ha,hb,sp,cut a b ha hb (by linarith)⟩ ε pos
  let A := {z : ℝ | ∃ s : Stack N, IsBalanced s ∧ z = overhang hN s}
  let B := {z : ℝ | ∃ s : Stack N, IsBalanced s ∧ HasSingleBase s ∧ z = overhang hN s}
  change sSup A = sSup B
  have sub : B ⊆ A := by
    rintro z ⟨s,h,_,rfl⟩
    exact ⟨s,h,rfl⟩
  have hu : BddAbove A := by
    refine ⟨(N:ℝ),?_⟩
    rintro z ⟨s,h,rfl⟩
    exact ceiling hN h
  by_cases ha : A.Nonempty
  · have hb : B.Nonempty := by
      obtain ⟨_,s,h,_⟩ := ha
      obtain ⟨t,ht,bt,_⟩ := cofinal s h 1 one_pos
      exact ⟨_,t,ht,bt,rfl⟩
    refine le_antisymm (csSup_le ha ?_) (csSup_le_csSup hu hb sub)
    rintro z ⟨s,h,rfl⟩
    by_contra! gt
    obtain ⟨t,ht,bt,le⟩ := cofinal s h ((overhang hN s - sSup B)/2) (by linarith)
    have up : overhang hN t ≤ sSup B := le_csSup (hu.mono sub) ⟨t,ht,bt,rfl⟩
    linarith
  have he : A = B := Set.Subset.antisymm (fun z hz => (ha ⟨z,hz⟩).elim) sub
  rw [he]

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3
