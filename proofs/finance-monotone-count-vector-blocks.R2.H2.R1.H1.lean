import OMAReductions.R_finance_monotone_count_vector_blocks_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H1
open Finset

private theorem boundedChain {α : Type*} [DecidableEq α]
    (f : α → ℤ) (C : ℤ) (s : Finset α)
    (bound : ∀ a ∈ s, -(C) ≤ f a ∧ f a ≤ C)
    (total : -C ≤ ∑ a ∈ s, f a ∧ (∑ a ∈ s, f a) ≤ C) :
    ∃ P : ℕ → Finset α, (∀ i, P i ⊆ s) ∧ Monotone P ∧
      (∀ i ≤ s.card, (P i).card = i) ∧
      ∀ i, -C ≤ ∑ a ∈ P i, f a ∧ (∑ a ∈ P i, f a) ≤ C := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · subst s
      refine ⟨fun _ => ∅, fun _ => Subset.rfl, fun _ _ _ => Subset.rfl, ?_, fun _ => total⟩
      intro i hi
      simp_all
    obtain ⟨a, ha, hs⟩ : ∃ a ∈ s, -(C) ≤ (∑ b ∈ s, f b) - f a ∧
        (∑ b ∈ s, f b) - f a ≤ C := by
      by_cases pos : 0 ≤ ∑ b ∈ s, f b
      · obtain ⟨a, ha, hfa⟩ : ∃ a ∈ s, 0 ≤ f a := by
          by_contra! hn
          have hlt : (∑ b ∈ s, f b) < ∑ _b ∈ s, (0 : ℤ) :=
            sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr empty) hn
          simp at hlt
          omega
        have hb := bound a ha
        exact ⟨a, ha, by omega, by omega⟩
      · obtain ⟨a, ha, hfa⟩ : ∃ a ∈ s, f a ≤ 0 := by
          by_contra! hn
          exact pos (sum_nonneg fun b hb => (hn b hb).le)
        have hb := bound a ha
        exact ⟨a, ha, by omega, by omega⟩
    have sub := erase_subset a s
    have strict := erase_ssubset ha
    have sum_eq : (∑ b ∈ s.erase a, f b) = (∑ b ∈ s, f b) - f a := by
      have h := sum_erase_add _ f ha
      omega
    obtain ⟨P, ps, mono, cards, charge⟩ :=
      ih (s.erase a) strict (fun b hb => bound b (sub hb)) (by rw [sum_eq]; exact hs)
    let R := fun i => if i < s.card then P i else s
    have size := card_erase_add_one ha
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i < s.card
      · simpa [R, hi] using (ps i).trans sub
      · simp [R, hi]
    · intro i j hij
      by_cases hj : j < s.card
      · have hi : i < s.card := lt_of_le_of_lt hij hj
        simpa [R, hi, hj] using mono hij
      · by_cases hi : i < s.card
        · simpa [R, hi, hj] using (ps i).trans sub
        · simp [R, hi, hj]
    · intro i hi
      by_cases h : i < s.card
      · simpa [R, h] using cards i (by omega)
      · simp [R, show i = s.card by omega]
    · intro i
      by_cases h : i < s.card
      · simpa [R, h] using charge i
      · simpa [R, h] using total

private theorem balancedSubset {α : Type*} [DecidableEq α]
    (s : Finset α) (p q : α → ℕ) (B n m c : ℕ) (hn : 0 < n)
    (pos : ∀ a ∈ s, 0 < p a)
    (bound : ∀ a ∈ s, -(↑n * ↑B : ℤ) ≤ (↑n * ↑(q a) - ↑c * ↑(p a) : ℤ) ∧
      (↑n * ↑(q a) - ↑c * ↑(p a) : ℤ) ≤ ↑n * ↑B)
    (mass : ∑ a ∈ s, p a = n*m) (moment : ∑ a ∈ s, q a = c*m)
    (large : (2*B+1)*n < s.card) :
    ∃ t ⊆ s, ∃ r, 0 < r ∧ r < m ∧ ∑ a ∈ t, p a = n*r ∧
      ∑ a ∈ t, q a = c*r := by
  let M := fun t : Finset α => ∑ a ∈ t, p a
  let W := fun t : Finset α => ∑ a ∈ t, q a
  let C : ℤ := ↑n * ↑B
  let f : α → ℤ := fun a => ↑n * ↑(q a) - ↑c * ↑(p a)
  let S := fun t : Finset α => (∑ a ∈ t, f a) + C
  have eq (t : Finset α) : ∑ a ∈ t, f a = (n : ℤ) * W t - (c : ℤ) * M t := by
    simp only [f, sum_sub_distrib, ← mul_sum, W, M, Nat.cast_sum]
  have zero : ∑ a ∈ s, f a = 0 := by
    rw [eq, show W s = c*m from moment, show M s = n*m from mass]
    push_cast
    ring
  have nonneg : 0 ≤ C := by positivity
  obtain ⟨P, pSub, pMono, pSize, pBound⟩ :=
    boundedChain f C s bound (by rw [zero]; omega)
  have npos : (0 : ℤ) < n := by exact_mod_cast hn
  have quoBounds (i : ℕ) : 0 ≤ S (P i) / (n : ℤ) ∧
      S (P i) / (n : ℤ) ≤ 2*B := by
    obtain ⟨lo, hi⟩ := pBound i
    constructor
    · exact Int.ediv_nonneg (by dsimp [S]; omega) npos.le
    · calc
        _ ≤ ((n : ℤ) * (2*B)) / (n : ℤ) := by
          apply Int.ediv_le_ediv npos
          dsimp [S]
          calc
            _ ≤ C + C := by omega
            _ = _ := by unfold C; ring
        _ = _ := by simpa using (Int.add_mul_ediv_left 0 (2*(B : ℤ)) npos.ne')
  let code : Fin s.card → Fin (2*B+1) × Fin n := fun i =>
    (⟨(S (P i) / (n : ℤ)).toNat, by have := (quoBounds i).2; omega⟩,
      ⟨M (P i) % n, Nat.mod_lt _ hn⟩)
  have collision : ∃ i j : Fin s.card, i < j ∧ code i = code j := by
    have hnot : ¬ Function.Injective code := by
      intro hinj
      have hc := Fintype.card_le_of_injective code hinj
      simp at hc
      omega
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i,j,hij,ne⟩ := hnot
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,hij⟩
    · exact ⟨j,i,h,hij.symm⟩
  obtain ⟨i,j,ij,code_eq⟩ := collision
  have sub : P i ⊆ P j := pMono (show i.val ≤ j.val from ij.le)
  let t := P j \ P i
  have tsub : t ⊆ s := sdiff_subset.trans (pSub j)
  have Mp : M t + M (P i) = M (P j) := sum_sdiff sub
  have Wp : W t + W (P i) = W (P j) := sum_sdiff sub
  have remEq : M (P i) ≡ M (P j) [MOD n] :=
    congrArg (fun (a : Fin (2*B+1) × Fin n) => a.2.val) code_eq
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' (show M (P i) ≤ M (P j) by omega)).mp remEq
  have mr : M t = n*r := by omega
  have wr : W t = c*r := by
    have qEq : S (P i) / (n : ℤ) = S (P j) / (n : ℤ) := by
      have h := congrArg (fun (a : Fin (2*B+1) × Fin n) => a.1.val) code_eq
      change (S (P i) / (n : ℤ)).toNat = (S (P j) / (n : ℤ)).toNat at h
      have hc := congrArg (fun x : ℕ => (x : ℤ)) h
      simpa only [Int.toNat_of_nonneg (quoBounds i).1,
        Int.toNat_of_nonneg (quoBounds j).1] using hc
    have step : S (P j) = S (P i) + (n : ℤ) * ((W t : ℤ) - (c : ℤ)*r) := by
      dsimp [S]
      rw [eq, eq, ← Mp, ← Wp, mr]
      push_cast
      ring
    have divstep : S (P j) / (n : ℤ) =
        S (P i) / (n : ℤ) + ((W t : ℤ) - (c : ℤ)*r) :=
      (congrArg (fun z : ℤ => z / (n : ℤ)) step).trans
        (Int.add_mul_ediv_left _ _ npos.ne')
    have he : (W t : ℤ) - (c : ℤ)*r = 0 := by
      apply add_left_cancel (a := S (P i) / (n : ℤ))
      simpa only [add_zero] using (qEq.trans divstep).symm
    exact_mod_cast (sub_eq_zero.mp he)
  have cardT : t.card = j.val-i.val := by
    rw [show t = P j \ P i from rfl, card_sdiff, inter_eq_left.mpr sub,
      pSize i i.isLt.le, pSize j j.isLt.le]
  have tpos : 0 < M t := by
    have ht : t.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := ht
    exact (pos a (tsub ha)).trans_le (single_le_sum (fun b _ => Nat.zero_le (p b)) ha)
  have strict : t.card < s.card := by omega
  have less : M t < n*m := by
    have hcard : (s \ t).card = s.card - t.card := by
      rw [card_sdiff, inter_eq_left.mpr tsub]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (s \ t).card by omega)
    have hp' : 0 < M (s \ t) :=
      (pos a (sdiff_subset ha)).trans_le
        (single_le_sum (fun b _ => Nat.zero_le (p b)) ha)
    have hsum : M (s \ t) + M t = M s := sum_sdiff tsub
    change M s = _ at mass
    omega
  have rpos : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at mr
    omega
  exact ⟨t,tsub,r,rpos, Nat.lt_of_mul_lt_mul_left (by simpa [mr] using less),mr,wr⟩
private def Layer := Σ _ : ℕ, ℕ

private def profile (s : Finset Layer) (v : ℕ) : ℕ :=
  ∑ a ∈ s, if v ≤ a.1 then 1 else 0

private theorem profileWeight (K : ℕ) (s : Finset Layer)
    (cap : ∀ a ∈ s, a.1 ≤ K) (w : ℕ → ℕ) :
    ∑ v ∈ range (K+1), w v * profile s v =
      ∑ a ∈ s, ∑ v ∈ range (a.1+1), w v := by
  simp only [profile, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have eq : (range (K+1)).filter (fun v => v ≤ a.1) = range (a.1+1) := by
    ext v
    have := cap a ha
    simp
    omega
  rw [← eq, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split <;> simp

private theorem profileMono (s : Finset Layer) (v : ℕ) :
    profile s (v+1) ≤ profile s v := by
  refine sum_le_sum fun a _ => ?_
  split_ifs <;> omega

private theorem profileFull (K : ℕ) (y : ℕ → ℕ)
    (mono : ∀ v < K, y (v+1) ≤ y v) :
    let d := fun j => if j < K then y j - y (j+1) else y j
    let s := (range (K+1)).sigma (fun j => range (d j))
    ∀ v ≤ K, profile s v = y v := by
  intro d s v hv
  have layerSum (i : ℕ) (hi : i ≤ K) : ∑ j ∈ Ico i (K+1), d j = y i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have eq : Ico K (K+1) = {K} := by ext j; simp
      simp [eq, d]
    | of_succ j hj ih =>
      rw [sum_eq_sum_Ico_succ_bot (by omega), ih]
      dsimp [d]
      rw [if_pos hj, Nat.sub_add_cancel (mono j hj)]
  have eq : (range (K+1)).filter (fun j => v ≤ j) = Ico v (K+1) := by
    ext j
    simp [and_comm]
  change (∑ a ∈ s, if v ≤ a.1 then 1 else 0) = y v
  dsimp [s]
  rw [sum_sigma, ← layerSum v hv, ← eq, sum_filter]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem layerCut (n K m c : ℕ) (hn : 0 < n) (hm : 0 < m)
    (y : ℕ → ℕ) (mono : ∀ v < K, y (v+1) ≤ y v)
    (large : n*(K*(K+1)+1) < y 0)
    (mass : ∑ v ∈ range (K+1), y v = n*m)
    (moment : ∑ v ∈ range (K+1), v*y v = c*m) :
    ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
      (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
      (∀ v < K, z (v+1) ≤ z v) ∧
      ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r := by
  classical
  let d := fun j => if j < K then y j - y (j+1) else y j
  let s : Finset Layer := (range (K+1)).sigma (fun j => range (d j))
  let p := fun a : Layer => a.1+1
  let q := fun a : Layer => ∑ v ∈ range (a.1+1), v
  let B := ∑ v ∈ range (K+1), v
  have cap (a : Layer) (ha : a ∈ s) : a.1 ≤ K :=
    Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1)
  have join (v : ℕ) (hv : v ≤ K) : profile s v = y v := profileFull K y mono v hv
  have wEq (w : ℕ → ℕ) :
      ∑ v ∈ range (K+1), w v * profile s v = ∑ v ∈ range (K+1), w v * y v := by
    exact sum_congr rfl fun v hv => by rw [join v (Nat.le_of_lt_succ (mem_range.mp hv))]
  have mp : ∑ a ∈ s, p a = n*m := by
    have h := (profileWeight K s cap (fun _ => 1)).symm.trans (wEq (fun _ => 1))
    simpa [p, mass] using h
  have mq : ∑ a ∈ s, q a = c*m :=
    (profileWeight K s cap id).symm.trans ((wEq id).trans moment)
  have tri : 2*B = (K+1)*K := by
    simpa [B, Nat.mul_comm 2] using sum_range_id_mul_two (K+1)
  have q2 (a : Layer) : 2*q a = (a.1+1)*a.1 := by
    simpa [q, Nat.mul_comm 2] using sum_range_id_mul_two (a.1+1)
  have qp (a : Layer) (ha : a ∈ s) : 2*q a ≤ K*p a := by
    change 2*q a ≤ K*(a.1+1)
    rw [q2, Nat.mul_comm K]
    exact Nat.mul_le_mul_left _ (cap a ha)
  have c2 : 2*c ≤ K*n := by
    have h := sum_le_sum fun a ha => qp a ha
    rw [← mul_sum, ← mul_sum, mq, mp, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h hm
  have ceiling : c*(K+1) ≤ n*B := by
    have h := Nat.mul_le_mul_right (K+1) c2
    nlinarith only [h, congrArg (n * ·) tri]
  have bound (a : Layer) (ha : a ∈ s) :
      -(↑n * ↑B : ℤ) ≤ (↑n * ↑(q a) - ↑c * ↑(p a) : ℤ) ∧
      (↑n * ↑(q a) - ↑c * ↑(p a) : ℤ) ≤ ↑n * ↑B := by
    have len : p a ≤ K+1 := Nat.succ_le_succ (cap a ha)
    have cp : c*p a ≤ n*B := (Nat.mul_le_mul_left c len).trans ceiling
    have qB : q a ≤ B := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr len)
      (fun _ _ _ => Nat.zero_le _)
    have lo : (c : ℤ) * (p a : ℤ) ≤ (n : ℤ) * B := by exact_mod_cast cp
    have hi : (n : ℤ) * (q a : ℤ) ≤ (n : ℤ) * B := by
      exact_mod_cast Nat.mul_le_mul_left n qB
    have qp' : 0 ≤ (n : ℤ) * (q a : ℤ) := by positivity
    have cp' : 0 ≤ (c : ℤ) * (p a : ℤ) := by positivity
    omega
  have card : s.card = y 0 := by simpa [profile] using join 0 (Nat.zero_le K)
  have many : (2*B+1)*n < s.card := by
    simpa only [card, tri, Nat.mul_comm n, Nat.mul_comm (K+1) K] using large
  obtain ⟨t,ts,r,hr,hrm,mt,mq'⟩ :=
    balancedSubset s p q B n m c hn (fun _ _ => Nat.succ_pos _) bound mp mq many
  have tcap (a : Layer) (ha : a ∈ t) := cap a (ts ha)
  refine ⟨r,profile t,profile (s \ t),hr,hrm,?_,
    fun v _ => profileMono t v, fun v _ => profileMono (s \ t) v,?_,?_⟩
  · intro v hv
    rw [← join v hv, add_comm]
    exact (sum_sdiff ts).symm
  · simpa [p, mt] using profileWeight K t tcap (fun _ => 1)
  · exact (profileWeight K t tcap id).trans mq'

end OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H1



theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1.H1 := by

  intro n K m c hn hm y mono mass moment large

  exact OMA.P_finance_monotone_count_vector_blocks_R2_H2_R1_H1.layerCut

    n K m c hn hm y mono large mass moment
