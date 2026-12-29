import OMAReductions.R_oeis_a055180_R1_H2_R1_H2_R1

/-!
For a fixed level J, count old labels jumping over J and new labels
born at counts 2 through J. The difference measures the deficit of visits
to J relative to visits to 1, up to a terminal stock and one copy per round.

Apart from the initial 4, every present label with count at most J
was introduced as a reported count in the last J rounds. Bounding the
sum of these distinct values makes the terminal stock negligible
whenever the support per round is large.
-/

namespace OMA.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a055180
open OMA.R_oeis_a055180_R1_H2_R1 (support_mono support_step)
open OMA.R_oeis_a055180_R1_H2_R1_H2_R1 (advance)

/-- An extra report to a singleton skips level two. Compare these
events with new labels reported exactly twice. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      (stage t).count y = 1 ∧ 2 < (stage (t+1)).count y).card) ≤
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      (stage t).count y = 0 ∧ (stage (t+1)).count y = 2).card) +
    (stage T).toFinset.card

/-- For higher levels allow births at any count from two through J. -/
def H2 : Prop :=
  ∀ J m : ℕ, 3 ≤ J → ∃ K : ℕ, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      0 < (stage t).count y ∧ (stage t).count y < J ∧ J < (stage (t+1)).count y).card) ≤
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      (stage t).count y = 0 ∧ 2 ≤ (stage (t+1)).count y ∧ (stage (t+1)).count y ≤ J).card) +
    (stage T).toFinset.card

lemma total_count (T : ℕ) :
    (∑ y ∈ (stage T).toFinset, (stage T).count y) ≤
      1 + 2*T*(stage T).toFinset.card := by
  induction T with
  | zero => decide
  | succ t ih =>
    let S := (stage t).toFinset
    let V := (stage (t+1)).toFinset
    have sub : S ⊆ V := support_mono (Nat.le_succ t)
    have old : (∑ y ∈ V, (stage t).count y) = ∑ y ∈ S, (stage t).count y := by
      exact (sum_subset sub fun y _ hy =>
        List.count_eq_zero.mpr (fun h => hy (List.mem_toFinset.mpr h))).symm
    have reports : (∑ y ∈ V, (S.filter fun x => (stage t).count x = y).card) ≤ S.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    have copies : (∑ y ∈ V, if (stage t).count y = 0 then 0 else 1) ≤ V.card := by
      rw [card_eq_sum_ones V]
      exact sum_le_sum fun y _ => by split <;> decide
    change (∑ y ∈ S, (stage t).count y) ≤ 1 + 2*t*S.card at ih
    change (∑ y ∈ V, (stage (t+1)).count y) ≤ 1 + 2*(t+1)*V.card
    simp only [advance t, sum_add_distrib]
    have incl := card_le_card sub
    rw [old]
    nlinarith only [ih,reports,copies,incl,Nat.mul_le_mul_left t incl]

lemma low_mass (J T : ℕ) :
    (∑ y ∈ (stage T).toFinset with (stage T).count y ≤ J, y) ≤
      4 + J*(1 + 2*T*(stage T).toFinset.card) := by
  induction T generalizing J with
  | zero =>
    have h := sum_le_sum_of_subset (f := fun y : ℕ => y)
      (filter_subset (fun y => (stage 0).count y ≤ J) (stage 0).toFinset)
    exact h.trans (by simp [stage])
  | succ t ih =>
    cases J with
    | zero =>
      have e : ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y ≤ 0) = ∅ := by
        ext y
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h => (List.count_pos_iff.mpr (List.mem_toFinset.mp h.1)).not_ge h.2
      rw [e, sum_empty]
      exact Nat.zero_le _
    | succ j =>
      let S := (stage t).toFinset
      let F := S.filter fun y => (stage t).count y ≤ j
      let R := S.image (stage t).count
      have sub : ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y ≤ j+1) ⊆ F ∪ R := by
        intro y hy
        obtain ⟨mem,small⟩ := mem_filter.mp hy
        rcases mem_union.mp (support_step t mem) with h | h
        · have rise := OMA.R_oeis_a055180_R1_H2_R1.count_rise (List.mem_toFinset.mp h)
          exact mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩)
        · exact mem_union_right _ h
      have report : (∑ y ∈ R, y) ≤ ∑ y ∈ S, (stage t).count y :=
        sum_image_le_of_nonneg (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _)
      have union := sum_union_inter (s₁ := F) (s₂ := R) (f := fun y => y)
      have bound : 1 + 2*t*S.card ≤ 1 + 2*(t+1)*(stage (t+1)).toFinset.card := by
        have h : S.card ≤ (stage (t+1)).toFinset.card := card_le_card (support_mono (Nat.le_succ t))
        gcongr
        omega
      refine (sum_le_sum_of_subset (f := fun y => y) sub).trans ?_
      have old : (∑ y ∈ F, y) ≤ 4 + j*(1 + 2*t*S.card) := ih j
      have now : (∑ y ∈ R, y) ≤ 1 + 2*t*S.card := report.trans (total_count t)
      nlinarith only [old,now,union,Nat.zero_le (∑ y ∈ F ∩ R, y),
        Nat.mul_le_mul_left (j+1) bound]

lemma cutoff (F : Finset ℕ) (B : ℕ) :
    B * F.card ≤ B*B + ∑ y ∈ F, y := by
  have h : (∑ _y ∈ F, B) ≤ ∑ y ∈ F, ((if y < B then B else 0) + y) :=
    sum_le_sum fun y _ => by split <;> omega
  have sub : (F.filter fun y => y < B) ⊆ range B :=
    fun y hy => mem_range.mpr (mem_filter.mp hy).2
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at h
  have small := card_le_card sub
  rw [card_range] at small
  rw [mul_comm B F.card]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ small) _)

lemma stock_bound (J m : ℕ) :
    ∃ K : ℕ, ∀ T : ℕ, K*(T+1) < (stage T).toFinset.card →
      m * ((stage T).toFinset.filter fun y =>
        2 ≤ (stage T).count y ∧ (stage T).count y ≤ J).card ≤ (stage T).toFinset.card := by
  let d := 2*m*(4+2*J) + 1
  refine ⟨2*m*d,?_⟩
  intro T many
  let D := (stage T).toFinset.card
  let F := (stage T).toFinset.filter fun y =>
    2 ≤ (stage T).count y ∧ (stage T).count y ≤ J
  let B := d*(T+1)
  have dp : 0 < D := Nat.zero_lt_of_lt many
  have bp : 0 < B := by unfold B d; positivity
  have p : 1 ≤ (T+1)*D := by nlinarith
  have sub : F ⊆ ((stage T).toFinset.filter fun y => (stage T).count y ≤ J) :=
    fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
  have mass : (∑ y ∈ F, y) ≤ (4+2*J)*((T+1)*D) := by
    refine (sum_le_sum_of_subset (f := fun y => y) sub).trans ((low_mass J T).trans ?_)
    change 4 + J*(1+2*T*D) ≤ _
    nlinarith only [p,dp,Nat.mul_le_mul_left J dp]
  have paid : 2*m*(∑ y ∈ F, y) ≤ B*D := by
    refine (Nat.mul_le_mul_left _ mass).trans ?_
    unfold B d
    nlinarith only [p]
  have hB : 2*m*B ≤ D := by unfold B; rw [← mul_assoc]; exact many.le
  change m * F.card ≤ D
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*B by omega)
  nlinarith only [paid,Nat.mul_le_mul_right B hB,Nat.mul_le_mul_left (2*m) (cutoff F B)]

lemma crossing (J c d : ℕ) (hJ : 2 ≤ J) (rise : c < d) :
    (if c = 1 then 1 else 0) +
      (if 2 ≤ c ∧ c ≤ J then 1 else 0) +
      (if c = 0 ∧ 2 ≤ d ∧ d ≤ J then 1 else 0) =
    (if c = J then 1 else 0) +
      (if 2 ≤ d ∧ d ≤ J then 1 else 0) +
      (if 0 < c ∧ c < J ∧ J < d then 1 else 0) := by
  split_ifs <;> omega

lemma balance_row (J t : ℕ) (hJ : 2 ≤ J) :
    let S := (stage t).toFinset
    let V := (stage (t+1)).toFinset
    let c := (stage t).count
    let d := (stage (t+1)).count
    (S.filter fun y => c y = 1).card + (S.filter fun y => 2 ≤ c y ∧ c y ≤ J).card +
      (V.filter fun y => c y = 0 ∧ 2 ≤ d y ∧ d y ≤ J).card =
    (S.filter fun y => c y = J).card + (V.filter fun y => 2 ≤ d y ∧ d y ≤ J).card +
      (V.filter fun y => 0 < c y ∧ c y < J ∧ J < d y).card := by
  intro S V c d
  have same (p : ℕ → Prop) [DecidablePred p] (hp : ¬p 0) :
      (S.filter fun y => p (c y)) = (V.filter fun y => p (c y)) := by
    ext y
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨support_mono (Nat.le_succ t) h.1,h.2⟩
    · intro h
      refine ⟨?_,h.2⟩
      by_contra hn
      have zero : c y = 0 := List.count_eq_zero.mpr (fun z => hn (List.mem_toFinset.mpr z))
      exact hp (zero ▸ h.2)
  rw [same (fun a => a = 1) (by decide),same (fun a => 2 ≤ a ∧ a ≤ J) (by omega),
    same (fun a => a = J) (by omega)]
  simp only [card_filter,← sum_add_distrib]
  refine sum_congr rfl fun y hy => crossing J (c y) (d y) hJ ?_
  by_cases h : y ∈ stage t
  · exact OMA.R_oeis_a055180_R1_H2_R1.count_rise h
  · have zero : c y = 0 := List.count_eq_zero.mpr h
    rw [zero]
    exact List.count_pos_iff.mpr (List.mem_toFinset.mp hy)

/-- The two inequalities keep the possible one-copy correction from each
round and the initial occurrence of label four. -/
lemma balance (J T : ℕ) (hJ : 2 ≤ J) :
    let loss := ∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      0 < (stage t).count y ∧ (stage t).count y < J ∧ J < (stage (t+1)).count y).card
    let gain := ∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      (stage t).count y = 0 ∧ 2 ≤ (stage (t+1)).count y ∧ (stage (t+1)).count y ≤ J).card
    let stock := ((stage T).toFinset.filter fun y =>
      2 ≤ (stage T).count y ∧ (stage T).count y ≤ J).card
    (stage T).count 1 + gain ≤ (stage T).count J + loss + stock + (T+1) ∧
    (stage T).count J + loss + stock ≤ (stage T).count 1 + gain + (T+1) := by
  induction T with
  | zero =>
    have empty : ((stage 0).toFinset.filter fun y =>
        2 ≤ (stage 0).count y ∧ (stage 0).count y ≤ J) = ∅ := by
      ext y
      simp only [mem_filter,notMem_empty,iff_false]
      intro h
      have hy : y = 4 := by simpa [stage] using h.1
      subst y
      exact (by decide : ¬ 2 ≤ (stage 0).count 4) h.2.1
    dsimp only
    rw [empty,card_empty]
    simp [stage,List.count_cons]
    split_ifs <;> omega
  | succ t ih =>
    have step := balance_row J t hJ
    dsimp only at step ih ⊢
    rw [sum_range_succ,sum_range_succ,advance t 1,advance t J]
    split_ifs <;> omega

lemma compare_levels (J : ℕ) (hJ : 2 ≤ J) :
    (∀ m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K*(T+1) < (stage T).toFinset.card →
      m * (stage T).count 1 ≤ m * (stage T).count J + (stage T).toFinset.card) ↔
    (∀ m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K*(T+1) < (stage T).toFinset.card →
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      0 < (stage t).count y ∧ (stage t).count y < J ∧ J < (stage (t+1)).count y).card) ≤
    m * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
      (stage t).count y = 0 ∧ 2 ≤ (stage (t+1)).count y ∧ (stage (t+1)).count y ≤ J).card) +
    (stage T).toFinset.card) := by
  constructor
  · intro h m
    obtain ⟨K,b⟩ := h (2*m)
    refine ⟨max K (2*m),?_⟩
    intro T ht
    have le := b T (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) ht)
    have small := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) ht
    have eq := Nat.mul_le_mul_left m (balance J T hJ).2
    simp only [mul_add,mul_assoc] at eq le small
    omega
  · intro h m
    obtain ⟨K,b⟩ := h (3*m)
    obtain ⟨L,c⟩ := stock_bound J (3*m)
    refine ⟨max K (max L (3*m)),?_⟩
    intro T ht
    have slack := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) ht
    have le := b T (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) ht)
    have low := c T (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) slack)
    have small := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) slack
    have eq := Nat.mul_le_mul_left m (balance J T hJ).1
    simp only [mul_add,mul_assoc] at eq le low small
    omega

lemma first_level :
    H1 ↔ (∀ m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K*(T+1) < (stage T).toFinset.card →
      m * (stage T).count 1 ≤ m * (stage T).count 2 + (stage T).toFinset.card) := by
  rw [compare_levels 2 (by decide)]
  have skip (a b : ℕ) : (0 < a ∧ a < 2 ∧ 2 < b) ↔ (a = 1 ∧ 2 < b) := by omega
  have born (a b : ℕ) : (a = 0 ∧ 2 ≤ b ∧ b ≤ 2) ↔ (a = 0 ∧ b = 2) := by omega
  simp only [H1,skip,born]

lemma converse (target : OMA.R_oeis_a055180_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · exact first_level.mpr (target 1)
  · intro J m hJ
    apply (compare_levels J (by omega)).mp _ m
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ J)]
    exact target (J-1)

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1_H2_R1_H2_R1.H2 := by
  intro two high j m
  rcases j with _ | (_ | j)
  · exact ⟨0,fun _ _ => Nat.le_add_right _ _⟩
  · exact first_level.mp two m
  · exact (compare_levels (j+3) (by omega)).mpr (fun a => high _ a (by omega)) m

end OMA.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1
