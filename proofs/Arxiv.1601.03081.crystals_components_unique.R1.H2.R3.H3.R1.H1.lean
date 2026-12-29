import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1
import Mathlib
open List (mem_cons range)

/-! Kernel certificates for distinct recurrence products through one billion. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1


private def row (r i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
    (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i

private def value (r i : ℕ) : ℕ :=
  (2*(row r i).1-1)*(2*((row r i).1+(row r i).2)-1)

private def product (p : ℕ × ℕ) : ℕ := value p.1 p.2

private theorem param_mono (i : ℕ) : Monotone (fun r => value r i) :=
  (OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.value_param_lt i).monotone

private theorem index_mono (r : ℕ) : Monotone (value r) :=
  (OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.value_index_lt r).monotone

private def inBound (r i : ℕ) : Bool := decide (value r i ≤ 1000000000)

private def candidates : List (ℕ × ℕ) :=
  (range 640).flatMap fun r =>
    ((range 128).takeWhile (inBound r)).map fun i => (r,i)

private def bucket (k : ℕ) : List (ℕ × ℕ) :=
  candidates.filter fun p => product p % 37 == k

private theorem mem_prefix {r i : ℕ} (hi : value r i ≤ 1000000000)
    {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hm : i ∈ l) :
    i ∈ l.takeWhile (inBound r) := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.1 hs
    have hai : a ≤ i := by
      rcases mem_cons.1 hm with rfl | hm
      · exact le_rfl
      · exact ha i hm
    have hb : inBound r a = true := decide_eq_true ((index_mono r hai).trans hi)
    rw [List.takeWhile_cons_of_pos hb]
    rcases mem_cons.1 hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl hm)

private theorem param_cutoff : 1000000000 < value 640 0 := by decide +kernel

set_option maxRecDepth 8192 in
section
private theorem index_cutoff : 1000000000 < value 0 128 := by decide +kernel

private theorem mem_candidates {r i : ℕ} (h : value r i ≤ 1000000000) :
    (r,i) ∈ candidates := by
  have hr : r < 640 := by
    by_contra! hge
    have hm : value 640 0 ≤ value r i :=
      (param_mono 0 hge).trans (index_mono r (Nat.zero_le i))
    exact (not_lt_of_ge (hm.trans h)) param_cutoff
  have hi : i < 128 := by
    by_contra! hge
    have hm : value 0 128 ≤ value r i :=
      (param_mono 128 (Nat.zero_le r)).trans (index_mono r hge)
    exact (not_lt_of_ge (hm.trans h)) index_cutoff
  apply List.mem_flatMap.2
  refine ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨i, ?_, rfl⟩⟩
  exact mem_prefix h (List.pairwise_lt_range.imp (fun hl => Nat.le_of_lt hl))
    (List.mem_range.2 hi)

theorem ckd1 (ν0 : _) (h : ((bucket ν0).map product).Nodup := by decide +kernel) :
    ((bucket ν0).map product).Nodup := h

private def check_0 := ckd1 0
private def check_1 := ckd1 1
private def check_2 := ckd1 2
private def check_3 := ckd1 3
private def check_4 := ckd1 4
private def check_5 := ckd1 5
private def check_6 := ckd1 6
private def check_7 := ckd1 7
private def check_8 := ckd1 8
private def check_9 := ckd1 9
private def check_10 := ckd1 10
private def check_11 := ckd1 11
private def check_12 := ckd1 12
private def check_13 := ckd1 13
private def check_14 := ckd1 14
private def check_15 := ckd1 15
private def check_16 := ckd1 16
private def check_17 := ckd1 17
private def check_18 := ckd1 18
private def check_19 := ckd1 19
private def check_20 := ckd1 20
private def check_21 := ckd1 21
private def check_22 := ckd1 22
private def check_23 := ckd1 23
private def check_24 := ckd1 24
private def check_25 := ckd1 25
private def check_26 := ckd1 26
private def check_27 := ckd1 27
private def check_28 := ckd1 28
private def check_29 := ckd1 29
private def check_30 := ckd1 30

private def check_31 := ckd1 31
private def check_32 := ckd1 32
private def check_33 := ckd1 33
private def check_34 := ckd1 34
private def check_35 := ckd1 35
private def check_36 := ckd1 36

private theorem check_bucket {k : ℕ} (hk : k < 37) : ((bucket k).map product).Nodup := by
  interval_cases k
  exacts [check_0, check_1, check_2, check_3, check_4, check_5, check_6, check_7, check_8, check_9, check_10, check_11, check_12, check_13, check_14, check_15, check_16, check_17, check_18, check_19, check_20, check_21, check_22, check_23, check_24, check_25, check_26, check_27, check_28, check_29, check_30, check_31, check_32, check_33, check_34, check_35, check_36]
end

theorem bounded_separation {r s i j : ℕ}
    (hrs : r < s) (hb : value r i ≤ 1000000000) (he : value r i = value s j) : False := by
  let k := value r i % 37
  have hcheck := check_bucket (k := k) (Nat.mod_lt _ (by decide))
  have h₁ : (r,i) ∈ bucket k := by
    apply List.mem_filter.2
    exact ⟨mem_candidates hb, beq_self_eq_true _⟩
  have h₂ : (s,j) ∈ bucket k := by
    apply List.mem_filter.2
    exact ⟨mem_candidates (he ▸ hb), by simp [product,k,he]⟩
  have hpair := List.inj_on_of_nodup_map hcheck h₁ h₂ he
  exact hrs.ne (congrArg Prod.fst hpair)

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1.H1 := by
  intro r s i j hrs hb he
  exact OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1.bounded_separation
    hrs hb he
