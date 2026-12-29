import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Read words backwards, so extensions become cons and the last
repeated block can be tested using prefixes. -/

open Arxiv.«0912.2382»

private def repeated (w : List ℤ) (r : ℕ) : Bool :=
  (List.range (w.length / r)).any fun i =>
    (List.replicate r (w.take (i+1))).flatten.isPrefixOf w

private theorem test {L : List ℤ} (hl : L ≠ []) {r : ℕ} (hr : 0 < r) :
    repeated L.reverse r = true ↔ r ≤ k L := by
  unfold repeated
  simp only [List.length_reverse, List.any_eq_true, List.mem_range,
    List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i, hi, z, hz⟩
    have hi' : i + 1 ≤ L.length := le_trans hi (Nat.div_le_self _ _)
    apply le_csSup (bddAbove_exponents L)
    refine ⟨z.reverse, (L.reverse.take (i+1)).reverse, ?_, ?_⟩
    · intro he
      have := congrArg List.length he
      simp [List.length_take, min_eq_left hi'] at this
    · simpa only [List.reverse_reverse, List.reverse_append, List.reverse_flatten,
        List.map_replicate, List.reverse_replicate] using (congrArg List.reverse hz).symm
  · intro h
    obtain ⟨X,Y,hy,hxy⟩ := k_attained hl
    have hp : (List.replicate r Y.reverse).flatten <+: L.reverse := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h
      have he := congrArg List.reverse hxy
      rw [List.reverse_append, List.reverse_flatten, List.map_replicate,
        List.reverse_replicate, hs, List.replicate_add, List.flatten_append,
        List.append_assoc] at he
      exact ⟨_,he.symm⟩
    have len : 0 < Y.length := List.length_pos_iff.mpr hy
    refine ⟨Y.length - 1, ?_, ?_⟩
    · have he := hp.length_le
      rw [List.length_flatten, List.map_replicate, List.sum_replicate,
        List.length_reverse, smul_eq_mul, mul_comm, List.length_reverse] at he
      have := (Nat.le_div_iff_mul_le hr).mpr he
      omega
    · have hs : Y.reverse <+: L.reverse := by
        cases r with
        | zero => omega
        | succ r =>
          rw [List.replicate_succ, List.flatten_cons] at hp
          exact (List.prefix_append _ _).trans hp
      obtain ⟨z,hz⟩ := hs
      rwa [Nat.sub_add_cancel len, ← hz,
        List.take_left' (List.length_reverse (as := Y)), hz]

/-- A zero return value records that the search ran out of fuel. -/
private def search (w : List ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, r => if repeated w (r+1) then search w t (r+1) else r

private theorem search_ok (L : List ℤ) (hl : L ≠ []) (t r : ℕ) (h : r ≤ k L)
    (hn : search L.reverse t r ≠ 0) : search L.reverse t r = k L := by
  induction t generalizing r with
  | zero => simp [search] at hn
  | succ t ih =>
    rw [search] at hn ⊢
    split <;> rename_i ht
    · rw [if_pos ht] at hn
      exact ih _ ((test hl (Nat.succ_pos _)).mp ht) hn
    · have := mt (test hl (Nat.succ_pos r)).mpr ht
      omega

private def finish : ℕ → List ℤ → Bool
  | 0, _ => false
  | t+1, w =>
    let r := search w 12 1
    if r = 0 then false else if r = 1 then true else finish t (r :: w)

private theorem finish_ok {L : List ℤ} (hl : L ≠ []) (t m : ℕ)
    (h : finish t (S L m).reverse = true) : ∃ j, k (S L j) = 1 := by
  induction t generalizing m with
  | zero => simp [finish] at h
  | succ t ih =>
    have hs := S_ne_nil hl m
    rw [finish] at h
    split at h
    · contradiction
    rename_i hn
    rw [search_ok _ hs _ _ (one_le_k hs) hn] at h
    split at h
    · exact ⟨m, by assumption⟩
    · apply ih (m+1)
      simpa [S] using h

private def tree : ℕ → List ℤ → Bool
  | 0, w => finish 61 w
  | t+1, w => finish 61 w && tree t (2::w) && tree t (3::w)

private theorem tree_ok (t : ℕ) (w v : List ℤ) (h : tree t w = true)
    (hl : v.length ≤ t) (hv : ∀ x ∈ v, x = 2 ∨ x = 3) :
    finish 61 (v ++ w) = true := by
  induction t generalizing w v with
  | zero =>
    have : v = [] := by simpa using hl
    simpa [tree, this] using h
  | succ t ih =>
    simp only [tree, Bool.and_eq_true] at h
    induction v using List.reverseRecOn with
    | nil => simpa using h.1.1
    | append_singleton v x _ =>
      simp only [List.length_append, List.length_singleton] at hl
      have hv' : ∀ a ∈ v, a = 2 ∨ a = 3 := fun a ha => hv a (by simp [ha])
      rw [List.append_assoc]
      rcases hv x (by simp) with rfl | rfl
      · exact ih _ _ h.1.2 (by omega) hv'
      · exact ih _ _ h.2 (by omega) hv'

private theorem branch {t : ℕ} {w : List ℤ} (h : finish 61 w = true)
    (h₂ : tree t (2 :: w) = true) (h₃ : tree t (3 :: w) = true) :
    tree (t+1) w = true := by
  simp only [tree, h, h₂, h₃, Bool.and_self]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem checked : tree 9 [2] = true ∧ tree 9 [3] = true := by
  constructor
  all_goals
    apply branch
    · decide +kernel
    all_goals
      apply branch
      · decide +kernel
      all_goals
        apply branch <;> decide +kernel

theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H1_R1.H1 := by
  intro L hl hn ha
  apply finish_ok hn 61 0
  cases L with
  | nil => contradiction
  | cons x xs =>
    have hv : ∀ a ∈ xs.reverse, a = 2 ∨ a = 3 := by
      intro a he
      exact ha a (List.mem_cons_of_mem _ (List.mem_reverse.mp he))
    simp only [List.length_cons] at hl
    have hs : xs.reverse.length ≤ 9 := by rw [List.length_reverse]; omega
    rw [S, List.reverse_cons]
    rcases ha x (by simp) with rfl | rfl
    · exact tree_ok 9 [2] _ checked.1 hs hv
    · exact tree_ok 9 [3] _ checked.2 hs hv
