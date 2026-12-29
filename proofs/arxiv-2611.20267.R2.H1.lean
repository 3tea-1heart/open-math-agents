import OMAReductions.R_arxiv_2611_20267_R2

-- Problem: arxiv-2611.20267.R2.H1 (Borel reduction of 1D shift equivalence to E_1)

namespace OMA.P_arxiv_2611_20267_R2_H1

open OMA.S_arxiv_2611_20267

abbrev Seq := ℕ → Bool

def SeqShiftEq (x y : Seq) : Prop :=
  ∃ a b : ℕ, ∀ k : ℕ, x (k + a) = y (k + b)

def toSeq (x : Configuration 1) : Seq :=
  fun n => x fun _ => n

lemma shiftEquivalent_iff_seqShiftEq (x y : Configuration 1) :
    ShiftEquivalent x y ↔ SeqShiftEq (toSeq x) (toSeq y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a 0, b 0, fun k => ?_⟩
    have hk := h fun _ => k
    rwa [eq_const_of_unique a, eq_const_of_unique b] at hk
  · rintro ⟨a, b, h⟩
    refine ⟨fun _ => a, fun _ => b, fun k => ?_⟩
    rw [eq_const_of_unique k]
    exact h (k 0)

lemma seqShiftEq_symm {x y : Seq} : SeqShiftEq x y → SeqShiftEq y x :=
  fun ⟨a, b, h⟩ => ⟨b, a, fun k => (h k).symm⟩

lemma seqShiftEq_trans {x y z : Seq} : SeqShiftEq x y → SeqShiftEq y z → SeqShiftEq x z :=
  fun ⟨a, b, h⟩ ⟨c, d, g⟩ => ⟨a + c, b + d, fun k => by
    rw [add_comm a, ← add_assoc, h, add_right_comm, g, add_assoc]⟩

open Classical in
noncomputable def liminfTail (x : Seq) (m : ℕ) : Bool :=
  decide ¬∀ K, ∃ k ≥ K, (∀ i < m, x (i + k) = liminfTail x i) ∧ x (m + k) = false

lemma liminfTail_eq_false_iff (x : Seq) (m : ℕ) :
    liminfTail x m = false ↔
      ∀ K, ∃ k ≥ K, (∀ i < m, x (i + k) = liminfTail x i) ∧ x (m + k) = false := by
  rw [liminfTail]
  simp

lemma liminfTail_infinitely_often (x : Seq) (m K : ℕ) :
    ∃ k ≥ K, ∀ i < m, x (i + k) = liminfTail x i := by
  induction m generalizing K with
  | zero => exact ⟨K, le_rfl, by simp⟩
  | succ m ih =>
    simp only [Nat.forall_lt_succ_right]
    cases hm : liminfTail x m with
    | false => exact (liminfTail_eq_false_iff x m).1 hm K
    | true =>
      obtain ⟨K0, h0⟩ := not_forall.1 (mt (liminfTail_eq_false_iff x m).2 (by simp [hm]))
      push Not at h0
      obtain ⟨k, hk, h⟩ := ih (max K K0)
      exact ⟨k, le_of_max_le_left hk, h, by simpa using h0 k (le_of_max_le_right hk) h⟩

lemma liminfTail_shift_invariant {x y : Seq} (h : SeqShiftEq x y) :
    liminfTail x = liminfTail y := by
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have key : ∀ x y : Seq, SeqShiftEq x y → (∀ i < m, liminfTail x i = liminfTail y i) →
        liminfTail x m = false → liminfTail y m = false := by
      rintro x y ⟨a, b, hab⟩ ih hx
      rw [liminfTail_eq_false_iff] at hx ⊢
      intro K
      obtain ⟨k, hk, hpre, hm⟩ := hx (K + a)
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ k by omega)
      have e : ∀ i, y (i + (c + b)) = x (i + (c + a)) := fun i => by
        simp only [← add_assoc, hab]
      exact ⟨c + b, by omega, fun i hi => by rw [e, hpre i hi, ih i hi], by rw [e, hm]⟩
    have h1 := key x y h ih
    have h2 := key y x (seqShiftEq_symm h) fun i hi => (ih i hi).symm
    revert h1 h2
    cases liminfTail x m <;> cases liminfTail y m <;> simp

lemma measurable_liminfTail_apply (m : ℕ) : Measurable fun x : Seq => liminfTail x m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h : Measurable fun x : Seq => liminfTail x m = false := by
      simp only [liminfTail_eq_false_iff]
      exact .forall fun K => .exists fun k => .and measurable_const <|
        .and (.forall fun i => .forall fun hi => (measurable_pi_apply _).eq (ih i hi))
          ((measurable_pi_apply _).eq_const _)
    exact measurable_to_bool (by simpa [Set.preimage] using h.not)

open Classical in
noncomputable def firstMatch (x : Seq) (n : ℕ) : ℕ :=
  Nat.find ((liminfTail_infinitely_often x n 0).imp fun _ => And.right)

lemma firstMatch_spec (x : Seq) (n : ℕ) : ∀ i < n, x (i + firstMatch x n) = liminfTail x i := by
  classical
  exact Nat.find_spec ((liminfTail_infinitely_often x n 0).imp fun _ => And.right)

lemma measurable_firstMatch (n : ℕ) : Measurable fun x : Seq => firstMatch x n := by
  classical
  exact measurable_find _ fun k => (Measurable.forall fun i => .forall fun _ =>
    (measurable_pi_apply _).eq (measurable_liminfTail_apply _)).setOf

open Classical in
noncomputable def reduceSeq (x : Seq) (n : ℕ) : Seq :=
  if SeqShiftEq x (liminfTail x) then liminfTail x else fun i => x (i + firstMatch x n)

lemma measurable_reduceSeq : Measurable reduceSeq := by
  classical
  exact measurable_pi_iff.2 fun n => .ite
    (Measurable.exists fun a => .exists fun b => .forall fun k =>
      (measurable_pi_apply _).eq (measurable_liminfTail_apply _)).setOf
    (measurable_pi_iff.2 measurable_liminfTail_apply)
    (measurable_pi_iff.2 fun m =>
      (measurable_from_prod_countable_left (f := fun p : Seq × ℕ => p.1 (m + p.2))
        fun k => measurable_pi_apply (m + k)).comp (measurable_id.prodMk (measurable_firstMatch n)))

lemma reduceSeq_shiftEq (x : Seq) (n : ℕ) : SeqShiftEq x (reduceSeq x n) := by
  unfold reduceSeq
  split_ifs with h
  exacts [h, ⟨firstMatch x n, 0, fun k => by simp⟩]

lemma eventually_le_firstMatch {x : Seq} (hx : ¬SeqShiftEq x (liminfTail x)) (a : ℕ) :
    ∀ᶠ n in Filter.atTop, a ≤ firstMatch x n := by
  have : ∀ i ∈ Set.Iio a, ∀ᶠ n in Filter.atTop, firstMatch x n ≠ i := fun i _ => by
    obtain ⟨m, hm⟩ : ∃ m, x (m + i) ≠ liminfTail x m := by
      by_contra! h
      exact hx ⟨i, 0, h⟩
    filter_upwards [Filter.eventually_gt_atTop m] with n hn h
    exact hm (h ▸ firstMatch_spec x n m hn)
  filter_upwards [(Set.finite_Iio a).eventually_all.2 this] with n hn
  exact le_of_not_gt fun h => hn _ h rfl

lemma firstMatch_shift {x y : Seq} {a b n : ℕ} (hab : ∀ k, x (k + a) = y (k + b))
    (hL : liminfTail x = liminfTail y) (h : a ≤ firstMatch x n) :
    firstMatch y n + a ≤ firstMatch x n + b := by
  classical
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' h
  have : firstMatch y n ≤ c + b := Nat.find_min' _ fun i hi => by
    rw [← hL, ← firstMatch_spec x n i hi, hc]
    simp only [← add_assoc, hab]
  omega

lemma tailEquivalent_reduceSeq_iff (x y : Seq) :
    SeqShiftEq x y ↔ TailEquivalent (reduceSeq x) (reduceSeq y) := by
  constructor
  · intro hxy
    have hL := liminfTail_shift_invariant hxy
    have hQ : SeqShiftEq x (liminfTail x) ↔ SeqShiftEq y (liminfTail y) := hL ▸
      ⟨seqShiftEq_trans (seqShiftEq_symm hxy), seqShiftEq_trans hxy⟩
    by_cases hx : SeqShiftEq x (liminfTail x)
    · exact ⟨0, fun _ => by simpa only [reduceSeq, if_pos hx, if_pos (hQ.1 hx)] using hL⟩
    · have hy := mt hQ.2 hx
      obtain ⟨a, b, hab⟩ := hxy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        ((eventually_le_firstMatch hx a).and (eventually_le_firstMatch hy b))
      refine ⟨N, fun k => ?_⟩
      obtain ⟨h1, h2⟩ := hN (N + k) (Nat.le_add_right _ _)
      have h3 := firstMatch_shift hab hL h1
      have h4 := firstMatch_shift (fun k => (hab k).symm) hL.symm h2
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' h1
      have hd : firstMatch y (N + k) = c + b := by omega
      funext i
      simp only [reduceSeq, if_neg hx, if_neg hy, hc, hd, ← add_assoc, hab]
  · exact fun ⟨N, h⟩ => seqShiftEq_trans (h 0 ▸ reduceSeq_shiftEq x _)
      (seqShiftEq_symm (reduceSeq_shiftEq y (N + 0)))

end OMA.P_arxiv_2611_20267_R2_H1

theorem OMA.solution : OMA.R_arxiv_2611_20267_R2.H1 := by
  exact ⟨fun x => OMA.P_arxiv_2611_20267_R2_H1.reduceSeq (OMA.P_arxiv_2611_20267_R2_H1.toSeq x),
    OMA.P_arxiv_2611_20267_R2_H1.measurable_reduceSeq.comp
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _),
    fun x y => (OMA.P_arxiv_2611_20267_R2_H1.shiftEquivalent_iff_seqShiftEq x y).trans
      (OMA.P_arxiv_2611_20267_R2_H1.tailEquivalent_reduceSeq_iff _ _)⟩
