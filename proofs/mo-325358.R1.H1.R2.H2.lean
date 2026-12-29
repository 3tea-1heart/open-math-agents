import OMAReductions.R_mo_325358_R1_H1_R2

-- Proof mo-325358.R1.H1.R2.H2: finite differences of products of shift-covariant functions vanish
-- once the number of difference steps strictly exceeds the number of factors.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_mo_325358_R1_H1_R2_H2

private def diffOp {R X : Type*} [Sub R] (d : List (X → X)) (h : X → R) : X → R :=
  d.foldr (fun a g y => g y - g (a y)) h

private lemma diffOp_append {R X : Type*} [Sub R] (ds es : List (X → X)) (h : X → R) :
    diffOp (ds ++ es) h = diffOp ds (diffOp es h) := by
  unfold diffOp
  rw [List.foldr_append]

private lemma diffOp_const_mul {R X : Type*} [Ring R] (d : List (X → X)) (c : R) (h : X → R) :
    diffOp d (fun y => c * h y) = fun y => c * diffOp d h y := by
  induction d with
  | nil => rfl
  | cons a ds ih =>
    funext y
    simp only [diffOp, List.foldr_cons] at ih ⊢
    rw [ih, ← mul_sub]

private lemma diffOp_sum {R X α : Type*} [Ring R] (d : List (X → X)) (s : Finset α)
    (F : α → X → R) :
    diffOp d (fun y => ∑ t ∈ s, F t y) = fun y => ∑ t ∈ s, diffOp d (F t) y := by
  induction d with
  | nil => rfl
  | cons a ds ih =>
    funext y
    simp only [diffOp, List.foldr_cons] at ih ⊢
    rw [ih, Finset.sum_sub_distrib]

private lemma diff_prod_shift {R X I : Type*} [CommRing R] [DecidableEq I]
    (S : Finset I) (f : I → X → R) (z : I → R) (a : X → X)
    (ha : ∀ i ∈ S, ∀ x, f i (a x) = f i x + z i) (y : X) :
    (∏ i ∈ S, f i y) - (∏ i ∈ S, f i (a y)) =
      ∑ T ∈ S.powerset.erase S, (-(∏ i ∈ S \ T, z i)) * (∏ i ∈ T, f i y) := by
  have h1 : (∏ i ∈ S, f i (a y)) = ∏ i ∈ S, (f i y + z i) :=
    Finset.prod_congr rfl fun i hi => ha i hi y
  rw [h1, Finset.prod_add]
  have hmem : S ∈ S.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [← Finset.add_sum_erase S.powerset (fun T => (∏ i ∈ T, f i y) * ∏ i ∈ S \ T, z i) hmem]
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, sub_add_cancel_left]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring

private lemma diffOp_prod_vanish {R X I : Type*} [CommRing R] [DecidableEq I]
    (d : List (X → X)) (S : Finset I) (f : I → X → R)
    (hd : ∀ a ∈ d, ∀ i, ∃ z : R, ∀ x, f i (a x) = f i x + z)
    (hcard : S.card < d.length) :
    diffOp d (fun y => ∏ i ∈ S, f i y) = fun _ => 0 := by
  induction d using List.reverseRecOn generalizing S with
  | nil => simp at hcard
  | append_singleton ds a ih =>
    have ha_all : ∀ i, ∃ z : R, ∀ x, f i (a x) = f i x + z :=
      fun i => hd a (by simp) i
    choose z hz using ha_all
    have hds : ∀ b ∈ ds, ∀ i, ∃ z : R, ∀ x, f i (b x) = f i x + z :=
      fun b hb => hd b (by simp [hb])
    rw [diffOp_append]
    have hstep : diffOp [a] (fun y => ∏ i ∈ S, f i y) =
        fun y => ∑ T ∈ S.powerset.erase S, (-(∏ i ∈ S \ T, z i)) * (∏ i ∈ T, f i y) := by
      funext y
      exact diff_prod_shift S f z a (fun i _ x => hz i x) y
    rw [hstep, diffOp_sum]
    funext y
    apply Finset.sum_eq_zero
    intro T hT
    rw [diffOp_const_mul]
    have hTss : T ⊂ S :=
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)).ssubset_of_ne
        (Finset.ne_of_mem_erase hT)
    have hTlt : T.card < ds.length := by
      have h1 : T.card < S.card := Finset.card_lt_card hTss
      simp only [List.length_append, List.length_singleton] at hcard
      omega
    rw [ih T hds hTlt]
    ring

end OMA.P_mo_325358_R1_H1_R2_H2

open OMA.P_mo_325358_R1_H1_R2_H2 in
theorem OMA.solution : OMA.R_mo_325358_R1_H1_R2.H2 := by
  classical
  intro p _ X I _ f d hd hlen x
  have h := diffOp_prod_vanish d Finset.univ f hd (by simpa using hlen)
  exact congrFun h x
