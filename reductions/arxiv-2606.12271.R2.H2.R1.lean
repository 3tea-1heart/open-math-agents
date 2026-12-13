import OMAReductions.R_arxiv_2606_12271_R2

/-!
A cut separating two vertices of maximum degree has local colorings on both
sides whenever at most two edges cross. Permuting the colors rules out smaller
cuts and forces opposite equality patterns on a two-edge cut. The two remaining
tasks are criticality of the two completions and density when every pair of
maximum-degree vertices has edge connectivity at least three.
-/

namespace OMA.R_arxiv_2606_12271_R2_H2_R1

open OMA.S_arxiv_2606_12271
open Finset
open scoped Classical

/-- On the side forcing equal colors, attach the two ends to a new vertex.
On the other side join the ends by one edge. Only the sizes and criticality
of the resulting graphs are needed. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (g : Ends n m), (∀ i, (g i).1 ≠ (g i).2) →
    3 ≤ maxDegree g → EdgeCritical g →
    ∀ (S : Finset (Fin n)) (e f : Fin m), e ≠ f →
    (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)) = {e, f} →
    (∃ u ∈ S, (univ.filter fun i => Incident g i u).card = maxDegree g) →
    (∃ v ∈ Sᶜ, (univ.filter fun i => Incident g i v).card = maxDegree g) →
    let proper := fun (T : Finset (Fin n)) (c : Fin m → Fin (maxDegree g)) =>
      ∀ v ∈ T, ∀ i j, i ≠ j → Incident g i v → Incident g j v → c i ≠ c j
    (∀ c, proper S c → c e = c f) →
    (∀ c, proper Sᶜ c → c e ≠ c f) →
    ∃ a b : ℕ, a + b = m + 1 ∧
      ∃ (l : Ends (S.card + 1) a) (r : Ends Sᶜ.card b),
        (∀ i, (l i).1 ≠ (l i).2) ∧ (∀ i, (r i).1 ≠ (r i).2) ∧
        maxDegree l = maxDegree g ∧ maxDegree r = maxDegree g ∧
        EdgeCritical l ∧ EdgeCritical r

/-- The residual density bound only requires large cuts between vertices
of maximum degree. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (g : Ends n m), (∀ i, (g i).1 ≠ (g i).2) →
    3 ≤ maxDegree g → EdgeCritical g →
    (∀ S : Finset (Fin n),
      (∃ u ∈ S, (univ.filter fun i => Incident g i u).card = maxDegree g) →
      (∃ v ∈ Sᶜ, (univ.filter fun i => Incident g i v).card = maxDegree g) →
      3 ≤ (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)).card) →
    (maxDegree g + 1) * n ≤ 3 * m

theorem match_pair {α : Type} [DecidableEq α] {a b x y : α}
    (h : a = b ↔ x = y) :
    ∃ σ : Equiv.Perm α, σ a = x ∧ σ b = y := by
  let τ := Equiv.swap a x
  have ha : τ a = x := Equiv.swap_apply_left _ _
  by_cases hab : a = b
  · exact ⟨τ, ha, by rw [← hab, ha, h.mp hab]⟩
  have hxb : x ≠ τ b := by rw [← ha]; exact τ.injective.ne hab
  have hxy : x ≠ y := mt h.mpr hab
  refine ⟨τ.trans (Equiv.swap (τ b) y), ?_, ?_⟩
  · rw [Equiv.trans_apply, ha, Equiv.swap_apply_of_ne_of_ne hxb hxy]
  · exact Equiv.swap_apply_left _ _

private theorem local_coloring {n m : ℕ} {g : Ends n m}
    (hc : EdgeCritical g) (hd : 3 ≤ maxDegree g)
    (S : Finset (Fin n))
    (hs : ∃ v ∈ Sᶜ, (univ.filter fun i => Incident g i v).card = maxDegree g)
    (hb : (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)).card ≤ 2) :
    ∃ c : Fin m → Fin (maxDegree g),
      ∀ v ∈ S, ∀ i j, i ≠ j → Incident g i v → Incident g j v → c i ≠ c j := by
  let E := univ.filter fun i => (g i).1 ∈ S ∨ (g i).2 ∈ S
  obtain ⟨v, hv, hvd⟩ := hs
  have hout := mem_compl.mp hv
  have hE : E ≠ univ := by
    intro he
    have hsub : (univ.filter fun i => Incident g i v) ⊆
        (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)) := by
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have hin : i ∈ E := he.symm ▸ mem_univ i
      have hor := (mem_filter.mp hin).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold Incident at hi'
      grind
    have := card_le_card hsub
    omega
  obtain ⟨c, h⟩ := hc.2.2 univ E (by simp) (Or.inr hE)
  have hin {i v} (hv : v ∈ S) (hi : Incident g i v) : i ∈ E := by
    simp only [E, mem_filter, mem_univ, true_and]
    rcases hi with h | h
    · exact Or.inl (h.symm ▸ hv)
    · exact Or.inr (h.symm ▸ hv)
  refine ⟨fun i => if hi : i ∈ E then c ⟨i, hi⟩ else ⟨0, by omega⟩, ?_⟩
  intro w hw i j hij hi hj
  simp only [dif_pos (hin hw hi), dif_pos (hin hw hj)]
  exact h _ _ w (fun he => hij (congrArg Subtype.val he)) hi hj

private theorem incompatible {n m : ℕ} {g : Ends n m}
    (hc : EdgeCritical g) (S : Finset (Fin n)) (c d : Fin m → Fin (maxDegree g))
    (hl : ∀ v ∈ S, ∀ i j, i ≠ j → Incident g i v → Incident g j v → c i ≠ c j)
    (hr : ∀ v ∈ Sᶜ, ∀ i j, i ≠ j → Incident g i v → Incident g j v → d i ≠ d j)
    (σ : Equiv.Perm (Fin (maxDegree g)))
    (hσ : ∀ i, ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S) → σ (d i) = c i) : False := by
  let C := fun i => if (g i).1 ∈ S then c i else σ (d i)
  have atLeft {v i} (hv : v ∈ S) (hi : Incident g i v) : C i = c i := by
    unfold C
    split
    · rfl
    · apply hσ
      unfold Incident at hi
      grind
  have atRight {v i} (hv : v ∉ S) (hi : Incident g i v) : C i = σ (d i) := by
    unfold C
    split
    · symm
      apply hσ
      unfold Incident at hi
      grind
    · rfl
  apply hc.2.1
  refine ⟨fun i => C i.val, ?_⟩
  intro i j v hij hi hj
  have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  change C i.val ≠ C j.val
  by_cases hv : v ∈ S
  · rw [atLeft hv hi, atLeft hv hj]
    exact hl v hv _ _ hne hi hj
  · rw [atRight hv hi, atRight hv hj]
    exact σ.injective.ne (hr v (mem_compl.mpr hv) _ _ hne hi hj)

private theorem side_size {n m : ℕ} {g : Ends n m}
    (hl : ∀ i, (g i).1 ≠ (g i).2) (hd : 3 ≤ maxDegree g)
    (S : Finset (Fin n))
    (hs : ∃ v ∈ S, (univ.filter fun i => Incident g i v).card = maxDegree g)
    (hb : (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)).card ≤ 2) :
    2 ≤ S.card := by
  obtain ⟨v, hv, hvd⟩ := hs
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card
    (hb.trans_lt (show 2 < (univ.filter fun i => Incident g i v).card by omega))
  have h := (mem_filter.mp hi).2
  simp only [mem_filter, mem_univ, true_and, not_not] at hn
  apply one_lt_card.mpr
  refine ⟨(g i).1, ?_, (g i).2, ?_, hl i⟩ <;> unfold Incident at h <;> grind

private theorem combine (splitCut : H1) {n m : ℕ} {g : Ends n m}
    (loopless : ∀ i, (g i).1 ≠ (g i).2) (hd : 3 ≤ maxDegree g) (hc : EdgeCritical g)
    (ih : ∀ t < n, ∀ b, ∀ h : Ends t b, (∀ i, (h i).1 ≠ (h i).2) →
      3 ≤ maxDegree h → EdgeCritical h → (2 * maxDegree h + 2) * t ≤ 6 * b)
    (S : Finset (Fin n)) (e f : Fin m) (hne : e ≠ f)
    (hcut : (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)) = {e, f})
    (hs : ∃ u ∈ S, (univ.filter fun i => Incident g i u).card = maxDegree g)
    (ht : ∃ u ∈ Sᶜ, (univ.filter fun i => Incident g i u).card = maxDegree g)
    (heq : ∀ c : Fin m → Fin (maxDegree g),
      (∀ v ∈ S, ∀ i j, i ≠ j → Incident g i v → Incident g j v → c i ≠ c j) → c e = c f)
    (hneq : ∀ c : Fin m → Fin (maxDegree g),
      (∀ v ∈ Sᶜ, ∀ i j, i ≠ j → Incident g i v → Incident g j v → c i ≠ c j) → c e ≠ c f) :
    (2 * maxDegree g + 2) * n ≤ 6 * m := by
  have hsc := side_size loopless hd S hs (by rw [hcut]; simp [hne])
  have htc := side_size loopless hd Sᶜ ht (by
    simp only [mem_compl, not_iff_not, hcut]
    simp [hne])
  have hsum : Sᶜ.card + S.card = n := by simp
  obtain ⟨a,b,hab,l,r,hl,hr,dl,dr,cl,cr⟩ :=
    splitCut n m g loopless hd hc S e f hne hcut hs ht heq hneq
  have left := ih _ (by show S.card + 1 < n; omega) a l hl (by omega) cl
  have right := ih _ (by show Sᶜ.card < n; omega) b r hr (by omega) cr
  rw [dl] at left
  rw [dr] at right
  have total := congrArg (fun t => (2 * maxDegree g + 2) * t) hsum
  rw [Nat.mul_add] at total
  rw [Nat.mul_add, Nat.mul_one] at left
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2606_12271_R2.H2 := by
  intro splitCut dense n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m g loopless hd hc
    by_cases large : ∀ S : Finset (Fin n),
        (∃ u ∈ S, (univ.filter fun i => Incident g i u).card = maxDegree g) →
        (∃ v ∈ Sᶜ, (univ.filter fun i => Incident g i v).card = maxDegree g) →
        3 ≤ (univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)).card
    · have h := dense n m g loopless hd hc large
      nlinarith
    simp only [not_forall, not_le] at large
    obtain ⟨S, hs, ht, hsmall⟩ := large
    let B := univ.filter fun i => ¬ ((g i).1 ∈ S ↔ (g i).2 ∈ S)
    change B.card < 3 at hsmall
    have hcomp : (univ.filter fun i => ¬ ((g i).1 ∈ Sᶜ ↔ (g i).2 ∈ Sᶜ)) = B := by
      simp only [mem_compl, not_iff_not, B]
    obtain ⟨c, hcS⟩ := local_coloring hc hd S ht (show B.card ≤ 2 by omega)
    obtain ⟨d, hdT⟩ := local_coloring hc hd Sᶜ (by rw [compl_compl]; exact hs)
      (by rw [hcomp]; omega)
    have two : B.card = 2 := by
      by_contra h
      by_cases hzero : B.card = 0
      · apply incompatible hc S c d hcS hdT (Equiv.refl _)
        intro i hi
        have hm : i ∈ B := mem_filter.mpr ⟨mem_univ _, hi⟩
        rw [card_eq_zero.mp hzero] at hm
        exact (notMem_empty i hm).elim
      obtain ⟨e, he⟩ := card_eq_one.mp (show B.card = 1 by omega)
      apply incompatible hc S c d hcS hdT (Equiv.swap (d e) (c e))
      intro i hi
      have hm : i ∈ B := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [he, mem_singleton] at hm
      rw [hm, Equiv.swap_apply_left]
    obtain ⟨e, f, hne, hcut⟩ := card_eq_two.mp two
    let proper := fun (T : Finset (Fin n)) (a : Fin m → Fin (maxDegree g)) =>
      ∀ v ∈ T, ∀ i j, i ≠ j → Incident g i v → Incident g j v → a i ≠ a j
    have clash (a b : Fin m → Fin (maxDegree g)) (ha : proper S a) (hb : proper Sᶜ b)
        (hpat : b e = b f ↔ a e = a f) : False := by
      obtain ⟨σ, he, hf⟩ := match_pair hpat
      apply incompatible hc S a b ha hb σ
      intro i hi
      have hm : i ∈ B := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [hcut, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact he
      · exact hf
    by_cases he : c e = c f
    · have hr : ∀ b, proper Sᶜ b → b e ≠ b f :=
        fun b hb h => clash c b hcS hb (iff_of_true h he)
      apply combine splitCut loopless hd hc ih S e f hne hcut hs ht _ hr
      intro a ha
      by_contra h
      exact clash a d ha hdT (iff_of_false (hr d hdT) h)
    · have hr : ∀ b, proper Sᶜ b → b e = b f := by
        intro b hb
        by_contra h
        exact clash c b hcS hb (iff_of_false h he)
      apply combine splitCut loopless hd hc ih Sᶜ e f hne (hcomp.trans hcut) ht
        (by rw [compl_compl]; exact hs) hr
      rw [compl_compl]
      exact fun a ha h => clash a d ha hdT (iff_of_true (hr d hdT) h)

end OMA.R_arxiv_2606_12271_R2_H2_R1
