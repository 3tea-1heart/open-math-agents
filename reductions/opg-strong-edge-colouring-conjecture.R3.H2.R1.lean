import OMAReductions.R_opg_strong_edge_colouring_conjecture_R3

-- Reduction opg-strong-edge-colouring-conjecture.R3.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_strong_edge_colouring_conjecture_R3_H2_R1

open Finset SimpleGraph


/- Local two-step incidence count in a subcubic graph. -/
open Classical in
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 3 →
    let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
    ∀ (S : Finset G.edgeSet) (e : G.edgeSet), (S.filter (clash e)).card ≤ 12

/- A dense core must have a deletion breaking one of the local
multiplicity or rigidity conditions. No colouring of the core is given. -/
open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → G.maxDegree = 3 →
    let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
    let proper := fun (T : Finset G.edgeSet) (f : G.edgeSet → Fin 10) =>
      ∀ a ∈ T, ∀ b ∈ T, clash a b → f a ≠ f b
    ∀ S : Finset G.edgeSet, S.Nonempty →
      (∀ e ∈ S, 10 ≤ (S.filter (clash e)).card ∧ (S.filter (clash e)).card ≤ 12) →
      (∀ e ∈ S, ∃ c : G.edgeSet → Fin 10, proper (S.erase e) c) →
      (∀ e ∈ S, ∀ c : G.edgeSet → Fin 10, proper (S.erase e) c →
        let N := S.filter (clash e)
        let F := fun i => N.filter (fun x => c x = i)
        20 ≤ N.card + (univ.filter (fun i => (F i).card = 1)).card ∧
        (∀ i, (F i).card ≤ 3) ∧
        ∀ i a, F i = {a} → ∀ j, j ≠ i →
          ∃ b ∈ S.erase e, clash a b ∧ c b = j) → False

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R3.H2 := by
  classical
  intro cap rigidity V _ G _ conn bip hd
  let m := 10
  let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
  let proper := fun (T : Finset G.edgeSet) (f : G.edgeSet → Fin m) =>
      ∀ a ∈ T, ∀ b ∈ T, clash a b → f a ≠ f b
  have rev {a b : G.edgeSet} (h : clash a b) : clash b a := by
    obtain ⟨hn, x, hx, y, hy, hxy⟩ := h
    exact ⟨hn.symm, y, hy, x, hx, hxy.imp Eq.symm (fun t => t.symm)⟩
  
  have fill {S : Finset G.edgeSet} {e : G.edgeSet} {c : G.edgeSet → Fin m}
      (hc : proper (S.erase e) c) (k : Fin m)
      (free : ∀ a ∈ S, clash e a → c a ≠ k) :
      ∃ d : G.edgeSet → Fin m, proper S d := by
    refine ⟨fun a => if a = e then k else c a, ?_⟩
    intro a ha b hb hab
    by_cases ae : a = e
    · subst a
      simpa only [↓reduceIte, if_neg hab.1.symm] using (free b hb hab).symm
    by_cases be : b = e
    · subst b
      simpa only [if_neg ae, ↓reduceIte] using free a ha (rev hab)
    simpa only [if_neg ae, if_neg be] using
      hc a (mem_erase.mpr ⟨ae, ha⟩) b (mem_erase.mpr ⟨be, hb⟩) hab
  suffices good : ∃ c : G.edgeSet → Fin m, proper univ c by
    obtain ⟨c, hc⟩ := good
    refine ⟨m, c, ?_, ?_, ?_⟩
    · intro a b hab he x hx y hy
      have hn := hc a (mem_univ a) b (mem_univ b)
      exact ⟨fun h => hn ⟨hab, x, hx, y, hy, Or.inl h⟩ he,
        fun h => hn ⟨hab, x, hx, y, hy, Or.inr h⟩ he⟩
    · intro he
      rw [hd] at he
      exact absurd he (by decide)
    · intro _
      rw [hd]
      decide
  by_contra fail
  let bad := fun T : Finset G.edgeSet => ¬ ∃ c : G.edgeSet → Fin m, proper T c
  let B := (univ : Finset G.edgeSet).powerset.filter bad
  have hB : (univ : Finset G.edgeSet) ∈ B :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fail⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image B Finset.card ⟨_, hB⟩
  have no := (mem_filter.mp hS).2
  have del : ∀ e ∈ S, ∃ c : G.edgeSet → Fin m, proper (S.erase e) c := by
    intro e he
    by_contra he'
    exact (card_erase_lt_of_mem he).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), he'⟩))
  have dense : ∀ e ∈ S, m ≤ (S.filter (clash e)).card := by
    intro e he
    obtain ⟨c, hc⟩ := del e he
    by_contra! small
    have lt : ((S.filter (clash e)).image c).card < (univ : Finset (Fin m)).card := by
      simpa using lt_of_le_of_lt (card_image_le (f := c)) small
    obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card lt
    apply no
    apply fill hc t
    intro a ha hca eq
    exact ht (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hca⟩,eq⟩)
  have nonempty : S.Nonempty := by
    by_contra h
    apply no
    refine ⟨fun _ => 0, ?_⟩
    intro a ha
    exact (h ⟨a,ha⟩).elim
  apply rigidity V G conn bip hd S nonempty (fun e he => ⟨dense e he, cap V G hd S e⟩) del
  intro e he c hc
  let N := S.filter (clash e)
  let F := fun i => N.filter (fun x => c x = i)
  have hit : ∀ i, 1 ≤ (F i).card := by
    intro i
    apply card_pos.mpr
    by_contra miss
    apply no
    apply fill hc i
    intro x hx h eq
    exact miss ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,eq⟩⟩
  have sumF : ∑ i, (F i).card = N.card :=
    (card_eq_sum_card_fiberwise (s := N) (t := univ) (f := c)
      (fun _ _ => mem_univ _)).symm
  have bound : N.card ≤ 12 := cap V G hd S e
  refine ⟨?_, ?_, ?_⟩
  · have h : ∑ _i : Fin 10, (2 : ℕ) ≤
        ∑ i, ((F i).card + if (F i).card = 1 then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have := hit i
      split <;> omega
    rw [sum_add_distrib, sumF] at h
    simpa [sum_boole] using h
  · intro i
    have h : ∑ j : Fin 10, (1 + if j = i then ((F i).card - 1) else 0) ≤
        ∑ j, (F j).card := by
      apply sum_le_sum
      intro j _
      have := hit j
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl]
        omega
      · rw [if_neg hj, add_zero]
        exact this
    rw [sum_add_distrib, sumF] at h
    simp at h
    change (F i).card ≤ 3
    omega
  · intro i a single j ji
    change F i = {a} at single
    by_contra miss
    let d := fun x => if x = a then j else c x
    have changeOne : proper (S.erase e) d := by
      intro x hx y hy h
      unfold d
      by_cases xa : x = a
      · subst x
        rw [if_pos rfl, if_neg h.1.symm]
        exact fun eq => miss ⟨y,hy,h,eq.symm⟩
      by_cases ya : y = a
      · subst y
        rw [if_neg xa, if_pos rfl]
        exact fun eq => miss ⟨x,hx,rev h,eq⟩
      rw [if_neg xa, if_neg ya]
      exact hc x hx y hy h
    apply no
    apply fill changeOne i
    intro x hx h eq
    unfold d at eq
    split at eq
    · exact ji eq
    · rename_i ne
      have hx' : x ∈ F i := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,eq⟩
      rw [single,mem_singleton] at hx'
      exact ne hx'

end OMA.R_opg_strong_edge_colouring_conjecture_R3_H2_R1
