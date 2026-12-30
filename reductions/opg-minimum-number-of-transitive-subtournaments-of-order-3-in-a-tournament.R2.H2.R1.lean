import OMAReductions.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2

-- Reduction opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament.R2.H2.R1 of step opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament.R2.H2
-- Credit: @qixingyiguan

namespace OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2_H2_R1
open Finset OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
open scoped Classical

private lemma account {V : Type} [Fintype V] [DecidableEq V]
    (P : Finset (Finset V)) (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1)
    (S : Finset V) :
    let free := fun x y : V => x ≠ y ∧ ∀ w ∈ P, x ∈ w → y ∉ w
    (∑ x ∈ S, (S.filter (free x)).card) + S.card +
      (∑ w ∈ P, (S ∩ w).card * ((S ∩ w).card - 1)) = S.card * S.card := by
  intro free
  let hit := fun (w : Finset V) (x y : V) => if x ≠ y ∧ x ∈ w ∧ y ∈ w then (1 : ℕ) else 0
  have point (x y : V) :
      (if free x y then 1 else 0) + (if x = y then 1 else 0) +
        (∑ w ∈ P, hit w x y) = 1 := by
    by_cases eq : x = y
    · subst y; simp [hit, free]
    by_cases h : free x y
    · have zero (w) (hw : w ∈ P) : hit w x y = 0 :=
        if_neg (fun he => h.2 w hw he.2.1 he.2.2)
      simp only [sum_eq_zero zero, if_pos h, if_neg eq, add_zero]
    · obtain ⟨w,hw,hx,hy⟩ : ∃ w ∈ P, x ∈ w ∧ y ∈ w := by
        by_contra! no
        exact h ⟨eq,fun u hu xu yu => no u hu xu yu⟩
      rw [sum_eq_single_of_mem w hw, if_neg h, if_neg eq]
      · simp [hit,eq,hx,hy]
      · intro u hu ne
        exact if_neg fun he => eq (card_le_one_iff.mp (sep u hu w hw ne)
          (mem_inter.mpr ⟨he.2.1,hx⟩) (mem_inter.mpr ⟨he.2.2,hy⟩))
  have row (x : V) (hx : x ∈ S) :
      (S.filter (free x)).card + 1 + (∑ w ∈ P, ∑ y ∈ S, hit w x y) = S.card := by
    have e := sum_congr rfl (fun y (_ : y ∈ S) => point x y)
    rw [sum_add_distrib, sum_add_distrib, sum_comm (s := S) (t := P)] at e
    rw [← card_filter] at e
    simpa [hx] using e
  have block (w : Finset V) : (∑ x ∈ S, ∑ y ∈ S, hit w x y) =
      (S ∩ w).card * ((S ∩ w).card - 1) := by
    have line (x) (hx : x ∈ S) : (∑ y ∈ S, hit w x y) =
        if x ∈ w then (S ∩ w).card - 1 else 0 := by
      by_cases h : x ∈ w
      · rw [if_pos h, ← card_erase_of_mem (mem_inter.mpr ⟨hx,h⟩)]
        have eq : (S ∩ w).erase x = S.filter (fun y => x ≠ y ∧ x ∈ w ∧ y ∈ w) := by
          ext y; simp [h, ne_comm, and_left_comm]
        rw [eq,card_filter]
      · simp [hit,h]
    rw [sum_congr rfl line, sum_ite_mem, sum_const_nat (m := (S ∩ w).card - 1) (by intros; rfl)]
  have e := sum_congr rfl row
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := S) (t := P), sum_congr rfl
    (fun w (_ : w ∈ P) => block w)] at e
  simpa using e

/-- At the boundary of a clean block, compare vertices with two free
neighbours to vertices with none. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    ∀ t ∈ P, (¬ ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u) →
    ∀ B : Finset V, B.card = 4 → (∀ u, F t u → u ⊆ B) →
    (∀ w ∈ P.erase t, (B ∩ w).card ≤ 1) →
    let free := fun x y : V => x ≠ y ∧ ∀ w ∈ P, x ∈ w → y ∉ w
    let r := fun x => (B.filter (free x)).card
    (∀ x ∈ Bᶜ, r x ≤ 2) →
    let A := (Bᶜ.filter fun x => r x = 2).card
    let Z := (Bᶜ.filter fun x => r x = 0).card
    A ≤ Z + 1

/-- Bound the directed incidences of uncovered pairs entirely outside the block. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V), IsTournament G →
    let T := fun U : Finset V =>
      ∃ t : V × V × V, IsTT3 G t ∧ ({t.1, t.2.1, t.2.2} : Finset V) = U
    let Pack := fun P : Finset (Finset V) => (∀ u ∈ P, T u) ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1
    ∀ P : Finset (Finset V), Pack P → (∀ Q, Pack Q → Q.card ≤ P.card) →
    let F := fun t u : Finset V => T u ∧ ∀ w ∈ P.erase t, (u ∩ w).card ≤ 1
    ∀ t ∈ P, (¬ ∃ e : Finset V, e.card = 2 ∧ ∀ u, F t u → e ⊆ u) →
    ∀ B : Finset V, B.card = 4 → (∀ u, F t u → u ⊆ B) →
    (∀ w ∈ P.erase t, (B ∩ w).card ≤ 1) →
    let free := fun x y : V => x ≠ y ∧ ∀ w ∈ P, x ∈ w → y ∉ w
    let r := fun x => (B.filter (free x)).card
    (∀ x ∈ Bᶜ, r x ≤ 2) →
    let A := (Bᶜ.filter fun x => r x = 2).card
    let Z := (Bᶜ.filter fun x => r x = 0).card
    A ≤ Z + 1 → (∑ x ∈ Bᶜ, (Bᶜ.filter (free x)).card) ≤ 2 * (Z + 1 - A)

theorem main : H1 → H2 → OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2.H2 := by
  intro boundary exterior V _ _ G hg T Pack P hp opt F Star bad clean
  obtain ⟨t,ht,nt⟩ := bad
  obtain ⟨B,hb,sub,avoid,orient⟩ := clean t ht nt
  have tin := sub t ⟨hp.1 t ht, fun w hw =>
    hp.2 t ht w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm⟩
  have size (w) (hw : w ∈ P) : w.card = 3 := by
    obtain ⟨⟨a,b,c⟩, ⟨h,k,l⟩, rfl⟩ := hp.1 w hw
    exact card_eq_three.mpr ⟨a,b,c, fun e => hg.1 b (e ▸ (h : G.Adj a b)),
      fun e => hg.1 c (e ▸ (l : G.Adj a c)), fun e => hg.1 c (e ▸ (k : G.Adj b c)), rfl⟩
  let free := fun x y : V => x ≠ y ∧ ∀ w ∈ P, x ∈ w → y ∉ w
  let r := fun x => (B.filter (free x)).card
  have cap (x) (hx : x ∈ Bᶜ) : r x ≤ 2 := by
    let D := B.filter (free x)
    have opp (a) (ha : a ∈ D) (b) (h : b ∈ D) (ne : a ≠ b) :
        ¬ (G.Adj x a ↔ G.Adj x b) := by
      obtain ⟨ba,xa,fa⟩ := mem_filter.mp ha
      obtain ⟨bb,xb,fb⟩ := mem_filter.mp h
      intro same
      rcases orient x (mem_compl.mp hx) a ba b bb ne (fun w hw xw =>
        ⟨fa w (mem_of_mem_erase hw) xw,fb w (mem_of_mem_erase hw) xw⟩) with
        ⟨u,_,v⟩|⟨u,_,v⟩
      · exact (hg.2 x b xb).mp (same.mp u) v
      · exact (hg.2 x a xa).mp (same.mpr u) v
    have out : (D.filter (G.Adj x)).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro a b ha h
      exact Classical.byContradiction fun ne => opp a (mem_filter.mp ha).1 b (mem_filter.mp h).1 ne
        (iff_of_true (mem_filter.mp ha).2 (mem_filter.mp h).2)
    have inn : (D.filter fun y => ¬ G.Adj x y).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro a b ha h
      exact Classical.byContradiction fun ne => opp a (mem_filter.mp ha).1 b (mem_filter.mp h).1 ne
        (iff_of_false (mem_filter.mp ha).2 (mem_filter.mp h).2)
    have e := card_filter_add_card_filter_not (s := D) (G.Adj x)
    change D.card ≤ 2
    omega
  have pay := boundary V G hg P hp opt t ht nt B hb sub avoid cap
  have ext := exterior V G hg P hp opt t ht nt B hb sub avoid cap pay
  have inside := account P hp.2 B
  rw [sum_eq_single_of_mem t ht, inter_eq_right.mpr tin, size t ht, hb] at inside
  swap
  ·
    intro w hw ne
    rw [show (B ∩ w).card - 1 = 0 from Nat.sub_eq_zero_of_le (avoid w (mem_erase.mpr ⟨ne,hw⟩)),
      mul_zero]
  have all := account P hp.2 univ
  rw [sum_const_nat (m := 6) (by
    intro w hw
    rw [univ_inter, size w hw]), card_univ] at all
  let cnt := fun (S T : Finset V) => ∑ x ∈ S, (T.filter (free x)).card
  have sym (x y) : free x y ↔ free y x :=
    ⟨fun h => ⟨h.1.symm,fun w hw hy hx => h.2 w hw hx hy⟩,
      fun h => ⟨h.1.symm,fun w hw hx hy => h.2 w hw hy hx⟩⟩
  have cross : cnt B Bᶜ = cnt Bᶜ B := by
    unfold cnt
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (sym y x) rfl rfl
  have split (S : Finset V) : cnt S univ = cnt S B + cnt S Bᶜ := by
    unfold cnt
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [card_filter]
    exact (sum_add_sum_compl B _).symm
  have whole : cnt univ univ = cnt B univ + cnt Bᶜ univ :=
    (sum_add_sum_compl B _).symm
  rw [split B,split Bᶜ,cross] at whole
  have tally : cnt Bᶜ B + (Bᶜ.filter fun x => r x = 0).card =
      Bᶜ.card + (Bᶜ.filter fun x => r x = 2).card := by
    have step (x) (hx : x ∈ Bᶜ) :
        r x + (if r x = 0 then 1 else 0) = 1 + (if r x = 2 then 1 else 0) := by
      have := cap x hx
      split_ifs <;> omega
    have e := sum_congr rfl step
    rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole] at e
    simpa [cnt,r] using e
  change cnt B B + 4 + 3 * (3 - 1) = 4 * 4 at inside
  change cnt univ univ + _ + _ = _ at all
  change (Bᶜ.filter fun x => r x = 2).card ≤ (Bᶜ.filter fun x => r x = 0).card + 1 at pay
  change cnt Bᶜ Bᶜ ≤ 2 * ((Bᶜ.filter fun x => r x = 0).card + 1 -
    (Bᶜ.filter fun x => r x = 2).card) at ext
  have n := card_add_card_compl B
  omega

end OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R2_H2_R1
