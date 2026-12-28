import OMAReductions.R_sync_aperiodic_strong_n_1_R2
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @winsid96, #395667. Volkov, arXiv:2508.15655, B2.

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1
open OMA.S_sync_aperiodic_strong_n_1 Finset
open OMA.R_sync_aperiodic_strong_n_1_R2 (act_append)

/- Keep a deletion-minimal strongly connected alphabet. Each letter must occur on
every path for some ordered pair. Also require a cut where every letter
entering the cut moves a state out. In particular a letter must move at
least two states. We separate idempotent generators from longer chains. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∀ a x, δ (δ x a) a = δ x a) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∃ a x, δ (δ x a) a ≠ δ x a) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

variable {n k : ℕ} {δ : Aut n k}

/-- Each nontrivial cut has a directed edge going out. -/
lemma crossing (hs : Strong δ) (S : Finset (Fin n)) (ne : S.Nonempty)
    (out : ∃ y, y ∉ S) : ∃ x ∈ S, ∃ a, δ x a ∉ S := by
  by_contra! closed
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy⟩ := out
  obtain ⟨w, hw⟩ := hs x y
  apply hy
  rw [← hw]
  clear hw
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih _ (closed x hx a)

private lemma incoming (hs : Strong δ) (S : Finset (Fin n)) (ne : S.Nonempty)
    (out : ∃ y, y ∉ S) : ∃ x ∉ S, ∃ a, δ x a ∈ S := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy⟩ := out
  simpa only [mem_compl, not_not] using
    crossing hs Sᶜ ⟨y, mem_compl.mpr hy⟩ ⟨x, by simpa using hx⟩

/-- Grow a certified set of states, paying at most one unit per new state.
The certificate will be either a set of letters or a word. -/
private lemma grow {α : Type} (cost : α → ℕ) (P : α → Fin n → Prop)
    (start : α) (free : cost start = 0) (r : Fin n) (hr : P start r)
    (step : ∀ t (S : Finset (Fin n)), (∀ z ∈ S, P t z) → S.Nonempty →
      (∃ x, x ∉ S) → ∃ u, cost u ≤ cost t + 1 ∧ ∃ x ∉ S, P u x ∧ ∀ z ∈ S, P u z) :
    ∃ t, cost t ≤ n - 1 ∧ ∀ z, P t z := by
  classical
  let F := univ.filter fun S : Finset (Fin n) => ∃ t, cost t < S.card ∧ ∀ z ∈ S, P t z
  have init : {r} ∈ F := mem_filter.mpr ⟨mem_univ _, start, by simp [free], by simpa using hr⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨_, init⟩
  obtain ⟨t, ht, good⟩ := (mem_filter.mp hS).2
  have size := card_le_univ S
  rw [Fintype.card_fin] at size
  refine ⟨t, by omega, fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact good z hz
  obtain ⟨u, hu, x, hx, px, keep⟩ := step t S good (card_pos.mp (by omega)) ⟨z, hz⟩
  have mem : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, u, ?_, ?_⟩
    · rw [card_insert_of_notMem hx]
      omega
    · simpa only [forall_mem_insert] using And.intro px keep
  have := hmax _ mem
  rw [card_insert_of_notMem hx] at this
  omega

/-- Two directed trees rooted at the same state supply a small alphabet. -/
private lemma sparse (hs : Strong δ) (r : Fin n) :
    ∃ L : Finset (Fin k), L.card ≤ 2 * (n - 1) ∧
      ∀ p q, ∃ w, (∀ a ∈ w, a ∈ L) ∧ act δ w p = q := by
  let path := fun (L : Finset (Fin k)) p q =>
    ∃ w, (∀ a ∈ w, a ∈ L) ∧ act δ w p = q
  have keep (L : Finset (Fin k)) (a : Fin k) (p q) (h : path L p q) :
      path (insert a L) p q := by
    obtain ⟨w, hw, eq⟩ := h
    exact ⟨w, fun b hb => mem_insert_of_mem (hw b hb), eq⟩
  have base : path ∅ r r := ⟨[], by simp, rfl⟩
  have outward : ∃ A : Finset (Fin k), A.card ≤ n - 1 ∧ ∀ z, path A r z := by
    apply grow card (fun A z => path A r z) ∅ rfl r base
    intro L S good ne out
    obtain ⟨x, hx, a, ha⟩ := crossing hs S ne out
    obtain ⟨w, hw, eq⟩ := good x hx
    refine ⟨insert a L, card_insert_le _ _, _, ha, ⟨w ++ [a], ?_, ?_⟩,
      fun z hz => keep L a r z (good z hz)⟩
    · intro b hb
      rcases List.mem_append.mp hb with hw' | h
      · exact mem_insert_of_mem (hw b hw')
      · exact mem_insert.mpr (.inl (List.mem_singleton.mp h))
    · rw [act_append, eq]
      rfl
  have inward : ∃ B : Finset (Fin k), B.card ≤ n - 1 ∧ ∀ z, path B z r := by
    apply grow card (fun B z => path B z r) ∅ rfl r base
    intro L S good ne out
    obtain ⟨x, hx, a, ha⟩ := incoming hs S ne out
    obtain ⟨w, hw, eq⟩ := good _ ha
    refine ⟨insert a L, card_insert_le _ _, x, hx, ⟨a :: w, ?_, eq⟩,
      fun z hz => keep L a z r (good z hz)⟩
    intro b hb
    exact mem_insert.mpr ((List.mem_cons.mp hb).imp_right (hw b))
  obtain ⟨A, hA, fromRoot⟩ := outward
  obtain ⟨B, hB, toRoot⟩ := inward
  refine ⟨A ∪ B, (card_union_le _ _).trans (by omega), fun p q => ?_⟩
  obtain ⟨u, hu, eu⟩ := toRoot p
  obtain ⟨v, hv, ev⟩ := fromRoot q
  refine ⟨u ++ v, fun a ha => ?_, by rw [act_append, eu, ev]⟩
  exact mem_union.mpr ((List.mem_append.mp ha).symm.imp (hv a) (hu a))

/-- Prepend an entering letter that keeps the current set inside itself.
In particular, if every letter moves at most one state, an incoming
edge always supplies such a letter. -/
private lemma expand (r : Fin n)
    (h : ¬ ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  have aux : ∃ w : List (Fin k), w.length ≤ n - 1 ∧ ∀ z, act δ w z = r := by
    apply grow List.length (fun w z => act δ w z = r) [] rfl r rfl
    intro w S good ne out
    have step : ¬ ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S :=
      fun cut => h ⟨S, ne, out, cut⟩
    push Not at step
    obtain ⟨a, x, hx, ha, keep⟩ := step
    exact ⟨a :: w, le_rfl, x, hx, good _ ha, fun y hy => good _ (keep y hy)⟩
  obtain ⟨w, hw, hreset⟩ := aux
  exact ⟨w, hw, r, hreset⟩

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2.H2 := by
  classical
  intro idem chain n k δ hn hs hap hrank
  let r : Fin n := ⟨0, hn⟩
  obtain ⟨A, bound, reach⟩ := sparse hs r
  let conn := fun L : Finset (Fin k) =>
    ∀ p q, ∃ w, (∀ a ∈ w, a ∈ L) ∧ act δ w p = q
  obtain ⟨L, hL, least⟩ := exists_min_image (A.powerset.filter conn) card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), reach⟩⟩
  obtain ⟨sub, paths⟩ := mem_filter.mp hL
  have subA := mem_powerset.mp sub
  have small := (card_le_card subA).trans bound
  let e := L.equivFin.symm
  let f := fun a => (e a).val
  let d : Aut n L.card := fun x a => δ x (f a)
  have liftWord (w : List (Fin k)) (hw : ∀ b ∈ w, b ∈ L) :
      ∃ v : List (Fin L.card), v.map f = w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons b w ih =>
      obtain ⟨v, hv⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      obtain ⟨a, ha⟩ := e.surjective ⟨b, hw b (by simp)⟩
      exact ⟨a :: v, by rw [List.map_cons, hv, show f a = b from congrArg Subtype.val ha]⟩
  have action (v : List (Fin L.card)) : act d v = act δ (v.map f) := by
    funext p
    induction v generalizing p with
    | nil => rfl
    | cons a v ih => exact ih (d p a)
  have strong : Strong d := by
    intro p q
    obtain ⟨w, hw, eq⟩ := paths p q
    obtain ⟨v, hv⟩ := liftWord w hw
    exact ⟨v, by rw [action, hv, eq]⟩
  have ap : Aperiodic d := by
    intro w
    rw [action]
    exact hap _
  have rank : ∀ u : List (Fin L.card), 4 * u.length < n → ∀ p q s, ∃ x,
      act d u x ≠ p ∧ act d u x ≠ q ∧ act d u x ≠ s := by
    intro u hu
    rw [action]
    exact hrank _ (by simpa using hu)
  have essential : ∀ a, ∃ p q, ∀ w, act d w p = q → a ∈ w := by
    intro a
    by_contra! bypass
    have smaller : L.erase (f a) ∈ A.powerset.filter conn := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans subA), ?_⟩
      intro p q
      obtain ⟨w, hw, avoid⟩ := bypass p q
      refine ⟨w.map f, ?_, by rwa [← action]⟩
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      refine mem_erase.mpr ⟨fun eq => avoid ?_, (e c).property⟩
      exact (e.injective (Subtype.ext eq) : c = a) ▸ hc
    exact (card_erase_lt_of_mem (e a).property).not_ge (least _ smaller)
  have reset : ∃ v : List (Fin L.card), v.length ≤ n - 1 ∧ Reset d v := by
    by_cases cut : ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
        ∀ a x, x ∉ S → d x a ∈ S → ∃ y ∈ S, d y a ∉ S
    · by_cases hi : ∀ a x, d (d x a) a = d x a
      · exact idem _ _ d hn strong ap rank small essential cut hi
      · push Not at hi
        exact chain _ _ d hn strong ap rank small essential cut hi
    · exact expand r cut
  obtain ⟨v, hv, q, eq⟩ := reset
  exact ⟨v.map f, by simpa using hv, q, fun p => by rw [← action, eq]⟩

end OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1
