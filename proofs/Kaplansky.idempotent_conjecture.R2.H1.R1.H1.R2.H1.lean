import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H1_R1_H1_R2
import Mathlib

/-!
-- Source: https://github.com/openai/math/blob/3344da5/lean/OAI/RingTheory/BassTrace/GraphCounting.lean
-- Credit: OpenAI (openai/math, commit 3344da5, Apache License 2.0)
-/

section
open SimpleGraph

private lemma extend_tour {Y : Type*} {Γ : SimpleGraph Y} [DecidableEq Y] {v a b : Y}
    (p : Γ.Walk v v) (hadj : Γ.Adj a b) (ha : a ∈ p.support) :
    ∃ q : Γ.Walk v v, (∀ y, y ∈ q.support ↔ y ∈ p.support ∨ y = b) ∧ q.length = p.length + 2 := by
  let p₁ := p.takeUntil a ha
  let p₂ := p.dropUntil a ha
  let q : Γ.Walk v v := p₁.append ((Walk.cons hadj (Walk.cons hadj.symm Walk.nil)).append p₂)
  refine ⟨q, ?_, ?_⟩
  · intro y
    have hq_mem' : y ∈ q.support ↔ y ∈ p₁.support ∨ (y = a ∨ y = b ∨ y ∈ p₂.support) := by
      simp only [q, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · rcases h with (rfl | rfl | rfl) | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | rfl | rfl | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr h)
    have ha_p1 : a ∈ p₁.support := Walk.end_mem_support p₁
    have hp_mem : y ∈ p.support ↔ y ∈ p₁.support ∨ y ∈ p₂.support := by
      have heq : p₁.append p₂ = p := Walk.take_spec p ha
      rw [← heq]
      exact Walk.mem_support_append_iff p₁ p₂
    rw [hq_mem', hp_mem]
    constructor
    · rintro (h | rfl | rfl | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inl ha_p1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl rfl))
  · have hlen : p₁.length + p₂.length = p.length := by
      rw [← Walk.length_append, Walk.take_spec p ha]
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega

private lemma exists_boundary_edge {Y : Type*} {Γ : SimpleGraph Y} {s : Set Y}
    {u w : Y} (r : Γ.Walk u w) (hu : u ∈ s) (hw : w ∉ s) :
    ∃ a b : Y, a ∈ s ∧ b ∉ s ∧ Γ.Adj a b := by
  induction r with
  | nil => exact absurd hu hw
  | @cons x y z hxy r' ih =>
    classical
    by_cases hy : y ∈ s
    · exact ih hy hw
    · exact ⟨x, y, hu, hy, hxy⟩

private lemma exists_tour_of_card {Y : Type*} {Γ : SimpleGraph Y} [Fintype Y] [DecidableEq Y]
    (hΓ : Γ.Connected) (v : Y) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card Y →
      ∃ p : Γ.Walk v v, p.support.toFinset.card = k ∧ p.length = 2 * (k - 1) := by
  intro k hk hle
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨Walk.nil, by simp, by simp⟩
    · obtain ⟨p, hpcard, hplen⟩ := ih (by omega) (by omega)
      have hne : p.support.toFinset ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        simp only [Finset.card_univ] at this
        omega
      obtain ⟨w, _, hw⟩ : ∃ w ∈ (Finset.univ : Finset Y), w ∉ p.support.toFinset := by
        by_contra! hall
        exact hne (Finset.eq_univ_of_forall fun x => hall x (Finset.mem_univ x))
      have hwn : w ∉ p.support := by simpa using hw
      obtain ⟨q⟩ := hΓ v w
      obtain ⟨a, b, ha, hb, hadj⟩ := exists_boundary_edge (s := {y | y ∈ p.support}) q (Walk.start_mem_support p) hwn
      obtain ⟨p', hp'mem, hp'len⟩ := extend_tour p hadj ha
      have hset : p'.support.toFinset = insert b p.support.toFinset := by
        ext y; simp [hp'mem, or_comm]
      have hbn : b ∉ p.support.toFinset := by simpa using hb
      refine ⟨p', ?_, ?_⟩
      · rw [hset, Finset.card_insert_of_notMem hbn, hpcard]
      · omega

end

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R2_H1_R1_H1_R2.H1 := by
  intro Y _ _ Γ hΓ v
  have hpos : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨p, hcard, hlen⟩ := exists_tour_of_card hΓ v (Fintype.card Y) hpos le_rfl
  have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  refine ⟨p, fun y => ?_, by omega⟩
  exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ y)
