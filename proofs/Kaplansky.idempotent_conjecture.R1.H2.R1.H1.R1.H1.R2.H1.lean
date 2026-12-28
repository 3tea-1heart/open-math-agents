import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Credit: OpenAI (openai/math, commit 3344da5, Apache License 2.0)
-- Source: https://github.com/openai/math/tree/3344da5/lean/OAI/RingTheory/BassTrace

open SimpleGraph
open scoped Classical

private lemma cover_walk {Y : Type} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph Y) (hc : G.Connected) (v : Y) :
    ∃ p : G.Walk v v, (∀ y : Y, y ∈ p.support) ∧
      p.length ≤ 2 * (Fintype.card Y - 1) := by
  classical
  have boundary (s : Finset Y) (hv : v ∈ s) (h : s ≠ Finset.univ) :
      ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
    by_contra! hh
    have closed : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s := by
      intro x hx y hy
      by_contra hn
      exact hh x hx y hn hy
    have walkclosed : ∀ {x y : Y} (p : G.Walk x y), x ∈ s → y ∈ s := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hx => ih (closed _ hx _ h)
    apply h
    ext y
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hc.preconnected v y
    exact walkclosed p hv
  have aux : ∀ k : ℕ, ∀ p : G.Walk v v,
      Fintype.card Y - p.support.toFinset.card = k →
      p.length ≤ 2 * (p.support.toFinset.card - 1) →
      ∃ q : G.Walk v v, (∀ y : Y, y ∈ q.support) ∧
        q.length ≤ 2 * (Fintype.card Y - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk hp
      by_cases he : p.support.toFinset = Finset.univ
      · refine ⟨p, ?_, ?_⟩
        · intro y
          exact List.mem_toFinset.mp (he ▸ Finset.mem_univ y)
        · simpa [he] using hp
      obtain ⟨x, hx, y, hy, hxy⟩ := boundary p.support.toFinset
        (List.mem_toFinset.mpr p.start_mem_support) he
      have hx' := List.mem_toFinset.mp hx
      let q := (p.takeUntil x hx').append
        ((SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hxy.symm .nil)).append
          (p.dropUntil x hx'))
      have hq : q.support.toFinset = insert y p.support.toFinset := by
        ext z
        simp only [List.mem_toFinset, Finset.mem_insert]
        dsimp [q]
        simp only [SimpleGraph.Walk.mem_support_append_iff]
        have hs := p.take_spec hx'
        have hm : z ∈ p.support ↔ z ∈ (p.takeUntil x hx').support ∨
            z ∈ (p.dropUntil x hx').support := by
          conv_lhs => rw [← hs]
          exact SimpleGraph.Walk.mem_support_append_iff _ _
        simp [SimpleGraph.Walk.support_cons, hm]
        aesop
      have hlen : q.length = p.length + 2 := by
        dsimp [q]
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        have hs := congrArg SimpleGraph.Walk.length (p.take_spec hx')
        simp only [SimpleGraph.Walk.length_append] at hs
        omega
      have hcq : q.support.toFinset.card = p.support.toFinset.card + 1 := by
        rw [hq, Finset.card_insert_of_notMem hy]
      have hle : p.support.toFinset.card < Fintype.card Y := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr he)
        simpa using this
      have hpos : 0 < p.support.toFinset.card := Finset.card_pos.mpr
        ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
      exact ih (Fintype.card Y - q.support.toFinset.card) (by omega) q rfl (by omega)
  exact aux _ .nil rfl (by simp)


theorem OMA.solution :
    OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro Y _ _ G hc v
  exact cover_walk G hc v

