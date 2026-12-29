import OMAStatements.S_mo_141883
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-- Walks of length `d` ending at `v` that never turn straight back, grown one edge at a time. -/
private def nbWalks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ → Finset (Σ u, G.Walk u v)
  | 0 => {⟨v, .nil⟩}
  | d + 1 => (nbWalks G v d).biUnion fun p =>
      ((G.neighborFinset p.1).erase p.2.snd).attach.image fun x =>
        ⟨x.1, .cons ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase x.2)).symm p.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_141883.main := by
  classical
  intro V _ hne G _ k r hreg hg
  obtain ⟨v⟩ := hne
  have key : ∀ {a b : V} (p q : G.Walk a b), p.IsPath → q.IsPath →
      p.length + q.length ≤ 2 * r → p = q := by
    intro a b p q hp hq hl
    by_contra h
    obtain ⟨_, -, -, c, hc, hc'⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
    have := ENat.natCast_le_natCast.1 (hg.trans (SimpleGraph.egirth_le_length hc))
    omega
  have hP : ∀ d ≤ r, ∀ p ∈ nbWalks G v d, p.2.IsPath ∧ p.2.length = d := by
    intro d
    induction d with
    | zero => simp [nbWalks]
    | succ d ih =>
      intro hd p hp
      simp only [nbWalks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_erase, G.mem_neighborFinset] at hp
      obtain ⟨⟨u, q⟩, hq, x, ⟨hx, hux⟩, rfl⟩ := hp
      obtain ⟨hq1, hq2⟩ := ih (by omega) _ hq
      dsimp at hq1 hq2 hux
      refine ⟨hq1.cons fun (h : x ∈ q.support) => hx ?_, by simp [hq2]⟩
      have := key hux.toWalk (q.takeUntil x h) (.of_adj hux) (hq1.takeUntil h)
        (by have := q.length_takeUntil_le_length h; simp; omega)
      simp [← q.snd_takeUntil hux.ne' h, ← this]
  have hS : ∀ d, (nbWalks G v (d + 1)).card =
      ∑ p ∈ nbWalks G v d, ((G.neighborFinset p.1).erase p.2.snd).card := by
    intro d
    rw [nbWalks, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun p _ => (Finset.card_image_of_injective _ fun x y e =>
        Subtype.ext (congrArg Sigma.fst e)).trans Finset.card_attach
    · rintro ⟨a, p⟩ _ ⟨b, q⟩ _ h
      simp only [Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨⟨x, _⟩, -, rfl⟩ ⟨⟨y, _⟩, -, e⟩
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      cases e
      exact h rfl
  have hc : ∀ d < r, (nbWalks G v (d + 1)).card = k * (k - 1) ^ d := by
    intro d
    induction d with
    | zero =>
      rw [hS]
      simp [nbWalks, ← hreg v]
    | succ d ih =>
      intro hd
      rw [hS, Finset.sum_congr rfl (g := fun _ => k - 1), Finset.sum_const, ih (by omega),
        smul_eq_mul, pow_succ, mul_assoc]
      intro p hp
      have h := (hP _ (by omega) p hp).2
      rw [Finset.card_erase_of_mem, G.card_neighborFinset_eq_degree, hreg p.1]
      simpa using p.2.adj_snd (SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega))
  have hU : ((Finset.range (r + 1)).biUnion (nbWalks G v)).card ≤ Fintype.card V := by
    refine Finset.card_le_card_of_injOn Sigma.fst (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨a, p⟩ hp ⟨b, q⟩ hq (rfl : a = b)
    simp at hp hq
    obtain ⟨d, hd, hp⟩ := hp
    obtain ⟨e, he, hq⟩ := hq
    have h1 := hP d (by omega) _ hp
    have h2 := hP e (by omega) _ hq
    dsimp at h1 h2
    rw [key p q h1.1 h2.1 (by omega)]
  rw [Finset.card_biUnion, Finset.sum_range_succ',
    Finset.sum_congr rfl fun d hd => hc d (Finset.mem_range.1 hd)] at hU
  · simpa [nbWalks, add_comm] using hU
  · intro d hd e he h
    simp at hd he
    exact Finset.disjoint_left.2 fun p hp hq =>
      h ((hP d (by omega) p hp).2.symm.trans (hP e (by omega) p hq).2)
