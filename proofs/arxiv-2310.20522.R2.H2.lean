import OMAReductions.R_arxiv_2310_20522_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @winsid96, #394820.
-- Rectangular traces for arXiv:2310.20522, Conjecture 1.7.

open OMA.S_arxiv_2310_20522
open scoped Classical

/-- Each column that reuses a row vertex costs at most i choices.
The missing factors in the factorial pay for all of them. -/
private lemma repeat_cost (i m t : ℕ) (h : i ≤ m) :
    i ^ t * m.factorial ≤ (m + t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem OMA.solution : OMA.R_arxiv_2310_20522_R2.H2 := by
  intro C hered small
  obtain ⟨c, hc, bound⟩ := small
  obtain ⟨d, hd⟩ := exists_nat_gt c
  have pos : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast hc.trans hd
    exact this
  have growth (m : ℕ) : Fintype.card (C m) ≤ m.factorial * d ^ m := by
    have h : ((C m).ncard : ℝ) ≤ (m.factorial : ℝ) * (d : ℝ) ^ m :=
      (bound m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hd.le m)
        (by positivity))
    rw [Set.fintypeCard_eq_ncard]
    exact_mod_cast h
  refine ⟨2 * d, by omega, fun i j => ?_⟩
  -- Use the same numbering of the union for every trace with new columns s.
  let idx (s : Finset (Fin j)) : (Fin i ⊕ ↥s) ≃ Fin (i + s.card) :=
    Fintype.equivOfCardEq (by simp)
  let col (s : Finset (Fin j)) (r : ↥(sᶜ : Finset (Fin j)) → Fin i) (b : Fin j) :
      Fin i ⊕ ↥s :=
    if h : b ∈ s then Sum.inr ⟨b, h⟩ else Sum.inl (r ⟨b, Finset.mem_compl.mpr h⟩)
  let Code := Σ s : Finset (Fin j), (↥(sᶜ : Finset (Fin j)) → Fin i) × ↥(C (i + s.card))
  let decode : Code → Fin i → Fin j → Bool := fun z a b =>
    decide (z.2.2.val.Adj (idx z.1 (.inl a)) (idx z.1 (col z.1 z.2.1 b)))
  refine (Set.ncard_le_ncard (t := decode '' Set.univ) ?_ (Set.toFinite _)).trans ?_
  · rintro _ ⟨n, G, hG, f, g, rfl⟩
    let s := Finset.univ.filter fun b => g b ∉ Set.range f
    have old (b : ↥(sᶜ : Finset (Fin j))) : ∃ a, f a = g b.val := by
      by_contra hn
      exact (Finset.mem_compl.mp b.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    choose r hr using old
    let join : (Fin i ⊕ ↥s) ↪ Fin n :=
      ⟨Sum.elim f (fun b => g b.val), Sum.elim_injective.mpr
        ⟨f.injective, fun _ _ h => Subtype.ext (g.injective h),
          fun a b h => (Finset.mem_filter.mp b.property).2 ⟨a, h⟩⟩⟩
    let e := (idx s).symm.toEmbedding.trans join
    have row (a) : e (idx s (.inl a)) = f a := by
      change join ((idx s).symm (idx s _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    have column (b) : e (idx s (col s r b)) = g b := by
      change join ((idx s).symm (idx s _)) = _
      rw [Equiv.symm_apply_apply]
      unfold col
      split
      · rfl
      · exact hr _
    refine ⟨⟨s, r, ⟨G.comap e, hered _ _ e G hG⟩⟩, Set.mem_univ _, ?_⟩
    funext a b
    simp only [decode, SimpleGraph.comap_adj, row, column]
  · have total : (Set.univ : Set Code).ncard = Fintype.card Code := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    refine (Set.ncard_image_le (Set.toFinite _)).trans (total.le.trans ?_)
    unfold Code
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _s : Finset (Fin j), (i+j).factorial * d ^ (i+j) := by
        apply Finset.sum_le_sum
        intro s _
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        refine (Nat.mul_le_mul_left _ (growth _)).trans ?_
        rw [← mul_assoc]
        have size := Finset.card_add_card_compl s
        rw [Fintype.card_fin] at size
        apply Nat.mul_le_mul
        · have cost := repeat_cost i (i + s.card) sᶜ.card (by omega)
          rwa [Nat.add_assoc, size] at cost
        · exact pow_le_pow_right₀ pos (by omega)
      _ = 2 ^ j * ((i+j).factorial * d ^ (i+j)) := by
        simp [Fintype.card_finset]
      _ ≤ (i+j).factorial * (2*d) ^ (i+j) := by
        rw [mul_pow, mul_left_comm (i+j).factorial]
        exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) (by omega))
