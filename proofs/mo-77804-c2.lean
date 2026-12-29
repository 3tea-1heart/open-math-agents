import OMAStatements.S_mo_77804_c2

namespace OMA.P_mo_77804_c2
open OMA.S_mo_77804_c2

lemma two_card {N : ℕ} (E : Finset (Fin N × Fin N)) : ∑ v, degree E v = 2 * E.card := by
  unfold degree
  rw [Finset.sum_add_distrib,
    ← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp),
    ← Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (by simp)]
  ring

lemma deg_le {N : ℕ} (E : Finset (Fin N × Fin N)) (h : IsAcyclic E) (v : Fin N) :
    degree E v ≤ N - 1 := by
  classical
  unfold degree
  have h1 : (E.filter (fun e => e.1 = v)).card
      = ((E.filter (fun e => e.1 = v)).image Prod.snd).card := by
    rw [Finset.card_image_of_injOn]
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hbd
    simp at ha hc hbd ⊢
    exact ⟨ha.2.trans hc.2.symm, hbd⟩
  have h2 : (E.filter (fun e => e.2 = v)).card
      = ((E.filter (fun e => e.2 = v)).image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hbd
    simp at ha hc hbd ⊢
    exact ⟨hbd, ha.2.trans hc.2.symm⟩
  rw [h1, h2, ← Finset.card_union_of_disjoint]
  · calc _ ≤ (Finset.univ.erase v).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rintro rfl
          simp at hw
          exact h w (Relation.TransGen.single hw)
      _ = N - 1 := by simp
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp at hw hw'
    exact h v ((Relation.TransGen.single hw).tail hw')

/-- The circulant-type relation, on pairs `a < b`. -/
def R (N r e a b : ℕ) : Prop :=
  a < b ∧ (b - a ≤ r ∨ N - r ≤ b - a ∨ (e = 1 ∧ b - a = N / 2 ∧ a < N / 2))

instance (N r e a b : ℕ) : Decidable (R N r e a b) := by unfold R; infer_instance

def G (N r e : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => R N r e p.1 p.2)

lemma mem_G {N r e : ℕ} {p : Fin N × Fin N} : p ∈ G N r e ↔ R N r e p.1 p.2 := by
  unfold G
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

lemma G_acyclic (N r e : ℕ) : IsAcyclic (G N r e) := by
  have key : ∀ a b : Fin N, Relation.TransGen (fun a b => (a, b) ∈ G N r e) a b → a < b := by
    intro a b h
    induction h with
    | single h => simp [mem_G, R] at h; exact h.1
    | tail _ h ih => simp [mem_G, R] at h; exact ih.trans h.1
  intro v h
  exact lt_irrefl _ (key v v h)

lemma G_deg (N r e : ℕ) (he : e ≤ 1) (h : 2 * r + e < N) (v : Fin N) :
    degree (G N r e) v ≤ 2 * r + e := by
  classical
  have hv := v.2
  set T : Finset ℕ := (Finset.Icc 1 r ∪ Finset.Icc (N - r) (N - 1)) ∪
    (if e = 1 then {if v.1 < N / 2 then N / 2 else N - N / 2} else ∅) with hT
  have hTc : T.card ≤ 2 * r + e := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    split_ifs with h1 <;> simp <;> omega
  refine le_trans ?_ hTc
  unfold degree
  have h1 : (((G N r e).filter (fun e => e.1 = v)).image (fun p => p.2.1 - v.1)).card
      = ((G N r e).filter (fun e => e.1 = v)).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hbd
    simp [mem_G, R] at ha hc hbd ⊢
    obtain ⟨ha, rfl⟩ := ha
    obtain ⟨hc, rfl⟩ := hc
    refine ⟨rfl, Fin.ext ?_⟩
    have := ha.1
    have := hc.1
    omega
  have h2 : (((G N r e).filter (fun e => e.2 = v)).image (fun p => N - (v.1 - p.1.1))).card
      = ((G N r e).filter (fun e => e.2 = v)).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hbd
    simp [mem_G, R] at ha hc hbd ⊢
    obtain ⟨ha, rfl⟩ := ha
    obtain ⟨hc, rfl⟩ := hc
    refine ⟨Fin.ext ?_, rfl⟩
    have := ha.1
    have := hc.1
    omega
  rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, mem_G, R,
      Prod.exists] at hx
    simp only [hT, Finset.mem_union, Finset.mem_Icc]
    rcases hx with ⟨a, b, ⟨hR, rfl⟩, rfl⟩ | ⟨a, b, ⟨hR, rfl⟩, rfl⟩
    · have := b.2
      rcases hR with ⟨h0, h | h | ⟨h3, h4, h5⟩⟩
      · left; left; omega
      · left; right; omega
      · right; simp [h3, h5, h4]
    · rcases hR with ⟨h0, h | h | ⟨h3, h4, h5⟩⟩
      · left; right; omega
      · left; left; omega
      · right
        have : ¬ b.1 < N / 2 := by omega
        simp [h3, this, h4]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_filter, mem_G, R,
      Prod.exists] at hx hx'
    obtain ⟨a, b, ⟨hR, rfl⟩, rfl⟩ := hx
    obtain ⟨c, d, ⟨hR', rfl⟩, hh⟩ := hx'
    have := b.2
    have := hR.1
    have := hR'.1
    omega

lemma G_card (N r e : ℕ) (he : e ≤ 1) (h : 2 * r + e < N) :
    N * r + e * (N / 2) ≤ (G N r e).card := by
  classical
  have hN : 0 < N := by omega
  let f : ℕ × ℕ → Fin N × Fin N := fun p =>
    if p.1 + p.2 < N then (⟨p.1 % N, Nat.mod_lt _ hN⟩, ⟨(p.1 + p.2) % N, Nat.mod_lt _ hN⟩)
    else (⟨(p.1 + p.2 - N) % N, Nat.mod_lt _ hN⟩, ⟨p.1 % N, Nat.mod_lt _ hN⟩)
  let D : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.Icc 1 r) ∪
    (Finset.range (e * (N / 2)) ×ˢ {N / 2})
  have hD : D.card = N * r + e * (N / 2) := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp at h1 h2
      have : e = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | h
        · simp at h2
        · exact h
      omega
  have hmem : ∀ p ∈ D, p.1 < N ∧ 1 ≤ p.2 ∧
      (p.2 ≤ r ∨ (e = 1 ∧ p.1 < N / 2 ∧ p.2 = N / 2 ∧ r < N / 2)) := by
    rintro ⟨a, b⟩ hp
    simp only [D, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · exact ⟨hp.1, hp.2.1, Or.inl hp.2.2⟩
    · have : e = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | h
        · simp at hp
        · exact h
      subst this
      dsimp only
      omega
  rw [← hD]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    rw [Finset.mem_coe, mem_G]
    simp only [f, R]
    split_ifs with hc
    · simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc]
      omega
    · have h4 : p.1 + p.2 - N < N := by omega
      simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h4]
      omega
  · intro p hp q hq hpq
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨g1, g2, g3⟩ := hmem q hq
    simp only [f] at hpq
    split_ifs at hpq with hc hd hd <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt g1,
        Nat.mod_eq_of_lt hd] at hpq
      ext <;> omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt g1,
        Nat.mod_eq_of_lt (by omega)] at hpq
      ext <;> omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt g1,
        Nat.mod_eq_of_lt (by omega)] at hpq
      ext <;> omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt g1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hpq
      ext <;> omega

lemma card_le {N d : ℕ} (E : Finset (Fin N × Fin N)) (h : ∀ v, degree E v ≤ d) :
    E.card ≤ N * d / 2 := by
  have h1 := two_card E
  have h2 : ∑ v, degree E v ≤ N * d := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (degree E) d (fun v _ => h v)
  omega

lemma exists_graph (N d : ℕ) (h : d < N) : ∃ E : Finset (Fin N × Fin N),
    IsAcyclic E ∧ (∀ v, degree E v ≤ d) ∧ E.card = N * d / 2 := by
  have hd : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
  have hdeg : ∀ v, degree (G N (d / 2) (d % 2)) v ≤ d := fun v =>
    (G_deg N (d / 2) (d % 2) (by omega) (by omega) v).trans hd.le
  refine ⟨G N (d / 2) (d % 2), G_acyclic _ _ _, hdeg, le_antisymm (card_le _ hdeg) ?_⟩
  refine le_trans ?_ (G_card N (d / 2) (d % 2) (by omega) (by omega))
  have e1 : N * d = 2 * (N * (d / 2)) + N * (d % 2) := by
    conv_lhs => rw [← hd]
    ring
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h0 <;> rw [h0] at e1 ⊢ <;> omega

end OMA.P_mo_77804_c2

open OMA.S_mo_77804_c2 OMA.P_mo_77804_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_77804_c2.main := by
  intro N k hk
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨∅, fun v => v.elim0, fun v => v.elim0, by simp⟩
    · obtain ⟨E, h1, h2, h3⟩ := exists_graph N (min (N - 1) (k - 1)) (by omega)
      refine ⟨E, h1, fun v => ?_, ?_⟩
      · have := h2 v
        omega
      · rw [h3]
        rcases le_total (N - 1) (k - 1) with h | h
        · rw [min_eq_left h, min_eq_left]
          exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
        · rw [min_eq_right h, min_eq_right]
          exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  · rintro m ⟨E, h1, h2, rfl⟩
    exact le_min (card_le E (deg_le E h1))
      (card_le E (fun v => by have := h2 v; omega))
