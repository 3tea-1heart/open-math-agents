import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

/-!
# A second Hamiltonian cycle: Thomason's lollipop theorem

The remaining case `R1.H2` of the conjecture (no two universal vertices) is split further by
Thomason's lollipop theorem, proved here in full.

**Theorem (Thomason).** Let `H` be a Hamiltonian cycle of `G` and `v w` an edge of `H`. If every
vertex other than `v` and `w` has odd degree, then `G` has a Hamiltonian cycle other than `H`
that also uses the edge `v w`.

The proof: Hamiltonian paths starting with the edge `v w` are the vertices of an auxiliary
graph. Its edges are the Pósa rotations at the far end. A path ending at `u` has degree
`deg u - 1 - [u ~ v]` there. When every vertex other than `v, w` has odd degree, the odd-degree
paths are exactly those that close into a Hamiltonian cycle. By the handshake lemma there is an
even number of them, so besides the path of `H` there is another one.

Consequently the leaf only needs graphs where every edge `a b` of the given Hamiltonian cycle
avoids some vertex of even degree. This is split by whether `G` is `4`-regular:
* `H1`: `4`-regular graphs, where every degree is even (Sheehan's setting).
* `H2`: all other graphs, with an even-degree vertex off every edge of the given cycle.
-/

namespace OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R2

open SimpleGraph

/-- The `4`-regular case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (¬ ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    (∀ x : V, (G.neighborSet x).ncard = 4) →
    ∀ H : SimpleGraph V, H ≤ G →
      Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      ∃ K : SimpleGraph V, K ≤ G ∧
        Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

/-- The graph is not `4`-regular, and every edge `a b` of the Hamiltonian cycle `H` misses some
vertex of even degree (otherwise Thomason's theorem applies). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (¬ ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    (¬ ∀ x : V, (G.neighborSet x).ncard = 4) →
    ∀ H : SimpleGraph V, H ≤ G →
      Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      (∀ a b : V, H.Adj a b → ∃ x : V, x ≠ a ∧ x ≠ b ∧ Even (G.neighborSet x).ncard) →
      ∃ K : SimpleGraph V, K ≤ G ∧
        Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

section Basic


variable {V : Type} (G : SimpleGraph V) (m : ℕ)

private def flip (i : ℕ) (j : Fin (m + 3)) : Fin (m + 3) :=
  if h : j.val ≤ i then j else ⟨m + 3 + i - j.val, by have := j.isLt; omega⟩

private theorem flip_val (i : ℕ) (j : Fin (m + 3)) :
    (flip m i j).val = if j.val ≤ i then j.val else m + 3 + i - j.val := by
  unfold flip; split_ifs <;> rfl

private theorem flip_invol (i : ℕ) : Function.Involutive (flip m i) := by
  intro j
  apply Fin.ext
  have := j.isLt
  rw [flip_val, flip_val]
  split_ifs <;> omega

private def rot (i : ℕ) (p : Fin (m + 3) ≃ V) : Fin (m + 3) ≃ V :=
  (Function.Involutive.toPerm _ (flip_invol m i)).trans p

private theorem rot_apply (i : ℕ) (p : Fin (m + 3) ≃ V) (j : Fin (m + 3)) :
    rot m i p j = p (flip m i j) := rfl

private theorem rot_rot (i : ℕ) (p : Fin (m + 3) ≃ V) : rot m i (rot m i p) = p := by
  ext j; simp only [rot_apply, flip_invol m i j]

/-- Consecutive positions are adjacent. -/
private def IsHP (p : Fin (m + 3) ≃ V) : Prop :=
  ∀ j : Fin (m + 3), ∀ h : j.val + 1 < m + 3, G.Adj (p j) (p ⟨j.val + 1, h⟩)

private theorem IsHP.adj {p : Fin (m + 3) ≃ V} (hp : IsHP G m p) (a b : Fin (m + 3))
    (hab : a.val + 1 = b.val) : G.Adj (p a) (p b) := by
  have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hb]; exact hp a (by omega)

private theorem rot_path {p : Fin (m + 3) ≃ V} (hp : IsHP G m p) (i : Fin (m + 3))
    (hi : i.val + 3 ≤ m + 3) (hadj : G.Adj (p i) (p (Fin.last (m + 2)))) :
    IsHP G m (rot m i.val p) := by
  intro j h
  simp only [rot_apply]
  have hx := flip_val m i.val j
  have hy := flip_val m i.val ⟨j.val + 1, h⟩
  simp only at hy
  by_cases h1 : j.val + 1 ≤ i.val
  · exact hp.adj G m _ _ (by rw [hx, hy]; split_ifs <;> omega)
  · by_cases h2 : j.val = i.val
    · have e1 : flip m i.val j = i := Fin.ext (by rw [hx]; split_ifs <;> omega)
      have e2 : flip m i.val ⟨j.val + 1, h⟩ = Fin.last (m + 2) :=
        Fin.ext (by rw [hy]; simp only [Fin.val_last]; split_ifs; omega)
      rw [e1, e2]; exact hadj
    · exact (hp.adj G m _ _ (by rw [hx, hy]; split_ifs <;> omega)).symm

private theorem rot_ne {p : Fin (m + 3) ≃ V} (i : Fin (m + 3)) (hi : i.val + 3 ≤ m + 3) :
    rot m i.val p ≠ p := by
  intro h
  have := congrArg (fun q : Fin (m + 3) ≃ V => q ⟨i.val + 1, by omega⟩) h
  simp only [rot_apply] at this
  have h2 := p.injective this
  have := congrArg Fin.val h2
  rw [flip_val] at this
  simp only at this
  split_ifs at this <;> omega

private theorem rot_eval_succ (p : Fin (m + 3) ≃ V) (i : Fin (m + 3)) (hi : i.val + 3 ≤ m + 3) :
    rot m i.val p ⟨i.val + 1, by omega⟩ = p (Fin.last (m + 2)) := by
  rw [rot_apply]; congr 1; apply Fin.ext; rw [flip_val]; simp only [Fin.val_last]
  split_ifs <;> omega

private theorem rot_inj (p : Fin (m + 3) ≃ V) (i i' : Fin (m + 3)) (hi : i.val + 3 ≤ m + 3)
    (hi' : i'.val + 3 ≤ m + 3) (h : rot m i.val p = rot m i'.val p) : i = i' := by
  by_contra hne
  have hne' : i.val ≠ i'.val := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · have e1 := rot_eval_succ m p i hi
    rw [h, rot_apply] at e1
    have := congrArg Fin.val (p.injective e1)
    rw [flip_val] at this; simp only [Fin.val_last] at this
    split_ifs at this <;> omega
  · have e1 := rot_eval_succ m p i' hi'
    rw [← h, rot_apply] at e1
    have := congrArg Fin.val (p.injective e1)
    rw [flip_val] at this; simp only [Fin.val_last] at this
    split_ifs at this <;> omega

/-- Hamiltonian paths with prescribed first edge `v w`. -/
private abbrev HP (v w : V) := {p : Fin (m + 3) ≃ V // p 0 = v ∧ p 1 = w ∧ IsHP G m p}

private def Rel (v w : V) (p q : HP G m v w) : Prop :=
  ∃ i : Fin (m + 3), 1 ≤ i.val ∧ i.val + 3 ≤ m + 3 ∧
    G.Adj (p.1 i) (p.1 (Fin.last (m + 2))) ∧ q.1 = rot m i.val p.1

private theorem rel_symm (v w : V) (p q : HP G m v w) (h : Rel G m v w q p) : Rel G m v w p q := by
  obtain ⟨i, h1, h3, _, he⟩ := h
  refine ⟨i, h1, h3, ?_, ?_⟩
  · rw [he, rot_apply, rot_apply]
    have e1 : flip m i.val i = i := Fin.ext (by rw [flip_val]; split_ifs <;> omega)
    have e2 : flip m i.val (Fin.last (m + 2)) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by rw [flip_val]; simp only [Fin.val_last]; split_ifs <;> omega)
    rw [e1, e2]
    exact q.2.2.2 i (by omega)
  · rw [he, rot_rot]

/-- The lollipop graph on Hamiltonian paths. -/
private def Lol (v w : V) : SimpleGraph (HP G m v w) := SimpleGraph.fromRel (Rel G m v w)

private theorem lol_adj (v w : V) (p q : HP G m v w) : (Lol G m v w).Adj p q ↔ Rel G m v w p q := by
  unfold Lol
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact rel_symm G m v w p q h
  · intro h
    refine ⟨?_, Or.inl h⟩
    obtain ⟨i, _, h3, _, he⟩ := h
    intro e
    apply rot_ne m (p := p.1) i h3
    rw [← he, e]

private theorem lol_degree [DecidableRel G.Adj] (v w : V) [Fintype (HP G m v w)] [DecidableRel (Lol G m v w).Adj]
    (p : HP G m v w) :
    (Lol G m v w).degree p = (Finset.univ.filter fun i : Fin (m + 3) =>
      1 ≤ i.val ∧ i.val + 3 ≤ m + 3 ∧ G.Adj (p.1 i) (p.1 (Fin.last (m + 2)))).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  symm
  apply Finset.card_bij (fun i hi => (⟨rot m i.val p.1, ?_⟩ : HP G m v w))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [lol_adj]
    exact ⟨i, hi.1, hi.2.1, hi.2.2, rfl⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := congrArg Subtype.val hab
    exact rot_inj m p.1 a b ha.2.1 hb.2.1 this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [lol_adj] at hq
    obtain ⟨i, h1, h3, ha, he⟩ := hq
    refine ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h3, ha⟩, ?_⟩
    apply Subtype.ext; exact he.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨?_, ?_, rot_path G m p.2.2.2 i hi.2.1 hi.2.2⟩
    · rw [rot_apply]
      have : flip m i.val 0 = 0 := Fin.ext (by rw [flip_val]; simp)
      rw [this]; exact p.2.1
    · rw [rot_apply]
      have : flip m i.val 1 = 1 := Fin.ext (by
        rw [flip_val]; have h1 : (1 : Fin (m + 3)).val = 1 := rfl
        rw [h1]; split_ifs <;> omega)
      rw [this]; exact p.2.2.1


private theorem g_degree [Fintype V] [DecidableRel G.Adj] (v w : V) (p : HP G m v w) :
    G.degree (p.1 (Fin.last (m + 2))) = (Finset.univ.filter fun i : Fin (m + 3) =>
      1 ≤ i.val ∧ i.val + 3 ≤ m + 3 ∧ G.Adj (p.1 i) (p.1 (Fin.last (m + 2)))).card + 1 +
      (if G.Adj (p.1 (Fin.last (m + 2))) v then 1 else 0) := by
  classical
  set u := p.1 (Fin.last (m + 2)) with hu
  have hA : G.degree u = (Finset.univ.filter fun i : Fin (m + 3) => G.Adj u (p.1 i)).card := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    apply Finset.card_bij (fun x _ => p.1.symm x)
    · intro x hx; simpa using hx
    · intro a _ b _ h; exact p.1.symm.injective h
    · intro i hi; exact ⟨p.1 i, by simpa using hi, by simp⟩
  rw [hA, ← Finset.card_filter_add_card_filter_not
    (p := fun i : Fin (m + 3) => 1 ≤ i.val ∧ i.val + 3 ≤ m + 3), Finset.filter_filter]
  have e1 : (Finset.univ.filter fun i : Fin (m + 3) =>
      G.Adj u (p.1 i) ∧ (1 ≤ i.val ∧ i.val + 3 ≤ m + 3)) = (Finset.univ.filter fun i : Fin (m + 3) =>
      1 ≤ i.val ∧ i.val + 3 ≤ m + 3 ∧ G.Adj (p.1 i) u) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h1, h2, h.symm⟩
    · rintro ⟨h1, h2, h⟩; exact ⟨h.symm, h1, h2⟩
  rw [e1, add_assoc]
  congr 1
  rw [Finset.filter_filter]
  have hpen : G.Adj u (p.1 ⟨m + 1, by omega⟩) :=
    (p.2.2.2.adj G m ⟨m + 1, by omega⟩ (Fin.last (m + 2)) (by simp)).symm
  have hv : p.1 0 = v := p.2.1
  by_cases huv : G.Adj u v
  · rw [if_pos huv]
    have : (Finset.univ.filter fun i : Fin (m + 3) =>
        G.Adj u (p.1 i) ∧ ¬(1 ≤ i.val ∧ i.val + 3 ≤ m + 3)) = {0, ⟨m + 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, h1⟩
        have hi := i.isLt
        by_cases hl : i.val = m + 2
        · exact absurd h (by rw [show i = Fin.last (m + 2) from Fin.ext hl]; exact G.irrefl)
        · by_cases h0 : i.val = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by simp only; omega))
      · rintro (rfl | rfl)
        · exact ⟨by rw [hv]; exact huv, by simp⟩
        · exact ⟨hpen, by simp⟩
    rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff])]
    simp
  · rw [if_neg huv]
    have : (Finset.univ.filter fun i : Fin (m + 3) =>
        G.Adj u (p.1 i) ∧ ¬(1 ≤ i.val ∧ i.val + 3 ≤ m + 3)) = {⟨m + 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h1⟩
        have hi := i.isLt
        by_cases hl : i.val = m + 2
        · exact absurd h (by rw [show i = Fin.last (m + 2) from Fin.ext hl]; exact G.irrefl)
        · by_cases h0 : i.val = 0
          · exact absurd h (by rw [show i = 0 from Fin.ext h0, hv]; exact huv)
          · exact Fin.ext (by simp only; omega)
      · rintro rfl
        exact ⟨hpen, by simp⟩
    rw [this]; simp

/-- Thomason's lollipop argument. -/
private theorem second_path [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : Fin (m + 3) ≃ V) (hc : IsHP G m c) (hclose : G.Adj (c (Fin.last (m + 2))) (c 0))
    (hodd : ∀ x, x ≠ c 0 → x ≠ c 1 → Odd (G.degree x)) :
    ∃ p : Fin (m + 3) ≃ V, p ≠ c ∧ p 0 = c 0 ∧ p 1 = c 1 ∧ IsHP G m p ∧
      G.Adj (p (Fin.last (m + 2))) (p 0) := by
  classical
  set v := c 0 with hvdef
  set w := c 1 with hwdef
  have key : ∀ p : HP G m v w, Odd ((Lol G m v w).degree p) ↔ G.Adj (p.1 (Fin.last (m + 2))) v := by
    intro p
    have h1 := lol_degree G m v w p
    have h2 := g_degree G m v w p
    have hne0 : p.1 (Fin.last (m + 2)) ≠ v := by
      intro h
      have h' : p.1 (Fin.last (m + 2)) = p.1 0 := h.trans p.2.1.symm
      have := congrArg Fin.val (p.1.injective h'); simp at this
    have hne1 : p.1 (Fin.last (m + 2)) ≠ w := by
      intro h
      have h' : p.1 (Fin.last (m + 2)) = p.1 1 := h.trans p.2.2.1.symm
      have := congrArg Fin.val (p.1.injective h')
      simp only [Fin.val_last] at this
      have h1' : (1 : Fin (m + 3)).val = 1 := rfl
      omega
    have h3 := hodd _ hne0 hne1
    rw [h1]
    rw [h2] at h3
    split_ifs at h3 with hh
    · simp only [hh, iff_true]
      obtain ⟨k, hk⟩ := h3
      exact ⟨k - 1, by omega⟩
    · simp only [hh, iff_false, Nat.not_odd_iff_even]
      obtain ⟨k, hk⟩ := h3
      exact ⟨k, by omega⟩
  have hev := even_card_odd_degree_vertices (Lol G m v w)
  have hS : (Finset.univ.filter fun p : HP G m v w => Odd ((Lol G m v w).degree p)) =
      Finset.univ.filter fun p : HP G m v w => G.Adj (p.1 (Fin.last (m + 2))) v := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
  rw [hS] at hev
  let c0 : HP G m v w := ⟨c, rfl, rfl, hc⟩
  have hc0 : c0 ∈ Finset.univ.filter fun p : HP G m v w => G.Adj (p.1 (Fin.last (m + 2))) v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hclose
  have hpos : 0 < (Finset.univ.filter fun p : HP G m v w => G.Adj (p.1 (Fin.last (m + 2))) v).card :=
    Finset.card_pos.mpr ⟨c0, hc0⟩
  have hgt : 1 < (Finset.univ.filter fun p : HP G m v w => G.Adj (p.1 (Fin.last (m + 2))) v).card := by
    obtain ⟨k, hk⟩ := hev; omega
  obtain ⟨q, hq, hqne⟩ := Finset.exists_mem_ne hgt c0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  refine ⟨q.1, fun h => hqne (Subtype.ext h), q.2.1, q.2.2.1, q.2.2.2, ?_⟩
  rw [q.2.1]; exact hq


private theorem val_sub_eq_one (m : ℕ) (i j : Fin (m + 3)) :
    ((i - j : Fin (m + 3)) : ℕ) = 1 ↔ (i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = m + 2)) := by
  rw [Fin.val_sub]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hji : j.val ≤ i.val
  · rw [show m + 3 - j.val + i.val = (i.val - j.val) + (m + 3) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cyc_adj (m : ℕ) (i j : Fin (m + 3)) :
    (cycleGraph (m + 3)).Adj i j ↔ (i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = m + 2)) ∨
      (j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val = m + 2)) := by
  rw [cycleGraph_adj', val_sub_eq_one, val_sub_eq_one]

private theorem exists_second {V : Type} (G : SimpleGraph V) (m : ℕ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (H : SimpleGraph V) (hHG : H ≤ G) (c : Fin (m + 3) ≃ V)
    (hcH : ∀ i j, H.Adj (c i) (c j) ↔ (cycleGraph (m + 3)).Adj i j)
    (hodd : ∀ x, x ≠ c 0 → x ≠ c 1 → Odd (G.degree x)) :
    ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (m + 3)) ∧ K ≠ H := by
  have hc : IsHP G m c := fun j h =>
    hHG ((hcH _ _).mpr ((cyc_adj m _ _).mpr (Or.inr (Or.inl rfl))))
  have hclose : G.Adj (c (Fin.last (m + 2))) (c 0) :=
    hHG ((hcH _ _).mpr ((cyc_adj m _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨p, hpc, hp0, hp1, hp, hpclose⟩ := second_path G m c hc hclose hodd
  refine ⟨(cycleGraph (m + 3)).map p.toEmbedding, ?_, ⟨(Iso.map p _).symm⟩, ?_⟩
  · intro x y hxy
    rw [map_adj] at hxy
    obtain ⟨i, j, hij, rfl, rfl⟩ := hxy
    simp only [Equiv.coe_toEmbedding]
    rcases (cyc_adj m i j).mp hij with (h | ⟨h0, hl⟩) | (h | ⟨h0, hl⟩)
    · exact (hp.adj G m j i h.symm).symm
    · rw [show i = 0 from Fin.ext h0, show j = Fin.last (m + 2) from Fin.ext hl]
      exact hpclose.symm
    · exact hp.adj G m i j h.symm
    · rw [show j = 0 from Fin.ext h0, show i = Fin.last (m + 2) from Fin.ext hl]
      exact hpclose
  · intro hKH
    apply hpc
    have hK : ∀ i j, H.Adj (p i) (p j) ↔ (cycleGraph (m + 3)).Adj i j := by
      intro i j
      rw [← hKH]
      exact map_adj_apply (f := p.toEmbedding)
    have step : ∀ t : ℕ, ∀ j : Fin (m + 3), j.val ≤ t → p j = c j := by
      intro t
      induction t with
      | zero =>
        intro j hj
        have h0 : (0 : Fin (m + 3)).val = 0 := rfl
        rw [show j = 0 from Fin.ext (by omega)]; exact hp0
      | succ t ih =>
        intro j hj
        by_cases hjt : j.val ≤ t
        · exact ih j hjt
        have hjv : j.val = t + 1 := by omega
        by_cases ht : t = 0
        · subst ht
          rw [show j = 1 from Fin.ext (by rw [hjv]; rfl)]; exact hp1
        have hjlt := j.isLt
        let y : Fin (m + 3) := ⟨t, by omega⟩
        have hy : p y = c y := ih y le_rfl
        have hadj : H.Adj (p y) (p j) := (hK y j).mpr ((cyc_adj m y j).mpr (Or.inr (Or.inl hjv)))
        set s := c.symm (p j) with hs
        have hps : p j = c s := by rw [hs, Equiv.apply_symm_apply]
        rw [hy, hps, hcH] at hadj
        rcases (cyc_adj m y s).mp hadj with (h | ⟨h0, _⟩) | (h | ⟨h0, hl⟩)
        · exfalso
          have hs' : s.val ≤ t := by simp only [y] at h; omega
          have := ih s hs'
          rw [← this] at hps
          have := congrArg Fin.val (p.injective hps)
          simp only [y] at h; omega
        · exfalso; simp only [y] at h0; exact ht h0
        · rw [hps]; congr 1; apply Fin.ext; simp only [y] at h; omega
        · exfalso; simp only [y] at hl; omega
    exact Equiv.ext fun j => step _ j le_rfl

private theorem ncard_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : (G.neighborSet x).ncard = G.degree x := by
  rw [Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]
  rfl

end Basic

theorem main : H1 → H2 → OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H2 := by
  intro h1 h2 V _ G hn hconn huniv H hHG hiso
  classical
  by_cases hreg : ∀ x : V, (G.neighborSet x).ncard = 4
  · exact h1 V G hn hconn huniv hreg H hHG hiso
  by_cases hev : ∀ a b : V, H.Adj a b → ∃ x : V, x ≠ a ∧ x ≠ b ∧ Even (G.neighborSet x).ncard
  · exact h2 V G hn hconn huniv hreg H hHG hiso hev
  push Not at hev
  obtain ⟨a, b, hab, hodd⟩ := hev
  have hodd' : ∀ x, x ≠ a → x ≠ b → Odd (G.degree x) := by
    intro x hxa hxb
    rw [← ncard_eq_degree, ← Nat.not_even_iff_odd]
    exact hodd x hxa hxb
  obtain ⟨φ⟩ := hiso
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  rw [hm] at φ ⊢
  have hkl : (cycleGraph (m + 3)).Adj (φ a) (φ b) := φ.map_adj_iff.mpr hab
  rw [cycleGraph_adj'] at hkl
  have h1v : ((1 : Fin (m + 3)) : ℕ) = 1 := rfl
  rcases hkl with h | h
  · -- `φ b = φ a - 1`: walk the cycle backwards from `a`.
    have h' : φ a - φ b = 1 := Fin.ext (by rw [h, h1v])
    have hl : φ b = φ a - 1 := by rw [← h', sub_sub_cancel]
    let c : Fin (m + 3) ≃ V := (Equiv.subLeft (φ a)).trans φ.symm.toEquiv
    have hc : ∀ j, c j = φ.symm (φ a - j) := fun _ => rfl
    apply exists_second G m H hHG c
    · intro i j
      rw [hc, hc, φ.symm.map_adj_iff, cycleGraph_adj', cycleGraph_adj',
        sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, or_comm]
    · rw [hc, hc, sub_zero, ← hl, RelIso.symm_apply_apply, RelIso.symm_apply_apply]
      exact hodd'
  · -- `φ b = φ a + 1`: walk the cycle forwards from `a`.
    have h' : φ b - φ a = 1 := Fin.ext (by rw [h, h1v])
    have hl : φ b = φ a + 1 := by rw [← h', add_sub_cancel]
    let c : Fin (m + 3) ≃ V := (Equiv.addLeft (φ a)).trans φ.symm.toEquiv
    have hc : ∀ j, c j = φ.symm (φ a + j) := fun _ => rfl
    apply exists_second G m H hHG c
    · intro i j
      rw [hc, hc, φ.symm.map_adj_iff, cycleGraph_adj', cycleGraph_adj',
        add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    · rw [hc, hc, add_zero, ← hl, RelIso.symm_apply_apply, RelIso.symm_apply_apply]
      exact hodd'

end OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R2
