import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R2

-- Reduction opg-decomposing-an-even-tournament-in-directed-paths.R2.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2_H2_R1

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths Finset

/-- Rooted Hamilton cycle decomposition of a regular tournament.
Each cycle lists its non-root vertices in order between visits to the root. -/
def H1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj], Fintype.card W = 2*k + 1 →
    IsTournament G → (∀ x, (univ.filter (G.Adj x)).card = k) →
    ∀ r : W, ∃ p : Fin k → Fin (2*k-1+1) → W,
      (∀ j, IsDirectedPath G (p j) ∧ (∀ t, p j t ≠ r) ∧
        G.Adj r (p j 0) ∧ G.Adj (p j (Fin.last _)) r) ∧
      ∀ u v, G.Adj u v → ∃! j, OnPath (p j) u v ∨
        (u = r ∧ v = p j 0) ∨ (u = p j (Fin.last _) ∧ v = r)

/-- Only the strictly intermediate excess range. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) →
    let N := ∑ v, ((univ.filter (D.Adj v)).card - (univ.filter fun w => D.Adj w v).card)
    Fintype.card V < 2*N → 4*N < Fintype.card V * Fintype.card V →
    ∃ (len : Fin N → ℕ) (path : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (path j)) ∧
      ∀ u v, D.Adj u v → ∃! j, OnPath (path j) u v

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H2 := by
  classical
  intro cycles middle V _ _ D _ hd ev bound
  let o := fun x => (univ.filter (D.Adj x)).card
  let i := fun x => (univ.filter fun y => D.Adj y x).card
  let N := ∑ x, (o x - i x)
  by_cases mid : Fintype.card V < 2*N
  · exact middle V D hd ev mid bound
  obtain ⟨k,hk⟩ := ev
  have pos : 1 ≤ k := by
    by_contra! small
    simp [hk,show k = 0 by omega] at bound
  have deg (x : V) : o x + i x + 1 = k+k := by
    have comp : univ.filter (fun y => ¬ D.Adj x y) =
        insert x (univ.filter fun y => D.Adj y x) := by
      ext y
      by_cases e : x = y
      · subst y; simp [hd.1]
      · simp [Ne.symm e, hd.2 x y e]
    have h := card_filter_add_card_filter_not (s := univ) (D.Adj x)
    rw [comp, card_insert_of_notMem (by simp [hd.1]),card_univ,hk] at h
    unfold o i
    omega
  have mass : ∑ x, o x = ∑ x, i x := by
    unfold o i
    simp_rw [card_filter]
    exact sum_comm
  have lower (x : V) : 1 + o x ≤ 2 * (o x - i x) + i x := by
    have := deg x
    omega
  have low := sum_le_sum (s := univ) (fun x _ => lower x)
  have total : ∑ x, (1 + o x) = ∑ x, (2 * (o x - i x) + i x) := by
    refine le_antisymm low ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, mass, sum_const, card_univ, smul_eq_mul]
    unfold N at mid
    omega
  have sharp (x : V) : 1 + o x = 2 * (o x - i x) + i x :=
    (sum_eq_sum_iff_of_le (fun y _ => lower y)).mp total x (mem_univ x)
  have nk : N = k := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, mass, sum_const, card_univ, smul_eq_mul] at total
    unfold N
    omega
  have count : (∑ x, if k ≤ o x then 1 else 0) = k := by
    refine Eq.trans ?_ nk
    apply sum_congr rfl
    intro x _
    have d := deg x
    have h := sharp x
    split <;> omega
  let G : Digraph (Option V) := ⟨fun a b => match a,b with
    | none,none => False
    | some x,none => o x < k
    | none,some x => k ≤ o x
    | some x,some y => D.Adj x y⟩
  have tournament : IsTournament G := by
    constructor
    · rintro (_|x)
      · exact id
      · exact hd.1 x
    · rintro (_|x) (_|y) ne
      · exact (ne rfl).elim
      · exact not_lt.symm
      · exact not_le.symm
      · exact hd.2 x y (fun h => ne (congrArg some h))
  have regular (a : Option V) : (univ.filter (G.Adj a)).card = k := by
    rw [card_filter, Fintype.sum_option]
    cases a with
    | none =>
      refine Eq.trans ?_ count
      rw [if_neg (show ¬ G.Adj none none from id), zero_add]
      apply sum_congr rfl
      intro y _
      by_cases h : k ≤ o y <;> simp [G,h]
    | some x =>
      calc
        _ = (if o x < k then 1 else 0) + o x := by
          apply congrArg₂ Nat.add
          · by_cases h : o x < k <;> simp [G,h]
          · unfold o
            rw [card_filter]
            apply sum_congr rfl
            intro y _
            by_cases h : D.Adj x y <;> simp [G,h]
        _ = k := by
          have d := deg x
          have h := sharp x
          split <;> omega
  obtain ⟨p,paths,cover⟩ := cycles k pos (Option V) G
    (by rw [Fintype.card_option,hk]; omega) tournament regular none
  have valued (j t) : ∃ v : V, p j t = some v := by
    cases e : p j t with
    | none => exact ((paths j).2.1 t e).elim
    | some v => exact ⟨v,rfl⟩
  choose q eq using valued
  have valid (j) : IsDirectedPath D (q j) := by
    obtain ⟨hlen,inj,adj⟩ := (paths j).1
    refine ⟨hlen, fun a b h => inj (by rw [eq,eq,h]), fun a => ?_⟩
    have h := adj a
    rw [eq,eq] at h
    exact h
  have onPath (j) (u v : V) : OnPath (p j) (some u) (some v) ↔ OnPath (q j) u v := by
    simp only [OnPath,eq,Option.some.injEq]
  change ∃ (len : Fin N → ℕ) (path : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (path j)) ∧
      ∀ u v, D.Adj u v → ∃! j, OnPath (path j) u v
  rw [nk]
  refine ⟨fun _ => 2*k-1,q,valid,?_⟩
  intro u v h
  obtain ⟨j,hj,unique⟩ := cover (some u) (some v) h
  refine ⟨j, (onPath j u v).mp ?_,fun l hl => unique l (.inl ((onPath l u v).mpr hl))⟩
  simpa using hj

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2_H2_R1
