import FormalConjectures.ErdosProblems.«1032»

/-! Dirac's join of two odd cycles. The crossing-edge case uses a disjoint
sum of two doubled palettes with a single extra color for both endpoints. -/

section
open Filter SimpleGraph Finset
open scoped Classical SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L7-L13 (via LTS Wiki)
private def J (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj
    | .inl u, .inl v => (cycleGraph m).Adj u v
    | .inr u, .inr v => (cycleGraph m).Adj u v
    | _, _ => True
  symm := ⟨fun {u v} h => by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact (cycleGraph m).irrefl h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L15-L15 (via LTS Wiki)
private def P {k : ℕ} (r u : Fin (k + 3)) : Fin 2 := ⟨(u - r).val % 2, Nat.mod_lt _ (by decide)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L17-L28 (via LTS Wiki)
private lemma Pc {k : ℕ} {r u v : Fin (k + 3)} (h : (cycleGraph (k + 3)).Adj u v) (he : P r u = P r v) :
    (u + 1 = v ∧ v = r) ∨ (v + 1 = u ∧ u = r) := by
  have st {a b : Fin (k + 3)} (hs : a + 1 = b) (hp : P r a = P r b) : b = r := by
    have h1 : b - r = (a - r) + 1 := by rw [← hs]; abel
    have h2 : (b - r).val = ((a - r).val + 1) % (k + 3) := by rw [h1, Fin.val_add, Fin.val_one]
    have h3 : (a - r).val % 2 = (b - r).val % 2 := congrArg Fin.val hp
    by_cases hlt : (a - r).val + 1 < k + 3
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : (a - r).val + 1 = k + 3 := by have := (a - r).isLt; omega
      exact sub_eq_zero.1 (Fin.ext (by simp [h2, this]))
  have hs : u + 1 = v ∨ v + 1 = u := by simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).1 h
  exact hs.imp (fun s => ⟨s, st s he⟩) (fun s => ⟨s, st s he.symm⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L30-L30 (via LTS Wiki)
private lemma Js {m : ℕ} {x y : Fin m ⊕ Fin m} (h : (J m).Adj x y) : (J m).Adj x.swap y.swap := by cases x <;> cases y <;> exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L32-L50 (via LTS Wiki)
private lemma Jc (m : ℕ) (hm : 2 ≤ m) (hodd : Odd m) : (J m).chromaticNumber = 6 := by
  apply le_antisymm
  · let tri := cycleGraph.tricoloring m hm
    refine Colorable.chromaticNumber_le ⟨Coloring.mk (fun x => finSumFinEquiv (Sum.map tri tri x)) fun {x y} h e => ?_⟩
    have he := finSumFinEquiv.injective e; cases x <;> cases y <;> simp at he <;> exact tri.valid h he
  · change ((6 : ℕ) : ℕ∞) ≤ (J m).chromaticNumber
    refine (le_chromaticNumber_iff_not_colorable (by decide)).2 fun ⟨C⟩ => ?_
    have n3 (c : Fin m → Fin 5) (hc : ∀ u v, (cycleGraph m).Adj u v → c u ≠ c v) : 3 ≤ #(univ.image c) := by
      let D : (cycleGraph m).Coloring (univ.image c) := Coloring.mk (fun u => ⟨c u, mem_image_of_mem _ (mem_univ u)⟩) (fun {u v} h e => hc u v h (congrArg Subtype.val e))
      have h := D.colorable.chromaticNumber_le; rw [chromaticNumber_cycleGraph_of_odd m hm hodd, Fintype.card_coe] at h; exact_mod_cast h
    let L := univ.image (fun u : Fin m => C (.inl u)); let R := univ.image (fun u : Fin m => C (.inr u))
    have hd : Disjoint L R := disjoint_left.2 fun _ hx hy => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 hx; obtain ⟨v, _, hv⟩ := mem_image.1 hy
      exact C.valid (show (J m).Adj (.inl u) (.inr v) from trivial) hv.symm
    have h5 : #(L ∪ R) ≤ 5 := by simpa using card_le_univ (L ∪ R)
    rw [card_union_of_disjoint hd] at h5
    have : 3 ≤ #L := n3 (fun u => C (.inl u)) (fun _ _ h => C.valid h)
    have : 3 ≤ #R := n3 (fun u => C (.inr u)) (fun _ _ h => C.valid h)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L52-L100 (via LTS Wiki)
private lemma Je {k : ℕ} {a b : Fin (k + 3) ⊕ Fin (k + 3)} (hab : (J (k + 3)).Adj a b) :
    ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(a, b) → (J (k + 3)).Adj x y → f x ≠ f y := by
  have hl {u v : Fin (k + 3)} (huv : (cycleGraph (k + 3)).Adj u v) :
      ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl u, .inl v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    have hst {p q : Fin (k + 3)} (hpq : p + 1 = q) :
        ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl p, .inl q) → (J (k + 3)).Adj x y → f x ≠ f y := by
      let tri := cycleGraph.tricoloring (k + 3) (by omega)
      refine ⟨fun x => finSumFinEquiv (Sum.map (P q) tri x), fun x y hp h e => ?_⟩
      have he := finSumFinEquiv.injective e; cases x <;> cases y <;> simp_all
      · rcases Pc h he with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
        · exact hp.1 (add_right_cancel (hs.trans hpq.symm)) rfl
        · exact hp.2 rfl (add_right_cancel (hs.trans hpq.symm))
      · exact tri.valid h he
    rcases (by simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).1 huv : u + 1 = v ∨ v + 1 = u) with h | h
    · exact hst h
    · obtain ⟨f, hf⟩ := hst h; exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
  have hc (u v : Fin (k + 3)) : ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl u, .inr v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    -- Reserve None for the endpoints and use separate two-color palettes elsewhere.
    let pack : Option (Fin 2 ⊕ Fin 2) ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp)
    let f (x : Fin (k+3) ⊕ Fin (k+3)) : Option (Fin 2 ⊕ Fin 2) :=
      if x = .inl u ∨ x = .inr v then none else some (Sum.map (P u) (P v) x)
    refine ⟨fun x => pack (f x), fun x y hp h e => ?_⟩
    have he := pack.injective e
    unfold f at he
    split at he <;> split at he
    · rename_i hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact h.ne rfl
      · exact hp rfl
      · exact hp (Sym2.eq_swap ..)
      · exact h.ne rfl
    · contradiction
    · contradiction
    · rename_i hx hy
      cases x <;> cases y <;> simp at he hx hy
      all_goals exact (Pc h he).elim (fun z => hy z.2) (fun z => hx z.2)
  rcases a with u | u <;> rcases b with v | v
  · exact hl hab
  · exact hc u v
  · obtain ⟨f, hf⟩ := hc v u; exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
  · obtain ⟨f, hf⟩ := hl (u := u) (v := v) hab; exact ⟨fun x => f x.swap, fun x y hp h => hf _ _ (fun he => hp (by simpa using congrArg (Sym2.map Sum.swap) he)) (Js h)⟩

/-- Each vertex sees all vertices in the other cycle and two in its own. -/
private lemma Jd (k : ℕ) : (J (k+3)).IsRegularOfDegree (k+3+2) := by
  intro x
  rw [←card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter,
    Fintype.sum_sum_type]
  have two (u : Fin (k+3)) :
      (∑ v, if (cycleGraph (k+3)).Adj u v then 1 else 0) = 2 := by
    rw [←card_filter,←neighborFinset_eq_filter,card_neighborFinset_eq_degree,
      cycleGraph_degree_three_le]
  cases x <;> rename_i v <;> simp [J,-sum_boole,add_comm] <;> rw [add_comm]
  all_goals
    apply congrArg (fun t => t+(k+3))
    rw [←two v]
    exact sum_congr rfl fun i _ => by congr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/proofs/Erdos1032.erdos_1032.variants.dirac_six.lean#L102-L136 (via LTS Wiki)
theorem OMA.solution : type_of% @Erdos1032.erdos_1032.variants.dirac_six := frequently_atTop.2 fun N => by
  let k := 2 * N; let m := k + 3; let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let G := (J m).comap e; let iso : G ≃g J m := Iso.comap e _
  have hχ : G.chromaticNumber = 6 := (chromaticNumber_congr iso).trans (Jc m (by omega) ⟨N + 1, by dsimp [m, k]; omega⟩)
  refine ⟨m + m, by dsimp [m, k]; omega, G, ⟨⟨hχ, fun r => ?_⟩, ?_⟩, ?_⟩
  · let S := (⊤ : G.Subgraph).deleteVerts ({r} : Set (Fin (m + m)))
    change S.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr (Subgraph.topIso (G := G)), hχ]
    obtain ⟨f, hf⟩ := Je (show (J m).Adj (iso r) (iso r).swap by cases iso r <;> trivial)
    have hcol : S.coe.Colorable 5 := ⟨Coloring.mk (fun x => f (iso x.val)) fun {u v} h => by
      have hu : iso u.val ≠ iso r := fun he => (by simpa [S] using u.property : u.val ≠ r) (iso.injective he)
      have hv : iso v.val ≠ iso r := fun he => (by simpa [S] using v.property : v.val ≠ r) (iso.injective he)
      exact hf _ _ (fun he => (Sym2.eq_iff.1 he).elim (fun h1 => hu h1.1) fun h2 => hv h2.2) (iso.toHom.map_adj (S.coe_adj_sub _ _ h))⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · refine Sym2.ind fun a b hmem => ?_
    change (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).chromaticNumber < G.chromaticNumber; rw [hχ]
    obtain ⟨f, hf⟩ := Je (iso.toHom.map_adj (show G.Adj a b from hmem))
    have hcol : (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).Colorable 5 := ⟨Coloring.mk (fun x => f (iso x)) fun {u v} h => by
      obtain ⟨hA, hne⟩ := deleteEdges_adj.1 h
      exact hf _ _ (fun he => hne (Set.mem_singleton_iff.2 (Sym2.map.injective iso.injective he))) (iso.toHom.map_adj hA)⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · have reg : G.minDegree = m+2 := iso.minDegree_eq.trans (Jd k).minDegree_eq
    calc ((m+m : ℕ):ℝ)/2 < (m:ℝ)+2 := by push_cast; linarith
      _ = (G.minDegree:ℝ) := by exact_mod_cast reg.symm

end
