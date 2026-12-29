import OMAReductions.R_arxiv_2101_03537_R3

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2101.03537.R3.lean
-- Credit: @SirMacke (central edge, induction on components and path conversion adapted below)
/-! Stabilizing a common list of blocks for ordered double stars. -/
namespace OMA.R_arxiv_2101_03537_R3_H1_R1

open Finset OMA.S_arxiv_2101_03537 OMA.R_arxiv_2101_03537_R3

/-- If every large deletion admits a choice of indices, one fixed choice
survives every small deletion. Take the union of one obstruction per choice. -/
lemma stabilize {I W : Type} [Fintype I] (P : I → Finset W → Prop)
    (good : Set W) (d : ℕ)
    (h : ∀ U : Finset W, (∀ u ∈ U, u ∈ good) → U.card ≤ Fintype.card I * d → ∃ i, P i U) :
    ∃ i, ∀ U : Finset W, (∀ u ∈ U, u ∈ good) → U.card ≤ d →
      ∃ U' : Finset W, U ⊆ U' ∧ P i U' := by
  classical
  by_contra! fail
  choose A hg hs bad using fail
  let B := univ.biUnion A
  have hb : ∀ u ∈ B, u ∈ good := by
    intro u hu
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact hg i u hi
  have hc : B.card ≤ Fintype.card I * d :=
    card_biUnion_le_card_mul univ A d fun i _ => hs i
  obtain ⟨i, hi⟩ := h B hb hc
  exact bad i B (fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩) hi

/-- An induced cross for each central edge, still available after excluding
neighbours of at most |V| previous vertices, suffices for the whole forest. -/
lemma assemble {V W : Type} [Fintype V] (H : SimpleGraph V) (G : SimpleGraph W)
    (B : V → Finset W) (c : V → Bool) (good : Set W)
    (inside : ∀ v, ∀ x ∈ B v, x ∈ good)
    (hc : ∀ u v, H.Adj u v → c u ≠ c v)
    (edge : ∃ u v, H.Adj u v)
    (h5 : ∀ u v w x y, H.Adj u v → H.Adj v w → H.Adj w x → H.Adj x y →
      u ≠ w → v ≠ x → w ≠ y → False)
    (cross : ∀ U : Finset W, (∀ x ∈ U, x ∈ good) → U.card ≤ Fintype.card V →
      ∀ z z', H.Adj z z' → ∃ g : V → W,
      (∀ v, g v ∈ B v ∧ ∀ x ∈ U, ¬G.Adj x (g v)) ∧
      ∀ u v, G.Adj (g u) (g v) ↔ c u ≠ c v ∧ (u = z ∨ u = z' ∨ v = z ∨ v = z')) :
    ∀ (k : ℕ) (P : Finset V) (U : Finset W), P.card = k →
      (∀ u ∈ P, ∀ v, H.Adj u v → v ∈ P) → (∀ x ∈ U, x ∈ good) →
      U.card + P.card ≤ Fintype.card V →
      ∃ f : V → W, (∀ v ∈ P, f v ∈ B v ∧ ∀ x ∈ U, ¬G.Adj x (f v)) ∧
        ∀ u ∈ P, ∀ v ∈ P, (G.Adj (f u) (f v) ↔ H.Adj u v) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P U hk hcl hu hsize
  have one := cross U hu (by omega)
  obtain ⟨s, t, hst⟩ := edge
  obtain ⟨g₀, hg₀, _⟩ := one s t hst
  rcases P.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨g₀, by simp, by simp⟩
  obtain ⟨Q, g, hQP, hQne, hsep, hgB, hQQ⟩ : ∃ (Q : Finset V) (g : V → W), Q ⊆ P ∧ Q.Nonempty ∧
      (∀ u ∈ P \ Q, ∀ v ∈ Q, ¬ H.Adj u v) ∧
      (∀ v ∈ Q, g v ∈ B v ∧ ∀ x ∈ U, ¬G.Adj x (g v)) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, (G.Adj (g u) (g v) ↔ H.Adj u v) := by
    by_cases hiso : ∀ w, ¬ H.Adj v0 w
    · refine ⟨{v0}, g₀, by simpa using hv0, ⟨v0, by simp⟩, ?_, fun v _ => hg₀ v, ?_⟩
      · intro u _ v hv h
        rw [mem_singleton.mp hv] at h
        exact hiso u h.symm
      · intro u hu v hv
        rw [mem_singleton.mp hu, mem_singleton.mp hv]
        simp
    push Not at hiso
    obtain ⟨w, hw⟩ := hiso
    -- the central edge
    obtain ⟨z, z', hz, hzz, hl, hl'⟩ : ∃ z z', z ∈ P ∧ H.Adj z z' ∧
        (∀ l, H.Adj z l → l ≠ z' → ∀ y, H.Adj l y → y = z) ∧
        (∀ l, H.Adj z' l → l ≠ z → ∀ y, H.Adj l y → y = z') := by
      by_cases hp : ∃ u z z' u', z ∈ P ∧ H.Adj u z ∧ H.Adj z z' ∧ H.Adj z' u' ∧ u ≠ z' ∧ u' ≠ z
      · obtain ⟨u, z, z', u', hz, h1, h2, h3, h6, h7⟩ := hp
        refine ⟨z, z', hz, h2, fun l hl hne y hy => ?_, fun l hl hne y hy => ?_⟩
        · by_contra hyz
          exact h5 y l z z' u' hy.symm hl.symm h2 h3 hyz hne (Ne.symm h7)
        · by_contra hyz
          exact h5 y l z' z u hy.symm hl.symm h2.symm h1.symm hyz hne (Ne.symm h6)
      · refine ⟨v0, w, hv0, hw, fun l hl hne y hy => ?_, fun l hl hne y hy => ?_⟩
        · by_contra hyz
          exact hp ⟨y, l, v0, w, hcl _ hv0 _ hl, hy.symm, hl.symm, hw, hyz, Ne.symm hne⟩
        · by_contra hyz
          exact hp ⟨y, l, w, v0, hcl _ (hcl _ hv0 _ hw) _ hl, hy.symm, hl.symm, hw.symm,
            hyz, Ne.symm hne⟩
    have hz' : z' ∈ P := hcl _ hz _ hzz
    obtain ⟨g, hg, hcross⟩ := one z z' hzz
    let Q : Finset V := univ.filter fun v => H.Adj z v ∨ H.Adj z' v
    have hQ (v : V) : v ∈ Q ↔ H.Adj z v ∨ H.Adj z' v := by simp [Q]
    -- the four kinds of vertices of the component
    have kinds : ∀ v ∈ Q, v = z ∨ v = z' ∨ (H.Adj z v ∧ v ≠ z') ∨ (H.Adj z' v ∧ v ≠ z) := by
      intro v hv
      rcases (hQ v).1 hv with h | h
      · by_cases e : v = z'
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl ⟨h, e⟩))
      · by_cases e : v = z
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inr ⟨h, e⟩))
    refine ⟨Q, g, ?_, ⟨z, (hQ z).2 (Or.inr hzz.symm)⟩, ?_, fun v _ => hg v, ?_⟩
    · intro v hv
      rcases (hQ v).1 hv with h | h
      · exact hcl _ hz _ h
      · exact hcl _ hz' _ h
    · intro u hu v hv huv
      apply (mem_sdiff.mp hu).2
      rw [hQ]
      rcases kinds v hv with rfl | rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl huv.symm
      · exact Or.inr huv.symm
      · rw [hl v h h' u huv.symm]; exact Or.inr hzz.symm
      · rw [hl' v h h' u huv.symm]; exact Or.inl hzz
    · intro u hu v hv
      rw [hcross]
      have flip {x y w : V} (h : H.Adj x y) (k : H.Adj x w) : c y = c w := by
        have h1 := hc _ _ h
        have h2 := hc _ _ k
        revert h1 h2
        cases c x <;> cases c y <;> cases c w <;> simp
      constructor
      · have left (r : V) (hr : r ∈ Q) (hne : c z ≠ c r) : H.Adj z r :=
          ((hQ r).mp hr).resolve_right fun h => hne (flip hzz.symm h)
        have right (r : V) (hr : r ∈ Q) (hne : c z' ≠ c r) : H.Adj z' r :=
          ((hQ r).mp hr).resolve_left fun h => hne (flip hzz h)
        rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact left v hv hne
        · exact right v hv hne
        · exact (left u hu (Ne.symm hne)).symm
        · exact (right u hu (Ne.symm hne)).symm
      · intro h
        refine ⟨hc _ _ h, ?_⟩
        rcases kinds u hu with h1 | h1 | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl (hl u h1 h2 v h)))
        · exact Or.inr (Or.inr (Or.inr (hl' u h1 h2 v h)))
  have hcard : (P \ Q).card + Q.card = P.card := card_sdiff_add_card_eq_card hQP
  have hQpos : 0 < Q.card := card_pos.mpr hQne
  let U' := U ∪ Q.image g
  have hgood : ∀ x ∈ U', x ∈ good := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hu x h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact inside _ _ (hgB _ hv).1
  have hc' := (card_union_le U (Q.image g)).trans (Nat.add_le_add_left card_image_le U.card)
  obtain ⟨f, hf, hfG⟩ := ih (P \ Q).card (by omega) (P \ Q) U' rfl
    (fun u h v huv => mem_sdiff.mpr ⟨hcl u (mem_sdiff.mp h).1 v huv,
      fun hv => hsep u h v hv huv⟩)
    hgood (by unfold U'; omega)
  have hcross : ∀ u ∈ Q, ∀ v ∈ P \ Q, ¬ G.Adj (g u) (f v) :=
    fun u hu' v hv => (hf v hv).2 _ (mem_union_right _ (mem_image_of_mem g hu'))
  refine ⟨fun v => if v ∈ Q then g v else f v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ Q
    · simpa [h] using hgB v h
    · have h' := hf v (mem_sdiff.mpr ⟨hv,h⟩)
      simpa [h] using (show f v ∈ B v ∧ ∀ x ∈ U, ¬G.Adj x (f v) from
        ⟨h'.1, fun x hx => h'.2 x (mem_union_left _ hx)⟩)
  · intro u hu v hv
    by_cases h : u ∈ Q <;> by_cases h' : v ∈ Q
    · simpa [h, h'] using hQQ u h v h'
    · have hv' := mem_sdiff.mpr ⟨hv, h'⟩
      simpa [h, h'] using iff_of_false (hcross u h v hv') fun e => hsep v hv' u h e.symm
    · have hu' := mem_sdiff.mpr ⟨hu, h⟩
      simpa [h, h'] using iff_of_false (fun e => hcross v h' u hu' e.symm) (hsep u hu' v h')
    · simpa [h, h'] using hfG u (mem_sdiff.mpr ⟨hu, h⟩) v (mem_sdiff.mpr ⟨hv, h'⟩)

/-- Convert robust crosses in one common ordered system of blocks into an
ordered induced embedding, allowing arbitrary interleaving of components. -/
lemma realize {a b m n : ℕ} (H : Bigraph a b) (G : Bigraph m n)
    (hacy : (underlyingGraph H).IsAcyclic)
    (hedge : ∃ i j, H i j = true)
    (h5 : ¬ ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)))
    (R : Fin a → Finset (Fin m)) (C : Fin b → Finset (Fin n))
    (hRo : ∀ i j, i < j → ∀ x ∈ R i, ∀ y ∈ R j, x < y)
    (hCo : ∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C j, x < y)
    (good : Set (Fin m ⊕ Fin n))
    (rG : ∀ i, ∀ x ∈ R i, Sum.inl x ∈ good) (cG : ∀ j, ∀ y ∈ C j, Sum.inr y ∈ good)
    (stars : ∀ U : Finset (Fin m ⊕ Fin n), (∀ x ∈ U, x ∈ good) → U.card ≤ a+b →
      ∀ i₀ : Fin a, ∀ j₀ : Fin b, ∃ (p : Fin a → Fin m) (q : Fin b → Fin n),
      (∀ i, p i ∈ R i ∧ ∀ u ∈ U, ¬(underlyingGraph G).Adj u (.inl (p i))) ∧
      (∀ j, q j ∈ C j ∧ ∀ u ∈ U, ¬(underlyingGraph G).Adj u (.inr (q j))) ∧
      ∀ i j, G (p i) (q j) = true ↔ i = i₀ ∨ j = j₀) : Contains G H := by
  classical
  let B : Fin a ⊕ Fin b → Finset (Fin m ⊕ Fin n) :=
    Sum.elim (fun i => (R i).map Function.Embedding.inl) (fun j => (C j).map Function.Embedding.inr)
  let c : Fin a ⊕ Fin b → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hC : ¬ ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧
      H i' j = true ∧ H i' j' = true := by
    rintro ⟨i,i',j,j',hi,hj,h1,h2,h3,h4⟩
    exact no_c4 _ hacy ((adj_lr H i j).mpr h1) ((adj_rl H i' j).mpr h3)
      ((adj_lr H i' j').mpr h4) ((adj_rl H i j').mpr h2) (by simpa) (by simpa)
  have star (U : Finset (Fin m ⊕ Fin n)) (hu : ∀ x ∈ U, x ∈ good) (hc : U.card ≤ a+b)
      (i₀ : Fin a) (j₀ : Fin b) :
      ∃ g : Fin a ⊕ Fin b → Fin m ⊕ Fin n,
        (∀ v, g v ∈ B v ∧ ∀ x ∈ U, ¬(underlyingGraph G).Adj x (g v)) ∧
        ∀ u v, (underlyingGraph G).Adj (g u) (g v) ↔ c u ≠ c v ∧
          (u = .inl i₀ ∨ u = .inr j₀ ∨ v = .inl i₀ ∨ v = .inr j₀) := by
    obtain ⟨p,q,hp,hq,he⟩ := stars U hu hc i₀ j₀
    refine ⟨Sum.map p q, ?_, ?_⟩
    · rintro (i|j)
      · exact ⟨mem_map_of_mem _ (hp i).1, (hp i).2⟩
      · exact ⟨mem_map_of_mem _ (hq j).1, (hq j).2⟩
    · rintro (i|j) (k|l)
      · simp [c, adj_ll]
      · simp [c, adj_lr, he]
      · simp [c, adj_rl, he, or_comm]
      · simp [c, adj_rr]
  obtain ⟨f, hf, hfG⟩ := assemble (underlyingGraph H) (underlyingGraph G) B c good
    (by
      rintro (i|j) x hx
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact rG i y hy
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact cG j y hy)
    (by
      rintro (i|j) (i'|j') h
      · exact absurd h (adj_ll H i i')
      · simp [c]
      · simp [c]
      · exact absurd h (adj_rr H j j'))
    (by obtain ⟨i,j,h⟩ := hedge; exact ⟨.inl i,.inr j,(adj_lr H i j).mpr h⟩)
    (by
      intro u v w x y h1 h2 h3 h4 huw hvx hwy
      by_cases huy : u = y
      · subst huy
        rcases u with u | u <;> rcases v with v | v
        · exact adj_ll H _ _ h1
        · rcases w with w | w
          · rcases x with x | x
            · exact adj_ll H _ _ h3
            · exact hC ⟨u, w, v, x, fun e => huw (by rw [e]), fun e => hvx (by rw [e]),
                (adj_lr H _ _).1 h1, (adj_rl H _ _).1 h4, (adj_rl H _ _).1 h2, (adj_lr H _ _).1 h3⟩
          · exact adj_rr H _ _ h2
        · rcases w with w | w
          · exact adj_ll H _ _ h2
          · rcases x with x | x
            · exact hC ⟨v, x, u, w, fun e => hvx (by rw [e]), fun e => huw (by rw [e]),
                (adj_rl H _ _).1 h1, (adj_lr H _ _).1 h2, (adj_lr H _ _).1 h4, (adj_rl H _ _).1 h3⟩
            · exact adj_rr H _ _ h3
        · exact adj_rr H _ _ h1
      revert u v w x y
      rintro (u|u) (v|v) (w|w) (x|x) (y|y) h1 h2 h3 h4 huw hvx hwy huy
      all_goals first
        | exact absurd h1 (adj_ll H _ _)
        | exact absurd h1 (adj_rr H _ _)
        | exact absurd h2 (adj_ll H _ _)
        | exact absurd h2 (adj_rr H _ _)
        | exact absurd h3 (adj_ll H _ _)
        | exact absurd h3 (adj_rr H _ _)
        | exact absurd h4 (adj_ll H _ _)
        | exact absurd h4 (adj_rr H _ _)
        | skip
      · exact h5 (Or.inl ⟨u, w, y, v, x, fun e => huw (by rw [e]), fun e => hwy (by rw [e]),
          fun e => huy (by rw [e]), fun e => hvx (by rw [e]), (adj_lr H _ _).1 h1,
          (adj_rl H _ _).1 h2, (adj_lr H _ _).1 h3, (adj_rl H _ _).1 h4⟩)
      · exact h5 (Or.inr ⟨u, w, y, v, x, fun e => huw (by rw [e]), fun e => hwy (by rw [e]),
          fun e => huy (by rw [e]), fun e => hvx (by rw [e]), (adj_rl H _ _).1 h1,
          (adj_lr H _ _).1 h2, (adj_rl H _ _).1 h3, (adj_lr H _ _).1 h4⟩))
    (by
      intro U hu hc
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      rintro (i|j) (k|l) h
      · exact absurd h (adj_ll H i k)
      · exact star U hu hc i l
      · obtain ⟨g,hg,hg'⟩ := star U hu hc k j
        exact ⟨g,hg,fun u v => by rw [hg']; tauto⟩
      · exact absurd h (adj_rr H j l))
    (a+b) univ ∅ (by simp) (fun _ _ _ _ => mem_univ _) (by simp) (by simp)
  have hl : ∀ i, ∃ x ∈ R i, f (.inl i) = .inl x := by
    intro i
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inl i) (mem_univ _)).1
    exact ⟨x, hx, h.symm⟩
  have hr : ∀ j, ∃ y ∈ C j, f (.inr j) = .inr y := by
    intro j
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inr j) (mem_univ _)).1
    exact ⟨x, hx, h.symm⟩
  choose p hp hp' using hl
  choose q hq hq' using hr
  refine ⟨p, q, fun i j h => hRo i j h _ (hp i) _ (hp j),
    fun i j h => hCo i j h _ (hq i) _ (hq j), fun i j => ?_⟩
  have h := hfG (.inl i) (mem_univ _) (.inr j) (mem_univ _)
  rw [hp', hq', adj_lr, adj_lr] at h
  exact Bool.eq_iff_iff.mpr h

lemma room (s M K L F t : ℕ)
    (hs : 2 * M * L * t ≤ s) :
    M * (L * t + (F+K) * (s / (2 * M * (F+K) + 2))) ≤ s := by
  have h := Nat.mul_div_le s (2 * M * (F+K) + 2)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h
  rw [Nat.mul_assoc, Nat.mul_assoc] at hs
  rw [Nat.mul_add]
  omega

/-- Shrink each block away from all neighbours of U. -/
lemma trim {X W : Type} [DecidableEq X] {M L K t F D : ℕ}
    (R : Fin M → Finset X) (sz : ∀ i, (R i).card = L*t + (F+K)*D)
    (U : Finset W) (hu : U.card ≤ F) (A : W → X → Prop)
    (cap : ∀ u ∈ U, ∀ i, ∃ N : Finset X, N.card ≤ D ∧ ∀ x ∈ R i, A u x → x ∈ N) :
    ∃ R' : Fin M → Finset X, (∀ i, R' i ⊆ R i) ∧
      (∀ i, L*t ≤ (R' i).card) ∧ (∀ i, K*D ≤ (R' i).card) ∧
      ∀ i, ∀ x ∈ R' i, ∀ u ∈ U, ¬A u x := by
  classical
  choose! N hN using cap
  let bad (i : Fin M) := U.biUnion fun u => N u i
  have hb (i : Fin M) : (bad i).card ≤ F*D :=
    (card_biUnion_le_card_mul U (fun u => N u i) D (fun u h => (hN u h i).1)).trans
      (Nat.mul_le_mul_right D hu)
  have left (i : Fin M) : L*t + K*D ≤ (R i \ bad i).card := by
    have h := le_card_sdiff (bad i) (R i)
    rw [sz, add_mul] at h
    have := hb i
    omega
  refine ⟨fun i => R i \ bad i, fun i => sdiff_subset,
    fun i => (Nat.le_add_right _ _).trans (left i),
    fun i => (Nat.le_add_left _ _).trans (left i), ?_⟩
  intro i x hx u h hux
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
    ⟨u,h,(hN u h i).2 x (mem_sdiff.mp hx).1 hux⟩)

/-- The only open construction. From long sparse lists without a t by t
hole, select common sublists supporting every centre position. The witnesses
for different positions may overlap arbitrarily. No forbidden graph appears. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ M K L : ℕ, 0 < M ∧ 0 < K ∧ 0 < L ∧
    ∀ (m n t : ℕ) (G : Bigraph m n)
      (R : Fin M → Finset (Fin m)) (C : Fin M → Finset (Fin n)),
      0 < t → (∀ i, L*t ≤ (R i).card) → (∀ j, L*t ≤ (C j).card) →
      (∀ i j, i < j → ∀ x ∈ R i, ∀ y ∈ R j, x < y) →
      (∀ i j, i < j → ∀ x ∈ C i, ∀ y ∈ C j, x < y) →
      (∀ i j, ∀ x ∈ R i, K * ((C j).filter fun y => G x y = true).card ≤ (C j).card) →
      (∀ i j, ∀ y ∈ C j, K * ((R i).filter fun x => G x y = true).card ≤ (R i).card) →
      (∀ X : Finset (Fin m), ∀ Y : Finset (Fin n), t ≤ X.card → t ≤ Y.card →
        ∃ x ∈ X, ∃ y ∈ Y, G x y = true) →
      ∃ (r : Fin a → Fin M) (s : Fin b → Fin M), StrictMono r ∧ StrictMono s ∧
        ∀ i₀ : Fin a, ∀ j₀ : Fin b, ∃ (p : Fin a → Fin m) (q : Fin b → Fin n),
          (∀ i, p i ∈ R (r i)) ∧ (∀ j, q j ∈ C (s j)) ∧
          ∀ i j, G (p i) (q j) = true ↔ i = i₀ ∨ j = j₀

/-- Finite stabilization for arbitrary sets of allowed deletions. -/
def H2 : Prop :=
  ∀ (I W : Type) [Fintype I] (P : I → Finset W → Prop) (good : Set W) (d : ℕ),
    (∀ U : Finset W, (∀ u ∈ U, u ∈ good) → U.card ≤ Fintype.card I * d → ∃ i, P i U) →
    ∃ i, ∀ U : Finset W, (∀ u ∈ U, u ∈ good) → U.card ≤ d →
      ∃ U' : Finset W, U ⊆ U' ∧ P i U'

theorem H2_holds : H2 := by
  intro I W _ P good d
  exact stabilize P good d

theorem main : H1 → H2 → OMA.R_arxiv_2101_03537_R3.H1 := by
  classical
  intro single stable a b H ha he _ h5
  obtain ⟨i₁, i₂, j₁, j₂, _, _, h₁, _, _⟩ := he
  obtain ⟨M,K,L,hM,_,hL,hsingle⟩ := single a b (Nat.zero_le i₁.val |>.trans_lt i₁.isLt)
    (Nat.zero_le j₁.val |>.trans_lt j₁.isLt)
  let I := (Fin a → Fin M) × (Fin b → Fin M)
  let F := Fintype.card I * (a+b)
  let D := 2*M*(F+K)+2
  have hd : 2 ≤ D := Nat.le_add_left _ _
  refine ⟨D, 2*M*L, hd, by positivity, ?_⟩
  intro m n t G S T ht hS hT avoid _ row col _
  by_contra! no
  have hole : ∀ X : Finset (Fin m), ∀ Y : Finset (Fin n), t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G x y = true := by
    intro X Y hX hY
    obtain ⟨x,hx,y,hy,g⟩ := no X Y hX hY
    exact ⟨x,hx,y,hy,by simpa using g⟩
  obtain ⟨R,hR,rsize,ro⟩ := blocks_in S M _ (room S.card M K L F t hS)
  obtain ⟨C,hC,csize,co⟩ := blocks_in T M _ (room T.card M K L F t hT)
  let good : Set (Fin m ⊕ Fin n) := {w | Sum.elim (fun x => x ∈ S) (fun y => y ∈ T) w}
  let P (k : I) (U : Finset (Fin m ⊕ Fin n)) := StrictMono k.1 ∧ StrictMono k.2 ∧
    ∀ i₀ : Fin a, ∀ j₀ : Fin b, ∃ (p : Fin a → Fin m) (q : Fin b → Fin n),
      (∀ i, p i ∈ R (k.1 i) ∧ ∀ u ∈ U, ¬(underlyingGraph G).Adj u (.inl (p i))) ∧
      (∀ j, q j ∈ C (k.2 j) ∧ ∀ u ∈ U, ¬(underlyingGraph G).Adj u (.inr (q j))) ∧
      ∀ i j, G (p i) (q j) = true ↔ i = i₀ ∨ j = j₀
  have rd (x) (hx : x ∈ S) : (T.filter fun y => G x y = true).card ≤ T.card / D :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact row x hx)
  have cd (y) (hy : y ∈ T) : (S.filter fun x => G x y = true).card ≤ S.card / D :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact col y hy)
  have avail (U : Finset (Fin m ⊕ Fin n)) (hu : ∀ u ∈ U, u ∈ good) (hU : U.card ≤ F) :
      ∃ k, P k U := by
    obtain ⟨R',rs,rl,rk,rn⟩ := trim R rsize U hU
      (fun u x => (underlyingGraph G).Adj u (.inl x)) (by
        rintro (x|y) h i
        · exact ⟨∅, by simp, fun z _ h' => absurd h' (adj_ll G x z)⟩
        · exact ⟨_, cd y (hu _ h), fun z hz e =>
            mem_filter.mpr ⟨hR i hz, (adj_rl G z y).mp e⟩⟩)
    obtain ⟨C',cs,cl,ck,cn⟩ := trim C csize U hU
      (fun u y => (underlyingGraph G).Adj u (.inr y)) (by
        rintro (x|y) h j
        · exact ⟨_, rd x (hu _ h), fun z hz e =>
            mem_filter.mpr ⟨hC j hz, (adj_lr G x z).mp e⟩⟩
        · exact ⟨∅, by simp, fun z _ h' => absurd h' (adj_rr G y z)⟩)
    obtain ⟨r,s,hr,hs,hw⟩ := hsingle m n t G R' C' ht rl cl
      (fun i j h x hx y hy => ro i j h x (rs i hx) y (rs j hy))
      (fun i j h x hx y hy => co i j h x (cs i hx) y (cs j hy))
      (by
        intro i j x hx
        have hsub : C' j ⊆ T := (cs j).trans (hC j)
        exact (Nat.mul_le_mul_left K ((card_le_card (filter_subset_filter _ hsub)).trans
          (rd x (hR i (rs i hx))))).trans (ck j))
      (by
        intro i j y hy
        have hsub : R' i ⊆ S := (rs i).trans (hR i)
        exact (Nat.mul_le_mul_left K ((card_le_card (filter_subset_filter _ hsub)).trans
          (cd y (hC j (cs j hy))))).trans (rk i)) hole
    refine ⟨(r,s),hr,hs,?_⟩
    intro i j
    obtain ⟨p,q,hp,hq,hpq⟩ := hw i j
    exact ⟨p,q,fun l => ⟨rs _ (hp l), rn _ _ (hp l)⟩,
      fun l => ⟨cs _ (hq l), cn _ _ (hq l)⟩, hpq⟩
  obtain ⟨k,hk⟩ := stable I _ P good (a+b) avail
  obtain ⟨_,_,hr,hs,_⟩ := hk ∅ (by simp) (by simp)
  apply avoid
  refine realize H G ha ⟨i₁,j₁,h₁⟩ h5 (fun i => R (k.1 i)) (fun j => C (k.2 j))
    (fun _ _ h => ro _ _ (hr h)) (fun _ _ h => co _ _ (hs h)) good
    (fun _ _ h => hR _ h) (fun _ _ h => hC _ h) ?_
  intro U hu hU i j
  obtain ⟨U',sub,_,_,hw⟩ := hk U hu hU
  obtain ⟨p,q,hp,hq,hpq⟩ := hw i j
  exact ⟨p,q,fun l => ⟨(hp l).1, fun u h => (hp l).2 u (sub h)⟩,
    fun l => ⟨(hq l).1, fun u h => (hq l).2 u (sub h)⟩, hpq⟩

end OMA.R_arxiv_2101_03537_R3_H1_R1
