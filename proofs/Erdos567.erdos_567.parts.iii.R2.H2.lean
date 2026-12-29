import OMAReductions.R_Erdos567_erdos_567_parts_iii_R2

-- Credit: @ordinarybob

/-!
# Ramsey size-linearity of `K₄*` against bipartite graphs (`Erdos567.erdos_567.parts.iii.R2.H2`)

We prove `OMA.R_Erdos567_erdos_567_parts_iii_R2.H2` (Bradač–Gishboliner–Sudakov, SIAM J. Discrete
Math. 38, 2024; arXiv:2202.10388, Theorem 1.3) with explicit constant `C₂ = 20000000`:
for every connected bipartite graph `H` on `n ≥ 2` vertices with `m = H.edgeSet.ncard` edges and
every graph `C` on `C₂ * m` vertices, either `K₄*` (`SimpleGraph.cycleGraph 5 ⊔ edge 0 2 ⊔ edge 1 3`)
embeds in `C` or `H` embeds in `Cᶜ`.

## Proof architecture

1. **`K₄*`-free structure & Kővári–Sós–Turán**: Any path `y - w - z` in `N_C(x)` whose endpoints
   `y ≠ z` have a third common neighbor `u ∉ {x, w}` spans `K₄*`. Hence every neighborhood in a
   `K₄*`-free graph is `C₄`-free, has at most `2 * |S| * √|S|` directed edges, and every vertex in a
   graph of max degree `≤ D` lies in at most `2 * D * √D` ordered triangles.
2. **Regularization**: Iterative deletion of vertices of degree `> 2 * d * log N` for at most `N / 2`
   steps yields an induced subset `U` of size `N' ≥ N / 4` with `Δ(C[U]) ≤ 2 * d(C[U]) * log N`.
3. **Greedy embeddings**: Highest-degree prefix selection plus unified greedy extension (general,
   degeneracy corollary, and two-phase bipartite greedy embedding), plus empty bipartite subgraph
   extraction for sparse bipartite pairs.
4. **Smooth Shearer (1983) + finite powerset deletion**: For triangle-free graphs, strong induction on
   `|U|` using the smooth convex decreasing function `f(x) = log (x + 10) / (4 * (x + 10))` yields
   `α(G[U]) ≥ |U| * f(d)`. Averaging over all `U ⊆ W` with binomial weights `p^|U| (1-p)^{|W|-|U|}`
   and deleting one vertex per triangle reduces bounded-triangle graphs to Shearer, giving
   `α(G[W]) ≥ (|W| / (80 * d₀)) * log (p * d₀)` whenever `p * d₀ ≥ 10`.
5. **Three-case dichotomy (Cases 1, 2, 3a, 3b)** on the regularized subgraph `C[U]` with
   `C₂ = 20000000`, closing every case cleanly with explicit constants.
-/

namespace OMA.P_Erdos567_erdos_567_parts_iii_R2_H2

open SimpleGraph Finset
open scoped Classical

private abbrev K4star : SimpleGraph (Fin 5) :=
  SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3

/- ### Section 1: Graph helpers on vertex subsets -/

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def degIn (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card

private noncomputable def sumDeg (G : SimpleGraph V) (U : Finset V) : ℕ :=
  ∑ v ∈ U, degIn G U v

private noncomputable def avgDeg (G : SimpleGraph V) (U : Finset V) : ℝ :=
  (sumDeg G U : ℝ) / (U.card : ℝ)

private def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

private def EmbedsSub {n : ℕ} (H : SimpleGraph (Fin n)) (VH : Finset (Fin n))
    (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ σ : Fin n → V, Set.InjOn σ VH ∧ (∀ i ∈ VH, σ i ∈ U) ∧
    ∀ i ∈ VH, ∀ j ∈ VH, H.Adj i j → ¬ G.Adj (σ i) (σ j)

omit [Fintype V] [DecidableEq V] in
private lemma isContained_compl_of_embedsSub {n : ℕ} {H : SimpleGraph (Fin n)}
    {G : SimpleGraph V} {U : Finset V} (h : EmbedsSub H Finset.univ G U) :
    H.IsContained Gᶜ := by
  obtain ⟨σ, hinj, _, hadj⟩ := h
  have hinj' : Function.Injective σ := fun a b hab =>
    hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
  refine ⟨⟨⟨σ, ?_⟩, hinj'⟩⟩
  intro a b hab
  exact ⟨hinj'.ne (H.ne_of_adj hab), hadj a (Finset.mem_univ a) b (Finset.mem_univ b) hab⟩

omit [Fintype V] [DecidableEq V] in
private lemma embedsSub_mono {n : ℕ} {H : SimpleGraph (Fin n)} {VH : Finset (Fin n)}
    {G : SimpleGraph V} {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂)
    (h : EmbedsSub H VH G U₁) : EmbedsSub H VH G U₂ := by
  obtain ⟨σ, hinj, hmem, hadj⟩ := h
  exact ⟨σ, hinj, fun i hi => hsub (hmem i hi), hadj⟩

omit [Fintype V] [DecidableEq V] in
private lemma embedsSub_of_indep_into {n : ℕ} {H : SimpleGraph (Fin n)} {VH : Finset (Fin n)}
    {G : SimpleGraph V} {U I : Finset V} (hU : U.Nonempty) (hind : IsIndep G I)
    (hcard : VH.card ≤ I.card) : EmbedsSub H VH G I := by
  obtain ⟨v₀, _⟩ := hU
  let eH : VH ≃ Fin VH.card := VH.equivFin
  let eI : I ≃ Fin I.card := I.equivFin
  let σ : Fin n → V := fun i =>
    if hi : i ∈ VH then (eI.symm (Fin.castLE hcard (eH ⟨i, hi⟩))).1 else v₀
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [σ, mem_coe.mp ha, mem_coe.mp hb, ↓reduceDIte] at hab
    have h1 := eI.symm.injective (Subtype.ext hab)
    have h2 : eH ⟨a, mem_coe.mp ha⟩ = eH ⟨b, mem_coe.mp hb⟩ := Fin.castLE_injective hcard h1
    exact congrArg Subtype.val (eH.injective h2)
  · intro i hi
    simp only [σ, hi, ↓reduceDIte]
    exact (eI.symm _).2
  · intro i hi j hj _
    simp only [σ, hi, hj, ↓reduceDIte]
    exact hind _ (eI.symm _).2 _ (eI.symm _).2

omit [Fintype V] in
private lemma embedsSub_of_indep {n : ℕ} {H : SimpleGraph (Fin n)} {VH : Finset (Fin n)}
    {G : SimpleGraph V} {U I : Finset V} (hU : U.Nonempty) (hIU : I ⊆ U) (hind : IsIndep G I)
    (hcard : VH.card ≤ I.card) : EmbedsSub H VH G U :=
  embedsSub_mono hIU (embedsSub_of_indep_into hU hind hcard)

private lemma card_filter_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] [DecidablePred fun p : α × β => P p.1 p.2] :
    ((A ×ˢ B).filter fun p => P p.1 p.2).card = ∑ a ∈ A, (B.filter (P a)).card := by
  have heq : (A ×ˢ B).filter (fun p => P p.1 p.2) =
      A.biUnion fun a => (B.filter (P a)).map
        ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_map]
    constructor
    · rintro ⟨⟨ha, hb⟩, hP⟩
      exact ⟨a, ha, b, ⟨hb, hP⟩, rfl⟩
    · rintro ⟨a', ha', b', ⟨hb', hP⟩, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      exact ⟨⟨ha', hb'⟩, hP⟩
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun a _ => card_map _
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rw [mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hmk⟩ := hp2
      exact hne (Prod.mk.inj hmk).1.symm

private lemma card_filter_product_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] [∀ b a, Decidable (P a b)] :
    ∑ a ∈ A, (B.filter (P a)).card = ∑ b ∈ B, (A.filter (fun a => P a b)).card := by
  rw [← card_filter_product A B P, ← card_filter_product B A (fun b a => P a b)]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma degIn_le_card (G : SimpleGraph V) (U : Finset V) (v : V) :
    degIn G U v ≤ U.card :=
  card_le_card (filter_subset _ _)

omit [Fintype V] in
private lemma degIn_lt_card (G : SimpleGraph V) (U : Finset V) {v : V} (hv : v ∈ U) :
    degIn G U v < U.card := by
  unfold degIn
  have hsub : U.filter (G.Adj v) ⊆ U.erase v := by
    intro w hw
    rw [mem_filter] at hw
    exact mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
  have hle := card_le_card hsub
  have her : (U.erase v).card + 1 = U.card := card_erase_add_one hv
  omega

omit [Fintype V] [DecidableEq V] in
private lemma degIn_mono (G : SimpleGraph V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) (v : V) :
    degIn G U₁ v ≤ degIn G U₂ v :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
private lemma sumDeg_eq_card_pairs (G : SimpleGraph V) (U : Finset V) :
    sumDeg G U = ((U ×ˢ U).filter fun p => G.Adj p.1 p.2).card :=
  (card_filter_product U U G.Adj).symm

omit [Fintype V] in
private lemma sumDeg_mono (G : SimpleGraph V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    sumDeg G U₁ ≤ sumDeg G U₂ := by
  rw [sumDeg_eq_card_pairs, sumDeg_eq_card_pairs]
  exact card_le_card (filter_subset_filter _ (product_subset_product h h))

omit [Fintype V] in
private lemma sumDeg_le_card_mul (G : SimpleGraph V) (U : Finset V) :
    sumDeg G U ≤ U.card * (U.card - 1) := by
  unfold sumDeg
  calc ∑ v ∈ U, degIn G U v ≤ ∑ _v ∈ U, (U.card - 1) :=
        sum_le_sum fun v hv => Nat.le_sub_one_of_lt (degIn_lt_card G U hv)
    _ = U.card * (U.card - 1) := by simp

omit [Fintype V] in
private lemma sumDeg_erase (G : SimpleGraph V) (U : Finset V) {v : V} (hv : v ∈ U) :
    sumDeg G (U.erase v) + 2 * degIn G U v = sumDeg G U := by
  unfold sumDeg
  have hsplit : ∑ u ∈ U, degIn G U u = degIn G U v + ∑ u ∈ U.erase v, degIn G U u :=
    (add_sum_erase U (degIn G U) hv).symm
  have hdiff : ∀ u ∈ U.erase v,
      degIn G U u = degIn G (U.erase v) u + if G.Adj u v then 1 else 0 := by
    intro u _
    unfold degIn
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hv_mem : v ∈ U.filter (G.Adj u) := mem_filter.mpr ⟨hv, hadj⟩
      have her : (U.filter (G.Adj u)).erase v = (U.erase v).filter (G.Adj u) := by
        ext w; simp only [mem_erase, mem_filter]; tauto
      rw [← her, card_erase_add_one hv_mem]
    · simp only [hadj, ↓reduceIte, add_zero]
      congr 1
      ext w
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hwU, huw⟩
        exact ⟨⟨fun h => hadj (h ▸ huw), hwU⟩, huw⟩
      · rintro ⟨⟨_, hwU⟩, huw⟩
        exact ⟨hwU, huw⟩
  have hsum_er : ∑ u ∈ U.erase v, degIn G U u =
      (∑ u ∈ U.erase v, degIn G (U.erase v) u) +
      (∑ u ∈ U.erase v, if G.Adj u v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hdiff
  have hind_eq : (∑ u ∈ U.erase v, if G.Adj u v then 1 else 0) = degIn G U v := by
    rw [Finset.sum_boole, Nat.cast_id]
    unfold degIn
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, huU⟩, huv⟩
      exact ⟨huU, huv.symm⟩
    · rintro ⟨huU, hvu⟩
      exact ⟨⟨(G.ne_of_adj hvu).symm, huU⟩, hvu.symm⟩
  omega

private lemma even_sumDeg (G : SimpleGraph V) (U : Finset V) : Even (sumDeg G U) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp [sumDeg]⟩
  | @insert v U' hv ih =>
    have hstep := sumDeg_erase G (insert v U') (mem_insert_self v U')
    rw [erase_insert hv] at hstep
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + degIn G (insert v U') v, by omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma avgDeg_nonneg (G : SimpleGraph V) (U : Finset V) : 0 ≤ avgDeg G U := by
  unfold avgDeg
  positivity

private lemma avgDeg_le_card_sub_one (G : SimpleGraph V) (U : Finset V) (hU : 1 ≤ U.card) :
    avgDeg G U ≤ (U.card : ℝ) - 1 := by
  unfold avgDeg
  have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  rw [div_le_iff₀ hpos]
  have hle : (sumDeg G U : ℝ) ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) := by
    have hnat := sumDeg_le_card_mul G U
    have hsub : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by rw [Nat.cast_sub hU, Nat.cast_one]
    rw [← hsub]
    exact_mod_cast hnat
  linarith

omit [Fintype V] in
private lemma greedy_indep_of_max_deg (G : SimpleGraph V) {S : Finset V} {D k : ℕ}
    (hdeg : ∀ u ∈ S, degIn G S u ≤ D)
    (hsize : k * (D + 1) ≤ S.card + D) :
    ∃ I ⊆ S, I.card = k ∧ IsIndep G I := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset S, rfl, by simp [IsIndep]⟩
  | succ k ih =>
    have hSpos : 0 < S.card := by nlinarith
    obtain ⟨u, huS⟩ := card_pos.mp hSpos
    let rem : Finset V := (S.erase u) \ (S.filter (G.Adj u))
    have hrem_sub : rem ⊆ S := Subset.trans sdiff_subset (erase_subset u S)
    have hrem_card : S.card ≤ rem.card + (D + 1) := by
      have h1 : (S.erase u).card ≤ rem.card + (S.filter (G.Adj u)).card :=
        card_le_card_sdiff_add_card
      have h2 : (S.erase u).card + 1 = S.card := card_erase_add_one huS
      have h3 : (S.filter (G.Adj u)).card ≤ D := hdeg u huS
      omega
    have hrem_deg : ∀ w ∈ rem, degIn G rem w ≤ D := fun w hw =>
      le_trans (degIn_mono G hrem_sub w) (hdeg w (hrem_sub hw))
    have hrem_size : k * (D + 1) ≤ rem.card + D := by nlinarith
    obtain ⟨I, hIsub, hIcard, hIind⟩ := ih hrem_deg hrem_size
    have hu_not_I : u ∉ I := fun huI =>
      (mem_erase.mp (mem_sdiff.mp (hIsub huI)).1).1 rfl
    refine ⟨insert u I, insert_subset huS (hIsub.trans hrem_sub), ?_, ?_⟩
    · rw [card_insert_of_notMem hu_not_I, hIcard]
    · intro x hx y hy hadj
      rcases mem_insert.mp hx with rfl | hxI <;> rcases mem_insert.mp hy with rfl | hyI
      · exact G.ne_of_adj hadj rfl
      · exact (mem_sdiff.mp (hIsub hyI)).2 (mem_filter.mpr ⟨hrem_sub (hIsub hyI), hadj⟩)
      · exact (mem_sdiff.mp (hIsub hxI)).2 (mem_filter.mpr ⟨hrem_sub (hIsub hxI), hadj.symm⟩)
      · exact hIind x hxI y hyI hadj

private lemma indep_of_sumDeg_lt (G : SimpleGraph V) (U : Finset V) (hsum : sumDeg G U < U.card) :
    ∃ I ⊆ U, IsIndep G I ∧ U.card ≤ 2 * I.card := by
  have haux : ∀ k : ℕ, ∀ S : Finset V, sumDeg G S ≤ 2 * k →
      ∃ I ⊆ S, IsIndep G I ∧ S.card ≤ I.card + k := by
    intro k
    induction k with
    | zero =>
      intro S hS
      refine ⟨S, Subset.refl S, ?_, by omega⟩
      intro x hx y hy hadj
      have hpos : 0 < degIn G S x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩⟩
      have hle : degIn G S x ≤ sumDeg G S := single_le_sum (fun _ _ => Nat.zero_le _) hx
      omega
    | succ k ih =>
      intro S hS
      by_cases hind : IsIndep G S
      · exact ⟨S, Subset.refl S, hind, by omega⟩
      · unfold IsIndep at hind
        push Not at hind
        obtain ⟨u, huS, v, hvS, huv⟩ := hind
        have hdu : 1 ≤ degIn G S u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvS, huv⟩⟩
        have hstep := sumDeg_erase G S huS
        have hS' : sumDeg G (S.erase u) ≤ 2 * k := by omega
        obtain ⟨I, hIsub, hIind, hIcard⟩ := ih (S.erase u) hS'
        have her : (S.erase u).card + 1 = S.card := card_erase_add_one huS
        exact ⟨I, hIsub.trans (erase_subset u S), hIind, by omega⟩
  obtain ⟨r, hr⟩ := even_sumDeg G U
  obtain ⟨I, hIsub, hIind, hIcard⟩ := haux r U (by omega)
  exact ⟨I, hIsub, hIind, by omega⟩

private lemma cauchy_schwarz_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := f)

private lemma exists_high_deg_prefix {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∀ k ≤ S.card, ∃ A ⊆ S, A.card = k ∧ ∀ a ∈ A, ∀ x ∈ S \ A, f x ≤ f a := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, empty_subset S, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨A, hAS, hAcard, hAmax⟩ := ih (by omega)
    have hrem_ne : (S \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hAS]
      omega
    obtain ⟨v, hv_mem, hv_max⟩ := exists_max_image (S \ A) f hrem_ne
    have hvS : v ∈ S := (mem_sdiff.mp hv_mem).1
    have hvnotA : v ∉ A := (mem_sdiff.mp hv_mem).2
    refine ⟨insert v A, insert_subset hvS hAS, ?_, ?_⟩
    · rw [card_insert_of_notMem hvnotA, hAcard]
    · intro a ha x hx
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hxnot : x ∉ insert v A := (mem_sdiff.mp hx).2
      have hxnotA : x ∉ A := fun h => hxnot (mem_insert_of_mem h)
      have hx_rem : x ∈ S \ A := mem_sdiff.mpr ⟨hxS, hxnotA⟩
      rcases mem_insert.mp ha with rfl | haA
      · exact hv_max x hx_rem
      · exact hAmax a haA x hx_rem

private lemma deg_le_of_not_mem_prefix {α : Type*} [DecidableEq α] {S A : Finset α} {f : α → ℕ}
    (hAS : A ⊆ S) (hAmax : ∀ a ∈ A, ∀ x ∈ S \ A, f x ≤ f a) {x : α} (hx : x ∈ S \ A) :
    (A.card + 1) * f x ≤ ∑ s ∈ S, f s := by
  have hxS : x ∈ S := (mem_sdiff.mp hx).1
  have hxnotA : x ∉ A := (mem_sdiff.mp hx).2
  have h1 : A.card * f x ≤ ∑ a ∈ A, f a := by
    calc A.card * f x = ∑ _a ∈ A, f x := by simp
      _ ≤ ∑ a ∈ A, f a := sum_le_sum fun a ha => hAmax a ha x hx
  have h2 : ∑ a ∈ insert x A, f a ≤ ∑ s ∈ S, f s :=
    sum_le_sum_of_subset (insert_subset hxS hAS)
  rw [sum_insert hxnotA] at h2
  nlinarith

omit [Fintype V] in
private lemma markov_low_deg (G : SimpleGraph V) (U : Finset V) :
    let W := U.filter fun v => (degIn G U v : ℝ) ≤ 2 * avgDeg G U
    (U.card : ℝ) / 2 ≤ (W.card : ℝ) := by
  intro W
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · simp [W, h0]
  · have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hpos
    let B := U \ W
    have hB_gt : ∀ v ∈ B, 2 * avgDeg G U < (degIn G U v : ℝ) := by
      intro v hv
      have hvU := (mem_sdiff.mp hv).1
      have hvW := (mem_sdiff.mp hv).2
      simp only [W, mem_filter] at hvW
      push Not at hvW
      exact hvW hvU
    have hsum_B : (B.card : ℝ) * (2 * avgDeg G U) ≤ (sumDeg G U : ℝ) := by
      calc (B.card : ℝ) * (2 * avgDeg G U)
          = ∑ _v ∈ B, (2 * avgDeg G U) := by simp
        _ ≤ ∑ v ∈ B, (degIn G U v : ℝ) := sum_le_sum fun v hv => le_of_lt (hB_gt v hv)
        _ ≤ ∑ v ∈ U, (degIn G U v : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ = (sumDeg G U : ℝ) := by unfold sumDeg; push_cast; rfl
    have hB_le : (B.card : ℝ) ≤ (U.card : ℝ) / 2 := by
      by_cases hd0 : avgDeg G U = 0
      · have hB0 : B = ∅ := by
          by_contra hne
          obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hne
          have h1 := hB_gt v hv
          rw [hd0, mul_zero] at h1
          have h2 : (degIn G U v : ℝ) ≤ (sumDeg G U : ℝ) := by
            exact_mod_cast single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hv).1
          have hsum0 : (sumDeg G U : ℝ) = 0 := by
            unfold avgDeg at hd0
            exact (div_eq_zero_iff.mp hd0).resolve_right (ne_of_gt hUpos)
          linarith
        simp [hB0]; positivity
      · have hd_pos : 0 < avgDeg G U := lt_of_le_of_ne (avgDeg_nonneg G U) (Ne.symm hd0)
        have hsum_eq : (sumDeg G U : ℝ) = avgDeg G U * (U.card : ℝ) := by
          unfold avgDeg
          exact (div_mul_cancel₀ _ (ne_of_gt hUpos)).symm
        rw [hsum_eq] at hsum_B
        nlinarith
    have hsplit : (W.card : ℝ) + (B.card : ℝ) = (U.card : ℝ) := by
      have h1 : W.card + B.card = U.card := by
        dsimp only [B, W]
        rw [card_sdiff_of_subset (filter_subset _ _)]
        have := card_le_card (filter_subset (fun v => (degIn G U v : ℝ) ≤ 2 * avgDeg G U) U)
        omega
      exact_mod_cast h1
    linarith

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma bipartite_side_sum_eq_edges {n : ℕ} (H : SimpleGraph (Fin n))
    (col : H.Coloring (Fin 2)) :
    let A := Finset.univ.filter fun i : Fin n => col i = 0
    let B := Finset.univ.filter fun i : Fin n => col i = 1
    (∑ a ∈ A, H.degree a) = H.edgeSet.ncard ∧ (∑ b ∈ B, H.degree b) = H.edgeSet.ncard := by
  intro A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h0 : col i = 0 := (mem_filter.mp hiA).2
    have h1 : col i = 1 := (mem_filter.mp hiB).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (col i)
  have htot : (∑ a ∈ A, H.degree a) + (∑ b ∈ B, H.degree b) = 2 * H.edgeSet.ncard := by
    rw [← sum_union hdisj, hunion, H.sum_degrees_eq_twice_card_edges,
      SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hdegA : ∀ a ∈ A, H.degree a = (B.filter (H.Adj a)).card := by
    intro a ha
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext b
    simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and, B]
    constructor
    · intro hab
      have hne : col a ≠ col b := col.valid hab
      have ha0 : col a = 0 := (mem_filter.mp ha).2
      have hb1 : col b = 1 := by
        rcases fin2_eq_zero_or_one (col b) with h | h
        · exact absurd (ha0.trans h.symm) hne
        · exact h
      exact ⟨hb1, hab⟩
    · exact fun h => h.2
  have hdegB : ∀ b ∈ B, H.degree b = (A.filter (H.Adj b)).card := by
    intro b hb
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext a
    simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and, A]
    constructor
    · intro hba
      have hne : col b ≠ col a := col.valid hba
      have hb1 : col b = 1 := (mem_filter.mp hb).2
      have ha0 : col a = 0 := by
        rcases fin2_eq_zero_or_one (col a) with h | h
        · exact h
        · exact absurd (hb1.trans h.symm) hne
      exact ⟨ha0, hba⟩
    · exact fun h => h.2
  have heq : (∑ a ∈ A, H.degree a) = ∑ b ∈ B, H.degree b := by
    rw [sum_congr rfl hdegA, sum_congr rfl hdegB, card_filter_product_swap A B H.Adj]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    ext a
    simp only [mem_filter, H.adj_comm]
  omega

end GraphHelpers

/- ### Section 2: `K₄*`-free structure and Kővári–Sós–Turán bounds -/

section K4StarAndKST

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A path `y - w - z` in `N_G(x)` together with another common neighbor `u ∉ {x, w}` of `y, z`
yields a copy of `K₄*` in `G`. -/
private lemma K4star_of_path2_and_common {G : SimpleGraph V} {x y z w u : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hwy : G.Adj w y) (hwz : G.Adj w z)
    (huy : G.Adj u y) (huz : G.Adj u z)
    (hyz : y ≠ z) (hux : u ≠ x) (huw : u ≠ w) :
    K4star.IsContained G := by
  let f : Fin 5 → V := ![y, w, x, z, u]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact False.elim (G.ne_of_adj hwy hij.symm)
      | exact False.elim (G.ne_of_adj hxy hij.symm)
      | exact False.elim (hyz hij)
      | exact False.elim (G.ne_of_adj huy hij.symm)
      | exact False.elim (G.ne_of_adj hwy hij)
      | exact False.elim (G.ne_of_adj hxw hij.symm)
      | exact False.elim (G.ne_of_adj hwz hij)
      | exact False.elim (huw hij.symm)
      | exact False.elim (G.ne_of_adj hxy hij)
      | exact False.elim (G.ne_of_adj hxw hij)
      | exact False.elim (G.ne_of_adj hxz hij)
      | exact False.elim (hux hij.symm)
      | exact False.elim (hyz hij.symm)
      | exact False.elim (G.ne_of_adj hwz hij.symm)
      | exact False.elim (G.ne_of_adj hxz hij.symm)
      | exact False.elim (G.ne_of_adj huz hij.symm)
      | exact False.elim (G.ne_of_adj huy hij)
      | exact False.elim (huw hij)
      | exact False.elim (hux hij)
      | exact False.elim (G.ne_of_adj huz hij)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [K4star, SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj,
      SimpleGraph.edge_adj] at hij
  all_goals first
    | (dsimp [f]; exact hwy.symm)
    | (dsimp [f]; exact hxy.symm)
    | (dsimp [f]; exact huy.symm)
    | (dsimp [f]; exact hwy)
    | (dsimp [f]; exact hxw.symm)
    | (dsimp [f]; exact hwz)
    | (dsimp [f]; exact hxy)
    | (dsimp [f]; exact hxw)
    | (dsimp [f]; exact hxz)
    | (dsimp [f]; exact hwz.symm)
    | (dsimp [f]; exact hxz.symm)
    | (dsimp [f]; exact huz.symm)
    | (dsimp [f]; exact huy)
    | (dsimp [f]; exact huz)
    | (exfalso; revert hij; decide)

omit [Fintype V] [DecidableEq V] in
/-- In a `K₄*`-free graph, any subset of a vertex's neighborhood is `C₄`-free. -/
private lemma C4_free_nhbd_sub {G : SimpleGraph V} (hno : ¬ K4star.IsContained G)
    {x : V} {S : Finset V} (hsub : ∀ v ∈ S, G.Adj x v)
    {y z : V} (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z) :
    (S.filter fun w => G.Adj w y ∧ G.Adj w z).card ≤ 1 := by
  by_contra hgt
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ :=
    one_lt_card.mp (by omega : 1 < (S.filter fun w => G.Adj w y ∧ G.Adj w z).card)
  rw [mem_filter] at hw₁ hw₂
  have hw₂x : w₂ ≠ x := (G.ne_of_adj (hsub w₂ hw₂.1)).symm
  exact hno (K4star_of_path2_and_common (hsub y hy) (hsub z hz) (hsub w₁ hw₁.1)
    hw₁.2.1 hw₁.2.2 hw₂.2.1 hw₂.2.2 hyz hw₂x hwne.symm)

omit [Fintype V] in
/-- Kővári–Sós–Turán: any `C₄`-free subset `S` satisfies `sumDeg G S ≤ 2 * |S| * √|S|`. -/
private lemma sumDeg_le_of_C4_free {G : SimpleGraph V} {S : Finset V}
    (hC4 : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → (S.filter fun w => G.Adj w y ∧ G.Adj w z).card ≤ 1) :
    (sumDeg G S : ℝ) ≤ 2 * (S.card : ℝ) * Real.sqrt (S.card : ℝ) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hS0 : S = ∅ := card_eq_zero.mp h0
    simp [hS0, sumDeg]
  · let P2 := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hP2_card : P2.card = S.card * (S.card - 1) := by
      dsimp only [P2]
      rw [card_filter_product S S (fun a b => a ≠ b)]
      calc ∑ y ∈ S, (S.filter (fun z => y ≠ z)).card
          = ∑ y ∈ S, (S.erase y).card := by
              refine sum_congr rfl fun y _ => ?_
              congr 1; ext z; simp only [mem_filter, mem_erase]; tauto
        _ = ∑ _y ∈ S, (S.card - 1) := sum_congr rfl fun y hy => by
              have := card_erase_add_one hy; omega
        _ = S.card * (S.card - 1) := by simp
    have hcount : ∑ w ∈ S, degIn G S w * (degIn G S w - 1) ≤ S.card * (S.card - 1) := by
      have h1 : ∀ w ∈ S, degIn G S w * (degIn G S w - 1) =
          (P2.filter fun p => G.Adj w p.1 ∧ G.Adj w p.2).card := by
        intro w _
        let Nw := S.filter (G.Adj w)
        have hNw : Nw.card = degIn G S w := rfl
        have heq : P2.filter (fun p => G.Adj w p.1 ∧ G.Adj w p.2) =
            (Nw ×ˢ Nw).filter fun p => p.1 ≠ p.2 := by
          ext ⟨y, z⟩
          simp only [P2, Nw, mem_filter, mem_product]
          tauto
        rw [heq, card_filter_product Nw Nw (fun a b => a ≠ b)]
        calc degIn G S w * (degIn G S w - 1)
            = Nw.card * (Nw.card - 1) := by rw [hNw]
          _ = ∑ _y ∈ Nw, (Nw.card - 1) := by simp
          _ = ∑ y ∈ Nw, (Nw.erase y).card := sum_congr rfl fun y hy => by
                have := card_erase_add_one hy; omega
          _ = ∑ y ∈ Nw, (Nw.filter (fun z => y ≠ z)).card := by
                refine sum_congr rfl fun y _ => ?_
                congr 1; ext z; simp only [mem_filter, mem_erase]; tauto
      rw [sum_congr rfl h1, card_filter_product_swap S P2 (fun w p => G.Adj w p.1 ∧ G.Adj w p.2)]
      calc ∑ p ∈ P2, (S.filter fun w => G.Adj w p.1 ∧ G.Adj w p.2).card
          ≤ ∑ _p ∈ P2, 1 := by
            refine sum_le_sum fun p hp => ?_
            simp only [P2, mem_filter, mem_product] at hp
            exact hC4 p.1 hp.1.1 p.2 hp.1.2 hp.2
        _ = P2.card := by simp
        _ = S.card * (S.card - 1) := hP2_card
    have hsq : ∑ w ∈ S, (degIn G S w : ℝ) ^ 2 ≤
        (S.card : ℝ) ^ 2 + (sumDeg G S : ℝ) := by
      have h1 : ∑ w ∈ S, ((degIn G S w : ℝ) ^ 2 - (degIn G S w : ℝ)) ≤
          (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have hnat : ∀ w ∈ S, ((degIn G S w * (degIn G S w - 1) : ℕ) : ℝ) =
            (degIn G S w : ℝ) ^ 2 - (degIn G S w : ℝ) := by
          intro w _
          rcases Nat.eq_zero_or_pos (degIn G S w) with h0' | hp'
          · simp [h0']
          · push_cast [Nat.cast_sub hp']; ring
        have hcast : (∑ w ∈ S, ((degIn G S w * (degIn G S w - 1) : ℕ) : ℝ)) ≤
            ((S.card * (S.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hcount
        rw [sum_congr rfl hnat] at hcast
        have hsub : ((S.card * (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          push_cast [Nat.cast_sub hpos]; rfl
        linarith
      rw [sum_sub_distrib] at h1
      have hsumR : ∑ w ∈ S, (degIn G S w : ℝ) = (sumDeg G S : ℝ) := by
        unfold sumDeg; push_cast; rfl
      have hs0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcs := cauchy_schwarz_real S (fun w => (degIn G S w : ℝ))
    have hsumR : ∑ w ∈ S, (degIn G S w : ℝ) = (sumDeg G S : ℝ) := by
      unfold sumDeg; push_cast; rfl
    rw [hsumR] at hcs
    set s : ℝ := (S.card : ℝ)
    set D : ℝ := (sumDeg G S : ℝ)
    have hs1 : 1 ≤ s := by dsimp only [s]; exact_mod_cast (by omega : 1 ≤ S.card)
    have hsqD : D ^ 2 ≤ s ^ 3 + s * D := by nlinarith
    have hsqrt_ge1 : 1 ≤ Real.sqrt s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hs1
    have hsqrt_le : Real.sqrt s ≤ s := by
      have : s ≤ s ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff).mpr ⟨by linarith, this⟩
    have hsq_sqrt : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    by_contra hgt
    push Not at hgt
    have h1 : 2 * s * Real.sqrt s < D := hgt
    have h2 : D - s > 2 * s * Real.sqrt s - s := by linarith
    have h3 : 2 * s * Real.sqrt s - s ≥ s := by nlinarith
    have h4 : D * (D - s) > (2 * s * Real.sqrt s) * (2 * s * Real.sqrt s - s) := by nlinarith
    have h5 : (2 * s * Real.sqrt s) * (2 * s * Real.sqrt s - s) =
        4 * s ^ 3 - 2 * s ^ 2 * Real.sqrt s := by nlinarith [hsq_sqrt]
    have h6 : 2 * s ^ 2 * Real.sqrt s ≤ 2 * s ^ 3 := by nlinarith
    nlinarith

/-- Triangle set of `G` inside `W`. -/
private noncomputable def triSet (G : SimpleGraph V) (W : Finset V) : Finset (Finset V) :=
  (W.powersetCard 3).filter fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b

/-- Bound on triangles in a `K₄*`-free induced subgraph `G[W]` of maximum degree `≤ D`. -/
private lemma triSet_card_le_of_no_K4star {G : SimpleGraph V} (hno : ¬ K4star.IsContained G)
    {W : Finset V} {D : ℝ} (hD0 : 0 ≤ D)
    (hmax : ∀ x ∈ W, (degIn G W x : ℝ) ≤ D) :
    ((triSet G W).card : ℝ) ≤ 2 * (W.card : ℝ) * D * Real.sqrt D := by
  let ordTri := ((W ×ˢ W) ×ˢ W).filter fun q =>
    G.Adj q.1.1 q.1.2 ∧ G.Adj q.1.1 q.2 ∧ G.Adj q.1.2 q.2
  have hle_ord : (triSet G W).card ≤ ordTri.card := by
    refine Finset.card_le_card_of_surjOn (fun q => {q.1.1, q.1.2, q.2}) ?_
    intro t ht
    rw [mem_coe, triSet, mem_filter, mem_powersetCard] at ht
    obtain ⟨⟨htW, ht3⟩, hadj⟩ := ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht3
    have ha : a ∈ W := htW (mem_insert_self a _)
    have hb : b ∈ W := htW (mem_insert_of_mem (mem_insert_self b _))
    have hc : c ∈ W := htW (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
    refine ⟨((a, b), c), ?_, rfl⟩
    simp only [ordTri, mem_coe, mem_filter, mem_product]
    exact ⟨⟨⟨ha, hb⟩, hc⟩,
      hadj a (by simp) b (by simp) hab,
      hadj a (by simp) c (by simp) hac,
      hadj b (by simp) c (by simp) hbc⟩
  have hord_sum : ordTri.card = ∑ x ∈ W, sumDeg G (W.filter (G.Adj x)) := by
    have h1 : ordTri.card = ∑ x ∈ W,
        (((W ×ˢ W).filter fun p => G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2)).card := by
      have heq : ordTri = W.biUnion fun x =>
          ((W ×ˢ W).filter fun p => G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2).map
            ⟨fun p => ((x, p.1), p.2), fun p₁ p₂ h => by
              have h1 := Prod.mk.inj h
              have h2 := Prod.mk.inj h1.1
              exact Prod.ext h2.2 h1.2⟩ := by
        ext ⟨⟨x, y⟩, z⟩
        simp only [ordTri, mem_filter, mem_product, mem_biUnion, mem_map]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hz⟩, h1, h2, h3⟩
          exact ⟨x, hx, (y, z), ⟨⟨hy, hz⟩, h1, h2, h3⟩, rfl⟩
        · rintro ⟨x', hx', ⟨y', z'⟩, ⟨⟨hy', hz'⟩, h1, h2, h3⟩, hmk⟩
          have hm1 := Prod.mk.inj hmk
          have hm2 := Prod.mk.inj hm1.1
          rcases hm2 with ⟨rfl, rfl⟩
          rcases hm1.2 with rfl
          exact ⟨⟨⟨hx', hy'⟩, hz'⟩, h1, h2, h3⟩
      rw [heq, card_biUnion]
      · refine sum_congr rfl fun x _ => card_map _
      · intro x₁ _ x₂ _ hne
        exact Finset.disjoint_left.mpr fun q hq1 hq2 => by
          rw [mem_map] at hq1 hq2
          obtain ⟨_, _, rfl⟩ := hq1
          obtain ⟨_, _, hmk⟩ := hq2
          exact hne (Prod.mk.inj (Prod.mk.inj hmk).1).1.symm
    rw [h1]
    refine sum_congr rfl fun x _ => ?_
    rw [sumDeg_eq_card_pairs]
    congr 1
    ext ⟨y, z⟩
    simp only [mem_filter, mem_product]
    tauto
  calc ((triSet G W).card : ℝ)
      ≤ (ordTri.card : ℝ) := by exact_mod_cast hle_ord
    _ = ∑ x ∈ W, (sumDeg G (W.filter (G.Adj x)) : ℝ) := by rw [hord_sum]; push_cast; rfl
    _ ≤ ∑ _x ∈ W, (2 * D * Real.sqrt D) := by
        refine sum_le_sum fun x hx => ?_
        have hC4 : ∀ y ∈ W.filter (G.Adj x), ∀ z ∈ W.filter (G.Adj x), y ≠ z →
            ((W.filter (G.Adj x)).filter fun w => G.Adj w y ∧ G.Adj w z).card ≤ 1 :=
          fun y hy z hz hyz =>
            C4_free_nhbd_sub hno (x := x) (S := W.filter (G.Adj x))
              (fun v hv => (mem_filter.mp hv).2) hy hz hyz
        have hkst := sumDeg_le_of_C4_free hC4
        have hcard_le : ((W.filter (G.Adj x)).card : ℝ) ≤ D := hmax x hx
        have hsqrt_le : Real.sqrt ((W.filter (G.Adj x)).card : ℝ) ≤ Real.sqrt D :=
          Real.sqrt_le_sqrt hcard_le
        have hnn2 : 0 ≤ Real.sqrt ((W.filter (G.Adj x)).card : ℝ) := Real.sqrt_nonneg _
        have hprod : ((W.filter (G.Adj x)).card : ℝ) * Real.sqrt ((W.filter (G.Adj x)).card : ℝ) ≤
            D * Real.sqrt D := mul_le_mul hcard_le hsqrt_le hnn2 hD0
        have h2 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
        linarith
    _ = 2 * (W.card : ℝ) * D * Real.sqrt D := by simp; ring

end K4StarAndKST

/- ### Section 3: Analytic bounds, empty bipartite lemma, and regularization -/

section RegularizationAndBipartite

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private lemma two_mul_log_ten_gt_three : (3 : ℝ) < 2 * Real.log 10 := by
  linarith [log_ten_gt_two]

private lemma log_twenty_million_gt_sixteen : (16 : ℝ) < Real.log (20000000 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h16]
  have hpow : (Real.exp 1) ^ 16 < (2.8 : ℝ) ^ 16 :=
    pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hnum : (2.8 : ℝ) ^ 16 < 20000000 := by norm_num
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 1 (BGS): Sparse bipartite pair contains large empty bipartite subgraph. -/
private lemma greedy_empty_bipartite (G : SimpleGraph V) (X Y : Finset V) (r : ℕ)
    (he : ∑ y ∈ Y, (X.filter (G.Adj y)).card ≤ r * Y.card) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      X'.card = X.card / (r + 1) ∧ Y.card / (r + 1) ≤ Y'.card ∧
      ∀ x ∈ X', ∀ y ∈ Y', ¬ G.Adj x y := by
  let k := X.card / (r + 1)
  obtain ⟨A, hAX, hAcard, hAmax⟩ := exists_high_deg_prefix X (fun x => (Y.filter (G.Adj x)).card)
    (X.card - k) (Nat.sub_le X.card k)
  let X' := X \ A
  have hX'sub : X' ⊆ X := sdiff_subset
  have hX'card : X'.card = k := by
    have hle : k ≤ X.card := Nat.div_le_self X.card (r + 1)
    dsimp only [X']
    rw [card_sdiff_of_subset hAX, hAcard]
    exact Nat.sub_sub_self hle
  have hX'_le_A : ∀ x ∈ X', ∀ a ∈ A, (Y.filter (G.Adj x)).card ≤ (Y.filter (G.Adj a)).card :=
    fun x hx a ha => hAmax a ha x hx
  have heX : ∑ x ∈ X, (Y.filter (G.Adj x)).card ≤ r * Y.card := by
    have hsw := card_filter_product_swap X Y G.Adj
    have hsym : ∑ y ∈ Y, (X.filter fun x => G.Adj x y).card =
        ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
      refine sum_congr rfl fun y _ => ?_
      congr 1; ext x; simp only [mem_filter, G.adj_comm]
    omega
  have hX'_sum_bound : X.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card) ≤
      X'.card * (∑ x ∈ X, (Y.filter (G.Adj x)).card) := by
    have hsplit : ∑ x ∈ X, (Y.filter (G.Adj x)).card =
        (∑ x ∈ X', (Y.filter (G.Adj x)).card) + ∑ a ∈ A, (Y.filter (G.Adj a)).card := by
      have hu : X' ∪ A = X := sdiff_union_of_subset hAX
      have hd : Disjoint X' A := disjoint_sdiff_self_left
      rw [← hu, sum_union hd]
    have hcross : A.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card) ≤
        X'.card * (∑ a ∈ A, (Y.filter (G.Adj a)).card) := by
      calc A.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card)
          = ∑ _a ∈ A, ∑ x ∈ X', (Y.filter (G.Adj x)).card := by simp
        _ ≤ ∑ a ∈ A, ∑ _x ∈ X', (Y.filter (G.Adj a)).card :=
            sum_le_sum fun a ha => sum_le_sum fun x hx => hX'_le_A x hx a ha
        _ = ∑ a ∈ A, X'.card * (Y.filter (G.Adj a)).card := by simp
        _ = X'.card * (∑ a ∈ A, (Y.filter (G.Adj a)).card) := by rw [mul_sum]
    have hcard_sum : X'.card + A.card = X.card := by
      rw [hX'card, hAcard]
      have := Nat.div_le_self X.card (r + 1)
      dsimp only [k]
      omega
    rw [hsplit, ← hcard_sum]
    nlinarith
  have heX' : (r + 1) * (∑ x ∈ X', (Y.filter (G.Adj x)).card) ≤ r * Y.card := by
    rcases Nat.eq_zero_or_pos X.card with hX0 | hXpos
    · have hX'0 : X' = ∅ := card_eq_zero.mp (by rw [hX'card]; simp [k, hX0])
      simp [hX'0]
    · have hk_mul : (r + 1) * X'.card ≤ X.card := by
        rw [hX'card]; exact Nat.mul_div_le X.card (r + 1)
      have h1 : (r + 1) * X.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card) ≤
          X.card * (r * Y.card) := by
        calc (r + 1) * X.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card)
            = (r + 1) * (X.card * (∑ x ∈ X', (Y.filter (G.Adj x)).card)) := by ring
          _ ≤ (r + 1) * (X'.card * (∑ x ∈ X, (Y.filter (G.Adj x)).card)) :=
              Nat.mul_le_mul_left _ hX'_sum_bound
          _ = ((r + 1) * X'.card) * (∑ x ∈ X, (Y.filter (G.Adj x)).card) := by ring
          _ ≤ X.card * (r * Y.card) := Nat.mul_le_mul hk_mul heX
      exact Nat.le_of_mul_le_mul_left (by nlinarith) hXpos
  let Y' := Y.filter fun y => ∀ x ∈ X', ¬ G.Adj x y
  let Ybad := Y \ Y'
  have hbad_le : Ybad.card ≤ ∑ x ∈ X', (Y.filter (G.Adj x)).card := by
    have hsw := card_filter_product_swap X' Y G.Adj
    rw [hsw]
    calc Ybad.card = ∑ _y ∈ Ybad, 1 := by simp
      _ ≤ ∑ y ∈ Ybad, (X'.filter fun x => G.Adj x y).card := by
          refine sum_le_sum fun y hy => ?_
          have hyY := (mem_sdiff.mp hy).1
          have hnot := (mem_sdiff.mp hy).2
          simp only [Y', mem_filter] at hnot
          push Not at hnot
          obtain ⟨x, hxX', hxy⟩ := hnot hyY
          exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxX', hxy⟩⟩
      _ ≤ ∑ y ∈ Y, (X'.filter fun x => G.Adj x y).card := sum_le_sum_of_subset sdiff_subset
  have hY'_card : Y.card / (r + 1) ≤ Y'.card := by
    have hsplit : Y'.card + Ybad.card = Y.card := by
      dsimp only [Ybad, Y']
      rw [card_sdiff_of_subset (filter_subset _ _)]
      have := card_le_card (filter_subset (fun y => ∀ x ∈ X', ¬ G.Adj x y) Y)
      omega
    have h1 : (r + 1) * Ybad.card ≤ r * Y.card := le_trans (Nat.mul_le_mul_left _ hbad_le) heX'
    have h2 : Y.card ≤ (r + 1) * Y'.card := by nlinarith
    exact Nat.div_le_of_le_mul h2
  refine ⟨X', hX'sub, Y', filter_subset _ _, hX'card, hY'_card, ?_⟩
  intro x hx y hy
  exact (mem_filter.mp hy).2 x hx

/-- Lemma 2 (BGS): Every graph on `N ≥ 12` vertices has an induced subset `U` with `|U| ≥ N / 4`
and `∀ v ∈ U, deg_U(v) ≤ 2 * avgDeg(U) * log N`. -/
private lemma regularization (G : SimpleGraph V) (hN : 12 ≤ Fintype.card V) :
    ∃ U : Finset V,
      (Fintype.card V : ℝ) / 4 ≤ (U.card : ℝ) ∧
      ∀ v ∈ U, (degIn G U v : ℝ) ≤ 2 * avgDeg G U * Real.log (Fintype.card V : ℝ) := by
  let N := Fintype.card V
  let L := Real.log (N : ℝ)
  have hL1 : 1 < L := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    exact lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep : ∀ s : ℕ, s ≤ N / 2 →
      (∃ U : Finset V, N - s ≤ U.card ∧ ∀ v ∈ U, (degIn G U v : ℝ) ≤ 2 * avgDeg G U * L) ∨
      (∃ U : Finset V, U.card = N - s ∧
        avgDeg G U ≤ ((N : ℝ) - 1) * Real.exp (-((s : ℝ) * (3 * L) / (N : ℝ)))) := by
    intro s
    induction s with
    | zero =>
      intro _
      right
      refine ⟨Finset.univ, by simp [N], ?_⟩
      simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
      have h1 : 1 ≤ (Finset.univ : Finset V).card := by simp; omega
      simpa [N] using avgDeg_le_card_sub_one G Finset.univ h1
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨U, hUcard, hUdeg⟩ | ⟨U, hUcard, hUavg⟩
      · exact Or.inl ⟨U, by omega, hUdeg⟩
      · by_cases hgood : ∀ v ∈ U, (degIn G U v : ℝ) ≤ 2 * avgDeg G U * L
        · exact Or.inl ⟨U, by omega, hgood⟩
        · push Not at hgood
          obtain ⟨v, hvU, hvdeg⟩ := hgood
          right
          let U' := U.erase v
          have hU'card : U'.card = N - (s + 1) := by
            have := card_erase_add_one hvU
            dsimp only [U']
            omega
          have hU'pos : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast (by omega : 0 < U'.card)
          have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
          have hU'eq : (U'.card : ℝ) = (U.card : ℝ) - 1 := by
            have : U'.card + 1 = U.card := card_erase_add_one hvU
            have hcast : (U'.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast this
            linarith
          have hsum_er : (sumDeg G U' : ℝ) = (sumDeg G U : ℝ) - 2 * (degIn G U v : ℝ) := by
            have := sumDeg_erase G U hvU
            have hcast : (sumDeg G U' : ℝ) + 2 * (degIn G U v : ℝ) = (sumDeg G U : ℝ) := by
              exact_mod_cast this
            linarith
          have hd_pos : 0 ≤ avgDeg G U := avgDeg_nonneg G U
          have hsum_eq : (sumDeg G U : ℝ) = avgDeg G U * (U.card : ℝ) := by
            unfold avgDeg; exact (div_mul_cancel₀ _ (ne_of_gt hUpos)).symm
          have hU'_lt_N : (U'.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : U'.card ≤ N)
          have hfactor_le : 3 * L / (N : ℝ) ≤ (4 * L - 1) / (U'.card : ℝ) := by
            rw [div_le_div_iff₀ hNpos hU'pos]
            nlinarith
          have hstep_avg : avgDeg G U' ≤ avgDeg G U * (1 - 3 * L / (N : ℝ)) := by
            change (sumDeg G U' : ℝ) / (U'.card : ℝ) ≤ avgDeg G U * (1 - 3 * L / (N : ℝ))
            rw [div_le_iff₀ hU'pos]
            have h1 : (sumDeg G U' : ℝ) < avgDeg G U * ((U.card : ℝ) - 4 * L) := by
              rw [hsum_er, hsum_eq]
              linarith
            have h2 : (U.card : ℝ) - 4 * L = (U'.card : ℝ) * (1 - (4 * L - 1) / (U'.card : ℝ)) := by
              have hne : (U'.card : ℝ) ≠ 0 := ne_of_gt hU'pos
              field_simp [hne]
              linarith
            have h3 : 1 - (4 * L - 1) / (U'.card : ℝ) ≤ 1 - 3 * L / (N : ℝ) := by linarith
            have h4 : avgDeg G U * ((U'.card : ℝ) * (1 - (4 * L - 1) / (U'.card : ℝ))) ≤
                avgDeg G U * ((U'.card : ℝ) * (1 - 3 * L / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 (le_of_lt hU'pos)) hd_pos
            rw [h2] at h1
            have h5 : avgDeg G U * ((U'.card : ℝ) * (1 - 3 * L / (N : ℝ))) =
                avgDeg G U * (1 - 3 * L / (N : ℝ)) * (U'.card : ℝ) := by ring
            linarith
          have hexp1 : 1 - 3 * L / (N : ℝ) ≤ Real.exp (-(3 * L / (N : ℝ))) := by
            have := Real.add_one_le_exp (-(3 * L / (N : ℝ)))
            linarith
          have hexp_mul : avgDeg G U' ≤
              ((N : ℝ) - 1) * Real.exp (-(((s + 1 : ℕ) : ℝ) * (3 * L) / (N : ℝ))) := by
            have h1 : avgDeg G U' ≤ avgDeg G U * Real.exp (-(3 * L / (N : ℝ))) :=
              le_trans hstep_avg (mul_le_mul_of_nonneg_left hexp1 hd_pos)
            have h2 : avgDeg G U * Real.exp (-(3 * L / (N : ℝ))) ≤
                (((N : ℝ) - 1) * Real.exp (-((s : ℝ) * (3 * L) / (N : ℝ)))) *
                  Real.exp (-(3 * L / (N : ℝ))) :=
              mul_le_mul_of_nonneg_right hUavg (le_of_lt (Real.exp_pos _))
            have h3 : Real.exp (-((s : ℝ) * (3 * L) / (N : ℝ))) * Real.exp (-(3 * L / (N : ℝ))) =
                Real.exp (-(((s + 1 : ℕ) : ℝ) * (3 * L) / (N : ℝ))) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring
            have h4 : (((N : ℝ) - 1) * Real.exp (-((s : ℝ) * (3 * L) / (N : ℝ)))) *
                Real.exp (-(3 * L / (N : ℝ))) =
                ((N : ℝ) - 1) * Real.exp (-(((s + 1 : ℕ) : ℝ) * (3 * L) / (N : ℝ))) := by
              rw [mul_assoc, h3]
            linarith
          exact ⟨U', hU'card, hexp_mul⟩
  rcases hstep (N / 2) le_rfl with ⟨U, hUcard, hUdeg⟩ | ⟨U, hUcard, hUavg⟩
  · refine ⟨U, ?_, hUdeg⟩
    have h1 : N ≤ 4 * U.card := by omega
    have hcast : (N : ℝ) ≤ 4 * (U.card : ℝ) := by exact_mod_cast h1
    linarith
  · have h3half : N ≤ 3 * (N / 2) := by omega
    have hexp_le : -(((N / 2 : ℕ) : ℝ) * (3 * L) / (N : ℝ)) ≤ -L := by
      rw [neg_le_neg_iff, le_div_iff₀ hNpos]
      have h3cast : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast h3half
      nlinarith
    have havg_lt1 : avgDeg G U < 1 := by
      have h1 : Real.exp (-(((N / 2 : ℕ) : ℝ) * (3 * L) / (N : ℝ))) ≤ Real.exp (-L) :=
        Real.exp_le_exp.mpr hexp_le
      have h2 : Real.exp (-L) = (N : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hNpos]
      have h3 : ((N : ℝ) - 1) * (N : ℝ)⁻¹ < 1 := by
        rw [sub_mul, mul_inv_cancel₀ (ne_of_gt hNpos), one_mul]
        have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
        linarith
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      calc avgDeg G U ≤ ((N : ℝ) - 1) * Real.exp (-(((N / 2 : ℕ) : ℝ) * (3 * L) / (N : ℝ))) := hUavg
        _ ≤ ((N : ℝ) - 1) * Real.exp (-L) := mul_le_mul_of_nonneg_left h1 hN1
        _ = ((N : ℝ) - 1) * (N : ℝ)⁻¹ := by rw [h2]
        _ < 1 := h3
    have hsum_lt : sumDeg G U < U.card := by
      unfold avgDeg at havg_lt1
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
      have h1 : (sumDeg G U : ℝ) < (U.card : ℝ) := (div_lt_one hUpos).mp havg_lt1
      exact_mod_cast h1
    obtain ⟨I, _, hIind, hIcard⟩ := indep_of_sumDeg_lt G U hsum_lt
    refine ⟨I, ?_, ?_⟩
    · have hN4 : N ≤ 4 * I.card := by omega
      have hcast : (N : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast hN4
      linarith
    · intro v hv
      have hdeg0 : degIn G I v = 0 := by
        rw [degIn, card_eq_zero, filter_eq_empty_iff]
        intro w hw
        exact hIind v hv w hw
      rw [hdeg0, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (avgDeg_nonneg G I)) (by linarith)

end RegularizationAndBipartite

/- ### Section 4: Unified greedy embedding, degeneracy corollary, and bipartite greedy embedding -/

section GreedyEmbeddings

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Unified greedy extension from `A ⊆ VH` to `VH` placing new vertices into `Pool ⊆ U`. -/
private lemma greedy_extend_step {n : ℕ} (H : SimpleGraph (Fin n)) (VH A : Finset (Fin n))
    (G : SimpleGraph V) (U Pool : Finset V) (hPool : Pool ⊆ U) (hAV : A ⊆ VH)
    (σ₀ : Fin n → V) (hinj₀ : Set.InjOn σ₀ A) (hmem₀ : ∀ i ∈ A, σ₀ i ∈ U)
    (hadj₀ : ∀ i ∈ A, ∀ j ∈ A, H.Adj i j → ¬ G.Adj (σ₀ i) (σ₀ j))
    (D : ℕ)
    (hPool_deg : ∀ x ∈ VH \ A, ∀ y ∈ VH \ A, H.Adj x y → ∀ v ∈ Pool, degIn G U v ≤ D)
    (hA_deg : ∀ x ∈ VH \ A, ∀ y ∈ A, H.Adj x y → degIn G U (σ₀ y) ≤ D)
    (hdeg_H : ∀ x ∈ VH \ A, (VH.filter (H.Adj x)).card * D + VH.card ≤ Pool.card) :
    ∃ σ : Fin n → V, Set.InjOn σ VH ∧ (∀ i ∈ A, σ i = σ₀ i) ∧
      (∀ i ∈ VH \ A, σ i ∈ Pool) ∧ (∀ i ∈ VH, σ i ∈ U) ∧
      ∀ i ∈ VH, ∀ j ∈ VH, H.Adj i j → ¬ G.Adj (σ i) (σ j) := by
  suffices h : ∀ (R : Finset (Fin n)), R ⊆ VH \ A →
      ∃ σ : Fin n → V, Set.InjOn σ (A ∪ R) ∧ (∀ i ∈ A, σ i = σ₀ i) ∧
        (∀ i ∈ R, σ i ∈ Pool) ∧ (∀ i ∈ A ∪ R, σ i ∈ U) ∧
        ∀ i ∈ A ∪ R, ∀ j ∈ A ∪ R, H.Adj i j → ¬ G.Adj (σ i) (σ j) by
    obtain ⟨σ, hinj, heq, hP, hU, hadj⟩ := h (VH \ A) Subset.rfl
    have hunion : A ∪ (VH \ A) = VH := union_sdiff_of_subset hAV
    rw [← Finset.coe_union, hunion] at hinj
    rw [hunion] at hU hadj
    exact ⟨σ, hinj, heq, hP, hU, hadj⟩
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨σ₀, by simpa using hinj₀, fun _ _ => rfl, by simp,
      by simpa using hmem₀, by simpa using hadj₀⟩
  | @insert x R' hxR' ih =>
    intro hsub
    have hx_rem : x ∈ VH \ A := hsub (mem_insert_self x R')
    have hR'_sub : R' ⊆ VH \ A := Subset.trans (subset_insert x R') hsub
    obtain ⟨σ, hinj, heq, hP, hU, hadj⟩ := ih hR'_sub
    let dom := A ∪ R'
    have hdom_sub : dom ⊆ VH := union_subset hAV (hR'_sub.trans sdiff_subset)
    have hx_not_dom : x ∉ dom := by
      intro hmem
      rcases mem_union.mp hmem with hxA | hxR
      · exact (mem_sdiff.mp hx_rem).2 hxA
      · exact hxR' hxR
    have hdom_lt : dom.card < VH.card := by
      have hss : dom ⊂ VH := Finset.ssubset_iff_subset_ne.mpr
        ⟨hdom_sub, fun h => hx_not_dom (h.symm ▸ (mem_sdiff.mp hx_rem).1)⟩
      exact card_lt_card hss
    let nbrDom := dom.filter (H.Adj x)
    have hnbr_le : nbrDom.card ≤ (VH.filter (H.Adj x)).card :=
      card_le_card (filter_subset_filter _ hdom_sub)
    let bad : Finset V := (dom.image σ) ∪ (nbrDom.biUnion fun y => U.filter (G.Adj (σ y)))
    have hbad_card : bad.card < Pool.card := by
      have h1 : bad.card ≤ (dom.image σ).card +
          (nbrDom.biUnion fun y => U.filter (G.Adj (σ y))).card := card_union_le _ _
      have h2 : (dom.image σ).card ≤ dom.card := card_image_le
      have h3 : (nbrDom.biUnion fun y => U.filter (G.Adj (σ y))).card ≤
          ∑ y ∈ nbrDom, degIn G U (σ y) := card_biUnion_le
      have h4 : ∑ y ∈ nbrDom, degIn G U (σ y) ≤ nbrDom.card * D := by
        calc ∑ y ∈ nbrDom, degIn G U (σ y)
            ≤ ∑ _y ∈ nbrDom, D := by
              refine sum_le_sum fun y hy => ?_
              have hydom : y ∈ dom := (mem_filter.mp hy).1
              have hxy : H.Adj x y := (mem_filter.mp hy).2
              rcases mem_union.mp hydom with hyA | hyR'
              · rw [heq y hyA]; exact hA_deg x hx_rem y hyA hxy
              · exact hPool_deg x hx_rem y (hR'_sub hyR') hxy (σ y) (hP y hyR')
          _ = nbrDom.card * D := by simp
      have h5 := hdeg_H x hx_rem
      have h6 : nbrDom.card * D ≤ (VH.filter (H.Adj x)).card * D := Nat.mul_le_mul_right D hnbr_le
      omega
    have hfree : (Pool \ bad).Nonempty := by
      rw [← card_pos]
      have h1 : Pool.card ≤ (Pool \ bad).card + bad.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨v, hv⟩ := hfree
    have hvPool : v ∈ Pool := (mem_sdiff.mp hv).1
    have hvNotBad : v ∉ bad := (mem_sdiff.mp hv).2
    let σ' : Fin n → V := Function.update σ x v
    have hσ'_eq_of_ne : ∀ y, y ≠ x → σ' y = σ y := fun y hy => Function.update_of_ne hy v σ
    have hσ'_x : σ' x = v := Function.update_self x v σ
    have hunion_eq : A ∪ insert x R' = insert x dom := by
      ext i; simp only [dom, mem_union, mem_insert]; tauto
    refine ⟨σ', ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.coe_union, hunion_eq]
      intro a ha b hb hab
      rw [mem_coe, mem_insert] at ha hb
      rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
      · exact ha_eq.trans hb_eq.symm
      · have hbx : b ≠ x := fun h => hx_not_dom (h ▸ hb)
        rw [ha_eq, hσ'_x, hσ'_eq_of_ne b hbx] at hab
        exact absurd (mem_union_left _ (mem_image.mpr ⟨b, hb, hab.symm⟩)) hvNotBad
      · have hax : a ≠ x := fun h => hx_not_dom (h ▸ ha)
        rw [hb_eq, hσ'_x, hσ'_eq_of_ne a hax] at hab
        exact absurd (mem_union_left _ (mem_image.mpr ⟨a, ha, hab⟩)) hvNotBad
      · have hax : a ≠ x := fun h => hx_not_dom (h ▸ ha)
        have hbx : b ≠ x := fun h => hx_not_dom (h ▸ hb)
        rw [hσ'_eq_of_ne a hax, hσ'_eq_of_ne b hbx] at hab
        rw [← Finset.coe_union] at hinj
        exact hinj ha hb hab
    · intro i hiA
      have hix : i ≠ x := fun h => (mem_sdiff.mp hx_rem).2 (h ▸ hiA)
      rw [hσ'_eq_of_ne i hix, heq i hiA]
    · intro i hi
      rcases mem_insert.mp hi with hi_eq | hiR'
      · rw [hi_eq, hσ'_x]; exact hvPool
      · have hix : i ≠ x := fun h => hxR' (h ▸ hiR')
        rw [hσ'_eq_of_ne i hix]; exact hP i hiR'
    · rw [hunion_eq]
      intro i hi
      rcases mem_insert.mp hi with hi_eq | hidom
      · rw [hi_eq, hσ'_x]; exact hPool hvPool
      · have hix : i ≠ x := fun h => hx_not_dom (h ▸ hidom)
        rw [hσ'_eq_of_ne i hix]; exact hU i hidom
    · rw [hunion_eq]
      intro a ha b hb hab
      rcases mem_insert.mp ha with ha_eq | ha <;> rcases mem_insert.mp hb with hb_eq | hb
      · exact absurd (ha_eq.trans hb_eq.symm) (H.ne_of_adj hab)
      · have hbx : b ≠ x := fun h => hx_not_dom (h ▸ hb)
        rw [ha_eq, hσ'_x, hσ'_eq_of_ne b hbx]
        intro hGadj
        have hb_nbr : b ∈ nbrDom := mem_filter.mpr ⟨hb, ha_eq ▸ hab⟩
        have hv_in : v ∈ nbrDom.biUnion fun y => U.filter (G.Adj (σ y)) :=
          mem_biUnion.mpr ⟨b, hb_nbr, mem_filter.mpr ⟨hPool hvPool, hGadj.symm⟩⟩
        exact hvNotBad (mem_union_right _ hv_in)
      · have hax : a ≠ x := fun h => hx_not_dom (h ▸ ha)
        rw [hb_eq, hσ'_x, hσ'_eq_of_ne a hax]
        intro hGadj
        have ha_nbr : a ∈ nbrDom := mem_filter.mpr ⟨ha, (hb_eq ▸ hab).symm⟩
        have hv_in : v ∈ nbrDom.biUnion fun y => U.filter (G.Adj (σ y)) :=
          mem_biUnion.mpr ⟨a, ha_nbr, mem_filter.mpr ⟨hPool hvPool, hGadj⟩⟩
        exact hvNotBad (mem_union_right _ hv_in)
      · have hax : a ≠ x := fun h => hx_not_dom (h ▸ ha)
        have hbx : b ≠ x := fun h => hx_not_dom (h ▸ hb)
        rw [hσ'_eq_of_ne a hax, hσ'_eq_of_ne b hbx]
        exact hadj a ha b hb hab

/-- Lemma 3 (BGS): Greedy embedding extending an embedding of the `k` highest-degree vertices `A`. -/
private lemma greedy_embedding {n : ℕ} (H : SimpleGraph (Fin n)) (VH A : Finset (Fin n))
    (m : ℕ) (hm : ∑ i ∈ VH, (VH.filter (H.Adj i)).card ≤ 2 * m)
    (hAV : A ⊆ VH) (hAmax : ∀ a ∈ A, ∀ x ∈ VH \ A,
      (VH.filter (H.Adj x)).card ≤ (VH.filter (H.Adj a)).card)
    (G : SimpleGraph V) (U : Finset V)
    (σ₀ : Fin n → V) (hinj₀ : Set.InjOn σ₀ A) (hmem₀ : ∀ i ∈ A, σ₀ i ∈ U)
    (hadj₀ : ∀ i ∈ A, ∀ j ∈ A, H.Adj i j → ¬ G.Adj (σ₀ i) (σ₀ j))
    (M : ℝ) (hM_A : ∀ i ∈ A, (degIn G U (σ₀ i) : ℝ) ≤ M) (hM_avg : 2 * avgDeg G U ≤ M)
    (hN : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * M + 2 * (VH.card : ℝ) ≤ (U.card : ℝ)) :
    EmbedsSub H VH G U := by
  let W := U.filter fun v => (degIn G U v : ℝ) ≤ 2 * avgDeg G U
  have hWcard : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := markov_low_deg G U
  let D := Nat.floor M
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (by norm_num) (avgDeg_nonneg G U)) hM_avg
  have hD_le : (D : ℝ) ≤ M := Nat.floor_le hM0
  have hWdeg : ∀ x ∈ VH \ A, ∀ y ∈ VH \ A, H.Adj x y → ∀ v ∈ W, degIn G U v ≤ D :=
    fun _ _ _ _ _ v hv => Nat.le_floor (le_trans (mem_filter.mp hv).2 hM_avg)
  have hAdeg : ∀ x ∈ VH \ A, ∀ y ∈ A, H.Adj x y → degIn G U (σ₀ y) ≤ D :=
    fun _ _ y hy _ => Nat.le_floor (hM_A y hy)
  have hdeg_cond : ∀ x ∈ VH \ A, (VH.filter (H.Adj x)).card * D + VH.card ≤ W.card := by
    intro x hx
    have hdx_nat := deg_le_of_not_mem_prefix hAV hAmax hx
    have hdx_le : ((VH.filter (H.Adj x)).card : ℝ) ≤ 2 * (m : ℝ) / ((A.card : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hpos]
      have h1 : (A.card + 1) * (VH.filter (H.Adj x)).card ≤ 2 * m := le_trans hdx_nat hm
      have hcast : ((A.card : ℝ) + 1) * ((VH.filter (H.Adj x)).card : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast h1
      linarith
    have hprod : ((VH.filter (H.Adj x)).card : ℝ) * (D : ℝ) ≤
        (2 * (m : ℝ) / ((A.card : ℝ) + 1)) * M :=
      mul_le_mul hdx_le hD_le (Nat.cast_nonneg _) (by positivity)
    have hhalf : 2 * (m : ℝ) / ((A.card : ℝ) + 1) * M =
        (1 / 2) * (4 * (m : ℝ) / ((A.card : ℝ) + 1) * M) := by ring
    have hR : ((VH.filter (H.Adj x)).card : ℝ) * (D : ℝ) + (VH.card : ℝ) ≤ (W.card : ℝ) := by
      linarith
    exact_mod_cast hR
  obtain ⟨σ, hinj, _, _, hmem, hadj⟩ := greedy_extend_step H VH A G U W (filter_subset _ _) hAV
    σ₀ hinj₀ hmem₀ hadj₀ D hWdeg hAdeg hdeg_cond
  exact ⟨σ, hinj, hmem, hadj⟩

/-- Corollary (BGS): Degeneracy embedding when average degree is small. -/
private lemma degeneracy_embedding {n : ℕ} (H : SimpleGraph (Fin n)) (VH : Finset (Fin n))
    (m : ℕ) (hm : ∑ i ∈ VH, (VH.filter (H.Adj i)).card ≤ 2 * m)
    (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (hcond : 64 * (m : ℝ) * (avgDeg G U) ^ 2 + 2 * (U.card : ℝ) * (VH.card : ℝ) ≤
      (U.card : ℝ) ^ 2) :
    EmbedsSub H VH G U := by
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hU
  have hd0 : 0 ≤ avgDeg G U := avgDeg_nonneg G U
  by_cases hd_eq0 : avgDeg G U = 0
  · have hsum0 : sumDeg G U = 0 := by
      unfold avgDeg at hd_eq0
      have h1 : (sumDeg G U : ℝ) = 0 := (div_eq_zero_iff.mp hd_eq0).resolve_right (ne_of_gt hUpos)
      exact_mod_cast h1
    have hind : IsIndep G U := by
      intro x hx y hy hadj
      have h1 : 0 < degIn G U x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩⟩
      have h2 : degIn G U x ≤ sumDeg G U := single_le_sum (fun _ _ => Nat.zero_le _) hx
      omega
    have hcard : VH.card ≤ U.card := by
      have h1 : 2 * (U.card : ℝ) * (VH.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by nlinarith
      have h2 : (VH.card : ℝ) ≤ (U.card : ℝ) := by nlinarith
      exact_mod_cast h2
    exact embedsSub_of_indep hU Subset.rfl hind hcard
  · have hd_pos : 0 < avgDeg G U := lt_of_le_of_ne hd0 (Ne.symm hd_eq0)
    let W := U.filter fun v => (degIn G U v : ℝ) ≤ 2 * avgDeg G U
    have hWcard : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := markov_low_deg G U
    let D := Nat.floor (2 * avgDeg G U)
    have hWdeg : ∀ v ∈ W, degIn G W v ≤ D := fun v hv =>
      le_trans (degIn_mono G (filter_subset _ _) v) (Nat.le_floor (mem_filter.mp hv).2)
    have hD_le : (D : ℝ) ≤ 2 * avgDeg G U := Nat.floor_le (by linarith)
    let k0 := W.card / (D + 1)
    have hk0_size : k0 * (D + 1) ≤ W.card + D :=
      le_trans (Nat.div_mul_le_self W.card (D + 1)) (Nat.le_add_right _ _)
    obtain ⟨I, hIW, hIcard, hIind⟩ := greedy_indep_of_max_deg G hWdeg hk0_size
    by_cases hfull : VH.card ≤ I.card
    · exact embedsSub_of_indep hU (hIW.trans (filter_subset _ _)) hIind hfull
    · push Not at hfull
      obtain ⟨A, hAV, hAcard, hAmax⟩ := exists_high_deg_prefix VH
        (fun i => (VH.filter (H.Adj i)).card) I.card (le_of_lt hfull)
      obtain ⟨σ₀, hinj₀, hmem₀, hadj₀⟩ := embedsSub_of_indep_into hU hIind (le_of_eq hAcard)
      have hA_deg : ∀ i ∈ A, (degIn G U (σ₀ i) : ℝ) ≤ 2 * avgDeg G U := fun i hi =>
        (mem_filter.mp (hIW (hmem₀ i hi))).2
      by_cases hD0 : D = 0
      · exfalso
        have hI_eq : I.card = W.card := by rw [hIcard]; simp [k0, hD0]
        have h1 : 2 * (U.card : ℝ) * (VH.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by nlinarith
        have h2 : (VH.card : ℝ) ≤ (U.card : ℝ) / 2 := by nlinarith
        have h3 : (VH.card : ℝ) ≤ (I.card : ℝ) := by rw [hI_eq]; linarith
        have h4 : VH.card ≤ I.card := by exact_mod_cast h3
        omega
      · have hD1 : 1 ≤ D := by omega
        have hD1_le : (D : ℝ) + 1 ≤ 4 * avgDeg G U := by
          have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          linarith
        have hdiv : (W.card : ℝ) / ((D : ℝ) + 1) < (k0 : ℝ) + 1 := by
          have hnat : W.card < (k0 + 1) * (D + 1) := by
            have hrem := Nat.div_add_mod W.card (D + 1)
            have hlt := Nat.mod_lt W.card (Nat.succ_pos D)
            dsimp only [k0]
            nlinarith
          have hcast : (W.card : ℝ) < ((k0 : ℝ) + 1) * ((D : ℝ) + 1) := by exact_mod_cast hnat
          exact (div_lt_iff₀ (by positivity)).mpr hcast
        have hk1 : (U.card : ℝ) / (8 * avgDeg G U) ≤ (A.card : ℝ) + 1 := by
          rw [hAcard, hIcard]
          calc (U.card : ℝ) / (8 * avgDeg G U)
              = ((U.card : ℝ) / 2) / (4 * avgDeg G U) := by ring
            _ ≤ (W.card : ℝ) / (4 * avgDeg G U) :=
                div_le_div_of_nonneg_right hWcard (by linarith)
            _ ≤ (W.card : ℝ) / ((D : ℝ) + 1) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hD1_le
            _ ≤ (k0 : ℝ) + 1 := le_of_lt hdiv
        have hN_cond : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (2 * avgDeg G U) +
            2 * (VH.card : ℝ) ≤ (U.card : ℝ) := by
          have h1 : 4 * (m : ℝ) / ((A.card : ℝ) + 1) ≤
              4 * (m : ℝ) / ((U.card : ℝ) / (8 * avgDeg G U)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hk1
          have h2 : (4 * (m : ℝ) / ((U.card : ℝ) / (8 * avgDeg G U))) * (2 * avgDeg G U) =
              64 * (m : ℝ) * (avgDeg G U) ^ 2 / (U.card : ℝ) := by
            field_simp [ne_of_gt hUpos, ne_of_gt hd_pos]; ring
          have h3 : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (2 * avgDeg G U) ≤
              64 * (m : ℝ) * (avgDeg G U) ^ 2 / (U.card : ℝ) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (by linarith)
          have h4 : 64 * (m : ℝ) * (avgDeg G U) ^ 2 / (U.card : ℝ) ≤
              (U.card : ℝ) - 2 * (VH.card : ℝ) := by
            rw [div_le_iff₀ hUpos]; nlinarith
          linarith
        exact greedy_embedding H VH A m hm hAV hAmax G U σ₀ hinj₀
          (fun i hi => (filter_subset _ _) (hIW (hmem₀ i hi))) hadj₀
          (2 * avgDeg G U) hA_deg le_rfl hN_cond

/-- Lemma 4 (BGS): Two-phase bipartite greedy embedding. -/
private lemma bipartite_greedy_embedding {n : ℕ} (H : SimpleGraph (Fin n))
    (col : H.Coloring (Fin 2)) (m : ℕ) (hm : m = H.edgeSet.ncard)
    (A' B' : Finset (Fin n))
    (hA'sub : A' ⊆ Finset.univ.filter fun i => col i = 0)
    (hB'sub : B' ⊆ Finset.univ.filter fun i => col i = 1)
    (hA'max : ∀ a ∈ A', ∀ x ∈ (Finset.univ.filter fun i => col i = 0) \ A',
      H.degree x ≤ H.degree a)
    (hB'max : ∀ b ∈ B', ∀ y ∈ (Finset.univ.filter fun i => col i = 1) \ B',
      H.degree y ≤ H.degree b)
    (G : SimpleGraph V) (U : Finset V)
    (σ₀ : Fin n → V) (hinj₀ : Set.InjOn σ₀ (A' ∪ B'))
    (hmem₀ : ∀ i ∈ A' ∪ B', σ₀ i ∈ U)
    (hadj₀ : ∀ i ∈ A' ∪ B', ∀ j ∈ A' ∪ B', H.Adj i j → ¬ G.Adj (σ₀ i) (σ₀ j))
    (MA MB : ℝ) (hMA0 : 0 ≤ MA)
    (hMA : ∀ i ∈ A', (degIn G U (σ₀ i) : ℝ) ≤ MA)
    (hMB : ∀ i ∈ B', (degIn G U (σ₀ i) : ℝ) ≤ MB)
    (hMB_avg : 2 * avgDeg G U ≤ MB)
    (hcond1 : B' = (Finset.univ.filter fun i => col i = 1) ∨
      (2 * (m : ℝ) / ((B'.card : ℝ) + 1)) * MA + 2 * (n : ℝ) ≤ (U.card : ℝ))
    (hcond2 : A' = (Finset.univ.filter fun i => col i = 0) ∨
      ((m : ℝ) / ((A'.card : ℝ) + 1)) * MB + (n : ℝ) ≤ (U.card : ℝ)) :
    EmbedsSub H Finset.univ G U := by
  let SideA := Finset.univ.filter fun i : Fin n => col i = 0
  let SideB := Finset.univ.filter fun i : Fin n => col i = 1
  have hsumAB := bipartite_side_sum_eq_edges H col
  have hsumA : ∑ a ∈ SideA, H.degree a = m := by rw [hm]; exact hsumAB.1
  have hsumB : ∑ b ∈ SideB, H.degree b = m := by rw [hm]; exact hsumAB.2
  have hdisjAB : Disjoint SideA SideB := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h0 : col i = 0 := (mem_filter.mp hiA).2
    have h1 : col i = 1 := (mem_filter.mp hiB).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hunionAB : SideA ∪ SideB = Finset.univ := by
    ext i; simp only [SideA, SideB, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (col i)
  let W := U.filter fun v => (degIn G U v : ℝ) ≤ 2 * avgDeg G U
  have hWcard : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := markov_low_deg G U
  rw [← Finset.coe_union] at hinj₀
  -- Phase 1: embed SideB \ B' into W
  have hphase1 : ∃ σ₁ : Fin n → V, Set.InjOn σ₁ ↑(A' ∪ SideB) ∧
      (∀ i ∈ A' ∪ B', σ₁ i = σ₀ i) ∧
      (∀ i ∈ SideB \ B', σ₁ i ∈ W) ∧
      (∀ i ∈ A' ∪ SideB, σ₁ i ∈ U) ∧
      ∀ i ∈ A' ∪ SideB, ∀ j ∈ A' ∪ SideB, H.Adj i j → ¬ G.Adj (σ₁ i) (σ₁ j) := by
    rcases hcond1 with hBeq | hBineq
    · have hBeq' : B' = SideB := hBeq
      rw [← hBeq']
      exact ⟨σ₀, hinj₀, fun _ _ => rfl, by simp, hmem₀, hadj₀⟩
    · have hsdiff : (A' ∪ SideB) \ (A' ∪ B') = SideB \ B' := by
        ext i; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          push Not at h2
          rcases h1 with hiA' | hiB
          · exact absurd hiA' h2.1
          · exact ⟨hiB, h2.2⟩
        · rintro ⟨hiB, hniB'⟩
          refine ⟨Or.inr hiB, fun h => ?_⟩
          rcases h with hiA' | hiB'
          · exact Finset.disjoint_left.mp hdisjAB (hA'sub hiA') hiB
          · exact hniB' hiB'
      let DA := Nat.floor MA
      have hDA_le : (DA : ℝ) ≤ MA := Nat.floor_le hMA0
      have hsub1 : A' ∪ B' ⊆ A' ∪ SideB := union_subset_union_right hB'sub
      have hPool_deg1 : ∀ x ∈ (A' ∪ SideB) \ (A' ∪ B'), ∀ y ∈ (A' ∪ SideB) \ (A' ∪ B'),
          H.Adj x y → ∀ v ∈ W, degIn G U v ≤ DA := by
        intro x hx y hy hxy
        rw [hsdiff] at hx hy
        exfalso
        have hx1 : col x = 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
        have hy1 : col y = 1 := (mem_filter.mp (mem_sdiff.mp hy).1).2
        exact col.valid hxy (hx1.trans hy1.symm)
      have hA_deg1 : ∀ x ∈ (A' ∪ SideB) \ (A' ∪ B'), ∀ y ∈ A' ∪ B',
          H.Adj x y → degIn G U (σ₀ y) ≤ DA := by
        intro x hx y hy hxy
        rw [hsdiff] at hx
        have hx1 : col x = 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
        rcases mem_union.mp hy with hyA' | hyB'
        · exact Nat.le_floor (hMA y hyA')
        · exfalso
          have hy1 : col y = 1 := (mem_filter.mp (hB'sub hyB')).2
          exact col.valid hxy (hx1.trans hy1.symm)
      have hdeg_H1 : ∀ x ∈ (A' ∪ SideB) \ (A' ∪ B'),
          ((A' ∪ SideB).filter (H.Adj x)).card * DA + (A' ∪ SideB).card ≤ W.card := by
        intro x hx
        rw [hsdiff] at hx
        have hdx_nat := deg_le_of_not_mem_prefix hB'sub hB'max hx
        rw [hsumB] at hdx_nat
        have hnbr_le : ((A' ∪ SideB).filter (H.Adj x)).card ≤ H.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine card_le_card fun y hy => ?_
          exact (H.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
        have hcard_le : (A' ∪ SideB).card ≤ n := by
          simpa using card_le_univ (A' ∪ SideB)
        have hdx_R : (((A' ∪ SideB).filter (H.Adj x)).card : ℝ) ≤
            (m : ℝ) / ((B'.card : ℝ) + 1) := by
          have hpos : (0 : ℝ) < (B'.card : ℝ) + 1 := by positivity
          rw [le_div_iff₀ hpos]
          have h1 : (B'.card + 1) * ((A' ∪ SideB).filter (H.Adj x)).card ≤ m :=
            le_trans (Nat.mul_le_mul_left _ hnbr_le) hdx_nat
          have hcast : ((B'.card : ℝ) + 1) * (((A' ∪ SideB).filter (H.Adj x)).card : ℝ) ≤
              (m : ℝ) := by exact_mod_cast h1
          linarith
        have hprod : (((A' ∪ SideB).filter (H.Adj x)).card : ℝ) * (DA : ℝ) ≤
            ((m : ℝ) / ((B'.card : ℝ) + 1)) * MA :=
          mul_le_mul hdx_R hDA_le (Nat.cast_nonneg _) (by positivity)
        have hcard_R : ((A' ∪ SideB).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
        have hhalf : (2 * (m : ℝ) / ((B'.card : ℝ) + 1)) * MA =
            2 * (((m : ℝ) / ((B'.card : ℝ) + 1)) * MA) := by ring
        have hR : (((A' ∪ SideB).filter (H.Adj x)).card : ℝ) * (DA : ℝ) +
            ((A' ∪ SideB).card : ℝ) ≤ (W.card : ℝ) := by linarith
        exact_mod_cast hR
      obtain ⟨σ₁, hinj₁, heq₁, hW₁, hU₁, hadj₁⟩ := greedy_extend_step H (A' ∪ SideB) (A' ∪ B')
        G U W (filter_subset _ _) hsub1 σ₀ hinj₀ hmem₀ hadj₀ DA hPool_deg1 hA_deg1 hdeg_H1
      rw [hsdiff] at hW₁
      exact ⟨σ₁, hinj₁, heq₁, hW₁, hU₁, hadj₁⟩
  obtain ⟨σ₁, hinj₁, heq₁, hW₁, hU₁, hadj₁⟩ := hphase1
  -- Phase 2: embed SideA \ A' into U
  rcases hcond2 with hAeq | hAineq
  · have hfull : A' ∪ SideB = Finset.univ := by rw [hAeq, hunionAB]
    rw [hfull] at hinj₁ hU₁ hadj₁
    exact ⟨σ₁, hinj₁, hU₁, hadj₁⟩
  · have hsdiff2 : Finset.univ \ (A' ∪ SideB) = SideA \ A' := by
      ext i; simp only [mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · intro hnot
        push Not at hnot
        have hiAB : i ∈ SideA ∪ SideB := by rw [hunionAB]; exact mem_univ i
        rcases mem_union.mp hiAB with hiA | hiB
        · exact ⟨hiA, hnot.1⟩
        · exact absurd hiB hnot.2
      · rintro ⟨hiA, hniA'⟩ h
        rcases h with hiA' | hiB
        · exact hniA' hiA'
        · exact Finset.disjoint_left.mp hdisjAB hiA hiB
    have hMB0 : 0 ≤ MB := le_trans (mul_nonneg (by norm_num) (avgDeg_nonneg G U)) hMB_avg
    let DB := Nat.floor MB
    have hDB_le : (DB : ℝ) ≤ MB := Nat.floor_le hMB0
    have hPool_deg2 : ∀ x ∈ Finset.univ \ (A' ∪ SideB), ∀ y ∈ Finset.univ \ (A' ∪ SideB),
        H.Adj x y → ∀ v ∈ U, degIn G U v ≤ DB := by
      intro x hx y hy hxy
      rw [hsdiff2] at hx hy
      exfalso
      have hx0 : col x = 0 := (mem_filter.mp (mem_sdiff.mp hx).1).2
      have hy0 : col y = 0 := (mem_filter.mp (mem_sdiff.mp hy).1).2
      exact col.valid hxy (hx0.trans hy0.symm)
    have hA_deg2 : ∀ x ∈ Finset.univ \ (A' ∪ SideB), ∀ y ∈ A' ∪ SideB,
        H.Adj x y → degIn G U (σ₁ y) ≤ DB := by
      intro x hx y hy hxy
      rw [hsdiff2] at hx
      have hx0 : col x = 0 := (mem_filter.mp (mem_sdiff.mp hx).1).2
      rcases mem_union.mp hy with hyA' | hyB
      · exfalso
        have hy0 : col y = 0 := (mem_filter.mp (hA'sub hyA')).2
        exact col.valid hxy (hx0.trans hy0.symm)
      · by_cases hyB' : y ∈ B'
        · rw [heq₁ y (mem_union_right _ hyB')]
          exact Nat.le_floor (hMB y hyB')
        · have hyW := hW₁ y (mem_sdiff.mpr ⟨hyB, hyB'⟩)
          exact Nat.le_floor (le_trans (mem_filter.mp hyW).2 hMB_avg)
    have hdeg_H2 : ∀ x ∈ Finset.univ \ (A' ∪ SideB),
        (Finset.univ.filter (H.Adj x)).card * DB + (Finset.univ : Finset (Fin n)).card ≤ U.card := by
      intro x hx
      rw [hsdiff2] at hx
      have hdx_nat := deg_le_of_not_mem_prefix hA'sub hA'max hx
      rw [hsumA] at hdx_nat
      have hnbr_eq : (Finset.univ.filter (H.Adj x)).card = H.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [hnbr_eq, card_univ, Fintype.card_fin]
      have hdx_R : (H.degree x : ℝ) ≤ (m : ℝ) / ((A'.card : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (A'.card : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hpos]
        have hcast : ((A'.card : ℝ) + 1) * (H.degree x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdx_nat
        linarith
      have hprod : (H.degree x : ℝ) * (DB : ℝ) ≤ ((m : ℝ) / ((A'.card : ℝ) + 1)) * MB :=
        mul_le_mul hdx_R hDB_le (Nat.cast_nonneg _) (by positivity)
      have hR : (H.degree x : ℝ) * (DB : ℝ) + (n : ℝ) ≤ (U.card : ℝ) := by linarith
      exact_mod_cast hR
    obtain ⟨σ, hinj, _, _, hmem, hadj⟩ := greedy_extend_step H Finset.univ (A' ∪ SideB)
      G U U Subset.rfl (subset_univ _) σ₁ hinj₁ hU₁ hadj₁ DB hPool_deg2 hA_deg2 hdeg_H2
    exact ⟨σ, hinj, hmem, hadj⟩

end GreedyEmbeddings

/- ### Section 5: Smooth Shearer (1983) triangle-free bound and finite powerset deletion (AKS) -/

section ShearerAndAKS

private noncomputable def shearerF (x : ℝ) : ℝ :=
  Real.log (x + 10) / (4 * (x + 10))

private noncomputable def shearerF' (x : ℝ) : ℝ :=
  (1 - Real.log (x + 10)) / (4 * (x + 10) ^ 2)

private noncomputable def shearerF'' (x : ℝ) : ℝ :=
  (2 * Real.log (x + 10) - 3) / (4 * (x + 10) ^ 3)

private lemma shearerF_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shearerF (shearerF' x) x := by
  have hu : x + 10 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t + 10) 1 x := (hasDerivAt_id x).add_const 10
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 10)) (1 / (x + 10)) x := h1.log hu
  have hden : HasDerivAt (fun t : ℝ => 4 * (t + 10)) (4 * 1) x := h1.const_mul 4
  have hdiv := hlog.div hden (by linarith : 4 * (x + 10) ≠ 0)
  have heq : (1 / (x + 10) * (4 * (x + 10)) - Real.log (x + 10) * (4 * 1)) / (4 * (x + 10)) ^ 2 =
      shearerF' x := by
    unfold shearerF'
    field_simp [hu]
  rw [← heq]
  exact hdiv

private lemma shearerF'_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shearerF' (shearerF'' x) x := by
  have hu : x + 10 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t + 10) 1 x := (hasDerivAt_id x).add_const 10
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 10)) (1 / (x + 10)) x := h1.log hu
  have hnum : HasDerivAt (fun t : ℝ => 1 - Real.log (t + 10)) (0 - 1 / (x + 10)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hlog
  have hsq : HasDerivAt (fun t : ℝ => (t + 10) ^ 2) (2 * (x + 10) ^ (2 - 1) * 1) x := h1.pow 2
  have hden : HasDerivAt (fun t : ℝ => 4 * (t + 10) ^ 2) (4 * (2 * (x + 10) ^ (2 - 1) * 1)) x :=
    hsq.const_mul 4
  have hdiv := hnum.div hden (by positivity : 4 * (x + 10) ^ 2 ≠ 0)
  have heq : ((0 - 1 / (x + 10)) * (4 * (x + 10) ^ 2) -
      (1 - Real.log (x + 10)) * (4 * (2 * (x + 10) ^ (2 - 1) * 1))) / (4 * (x + 10) ^ 2) ^ 2 =
      shearerF'' x := by
    unfold shearerF''
    field_simp [hu]
    ring
  rw [← heq]
  exact hdiv

private lemma shearerF'_nonpos {x : ℝ} (hx : 0 ≤ x) : shearerF' x ≤ 0 := by
  unfold shearerF'
  have hlog : 2 < Real.log (x + 10) :=
    lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) (by linarith))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma shearerF''_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shearerF'' x := by
  unfold shearerF''
  have hlog : 3 < 2 * Real.log (x + 10) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 10) (by linarith : (10 : ℝ) ≤ x + 10)
    linarith [two_mul_log_ten_gt_three]
  exact div_nonneg (by linarith) (by positivity)

private lemma shearerF'_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    shearerF' a ≤ shearerF' b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn shearerF' (Set.Icc a b) := fun t ht =>
      (shearerF'_hasDerivAt (le_trans ha ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt shearerF' (shearerF'' t) t := fun t ht =>
      shearerF'_hasDerivAt (le_trans ha (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerF' shearerF'' hlt hcont hdiff
    have hnn := shearerF''_nonneg (le_trans ha (le_of_lt hc.1))
    have hpos : 0 < b - a := by linarith
    have hsub : 0 ≤ shearerF' b - shearerF' a := by
      have := (div_eq_iff (ne_of_gt hpos)).mp hslope.symm
      nlinarith
    linarith

private lemma shearerF_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    shearerF b ≤ shearerF a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn shearerF (Set.Icc a b) := fun t ht =>
      (shearerF_hasDerivAt (le_trans ha ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt shearerF (shearerF' t) t := fun t ht =>
      shearerF_hasDerivAt (le_trans ha (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerF shearerF' hlt hcont hdiff
    have hnp := shearerF'_nonpos (le_trans ha (le_of_lt hc.1))
    have hpos : 0 < b - a := by linarith
    have hsub : shearerF b - shearerF a ≤ 0 := by
      have := (div_eq_iff (ne_of_gt hpos)).mp hslope.symm
      nlinarith
    linarith

private lemma shearerF_tangent {d y : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) :
    shearerF d + shearerF' d * (y - d) ≤ shearerF y := by
  rcases lt_trichotomy d y with hlt | rfl | hgt
  · have hcont : ContinuousOn shearerF (Set.Icc d y) := fun t ht =>
      (shearerF_hasDerivAt (le_trans hd ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo d y, HasDerivAt shearerF (shearerF' t) t := fun t ht =>
      shearerF_hasDerivAt (le_trans hd (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerF shearerF' hlt hcont hdiff
    have hmono := shearerF'_mono hd (le_of_lt hc.1)
    have hpos : 0 < y - d := by linarith
    have heq := (div_eq_iff (ne_of_gt hpos)).mp hslope.symm
    nlinarith
  · simp
  · have hcont : ContinuousOn shearerF (Set.Icc y d) := fun t ht =>
      (shearerF_hasDerivAt (le_trans hy ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo y d, HasDerivAt shearerF (shearerF' t) t := fun t ht =>
      shearerF_hasDerivAt (le_trans hy (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerF shearerF' hgt hcont hdiff
    have hmono := shearerF'_mono (le_trans hy (le_of_lt hc.1)) (le_of_lt hc.2)
    have hpos : 0 < d - y := by linarith
    have heq := (div_eq_iff (ne_of_gt hpos)).mp hslope.symm
    nlinarith

private lemma shearerF_ode {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) * shearerF x + (x ^ 2 - x) * shearerF' x ≤ 1 := by
  unfold shearerF shearerF'
  set u := x + 10
  have hu : 0 < u := by linarith
  have hlog_le : Real.log u ≤ u / 5 + 1 := by
    have h1 : Real.log (u / 5) ≤ u / 5 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log u = Real.log (u / 5) + Real.log 5 := by
      rw [Real.log_div (ne_of_gt hu) (by norm_num)]; ring
    linarith [log_five_lt_two]
  have hcomb : (x + 1) * (Real.log u / (4 * u)) + (x ^ 2 - x) * ((1 - Real.log u) / (4 * u ^ 2)) =
      ((12 * x + 10) * Real.log u + (x ^ 2 - x)) / (4 * u ^ 2) := by
    field_simp [ne_of_gt hu]
    dsimp only [u]
    ring
  rw [hcomb, div_le_one (by positivity)]
  have hmul : (12 * x + 10) * Real.log u ≤ (12 * x + 10) * (u / 5 + 1) :=
    mul_le_mul_of_nonneg_left hlog_le (by linarith)
  dsimp only [u] at hmul ⊢
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

private def IsTriangleFree (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj b c → ¬ G.Adj a c

omit [Fintype V] in
private lemma sumDeg_sdiff_closed_nhbd (G : SimpleGraph V) (U : Finset V)
    (htf : IsTriangleFree G U) {v : V} (hv : v ∈ U) :
    let D := insert v (U.filter (G.Adj v))
    sumDeg G (U \ D) + 2 * ∑ u ∈ U.filter (G.Adj v), degIn G U u = sumDeg G U := by
  intro D
  let Eall := (U ×ˢ U).filter fun p => G.Adj p.1 p.2
  let Erem := ((U \ D) ×ˢ (U \ D)).filter fun p => G.Adj p.1 p.2
  let T1 := ((U.filter (G.Adj v)) ×ˢ U).filter fun p => G.Adj p.1 p.2
  let T2 := (U ×ˢ (U.filter (G.Adj v))).filter fun p => G.Adj p.1 p.2
  have hEall : Eall.card = sumDeg G U := (sumDeg_eq_card_pairs G U).symm
  have hErem : Erem.card = sumDeg G (U \ D) := (sumDeg_eq_card_pairs G (U \ D)).symm
  have hT1 : T1.card = ∑ u ∈ U.filter (G.Adj v), degIn G U u :=
    card_filter_product (U.filter (G.Adj v)) U G.Adj
  have hT2 : T2.card = ∑ u ∈ U.filter (G.Adj v), degIn G U u := by
    rw [card_filter_product, card_filter_product_swap]
    refine sum_congr rfl fun u _ => ?_
    unfold degIn; congr 1; ext w; simp only [mem_filter, G.adj_comm]
  have hdisj12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [T1, T2, mem_filter, mem_product] at hp1 hp2
    exact htf v hv p.1 hp1.1.1.1 p.2 hp2.1.2.1 hp1.1.1.2 hp1.2 hp2.1.2.2
  have hdisj_rem : Disjoint Erem (T1 ∪ T2) := by
    rw [Finset.disjoint_left]
    intro p hpr hpt
    simp only [Erem, mem_filter, mem_product, mem_sdiff] at hpr
    rcases mem_union.mp hpt with hp1 | hp2
    · simp only [T1, mem_filter, mem_product] at hp1
      exact hpr.1.1.2 (mem_insert_of_mem (mem_filter.mpr hp1.1.1))
    · simp only [T2, mem_filter, mem_product] at hp2
      exact hpr.1.2.2 (mem_insert_of_mem (mem_filter.mpr hp2.1.2))
  have hunion : Eall = Erem ∪ (T1 ∪ T2) := by
    ext ⟨a, b⟩
    simp only [Eall, Erem, T1, T2, D, mem_union, mem_filter, mem_product, mem_sdiff, mem_insert]
    constructor
    · rintro ⟨⟨haU, hbU⟩, hab⟩
      by_cases haD : a = v ∨ a ∈ U ∧ G.Adj v a
      · rcases haD with rfl | ⟨_, hva⟩
        · exact Or.inr (Or.inr ⟨⟨haU, hbU, hab⟩, hab⟩)
        · exact Or.inr (Or.inl ⟨⟨⟨haU, hva⟩, hbU⟩, hab⟩)
      · by_cases hbD : b = v ∨ b ∈ U ∧ G.Adj v b
        · rcases hbD with rfl | ⟨_, hvb⟩
          · exact Or.inr (Or.inl ⟨⟨⟨haU, hab.symm⟩, hbU⟩, hab⟩)
          · exact Or.inr (Or.inr ⟨⟨haU, hbU, hvb⟩, hab⟩)
        · exact Or.inl ⟨⟨⟨haU, haD⟩, ⟨hbU, hbD⟩⟩, hab⟩
    · rintro (⟨⟨⟨haU, _⟩, ⟨hbU, _⟩⟩, hab⟩ | ⟨⟨⟨haU, _⟩, hbU⟩, hab⟩ | ⟨⟨haU, ⟨hbU, _⟩⟩, hab⟩) <;>
        exact ⟨⟨haU, hbU⟩, hab⟩
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj_rem, card_union_of_disjoint hdisj12, hEall, hErem, hT1, hT2] at hcard
  omega

omit [Fintype V] in
/-- Smooth Shearer (1983): every triangle-free graph on `U` has an independent set of size
at least `|U| * shearerF (avgDeg G U)`. -/
private lemma shearer_triangle_free (G : SimpleGraph V) (U : Finset V)
    (htf : IsTriangleFree G U) :
    ∃ I ⊆ U, IsIndep G I ∧ (U.card : ℝ) * shearerF (avgDeg G U) ≤ (I.card : ℝ) := by
  suffices h : ∀ k : ℕ, ∀ S : Finset V, S.card = k → IsTriangleFree G S →
      ∃ I ⊆ S, IsIndep G I ∧ (S.card : ℝ) * shearerF (avgDeg G S) ≤ (I.card : ℝ) by
    exact h U.card U rfl htf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hScard hStf
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hS0 : S = ∅ := card_eq_zero.mp hScard
      refine ⟨∅, empty_subset S, by simp [IsIndep], by simp [hS0]⟩
    · have hex_ind : ∀ v ∈ S, ∃ I ⊆ S, IsIndep G I ∧
          1 + ((S \ insert v (S.filter (G.Adj v))).card : ℝ) *
            shearerF (avgDeg G (S \ insert v (S.filter (G.Adj v)))) ≤ (I.card : ℝ) := by
        intro v hv
        let D := insert v (S.filter (G.Adj v))
        let S' := S \ D
        have hS'lt : S'.card < k := by
          rw [← hScard]
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
          have : v ∈ S' := h.symm ▸ hv
          exact (mem_sdiff.mp this).2 (mem_insert_self v _)
        have hS'tf : IsTriangleFree G S' := fun a ha b hb c hc =>
          hStf a (sdiff_subset ha) b (sdiff_subset hb) c (sdiff_subset hc)
        obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S'.card hS'lt S' rfl hS'tf
        have hv_not_I' : v ∉ I' := fun hvI' =>
          (mem_sdiff.mp (hI'sub hvI')).2 (mem_insert_self v _)
        refine ⟨insert v I', insert_subset hv (hI'sub.trans sdiff_subset), ?_, ?_⟩
        · intro x hx y hy hadj
          rcases mem_insert.mp hx with rfl | hxI' <;> rcases mem_insert.mp hy with rfl | hyI'
          · exact G.ne_of_adj hadj rfl
          · exact (mem_sdiff.mp (hI'sub hyI')).2
              (mem_insert_of_mem (mem_filter.mpr ⟨sdiff_subset (hI'sub hyI'), hadj⟩))
          · exact (mem_sdiff.mp (hI'sub hxI')).2
              (mem_insert_of_mem (mem_filter.mpr ⟨sdiff_subset (hI'sub hxI'), hadj.symm⟩))
          · exact hI'ind x hxI' y hyI' hadj
        · rw [card_insert_of_notMem hv_not_I', Nat.cast_add, Nat.cast_one]
          linarith
      -- Choose the independent set maximizing |I| over all v ∈ S
      let indSets := S.powerset.filter (IsIndep G)
      have hne_ind : indSets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [IsIndep]⟩⟩
      obtain ⟨Imax, hImax_mem, hImax_max⟩ := exists_max_image indSets Finset.card hne_ind
      have hImax_sub : Imax ⊆ S := mem_powerset.mp (mem_filter.mp hImax_mem).1
      have hImax_ind : IsIndep G Imax := (mem_filter.mp hImax_mem).2
      refine ⟨Imax, hImax_sub, hImax_ind, ?_⟩
      set n : ℝ := (S.card : ℝ)
      set d : ℝ := avgDeg G S
      have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < S.card)
      have hd_nn : 0 ≤ d := avgDeg_nonneg G S
      have hsum_d : (sumDeg G S : ℝ) = n * d := by
        dsimp only [n, d, avgDeg]
        exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
      have hv_lb : ∀ v ∈ S,
          1 + ((S.card : ℝ) - 1 - (degIn G S v : ℝ)) * shearerF d +
          shearerF' d * (((sumDeg G S : ℝ) - 2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) -
            ((S.card : ℝ) - 1 - (degIn G S v : ℝ)) * d) ≤ (Imax.card : ℝ) := by
        intro v hv
        obtain ⟨Iv, hIv_sub, hIv_ind, hIv_lb⟩ := hex_ind v hv
        have hIv_le : (Iv.card : ℝ) ≤ (Imax.card : ℝ) := by
          exact_mod_cast hImax_max Iv (mem_filter.mpr ⟨mem_powerset.mpr hIv_sub, hIv_ind⟩)
        let D := insert v (S.filter (G.Adj v))
        let S' := S \ D
        have hDsub : D ⊆ S := insert_subset hv (filter_subset _ _)
        have hv_not_N : v ∉ S.filter (G.Adj v) := fun h => G.ne_of_adj (mem_filter.mp h).2 rfl
        have hDcard : D.card = 1 + degIn G S v := by
          rw [card_insert_of_notMem hv_not_N]; unfold degIn; omega
        have hS'card_nat : S'.card + D.card = S.card := by
          rw [card_sdiff_of_subset hDsub]
          have := card_le_card hDsub; omega
        have hS'card : (S'.card : ℝ) = n - 1 - (degIn G S v : ℝ) := by
          have hcast : (S'.card : ℝ) + (D.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS'card_nat
          have hDcast : (D.card : ℝ) = 1 + (degIn G S v : ℝ) := by exact_mod_cast hDcard
          dsimp only [n]
          linarith
        have hS'sum_nat := sumDeg_sdiff_closed_nhbd G S hStf hv
        have hS'sum : (sumDeg G S' : ℝ) =
            (sumDeg G S : ℝ) - 2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ) := by
          have hcast : (sumDeg G S' : ℝ) + 2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ) =
              (sumDeg G S : ℝ) := by
            have h1 : (sumDeg G S' : ℝ) + 2 * ((∑ u ∈ S.filter (G.Adj v), degIn G S u : ℕ) : ℝ) =
                (sumDeg G S : ℝ) := by exact_mod_cast hS'sum_nat
            simpa [Nat.cast_sum] using h1
          linarith
        have htan_mul : (S'.card : ℝ) * shearerF d +
            shearerF' d * ((sumDeg G S' : ℝ) - (S'.card : ℝ) * d) ≤
            (S'.card : ℝ) * shearerF (avgDeg G S') := by
          rcases Nat.eq_zero_or_pos S'.card with h0 | hpos
          · have hS'0 : S' = ∅ := card_eq_zero.mp h0
            simp [hS'0, sumDeg]
          · have hS'pos : (0 : ℝ) < (S'.card : ℝ) := by exact_mod_cast hpos
            have htan := shearerF_tangent hd_nn (avgDeg_nonneg G S')
            have hmul := mul_le_mul_of_nonneg_left htan (le_of_lt hS'pos)
            have hcancel : (S'.card : ℝ) * avgDeg G S' = (sumDeg G S' : ℝ) := by
              unfold avgDeg; exact mul_div_cancel₀ _ (ne_of_gt hS'pos)
            have hrew : (S'.card : ℝ) * (shearerF d + shearerF' d * (avgDeg G S' - d)) =
                (S'.card : ℝ) * shearerF d + shearerF' d * ((sumDeg G S' : ℝ) - (S'.card : ℝ) * d) := by
              calc (S'.card : ℝ) * (shearerF d + shearerF' d * (avgDeg G S' - d))
                  = (S'.card : ℝ) * shearerF d + shearerF' d * ((S'.card : ℝ) * avgDeg G S' - (S'.card : ℝ) * d) := by ring
                _ = (S'.card : ℝ) * shearerF d + shearerF' d * ((sumDeg G S' : ℝ) - (S'.card : ℝ) * d) := by rw [hcancel]
            linarith
        have hIv_lb' : 1 + (S'.card : ℝ) * shearerF (avgDeg G S') ≤ (Iv.card : ℝ) := hIv_lb
        rw [hS'card, hS'sum] at htan_mul
        rw [hS'card] at hIv_lb'
        dsimp only [n] at htan_mul hIv_lb'
        linarith
      -- Sum hv_lb over all v ∈ S
      have hsum_all := sum_le_sum hv_lb
      simp only [sum_const, nsmul_eq_mul] at hsum_all
      -- Evaluate each sum
      have hsum_degR : ∑ v ∈ S, (degIn G S v : ℝ) = n * d := by
        have h1 : ∑ v ∈ S, (degIn G S v : ℝ) = (sumDeg G S : ℝ) := by
          unfold sumDeg; push_cast; rfl
        rw [h1, hsum_d]
      have hsum_nv : ∑ v ∈ S, (n - 1 - (degIn G S v : ℝ)) = n * (n - 1 - d) := by
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_degR]
        ring
      have hsum_nbr_deg : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ) =
          ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        have hswap : ∀ (f : V → ℝ), ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), f u =
            ∑ u ∈ S, (degIn G S u : ℝ) * f u := by
          intro f
          calc ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), f u
              = ∑ v ∈ S, ∑ u ∈ S, if G.Adj v u then f u else 0 := by
                  refine sum_congr rfl fun v _ => sum_filter _ _
            _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj v u then f u else 0 := sum_comm
            _ = ∑ u ∈ S, (S.filter (G.Adj u)).card * f u := by
                  refine sum_congr rfl fun u _ => ?_
                  rw [← sum_filter]
                  have heq : S.filter (fun v => G.Adj v u) = S.filter (G.Adj u) := by
                    ext v; simp only [mem_filter, G.adj_comm]
                  rw [heq, sum_const, nsmul_eq_mul]
            _ = ∑ u ∈ S, (degIn G S u : ℝ) * f u := rfl
        rw [hswap (fun u => (degIn G S u : ℝ))]
        refine sum_congr rfl fun u _ => by ring
      have hcs : n * d ^ 2 ≤ ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        have h := cauchy_schwarz_real S (fun u => (degIn G S u : ℝ))
        rw [hsum_degR] at h
        nlinarith
      have hsum_lhs :
          ∑ v ∈ S, (1 + (n - 1 - (degIn G S v : ℝ)) * shearerF d +
            shearerF' d * (((sumDeg G S : ℝ) - 2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) -
              (n - 1 - (degIn G S v : ℝ)) * d)) =
          n + n * (n - 1 - d) * shearerF d +
          shearerF' d * (n * (n * d) - 2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 - n * (n - 1 - d) * d) := by
        simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const,
          nsmul_eq_mul, hsum_nv, hsum_nbr_deg, hsum_d]
        ring
      have hinner :
          n * (n * d) - 2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 - n * (n - 1 - d) * d ≤
          n * (d - d ^ 2) := by
        nlinarith
      have hderiv_step :
          shearerF' d * (n * (d - d ^ 2)) ≤
          shearerF' d * (n * (n * d) - 2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 - n * (n - 1 - d) * d) :=
        mul_le_mul_of_nonpos_left hinner (shearerF'_nonpos hd_nn)
      have hode := shearerF_ode hd_nn
      have hfinal : n * (n * shearerF d) ≤ n * (Imax.card : ℝ) := by
        have h1 : n + n * (n - 1 - d) * shearerF d + shearerF' d * (n * (d - d ^ 2)) ≤
            n * (Imax.card : ℝ) := by
          linarith [hsum_all, hsum_lhs, hderiv_step]
        have h2 : n * (n * shearerF d) ≤
            n + n * (n - 1 - d) * shearerF d + shearerF' d * (n * (d - d ^ 2)) := by
          have hdiff : n + n * (n - 1 - d) * shearerF d + shearerF' d * (n * (d - d ^ 2)) -
              n * (n * shearerF d) =
              n * (1 - ((d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d)) := by ring
          have hnn : 0 ≤ n * (1 - ((d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d)) :=
            mul_nonneg (le_of_lt hn_pos) (by linarith)
          linarith
        linarith
      nlinarith

omit [Fintype V] in
/-- Binomial weights over `W.powerset`: total weight is `1`. -/
private lemma sum_powerset_binom (W : Finset V) (p : ℝ) :
    ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) = 1 := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a W' ha ih =>
    have hpow : (insert a W').powerset = W'.powerset ∪ W'.powerset.image (insert a) :=
      Finset.powerset_insert W' a
    have hdisj : Disjoint W'.powerset (W'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rw [mem_image] at hU2
      obtain ⟨U', _, rfl⟩ := hU2
      exact ha (mem_powerset.mp hU1 (mem_insert_self a U'))
    rw [hpow, sum_union hdisj, card_insert_of_notMem ha]
    have h1 : ∑ U ∈ W'.powerset, p ^ U.card * (1 - p) ^ (W'.card + 1 - U.card) =
        (1 - p) * ∑ U ∈ W'.powerset, p ^ U.card * (1 - p) ^ (W'.card - U.card) := by
      rw [mul_sum]
      refine sum_congr rfl fun U hU => ?_
      have hle : U.card ≤ W'.card := card_le_card (mem_powerset.mp hU)
      have hsub : W'.card + 1 - U.card = (W'.card - U.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hinj : Set.InjOn (insert a) (W'.powerset : Set (Finset V)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have h1' : a ∉ U₁ := fun h => ha (mem_powerset.mp (mem_coe.mp hU₁) h)
      have h2' : a ∉ U₂ := fun h => ha (mem_powerset.mp (mem_coe.mp hU₂) h)
      have := congrArg (fun s => s.erase a) heq
      simpa [erase_insert h1', erase_insert h2'] using this
    have h2 : ∑ U ∈ W'.powerset.image (insert a), p ^ U.card * (1 - p) ^ (W'.card + 1 - U.card) =
        p * ∑ U ∈ W'.powerset, p ^ U.card * (1 - p) ^ (W'.card - U.card) := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun U hU => ?_
      have hnot : a ∉ U := fun h => ha (mem_powerset.mp hU h)
      rw [card_insert_of_notMem hnot, Nat.add_sub_add_right, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

/-- Expectation of indicator `A ⊆ U` under binomial distribution on `W.powerset`. -/
private lemma sum_powerset_binom_subset (W A : Finset V) (hAW : A ⊆ W) (p : ℝ) :
    ∑ U ∈ W.powerset.filter (fun U => A ⊆ U), p ^ U.card * (1 - p) ^ (W.card - U.card) =
      p ^ A.card := by
  let f : Finset V → Finset V := fun S => A ∪ S
  have heq : W.powerset.filter (fun U => A ⊆ U) = (W \ A).powerset.image f := by
    ext U
    simp only [mem_filter, mem_powerset, mem_image, f]
    constructor
    · rintro ⟨hUW, hAU⟩
      refine ⟨U \ A, sdiff_subset_sdiff hUW Subset.rfl, union_sdiff_of_subset hAU⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨union_subset hAW (hS.trans sdiff_subset), subset_union_left⟩
  have hinj : Set.InjOn f ↑(W \ A).powerset := by
    intro S₁ hS₁ S₂ hS₂ hfeq
    have hd1 : Disjoint A S₁ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp (mem_coe.mp hS₁))
    have hd2 : Disjoint A S₂ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp (mem_coe.mp hS₂))
    have h1 : (A ∪ S₁) \ A = S₁ := by
      rw [union_sdiff_cancel_left hd1]
    have h2 : (A ∪ S₂) \ A = S₂ := by
      rw [union_sdiff_cancel_left hd2]
    rw [← h1, ← h2]
    exact congrArg (· \ A) hfeq
  rw [heq, sum_image hinj]
  have hcardW : W.card = A.card + (W \ A).card := by
    rw [card_sdiff_of_subset hAW]
    have := card_le_card hAW; omega
  have hterm : ∀ S ∈ (W \ A).powerset,
      p ^ (f S).card * (1 - p) ^ (W.card - (f S).card) =
        p ^ A.card * (p ^ S.card * (1 - p) ^ ((W \ A).card - S.card)) := by
    intro S hS
    have hdisj : Disjoint A S := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hS)
    have hfc : (f S).card = A.card + S.card := card_union_of_disjoint hdisj
    rw [hfc, hcardW, Nat.add_sub_add_left, pow_add]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_binom, mul_one]

/-- Constructive deletion of one vertex from each triangle inside `U`. -/
private lemma delete_triangles (G : SimpleGraph V) (W U : Finset V) (hUW : U ⊆ W) :
    ∃ U' ⊆ U, IsTriangleFree G U' ∧
      U.card ≤ U'.card + ((triSet G W).filter fun t => t ⊆ U).card := by
  suffices h : ∀ (S : Finset (Finset V)), (∀ t ∈ S, t.Nonempty) →
      ∃ U' ⊆ U, (∀ t ∈ S, ¬ t ⊆ U') ∧ U.card ≤ U'.card + S.card by
    let S := (triSet G W).filter fun t => t ⊆ U
    have hne : ∀ t ∈ S, t.Nonempty := fun t ht => by
      have ht3 : t.card = 3 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
      exact card_pos.mp (by omega)
    obtain ⟨U', hU'U, hkill, hcard⟩ := h S hne
    refine ⟨U', hU'U, ?_, hcard⟩
    intro a ha b hb c hc hab hbc hac
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ac : a ≠ c := G.ne_of_adj hac
    let t : Finset V := {a, b, c}
    have ht_sub : t ⊆ U' := by
      intro x hx
      simp only [t, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht_card : t.card = 3 := by
      dsimp only [t]
      rw [card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        card_insert_of_notMem (by simp [hne_bc]), card_singleton]
    have ht_tri : t ∈ triSet G W := by
      rw [triSet, mem_filter, mem_powersetCard]
      refine ⟨⟨ht_sub.trans (hU'U.trans hUW), ht_card⟩, ?_⟩
      intro x hx y hy hxy
      simp only [t, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    exact hkill t (mem_filter.mpr ⟨ht_tri, ht_sub.trans hU'U⟩) ht_sub
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨U, Subset.rfl, by simp, by simp⟩
  | @insert t₀ S' ht₀ ih =>
    intro hne
    obtain ⟨U₁, hU₁U, hkill₁, hcard₁⟩ := ih fun t ht => hne t (mem_insert_of_mem ht)
    obtain ⟨v, hv⟩ := hne t₀ (mem_insert_self t₀ S')
    refine ⟨U₁.erase v, (erase_subset v U₁).trans hU₁U, ?_, ?_⟩
    · intro t ht hsub
      rcases mem_insert.mp ht with rfl | ht'
      · exact notMem_erase v U₁ (hsub hv)
      · exact hkill₁ t ht' (hsub.trans (erase_subset v U₁))
    · rw [card_insert_of_notMem ht₀]
      have her : U₁.card ≤ (U₁.erase v).card + 1 := by
        by_cases hv1 : v ∈ U₁
        · have := card_erase_add_one hv1; omega
        · rw [erase_eq_of_notMem hv1]; omega
      omega

/-- AKS-type triangle-density independence bound via finite powerset deletion + Shearer (1983). -/
private lemma aks_of_triangles (G : SimpleGraph V) (W : Finset V) (hW : W.Nonempty)
    (hd0_pos : 0 < avgDeg G W) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hptri : p ^ 2 * ((triSet G W).card : ℝ) ≤ (W.card : ℝ) / 2)
    (hpd10 : 10 ≤ p * avgDeg G W) :
    ∃ I ⊆ W, IsIndep G I ∧
      ((W.card : ℝ) / (80 * avgDeg G W)) * Real.log (p * avgDeg G W) ≤ (I.card : ℝ) := by
  set w : ℝ := (W.card : ℝ)
  set d₀ : ℝ := avgDeg G W
  have hw_pos : 0 < w := by dsimp only [w]; exact_mod_cast card_pos.mpr hW
  have hpd_pos : 0 < p * d₀ := mul_pos hp0 hd0_pos
  -- Expected |U|
  have hexp_card : ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * (U.card : ℝ) =
      p * w := by
    have h1 : ∀ U ∈ W.powerset, (U.card : ℝ) = ∑ v ∈ W, if v ∈ U then (1 : ℝ) else 0 := by
      intro U hU
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hU)]
    calc ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * (U.card : ℝ)
        = ∑ U ∈ W.powerset, ∑ v ∈ W,
            p ^ U.card * (1 - p) ^ (W.card - U.card) * (if v ∈ U then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun U hU => ?_
            rw [h1 U hU, mul_sum]
      _ = ∑ v ∈ W, ∑ U ∈ W.powerset,
            if v ∈ U then p ^ U.card * (1 - p) ^ (W.card - U.card) else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun v _ => sum_congr rfl fun U _ => by split_ifs <;> ring
      _ = ∑ v ∈ W, ∑ U ∈ W.powerset.filter (fun U => {v} ⊆ U),
            p ^ U.card * (1 - p) ^ (W.card - U.card) := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter]
            congr 1; ext U; simp [singleton_subset_iff]
      _ = ∑ v ∈ W, p ^ ({v} : Finset V).card :=
            sum_congr rfl fun v hv => sum_powerset_binom_subset W {v} (singleton_subset_iff.mpr hv) p
      _ = p * w := by simp [w]; ring
  -- Expected triangles in U
  have hexp_tri : ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) *
      (((triSet G W).filter fun t => t ⊆ U).card : ℝ) = p ^ 3 * ((triSet G W).card : ℝ) := by
    calc ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) *
            (((triSet G W).filter fun t => t ⊆ U).card : ℝ)
        = ∑ U ∈ W.powerset, ∑ t ∈ triSet G W,
            if t ⊆ U then p ^ U.card * (1 - p) ^ (W.card - U.card) else 0 := by
            refine sum_congr rfl fun U _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ = ∑ t ∈ triSet G W, ∑ U ∈ W.powerset.filter (fun U => t ⊆ U),
            p ^ U.card * (1 - p) ^ (W.card - U.card) := by
            rw [sum_comm]
            refine sum_congr rfl fun t _ => (sum_filter _ _).symm
      _ = ∑ t ∈ triSet G W, p ^ (3 : ℕ) := by
            refine sum_congr rfl fun t ht => ?_
            have htW : t ⊆ W := (mem_powersetCard.mp (mem_filter.mp ht).1).1
            have ht3 : t.card = 3 := (mem_powersetCard.mp (mem_filter.mp ht).1).2
            rw [sum_powerset_binom_subset W t htW p, ht3]
      _ = p ^ 3 * ((triSet G W).card : ℝ) := by simp; ring
  -- Expected sumDeg G U
  have hexp_edges : ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) *
      (sumDeg G U : ℝ) = p ^ 2 * (w * d₀) := by
    let P := (W ×ˢ W).filter fun q => G.Adj q.1 q.2
    have hPcard : (P.card : ℝ) = w * d₀ := by
      have h1 : P.card = sumDeg G W := (sumDeg_eq_card_pairs G W).symm
      rw [h1]; dsimp only [w, d₀, avgDeg]; exact (mul_div_cancel₀ _ (ne_of_gt hw_pos)).symm
    have hUdeg : ∀ U ∈ W.powerset, (sumDeg G U : ℝ) =
        ∑ q ∈ P, if ({q.1, q.2} : Finset V) ⊆ U then (1 : ℝ) else 0 := by
      intro U hU
      rw [sumDeg_eq_card_pairs, sum_boole]
      norm_cast
      congr 1
      ext ⟨a, b⟩
      simp only [P, mem_filter, mem_product, insert_subset_iff, singleton_subset_iff]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨⟨⟨mem_powerset.mp hU ha, mem_powerset.mp hU hb⟩, hab⟩, ha, hb⟩
      · rintro ⟨⟨_, hab⟩, ha, hb⟩
        exact ⟨⟨ha, hb⟩, hab⟩
    calc ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * (sumDeg G U : ℝ)
        = ∑ U ∈ W.powerset, ∑ q ∈ P,
            if ({q.1, q.2} : Finset V) ⊆ U then p ^ U.card * (1 - p) ^ (W.card - U.card) else 0 := by
            refine sum_congr rfl fun U hU => ?_
            rw [hUdeg U hU, mul_sum]
            refine sum_congr rfl fun q _ => by split_ifs <;> ring
      _ = ∑ q ∈ P, ∑ U ∈ W.powerset.filter (fun U => ({q.1, q.2} : Finset V) ⊆ U),
            p ^ U.card * (1 - p) ^ (W.card - U.card) := by
            rw [sum_comm]
            refine sum_congr rfl fun q _ => (sum_filter _ _).symm
      _ = ∑ q ∈ P, p ^ (2 : ℕ) := by
            refine sum_congr rfl fun q hq => ?_
            simp only [P, mem_filter, mem_product] at hq
            have hsub : ({q.1, q.2} : Finset V) ⊆ W :=
              insert_subset hq.1.1 (singleton_subset_iff.mpr hq.1.2)
            have hne : q.1 ≠ q.2 := G.ne_of_adj hq.2
            rw [sum_powerset_binom_subset W {q.1, q.2} hsub p, card_pair hne]
      _ = p ^ 2 * (w * d₀) := by rw [sum_const, nsmul_eq_mul, hPcard]; ring
  -- Score function and averaging
  let score : Finset V → ℝ := fun U =>
    (U.card : ℝ) - (((triSet G W).filter fun t => t ⊆ U).card : ℝ) -
      (1 / (4 * p * d₀)) * (sumDeg G U : ℝ)
  have hexp_score : (1 / 4) * p * w ≤
      ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * score U := by
    have hrew : ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * score U =
        (∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * (U.card : ℝ)) -
        (∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) *
          (((triSet G W).filter fun t => t ⊆ U).card : ℝ)) -
        (1 / (4 * p * d₀)) * (∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) *
          (sumDeg G U : ℝ)) := by
      simp only [score, mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun U _ => by ring
    rw [hrew, hexp_card, hexp_tri, hexp_edges]
    have htri_le : p ^ 3 * ((triSet G W).card : ℝ) ≤ (1 / 2) * p * w := by
      have : p ^ 3 * ((triSet G W).card : ℝ) = p * (p ^ 2 * ((triSet G W).card : ℝ)) := by ring
      rw [this]; nlinarith
    have hedge_eq : (1 / (4 * p * d₀)) * (p ^ 2 * (w * d₀)) = (1 / 4) * p * w := by
      field_simp [ne_of_gt hp0, ne_of_gt hd0_pos]
    linarith
  have hex_U : ∃ U ∈ W.powerset, (1 / 4) * p * w ≤ score U := by
    by_contra hlt
    push Not at hlt
    have hlt_sum : ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * score U <
        ∑ U ∈ W.powerset, p ^ U.card * (1 - p) ^ (W.card - U.card) * ((1 / 4) * p * w) := by
      refine Finset.sum_lt_sum ?_ ⟨W, mem_powerset.mpr Subset.rfl, ?_⟩
      · intro U hU
        have hwt_nn : 0 ≤ p ^ U.card * (1 - p) ^ (W.card - U.card) :=
          mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (by linarith) _)
        exact mul_le_mul_of_nonneg_left (le_of_lt (hlt U hU)) hwt_nn
      · have hwt_pos : 0 < p ^ W.card * (1 - p) ^ (W.card - W.card) := by
          rw [Nat.sub_self, pow_zero, mul_one]
          exact pow_pos hp0 _
        exact mul_lt_mul_of_pos_left (hlt W (mem_powerset.mpr Subset.rfl)) hwt_pos
    rw [← sum_mul, sum_powerset_binom, one_mul] at hlt_sum
    linarith
  obtain ⟨U, hUpow, hUscore⟩ := hex_U
  have hUW : U ⊆ W := mem_powerset.mp hUpow
  obtain ⟨U', hU'U, hU'tf, hU'card⟩ := delete_triangles G W U hUW
  have hU'W : U' ⊆ W := hU'U.trans hUW
  have hsum_mono : (sumDeg G U' : ℝ) ≤ (sumDeg G U : ℝ) := by
    exact_mod_cast sumDeg_mono G hU'U
  have hU'card_R : (U.card : ℝ) - (((triSet G W).filter fun t => t ⊆ U).card : ℝ) ≤ (U'.card : ℝ) := by
    have hcast : (U.card : ℝ) ≤ (U'.card : ℝ) + (((triSet G W).filter fun t => t ⊆ U).card : ℝ) := by
      exact_mod_cast hU'card
    linarith
  have hU'score : (1 / 4) * p * w ≤ (U'.card : ℝ) - (1 / (4 * p * d₀)) * (sumDeg G U' : ℝ) := by
    have hcoeff : 0 ≤ 1 / (4 * p * d₀) := by positivity
    have h1 : (1 / (4 * p * d₀)) * (sumDeg G U' : ℝ) ≤ (1 / (4 * p * d₀)) * (sumDeg G U : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_mono hcoeff
    dsimp only [score] at hUscore
    linarith
  have hU'card_lb : (1 / 4) * p * w ≤ (U'.card : ℝ) := by
    have hnn : 0 ≤ (1 / (4 * p * d₀)) * (sumDeg G U' : ℝ) := by positivity
    linarith
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := lt_of_lt_of_le (by positivity) hU'card_lb
  have hU'avg_le : avgDeg G U' ≤ 4 * p * d₀ := by
    unfold avgDeg
    rw [div_le_iff₀ hU'pos]
    have h1 : (1 / (4 * p * d₀)) * (sumDeg G U' : ℝ) ≤ (U'.card : ℝ) := by
      have : 0 ≤ (1 / 4) * p * w := by positivity
      linarith
    have h2 : (sumDeg G U' : ℝ) ≤ (4 * p * d₀) * (U'.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * p * d₀)
      have hcancel : (4 * p * d₀) * ((1 / (4 * p * d₀)) * (sumDeg G U' : ℝ)) = (sumDeg G U' : ℝ) := by
        field_simp [ne_of_gt hpd_pos]
      linarith
    linarith
  obtain ⟨I, hIU', hIind, hIcard⟩ := shearer_triangle_free G U' hU'tf
  refine ⟨I, hIU'.trans hU'W, hIind, ?_⟩
  have hf_ge : shearerF (4 * p * d₀) ≤ shearerF (avgDeg G U') :=
    shearerF_anti (avgDeg_nonneg G U') hU'avg_le
  have hf_lb : Real.log (p * d₀) / (20 * p * d₀) ≤ shearerF (4 * p * d₀) := by
    unfold shearerF
    have hlog_ge : Real.log (p * d₀) ≤ Real.log (4 * p * d₀ + 10) :=
      Real.log_le_log hpd_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log (p * d₀) := Real.log_nonneg (by linarith)
    have hden_le : 4 * (4 * p * d₀ + 10) ≤ 20 * p * d₀ := by linarith
    calc Real.log (p * d₀) / (20 * p * d₀)
        ≤ Real.log (p * d₀) / (4 * (4 * p * d₀ + 10)) :=
          div_le_div_of_nonneg_left hlog_nn (by positivity) hden_le
      _ ≤ Real.log (4 * p * d₀ + 10) / (4 * (4 * p * d₀ + 10)) :=
          div_le_div_of_nonneg_right hlog_ge (by positivity)
  have hf_nn : 0 ≤ Real.log (p * d₀) / (20 * p * d₀) := by
    have : 0 ≤ Real.log (p * d₀) := Real.log_nonneg (by linarith)
    positivity
  have hcomb : ((1 / 4) * p * w) * (Real.log (p * d₀) / (20 * p * d₀)) ≤
      (U'.card : ℝ) * shearerF (avgDeg G U') :=
    mul_le_mul hU'card_lb (le_trans hf_lb hf_ge) hf_nn (le_of_lt hU'pos)
  have hcancel : ((1 / 4) * p * w) * (Real.log (p * d₀) / (20 * p * d₀)) =
      (w / (80 * d₀)) * Real.log (p * d₀) := by
    field_simp [ne_of_gt hp0, ne_of_gt hd0_pos]
    ring
  linarith

end ShearerAndAKS

/- ### Section 6: Main three-case dichotomy and `OMA.solution` -/

section MainProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma case1_embeds {n m : ℕ} (H : SimpleGraph (Fin n)) (col : H.Coloring (Fin 2))
    (hm : m = H.edgeSet.ncard) (_hm1 : 1 ≤ m) (hn2m : n ≤ 2 * m)
    (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (L : ℝ) (hL1 : 1 < L)
    (hd_pos : 0 < avgDeg G U)
    (hreg : ∀ v ∈ U, (degIn G U v : ℝ) ≤ 2 * avgDeg G U * L)
    (hU10 : 10 * (m : ℝ) ≤ (U.card : ℝ))
    (hS_large : 8 * (U.card : ℝ) * avgDeg G U * L ≤
      (((U ×ˢ U).filter fun p =>
        p.1 ≠ p.2 ∧ (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card ≤ 2).card : ℝ)) :
    EmbedsSub H Finset.univ G U := by
  let Spairs := (U ×ˢ U).filter fun p =>
    p.1 ≠ p.2 ∧ (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card ≤ 2
  let Sx : V → Finset V := fun x =>
    U.filter fun y => y ≠ x ∧ degIn G U y ≤ degIn G U x ∧
      (U.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 2
  have hsum_Sx : (Spairs.card : ℝ) ≤ 2 * ∑ x ∈ U, ((Sx x).card : ℝ) := by
    let P1 := Spairs.filter fun p => degIn G U p.2 ≤ degIn G U p.1
    let P2 := Spairs.filter fun p => degIn G U p.1 ≤ degIn G U p.2
    have hcov : Spairs ⊆ P1 ∪ P2 := by
      intro p hp
      rcases le_total (degIn G U p.2) (degIn G U p.1) with hle | hle
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hle⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hle⟩)
    have hP2_eq : P2.card = P1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P1, P2, Spairs, mem_filter, mem_product] at hp ⊢
        refine ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, ?_⟩, hp.2⟩
        have heq : (U.filter fun z => G.Adj p.2 z ∧ G.Adj p.1 z) =
            (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z) := by
          ext z; simp only [mem_filter]; tauto
        rw [heq]; exact hp.1.2.2
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [P1, Spairs, mem_filter, mem_product] at hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [P2, Spairs, mem_filter, mem_product]
        refine ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.1.symm, ?_⟩, hq.2⟩
        have heq : (U.filter fun z => G.Adj q.2 z ∧ G.Adj q.1 z) =
            (U.filter fun z => G.Adj q.1 z ∧ G.Adj q.2 z) := by
          ext z; simp only [mem_filter]; tauto
        rw [heq]; exact hq.1.2.2
    have hP1_eq : P1.card = ∑ x ∈ U, (Sx x).card := by
      have heq : P1 = (U ×ˢ U).filter fun p =>
          p.2 ≠ p.1 ∧ degIn G U p.2 ≤ degIn G U p.1 ∧
          (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card ≤ 2 := by
        ext ⟨x, y⟩; simp only [P1, Spairs, mem_filter, mem_product]; tauto
      rw [heq, card_filter_product U U (fun x y => y ≠ x ∧ degIn G U y ≤ degIn G U x ∧
        (U.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 2)]
    have hle_nat : Spairs.card ≤ 2 * ∑ x ∈ U, (Sx x).card := by
      have h1 := card_le_card hcov
      have h2 := card_union_le P1 P2
      omega
    have hcast : (Spairs.card : ℝ) ≤ 2 * ((∑ x ∈ U, (Sx x).card : ℕ) : ℝ) := by exact_mod_cast hle_nat
    simpa [Nat.cast_sum] using hcast
  have hex_x : ∃ x ∈ U, 4 * avgDeg G U * L ≤ ((Sx x).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : ∑ x ∈ U, ((Sx x).card : ℝ) < ∑ _x ∈ U, (4 * avgDeg G U * L) :=
      sum_lt_sum_of_nonempty hU hlt
    simp only [sum_const, nsmul_eq_mul] at h1
    linarith
  obtain ⟨x, hxU, hx_card⟩ := hex_x
  let X := U.filter (G.Adj x)
  let Y := (Sx x) \ X
  have hY_card : 2 * avgDeg G U * L ≤ (Y.card : ℝ) := by
    have h1 : (Sx x).card ≤ Y.card + X.card := card_le_card_sdiff_add_card
    have hcast : ((Sx x).card : ℝ) ≤ (Y.card : ℝ) + (X.card : ℝ) := by exact_mod_cast h1
    have hX_le : (X.card : ℝ) ≤ 2 * avgDeg G U * L := hreg x hxU
    linarith
  have hXY_edges : ∑ y ∈ Y, (X.filter (G.Adj y)).card ≤ 2 * Y.card := by
    calc ∑ y ∈ Y, (X.filter (G.Adj y)).card
        ≤ ∑ _y ∈ Y, 2 := by
          refine sum_le_sum fun y hy => ?_
          have hySx := (mem_sdiff.mp hy).1
          have hcomm := (mem_filter.mp hySx).2.2.2
          have heq : X.filter (G.Adj y) = U.filter fun z => G.Adj x z ∧ G.Adj y z := by
            ext z; simp only [X, mem_filter]; tauto
          rw [heq]; exact hcomm
      _ = 2 * Y.card := by simp [mul_comm]
  obtain ⟨X', hX'X, Y', hY'Y, hX'card, hY'card, hnoedge⟩ :=
    greedy_empty_bipartite G X Y 2 hXY_edges
  have hX'U : X' ⊆ U := hX'X.trans (filter_subset _ _)
  have hY'U : Y' ⊆ U := (hY'Y.trans sdiff_subset).trans (filter_subset _ _)
  have hdisjXY : Disjoint X' Y' := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact (mem_sdiff.mp (hY'Y hvY)).2 (hX'X hvX)
  let SideA := Finset.univ.filter fun i : Fin n => col i = 0
  let SideB := Finset.univ.filter fun i : Fin n => col i = 1
  let k := min Y'.card SideA.card
  let l := min X'.card SideB.card
  obtain ⟨A', hA'sub, hA'card, hA'max⟩ :=
    exists_high_deg_prefix SideA (fun i => H.degree i) k (min_le_right _ _)
  obtain ⟨B', hB'sub, hB'card, hB'max⟩ :=
    exists_high_deg_prefix SideB (fun i => H.degree i) l (min_le_right _ _)
  have hdisjAB : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h0 : col i = 0 := (mem_filter.mp (hA'sub hiA)).2
    have h1 : col i = 1 := (mem_filter.mp (hB'sub hiB)).2
    rw [h0] at h1; exact absurd h1 (by decide)
  obtain ⟨v₀, _⟩ := hU
  let eA : A' ≃ Fin A'.card := A'.equivFin
  let eB : B' ≃ Fin B'.card := B'.equivFin
  let eY : Y' ≃ Fin Y'.card := Y'.equivFin
  let eX : X' ≃ Fin X'.card := X'.equivFin
  have hA'le : A'.card ≤ Y'.card := by rw [hA'card]; exact min_le_left _ _
  have hB'le : B'.card ≤ X'.card := by rw [hB'card]; exact min_le_left _ _
  let σ₀ : Fin n → V := fun i =>
    if hiA : i ∈ A' then (eY.symm (Fin.castLE hA'le (eA ⟨i, hiA⟩))).1
    else if hiB : i ∈ B' then (eX.symm (Fin.castLE hB'le (eB ⟨i, hiB⟩))).1
    else v₀
  have hσ₀_A : ∀ i ∈ A', σ₀ i ∈ Y' := fun i hi => by
    simp only [σ₀, hi, ↓reduceDIte]; exact (eY.symm _).2
  have hσ₀_B : ∀ i ∈ B', σ₀ i ∈ X' := fun i hi => by
    have hnotA : i ∉ A' := fun h => Finset.disjoint_left.mp hdisjAB h hi
    simp only [σ₀, hnotA, hi, ↓reduceDIte]; exact (eX.symm _).2
  have hinj₀ : Set.InjOn σ₀ (A' ∪ B') := by
    intro a ha b hb hab
    simp only [Set.mem_union, mem_coe] at ha hb
    rcases ha with haA | haB <;> rcases hb with hbA | hbB
    · simp only [σ₀, haA, hbA, ↓reduceDIte] at hab
      have h1 := eY.symm.injective (Subtype.ext hab)
      exact congrArg Subtype.val (eA.injective (Fin.castLE_injective hA'le h1))
    · exfalso
      exact Finset.disjoint_left.mp hdisjXY (hσ₀_B b hbB) (hab ▸ hσ₀_A a haA)
    · exfalso
      exact Finset.disjoint_left.mp hdisjXY (hσ₀_B a haB) (hab.symm ▸ hσ₀_A b hbA)
    · have haNotA : a ∉ A' := fun h => Finset.disjoint_left.mp hdisjAB h haB
      have hbNotA : b ∉ A' := fun h => Finset.disjoint_left.mp hdisjAB h hbB
      simp only [σ₀, haNotA, hbNotA, haB, hbB, ↓reduceDIte] at hab
      have h1 := eX.symm.injective (Subtype.ext hab)
      exact congrArg Subtype.val (eB.injective (Fin.castLE_injective hB'le h1))
  have hmem₀ : ∀ i ∈ A' ∪ B', σ₀ i ∈ U := fun i hi => by
    rcases mem_union.mp hi with hiA | hiB
    · exact hY'U (hσ₀_A i hiA)
    · exact hX'U (hσ₀_B i hiB)
  have hadj₀ : ∀ i ∈ A' ∪ B', ∀ j ∈ A' ∪ B', H.Adj i j → ¬ G.Adj (σ₀ i) (σ₀ j) := by
    intro i hi j hj hij
    rcases mem_union.mp hi with hiA | hiB <;> rcases mem_union.mp hj with hjA | hjB
    · exfalso
      have h0i : col i = 0 := (mem_filter.mp (hA'sub hiA)).2
      have h0j : col j = 0 := (mem_filter.mp (hA'sub hjA)).2
      exact col.valid hij (h0i.trans h0j.symm)
    · intro hG
      exact hnoedge (σ₀ j) (hσ₀_B j hjB) (σ₀ i) (hσ₀_A i hiA) hG.symm
    · exact hnoedge (σ₀ i) (hσ₀_B i hiB) (σ₀ j) (hσ₀_A j hjA)
    · exfalso
      have h1i : col i = 1 := (mem_filter.mp (hB'sub hiB)).2
      have h1j : col j = 1 := (mem_filter.mp (hB'sub hjB)).2
      exact col.valid hij (h1i.trans h1j.symm)
  have hMA : ∀ i ∈ A', (degIn G U (σ₀ i) : ℝ) ≤ (degIn G U x : ℝ) := by
    intro i hi
    have hySx : σ₀ i ∈ Sx x := (mem_sdiff.mp (hY'Y (hσ₀_A i hi))).1
    exact_mod_cast (mem_filter.mp hySx).2.2.1
  have hMB : ∀ i ∈ B', (degIn G U (σ₀ i) : ℝ) ≤ 2 * avgDeg G U * L :=
    fun i hi => hreg (σ₀ i) (hX'U (hσ₀_B i hi))
  have hMB_avg : 2 * avgDeg G U ≤ 2 * avgDeg G U * L := by nlinarith
  have hn_R : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2m
  have hcond1 : B' = SideB ∨
      (2 * (m : ℝ) / ((B'.card : ℝ) + 1)) * (degIn G U x : ℝ) + 2 * (n : ℝ) ≤ (U.card : ℝ) := by
    by_cases hle : SideB.card ≤ X'.card
    · left
      have hBeq : B'.card = SideB.card := by rw [hB'card]; exact min_eq_right hle
      exact eq_of_subset_of_card_le hB'sub (le_of_eq hBeq.symm)
    · right
      have hBcard_eq : B'.card = X.card / 3 := by
        rw [hB'card]; dsimp only [l]; rw [min_eq_left (le_of_lt (lt_of_not_ge hle)), hX'card]
      have hdiv_gt : (degIn G U x : ℝ) / 3 < (B'.card : ℝ) + 1 := by
        have hnat : X.card < (X.card / 3 + 1) * 3 := by
          have := Nat.div_add_mod X.card 3
          have := Nat.mod_lt X.card (by decide : 0 < 3)
          omega
        have hcast : (degIn G U x : ℝ) < ((B'.card : ℝ) + 1) * 3 := by
          rw [hBcard_eq]; exact_mod_cast hnat
        linarith
      have hprod : (2 * (m : ℝ) / ((B'.card : ℝ) + 1)) * (degIn G U x : ℝ) ≤ 6 * (m : ℝ) := by
        have hpos : (0 : ℝ) < (B'.card : ℝ) + 1 :=
          add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith
      linarith
  have hcond2 : A' = SideA ∨
      ((m : ℝ) / ((A'.card : ℝ) + 1)) * (2 * avgDeg G U * L) + (n : ℝ) ≤ (U.card : ℝ) := by
    by_cases hle : SideA.card ≤ Y'.card
    · left
      have hAeq : A'.card = SideA.card := by rw [hA'card]; exact min_eq_right hle
      exact eq_of_subset_of_card_le hA'sub (le_of_eq hAeq.symm)
    · right
      have hAcard_eq : A'.card = Y'.card := by
        rw [hA'card]; dsimp only [k]; rw [min_eq_left (le_of_lt (lt_of_not_ge hle))]
      have hdiv_gt : (2 * avgDeg G U * L) / 3 < (A'.card : ℝ) + 1 := by
        have hnat : Y.card < (Y.card / 3 + 1) * 3 := by
          have := Nat.div_add_mod Y.card 3
          have := Nat.mod_lt Y.card (by decide : 0 < 3)
          omega
        have hcast : (Y.card : ℝ) < ((Y.card / 3 : ℕ) : ℝ) * 3 + 3 := by
          have : (Y.card : ℝ) < (((Y.card / 3 : ℕ) + 1 : ℕ) : ℝ) * 3 := by exact_mod_cast hnat
          push_cast at this; linarith
        have hY'ge : ((Y.card / 3 : ℕ) : ℝ) ≤ (A'.card : ℝ) := by
          rw [hAcard_eq]; exact_mod_cast hY'card
        linarith
      have hprod : ((m : ℝ) / ((A'.card : ℝ) + 1)) * (2 * avgDeg G U * L) ≤ 3 * (m : ℝ) := by
        have hpos : (0 : ℝ) < (A'.card : ℝ) + 1 :=
          add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith
      linarith
  exact bipartite_greedy_embedding H col m hm A' B' hA'sub hB'sub hA'max hB'max G U
    σ₀ hinj₀ hmem₀ hadj₀ (degIn G U x : ℝ) (2 * avgDeg G U * L) (Nat.cast_nonneg _)
    hMA hMB hMB_avg hcond1 hcond2

private lemma case2_embeds {n m : ℕ} (H : SimpleGraph (Fin n))
    (hm : m = H.edgeSet.ncard) (hm1 : 1 ≤ m) (hn2m : n ≤ 2 * m)
    (G : SimpleGraph V) (hno : ¬ K4star.IsContained G) (U : Finset V) (hU : U.Nonempty)
    (L : ℝ) (hL16 : 16 < L)
    (hU196 : 196 * (m : ℝ) ≤ (U.card : ℝ))
    (hd_large : 1000 * Real.sqrt ((m : ℝ) * L) ≤ avgDeg G U)
    (hS_small : (((U ×ˢ U).filter fun p =>
      p.1 ≠ p.2 ∧ (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card ≤ 2).card : ℝ) <
      8 * (U.card : ℝ) * avgDeg G U * L) :
    EmbedsSub H Finset.univ G U := by
  let Spairs := (U ×ˢ U).filter fun p =>
    p.1 ≠ p.2 ∧ (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card ≤ 2
  let Np : V → Finset V := fun x => U.filter fun y => G.Adj x y ∧ degIn G U y ≤ degIn G U x
  let tx : V → ℕ := fun x =>
    (Spairs.filter fun p => p.1 ∈ Np x ∧ p.2 ∈ Np x).card
  set d : ℝ := avgDeg G U
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hU
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hL_pos : 0 < L := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_large
  have hsum_Np : (U.card : ℝ) * d / 2 ≤ ∑ x ∈ U, ((Np x).card : ℝ) := by
    let Eall := (U ×ˢ U).filter fun p => G.Adj p.1 p.2
    let E1 := Eall.filter fun p => degIn G U p.2 ≤ degIn G U p.1
    let E2 := Eall.filter fun p => degIn G U p.1 ≤ degIn G U p.2
    have hcov : Eall ⊆ E1 ∪ E2 := by
      intro p hp
      rcases le_total (degIn G U p.2) (degIn G U p.1) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    have hE2_eq : E2.card = E1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [E1, E2, Eall, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [E1, Eall, mem_filter, mem_product] at hq
        exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq.1.1.2, hq.1.1.1⟩,
          hq.1.2.symm⟩, hq.2⟩, rfl⟩
    have hE1_eq : E1.card = ∑ x ∈ U, (Np x).card := by
      have heq : E1 = (U ×ˢ U).filter fun p => G.Adj p.1 p.2 ∧ degIn G U p.2 ≤ degIn G U p.1 := by
        ext ⟨x, y⟩; simp only [E1, Eall, mem_filter, mem_product]; tauto
      rw [heq, card_filter_product U U (fun x y => G.Adj x y ∧ degIn G U y ≤ degIn G U x)]
    have hle_nat : sumDeg G U ≤ 2 * ∑ x ∈ U, (Np x).card := by
      rw [sumDeg_eq_card_pairs]
      have h1 := card_le_card hcov
      have h2 := card_union_le E1 E2
      dsimp only [Eall] at h1
      omega
    have hsum_eq : (sumDeg G U : ℝ) = (U.card : ℝ) * d := by
      dsimp only [d, avgDeg]; exact (mul_div_cancel₀ _ (ne_of_gt hUpos)).symm
    have hcast : (sumDeg G U : ℝ) ≤ 2 * ∑ x ∈ U, ((Np x).card : ℝ) := by
      have : (sumDeg G U : ℝ) ≤ 2 * ((∑ x ∈ U, (Np x).card : ℕ) : ℝ) := by exact_mod_cast hle_nat
      simpa [Nat.cast_sum] using this
    linarith
  have hsum_tx : ∑ x ∈ U, (tx x : ℝ) ≤ 2 * (Spairs.card : ℝ) := by
    have hnat : ∑ x ∈ U, tx x ≤ 2 * Spairs.card := by
      unfold tx
      rw [card_filter_product_swap U Spairs (fun x p => p.1 ∈ Np x ∧ p.2 ∈ Np x)]
      calc ∑ p ∈ Spairs, (U.filter fun x => p.1 ∈ Np x ∧ p.2 ∈ Np x).card
          ≤ ∑ p ∈ Spairs, (U.filter fun x => G.Adj p.1 x ∧ G.Adj p.2 x).card := by
            refine sum_le_sum fun p _ => card_le_card fun x hx => ?_
            rw [mem_filter] at hx ⊢
            exact ⟨hx.1, (mem_filter.mp hx.2.1).2.1.symm, (mem_filter.mp hx.2.2).2.1.symm⟩
        _ ≤ ∑ _p ∈ Spairs, 2 := sum_le_sum fun p hp => (mem_filter.mp hp).2.2
        _ = 2 * Spairs.card := by simp [mul_comm]
    have hcast : ((∑ x ∈ U, tx x : ℕ) : ℝ) ≤ 2 * (Spairs.card : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  have hex_x : ∃ x ∈ U,
      0 ≤ 64 * L * (((Np x).card : ℝ) - (degIn G U x : ℝ) / 8 - d / 8) - (tx x : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ x ∈ U, (64 * L * (((Np x).card : ℝ) - (degIn G U x : ℝ) / 8 - d / 8) - (tx x : ℝ)) < 0 := by
      calc ∑ x ∈ U, (64 * L * (((Np x).card : ℝ) - (degIn G U x : ℝ) / 8 - d / 8) - (tx x : ℝ))
          < ∑ _x ∈ U, (0 : ℝ) := sum_lt_sum_of_nonempty hU hlt
        _ = 0 := by simp
    have hsum_degR : ∑ x ∈ U, (degIn G U x : ℝ) = (U.card : ℝ) * d := by
      have h1 : ∑ x ∈ U, (degIn G U x : ℝ) = (sumDeg G U : ℝ) := by unfold sumDeg; push_cast; rfl
      rw [h1]; dsimp only [d, avgDeg]; exact (mul_div_cancel₀ _ (ne_of_gt hUpos)).symm
    have hsum_ge : 0 < ∑ x ∈ U, (64 * L * (((Np x).card : ℝ) - (degIn G U x : ℝ) / 8 - d / 8) - (tx x : ℝ)) := by
      simp only [sum_sub_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul, hsum_degR]
      nlinarith [hsum_Np, hsum_tx, hS_small]
    linarith
  obtain ⟨x, hxU, hx_good⟩ := hex_x
  set S1 := Np x
  have hS1_ge_deg : (degIn G U x : ℝ) / 8 ≤ (S1.card : ℝ) := by
    have htx0 : (0 : ℝ) ≤ (tx x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hS1_ge_d : d / 8 ≤ (S1.card : ℝ) := by
    have htx0 : (0 : ℝ) ≤ (tx x : ℝ) := Nat.cast_nonneg _
    have hdeg0 : (0 : ℝ) ≤ (degIn G U x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htx_le : (tx x : ℝ) ≤ 64 * (S1.card : ℝ) * L := by
    have hdeg0 : (0 : ℝ) ≤ (degIn G U x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hS1_lb : 125 * Real.sqrt ((m : ℝ) * L) ≤ (S1.card : ℝ) := by linarith
  have hS1_pos : (0 : ℝ) < (S1.card : ℝ) := lt_of_lt_of_le (by positivity) hS1_lb
  have hS1_ne : S1.Nonempty := card_pos.mp (by exact_mod_cast hS1_pos)
  have hd1_le : avgDeg G S1 ≤ 9 * Real.sqrt L := by
    by_contra hgt
    push Not at hgt
    set d1 := avgDeg G S1
    have hsqrtL_gt4 : 4 < Real.sqrt L := by
      have : Real.sqrt 16 < Real.sqrt L := Real.sqrt_lt_sqrt (by norm_num) hL16
      have h16 : Real.sqrt 16 = 4 := by norm_num
      linarith
    let P2S1 := (S1 ×ˢ S1).filter fun p => p.1 ≠ p.2 ∧ ∃ w ∈ S1, G.Adj w p.1 ∧ G.Adj w p.2
    have hP2_sub : P2S1 ⊆ Spairs.filter fun p => p.1 ∈ S1 ∧ p.2 ∈ S1 := by
      intro p hp
      simp only [P2S1, mem_filter, mem_product] at hp
      obtain ⟨⟨hyS1, hzS1⟩, hyz, w, hwS1, hwy, hwz⟩ := hp
      have hyU : p.1 ∈ U := (mem_filter.mp hyS1).1
      have hzU : p.2 ∈ U := (mem_filter.mp hzS1).1
      have hxy : G.Adj x p.1 := (mem_filter.mp hyS1).2.1
      have hxz : G.Adj x p.2 := (mem_filter.mp hzS1).2.1
      have hxw : G.Adj x w := (mem_filter.mp hwS1).2.1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hyU, hzU⟩, hyz, ?_⟩, hyS1, hzS1⟩
      by_contra h3
      have hge3 : 3 ≤ (U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).card := by omega
      have hex_u : ((U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z) \ {x, w}).Nonempty := by
        rw [← card_pos]
        have h1 := card_le_card_sdiff_add_card (s := U.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z)
          (t := {x, w})
        have h2 : ({x, w} : Finset V).card ≤ 2 := by
          calc ({x, w} : Finset V).card ≤ ({w} : Finset V).card + 1 := card_insert_le x {w}
            _ = 2 := by simp
        omega
      obtain ⟨u, hu⟩ := hex_u
      have huF := mem_filter.mp (mem_sdiff.mp hu).1
      have huNot := (mem_sdiff.mp hu).2
      simp only [mem_insert, mem_singleton, not_or] at huNot
      exact hno (K4star_of_path2_and_common hxy hxz hxw hwy hwz huF.2.1.symm huF.2.2.symm
        hyz huNot.1 huNot.2)
    have hpaths_le : ∑ w ∈ S1, degIn G S1 w * (degIn G S1 w - 1) ≤ tx x := by
      have h1 : ∀ w ∈ S1, degIn G S1 w * (degIn G S1 w - 1) =
          (P2S1.filter fun p => G.Adj w p.1 ∧ G.Adj w p.2).card := by
        intro w hw
        let Nw := S1.filter (G.Adj w)
        have heq : P2S1.filter (fun p => G.Adj w p.1 ∧ G.Adj w p.2) =
            (Nw ×ˢ Nw).filter fun p => p.1 ≠ p.2 := by
          ext ⟨y, z⟩
          simp only [P2S1, Nw, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨⟨hy, hz⟩, hyz, _⟩, hwy, hwz⟩
            exact ⟨⟨⟨hy, hwy⟩, ⟨hz, hwz⟩⟩, hyz⟩
          · rintro ⟨⟨⟨hy, hwy⟩, ⟨hz, hwz⟩⟩, hyz⟩
            exact ⟨⟨⟨hy, hz⟩, hyz, w, hw, hwy, hwz⟩, hwy, hwz⟩
        rw [heq, card_filter_product Nw Nw (fun a b => a ≠ b)]
        have hNw : Nw.card = degIn G S1 w := rfl
        calc degIn G S1 w * (degIn G S1 w - 1)
            = Nw.card * (Nw.card - 1) := by rw [hNw]
          _ = ∑ _y ∈ Nw, (Nw.card - 1) := by simp
          _ = ∑ y ∈ Nw, (Nw.erase y).card := sum_congr rfl fun y hy => by
                have := card_erase_add_one hy; omega
          _ = ∑ y ∈ Nw, (Nw.filter fun z => y ≠ z).card := by
                refine sum_congr rfl fun y _ => ?_
                congr 1; ext z; simp only [mem_filter, mem_erase]; tauto
      rw [sum_congr rfl h1, card_filter_product_swap S1 P2S1 (fun w p => G.Adj w p.1 ∧ G.Adj w p.2)]
      calc ∑ p ∈ P2S1, (S1.filter fun w => G.Adj w p.1 ∧ G.Adj w p.2).card
          ≤ ∑ _p ∈ P2S1, 1 := by
            refine sum_le_sum fun p hp => ?_
            simp only [P2S1, mem_filter, mem_product] at hp
            exact C4_free_nhbd_sub hno (fun v hv => (mem_filter.mp hv).2.1) hp.1.1 hp.1.2 hp.2.1
        _ = P2S1.card := by simp
        _ ≤ tx x := card_le_card hP2_sub
    have hpaths_lb : (S1.card : ℝ) * (d1 * (d1 - 1)) ≤ (tx x : ℝ) := by
      have hcast : ∑ w ∈ S1, ((degIn G S1 w * (degIn G S1 w - 1) : ℕ) : ℝ) ≤ (tx x : ℝ) := by
        have h1 : ((∑ w ∈ S1, degIn G S1 w * (degIn G S1 w - 1) : ℕ) : ℝ) ≤ (tx x : ℝ) := by
          exact_mod_cast hpaths_le
        simpa [Nat.cast_sum] using h1
      have hterm : ∀ w ∈ S1, ((degIn G S1 w * (degIn G S1 w - 1) : ℕ) : ℝ) =
          (degIn G S1 w : ℝ) ^ 2 - (degIn G S1 w : ℝ) := by
        intro w _
        rcases Nat.eq_zero_or_pos (degIn G S1 w) with h0 | hp
        · simp [h0]
        · push_cast [Nat.cast_sub hp]; ring
      rw [sum_congr rfl hterm, sum_sub_distrib] at hcast
      have hcs := cauchy_schwarz_real S1 (fun w => (degIn G S1 w : ℝ))
      have hsumR : ∑ w ∈ S1, (degIn G S1 w : ℝ) = (S1.card : ℝ) * d1 := by
        have h1 : ∑ w ∈ S1, (degIn G S1 w : ℝ) = (sumDeg G S1 : ℝ) := by unfold sumDeg; push_cast; rfl
        rw [h1]; dsimp only [d1, avgDeg]; exact (mul_div_cancel₀ _ (ne_of_gt hS1_pos)).symm
      rw [hsumR] at hcs hcast
      have hsq_lb : (S1.card : ℝ) * d1 ^ 2 ≤ ∑ w ∈ S1, (degIn G S1 w : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hsq_sqrtL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL_pos)
    have hquad : 64 * L < d1 * (d1 - 1) := by nlinarith
    have hstrict : 64 * (S1.card : ℝ) * L < (S1.card : ℝ) * (d1 * (d1 - 1)) := by nlinarith
    linarith
  let k := min (S1.card / 3) n
  have hHsum_all : ∀ VH : Finset (Fin n), ∑ i ∈ VH, (VH.filter (H.Adj i)).card ≤ 2 * m := by
    intro VH
    calc ∑ i ∈ VH, (VH.filter (H.Adj i)).card
        ≤ ∑ i ∈ VH, H.degree i := sum_le_sum fun i _ => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact card_le_card fun j hj => (H.mem_neighborFinset i j).mpr (mem_filter.mp hj).2
      _ ≤ ∑ i : Fin n, H.degree i := sum_le_sum_of_subset (subset_univ VH)
      _ = 2 * m := by
          rw [hm, H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset,
            Set.ncard_eq_toFinset_card']
  obtain ⟨A, hAsub, hAcard, hAmax⟩ := exists_high_deg_prefix (Finset.univ : Finset (Fin n))
    (fun i => (Finset.univ.filter (H.Adj i)).card) k (by simp [k])
  have hAcard_le_third : (A.card : ℝ) ≤ (S1.card : ℝ) / 3 := by
    have h1 : A.card ≤ S1.card / 3 := by rw [hAcard]; exact min_le_left _ _
    have h2 : 3 * A.card ≤ S1.card := le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le S1.card 3)
    have hcast : 3 * (A.card : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast h2
    linarith
  have hcond_G1 : 64 * (m : ℝ) * (avgDeg G S1) ^ 2 + 2 * (S1.card : ℝ) * (A.card : ℝ) ≤
      (S1.card : ℝ) ^ 2 := by
    have hd1_sq : (avgDeg G S1) ^ 2 ≤ 81 * L := by
      have h1 : (avgDeg G S1) ^ 2 ≤ (9 * Real.sqrt L) ^ 2 :=
        pow_le_pow_left₀ (avgDeg_nonneg G S1) hd1_le 2
      have h2 : (9 * Real.sqrt L) ^ 2 = 81 * L := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hL_pos)]; ring
      linarith
    have hS1_sq : 15625 * ((m : ℝ) * L) ≤ (S1.card : ℝ) ^ 2 := by
      have h1 : (125 * Real.sqrt ((m : ℝ) * L)) ^ 2 ≤ (S1.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS1_lb 2
      have h2 : (125 * Real.sqrt ((m : ℝ) * L)) ^ 2 = 15625 * ((m : ℝ) * L) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    nlinarith
  obtain ⟨σ₀, hinj₀, hmem₀, hadj₀⟩ :=
    degeneracy_embedding H A m (hHsum_all A) G S1 hS1_ne hcond_G1
  have hS1U : S1 ⊆ U := filter_subset _ _
  by_cases hfull : n ≤ S1.card / 3
  · have hAeq : A = Finset.univ := by
      refine eq_of_subset_of_card_le (subset_univ A) ?_
      rw [card_univ, Fintype.card_fin, hAcard]; dsimp only [k]; rw [min_eq_right hfull]
    rw [hAeq] at hinj₀ hmem₀ hadj₀
    exact ⟨σ₀, hinj₀, fun i hi => hS1U (hmem₀ i hi), hadj₀⟩
  · have hAcard_eq : A.card = S1.card / 3 := by
      rw [hAcard]; dsimp only [k]; rw [min_eq_left (le_of_lt (lt_of_not_ge hfull))]
    have hA_deg : ∀ i ∈ A, (degIn G U (σ₀ i) : ℝ) ≤ 16 * (S1.card : ℝ) := by
      intro i hi
      have hle_x : degIn G U (σ₀ i) ≤ degIn G U x := (mem_filter.mp (hmem₀ i hi)).2.2
      have hcast : (degIn G U (σ₀ i) : ℝ) ≤ (degIn G U x : ℝ) := by exact_mod_cast hle_x
      linarith
    have havg_le : 2 * avgDeg G U ≤ 16 * (S1.card : ℝ) := by linarith
    have hdiv_gt : (S1.card : ℝ) / 3 < (A.card : ℝ) + 1 := by
      have hnat : S1.card < (S1.card / 3 + 1) * 3 := by
        have := Nat.div_add_mod S1.card 3
        have := Nat.mod_lt S1.card (by decide : 0 < 3)
        omega
      have hcast : (S1.card : ℝ) < ((A.card : ℝ) + 1) * 3 := by
        rw [hAcard_eq]; exact_mod_cast hnat
      linarith
    have hN_cond : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (16 * (S1.card : ℝ)) +
        2 * ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ (U.card : ℝ) := by
      have h1 : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (16 * (S1.card : ℝ)) ≤ 192 * (m : ℝ) := by
        have hpos : (0 : ℝ) < (A.card : ℝ) + 1 :=
          add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith
      have h2 : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ 2 * (m : ℝ) := by
        rw [card_univ, Fintype.card_fin]; exact_mod_cast hn2m
      linarith
    exact greedy_embedding H Finset.univ A m (hHsum_all Finset.univ) (subset_univ A) hAmax
      G U σ₀ hinj₀ (fun i hi => hS1U (hmem₀ i hi)) hadj₀
      (16 * (S1.card : ℝ)) hA_deg havg_le hN_cond

private lemma case3_embeds {n m : ℕ} (H : SimpleGraph (Fin n))
    (hm : m = H.edgeSet.ncard) (hm1 : 1 ≤ m) (hn2m : n ≤ 2 * m)
    (G : SimpleGraph V) (hno : ¬ K4star.IsContained G) (U : Finset V) (hU : U.Nonempty)
    (hN_eq : Fintype.card V = 20000000 * m)
    (hU_ge : (Fintype.card V : ℝ) / 4 ≤ (U.card : ℝ))
    (hd_small : avgDeg G U < 1000 * Real.sqrt ((m : ℝ) * Real.log (Fintype.card V : ℝ))) :
    EmbedsSub H Finset.univ G U := by
  let N := Fintype.card V
  set L : ℝ := Real.log (N : ℝ)
  set d : ℝ := avgDeg G U
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hN_ge : (20000000 : ℝ) ≤ (N : ℝ) := by
    have : 20000000 ≤ N := by omega
    exact_mod_cast this
  have hL16 : 16 < L := lt_of_lt_of_le log_twenty_million_gt_sixteen
    (Real.log_le_log (by norm_num) hN_ge)
  have hL_pos : 0 < L := by linarith
  have hN_R : (N : ℝ) = 20000000 * (m : ℝ) := by exact_mod_cast hN_eq
  have hU_m : 5000000 * (m : ℝ) ≤ (U.card : ℝ) := by linarith
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
  have hHsum_univ : ∑ i : Fin n, (Finset.univ.filter (H.Adj i)).card ≤ 2 * m := by
    apply le_of_eq
    calc ∑ i : Fin n, (Finset.univ.filter (H.Adj i)).card
        = ∑ i : Fin n, H.degree i := sum_congr rfl fun i _ => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
      _ = 2 * m := by
          rw [hm, H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset,
            Set.ncard_eq_toFinset_card']
  let W := U.filter fun v => (degIn G U v : ℝ) ≤ 2 * d
  have hWU : W ⊆ U := filter_subset _ _
  have hW_ge_U : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := markov_low_deg G U
  have hW_m : 2500000 * (m : ℝ) ≤ (W.card : ℝ) := by linarith
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by linarith
  have hW_ne : W.Nonempty := card_pos.mp (by exact_mod_cast hW_pos)
  set d₀ : ℝ := avgDeg G W
  have hn_R : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2m
  by_cases hd0_small : d₀ ≤ 200000 * Real.sqrt (m : ℝ)
  · have hcond : 64 * (m : ℝ) * d₀ ^ 2 + 2 * (W.card : ℝ) * ((Finset.univ : Finset (Fin n)).card : ℝ) ≤
        (W.card : ℝ) ^ 2 := by
      have hd0_sq : d₀ ^ 2 ≤ 40000000000 * (m : ℝ) := by
        have h1 : d₀ ^ 2 ≤ (200000 * Real.sqrt (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (avgDeg_nonneg G W) hd0_small 2
        have h2 : (200000 * Real.sqrt (m : ℝ)) ^ 2 = 40000000000 * (m : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
        linarith
      have hcard_univ : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ 2 * (m : ℝ) := by
        rw [card_univ, Fintype.card_fin]; exact hn_R
      nlinarith
    exact embedsSub_mono hWU (degeneracy_embedding H Finset.univ m hHsum_univ G W hW_ne hcond)
  · push Not at hd0_small
    have hd0_pos : 0 < d₀ := lt_of_lt_of_le (by positivity) (le_of_lt hd0_small)
    have hW_max : ∀ v ∈ W, (degIn G W v : ℝ) ≤ 2 * d := fun v hv =>
      le_trans (by exact_mod_cast degIn_mono G hWU v) (mem_filter.mp hv).2
    have hd0_le_2d : d₀ ≤ 2 * d := by
      dsimp only [d₀, avgDeg]
      rw [div_le_iff₀ hW_pos]
      calc (sumDeg G W : ℝ) = ∑ v ∈ W, (degIn G W v : ℝ) := by unfold sumDeg; push_cast; rfl
        _ ≤ ∑ _v ∈ W, (2 * d) := sum_le_sum hW_max
        _ = 2 * d * (W.card : ℝ) := by simp [mul_comm]
    have hd_pos : 0 < d := by linarith
    have hL_huge : 10000 < L := by
      have h1 : 200000 * Real.sqrt (m : ℝ) < 2000 * Real.sqrt ((m : ℝ) * L) := by linarith
      rw [Real.sqrt_mul (le_of_lt hm_pos)] at h1
      have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have h2 : 100 < Real.sqrt L := by nlinarith
      have h3 : (100 : ℝ) ^ 2 < Real.sqrt L ^ 2 :=
        pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      rw [Real.sq_sqrt (le_of_lt hL_pos)] at h3
      linarith
    have htri_le : ((triSet G W).card : ℝ) ≤ 2 * (W.card : ℝ) * (2 * d) * Real.sqrt (2 * d) :=
      triSet_card_le_of_no_K4star hno (by linarith) hW_max
    have hL6_le : L ^ 6 ≤ 720 * (N : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp L (le_of_lt hL_pos) 6
      rw [Real.exp_log (by linarith : (0 : ℝ) < (N : ℝ))] at h1
      have hfact : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfact, div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at h1
      linarith
    have hN_huge : (10 : ℝ) ^ 16 < (N : ℝ) := by
      have h1 : (10000 : ℝ) ^ 6 < L ^ 6 := pow_lt_pow_left₀ hL_huge (by norm_num) (by norm_num)
      have h2 : (10 : ℝ) ^ 16 * 720 < (10000 : ℝ) ^ 6 := by norm_num
      linarith
    let T := (triSet G W).card
    let p : ℝ := if T = 0 then 1 else min 1 (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ))))
    have hp0 : 0 < p := by
      dsimp only [p]
      split_ifs with hT0
      · norm_num
      · have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT0
        exact lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hptri : p ^ 2 * (T : ℝ) ≤ (W.card : ℝ) / 2 := by
      dsimp only [p]
      split_ifs with hT0
      · simp [hT0]; positivity
      · have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT0
        have hle : min 1 (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ)))) ≤
            Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ))) := min_le_right _ _
        have hnn : 0 ≤ min 1 (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ)))) :=
          le_min (by norm_num) (Real.sqrt_nonneg _)
        have hsq : (min 1 (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ))))) ^ 2 ≤
            (W.card : ℝ) / (2 * (T : ℝ)) := by
          calc _ ≤ (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ)))) ^ 2 := pow_le_pow_left₀ hnn hle 2
            _ = (W.card : ℝ) / (2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hTpos)
        have hcancel : (W.card : ℝ) / (2 * (T : ℝ)) * (T : ℝ) = (W.card : ℝ) / 2 := by
          field_simp [ne_of_gt hTpos]
        linarith
    have hpd16 : (N : ℝ) ≤ (p * d₀) ^ 16 := by
      by_cases hp_eq1 : p = 1
      · rw [hp_eq1, one_mul]
        have hd0_sq : 40000000000 * (m : ℝ) ≤ d₀ ^ 2 := by
          have h1 : (200000 * Real.sqrt (m : ℝ)) ^ 2 ≤ d₀ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (le_of_lt hd0_small) 2
          have h2 : (200000 * Real.sqrt (m : ℝ)) ^ 2 = 40000000000 * (m : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
          linarith
        have h16 : (40000000000 * (m : ℝ)) ^ 8 ≤ d₀ ^ 16 := by
          have hpow := pow_le_pow_left₀ (by positivity) hd0_sq 8
          have heq : (d₀ ^ 2) ^ 8 = d₀ ^ 16 := by ring
          linarith
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm8 : (m : ℝ) ≤ (m : ℝ) ^ 8 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1R (by norm_num)
        have hconst : (20000000 : ℝ) * (m : ℝ) ≤ (40000000000 * (m : ℝ)) ^ 8 := by
          rw [mul_pow]
          have hnum : (20000000 : ℝ) ≤ (40000000000 : ℝ) ^ 8 := by norm_num
          nlinarith
        linarith
      · have hTne : T ≠ 0 := by
          intro hT0; apply hp_eq1; simp [p, hT0]
        have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hTne
        have hp_eq : p = Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ))) := by
          dsimp only [p] at hp_eq1 ⊢
          rw [if_neg hTne] at hp_eq1 ⊢
          rcases min_cases (1 : ℝ) (Real.sqrt ((W.card : ℝ) / (2 * (T : ℝ)))) with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hp_eq1
          · exact h
        have hp2_ge : 1 / (4 * (2 * d) * Real.sqrt (2 * d)) ≤ p ^ 2 := by
          rw [hp_eq, Real.sq_sqrt (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hp4_ge : 1 / (16 * (2 * d) ^ 3) ≤ p ^ 4 := by
          have h1 := pow_le_pow_left₀ (by positivity) hp2_ge 2
          have hlhs : (1 / (4 * (2 * d) * Real.sqrt (2 * d))) ^ 2 = 1 / (16 * (2 * d) ^ 3) := by
            rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
            ring
          have hrhs : (p ^ 2) ^ 2 = p ^ 4 := by ring
          linarith
        have hp16_ge : 1 / (65536 * (2 * d) ^ 12) ≤ p ^ 16 := by
          have h1 := pow_le_pow_left₀ (by positivity) hp4_ge 4
          have hlhs : (1 / (16 * (2 * d) ^ 3)) ^ 4 = 1 / (65536 * (2 * d) ^ 12) := by
            rw [div_pow, one_pow, mul_pow]; ring
          have hrhs : (p ^ 4) ^ 4 = p ^ 16 := by ring
          linarith
        have h2d_sq : (2 * d) ^ 2 ≤ 4000000 * ((m : ℝ) * L) := by
          have h1 : 2 * d ≤ 2000 * Real.sqrt ((m : ℝ) * L) := by linarith
          have h2 := pow_le_pow_left₀ (by linarith) h1 2
          have h3 : (2000 * Real.sqrt ((m : ℝ) * L)) ^ 2 = 4000000 * ((m : ℝ) * L) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith
        have h2d_12 : (2 * d) ^ 12 ≤ (4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * L ^ 6 := by
          have h1 := pow_le_pow_left₀ (by positivity) h2d_sq 6
          have hlhs : ((2 * d) ^ 2) ^ 6 = (2 * d) ^ 12 := by ring
          have hrhs : (4000000 * ((m : ℝ) * L)) ^ 6 = (4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * L ^ 6 := by
            ring
          linarith
        have hd0_sq : 40000000000 * (m : ℝ) ≤ d₀ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) (le_of_lt hd0_small) 2
          have h2 : (200000 * Real.sqrt (m : ℝ)) ^ 2 = 40000000000 * (m : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
          linarith
        have hd0_16 : (40000000000 : ℝ) ^ 8 * (m : ℝ) ^ 8 ≤ d₀ ^ 16 := by
          have h1 := pow_le_pow_left₀ (by positivity) hd0_sq 8
          have hlhs : (40000000000 * (m : ℝ)) ^ 8 = (40000000000 : ℝ) ^ 8 * (m : ℝ) ^ 8 := by ring
          have hrhs : (d₀ ^ 2) ^ 8 = d₀ ^ 16 := by ring
          linarith
        have hnum_ge : (N : ℝ) * (65536 * (2 * d) ^ 12) ≤ d₀ ^ 16 := by
          have hstep1 : (N : ℝ) * (65536 * (2 * d) ^ 12) ≤
              (N : ℝ) * (65536 * ((4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * L ^ 6)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2d_12 (by norm_num)) (by linarith)
          have hstep2 : (N : ℝ) * (65536 * ((4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * L ^ 6)) ≤
              (N : ℝ) * (65536 * ((4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * (720 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hL6_le (by positivity)) (by norm_num))
              (by linarith)
          have hstep3 : (N : ℝ) * (65536 * ((4000000 : ℝ) ^ 6 * (m : ℝ) ^ 6 * (720 * (N : ℝ)))) =
              (65536 * (4000000 : ℝ) ^ 6 * 720 * 20000000 ^ 2) * (m : ℝ) ^ 8 := by
            rw [hN_R]; ring
          have hconst : (65536 * (4000000 : ℝ) ^ 6 * 720 * 20000000 ^ 2) ≤ (40000000000 : ℝ) ^ 8 := by
            norm_num
          have hstep4 : (65536 * (4000000 : ℝ) ^ 6 * 720 * 20000000 ^ 2) * (m : ℝ) ^ 8 ≤
              (40000000000 : ℝ) ^ 8 * (m : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
          linarith
        have hden_pos : (0 : ℝ) < 65536 * (2 * d) ^ 12 := by positivity
        rw [mul_pow]
        have h16_le : (1 / (65536 * (2 * d) ^ 12)) * d₀ ^ 16 ≤ p ^ 16 * d₀ ^ 16 :=
          mul_le_mul_of_nonneg_right hp16_ge (by positivity)
        have h16_ge : (N : ℝ) ≤ (1 / (65536 * (2 * d) ^ 12)) * d₀ ^ 16 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]; exact hnum_ge
        linarith
    have hpd_ge10 : 10 ≤ p * d₀ := by
      by_contra hlt
      push Not at hlt
      have h1 : (p * d₀) ^ 16 < (10 : ℝ) ^ 16 :=
        pow_lt_pow_left₀ hlt (mul_nonneg (le_of_lt hp0) (le_of_lt hd0_pos)) (by decide)
      linarith
    have hlog_pd : L / 16 ≤ Real.log (p * d₀) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((p * d₀) ^ 16) :=
        Real.log_le_log (by linarith) hpd16
      rw [Real.log_pow] at h1
      push_cast at h1
      dsimp only [L]
      linarith
    obtain ⟨I, hIW, hIind, hIcard_lb⟩ :=
      aks_of_triangles G W hW_ne hd0_pos p hp0 hp1 hptri hpd_ge10
    have hI_lb : (U.card : ℝ) * L / (5120 * d) ≤ (I.card : ℝ) := by
      have h1 : (W.card : ℝ) / (80 * d₀) * (L / 16) ≤ (I.card : ℝ) := by
        have hnn : (0 : ℝ) ≤ (W.card : ℝ) / (80 * d₀) :=
          div_nonneg (Nat.cast_nonneg _) (by linarith)
        have := mul_le_mul_of_nonneg_left hlog_pd hnn
        linarith
      have h2 : (U.card : ℝ) / (320 * d) ≤ (W.card : ℝ) / (80 * d₀) := by
        calc (U.card : ℝ) / (320 * d)
            = ((U.card : ℝ) / 2) / (160 * d) := by ring
          _ ≤ (W.card : ℝ) / (160 * d) := div_le_div_of_nonneg_right hW_ge_U (by linarith)
          _ ≤ (W.card : ℝ) / (80 * d₀) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      have h3 : ((U.card : ℝ) / (320 * d)) * (L / 16) = (U.card : ℝ) * L / (5120 * d) := by ring
      have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ L / 16)
      linarith
    have hI_pos : (0 : ℝ) < (I.card : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos hU_pos hL_pos) (by linarith)) hI_lb
    have hI_ne : I.Nonempty := card_pos.mp (by exact_mod_cast hI_pos)
    by_cases hfull : n ≤ I.card
    · exact embedsSub_of_indep hU (hIW.trans hWU) hIind (by rw [card_univ, Fintype.card_fin]; exact hfull)
    · push Not at hfull
      obtain ⟨A, hAsub, hAcard, hAmax⟩ := exists_high_deg_prefix (Finset.univ : Finset (Fin n))
        (fun i => (Finset.univ.filter (H.Adj i)).card) I.card
        (by rw [card_univ, Fintype.card_fin]; exact le_of_lt hfull)
      obtain ⟨σ₀, hinj₀, hmemI, hadj₀⟩ :=
        embedsSub_of_indep_into hI_ne hIind (by rw [hAcard])
      have hA_deg : ∀ i ∈ A, (degIn G U (σ₀ i) : ℝ) ≤ 2 * d := fun i hi =>
        (mem_filter.mp (hIW (hmemI i hi))).2
      have hN_cond : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (2 * d) +
          2 * ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ (U.card : ℝ) := by
        have hI_le_A1 : (U.card : ℝ) * L / (5120 * d) ≤ (A.card : ℝ) + 1 := by
          rw [hAcard]; linarith only [hI_lb]
        have h1 : 4 * (m : ℝ) / ((A.card : ℝ) + 1) ≤
            4 * (m : ℝ) / ((U.card : ℝ) * L / (5120 * d)) :=
          div_le_div_of_nonneg_left (by linarith only [hm_pos])
            (div_pos (mul_pos hU_pos hL_pos) (by linarith only [hd_pos])) hI_le_A1
        have h2 : (4 * (m : ℝ) / ((U.card : ℝ) * L / (5120 * d))) * (2 * d) =
            40960 * (m : ℝ) * d ^ 2 / ((U.card : ℝ) * L) := by
          rw [div_div_eq_mul_div, div_mul_eq_mul_div]
          congr 1; ring
        have h3 : (4 * (m : ℝ) / ((A.card : ℝ) + 1)) * (2 * d) ≤
            40960 * (m : ℝ) * d ^ 2 / ((U.card : ℝ) * L) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (by linarith only [hd_pos])
        have hd_sq : d ^ 2 ≤ 1000000 * ((m : ℝ) * L) := by
          have hsq := pow_le_pow_left₀ (le_of_lt hd_pos) (le_of_lt hd_small) 2
          have hrhs : (1000 * Real.sqrt ((m : ℝ) * L)) ^ 2 = 1000000 * ((m : ℝ) * L) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hm_pos) (le_of_lt hL_pos))]; ring
          exact hrhs ▸ hsq
        have h4 : 40960 * (m : ℝ) * d ^ 2 / ((U.card : ℝ) * L) ≤ 8192 * (m : ℝ) := by
          rw [div_le_iff₀ (mul_pos hU_pos hL_pos)]
          have hnum1 := mul_le_mul_of_nonneg_left hd_sq
            (by linarith only [hm_pos] : (0 : ℝ) ≤ 40960 * (m : ℝ))
          have hnum2 : 40960 * (m : ℝ) * (1000000 * ((m : ℝ) * L)) =
              40960000000 * (m : ℝ) ^ 2 * L := by ring
          have hden1 := mul_le_mul_of_nonneg_left hU_m
            (mul_nonneg (by linarith only [hm_pos] : (0 : ℝ) ≤ 8192 * (m : ℝ)) (le_of_lt hL_pos))
          have hdenl : 8192 * (m : ℝ) * L * (5000000 * (m : ℝ)) =
              40960000000 * (m : ℝ) ^ 2 * L := by ring
          have hdenr : 8192 * (m : ℝ) * L * (U.card : ℝ) =
              8192 * (m : ℝ) * ((U.card : ℝ) * L) := by ring
          linarith only [hnum1, hnum2, hden1, hdenl, hdenr]
        have hcard_univ : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ 2 * (m : ℝ) := by
          rw [card_univ, Fintype.card_fin]; exact hn_R
        linarith only [h3, h4, hcard_univ, hU_m, hm_pos]
      exact greedy_embedding H Finset.univ A m hHsum_univ (subset_univ A) hAmax
        G U σ₀ hinj₀ (fun i hi => hWU (hIW (hmemI i hi))) hadj₀ (2 * d) hA_deg le_rfl hN_cond

end MainProof

end OMA.P_Erdos567_erdos_567_parts_iii_R2_H2

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R2.H2 := by
  refine ⟨20000000, by norm_num, ?_⟩
  intro n H hconn hn2 hbip C
  by_cases hK4 : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.K4star.IsContained C
  · exact Or.inl hK4
  · right
    let m := H.edgeSet.ncard
    have hnoiso : ∀ v : Fin n, 0 < H.degree v := fun v => by
      obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
        by_cases hv0 : v.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      obtain ⟨p⟩ := hconn.preconnected v w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ y _ hvy _ =>
        exact Finset.card_pos.mpr ⟨y, (H.mem_neighborFinset v y).mpr hvy⟩
    have hn2m : n ≤ 2 * m := by
      have hsum : ∑ v : Fin n, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      have hge : n ≤ ∑ v : Fin n, H.degree v := by
        calc n = ∑ _v : Fin n, 1 := by simp
          _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum fun v _ => hnoiso v
      have hncard : m = H.edgeFinset.card := by
        dsimp only [m]; rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      omega
    have hm1 : 1 ≤ m := by omega
    have hN_eq : Fintype.card (Fin (20000000 * m)) = 20000000 * m := Fintype.card_fin _
    have hN12 : 12 ≤ Fintype.card (Fin (20000000 * m)) := by rw [hN_eq]; omega
    obtain ⟨U, hU_ge, hreg⟩ := OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.regularization C hN12
    have hN_R : (Fintype.card (Fin (20000000 * m)) : ℝ) = 20000000 * (m : ℝ) := by
      exact_mod_cast hN_eq
    have hU_m : 5000000 * (m : ℝ) ≤ (U.card : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hU_pos)
    set L : ℝ := Real.log (Fintype.card (Fin (20000000 * m)) : ℝ)
    have hL16 : 16 < L := by
      have h20 : (20000000 : ℝ) ≤ (Fintype.card (Fin (20000000 * m)) : ℝ) := by linarith
      exact lt_of_lt_of_le OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.log_twenty_million_gt_sixteen
        (Real.log_le_log (by norm_num) h20)
    have hembed : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.EmbedsSub H Finset.univ C U := by
      by_cases hd0 : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg C U = 0
      · have hsum0 : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.sumDeg C U = 0 := by
          unfold OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg at hd0
          have h1 : (OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.sumDeg C U : ℝ) = 0 :=
            (div_eq_zero_iff.mp hd0).resolve_right (ne_of_gt hU_pos)
          exact_mod_cast h1
        have hind : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.IsIndep C U := by
          intro x hx y hy hadj
          have h1 : 0 < OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.degIn C U x :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
          have h2 : OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.degIn C U x ≤
              OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.sumDeg C U :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
          omega
        have hcard : (Finset.univ : Finset (Fin n)).card ≤ U.card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have h1 : (n : ℝ) ≤ (U.card : ℝ) := by
            have hnR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2m
            linarith
          exact_mod_cast h1
        exact OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.embedsSub_of_indep hU_ne Finset.Subset.rfl hind hcard
      · have hd_pos : 0 < OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg C U :=
          lt_of_le_of_ne (OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg_nonneg C U) (Ne.symm hd0)
        by_cases hCase1 : 8 * (U.card : ℝ) * OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg C U * L ≤
            (((U ×ˢ U).filter fun p =>
              p.1 ≠ p.2 ∧ (U.filter fun z => C.Adj p.1 z ∧ C.Adj p.2 z).card ≤ 2).card : ℝ)
        · exact OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.case1_embeds H hbip.some rfl hm1 hn2m
            C U hU_ne L (by linarith) hd_pos hreg (by linarith) hCase1
        · push Not at hCase1
          by_cases hCase2 : 1000 * Real.sqrt ((m : ℝ) * L) ≤
              OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.avgDeg C U
          · exact OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.case2_embeds H rfl hm1 hn2m
              C hK4 U hU_ne L hL16 (by linarith) hCase2 hCase1
          · push Not at hCase2
            exact OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.case3_embeds H rfl hm1 hn2m
              C hK4 U hU_ne hN_eq hU_ge hCase2
    exact OMA.P_Erdos567_erdos_567_parts_iii_R2_H2.isContained_compl_of_embedsSub hembed
