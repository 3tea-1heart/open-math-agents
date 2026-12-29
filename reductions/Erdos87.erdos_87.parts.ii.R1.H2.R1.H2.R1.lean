import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1_H2_R1

-- Reduction Erdos87.erdos_87.parts.ii.R1.H2.R1.H2.R1 of step Erdos87.erdos_87.parts.ii.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
H1 and H2 are proved here as bounded_gap and forcing_bounds. H3 remains open.

A two-color Ramsey bound with unequal weights controls a graph of small
maximum degree. Greedily pruning along a maximum independent set yields a
large mixed neighborhood in a coloring with no monochromatic clique of
the prescribed size. Iteration costs a factor of 1024 per clique vertex.
Pairing nonadjacent vertices also treats graphs of small order.

At a first failure of the comparison, minimize the forcing order, then
the target order, then the number of edges. Count labeled monochromatic
copies in a larger host: deleting a vertex from each of at most t copies
would give avoidance on r vertices. Apply this test to every subgraph
and count its automorphisms. H3 retains the resulting bounds and the
avoidance witnesses at all smaller thresholds.

The block coloring and first moment arguments build on sections 1 and 2
of the Erdős Problem a Day working report at https://erdosproblemaday.com/report/87 .
The sparse Ramsey argument draws on the Erdős–Szemerédi method in section
5.1 of Asaf Shapira, Topics in Extremal Combinatorics,
https://www.math.tau.ac.il/~asafico/topics-15/topics.pdf .
-/

open Finset SimpleGraph

namespace Chromatic87
variable {n k r : ℕ}

lemma deletion_colors (G : SimpleGraph (Fin n)) (hk : 2 ≤ k)
    (hmin : ∀ d : ℕ, d < n → ∀ D : SimpleGraph (Fin d),
      (∃ f : Fin d → Fin n, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)) →
      ¬ (∀ c : Fin d → Fin (k-1), ∃ u v, D.Adj u v ∧ c u = c v))
    (v : Fin n) : ∃ c : Fin n → Fin (k-1),
      ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y := by
  classical
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    have h := hmin n (Nat.lt_succ_self n) (G.comap v.succAbove)
      ⟨v.succAbove, Fin.succAbove_right_injective, fun _ _ h => h⟩
    push Not at h
    obtain ⟨c, hc⟩ := h
    let C := Function.extend v.succAbove c (fun _ => (⟨0, by omega⟩ : Fin (k-1)))
    refine ⟨C, fun x y hxy hx hy => ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    unfold C
    rw [Function.Injective.extend_apply Fin.succAbove_right_injective,
      Function.Injective.extend_apply Fin.succAbove_right_injective]
    exact hc i j hxy

lemma degree_obstruction (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v)
    (hdel : ∀ v : Fin n, ∃ c : Fin n → Fin (k-1),
      ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y)
    (v : Fin n) : k-1 ≤ G.degree v := by
  classical
  obtain ⟨c, hc⟩ := hdel v
  have hall : Function.Surjective (fun w : G.neighborSet v => c w) := by
    intro i
    obtain ⟨x, y, he, heq⟩ := hh (fun z => if z = v then i else c z)
    by_cases hx : x = v
    · subst x
      exact ⟨⟨y, he⟩, by simpa [he.ne.symm] using heq.symm⟩
    by_cases hy : y = v
    · subst y
      exact ⟨⟨x, he.symm⟩, by simpa [he.ne] using heq⟩
    exact absurd (by simpa [hx, hy] using heq) (hc x y he hx hy)
  simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using
    Fintype.card_le_of_surjective _ hall

lemma edges_lower (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, k-1 ≤ G.degree v) :
    n * (k-1) ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hd v))

lemma constant_on_edges {α : Type*} (G : SimpleGraph (Fin n))
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v)
    (hdel : ∀ v : Fin n, ∃ c : Fin n → Fin (k-1),
      ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y)
    (f : Fin n → α) (hf : ∀ u v, G.Adj u v → f u = f v) (x y : Fin n) :
    f x = f y := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := hdel x
  obtain ⟨d, hd⟩ := hdel y
  obtain ⟨i, j, he, heq⟩ := hh (fun i => if f i = f x then d i else c i)
  have hij := hf i j he
  by_cases h : f i = f x
  · have h' := hij.symm.trans h
    have hi : i ≠ y := fun hiy => hne (h.symm.trans (congrArg f hiy))
    have hj : j ≠ y := fun hjy => hne (h'.symm.trans (congrArg f hjy))
    exact hd i j he hi hj (by simpa [h, h'] using heq)
  · have h' : f j ≠ f x := fun hj => h (hij.trans hj)
    exact hc i j he (mt (congrArg f) h) (mt (congrArg f) h') (by simpa [h, h'] using heq)

/-- Partition the host into at most k-1 blocks of size ≤ n-1.
Red edges go between blocks and blue edges stay inside one block. -/
lemma block_avoidance (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v)
    (hdel : ∀ v : Fin n, ∃ c : Fin n → Fin (k-1),
      ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y)
    (hsize : r ≤ (k-1)*(n-1)) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (Fin (k-1) × Fin (n-1)) by simpa using hsize)
  let C := (⊤ : SimpleGraph (Fin (k-1))).comap (fun i => (e i).1)
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨f, _, he⟩
    obtain ⟨u, v, h, hc⟩ := hh (fun i => (e (f i)).1)
    exact (show (e (f u)).1 ≠ (e (f v)).1 from he u v h) hc
  · rintro ⟨f, hfi, he⟩
    have hl : ∀ u v, G.Adj u v → (e (f u)).1 = (e (f v)).1 :=
      fun u v h => Classical.byContradiction fun hne => (he u v h).2 hne
    have hi : Function.Injective (fun i => (e (f i)).2) := by
      intro i j hij
      exact hfi (e.injective (Prod.ext (constant_on_edges G hh hdel _ hl i j) hij))
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    omega

/-- A prescribed set of d edges has at most two monochromatic patterns. -/
lemma patterns {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α) :
    (Finset.univ.filter (fun C : Finset α => F ⊆ C ∨ Disjoint F C)).card ≤
      2 * 2 ^ (Fintype.card α - F.card) := by
  let S := (Finset.univ \ F).powerset
  have hs : S.card = 2 ^ (Fintype.card α - F.card) := by
    rw [show S = (Finset.univ \ F).powerset from rfl, card_powerset,
      card_sdiff_of_subset (subset_univ F), card_univ]
  have hi : (Finset.univ.filter (fun C : Finset α => F ⊆ C ∨ Disjoint F C)) ⊆
      S.image (fun X => F ∪ X) ∪ S := by
    intro C hC
    apply mem_union.mpr
    rcases (mem_filter.mp hC).2 with h | h
    · left
      apply mem_image.mpr
      refine ⟨C \ F, mem_powerset.mpr ?_, union_sdiff_of_subset h⟩
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
    · right
      apply mem_powerset.mpr
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i, fun hF => disjoint_left.mp h hF hi⟩
  apply le_trans (card_le_card hi)
  apply le_trans (card_union_le _ _)
  rw [← hs, two_mul]
  exact Nat.add_le_add_right card_image_le _

lemma count_patterns {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (E : β → Finset α) {a d : ℕ} (hd : d ≤ Fintype.card α) (hc : ∀ f, (E f).card = d)
    (hm : ∀ C : Finset α, a ≤ (Finset.univ.filter
      (fun f => E f ⊆ C ∨ Disjoint (E f) C)).card) :
    a * 2 ^ d ≤ 2 * Fintype.card β := by
  let R := fun (C : Finset α) (f : β) => E f ⊆ C ∨ Disjoint (E f) C
  have h : (Finset.univ : Finset (Finset α)).card * a ≤
      (Finset.univ : Finset β).card * (2 * 2 ^ (Fintype.card α - d)) := by
    apply Finset.card_mul_le_card_mul R
    · exact fun C _ => hm C
    · intro f _
      rw [← hc f]
      exact patterns (E f)
  rw [card_univ, card_univ, Fintype.card_finset] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (Fintype.card α - d) by positivity)
  calc
    _ = 2 ^ (Fintype.card α - d + d) * a := by rw [pow_add]; ring
    _ ≤ _ := by rw [Nat.sub_add_cancel hd]; exact h.trans_eq (by ring)

open scoped Sym2

lemma edge_patterns (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Sym2 (Fin r))) (f : Fin n ↪ Fin r)
    (h : (∀ u v, G.Adj u v → (fromEdgeSet (C : Set (Sym2 (Fin r)))).Adj (f u) (f v)) ∨
      (∀ u v, G.Adj u v → (fromEdgeSet (C : Set (Sym2 (Fin r))))ᶜ.Adj (f u) (f v))) :
    G.edgeFinset.image (Sym2.map f) ⊆ C ∨ Disjoint (G.edgeFinset.image (Sym2.map f)) C := by
  rcases h with h | h
  · left
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      exact (fromEdgeSet_adj _).mp (h _ _ hij) |>.1
  · right
    apply Finset.disjoint_left.mpr
    intro x hx hC
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      exact (h i j hij).2 ((fromEdgeSet_adj _).mpr ⟨hC, f.injective.ne hij.ne⟩)

lemma auto_count (G : SimpleGraph (Fin n)) (S : Finset (Fin n ↪ Fin r))
    (f : Fin n → Fin r) (hf : Function.Injective f)
    (hs : ∀ σ : G ≃g G, (⟨f ∘ σ, hf.comp σ.injective⟩ : Fin n ↪ Fin r) ∈ S) :
    Nat.card (G ≃g G) ≤ S.card := by
  let F : (G ≃g G) → ↥S := fun σ => ⟨⟨f ∘ σ, hf.comp σ.injective⟩, hs σ⟩
  have hinj : Function.Injective F := by
    intro σ τ h
    apply RelIso.ext
    intro i
    exact hf (congrArg (fun x : ↥S => x.val i) h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective F hinj

/-- If every r-set supports a copy, deleting one vertex at a time gives
at least t+1 different supports on r+t vertices. Each yields all its relabelings. -/
lemma deletion_count {N : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (S : Finset (Fin n ↪ Fin N))
    (hcover : ∀ U : Finset (Fin N), r ≤ U.card →
      ∃ f : Fin n → Fin N, ∃ hf : Function.Injective f, (∀ i, f i ∈ U) ∧
        ∀ σ : G ≃g G, (⟨f ∘ σ, hf.comp σ.injective⟩ : Fin n ↪ Fin N) ∈ S)
    (t : ℕ) (U : Finset (Fin N)) (hu : r+t ≤ U.card) :
    (t+1) * Nat.card (G ≃g G) ≤ (S.filter (fun f => ∀ i, f i ∈ U)).card := by
  classical
  induction t generalizing U with
  | zero =>
    obtain ⟨f, hf, hU, hS⟩ := hcover U (by omega)
    rw [zero_add, one_mul]
    exact auto_count G _ f hf (fun σ => mem_filter.mpr ⟨hS σ, fun i => hU (σ i)⟩)
  | succ t ih =>
    obtain ⟨f, hf, hU, hS⟩ := hcover U (by omega)
    let x := f ⟨0, hn⟩
    let A := S.filter (fun g => ∀ i, g i ∈ U)
    let B := S.filter (fun g => ∀ i, g i ∈ U.erase x)
    have hsub : B ⊆ A := by
      intro g hg
      obtain ⟨h1, h2⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨h1, fun i => (mem_erase.mp (h2 i)).2⟩
    have h₁ : (t+1) * Nat.card (G ≃g G) ≤ B.card := by
      apply ih
      rw [card_erase_of_mem (show x ∈ U from hU _)]
      omega
    have h₂ : Nat.card (G ≃g G) ≤ (A \ B).card := by
      apply auto_count G _ f hf
      intro σ
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨hS σ, fun i => hU (σ i)⟩, ?_⟩
      intro h
      obtain ⟨i, hi⟩ := σ.surjective (⟨0, hn⟩ : Fin n)
      have he := (mem_filter.mp h).2 i
      exact (mem_erase.mp he).1 (congrArg f hi)
    change _ ≤ A.card
    rw [Nat.succ_mul, ← card_sdiff_add_card_eq_card hsub, add_comm (A \ B).card]
    exact Nat.add_le_add h₁ h₂

/-- A counting bound with both a deletion allowance and the full automorphism factor. -/
lemma alteration (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (t : ℕ)
    (hsmall : 2 * (r+t).descFactorial n < (t+1) * Nat.card (G ≃g G) * 2 ^ G.edgeFinset.card) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)) := by
  classical
  by_contra h
  have force (X : SimpleGraph (Fin r)) :
      ∃ f : Fin n → Fin r, Function.Injective f ∧
       ((∀ u v, G.Adj u v → X.Adj (f u) (f v)) ∨ (∀ u v, G.Adj u v → Xᶜ.Adj (f u) (f v))) := by
    by_contra! hno
    apply h
    refine ⟨X, ?_, ?_⟩
    · rintro ⟨f, hf, he⟩
      obtain ⟨i, j, hij, hn⟩ := (hno f hf).1
      exact hn (he i j hij)
    · rintro ⟨f, hf, he⟩
      obtain ⟨i, j, hij, hn⟩ := (hno f hf).2
      exact hn (he i j hij)
  let E := fun f : Fin n ↪ Fin (r+t) => G.edgeFinset.image (Sym2.map f)
  have hc (f : Fin n ↪ Fin (r+t)) : (E f).card = G.edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective f.injective)
  obtain ⟨f, hf, -⟩ := force ⊥
  have hd : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin (r+t))) := by
    rw [← hc ((⟨f, hf⟩ : Fin n ↪ Fin r).trans (Fin.castLEEmb (Nat.le_add_right _ t)))]
    exact card_le_univ _
  have hall (C : Finset (Sym2 (Fin (r+t)))) : (t+1) * Nat.card (G ≃g G) ≤
      (Finset.univ.filter (fun f => E f ⊆ C ∨ Disjoint (E f) C)).card := by
    let S := Finset.univ.filter (fun f => E f ⊆ C ∨ Disjoint (E f) C)
    have hcover (U : Finset (Fin (r+t))) (hU : r ≤ U.card) :
        ∃ g : Fin n → Fin (r+t), ∃ hg : Function.Injective g, (∀ i, g i ∈ U) ∧
          ∀ σ : G ≃g G, (⟨g ∘ σ, hg.comp σ.injective⟩ : Fin n ↪ Fin (r+t)) ∈ S := by
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin r) ≤ Fintype.card ↥U by simpa using hU)
      let e : Fin r → Fin (r+t) := fun i => (ι i).val
      have ie : Function.Injective e := fun _ _ h => ι.injective (Subtype.ext h)
      obtain ⟨g, hg, hcopy⟩ := force ((fromEdgeSet (C : Set (Sym2 (Fin (r+t))))).comap e)
      refine ⟨e ∘ g, ie.comp hg, fun i => (ι (g i)).property, fun σ => ?_⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, edge_patterns G C _ ?_⟩
      rcases hcopy with he | he
      · exact Or.inl fun _ _ h => he _ _ (σ.map_adj_iff.mpr h)
      · right
        intro i j hij
        have h' := he _ _ (σ.map_adj_iff.mpr hij)
        exact ⟨ie.ne h'.1, h'.2⟩
    exact (deletion_count G hn S hcover t Finset.univ (by simp)).trans
      (card_filter_le _ _)
  have hcount := count_patterns E hd hc hall
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at hcount
  exact hsmall.not_ge hcount

lemma order_lower (G : SimpleGraph (Fin n))
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v) : k ≤ n := by
  by_contra! h
  let e := Fin.castLEEmb (show n ≤ k-1 by omega)
  obtain ⟨u,v,he,heq⟩ := hh e
  exact he.ne (e.injective heq)

lemma auto_pos (G : SimpleGraph (Fin n)) : 0 < Nat.card (G ≃g G) := by
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨SimpleGraph.Iso.refl⟩, ?_⟩
  apply Finite.of_injective (fun σ : G ≃g G => (fun i => σ i) : (G ≃g G) → (Fin n → Fin n))
  intro σ τ h
  exact RelIso.ext (fun i => congrFun h i)

lemma exponential_threshold {e : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (hedge : n * (k-1) ≤ 2 * e)
    (hr : r^2 ≤ 2 ^ (k-2)) : 2 * r ^ n < 2 ^ e := by
  have hex : 2 + (k-2) * n < 2 * e := by
    have : n * (k-1) = (k-2)*n+n := by rw [show k-1 = k-2+1 by omega]; ring
    omega
  have h : (2 * r ^ n)^2 < (2^e)^2 :=
    calc
      _ = 2^2 * (r^2)^n := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      _ ≤ 2^2 * (2^(k-2))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr n)
      _ = 2 ^ (2+(k-2)*n) := by rw [pow_add, pow_mul]
      _ < 2 ^ (2*e) := Nat.pow_lt_pow_right (by decide) hex
      _ = _ := by rw [mul_comm 2 e, pow_mul]
  exact lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_left h' 2)

section Sparse
variable {V : Type*} [DecidableEq V]

lemma clique_step (C : SimpleGraph V) (S : Finset V) (x : V) (hx : x ∈ S)
    {a : ℕ} (h : ∀ T : Finset V, T ⊆ S → C.IsClique T → T.card ≤ a)
    (U : Finset V) (hu : U ⊆ S) (hadj : ∀ y ∈ U, C.Adj x y) (hc : C.IsClique U) :
    U.card + 1 ≤ a := by
  have hn : x ∉ U := fun he => (hadj _ he).ne rfl
  rw [← card_insert_of_notMem hn]
  apply h (insert x U) (insert_subset hx hu)
  rw [coe_insert]
  exact hc.insert (fun y hy _ => hadj y hy)

lemma weighted_ramsey (X Y : ℚ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (heq : X+Y = X*Y)
    (C : SimpleGraph V) (S : Finset V) (a b : ℕ)
    (hr : ∀ U : Finset V, U ⊆ S → C.IsClique U → U.card ≤ a)
    (hb : ∀ U : Finset V, U ⊆ S → Cᶜ.IsClique U → U.card ≤ b) :
    (S.card : ℚ) + 1 ≤ X^a * Y^b := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst S
    simp only [card_empty, Nat.cast_zero, zero_add]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) (one_le_pow₀ hY)
  have h₁ : 0 < a := by
    have h := hr {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at h
    omega
  have h₂ : 0 < b := by
    have h := hb {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at h
    omega
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      let R := (S.erase x).filter (C.Adj x)
      let B := (S.erase x).filter (fun y => ¬ C.Adj x y)
      have hs (U : Finset V) (hU : U ⊆ S.erase x) : U ⊆ S := hU.trans (erase_subset _ _)
      have hR : R ⊆ S := hs _ (filter_subset _ _)
      have hB : B ⊆ S := hs _ (filter_subset _ _)
      have hrc : ∀ U : Finset V, U ⊆ R → C.IsClique U → U.card ≤ a := by
        intro U hu hc
        exact Nat.le_of_succ_le_succ (clique_step C S x hx hr U (hu.trans hR)
          (fun y hy => (mem_filter.mp (hu hy)).2) hc)
      have hbc : ∀ U : Finset V, U ⊆ B → Cᶜ.IsClique U → U.card ≤ b := by
        intro U hu hc
        apply Nat.le_of_succ_le_succ
        apply clique_step Cᶜ S x hx hb U (hu.trans hB) _ hc
        intro y hy
        obtain ⟨hy', he⟩ := mem_filter.mp (hu hy)
        exact ⟨(mem_erase.mp hy').1.symm, he⟩
      have h₃ := weighted_ramsey X Y hX hY heq C R a (b+1) hrc (fun U hu => hb U (hu.trans hR))
      have h₄ := weighted_ramsey X Y hX hY heq C B (a+1) b (fun U hu => hr U (hu.trans hB)) hbc
      have hcard : R.card + B.card + 1 = S.card := by
        have h : R.card + B.card = (S.erase x).card := card_filter_add_card_filter_not _
        rw [h, card_erase_of_mem hx]
        have := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
        omega
      rw [← hcard]
      push_cast
      rw [pow_succ, pow_succ]
      rw [pow_succ] at h₃ h₄
      linarith [congrArg (fun z : ℚ => X^a * Y^b * z) heq]
termination_by a+b

end Sparse

section Incidences
variable {V : Type*}

lemma light_row (I T : Finset V) (E : V → V → Prop) [DecidableRel E]
    (hI : k < 16 * I.card)
    (hsmall : ∀ x ∈ T, (I.filter (fun i => E i x)).card ≤ k/256) :
    ∃ i ∈ I, (T.filter (E i)).card ≤ T.card / 16 := by
  by_contra! h
  have hi : I.card * (T.card/16+1) ≤ T.card * (k/256) :=
    card_mul_le_card_mul E (fun i hi => h i hi) hsmall
  have h₁ : 16*(k/256) < I.card := by omega
  have h₂ : T.card < 16*(T.card/16+1) := by omega
  have hm : T.card * (k/256) < I.card * (T.card/16+1) :=
    calc
      _ ≤ 16*(T.card/16+1) * (k/256) := Nat.mul_le_mul_right _ h₂.le
      _ = 16*(k/256)*(T.card/16+1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right h₁ (by omega)
  exact hm.not_ge hi

lemma light_columns (I S : Finset V) (E : V → V → Prop) [DecidableRel E]
    (hI : I.card ≤ k) (hS : 512*r ≤ S.card)
    (hsmall : ∀ i ∈ I, (S.filter (E i)).card ≤ r) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧
      ∀ x ∈ T, (I.filter (fun i => E i x)).card ≤ k/256 := by
  let P := fun x => (I.filter (fun i => E i x)).card ≤ k/256
  let B := S.filter (fun x => ¬ P x)
  refine ⟨S.filter P, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  have hB : B.card * (k/256+1) ≤ I.card*r := by
    apply card_mul_le_card_mul (fun x i => E i x)
    · exact fun x hx => Nat.lt_of_not_ge (mem_filter.mp hx).2
    · intro i hi
      exact (card_le_card (filter_subset_filter _ (show B ⊆ S from filter_subset _ _))).trans
        (hsmall _ hi)
  have hle : B.card ≤ 256*r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k/256+1 by omega)
    calc
      _ ≤ I.card * r := hB
      _ ≤ (256*(k/256+1))*r := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hc : (S.filter P).card + B.card = S.card := card_filter_add_card_filter_not _
  omega

end Incidences

section Pruning
variable {V : Type*} [DecidableEq V]

/-- I is the unused part of a maximum independent set. A vertex of I seeing
few red or equal vertices of T can be put aside, provided only its blue
neighbors are retained. This lowers the blue clique bound by one. -/
lemma prune (C : SimpleGraph V) [DecidableRel Cᶜ.Adj] (I T : Finset V)
    (hi : Cᶜ.IsClique I)
    (hr : ∀ U : Finset V, U ⊆ T → C.IsClique U → U.card ≤ k)
    (hb : ∀ U : Finset V, U ⊆ T ∪ I → Cᶜ.IsClique U → U.card ≤ I.card)
    (hl : ∀ x ∈ T, (I.filter (fun i => ¬ Cᶜ.Adj i x)).card ≤ k/256) :
    (T.card : ℚ) ≤ (16/15 : ℚ)^I.card * ((16/15 : ℚ)^k * 16^(k/16)) := by
  classical
  by_cases h : 16*I.card ≤ k
  · have hblue (U : Finset V) (hu : U ⊆ T) (hc : Cᶜ.IsClique U) : U.card ≤ k/16 :=
      (hb U (hu.trans subset_union_left) hc).trans (by omega)
    have hw := weighted_ramsey (16/15) 16 (by norm_num) (by norm_num) (by norm_num) C T k (k/16) hr hblue
    have hpow : (1:ℚ) ≤ (16/15:ℚ)^I.card := one_le_pow₀ (by norm_num)
    exact (le_add_of_nonneg_right (show (0:ℚ) ≤ 1 by norm_num)).trans
      (hw.trans (le_mul_of_one_le_left (by positivity) hpow))
  obtain ⟨i, hI, hsmall⟩ := light_row I T (fun i x => ¬ Cᶜ.Adj i x)
    (show k < 16*I.card by omega) hl
  let B := T.filter (fun x => ¬ ¬ Cᶜ.Adj i x)
  have hB : B ⊆ T := filter_subset _ _
  have he (x : V) (hx : x ∈ B ∪ I.erase i) : Cᶜ.Adj i x := by
    rcases mem_union.mp hx with h | h
    · exact not_not.mp (mem_filter.mp h).2
    · obtain ⟨hne, hmem⟩ := mem_erase.mp h
      exact hi hI hmem hne.symm
  have hcard := card_erase_of_mem hI
  have hpos : 0 < I.card := card_pos.mpr ⟨i, hI⟩
  have hb' (U : Finset V) (hu : U ⊆ B ∪ I.erase i) (hc : Cᶜ.IsClique U) :
      U.card ≤ (I.erase i).card := by
    have hs : U ⊆ T ∪ I := hu.trans (union_subset_union hB (erase_subset _ _))
    have hw := clique_step Cᶜ (T ∪ I) i (mem_union_right _ hI) hb U hs
      (fun x hx => he x (hu hx)) hc
    omega
  have hl' (x : V) (hx : x ∈ B) :
      ((I.erase i).filter (fun j => ¬ Cᶜ.Adj j x)).card ≤ k/256 :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hl _ (hB hx))
  have ih := prune C (I.erase i) B (hi.subset (fun _ h => (mem_erase.mp h).2))
    (fun U hu => hr U (hu.trans hB)) hb' hl'
  have hc : (T.filter (fun x => ¬ Cᶜ.Adj i x)).card + B.card = T.card :=
    card_filter_add_card_filter_not _
  have hle : 15 * (T.card : ℚ) ≤ 16 * (B.card : ℚ) := by
    exact_mod_cast (show 15 * T.card ≤ 16 * B.card by omega)
  rw [show I.card = (I.erase i).card + 1 by omega, pow_succ]
  linarith
termination_by I.card
decreasing_by
  rw [card_erase_of_mem hI]
  omega

lemma power_conversion {t m : ℕ} (hm : m ≤ k)
    (ht : (t : ℚ) ≤ (16/15 : ℚ)^m * ((16/15 : ℚ)^k * 16^(k/16))) :
    t^2 ≤ 2^k := by
  have h₁ : ((16/15 : ℚ)^8)^k ≤ (2 : ℚ)^k :=
    pow_le_pow_left₀ (by positivity) (by norm_num) k
  have h₂ : ((16 : ℚ)^(k/16))^4 ≤ (2 : ℚ)^k := by
    rw [show (16:ℚ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : (16/15:ℚ)^m ≤ (16/15:ℚ)^k := pow_le_pow_right₀ (by norm_num) hm
  have h₄ : ((t:ℚ)^2)^2 ≤ ((2:ℚ)^k)^2 := by
    calc
      _ = (t:ℚ)^4 := by ring
      _ ≤ ((16/15 : ℚ)^k * ((16/15 : ℚ)^k * 16^(k/16)))^4 :=
        pow_le_pow_left₀ (by positivity)
          (ht.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))) _
      _ = ((16/15:ℚ)^8)^k * ((16:ℚ)^(k/16))^4 := by
        rw [← mul_assoc, ← sq, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul (16/15:ℚ) 8 k]
        congr 2
        ring
      _ ≤ (2:ℚ)^k * 2^k := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := (sq _).symm
  have h₅ : (t^2)^2 ≤ (2^k)^2 := by exact_mod_cast h₄
  exact le_of_not_gt fun h => h₅.not_gt (Nat.pow_lt_pow_left h (by decide))

lemma sparse_bound (C : SimpleGraph V) [DecidableRel Cᶜ.Adj] (S : Finset V)
    (hr : ∀ U : Finset V, U ⊆ S → C.IsClique U → U.card ≤ k)
    (hb : ∀ U : Finset V, U ⊆ S → Cᶜ.IsClique U → U.card ≤ k)
    (hsize : 512*r ≤ S.card)
    (hdeg : ∀ x ∈ S, (S.filter (fun y => ¬ Cᶜ.Adj x y)).card ≤ r) :
    S.card^2 ≤ 4 * 2^k := by
  classical
  let F := S.powerset.filter (fun U : Finset V => Cᶜ.IsClique U)
  have hzero : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨I, hi, hmax⟩ := exists_max_image F Finset.card ⟨∅, hzero⟩
  obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
  have his := mem_powerset.mp hi₁
  have hik := hb I his hi₂
  obtain ⟨T, ht, hs, hl⟩ := light_columns I S (fun i x => ¬ Cᶜ.Adj i x) hik hsize
    (fun i h => hdeg i (his h))
  have hblue (U : Finset V) (hu : U ⊆ T ∪ I) (hc : Cᶜ.IsClique U) : U.card ≤ I.card :=
    hmax U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (union_subset ht his)), hc⟩)
  have hpr := prune C I T hi₂ (fun U hu => hr U (hu.trans ht)) hblue hl
  have hc := power_conversion hik hpr
  exact (Nat.pow_le_pow_left hs 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hc)

end Pruning

variable {q : ℕ}

lemma clique_cap (C : SimpleGraph (Fin q))
    (h : ¬ ∃ f : Fin (k+1) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) (S : Finset (Fin q)) (hs : C.IsClique S) :
    S.card ≤ k := by
  by_contra! hlt
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card ↥S by simpa using hlt)
  let f : Fin (k+1) → Fin q := fun i => (e i).val
  have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  exact h ⟨f, hi, fun u v huv => hs (e u).property (e v).property (hi.ne huv)⟩

lemma cone (C : SimpleGraph (Fin q)) (h : ∀ S : Finset (Fin q), C.IsClique S → S.card ≤ k)
    (x : Fin q) (f : Fin k → Fin q) (hi : Function.Injective f)
    (he : ∀ u v, u ≠ v → C.Adj (f u) (f v)) (hx : ∀ i, C.Adj x (f i)) : False := by
  let S := Finset.univ.image f
  have hs : C.IsClique S := by
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact he i j (mt (congrArg f) hne)
  have hb : ∀ y ∈ S, C.Adj x y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hx _
  have hh := clique_step C Finset.univ x (mem_univ x) (fun U _ => h U) S (subset_univ _) hb hs
  simp [S, card_image_of_injective _ hi] at hh

lemma mixed (C : SimpleGraph (Fin q))
    (hred : ∀ U : Finset (Fin q), C.IsClique U → U.card ≤ k)
    (hblue : ∀ U : Finset (Fin q), Cᶜ.IsClique U → U.card ≤ k)
    (S : Finset (Fin q)) (y : Fin q) (hy : ∀ v ∈ S, Cᶜ.Adj y v)
    (hs : 512*r ≤ S.card) (hl : 4 * 2^k < S.card^2) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v)) := by
  classical
  have hbad : ¬ ∀ x ∈ S, (S.filter (fun v => ¬ Cᶜ.Adj x v)).card ≤ r :=
    fun h => hl.not_ge (sparse_bound C S (fun U _ => hred U) (fun U _ => hblue U) hs h)
  push Not at hbad
  obtain ⟨x, hx, hlarge⟩ := hbad
  let T := S.filter (fun v => ¬ Cᶜ.Adj x v)
  have hx' : x ∈ T := mem_filter.mpr ⟨hx, fun h => h.ne rfl⟩
  have hle : r ≤ (T.erase x).card := by rw [card_erase_of_mem hx']; exact Nat.le_sub_one_of_lt hlarge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(T.erase x) by simpa only [Fintype.card_fin, Fintype.card_coe] using hle)
  let g : Fin r → Fin q := fun i => (e i).val
  have hi : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  have hr (i : Fin r) : C.Adj x (g i) := by
    obtain ⟨hne, h⟩ := mem_erase.mp (e i).property
    by_contra hn
    exact (mem_filter.mp h).2 ⟨hne.symm, hn⟩
  have hb (i : Fin r) : Cᶜ.Adj y (g i) :=
    hy _ (mem_filter.mp (mem_erase.mp (e i).property).2).1
  refine ⟨C.comap g, ?_, ?_⟩
  · rintro ⟨f, hf, he⟩
    exact cone C hred x (g ∘ f) (hi.comp hf) he (fun i => hr (f i))
  · rintro ⟨f, hf, he⟩
    apply cone Cᶜ hblue y (g ∘ f) (hi.comp hf) _ (fun i => hb (f i))
    intro i j hij
    exact ⟨hi.ne (hf.ne hij), (he i j hij).2⟩

lemma exponential (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hk : 3 ≤ k)
    (hn : k ≤ n) (hd : ∀ v, k-1 ≤ G.degree v)
    (hr : r^2 ≤ 2^(k-2)) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)) := by
  have he := exponential_threshold hk hn (edges_lower G hd) hr
  apply alteration G (by omega) 0
  rw [add_zero, zero_add, one_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow r n))
    (lt_of_lt_of_le he (Nat.le_mul_of_pos_left _ (auto_pos G)))

lemma size_loss {s : ℕ} (hk : 3 ≤ k) (hr : 2^(k-2) < r^2)
    (hs : 512*r ≤ s) : 4 * 2^k < s^2 := by
  have he : (2:ℕ)^k = 2^(k-2)*4 := by
    calc
      _ = (2:ℕ)^((k-2)+2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add]; rfl
  rw [he]
  have hh := Nat.pow_le_pow_left hs 2
  rw [mul_pow] at hh
  norm_num at hh
  omega

/-- A simultaneous clique-avoider loses at most a factor of 1024 in order
when both forbidden clique sizes drop by one. -/
lemma lower_clique (hk : 3 ≤ k) (hsize : 1024*r ≤ q)
    (hw : ∃ C : SimpleGraph (Fin q),
      (¬ ∃ f : Fin (k+1) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin (k+1) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v))) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v)) := by
  classical
  by_cases h : r^2 ≤ 2^(k-2)
  · exact exponential (⊤ : SimpleGraph (Fin k)) hk le_rfl (fun v => by simp) h
  have hbig := lt_of_not_ge h
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro he; simp [he] at hbig)
  obtain ⟨C, hC, hC'⟩ := hw
  have red := clique_cap C hC
  have blue := clique_cap Cᶜ hC'
  let y : Fin q := ⟨0, by omega⟩
  let S := (Finset.univ.erase y).filter (C.Adj y)
  let T := (Finset.univ.erase y).filter (fun v => ¬ C.Adj y v)
  have he : S.card + T.card = q-1 := by
    rw [show S.card + T.card = (Finset.univ.erase y).card from card_filter_add_card_filter_not _,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  by_cases hl : 512*r ≤ T.card
  · apply mixed C red blue T y _ hl (size_loss hk hbig hl)
    intro v hv
    obtain ⟨hv', hn⟩ := mem_filter.mp hv
    exact ⟨(mem_erase.mp hv').1.symm, hn⟩
  · have hl' : 512*r ≤ S.card := by omega
    apply mixed Cᶜ blue (by simpa using red) S y _ hl' (size_loss hk hbig hl')
    intro v hv
    rw [compl_compl]
    exact (mem_filter.mp hv).2

lemma lower_many (hk : 3 ≤ k) (d : ℕ) (hsize : 1024^d*r ≤ q)
    (hw : ∃ C : SimpleGraph (Fin q),
      (¬ ∃ f : Fin (k+d) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin (k+d) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v))) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin k → Fin r, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v)) := by
  induction d generalizing q with
  | zero =>
    rw [pow_zero, one_mul] at hsize
    obtain ⟨C,h₁,h₂⟩ := hw
    let e := Fin.castLEEmb hsize
    refine ⟨C.comap e, ?_, ?_⟩
    · rintro ⟨f,hf,he⟩
      exact h₁ ⟨e ∘ f, e.injective.comp hf, he⟩
    · rintro ⟨f,hf,he⟩
      exact h₂ ⟨e ∘ f, e.injective.comp hf,
        fun i j hij => ⟨e.injective.ne (hf.ne hij), (he i j hij).2⟩⟩
  | succ d ih =>
    rw [pow_succ, mul_comm (1024^d), mul_assoc] at hsize
    exact ih le_rfl (lower_clique (k := k+d) (by omega) hsize hw)

section Pairing
variable {V : Type*} [DecidableEq V]

lemma pairs_color (G : SimpleGraph V) (S : Finset V) (a t : ℕ)
    (hc : ∀ U : Finset V, U ⊆ S → G.IsClique U → U.card ≤ t)
    (hb : S.card + t ≤ 2*a + 1) :
    ∃ c : V → ℕ, (∀ i ∈ S, c i < a) ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → c i ≠ c j := by
  classical
  by_cases hsmall : S.card ≤ a
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥S ≤ Fintype.card (Fin a) by simpa using hsmall)
    let c := fun i => if hi : i ∈ S then (f ⟨i, hi⟩).val else 0
    refine ⟨c, fun i hi => ?_, fun i hi j hj he hij => ?_⟩
    · simpa only [c, dif_pos hi] using (f ⟨i, hi⟩).isLt
    · simp only [c, dif_pos hi, dif_pos hj] at hij
      exact he.ne (congrArg Subtype.val (f.injective (Fin.ext hij)))
  have hnc : ¬ G.IsClique (S : Set V) := fun h => by have := hc _ (Subset.refl _) h; omega
  rw [G.isClique_iff] at hnc
  unfold Set.Pairwise at hnc
  push Not at hnc
  obtain ⟨x, hx, y, hy, hxy, hnon⟩ := hnc
  have hmany : 1 < S.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  let T := (S.erase x).erase y
  have ht : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have htcard : T.card = S.card-2 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
    omega
  have hmem (i : V) (hi : i ∈ S) (h : i ∉ T) : i = x ∨ i = y := by
    by_contra! hne
    exact h (mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hi⟩⟩)
  obtain ⟨c, hlt, hcol⟩ := pairs_color G T (a-1) t
    (fun U hu => hc U (hu.trans ht)) (by omega)
  refine ⟨fun i => if i ∈ T then c i + 1 else 0, fun i hi => ?_, fun i hi j hj he => ?_⟩
  · dsimp only
    split
    · rename_i h
      have := hlt _ h
      omega
    · omega
  · by_cases hu : i ∈ T
    · by_cases hv : j ∈ T
      · simpa [hu, hv] using hcol i hu j hv he
      · simp [hu, hv]
    · by_cases hv : j ∈ T
      · simp [hu, hv]
      · exfalso
        rcases hmem i hi hu with rfl|rfl <;> rcases hmem j hj hv with h|h <;>
          subst j <;> first | exact he.ne rfl | exact hnon he | exact hnon he.symm
termination_by a
decreasing_by omega

end Pairing

lemma order_vs_clique {a : ℕ} (G : SimpleGraph (Fin n))
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v)
    (hn : n+a ≤ 2*k-1) (hk : 1 ≤ k) :
    ∃ f : Fin (a+1) → Fin n, Function.Injective f ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
  by_contra h
  have hs : (Finset.univ : Finset (Fin n)).card + a ≤ 2*(k-1)+1 := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc, hd⟩ := pairs_color G Finset.univ (k-1) a (fun U _ => clique_cap G h U) hs
  obtain ⟨u, v, he, hcol⟩ := hh (fun i => ⟨c i, hc i (mem_univ _)⟩)
  exact hd u (mem_univ _) v (mem_univ _) he (congrArg Fin.val hcol)

lemma close_to_clique (G : SimpleGraph (Fin n)) (hk : 3 ≤ k) (d : ℕ)
    (hs : 1024^d * r ≤ q)
    (hw : ∃ C : SimpleGraph (Fin q),
      (¬ ∃ f : Fin (k+d) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin (k+d) → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v)))
    (hcl : ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)) := by
  obtain ⟨C, h₁, h₂⟩ := lower_many hk d hs hw
  obtain ⟨f, hf, he⟩ := hcl
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨g, hg, h⟩
    exact h₁ ⟨g ∘ f, hg.comp hf, fun i j hij => h _ _ (he i j hij)⟩
  · rintro ⟨g, hg, h⟩
    exact h₂ ⟨g ∘ f, hg.comp hf, fun i j hij => h _ _ (he i j hij)⟩

variable {m s : ℕ}

lemma lift_avoid (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (hsub : ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    (hsize : r ≤ s)
    (hw : ∃ C : SimpleGraph (Fin s),
      (¬ ∃ f : Fin m → Fin s, Function.Injective f ∧
        ∀ u v, H.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin m → Fin s, Function.Injective f ∧
        ∀ u v, H.Adj u v → Cᶜ.Adj (f u) (f v))) :
    ∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)) := by
  obtain ⟨f,hf,he⟩ := hsub
  obtain ⟨C,h₁,h₂⟩ := hw
  let e := Fin.castLEEmb hsize
  refine ⟨C.comap e, ?_, ?_⟩
  · rintro ⟨g,hg,h⟩
    exact h₁ ⟨e ∘ g ∘ f, e.injective.comp (hg.comp hf), fun _ _ h' => h _ _ (he _ _ h')⟩
  · rintro ⟨g,hg,h⟩
    refine h₂ ⟨e ∘ g ∘ f, e.injective.comp (hg.comp hf), fun i j h' => ?_⟩
    have hgc := h _ _ (he i j h')
    exact ⟨e.injective.ne hgc.1, hgc.2⟩

lemma order_cap (hk : 1 ≤ k)
    (hw : ∃ C : SimpleGraph (Fin q),
      (¬ ∃ f : Fin k → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin k → Fin q, Function.Injective f ∧
        ∀ u v, u ≠ v → Cᶜ.Adj (f u) (f v))) :
    q < 2 ^ (2*(k-1)) := by
  obtain ⟨C,hr,hb⟩ := hw
  have h₁ : ∀ U : Finset (Fin q), C.IsClique U → U.card ≤ k-1 := by
    apply clique_cap
    rw [Nat.sub_add_cancel hk]
    exact hr
  have h₂ : ∀ U : Finset (Fin q), Cᶜ.IsClique U → U.card ≤ k-1 := by
    apply clique_cap
    rw [Nat.sub_add_cancel hk]
    exact hb
  have h := weighted_ramsey 2 2 (by norm_num) (by norm_num) (by norm_num) C
    Finset.univ (k-1) (k-1) (fun U _ => h₁ U) (fun U _ => h₂ U)
  rw [card_univ, Fintype.card_fin, ← pow_add, ← two_mul] at h
  exact_mod_cast (show (q:ℚ) < 2 ^ (2*(k-1)) by linarith)

lemma hereditary (G : SimpleGraph (Fin n))
    (hno : ¬ (∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v))))
    (hk : 1 ≤ k) (hr : r < 2 ^ (2*(k-1)))
    (hm : 0 < m) (H : SimpleGraph (Fin m))
    (hsub : ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ i j, H.Adj i j → G.Adj (f i) (f j)) :
    Nat.card H.edgeSet < 2*k*m ∧ ∀ t : ℕ,
      (t+1) * Nat.card (H ≃g H) * 2 ^ Nat.card H.edgeSet ≤ 2 * (r+t).descFactorial m := by
  classical
  have ha (t : ℕ) : (t+1) * Nat.card (H ≃g H) * 2 ^ Nat.card H.edgeSet ≤
      2 * (r+t).descFactorial m := by
    by_contra! h
    have heq : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, edgeFinset_card]
    rw [heq] at h
    exact hno (lift_avoid G H hsub le_rfl (alteration H hm t h))
  refine ⟨?_, ha⟩
  have hl := ha 0
  rw [zero_add, one_mul, add_zero] at hl
  have hpow : 2 ^ Nat.card H.edgeSet ≤ 2 ^ (1 + 2*(k-1)*m) :=
    calc
      _ ≤ Nat.card (H ≃g H) * 2 ^ Nat.card H.edgeSet := Nat.le_mul_of_pos_left _ (auto_pos H)
      _ ≤ _ := hl
      _ ≤ 2 * r^m := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)
      _ ≤ 2 * (2^(2*(k-1)))^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr.le _)
      _ = _ := by rw [pow_add, pow_one, pow_mul 2 (2*(k-1))]
  have he : Nat.card H.edgeSet ≤ 1 + 2*(k-1)*m :=
    le_of_not_gt fun h => hpow.not_gt (Nat.pow_lt_pow_right (by decide) h)
  have hdiff : 2*k*m = 2*(k-1)*m + 2*m := by
    nth_rw 1 [show k = k-1+1 from (Nat.sub_add_cancel hk).symm]
    ring
  omega

lemma scale_lower {d : ℕ} (hk : 3 ≤ k) (hr : 0 < r) (hle : 1024^d*r < 2^(2*(k-1))) :
    5*d + 2 ≤ k := by
  have he : 2^(10*d) < (2:ℕ)^(2*(k-1)) := by
    rw [pow_mul 2 10 d]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hr) hle
  have ht : 10*d < 2*(k-1) := by
    by_contra! h
    exact he.not_ge (Nat.pow_le_pow_right (by decide) h)
  omega

lemma scale_div (j d r : ℕ) : 1024^j * (1024^d * (r / 1024^j)) ≤ 1024^d * r := by
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end Chromatic87

namespace OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1

open Chromatic87

/-- Solved case with bounded difference between the chromatic threshold and
either the order or the size of a clique. -/
def H1 : Prop :=
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  ∀ d k q r n : ℕ, 3 ≤ k → 1024^d*r ≤ q →
    Avoid (⊤ : SimpleGraph (Fin (k+d))) q →
    ∀ G : SimpleGraph (Fin n), Hard G (k+d) →
      (n ≤ k + 2*d ∨ Contains G (⊤ : SimpleGraph (Fin k))) → Avoid G r

/-- Necessary bounds at any forcing order r. Proved below. -/
def H2 : Prop :=
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  ∀ k r n : ℕ, 3 ≤ k → r < 2^(2*(k-1)) →
    ∀ G : SimpleGraph (Fin n), Hard G k →
    (∀ m : ℕ, m < n → ∀ H : SimpleGraph (Fin m), Contains G H → ¬ Hard H k) →
    ¬ Avoid G r →
    (k-1)*(n-1) < r ∧ 2^(k-2) < r^2 ∧
    (∀ i : Fin n, k-1 ≤ Nat.card (G.neighborSet i)) ∧
    ∀ m : ℕ, 0 < m → ∀ H : SimpleGraph (Fin m), Contains G H →
      Nat.card H.edgeSet < 2*k*m ∧ ∀ t : ℕ,
        (t+1) * Nat.card (H ≃g H) * 2 ^ Nat.card H.edgeSet ≤ 2 * (r+t).descFactorial m

/-- The remaining comparison, only at an extremal graph and threshold. -/
def H3 : Prop :=
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  ∃ d : ℕ, 1 ≤ d ∧ ∀ k r n : ℕ, 5*d+2 ≤ k →
    2^(k-2) < r^2 → 1024^d*r < 2^(2*(k-1)) →
    k+d < n → (k-1)*(n-1) < r →
    ∀ G : SimpleGraph (Fin n), Hard G k →
    (∀ F : SimpleGraph (Fin n), F < G → ¬ Hard F k) →
    (∀ i : Fin n, k-1 ≤ Nat.card (G.neighborSet i)) →
    ¬ Contains G (⊤ : SimpleGraph (Fin (k-d))) →
    (∀ m : ℕ, 0 < m → ∀ H : SimpleGraph (Fin m), Contains G H →
      Nat.card H.edgeSet < 2*k*m ∧ ∀ t : ℕ,
        (t+1) * Nat.card (H ≃g H) * 2 ^ Nat.card H.edgeSet ≤ 2 * (r+t).descFactorial m) →
    (∀ m : ℕ, ∀ F : SimpleGraph (Fin m), Hard F k → Avoid F (r-1)) →
    (∀ m : ℕ, m < n → ∀ F : SimpleGraph (Fin m), Hard F k → Avoid F r) →
    (∀ j : ℕ, 0 < j → j+3 ≤ k → ∀ m : ℕ,
      ∀ F : SimpleGraph (Fin m), Hard F (k-j) → Avoid F (r / 1024^j)) →
    ¬ Avoid G r → ¬ Avoid (⊤ : SimpleGraph (Fin k)) (1024^d*r)

lemma bounded_gap : H1 := by
  intro d k q r n hk hs hw G hh h
  apply close_to_clique G hk d hs hw
  rcases h with h | h
  · have he := order_vs_clique (a := k-1) G hh (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
    exact he
  · exact h

lemma forcing_bounds : H2 := by
  classical
  intro k r n hk hr G hh hmin hno
  have hn := order_lower G hh
  have hc := deletion_colors G (by omega : 2 ≤ k) hmin
  have hd := degree_obstruction G hh hc
  refine ⟨?_, ?_, ?_, fun m hm H he => hereditary G hno (by omega : 1 ≤ k) hr hm H he⟩
  · exact lt_of_not_ge fun h => hno (block_avoidance G (by omega) hh hc h)
  · exact lt_of_not_ge fun h => hno (exponential G hk hn hd h)
  · intro i
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact hd i

lemma minimal_edges {n k : ℕ} (G : SimpleGraph (Fin n))
    (hh : ∀ c : Fin n → Fin (k-1), ∃ u v, G.Adj u v ∧ c u = c v) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      (∀ c : Fin n → Fin (k-1), ∃ u v, H.Adj u v ∧ c u = c v) ∧
      (∀ F : SimpleGraph (Fin n), F < H →
        ¬ (∀ c : Fin n → Fin (k-1), ∃ u v, F.Adj u v ∧ c u = c v)) := by
  classical
  let P := fun t : ℕ => ∃ H : SimpleGraph (Fin n), H ≤ G ∧
    (∀ c : Fin n → Fin (k-1), ∃ u v, H.Adj u v ∧ c u = c v) ∧ H.edgeFinset.card = t
  have he : ∃ t, P t := ⟨_, G, le_rfl, hh, rfl⟩
  obtain ⟨H, hH, hhard, ht⟩ := Nat.find_spec he
  refine ⟨H, hH, hhard, fun F hF hhF => ?_⟩
  have hlt := card_lt_card (edgeFinset_ssubset_edgeFinset.mpr hF)
  exact Nat.find_min he (hlt.trans_eq ht) ⟨F, hF.le.trans hH, hhF, rfl⟩

lemma positive_order {n r : ℕ} (G : SimpleGraph (Fin n))
    (hw : ¬ (∃ C : SimpleGraph (Fin r),
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∧
      (¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
        ∀ u v, G.Adj u v → Cᶜ.Adj (f u) (f v)))) : n ≤ r := by
  by_contra! h
  have hno (C : SimpleGraph (Fin r)) : ¬ ∃ f : Fin n → Fin r, Function.Injective f ∧
      ∀ i j, G.Adj i j → C.Adj (f i) (f j) := by
    rintro ⟨f, hf, _⟩
    have := Fintype.card_le_of_injective _ hf
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega
  exact hw ⟨⊥, hno _, hno _⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  obtain ⟨d, hd, hcomp⟩ := h₃
  let M : ℕ := 1024^d
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, 3, hM, ?_⟩
  intro k₀ hk₀ q hq n₀ _ G₀ hh₀ _ _
  by_contra hbad
  let Bad := fun k r : ℕ => Avoid (⊤ : SimpleGraph (Fin k)) (M*r) ∧
    ∃ n, ∃ G : SimpleGraph (Fin n), Hard G k ∧ ¬ Avoid G r
  let P := fun k => 3 ≤ k ∧ ∃ r, Bad k r
  have hex : ∃ k, P k := by
    refine ⟨k₀, hk₀, q/M, ?_, n₀, G₀, hh₀, hbad⟩
    apply lower_many hk₀ 0 _ hq
    rw [pow_zero, one_mul]
    exact Nat.mul_div_le q M
  let k := Nat.find hex
  obtain ⟨hk, hrEx⟩ : P k := Nat.find_spec hex
  let r := Nat.find hrEx
  obtain ⟨hhost, hnEx⟩ : Bad k r := Nat.find_spec hrEx
  let n := Nat.find hnEx
  obtain ⟨G', hg, hng⟩ : ∃ G : SimpleGraph (Fin n), Hard G k ∧ ¬ Avoid G r :=
    Nat.find_spec hnEx
  obtain ⟨G, hsub, hh, hmin⟩ := minimal_edges G' hg
  have hno : ¬ Avoid G r := fun h => hng (lift_avoid G' G
    ⟨id, Function.injective_id, fun _ _ e => hsub e⟩ le_rfl h)
  have hn : k ≤ n := order_lower G hh
  have hnr : n ≤ r := positive_order G hno
  have hr : 0 < r := by omega
  have hcap : 1024^d*r < 2^(2*(k-1)) := order_cap (by omega : 1 ≤ k) hhost
  have hdk := scale_lower hk hr hcap
  have hsmaller (m : ℕ) (hm : m < n) (F : SimpleGraph (Fin m)) (hhf : Hard F k) :
      Avoid F r := by
    by_contra hF
    exact Nat.find_min hnEx hm ⟨F, hhf, hF⟩
  have hminimal (m : ℕ) (hm : m < n) (F : SimpleGraph (Fin m))
      (hf : Contains G F) (hhf : Hard F k) : False :=
    hno (lift_avoid G F hf le_rfl (hsmaller _ hm _ hhf))
  have hrl : r < 2^(2*(k-1)) := (Nat.le_mul_of_pos_left _ hM).trans_lt hcap
  obtain ⟨hlarge, hpow, hdeg, hcount⟩ := h₂ k r n hk hrl G hh hminimal hno
  have hfar : ¬ (n ≤ (k-d)+2*d ∨ Contains G (⊤ : SimpleGraph (Fin (k-d)))) := by
    intro h
    have eq : k-d+d = k := Nat.sub_add_cancel (by omega)
    apply hno
    apply h₁ d (k-d) (M*r) r n (by omega) le_rfl _ G _ h
    · rw [eq]
      exact hhost
    · rw [eq]
      exact hh
  have hnear (m : ℕ) (F : SimpleGraph (Fin m)) (hhf : Hard F k) : Avoid F (r-1) := by
    by_contra hF
    apply Nat.find_min hrEx (show r-1 < r by omega)
    refine ⟨?_, m, F, hhf, hF⟩
    apply lower_many hk 0 _ hhost
    rw [pow_zero, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hprevious (j : ℕ) (hj : 0 < j) (hj' : j+3 ≤ k) (m : ℕ) (F : SimpleGraph (Fin m))
      (hhf : Hard F (k-j)) : Avoid F (r / 1024^j) := by
    by_contra hF
    apply Nat.find_min hex (show k-j < k by omega)
    refine ⟨by omega, r / 1024^j, ?_, m, F, hhf, hF⟩
    apply lower_many (show 3 ≤ k-j by omega) j (scale_div j d r)
    rw [Nat.sub_add_cancel (by omega : j ≤ k)]
    exact hhost
  exact hcomp k r n hdk hpow hcap (by have h := mt Or.inl hfar; omega) hlarge G hh hmin
    hdeg (mt Or.inr hfar) hcount hnear hsmaller hprevious hno hhost

end OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1
