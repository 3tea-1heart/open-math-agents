import OMAReductions.R_erdos_1143_R1
import Mathlib

/-!
# Proof of Erdős Problem 1143, Reduction R1, Step H1

Credit: @bigdegenenergy

For any `α > 2` and any nonempty finite dissociated set `P` of primes, every interval
`{n + 1, …, n + ⌊α p_u⌋₊}` has length `k ≥ 2 p` for each `p ∈ P` and hence contains the two
consecutive multiples `(n / p) p + p` and `(n / p) p + 2 p`. On the set `V` of covered integers,
take the graph whose edges join these two multiples, one edge for each `p ∈ P`. A trail in this
graph expresses the difference of its endpoints as a difference of two disjoint subset sums of `P`,
so by dissociation the graph has no cycle. A forest on `V` has at most `|V| - 1` edges, hence
`|P| + 1 ≤ |V|` for every `n`, and taking the infimum over `n` gives the claim.
-/

theorem OMA.solution : OMA.R_erdos_1143_R1.H1 := by
  classical
  intro α hα P hP hPrime hDiss
  refine le_ciInf fun n => ?_
  unfold OMA.S_erdos_1143.coveredCount
  set V := (Finset.Icc (n + 1) (n + ⌊α * (P.max' hP : ℝ)⌋₊)).filter fun m => ∃ p ∈ P, p ∣ m with hV
  have hx : ∀ p ∈ P, n / p * p + p ∈ V ∧ n / p * p + p + p ∈ V := by
    intro p hp
    have h1 := Nat.lt_div_mul_add (a := n) (hPrime p hp).pos
    have h2 := Nat.div_mul_le_self n p
    have h3 : 2 * p ≤ ⌊α * (P.max' hP : ℝ)⌋₊ := (Nat.mul_le_mul_left 2 (P.le_max' p hp)).trans
      (Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right hα.le (Nat.cast_nonneg (P.max' hP))))
    have hd : p ∣ n / p * p + p := dvd_add (dvd_mul_left p _) dvd_rfl
    simp only [hV, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, p, hp, hd⟩, by omega, p, hp, dvd_add hd dvd_rfl⟩
  let a : P → V := fun p => ⟨_, (hx p p.2).1⟩
  let b : P → V := fun p => ⟨_, (hx p p.2).2⟩
  have hab : ∀ p, (b p : ℕ) = a p + p := fun _ => rfl
  let f : P → Sym2 V := fun p => s(a p, b p)
  let G := SimpleGraph.fromEdgeSet (Set.range f)
  have hpos : ∀ p : P, 0 < (p : ℕ) := fun p => (hPrime p p.2).pos
  have hf : f.Injective := fun p q h => by
    simp only [f, Sym2.eq_iff, Subtype.ext_iff, hab] at h
    have := hpos p
    exact Subtype.ext (by omega)
  have key : ∀ {u v : V} (q : G.Walk u v), q.IsTrail → ∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧
      Disjoint A B ∧ (∀ p : P, ↑p ∈ A ∪ B → f p ∈ q.edges) ∧
      (0 < q.length → (A ∪ B).Nonempty) ∧ u + A.sum id = v + B.sum id := by
    intro u v q
    induction q with
    | nil => exact fun _ => ⟨∅, ∅, by simp⟩
    | @cons u w v h q ih =>
      intro ht
      rw [SimpleGraph.Walk.isTrail_cons] at ht
      obtain ⟨A, B, hA, hB, hd, hm, -, hs⟩ := ih ht.1
      obtain ⟨⟨p, hp⟩, -⟩ := id h
      have hpAB : (p : ℕ) ∉ A ∪ B := fun h => ht.2 (hp ▸ hm p h)
      rw [Finset.mem_union, not_or] at hpAB
      have hm' : ∀ r : P, ↑r ∈ insert (p : ℕ) (A ∪ B) → f r ∈ (q.cons h).edges := fun r hr => by
        rcases Finset.mem_insert.1 hr with hr | hr
        · rw [Subtype.ext hr, hp]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hm r hr)
      have := hab p
      rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨insert ↑p A, B, Finset.insert_subset p.2 hA, hB, by simp [hpAB.2, hd],
          by simpa only [Finset.insert_union] using hm', by simp, ?_⟩
        have : (insert ↑p A).sum id = p + A.sum id := Finset.sum_insert hpAB.1
        omega
      · refine ⟨A, insert ↑p B, hA, Finset.insert_subset p.2 hB, by simp [hpAB.1, hd],
          by simpa only [Finset.union_insert] using hm', by simp, ?_⟩
        have : (insert ↑p B).sum id = p + B.sum id := Finset.sum_insert hpAB.2
        omega
  have hac : G.IsAcyclic := fun v c hc => by
    obtain ⟨A, B, hA, hB, hd, -, hne, hs⟩ := key c hc.isTrail
    obtain rfl := hDiss A B hA hB (by omega)
    obtain rfl : A = ∅ := disjoint_self.1 hd
    simpa using hne (by have := hc.three_le_length; omega)
  have : Nonempty V := ⟨a ⟨_, P.max'_mem hP⟩⟩
  obtain ⟨T, hle, -, hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hac
  have h1 := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := G.edgeFinset)
    (fun p _ => SimpleGraph.mem_edgeFinset.2
      ⟨⟨p, rfl⟩, by simp [Subtype.ext_iff, hab, (hpos p).ne']⟩) hf.injOn
  have h2 := Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
  have h3 := hT.card_edgeFinset
  rw [Finset.card_univ, Fintype.card_coe] at h1
  rw [Fintype.card_coe] at h3
  omega
