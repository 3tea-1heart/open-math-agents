import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1

-- Credit: @kumagi
/-!
Delete zero. At each remaining vertex, distinct remaining neighbors must give
distinct pairs (edge color, strictly lower height in that color). No constraint
on edges meeting zero is required. The proof works in any finite 2k-regular
graph and uses only a single comparison bit per incidence. In the Cayley case
we first dispose of the four generating inverse pairs case unconditionally.
-/
namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R2

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1 Finset SimpleGraph
open scoped Classical

/-- Complete the single omitted entry of a local slot assignment. -/
lemma fill {V T : Type} [DecidableEq V] [Fintype T] [Nonempty T]
    (S : Finset V) (o : V) (f : V → T) (hc : S.card = Fintype.card T)
    (hi : Set.InjOn f {y | y ≠ o ∧ y ∈ S}) :
    ∃ z : T, ∀ t : T, ∃ y ∈ S, (if y = o then z else f y) = t := by
  by_cases ho : o ∈ S
  · have hlt : ((S.erase o).image f).card < (univ : Finset T).card := by
      rw [card_univ, ← hc]
      exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem ho)
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hin : Set.InjOn f ↑(S.erase o) := fun _ ha _ hb =>
      hi (mem_erase.mp ha) (mem_erase.mp hb)
    have hall : insert z ((S.erase o).image f) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem hz, card_image_iff.mpr hin, card_erase_add_one ho, hc]
    refine ⟨z, fun t => ?_⟩
    have ht : t ∈ insert z ((S.erase o).image f) := hall.symm ▸ mem_univ t
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨o, ho, if_pos rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact ⟨y, (mem_erase.mp hy).2, if_neg (mem_erase.mp hy).1⟩
  · have hin : Set.InjOn f ↑S := fun _ ha _ hb =>
      hi ⟨ne_of_mem_of_not_mem ha ho, ha⟩ ⟨ne_of_mem_of_not_mem hb ho, hb⟩
    have hall := eq_univ_of_card (S.image f) ((card_image_iff.mpr hin).trans hc)
    refine ⟨f o, fun t => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show t ∈ S.image f by rw [hall]; simp)
    exact ⟨y, hy, if_neg (ne_of_mem_of_not_mem hy ho)⟩

/-- Package the factors as walks in the original graph. The cycle construction
is the connected two-regular graph lemma of @minimumnz in the first reduction. -/
lemma pack {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (F : Fin k → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (sub : ∀ i, F i ≤ G) (conn : ∀ i, (F i).Connected)
    (reg : ∀ i x, (F i).degree x = 2)
    (part : ∀ x y, G.Adj x y → ∃! i, (F i).Adj x y) :
    ∃ (u : Fin k → V) (c : ∀ j, G.Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  choose u c hcy hc using fun i =>
    connected_two_regular_hamiltonian_cycle (F i) (conn i) (reg i)
  refine ⟨u, fun i => (c i).mapLe (sub i), fun i => ?_, ?_, ?_⟩
  · exact Walk.IsHamiltonianCycle.map (f := Hom.ofLE (sub i)) Function.bijective_id (hcy i)
  · intro i j hne e he he'
    rw [Walk.edges_mapLe_eq_edges] at he he'
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hi := (c i).adj_of_mem_edges he
      exact hne ((part x y (sub i hi)).unique hi ((c j).adj_of_mem_edges he'))
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨i, hi, _⟩ := part x y ((G.mem_edgeSet).mp he)
      refine ⟨i, ?_⟩
      rw [Walk.edges_mapLe_eq_edges]
      exact hc i _ ((F i).mem_edgeSet.mpr hi)

/-- No degree or descent assumptions are needed at the distinguished vertex.
At every other vertex two distinct witnesses per color suffice. -/
lemma descent {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (deg : ∀ x, G.degree x = 2 * k)
    (C : V → V → Fin k) (h : Fin k → V → ℕ) (sym : ∀ x y, C x y = C y x)
    (wit : ∀ x, x ≠ o → ∀ i, ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
      C x y = i ∧ C x z = i ∧ h i y < h i x) :
    ∃ (u : Fin k → V) (c : ∀ j, G.Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  let F : Fin k → SimpleGraph V := fun i =>
    { Adj := fun x y => G.Adj x y ∧ C x y = i
      symm := ⟨fun x y a => ⟨a.1.symm, (sym y x).trans a.2⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  have reach (i : Fin k) (x : V) : (F i).Reachable x o := by
    induction d : h i x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hx : x = o
      · subst x
        exact .rfl
      obtain ⟨y, _, _, a, _, c, _, lt⟩ := wit x hx i
      have step : (F i).Adj x y := ⟨a, c⟩
      exact step.reachable.trans (ih _ (lt.trans_eq d) y rfl)
  have conn (i : Fin k) : (F i).Connected :=
    ⟨fun x y => (reach i x).trans (reach i y).symm⟩
  -- At any vertex the color degrees sum to the full degree.
  have sat (x : V) (lo : ∀ i, 2 ≤ (F i).degree x) (i : Fin k) : (F i).degree x = 2 := by
    have nb (j : Fin k) : (F j).neighborFinset x =
        (G.neighborFinset x).filter (fun y => C x y = j) := by
      ext y
      simp only [mem_neighborFinset, mem_filter]
      rfl
    have total : ∑ _ : Fin k, (2 : ℕ) = ∑ j : Fin k, (F j).degree x := by
      simp only [← card_neighborFinset_eq_degree, nb]
      rw [← card_eq_sum_card_fiberwise (f := C x) (s := G.neighborFinset x)
        (t := univ) (by intro y _; exact mem_univ _), card_neighborFinset_eq_degree, deg]
      simp [mul_comm]
    exact ((sum_eq_sum_iff_of_le (fun j _ => lo j)).mp total i (mem_univ _)).symm
  have off (x : V) (hx : x ≠ o) : ∀ i, (F i).degree x = 2 := by
    apply sat x
    intro i
    obtain ⟨y, z, ne, ay, az, cy, cz, _⟩ := wit x hx i
    rw [← card_neighborFinset_eq_degree]
    have sub : ({y, z} : Finset V) ⊆ (F i).neighborFinset x := by
      intro a ha
      rw [mem_neighborFinset]
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨ay, cy⟩
      rw [mem_singleton.mp ha]
      exact ⟨az, cz⟩
    simpa [ne] using card_le_card sub
  -- The last vertex has positive even degree in each color.
  have atRoot : ∀ i, (F i).degree o = 2 := by
    apply sat o
    intro i
    have pos := (conn i).preconnected.degree_pos_of_nontrivial o
    have even := (F i).sum_degrees_eq_twice_card_edges
    rw [← add_sum_erase _ _ (mem_univ o)] at even
    have rest : ∑ x ∈ univ.erase o, (F i).degree x = ∑ _x ∈ univ.erase o, 2 :=
      sum_congr rfl fun x hx => off x (mem_erase.mp hx).1 i
    rw [rest, sum_const, smul_eq_mul] at even
    omega
  apply pack G F (fun _ _ _ a => a.1) conn
  · intro i x
    by_cases hx : x = o
    · exact hx ▸ atRoot i
    exact off x hx i
  · intro x y a
    exact ⟨C x y, ⟨a, rfl⟩, fun _ b => b.2.symm⟩

/-- A purely local test on the graph with o removed. Each color may occur at
most once in each comparison direction at a vertex. Heights may have ties. -/
lemma punctured {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {k : ℕ} [NeZero k] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V)
    (deg : ∀ x, G.degree x = 2 * k)
    (C : V → V → Fin k) (h : Fin k → V → ℕ) (sym : ∀ x y, C x y = C y x)
    (inj : ∀ x, x ≠ o → Set.InjOn
      (fun y => (C x y, decide (h (C x y) y < h (C x y) x)))
      {y | y ≠ o ∧ G.Adj x y}) :
    ∃ (u : Fin k → V) (c : ∀ j, G.Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  let slot (x y : V) := (C x y, decide (h (C x y) y < h (C x y) x))
  have complete (x : V) : ∃ a : Fin k × Bool, x ≠ o →
      ∀ t, ∃ y ∈ G.neighborFinset x, (if y = o then a else slot x y) = t := by
    by_cases hx : x = o
    · exact ⟨slot o o, fun hn => (hn hx).elim⟩
    have hc : (G.neighborFinset x).card = Fintype.card (Fin k × Bool) := by
      simp [deg, mul_comm]
    obtain ⟨a, ha⟩ := fill _ o (slot x) hc (by simpa only [mem_neighborFinset] using inj x hx)
    exact ⟨a, fun _ => ha⟩
  choose a ha using complete
  let D (x y : V) := if x = o then (a y).1 else if y = o then (a x).1 else C x y
  let H (i : Fin k) (x : V) := if x = o then 0 else h i x + 1
  apply descent G o deg D H
  · intro x y
    by_cases hx : x = o <;> by_cases hy : y = o <;> simp [D, hx, hy, sym x y]
  intro x hx i
  obtain ⟨y, hy, ey⟩ := ha x hx (i, true)
  obtain ⟨z, hz, ez⟩ := ha x hx (i, false)
  have color (v : V) (b : Bool) (e : (if v = o then a x else slot x v) = (i, b)) :
      D x v = i := by
    by_cases hv : v = o <;> simpa [D, hx, hv, slot] using congrArg Prod.fst e
  refine ⟨y, z, ?_, (mem_neighborFinset _ _ _).mp hy, (mem_neighborFinset _ _ _).mp hz,
    color y true ey, color z false ez, ?_⟩
  · intro eq
    subst z
    have absurd : true = false := congrArg Prod.snd (ey.symm.trans ez)
    contradiction
  by_cases he : y = o
  · simp [H, hx, he]
  have cmp : C x y = i ∧ h (C x y) y < h (C x y) x := by
    simpa [he, slot] using ey
  simpa [H, hx, he, cmp.1] using cmp.2

/-- When all steps generate, the inverse pairs already give the whole decomposition.
We construct the index set as an image, without assuming a choice of representatives. -/
lemma generating_pairs {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {S : Finset A} (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (hc : S.card = 8)
    (free : ∀ s ∈ S, -s ≠ s) (gen : ∀ s ∈ S, ∀ x : A, ∃ n : ℕ, n • s = x) :
    ∃ (u : Fin 4 → A) (c : ∀ j, (cayley S).Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges) := by
  let pair (x : A) : Finset A := {x, -x}
  let P := S.image pair
  have inv (x : A) : pair (-x) = pair x := by simp [pair, Finset.pair_comm]
  have prop (p : Finset A) (hp : p ∈ P) :
      p ⊆ S ∧ p.card = 2 ∧ (∀ x ∈ p, -x ∈ p) ∧ ∀ x : A, pair x = p ↔ x ∈ p := by
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hp
    have hne := (free s hs').symm
    refine ⟨?_, by simp [pair, hne], ?_, ?_⟩
    · intro x hx
      simp only [pair, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs'
      · exact hs s hs'
    · intro x hx
      simp only [pair, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [pair]
    · intro x
      constructor
      · intro eq
        rw [← eq]
        simp [pair]
      · intro hx
        simp only [pair, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact inv s
  have size : Fintype.card ↥P = 4 := by
    have eq := card_eq_sum_card_fiberwise (f := pair) (s := S) (t := P)
      (fun x hx => mem_image_of_mem pair hx)
    have two : ∑ p ∈ P, (S.filter fun x => pair x = p).card = ∑ _p ∈ P, 2 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨sub, c, _, iff⟩ := prop p hp
      have same : (S.filter fun x => pair x = p) = p := by
        ext x
        rw [mem_filter, iff]
        exact and_iff_right_of_imp (fun hx => sub hx)
      rw [same, c]
    rw [two, sum_const, smul_eq_mul] at eq
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq size).symm
  let F (i : Fin 4) := cayley (e i).val
  have no (i : Fin 4) : (0 : A) ∉ (e i).val :=
    fun h => h0 ((prop _ (e i).property).1 h)
  have adj (i : Fin 4) (x y : A) : (F i).Adj x y ↔ y - x ∈ (e i).val :=
    cayley_adj_iff (no i) (prop _ (e i).property).2.2.1 x y
  apply pack (cayley S) F
  · intro i x y a
    exact (cayley_adj_iff h0 hs x y).mpr ((prop _ (e i).property).1 ((adj i x y).mp a))
  · intro i
    obtain ⟨s, hs', eq⟩ := mem_image.mp (e i).property
    have step (x : A) : (F i).Adj x (x + s) := by
      rw [adj, add_sub_cancel_left, ← eq]
      simp [pair]
    have reach (x : A) : (F i).Reachable 0 x := by
      obtain ⟨n, rfl⟩ := gen s hs' x
      induction n with
      | zero => rw [zero_smul]
      | succ n ih => rw [succ_nsmul]; exact ih.trans (step _).reachable
    exact ⟨fun x y => (reach x).symm.trans (reach y)⟩
  · intro i x
    have b := prop _ (e i).property
    exact (cayley_degree_eq (no i) b.2.2.1 x).trans b.2.1
  · intro x y a
    have hm := (cayley_adj_iff h0 hs x y).mp a
    obtain ⟨i, eq⟩ := e.surjective ⟨pair (y - x), mem_image_of_mem pair hm⟩
    have he : pair (y - x) = (e i).val := by rw [eq]
    refine ⟨i, (adj i x y).mpr (((prop _ (e i).property).2.2.2 _).mp he), ?_⟩
    intro j hj
    apply e.injective
    exact Subtype.ext ((((prop _ (e j).property).2.2.2 _).mpr ((adj j x y).mp hj)).symm.trans he)

/-- Four inverse pairs, at least one of which generates a proper subgroup. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    9 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 8 →
      (cayley S).Connected →
      (∀ s ∈ S, -s ≠ s) →
      (∃ s ∈ S, ∃ x : (∀ i : Fin r, ZMod (d i)), ∀ n : ℕ, n • s ≠ x) →
      ∃ (C : (∀ i : Fin r, ZMod (d i)) → (∀ i : Fin r, ZMod (d i)) → Fin 4)
        (h : Fin 4 → (∀ i : Fin r, ZMod (d i)) → ℕ),
        (∀ x y, C x y = C y x) ∧
        ∀ x, x ≠ 0 → Set.InjOn
          (fun y => (C x y, decide (h (C x y) y < h (C x y) x)))
          {y | y ≠ 0 ∧ (cayley S).Adj x y}

/-- A connection set containing an involution. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    9 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 8 →
      (cayley S).Connected →
      (∃ s ∈ S, -s = s) →
      ∃ (C : (∀ i : Fin r, ZMod (d i)) → (∀ i : Fin r, ZMod (d i)) → Fin 4)
        (h : Fin 4 → (∀ i : Fin r, ZMod (d i)) → ℕ),
        (∀ x y, C x y = C y x) ∧
        ∀ x, x ≠ 0 → Set.InjOn
          (fun y => (C x y, decide (h (C x y) y < h (C x y) x)))
          {y | y ≠ 0 ∧ (cayley S).Adj x y}

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1.H2 := by
  intro h₁ h₂ r d inst pp card S h0 hs hc conn
  have : Nontrivial (∀ i : Fin r, ZMod (d i)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide : 1 < 9) card)
  have deg (x) : (cayley S).degree x = 2 * 4 :=
    (cayley_degree_eq h0 hs x).trans hc
  by_cases free : ∀ s ∈ S, -s ≠ s
  · by_cases gen : ∀ s ∈ S, ∀ x : (∀ i : Fin r, ZMod (d i)), ∃ n : ℕ, n • s = x
    · exact generating_pairs h0 hs hc free gen
    push Not at gen
    obtain ⟨C, h, sym, inj⟩ := h₁ r d pp card S h0 hs hc conn free gen
    exact punctured (cayley S) 0 deg C h sym inj
  · push Not at free
    obtain ⟨C, h, sym, inj⟩ := h₂ r d pp card S h0 hs hc conn free
    exact punctured (cayley S) 0 deg C h sym inj

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R2
