import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1

/-!
# Finding a directed triangle or square at outdegree three

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Credit: L. Caccetta and R. Häggkvist for the problem. See
https://dwest.web.illinois.edu/openp/cacchagg.html for the known small-degree cases.

Fix v with at least three predecessors P. In the absence of triangles, any
three successors contain a sink for the induced orientation. For a sink a
in the successors of v, P, N(v), N(a), {v} are disjoint. Thus n ≥ 10.
Take a sink b in N(a). Unless b sends an arc into P, the disjoint sets
P, N(a), N(b), {a,v} would require at least 11 vertices.
-/

namespace ThreeSuccessors

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem high {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {r : ℕ} (deg : ∀ v, outdegree G v = r) :
    ∃ v, r ≤ (univ.filter (fun w => G.Adj w v)).card := by
  have count :
      (∑ v : V, (univ.filter (fun w => G.Adj w v)).card) = ∑ _v : V, r := by
    calc
      _ = ∑ v : V, outdegree G v := by
        simp only [outdegree, Finset.card_filter]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun v _ => deg v)
  by_contra h
  have less (v : V) (_ : v ∈ univ) :
      (univ.filter (fun w => G.Adj w v)).card < r := lt_of_not_ge (fun e => h ⟨v, e⟩)
  exact (Finset.sum_lt_sum_of_nonempty univ_nonempty less).ne count

theorem ceil_ge {n r m : ℕ} (hr : 0 < r) (h : m * r < n) :
    m + 1 ≤ ⌈(n : ℚ) / r⌉₊ := by
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ (by exact_mod_cast hr : (0 : ℚ) < r)]
  exact_mod_cast h

theorem cycle_three {V : Type} {G : Digraph V} (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have ne {x y : V} (h : G.Adj x y) : x ≠ y := fun e => ori x y h (e ▸ h)
  let f : Fin 3 → V := ![a,b,c]
  refine ⟨by decide, f, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, ne hab, ne hbc, ne hca, (ne hab).symm, (ne hbc).symm, (ne hca).symm] at h ⊢
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca

theorem force_arc {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {r : ℕ} (size : Fintype.card V ≤ 2 * r + 2)
    (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    {v y z : V} (hin : r ≤ (univ.filter (fun w => G.Adj w v)).card)
    (hout : outdegree G y = r) (hy : G.Adj v y) (hz : G.Adj v z) (hne : y ≠ z) :
    G.Adj y z := by
  classical
  by_contra miss
  let P := univ.filter (fun w => G.Adj w v)
  let Q := univ.filter (fun w => G.Adj y w)
  have d : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro t ht hu
    exact free ⟨v, y, t, hy, (mem_filter.mp hu).2, (mem_filter.mp ht).2⟩
  have loop (t : V) : ¬ G.Adj t t := fun h => ori t t h h
  have h1 : z ∉ P ∪ Q := by simp [P, Q, ori v z hz, miss]
  have h2 : y ∉ insert z (P ∪ Q) := by simp [P, Q, hne, ori v y hy, loop]
  have h3 : v ∉ insert y (insert z (P ∪ Q)) := by
    have nvy : v ≠ y := fun h => loop y (h ▸ hy)
    have nvz : v ≠ z := fun h => loop z (h ▸ hz)
    simp [P, Q, nvy, nvz, loop, ori v y hy]
  have upper := (insert v (insert y (insert z (P ∪ Q)))).card_le_univ
  rw [card_insert_of_notMem h3, card_insert_of_notMem h2, card_insert_of_notMem h1,
    card_union_of_disjoint d] at upper
  change r ≤ P.card at hin
  change Q.card = r at hout
  omega

theorem cycle_four {V : Type} {G : Digraph V} (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    HasDirectedCycleOfLength G 4 := by
  have ne {x y : V} (h : G.Adj x y) : x ≠ y := fun e => ori x y h (e ▸ h)
  have ac : a ≠ c := fun e => ori a b ab (e.symm ▸ bc)
  have bd : b ≠ d := fun e => ori b c bc (e.symm ▸ cd)
  let f : Fin 4 → V := ![a,b,c,d]
  refine ⟨by decide, f, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, ne ab, ne bc, ne cd, ne da, ac, bd,
        (ne ab).symm, (ne bc).symm, (ne cd).symm, (ne da).symm, ac.symm, bd.symm] at h ⊢
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact da

variable {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- A finite triangle-free orientation with outdegree exactly three has
a successor missing the whole original out-neighborhood at every vertex. -/
theorem sink (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    (free : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)
    (deg : ∀ v, outdegree G v = 3) (v : V) :
    ∃ a, G.Adj v a ∧ ∀ b, G.Adj v b → ¬ G.Adj a b := by
  classical
  have ne {x y : V} (h : G.Adj x y) : x ≠ y := fun e => ori x y h (e ▸ h)
  let S := univ.filter (G.Adj v)
  have card : S.card = 3 := deg v
  by_contra bad
  have step (x : V) (e : G.Adj v x) : ∃ y, G.Adj v y ∧ G.Adj x y := by
    by_contra none
    exact bad ⟨x, e, fun y hy xy => none ⟨y, hy, xy⟩⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have vx := (mem_filter.mp hx).2
  obtain ⟨y, vy, xy⟩ := step x vx
  obtain ⟨z, vz, yz⟩ := step y vy
  obtain ⟨w, vw, zw⟩ := step z vz
  have xz : x ≠ z := fun e => ori x y xy (e.symm ▸ yz)
  have yw : y ≠ w := fun e => ori y z yz (e.symm ▸ zw)
  have xw : x ≠ w := fun e => free ⟨x, y, z, xy, yz, e.symm ▸ zw⟩
  have sub : ({x, y, z, w} : Finset V) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases ht with h | h | h | h <;> subst t <;> assumption
  have four : ({x, y, z, w} : Finset V).card = 4 := by
    simp [ne xy, ne yz, ne zw, xz, yw, xw]
  have := card_le_card sub
  omega

theorem square (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    (free : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)
    (deg : ∀ v, outdegree G v = 3) {v : V}
    (hv : 3 ≤ (univ.filter (fun w => G.Adj w v)).card)
    (hn : Fintype.card V ≤ 10) :
    10 ≤ Fintype.card V ∧ HasDirectedCycleOfLength G 4 := by
  classical
  obtain ⟨a, va, sa⟩ := sink ori free deg v
  obtain ⟨b, ab, sb⟩ := sink ori free deg a
  let P := univ.filter (fun w => G.Adj w v)
  let A := univ.filter (G.Adj v)
  let B := univ.filter (G.Adj a)
  let C := univ.filter (G.Adj b)
  change 3 ≤ P.card at hv
  have da : A.card = 3 := deg v
  have db : B.card = 3 := deg a
  have dc : C.card = 3 := deg b
  have loop (x : V) : ¬ G.Adj x x := fun h => ori x x h h
  have pb : Disjoint P B := disjoint_left.mpr fun x h k =>
    free ⟨v, a, x, va, (mem_filter.mp k).2, (mem_filter.mp h).2⟩
  constructor
  · have dis : Disjoint (P ∪ B) A := by
      refine disjoint_left.mpr ?_
      intro x h k
      have vx := (mem_filter.mp k).2
      rcases mem_union.mp h with f | f
      · exact ori v x vx (mem_filter.mp f).2
      · exact sa x vx (mem_filter.mp f).2
    have miss : v ∉ P ∪ B ∪ A := by simp [P, B, A, loop, ori v a va]
    have up := (insert v (P ∪ B ∪ A)).card_le_univ
    rw [card_insert_of_notMem miss, card_union_of_disjoint dis, card_union_of_disjoint pb] at up
    omega
  · by_contra nosq
    have dis : Disjoint (P ∪ B) C := by
      refine disjoint_left.mpr ?_
      intro x h k
      have bx := (mem_filter.mp k).2
      rcases mem_union.mp h with f | f
      · exact nosq (cycle_four ori va ab bx (mem_filter.mp f).2)
      · exact sb x (mem_filter.mp f).2 bx
    have ne : v ≠ a := fun h => loop a (h ▸ va)
    have bv : ¬ G.Adj b v := fun e => free ⟨v, a, b, va, ab, e⟩
    have ma : a ∉ P ∪ B ∪ C := by simp [P, B, C, loop, ori v a va, ori a b ab]
    have mv : v ∉ insert a (P ∪ B ∪ C) := by simp [P, B, C, ne, loop, ori v a va, bv]
    have up := (insert v (insert a (P ∪ B ∪ C))).card_le_univ
    rw [card_insert_of_notMem mv, card_insert_of_notMem ma,
      card_union_of_disjoint dis, card_union_of_disjoint pb] at up
    omega

end ThreeSuccessors

open Finset ThreeSuccessors OMA.S_opg_caccetta_haggkvist_conjecture

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro V _ _ G _ r hn hr ori _ deg size _ _
  obtain ⟨v, hv⟩ := high G deg
  by_cases tri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, ab, bc, ca⟩ := tri
    exact ⟨3, ceil_ge (by omega : 0 < r) size, cycle_three ori ab bc ca⟩
  rcases eq_or_lt_of_le hr with e | larger
  · subst r
    obtain ⟨ten, cyc⟩ := square ori tri deg hv hn
    exact ⟨4, ceil_ge (by decide : 0 < 3) (by omega : 3 * 3 < Fintype.card V), cyc⟩
  · have small : Fintype.card V ≤ 2 * r + 2 := by omega
    have large : 1 < (univ.filter (fun w => G.Adj v w)).card :=
      show 1 < outdegree G v by rw [deg]; omega
    obtain ⟨y, z, hy, hz, ne⟩ := Finset.one_lt_card_iff.mp large
    have vy := (mem_filter.mp hy).2
    have vz := (mem_filter.mp hz).2
    exact (ori y z (force_arc small ori tri hv (deg y) vy vz ne)
      (force_arc small ori tri hv (deg z) vz vy ne.symm)).elim
