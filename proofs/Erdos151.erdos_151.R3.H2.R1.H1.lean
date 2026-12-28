import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1

-- Credit: @bennybuoy, @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/277120
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379358

/- A unique common neighbour of 0 and v gives a forbidden cover.
Consequently every vertex outside the closed neighbourhood of 0
must receive at least two of its at most 48 outgoing edges.
This forces order at most 33. The first 33 vertices of the Ramsey example
below then contradict the asserted jump to 9. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L6-L23 (via LTS Wiki)
open Finset SimpleGraph
open scoped Classical

namespace Erdos151RamseyQuarter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L29-L40 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L78-L190 (via LTS Wiki)
private def edge (rows : Array Nat) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

private def valid (rows : Array Nat) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    !edge rows i i && (List.range n).all fun j =>
      (edge rows i j == edge rows j i) &&
      (!edge rows i j || (rows.getD i 0 &&& rows.getD j 0) == 0)


private def bounded (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, x :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun y => !adj x y)
      | _, _ => false

private theorem bounded_sound (adj : ℕ → ℕ → Bool) (fuel cap : ℕ) (xs : List ℕ)
    (s : Finset ℕ) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset ℕ} {ys : List ℕ} (incl : ∀ x ∈ t, x ∈ ys) :
      t.card ≤ ys.length := by
    exact (Finset.card_le_card (show t ⊆ ys.toFinset from fun _ hx => by simpa using incl _ hx)).trans
      ys.toFinset_card_le
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons x tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k + 1) tail = true ∧
            bounded adj fuel k (tail.filter fun y => !adj x y) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases hx : x ∈ s
        · have hsmall : (s.erase x).card ≤ k := by
            apply ih k _ (s.erase x) both.2
            · intro y hy
              obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (mem y hyS)).resolve_left hyx,
                by simp [ind x hx y hyS hyx.symm]⟩
            · intro y hy z hz hyz
              exact ind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
          have := Finset.card_erase_add_one hx
          omega
        · apply ih (k + 1) tail s both.1 _ ind
          intro y hy
          exact (List.mem_cons.mp (mem y hy)).resolve_left (fun he => hx (he ▸ hy))

-- Check the whole vertex range once. Restrict by reading the first m rows
-- and columns directly, keeping the certificate on natural indices.
private theorem of_rows (rows : Array Nat) (n cap : ℕ) (hv : valid rows n = true)
    (checks : bounded (edge rows) n cap (List.range n) = true) {m : ℕ} (hm : m ≤ n) :
    Erdos151.H m ≤ cap := by
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun F _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  intro k hk
  have hrow (i : Fin m) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr (lt_of_lt_of_le i.isLt hm)))
  have hpair (i j : Fin m) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr (lt_of_lt_of_le j.isLt hm)))
  let G : SimpleGraph (Fin m) :=
    { Adj := fun i j => edge rows i j = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by simpa [h] using (hrow i).1⟩ }
  have free : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    change edge rows a b = true at hab
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      simpa [hab] using (hpair a b).2
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  obtain ⟨s, hs⟩ := hk G free
  let t := s.map ⟨Fin.val, Fin.val_injective⟩
  have hcard : t.card = k := by rw [show t.card = s.card from Finset.card_map _, hs.card_eq]
  rw [← hcard]
  apply bounded_sound (edge rows) n cap (List.range n) t checks
  · intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact List.mem_range.mpr (lt_of_lt_of_le u.isLt hm)
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet hu hv (fun e => hxy (congrArg Fin.val e)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L205-L211 (via LTS Wiki)
private def rowsThirtyFive : Array Nat := #[
  17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L245-L250 (via LTS Wiki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyThree {m : ℕ} (hm : m ≤ 33) : Erdos151.H m ≤ 8 := by
  refine of_rows rowsThirtyFive 33 8 (by rfl) ?_ hm
  decide +kernel

end Erdos151RamseyQuarter

/-- In the proposed obstruction a vertex outside the closed neighbourhood
of zero is reached through at least two neighbours of zero. -/
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1.H1 := by
  intro m G _ _ h9 _ hdiam cover deg _ links
  let N (u : Fin (m+1)) := univ.filter (G.Adj u)
  have memN (x y) : y ∈ N x ↔ G.Adj x y := by simp [N]
  have sz (u) : (N u).card = 8 := deg u
  have outside (u v x) (ux : G.Adj u x) (vx : ¬ G.Adj v x) :
      ∃ y, G.Adj v y ∧ ¬ G.Adj u y ∧ G.Adj x y := by
    by_contra! none
    let C := (N u \ N v).erase x
    have small := cover u v C (by
      intro a b ua va vb ub ab
      left
      by_cases e : a = x
      · subst a
        exact (none b vb ub ab).elim
      exact mem_erase.mpr ⟨e, mem_sdiff.mpr ⟨(memN _ _).mpr ua, fun h => va ((memN _ _).mp h)⟩⟩)
    have sub : insert x (N v) ⊆ univ.filter (fun a => (G.Adj u a ∨ G.Adj v a) ∧ a ∉ C) := by
      intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp ha with rfl | hv
      · exact ⟨Or.inl ux, notMem_erase _ _⟩
      · exact ⟨Or.inr ((memN _ _).mp hv), fun q => (mem_sdiff.mp (mem_erase.mp q).2).2 hv⟩
    have big := card_le_card sub
    rw [card_insert_of_notMem (fun h => vx ((memN _ _).mp h)), sz] at big
    omega
  let B := insert 0 (N 0)
  let W := univ \ B
  have z0 : 0 ∉ N 0 := fun h => (G.loopless.irrefl 0) ((memN _ _).mp h)
  have Bsize : B.card = 9 := by rw [card_insert_of_notMem z0, sz]
  have twice (v) (hv : v ∈ W) : 2 ≤ ((N 0).filter fun x => G.Adj x v).card := by
    have out := (mem_sdiff.mp hv).2
    have nv : ¬ G.Adj 0 v := fun h => out (mem_insert_of_mem ((memN _ _).mpr h))
    obtain ⟨w, hw, vw⟩ := hdiam 0 v (fun h => out (h ▸ mem_insert_self 0 (N 0))) nv
    obtain ⟨u, hu, wu⟩ := (links 0).1 w ((memN _ _).mpr hw)
    obtain ⟨y, vy, uy, hy⟩ := outside u v 0 ((memN 0 u).mp hu).symm (fun h => nv h.symm)
    have ne : w ≠ y := fun e => uy (e ▸ wu.symm)
    exact Finset.one_lt_card.mpr ⟨w, mem_filter.mpr ⟨(memN _ _).mpr hw, vw.symm⟩,
      y, mem_filter.mpr ⟨(memN _ _).mpr hy, vy.symm⟩, ne⟩
  have six (w) (hw : w ∈ N 0) : (W.filter (G.Adj w)).card ≤ 6 := by
    obtain ⟨y, hy, wy⟩ := (links 0).1 w hw
    have inter : 1 < (N w ∩ B).card := Finset.one_lt_card.mpr
      ⟨0, mem_inter.mpr ⟨(memN _ _).mpr ((memN _ _).mp hw).symm, mem_insert_self _ _⟩,
       y, mem_inter.mpr ⟨(memN _ _).mpr wy, mem_insert_of_mem hy⟩,
       fun e => z0 (e.symm ▸ hy)⟩
    have partition := card_sdiff_add_card_inter (N w) B
    rw [sz] at partition
    have eq : W.filter (G.Adj w) = N w \ B := by
      ext v
      simp [N, W, and_comm]
    rw [eq]
    omega
  have bound : W.card * 2 ≤ 8 * 6 := by
    calc
      W.card * 2 = ∑ _v ∈ W, (2 : ℕ) := by simp
      _ ≤ ∑ v ∈ W, ((N 0).filter (fun x => G.Adj x v)).card := sum_le_sum twice
      _ = ∑ x ∈ N 0, (W.filter (G.Adj x)).card := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ N 0, (6 : ℕ) := sum_le_sum six
      _ = 8 * 6 := by simp [sz]
  have size : W.card = m + 1 - B.card := by simp [W, card_sdiff_of_subset (subset_univ _)]
  have small : m + 1 ≤ 33 := by omega
  have impossible := Erdos151RamseyQuarter.thirtyThree small
  omega
