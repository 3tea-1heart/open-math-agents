import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos64.erdos_64.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R3.H2.R1.H2.R1.H2.R1
-- Credit: @chaplinkyle

open SimpleGraph Finset

namespace Erdos64MinDeg3Le10


private lemma cycle8_of_oct {V : Type*} {G : SimpleGraph V}
    (f : Fin 8 → V) (hinj : Function.Injective f)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2))
    (h23 : G.Adj (f 2) (f 3)) (h34 : G.Adj (f 3) (f 4))
    (h45 : G.Adj (f 4) (f 5)) (h56 : G.Adj (f 5) (f 6))
    (h67 : G.Adj (f 6) (f 7)) (h70 : G.Adj (f 7) (f 0)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  let w : G.Walk (f 0) (f 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
      (Walk.cons h45 (Walk.cons h56 (Walk.cons h67 (Walk.cons h70 Walk.nil)))))))
  have hne : ∀ i j : Fin 8, i ≠ j → f i ≠ f j := fun i j hij h => hij (hinj h)
  refine ⟨3, f 0, w, by omega, ?_, rfl⟩
  have hsupp : w.support.tail.Nodup := by
    simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide),
        hne 1 5 (by decide), hne 1 6 (by decide), hne 1 7 (by decide), hne 1 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide),
        hne 2 6 (by decide), hne 2 7 (by decide), hne 2 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide),
        hne 3 7 (by decide), hne 3 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 4 5 (by decide), hne 4 6 (by decide), hne 4 7 (by decide), hne 4 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 5 6 (by decide), hne 5 7 (by decide), hne 5 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hne 6 7 (by decide), hne 6 0 (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
    · simp [hne 7 0 (by decide)]
  have hne_nil : w ≠ Walk.nil := by simp [w]
  have hedges : w.edges.Nodup := by
    have hstep : ∀ i j k l : Fin 8, (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
        s(f i, f j) ≠ s(f k, f l) := by
      intro i j k l h1 h2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases h1 with hi | hj
        · exact hi (hinj ha)
        · exact hj (hinj hb)
      · rcases h2 with hi | hj
        · exact hi (hinj ha)
        · exact hj (hinj hb)
    simp only [w, Walk.edges_cons, Walk.edges_nil]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 0 1 1 2 (by decide) (by decide), hstep 0 1 2 3 (by decide) (by decide),
        hstep 0 1 3 4 (by decide) (by decide), hstep 0 1 4 5 (by decide) (by decide),
        hstep 0 1 5 6 (by decide) (by decide), hstep 0 1 6 7 (by decide) (by decide),
        hstep 0 1 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 1 2 2 3 (by decide) (by decide), hstep 1 2 3 4 (by decide) (by decide),
        hstep 1 2 4 5 (by decide) (by decide), hstep 1 2 5 6 (by decide) (by decide),
        hstep 1 2 6 7 (by decide) (by decide), hstep 1 2 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 2 3 3 4 (by decide) (by decide), hstep 2 3 4 5 (by decide) (by decide),
        hstep 2 3 5 6 (by decide) (by decide), hstep 2 3 6 7 (by decide) (by decide),
        hstep 2 3 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 3 4 4 5 (by decide) (by decide), hstep 3 4 5 6 (by decide) (by decide),
        hstep 3 4 6 7 (by decide) (by decide), hstep 3 4 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 4 5 5 6 (by decide) (by decide), hstep 4 5 6 7 (by decide) (by decide),
        hstep 4 5 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp [hstep 5 6 6 7 (by decide) (by decide), hstep 5 6 7 0 (by decide) (by decide)]
    rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
    · simp [hstep 6 7 7 0 (by decide) (by decide)]
  exact ⟨⟨⟨hedges⟩, hne_nil⟩, hsupp⟩

private lemma card_three_of_ne {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : ({u, v, w} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr hvw
  · intro h; rcases mem_insert.mp h with rfl | h2
    · exact huv rfl
    · exact huw (mem_singleton.mp h2)

private lemma inj6 {V : Type*} {v0 v1 v2 v3 v4 v5 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5) :
    Function.Injective (fun i : Fin 6 => match i with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

private lemma inj4 {V : Type*} {v6 v7 v8 v9 : V}
    (h67 : v6 ≠ v7) (h68 : v6 ≠ v8) (h69 : v6 ≠ v9)
    (h78 : v7 ≠ v8) (h79 : v7 ≠ v9) (h89 : v8 ≠ v9) :
    Function.Injective (fun i : Fin 4 => match i with
      | 0 => v6 | 1 => v7 | 2 => v8 | 3 => v9) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

private lemma inj10_of_disj {V : Type*} [DecidableEq V]
    {a b c x y z v6 v7 v8 v9 : V} {R : Finset V}
    (hC : Function.Injective (fun i : Fin 6 => match i with
      | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z))
    (hR : Function.Injective (fun i : Fin 4 => match i with
      | 0 => v6 | 1 => v7 | 2 => v8 | 3 => v9))
    (hdisj : ∀ u ∈ R, u ∉ ({a, b, c, x, y, z} : Finset V))
    (h6 : v6 ∈ R) (h7 : v7 ∈ R) (h8 : v8 ∈ R) (h9 : v9 ∈ R) :
    Function.Injective (fun i : Fin 10 => match i with
      | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
      | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9) := by
  let gC : Fin 6 → V := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
  let gR : Fin 4 → V := fun i => match i with
    | 0 => v6 | 1 => v7 | 2 => v8 | 3 => v9
  have hmemC : ∀ k : Fin 6, gC k ∈ ({a, b, c, x, y, z} : Finset V) := by
    intro k; fin_cases k <;> simp [gC]
  have hmemR : ∀ k : Fin 4, gR k ∈ R := by
    intro k; fin_cases k <;> simp [gR] <;> assumption
  have hval : ∀ i : Fin 10,
      (fun i : Fin 10 => match i with
        | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
        | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9) i =
      if h : i.val < 6 then gC ⟨i.val, h⟩ else gR ⟨i.val - 6, by omega⟩ := by
    intro i; fin_cases i <;> rfl
  intro i j hij
  rw [hval i, hval j] at hij
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
  · simp only [dif_pos hi, dif_pos hj] at hij
    have := hC hij
    exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) this)
  · simp only [dif_pos hi, dif_neg hj] at hij
    exact absurd (hij ▸ hmemC ⟨i.val, hi⟩) (hdisj _ (hmemR ⟨j.val - 6, by omega⟩))
  · simp only [dif_neg hi, dif_pos hj] at hij
    exact absurd (hij.symm ▸ hmemC ⟨j.val, hj⟩) (hdisj _ (hmemR ⟨i.val - 6, by omega⟩))
  · simp only [dif_neg hi, dif_neg hj] at hij
    have := hR hij
    have hsub : i.val - 6 = j.val - 6 := congrArg Fin.val this
    exact Fin.ext (by omega)

private lemma inj_of_pairwise_ne {V : Type*} (f : Fin 8 → V)
    (h : ∀ i j : Fin 8, i.val < j.val → f i ≠ f j) : Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact h i j hlt hij
  · exact h j i hgt hij.symm

/-- Case (i): R = {p, q, r, s}, Nx = {p, q}, Ny = {q, r}, Nz = {r, s}. -/
private lemma tri_path_case {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {a b c x y z p q r s : V}
    (h10 : Function.Injective (fun i : Fin 10 => match i with
      | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
      | 6 => p | 7 => q | 8 => r | 9 => s))
    (hAll : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = x ∨ v = y ∨ v = z ∨
      v = p ∨ v = q ∨ v = r ∨ v = s)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (hxp : G.Adj x p) (hxq : G.Adj x q) (hyq : G.Adj y q) (hyr : G.Adj y r)
    (hzr : G.Adj z r) (hzs : G.Adj z s) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  let g : Fin 10 → V := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
    | 6 => p | 7 => q | 8 => r | 9 => s
  have hne : ∀ i j : Fin 10, i ≠ j → g i ≠ g j := fun i j hij h => hij (h10 h)
  -- Helper: neighbors of a, b, c, x, y, z are completely known!
  have hna : ∀ u, G.Adj a u → u = b ∨ u = c ∨ u = x := by
    have hsub : ({b, c, x} : Finset V) ⊆ G.neighborFinset a := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab
      · exact (G.mem_neighborFinset _ _).mpr hca.symm
      · exact (G.mem_neighborFinset _ _).mpr hax
    have hc3 : ({b, c, x} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    have heq : ({b, c, x} : Finset V) = G.neighborFinset a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg a, hc3])
    intro u hu
    have hmem : u ∈ ({b, c, x} : Finset V) := heq ▸ (G.mem_neighborFinset a u).mpr hu
    simpa using hmem
  have hnb : ∀ u, G.Adj b u → u = a ∨ u = c ∨ u = y := by
    have hsub : ({a, c, y} : Finset V) ⊆ G.neighborFinset b := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab.symm
      · exact (G.mem_neighborFinset _ _).mpr hbc
      · exact (G.mem_neighborFinset _ _).mpr hby
    have hc3 : ({a, c, y} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
    have heq : ({a, c, y} : Finset V) = G.neighborFinset b :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg b, hc3])
    intro u hu
    have hmem : u ∈ ({a, c, y} : Finset V) := heq ▸ (G.mem_neighborFinset b u).mpr hu
    simpa using hmem
  have hnc : ∀ u, G.Adj c u → u = a ∨ u = b ∨ u = z := by
    have hsub : ({a, b, z} : Finset V) ⊆ G.neighborFinset c := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hca
      · exact (G.mem_neighborFinset _ _).mpr hbc.symm
      · exact (G.mem_neighborFinset _ _).mpr hcz
    have hc3 : ({a, b, z} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 1 (by decide)) (hne 0 5 (by decide)) (hne 1 5 (by decide))
    have heq : ({a, b, z} : Finset V) = G.neighborFinset c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg c, hc3])
    intro u hu
    have hmem : u ∈ ({a, b, z} : Finset V) := heq ▸ (G.mem_neighborFinset c u).mpr hu
    simpa using hmem
  have hnx : ∀ u, G.Adj x u → u = a ∨ u = p ∨ u = q := by
    have hsub : ({a, p, q} : Finset V) ⊆ G.neighborFinset x := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hax.symm
      · exact (G.mem_neighborFinset _ _).mpr hxp
      · exact (G.mem_neighborFinset _ _).mpr hxq
    have hc3 : ({a, p, q} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 6 (by decide)) (hne 0 7 (by decide)) (hne 6 7 (by decide))
    have heq : ({a, p, q} : Finset V) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg x, hc3])
    intro u hu
    have hmem : u ∈ ({a, p, q} : Finset V) := heq ▸ (G.mem_neighborFinset x u).mpr hu
    simpa using hmem
  have hny : ∀ u, G.Adj y u → u = b ∨ u = q ∨ u = r := by
    have hsub : ({b, q, r} : Finset V) ⊆ G.neighborFinset y := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hby.symm
      · exact (G.mem_neighborFinset _ _).mpr hyq
      · exact (G.mem_neighborFinset _ _).mpr hyr
    have hc3 : ({b, q, r} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 1 7 (by decide)) (hne 1 8 (by decide)) (hne 7 8 (by decide))
    have heq : ({b, q, r} : Finset V) = G.neighborFinset y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg y, hc3])
    intro u hu
    have hmem : u ∈ ({b, q, r} : Finset V) := heq ▸ (G.mem_neighborFinset y u).mpr hu
    simpa using hmem
  have hnz : ∀ u, G.Adj z u → u = c ∨ u = r ∨ u = s := by
    have hsub : ({c, r, s} : Finset V) ⊆ G.neighborFinset z := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hcz.symm
      · exact (G.mem_neighborFinset _ _).mpr hzr
      · exact (G.mem_neighborFinset _ _).mpr hzs
    have hc3 : ({c, r, s} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 2 8 (by decide)) (hne 2 9 (by decide)) (hne 8 9 (by decide))
    have heq : ({c, r, s} : Finset V) = G.neighborFinset z :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg z, hc3])
    intro u hu
    have hmem : u ∈ ({c, r, s} : Finset V) := heq ▸ (G.mem_neighborFinset z u).mpr hu
    simpa using hmem
  -- Neighbors of p lie in {x, q, r, s}
  have hp_sub : G.neighborFinset p ⊆ {x, q, r, s} := by
    intro u hu
    have hpu : G.Adj p u := (G.mem_neighborFinset p u).mp hu
    rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hna p hpu.symm with h | h | h
      · exact absurd h (hne 6 1 (by decide))
      · exact absurd h (hne 6 2 (by decide))
      · exact absurd h (hne 6 3 (by decide))
    · rcases hnb p hpu.symm with h | h | h
      · exact absurd h (hne 6 0 (by decide))
      · exact absurd h (hne 6 2 (by decide))
      · exact absurd h (hne 6 4 (by decide))
    · rcases hnc p hpu.symm with h | h | h
      · exact absurd h (hne 6 0 (by decide))
      · exact absurd h (hne 6 1 (by decide))
      · exact absurd h (hne 6 5 (by decide))
    · simp
    · rcases hny p hpu.symm with h | h | h
      · exact absurd h (hne 6 1 (by decide))
      · exact absurd h (hne 6 7 (by decide))
      · exact absurd h (hne 6 8 (by decide))
    · rcases hnz p hpu.symm with h | h | h
      · exact absurd h (hne 6 2 (by decide))
      · exact absurd h (hne 6 8 (by decide))
      · exact absurd h (hne 6 9 (by decide))
    · exact absurd hpu (G.loopless.irrefl _)
    · simp
    · simp
    · simp
  -- Neighbors of s lie in {z, p, q, r}
  have hs_sub : G.neighborFinset s ⊆ {z, p, q, r} := by
    intro u hu
    have hsu : G.Adj s u := (G.mem_neighborFinset s u).mp hu
    rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hna s hsu.symm with h | h | h
      · exact absurd h (hne 9 1 (by decide))
      · exact absurd h (hne 9 2 (by decide))
      · exact absurd h (hne 9 3 (by decide))
    · rcases hnb s hsu.symm with h | h | h
      · exact absurd h (hne 9 0 (by decide))
      · exact absurd h (hne 9 2 (by decide))
      · exact absurd h (hne 9 4 (by decide))
    · rcases hnc s hsu.symm with h | h | h
      · exact absurd h (hne 9 0 (by decide))
      · exact absurd h (hne 9 1 (by decide))
      · exact absurd h (hne 9 5 (by decide))
    · rcases hnx s hsu.symm with h | h | h
      · exact absurd h (hne 9 0 (by decide))
      · exact absurd h (hne 9 6 (by decide))
      · exact absurd h (hne 9 7 (by decide))
    · rcases hny s hsu.symm with h | h | h
      · exact absurd h (hne 9 1 (by decide))
      · exact absurd h (hne 9 7 (by decide))
      · exact absurd h (hne 9 8 (by decide))
    · simp
    · simp
    · simp
    · simp
    · exact absurd hsu (G.loopless.irrefl _)
  by_cases hps : G.Adj p s
  · -- p has degree 3 and neighbors x, s, so p is adjacent to q or r!
    have hp_qr : G.Adj p q ∨ G.Adj p r := by
      by_contra hnone
      push Not at hnone
      have hsub2 : G.neighborFinset p ⊆ {x, s} := by
        intro u hu
        have hmem := hp_sub hu
        simp only [mem_insert, mem_singleton] at hmem ⊢
        rcases hmem with h | h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ (G.mem_neighborFinset p u).mp hu) hnone.1
        · exact absurd (h ▸ (G.mem_neighborFinset p u).mp hu) hnone.2
        · exact Or.inr h
      have hcard := Finset.card_le_card hsub2
      rw [G.card_neighborFinset_eq_degree, hdeg p] at hcard
      have hle2 : ({x, s} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    rcases hp_qr with hpq | hpr
    · -- C8: a - b - y - q - p - s - z - c - a
      let f : Fin 8 → V := fun i => match i with
        | 0 => a | 1 => b | 2 => y | 3 => q | 4 => p | 5 => s | 6 => z | 7 => c
      have hinj : Function.Injective f := by
        have hcomp : f = g ∘ (fun i : Fin 8 => match i with
          | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 7 | 4 => 6 | 5 => 9 | 6 => 5 | 7 => 2) := by
          funext i; fin_cases i <;> rfl
        rw [hcomp]
        exact h10.comp (by decide)
      exact cycle8_of_oct f hinj hab hby hyq hpq.symm hps hzs.symm hcz.symm hca
    · -- C8: a - b - y - r - p - s - z - c - a
      let f : Fin 8 → V := fun i => match i with
        | 0 => a | 1 => b | 2 => y | 3 => r | 4 => p | 5 => s | 6 => z | 7 => c
      have hinj : Function.Injective f := by
        have hcomp : f = g ∘ (fun i : Fin 8 => match i with
          | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 8 | 4 => 6 | 5 => 9 | 6 => 5 | 7 => 2) := by
          funext i; fin_cases i <;> rfl
        rw [hcomp]
        exact h10.comp (by decide)
      exact cycle8_of_oct f hinj hab hby hyr hpr.symm hps hzs.symm hcz.symm hca
  · -- ¬ G.Adj p s: then p is adjacent to both q and r, and s is adjacent to both q and r -> C4!
    have hp_sub3 : G.neighborFinset p ⊆ {x, q, r} := by
      intro u hu
      have hmem := hp_sub hu
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (h ▸ (G.mem_neighborFinset p u).mp hu) hps
    have hp_eq : G.neighborFinset p = {x, q, r} := by
      refine Finset.eq_of_subset_of_card_le hp_sub3 ?_
      rw [G.card_neighborFinset_eq_degree, hdeg p]
      exact Finset.card_le_three
    have hpq : G.Adj p q := (G.mem_neighborFinset p q).mp (by rw [hp_eq]; simp)
    have hpr : G.Adj p r := (G.mem_neighborFinset p r).mp (by rw [hp_eq]; simp)
    have hs_sub3 : G.neighborFinset s ⊆ {z, q, r} := by
      intro u hu
      have hmem := hs_sub hu
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ (G.mem_neighborFinset s u).mp hu).symm hps
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hs_eq : G.neighborFinset s = {z, q, r} := by
      refine Finset.eq_of_subset_of_card_le hs_sub3 ?_
      rw [G.card_neighborFinset_eq_degree, hdeg s]
      exact Finset.card_le_three
    have hsq : G.Adj s q := (G.mem_neighborFinset s q).mp (by rw [hs_eq]; simp)
    have hsr : G.Adj s r := (G.mem_neighborFinset s r).mp (by rw [hs_eq]; simp)
    rcases hno4 p q s r hpq hsq.symm hsr hpr.symm with h | h
    · exact absurd h (hne 6 9 (by decide))
    · exact absurd h (hne 7 8 (by decide))

/-- Case (ii): R = {w, p, q, r}, Nx = {w, p}, Ny = {w, q}, Nz = {w, r}. -/
private lemma tri_star_case {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    {a b c x y z w p q r : V}
    (h10 : Function.Injective (fun i : Fin 10 => match i with
      | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
      | 6 => w | 7 => p | 8 => q | 9 => r))
    (hAll : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = x ∨ v = y ∨ v = z ∨
      v = w ∨ v = p ∨ v = q ∨ v = r)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (hxw : G.Adj x w) (hxp : G.Adj x p) (hyw : G.Adj y w) (hyq : G.Adj y q)
    (hzw : G.Adj z w) (hzr : G.Adj z r) :
    ∃ (k : ℕ) (v : V) (c' : G.Walk v v), 2 ≤ k ∧ c'.IsCycle ∧ c'.length = 2 ^ k := by
  let g : Fin 10 → V := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
    | 6 => w | 7 => p | 8 => q | 9 => r
  have hne : ∀ i j : Fin 10, i ≠ j → g i ≠ g j := fun i j hij h => hij (h10 h)
  have hna : ∀ u, G.Adj a u → u = b ∨ u = c ∨ u = x := by
    have hsub : ({b, c, x} : Finset V) ⊆ G.neighborFinset a := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab
      · exact (G.mem_neighborFinset _ _).mpr hca.symm
      · exact (G.mem_neighborFinset _ _).mpr hax
    have hc3 : ({b, c, x} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    have heq : ({b, c, x} : Finset V) = G.neighborFinset a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg a, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset a u).mpr hu
    simpa using hmem
  have hnb : ∀ u, G.Adj b u → u = a ∨ u = c ∨ u = y := by
    have hsub : ({a, c, y} : Finset V) ⊆ G.neighborFinset b := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab.symm
      · exact (G.mem_neighborFinset _ _).mpr hbc
      · exact (G.mem_neighborFinset _ _).mpr hby
    have hc3 : ({a, c, y} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
    have heq : ({a, c, y} : Finset V) = G.neighborFinset b :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg b, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset b u).mpr hu
    simpa using hmem
  have hnc : ∀ u, G.Adj c u → u = a ∨ u = b ∨ u = z := by
    have hsub : ({a, b, z} : Finset V) ⊆ G.neighborFinset c := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hca
      · exact (G.mem_neighborFinset _ _).mpr hbc.symm
      · exact (G.mem_neighborFinset _ _).mpr hcz
    have hc3 : ({a, b, z} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 1 (by decide)) (hne 0 5 (by decide)) (hne 1 5 (by decide))
    have heq : ({a, b, z} : Finset V) = G.neighborFinset c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg c, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset c u).mpr hu
    simpa using hmem
  have hnw : ∀ u, G.Adj w u → u = x ∨ u = y ∨ u = z := by
    have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset w := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hxw.symm
      · exact (G.mem_neighborFinset _ _).mpr hyw.symm
      · exact (G.mem_neighborFinset _ _).mpr hzw.symm
    have hc3 : ({x, y, z} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide))
    have heq : ({x, y, z} : Finset V) = G.neighborFinset w :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg w, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset w u).mpr hu
    simpa using hmem
  have hny : ∀ u, G.Adj y u → u = b ∨ u = w ∨ u = q := by
    have hsub : ({b, w, q} : Finset V) ⊆ G.neighborFinset y := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hby.symm
      · exact (G.mem_neighborFinset _ _).mpr hyw
      · exact (G.mem_neighborFinset _ _).mpr hyq
    have hc3 : ({b, w, q} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 1 6 (by decide)) (hne 1 8 (by decide)) (hne 6 8 (by decide))
    have heq : ({b, w, q} : Finset V) = G.neighborFinset y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg y, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset y u).mpr hu
    simpa using hmem
  have hnz : ∀ u, G.Adj z u → u = c ∨ u = w ∨ u = r := by
    have hsub : ({c, w, r} : Finset V) ⊆ G.neighborFinset z := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hcz.symm
      · exact (G.mem_neighborFinset _ _).mpr hzw
      · exact (G.mem_neighborFinset _ _).mpr hzr
    have hc3 : ({c, w, r} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 2 6 (by decide)) (hne 2 9 (by decide)) (hne 6 9 (by decide))
    have heq : ({c, w, r} : Finset V) = G.neighborFinset z :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg z, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset z u).mpr hu
    simpa using hmem
  have hnx : ∀ u, G.Adj x u → u = a ∨ u = w ∨ u = p := by
    have hsub : ({a, w, p} : Finset V) ⊆ G.neighborFinset x := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hax.symm
      · exact (G.mem_neighborFinset _ _).mpr hxw
      · exact (G.mem_neighborFinset _ _).mpr hxp
    have hc3 : ({a, w, p} : Finset V).card = 3 := by
      exact card_three_of_ne (hne 0 6 (by decide)) (hne 0 7 (by decide)) (hne 6 7 (by decide))
    have heq : ({a, w, p} : Finset V) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg x, hc3])
    intro u hu
    have hmem : u ∈ _ := heq ▸ (G.mem_neighborFinset x u).mpr hu
    simpa using hmem
  -- p has neighbors in {x, q, r}, so p is adjacent to q!
  have hp_sub : G.neighborFinset p ⊆ {x, q, r} := by
    intro u hu
    have hpu : G.Adj p u := (G.mem_neighborFinset p u).mp hu
    rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hna p hpu.symm with h | h | h
      · exact absurd h (hne 7 1 (by decide))
      · exact absurd h (hne 7 2 (by decide))
      · exact absurd h (hne 7 3 (by decide))
    · rcases hnb p hpu.symm with h | h | h
      · exact absurd h (hne 7 0 (by decide))
      · exact absurd h (hne 7 2 (by decide))
      · exact absurd h (hne 7 4 (by decide))
    · rcases hnc p hpu.symm with h | h | h
      · exact absurd h (hne 7 0 (by decide))
      · exact absurd h (hne 7 1 (by decide))
      · exact absurd h (hne 7 5 (by decide))
    · simp
    · rcases hny p hpu.symm with h | h | h
      · exact absurd h (hne 7 1 (by decide))
      · exact absurd h (hne 7 6 (by decide))
      · exact absurd h (hne 7 8 (by decide))
    · rcases hnz p hpu.symm with h | h | h
      · exact absurd h (hne 7 2 (by decide))
      · exact absurd h (hne 7 6 (by decide))
      · exact absurd h (hne 7 9 (by decide))
    · rcases hnw p hpu.symm with h | h | h
      · exact absurd h (hne 7 3 (by decide))
      · exact absurd h (hne 7 4 (by decide))
      · exact absurd h (hne 7 5 (by decide))
    · exact absurd hpu (G.loopless.irrefl _)
    · simp
    · simp
  have hp_eq : G.neighborFinset p = {x, q, r} := by
    refine Finset.eq_of_subset_of_card_le hp_sub ?_
    rw [G.card_neighborFinset_eq_degree, hdeg p]
    exact Finset.card_le_three
  have hpq : G.Adj p q := (G.mem_neighborFinset p q).mp (by rw [hp_eq]; simp)
  -- q has neighbors in {y, p, r}, so q is adjacent to r!
  have hq_sub : G.neighborFinset q ⊆ {y, p, r} := by
    intro u hu
    have hqu : G.Adj q u := (G.mem_neighborFinset q u).mp hu
    rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hna q hqu.symm with h | h | h
      · exact absurd h (hne 8 1 (by decide))
      · exact absurd h (hne 8 2 (by decide))
      · exact absurd h (hne 8 3 (by decide))
    · rcases hnb q hqu.symm with h | h | h
      · exact absurd h (hne 8 0 (by decide))
      · exact absurd h (hne 8 2 (by decide))
      · exact absurd h (hne 8 4 (by decide))
    · rcases hnc q hqu.symm with h | h | h
      · exact absurd h (hne 8 0 (by decide))
      · exact absurd h (hne 8 1 (by decide))
      · exact absurd h (hne 8 5 (by decide))
    · rcases hnx q hqu.symm with h | h | h
      · exact absurd h (hne 8 0 (by decide))
      · exact absurd h (hne 8 6 (by decide))
      · exact absurd h (hne 8 7 (by decide))
    · simp
    · rcases hnz q hqu.symm with h | h | h
      · exact absurd h (hne 8 2 (by decide))
      · exact absurd h (hne 8 6 (by decide))
      · exact absurd h (hne 8 9 (by decide))
    · rcases hnw q hqu.symm with h | h | h
      · exact absurd h (hne 8 3 (by decide))
      · exact absurd h (hne 8 4 (by decide))
      · exact absurd h (hne 8 5 (by decide))
    · simp
    · exact absurd hqu (G.loopless.irrefl _)
    · simp
  have hq_eq : G.neighborFinset q = {y, p, r} := by
    refine Finset.eq_of_subset_of_card_le hq_sub ?_
    rw [G.card_neighborFinset_eq_degree, hdeg q]
    exact Finset.card_le_three
  have hqr : G.Adj q r := (G.mem_neighborFinset q r).mp (by rw [hq_eq]; simp)
  -- C8: a - x - p - q - r - z - c - b - a
  let f : Fin 8 → V := fun i => match i with
    | 0 => a | 1 => x | 2 => p | 3 => q | 4 => r | 5 => z | 6 => c | 7 => b
  have hinj : Function.Injective f := by
    have hcomp : f = g ∘ (fun i : Fin 8 => match i with
      | 0 => 0 | 1 => 3 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 5 | 6 => 2 | 7 => 1) := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
    exact h10.comp (by decide)
  exact cycle8_of_oct f hinj hax hxp hpq hqr hzr.symm hcz.symm hbc.symm hab.symm

private lemma cubic_c4free_tri_has_C8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle : Fintype.card V ≤ 10)
    (hdeg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hca_ne : c ≠ a := G.ne_of_adj hca
  -- Third neighbors x of a, y of b, z of c
  have hx_ex : ∃ x, G.Adj a x ∧ x ≠ b ∧ x ≠ c := by
    have hcard : (((G.neighborFinset a).erase b).erase c).card = 1 := by
      have hb : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hab
      have hc : c ∈ (G.neighborFinset a).erase b :=
        mem_erase.mpr ⟨hbc_ne.symm, (G.mem_neighborFinset _ _).mpr hca.symm⟩
      rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
        G.card_neighborFinset_eq_degree, hdeg a]
    rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
    have hmem : x ∈ ((G.neighborFinset a).erase b).erase c := by rw [hx]; simp
    exact ⟨x, (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hmem).2).2,
      (mem_erase.mp (mem_erase.mp hmem).2).1, (mem_erase.mp hmem).1⟩
  have hy_ex : ∃ y, G.Adj b y ∧ y ≠ a ∧ y ≠ c := by
    have hcard : (((G.neighborFinset b).erase a).erase c).card = 1 := by
      have ha : a ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr hab.symm
      have hc : c ∈ (G.neighborFinset b).erase a :=
        mem_erase.mpr ⟨hca_ne, (G.mem_neighborFinset _ _).mpr hbc⟩
      rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem ha,
        G.card_neighborFinset_eq_degree, hdeg b]
    rcases Finset.card_eq_one.mp hcard with ⟨y, hy⟩
    have hmem : y ∈ ((G.neighborFinset b).erase a).erase c := by rw [hy]; simp
    exact ⟨y, (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hmem).2).2,
      (mem_erase.mp (mem_erase.mp hmem).2).1, (mem_erase.mp hmem).1⟩
  have hz_ex : ∃ z, G.Adj c z ∧ z ≠ a ∧ z ≠ b := by
    have hcard : (((G.neighborFinset c).erase a).erase b).card = 1 := by
      have ha : a ∈ G.neighborFinset c := (G.mem_neighborFinset _ _).mpr hca
      have hb : b ∈ (G.neighborFinset c).erase a :=
        mem_erase.mpr ⟨hab_ne.symm, (G.mem_neighborFinset _ _).mpr hbc.symm⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        G.card_neighborFinset_eq_degree, hdeg c]
    rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
    have hmem : z ∈ ((G.neighborFinset c).erase a).erase b := by rw [hz]; simp
    exact ⟨z, (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hmem).2).2,
      (mem_erase.mp (mem_erase.mp hmem).2).1, (mem_erase.mp hmem).1⟩
  rcases hx_ex with ⟨x, hax, hxb, hxc⟩
  rcases hy_ex with ⟨y, hby, hya, hyc⟩
  rcases hz_ex with ⟨z, hcz, hza, hzb⟩
  have hxa : x ≠ a := (G.ne_of_adj hax).symm
  have hyb : y ≠ b := (G.ne_of_adj hby).symm
  have hzc : z ≠ c := (G.ne_of_adj hcz).symm
  have hxy : x ≠ y := fun h => by
    subst h; rcases hno4 a x b c hax hby.symm hbc hca with h1 | h2
    · exact hab_ne h1
    · exact hxc h2
  have hxz : x ≠ z := fun h => by
    subst h; rcases hno4 a x c b hax hcz.symm hbc.symm hab.symm with h1 | h2
    · exact hca_ne h1.symm
    · exact hxb h2
  have hyz : y ≠ z := fun h => by
    subst h; rcases hno4 b y c a hby hcz.symm hca hab with h1 | h2
    · exact hbc_ne h1
    · exact hya h2
  -- Independent set {x, y, z}
  have hnxy : ¬ G.Adj x y := fun h => by
    rcases hno4 a x y b hax h hby.symm hab.symm with h1 | h2
    · exact hya h1.symm
    · exact hxb h2
  have hnxz : ¬ G.Adj x z := fun h => by
    rcases hno4 a x z c hax h hcz.symm hca with h1 | h2
    · exact hza h1.symm
    · exact hxc h2
  have hnyz : ¬ G.Adj y z := fun h => by
    rcases hno4 b y z c hby h hcz.symm hbc.symm with h1 | h2
    · exact hzb h1.symm
    · exact hyc h2
  -- Neighbors of a, b, c are exactly {b,c,x}, {a,c,y}, {a,b,z}
  have hnb_a : G.neighborFinset a = {b, c, x} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab
      · exact (G.mem_neighborFinset _ _).mpr hca.symm
      · exact (G.mem_neighborFinset _ _).mpr hax
    · rw [G.card_neighborFinset_eq_degree, hdeg a,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxc.symm]
      · simp [hbc_ne, hxb.symm]
  have hnb_b : G.neighborFinset b = {a, c, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hab.symm
      · exact (G.mem_neighborFinset _ _).mpr hbc
      · exact (G.mem_neighborFinset _ _).mpr hby
    · rw [G.card_neighborFinset_eq_degree, hdeg b,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyc.symm]
      · simp [hca_ne.symm, hya.symm]
  have hnb_c : G.neighborFinset c = {a, b, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hca
      · exact (G.mem_neighborFinset _ _).mpr hbc.symm
      · exact (G.mem_neighborFinset _ _).mpr hcz
    · rw [G.card_neighborFinset_eq_degree, hdeg c,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzb.symm]
      · simp [hab_ne, hza.symm]
  -- Define Core = {a, b, c, x, y, z} and R = univ  Core
  set Core : Finset V := {a, b, c, x, y, z}
  have hCore_card : Core.card = 6 := by
    simp only [Core]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
    · simp [hxc.symm, hyc.symm, hzc.symm]
    · simp [hbc_ne, hxb.symm, hyb.symm, hzb.symm]
    · simp [hab_ne, hca_ne.symm, hxa.symm, hya.symm, hza.symm]
  set R : Finset V := univ \ Core
  have hR_le4 : R.card ≤ 4 := by
    have h1 : R.card + Core.card = Fintype.card V :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Core)
    omega
  set Nx : Finset V := (G.neighborFinset x).erase a
  set Ny : Finset V := (G.neighborFinset y).erase b
  set Nz : Finset V := (G.neighborFinset z).erase c
  have hNx_card : Nx.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hax.symm),
      G.card_neighborFinset_eq_degree, hdeg x]
  have hNy_card : Ny.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hby.symm),
      G.card_neighborFinset_eq_degree, hdeg y]
  have hNz_card : Nz.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hcz.symm),
      G.card_neighborFinset_eq_degree, hdeg z]
  have hNx_sub : Nx ⊆ R := by
    intro u hu
    have hua : u ≠ a := (mem_erase.mp hu).1
    have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (mem_erase.mp hu).2
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [Core, mem_insert, mem_singleton, not_or]
    refine ⟨hua, ?_, ?_, (G.ne_of_adj hxu).symm, ?_, ?_⟩
    · intro h; rw [h] at hxu; have : x ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr hxu.symm
      rw [hnb_b] at this; simp [hxa, hxc, hxy] at this
    · intro h; rw [h] at hxu; have : x ∈ G.neighborFinset c := (G.mem_neighborFinset _ _).mpr hxu.symm
      rw [hnb_c] at this; simp [hxa, hxb, hxz] at this
    · intro h; rw [h] at hxu; exact hnxy hxu
    · intro h; rw [h] at hxu; exact hnxz hxu
  have hNy_sub : Ny ⊆ R := by
    intro u hu
    have hub : u ≠ b := (mem_erase.mp hu).1
    have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp (mem_erase.mp hu).2
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [Core, mem_insert, mem_singleton, not_or]
    refine ⟨?_, hub, ?_, ?_, (G.ne_of_adj hyu).symm, ?_⟩
    · intro h; rw [h] at hyu; have : y ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hyu.symm
      rw [hnb_a] at this; simp [hyb, hyc, hxy.symm] at this
    · intro h; rw [h] at hyu; have : y ∈ G.neighborFinset c := (G.mem_neighborFinset _ _).mpr hyu.symm
      rw [hnb_c] at this; simp [hya, hyb, hyz] at this
    · intro h; rw [h] at hyu; exact hnxy hyu.symm
    · intro h; rw [h] at hyu; exact hnyz hyu
  have hNz_sub : Nz ⊆ R := by
    intro u hu
    have huc : u ≠ c := (mem_erase.mp hu).1
    have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp (mem_erase.mp hu).2
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [Core, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, huc, ?_, ?_, (G.ne_of_adj hzu).symm⟩
    · intro h; rw [h] at hzu; have : z ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hzu.symm
      rw [hnb_a] at this; simp [hzb, hzc, hxz.symm] at this
    · intro h; rw [h] at hzu; have : z ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr hzu.symm
      rw [hnb_b] at this; simp [hza, hzc, hyz.symm] at this
    · intro h; rw [h] at hzu; exact hnxz hzu.symm
    · intro h; rw [h] at hzu; exact hnyz hzu.symm
  -- Pairwise intersections ≤ 1
  have hxy_le1 : (Nx ∩ Ny).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    rcases hno4 x u y v
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).1).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).2).2).symm
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).2).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).1).2).symm with h | h
    · exact absurd h hxy
    · exact h
  have hxz_le1 : (Nx ∩ Nz).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    rcases hno4 x u z v
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).1).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).2).2).symm
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).2).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).1).2).symm with h | h
    · exact absurd h hxz
    · exact h
  have hyz_le1 : (Ny ∩ Nz).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    rcases hno4 y u z v
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).1).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hu).2).2).symm
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).2).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_inter.mp hv).1).2).symm with h | h
    · exact absurd h hyz
    · exact h
  -- Helper: R.card ≥ 3 since |Nx ∪ Ny| = 4 - |Nx ∩ Ny| ≥ 3
  have hR_ge3 : 3 ≤ R.card := by
    have h1 := Finset.card_union_add_card_inter Nx Ny
    have h2 : (Nx ∪ Ny).card ≤ R.card := Finset.card_le_card (Finset.union_subset hNx_sub hNy_sub)
    omega
  -- Helper: every vertex in R has no neighbors in {a, b, c}
  have hR_no_abc : ∀ u ∈ R, ¬ G.Adj u a ∧ ¬ G.Adj u b ∧ ¬ G.Adj u c := by
    intro u hu
    have huC : u ∉ Core := (mem_sdiff.mp hu).2
    simp only [Core, mem_insert, mem_singleton, not_or] at huC
    refine ⟨?_, ?_, ?_⟩
    · intro h; have : u ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr h.symm
      rw [hnb_a] at this; simp [huC] at this
    · intro h; have : u ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).mpr h.symm
      rw [hnb_b] at this; simp [huC] at this
    · intro h; have : u ∈ G.neighborFinset c := (G.mem_neighborFinset _ _).mpr h.symm
      rw [hnb_c] at this; simp [huC] at this
  -- Show R.card = 4 (rule out R.card = 3 via Even (Fintype.card V) from handshaking!)
  have hR_eq4 : R.card = 4 := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      simp [hdeg, Finset.sum_const, Finset.card_univ, mul_comm]
    have hcard_eq : R.card + Core.card = Fintype.card V :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Core)
    omega
  -- Now R.card = 4! First rule out (Nx ∪ Ny ∪ Nz).card < 4 (vertex s ∈ R not in Nx ∪ Ny ∪ Nz)
  have hU_eq : Nx ∪ Ny ∪ Nz = R := by
    by_contra hne
    have hsub : Nx ∪ Ny ∪ Nz ⊆ R := Finset.union_subset (Finset.union_subset hNx_sub hNy_sub) hNz_sub
    have hlt : (Nx ∪ Ny ∪ Nz).card < R.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨s, hsR, hsU⟩
    have hs_no_xyz : ¬ G.Adj s x ∧ ¬ G.Adj s y ∧ ¬ G.Adj s z := by
      have hsC : s ∉ Core := (mem_sdiff.mp hsR).2
      simp only [Core, mem_insert, mem_singleton, not_or] at hsC
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact hsU (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hsC.1, (G.mem_neighborFinset _ _).mpr h.symm⟩)))
      · intro h; exact hsU (mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hsC.2.1, (G.mem_neighborFinset _ _).mpr h.symm⟩)))
      · intro h; exact hsU (mem_union_right _ (mem_erase.mpr ⟨hsC.2.2.1, (G.mem_neighborFinset _ _).mpr h.symm⟩))
    have hs_sub : G.neighborFinset s ⊆ R.erase s := by
      intro v hv
      have hsv : G.Adj s v := (G.mem_neighborFinset s v).mp hv
      refine mem_erase.mpr ⟨(G.ne_of_adj hsv).symm, ?_⟩
      by_contra hvR
      have hvC : v ∈ Core := by by_contra h; exact hvR (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      simp only [Core, mem_insert, mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hR_no_abc s hsR).1 hsv
      · exact (hR_no_abc s hsR).2.1 hsv
      · exact (hR_no_abc s hsR).2.2 hsv
      · exact hs_no_xyz.1 hsv
      · exact hs_no_xyz.2.1 hsv
      · exact hs_no_xyz.2.2 hsv
    have hs_eq : G.neighborFinset s = R.erase s := by
      refine Finset.eq_of_subset_of_card_le hs_sub ?_
      rw [G.card_neighborFinset_eq_degree, hdeg s, Finset.card_erase_of_mem hsR, hR_eq4]
    rcases Finset.card_eq_two.mp hNx_card with ⟨p, q, hpq, hNxeq⟩
    have hpR : p ∈ R.erase s := mem_erase.mpr ⟨fun h => hsU (h ▸ mem_union_left _ (mem_union_left _ (by rw [hNxeq]; simp))), hNx_sub (by rw [hNxeq]; simp)⟩
    have hqR : q ∈ R.erase s := mem_erase.mpr ⟨fun h => hsU (h ▸ mem_union_left _ (mem_union_left _ (by rw [hNxeq]; simp))), hNx_sub (by rw [hNxeq]; simp)⟩
    have hsp : G.Adj s p := (G.mem_neighborFinset s p).mp (hs_eq ▸ hpR)
    have hsq : G.Adj s q := (G.mem_neighborFinset s q).mp (hs_eq ▸ hqR)
    have hxp : G.Adj x p := (G.mem_neighborFinset x p).mp (mem_erase.mp (by rw [hNxeq]; simp : p ∈ Nx)).2
    have hxq : G.Adj x q := (G.mem_neighborFinset x q).mp (mem_erase.mp (by rw [hNxeq]; simp : q ∈ Nx)).2
    have hsx : s ≠ x := fun h => (mem_sdiff.mp hsR).2 (by simp [Core, h])
    rcases hno4 s p x q hsp hxp.symm hxq hsq.symm with h | h
    · exact hsx h
    · exact hpq h
  -- Helper to construct h10 and hAll from 4 distinct vertices in R
  have hC_inj := inj6 hab_ne hca_ne.symm hxa.symm hya.symm hza.symm
    hbc_ne hxb.symm hyb.symm hzb.symm hxc.symm hyc.symm hzc.symm hxy hxz hyz
  have mk_R : ∀ (v6 v7 v8 v9 : V),
      v6 ∈ R → v7 ∈ R → v8 ∈ R → v9 ∈ R →
      v6 ≠ v7 → v6 ≠ v8 → v6 ≠ v9 → v7 ≠ v8 → v7 ≠ v9 → v8 ≠ v9 →
      Function.Injective (fun i : Fin 10 => match i with
        | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
        | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9) ∧
      (∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = x ∨ v = y ∨ v = z ∨
        v = v6 ∨ v = v7 ∨ v = v8 ∨ v = v9) := by
    intro v6 v7 v8 v9 h6 h7 h8 h9 h67 h68 h69 h78 h79 h89
    have hinj := inj10_of_disj hC_inj (inj4 h67 h68 h69 h78 h79 h89)
      (fun u hu => (mem_sdiff.mp hu).2) h6 h7 h8 h9
    have hReq4 : R = {v6, v7, v8, v9} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      · rw [hR_eq4, Finset.card_insert_of_notMem, card_three_of_ne h78 h79 h89]
        intro h; simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h
        · exact h67 h
        · exact h68 h
        · exact h69 h
    have hall : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = x ∨ v = y ∨ v = z ∨
        v = v6 ∨ v = v7 ∨ v = v8 ∨ v = v9 := by
      intro v
      by_cases hv : v ∈ Core
      · simp only [Core, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ _, hv⟩
        rw [hReq4] at hvR; simp only [mem_insert, mem_singleton] at hvR
        rcases hvR with rfl | rfl | rfl | rfl <;> simp
    exact ⟨hinj, hall⟩
  -- Split on whether one of the pairwise intersections is empty (path case) or all three are nonempty (star case)
  by_cases hxz0 : Nx ∩ Nz = ∅
  · -- Path case: R = Nx ∪ Nz, Ny hits Nx at q and Nz at r
    have hdisj : Disjoint Nx Nz := Finset.disjoint_iff_inter_eq_empty.mpr hxz0
    have hNxNz_eq : Nx ∪ Nz = R := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset hNx_sub hNz_sub) ?_
      rw [Finset.card_union_of_disjoint hdisj, hNx_card, hNz_card, hR_eq4]
    have hNy_inter : (Ny ∩ Nx).card + (Ny ∩ Nz).card = 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)),
        ← Finset.inter_union_distrib_left, hNxNz_eq, Finset.inter_eq_left.mpr hNy_sub, hNy_card]
    have h1 : (Nx ∩ Ny).card = 1 := by rw [Finset.inter_comm] at hNy_inter; omega
    have h2 : (Ny ∩ Nz).card = 1 := by rw [Finset.inter_comm] at hNy_inter; omega
    rcases Finset.card_eq_one.mp h1 with ⟨q, hq_eq⟩
    rcases Finset.card_eq_one.mp h2 with ⟨r, hr_eq⟩
    have hqNx : q ∈ Nx := (mem_inter.mp (by rw [hq_eq]; simp)).1
    have hqNy : q ∈ Ny := (mem_inter.mp (by rw [hq_eq]; simp)).2
    have hrNy : r ∈ Ny := (mem_inter.mp (by rw [hr_eq]; simp)).1
    have hrNz : r ∈ Nz := (mem_inter.mp (by rw [hr_eq]; simp)).2
    rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqNx, hNx_card] : (Nx.erase q).card = 1) with ⟨p, hp_eq⟩
    rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hrNz, hNz_card] : (Nz.erase r).card = 1) with ⟨s, hs_eq⟩
    have hp_mem : p ∈ Nx.erase q := by rw [hp_eq]; simp
    have hs_mem : s ∈ Nz.erase r := by rw [hs_eq]; simp
    have hpNx : p ∈ Nx := (mem_erase.mp hp_mem).2
    have hsNz : s ∈ Nz := (mem_erase.mp hs_mem).2
    have hpq : p ≠ q := (mem_erase.mp hp_mem).1
    have hsr : s ≠ r := (mem_erase.mp hs_mem).1
    have hpr : p ≠ r := fun h => Finset.disjoint_left.mp hdisj hpNx (h ▸ hrNz)
    have hps : p ≠ s := fun h => Finset.disjoint_left.mp hdisj hpNx (h ▸ hsNz)
    have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hdisj hqNx (h ▸ hrNz)
    have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisj hqNx (h ▸ hsNz)
    rcases mk_R p q r s (hNx_sub hpNx) (hNx_sub hqNx) (hNz_sub hrNz) (hNz_sub hsNz)
      hpq hpr hps hqr hqs hsr.symm with ⟨h10, hall⟩
    exact tri_path_case hdeg hno4 h10 hall hab hbc hca hax hby hcz
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hpNx).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNx).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNy).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNy).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNz).2)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hsNz).2)
  · by_cases hxy0 : Nx ∩ Ny = ∅
    · -- Symmetric path case: swap y and z (and b and c)
      have hdisj : Disjoint Nx Ny := Finset.disjoint_iff_inter_eq_empty.mpr hxy0
      have hNxNy_eq : Nx ∪ Ny = R := by
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset hNx_sub hNy_sub) ?_
        rw [Finset.card_union_of_disjoint hdisj, hNx_card, hNy_card, hR_eq4]
      have hNz_inter : (Nz ∩ Nx).card + (Nz ∩ Ny).card = 2 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)),
          ← Finset.inter_union_distrib_left, hNxNy_eq, Finset.inter_eq_left.mpr hNz_sub, hNz_card]
      rw [Finset.inter_comm Nz Nx, Finset.inter_comm Nz Ny] at hNz_inter
      have h1 : (Nx ∩ Nz).card = 1 := by omega
      have h2 : (Ny ∩ Nz).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨q, hq_eq⟩
      rcases Finset.card_eq_one.mp h2 with ⟨r, hr_eq⟩
      have hqNx : q ∈ Nx := (mem_inter.mp (by rw [hq_eq]; simp)).1
      have hqNz : q ∈ Nz := (mem_inter.mp (by rw [hq_eq]; simp)).2
      have hrNy : r ∈ Ny := (mem_inter.mp (by rw [hr_eq]; simp)).1
      have hrNz : r ∈ Nz := (mem_inter.mp (by rw [hr_eq]; simp)).2
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqNx, hNx_card] : (Nx.erase q).card = 1) with ⟨p, hp_eq⟩
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hrNy, hNy_card] : (Ny.erase r).card = 1) with ⟨s, hs_eq⟩
      have hp_mem : p ∈ Nx.erase q := by rw [hp_eq]; simp
      have hs_mem : s ∈ Ny.erase r := by rw [hs_eq]; simp
      have hpNx : p ∈ Nx := (mem_erase.mp hp_mem).2
      have hsNy : s ∈ Ny := (mem_erase.mp hs_mem).2
      have hpq : p ≠ q := (mem_erase.mp hp_mem).1
      have hsr : s ≠ r := (mem_erase.mp hs_mem).1
      have hpr : p ≠ r := fun h => Finset.disjoint_left.mp hdisj hpNx (h ▸ hrNy)
      have hps : p ≠ s := fun h => Finset.disjoint_left.mp hdisj hpNx (h ▸ hsNy)
      have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hdisj hqNx (h ▸ hrNy)
      have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisj hqNx (h ▸ hsNy)
      rcases mk_R p q r s (hNx_sub hpNx) (hNx_sub hqNx) (hNy_sub hrNy) (hNy_sub hsNy)
        hpq hpr hps hqr hqs hsr.symm with ⟨h10, hall⟩
      let swap10 : Fin 10 → Fin 10
        | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4
        | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9
      have h10' : Function.Injective (fun i : Fin 10 => match i with
          | 0 => a | 1 => c | 2 => b | 3 => x | 4 => z | 5 => y
          | 6 => p | 7 => q | 8 => r | 9 => s) := by
        have hc : (fun i : Fin 10 => match i with
            | 0 => a | 1 => c | 2 => b | 3 => x | 4 => z | 5 => y
            | 6 => p | 7 => q | 8 => r | 9 => s) =
          (fun i : Fin 10 => match i with
            | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
            | 6 => p | 7 => q | 8 => r | 9 => s) ∘ swap10 := by
          funext i; fin_cases i <;> rfl
        rw [hc]; exact h10.comp (by decide)
      have hall' : ∀ v : V, v = a ∨ v = c ∨ v = b ∨ v = x ∨ v = z ∨ v = y ∨
          v = p ∨ v = q ∨ v = r ∨ v = s := fun v => by
        rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact tri_path_case hdeg hno4 h10' hall' hca.symm hbc.symm hab.symm hax hcz hby
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hpNx).2)
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNx).2)
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNz).2)
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNz).2)
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNy).2)
        ((G.mem_neighborFinset _ _).mp (mem_erase.mp hsNy).2)
    · by_cases hyz0 : Ny ∩ Nz = ∅
      · -- Symmetric path case: swap x and y (and a and b)
        have hdisj : Disjoint Ny Nz := Finset.disjoint_iff_inter_eq_empty.mpr hyz0
        have hNyNz_eq : Ny ∪ Nz = R := by
          refine Finset.eq_of_subset_of_card_le (Finset.union_subset hNy_sub hNz_sub) ?_
          rw [Finset.card_union_of_disjoint hdisj, hNy_card, hNz_card, hR_eq4]
        have hNx_inter : (Nx ∩ Ny).card + (Nx ∩ Nz).card = 2 := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)),
            ← Finset.inter_union_distrib_left, hNyNz_eq, Finset.inter_eq_left.mpr hNx_sub, hNx_card]
        have h1 : (Nx ∩ Ny).card = 1 := by omega
        have h2 : (Nx ∩ Nz).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨q, hq_eq⟩
        rcases Finset.card_eq_one.mp h2 with ⟨r, hr_eq⟩
        have hqNx : q ∈ Nx := (mem_inter.mp (by rw [hq_eq]; simp)).1
        have hqNy : q ∈ Ny := (mem_inter.mp (by rw [hq_eq]; simp)).2
        have hrNx : r ∈ Nx := (mem_inter.mp (by rw [hr_eq]; simp)).1
        have hrNz : r ∈ Nz := (mem_inter.mp (by rw [hr_eq]; simp)).2
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqNy, hNy_card] : (Ny.erase q).card = 1) with ⟨p, hp_eq⟩
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hrNz, hNz_card] : (Nz.erase r).card = 1) with ⟨s, hs_eq⟩
        have hp_mem : p ∈ Ny.erase q := by rw [hp_eq]; simp
        have hs_mem : s ∈ Nz.erase r := by rw [hs_eq]; simp
        have hpNy : p ∈ Ny := (mem_erase.mp hp_mem).2
        have hsNz : s ∈ Nz := (mem_erase.mp hs_mem).2
        have hpq : p ≠ q := (mem_erase.mp hp_mem).1
        have hsr : s ≠ r := (mem_erase.mp hs_mem).1
        have hpr : p ≠ r := fun h => Finset.disjoint_left.mp hdisj hpNy (h ▸ hrNz)
        have hps : p ≠ s := fun h => Finset.disjoint_left.mp hdisj hpNy (h ▸ hsNz)
        have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hdisj hqNy (h ▸ hrNz)
        have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisj hqNy (h ▸ hsNz)
        rcases mk_R p q r s (hNy_sub hpNy) (hNy_sub hqNy) (hNz_sub hrNz) (hNz_sub hsNz)
          hpq hpr hps hqr hqs hsr.symm with ⟨h10, hall⟩
        let swap10 : Fin 10 → Fin 10
          | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
          | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9
        have h10' : Function.Injective (fun i : Fin 10 => match i with
            | 0 => b | 1 => a | 2 => c | 3 => y | 4 => x | 5 => z
            | 6 => p | 7 => q | 8 => r | 9 => s) := by
          have hc : (fun i : Fin 10 => match i with
              | 0 => b | 1 => a | 2 => c | 3 => y | 4 => x | 5 => z
              | 6 => p | 7 => q | 8 => r | 9 => s) =
            (fun i : Fin 10 => match i with
              | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => z
              | 6 => p | 7 => q | 8 => r | 9 => s) ∘ swap10 := by
            funext i; fin_cases i <;> rfl
          rw [hc]; exact h10.comp (by decide)
        have hall' : ∀ v : V, v = b ∨ v = a ∨ v = c ∨ v = y ∨ v = x ∨ v = z ∨
            v = p ∨ v = q ∨ v = r ∨ v = s := fun v => by
          rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact tri_path_case hdeg hno4 h10' hall' hab.symm hca.symm hbc.symm hby hax hcz
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hpNy).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNy).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNx).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNx).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNz).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hsNz).2)
      · -- All three pairwise intersections have card = 1! Must be a star at w!
        have hxy1 : (Nx ∩ Ny).card = 1 := by
          have hpos : 0 < (Nx ∩ Ny).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hxy0)
          omega
        have hxz1 : (Nx ∩ Nz).card = 1 := by
          have hpos : 0 < (Nx ∩ Nz).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hxz0)
          omega
        have hyz1 : (Ny ∩ Nz).card = 1 := by
          have hpos : 0 < (Ny ∩ Nz).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hyz0)
          omega
        rcases Finset.card_eq_one.mp hxy1 with ⟨w, hw_eq⟩
        have hwNx : w ∈ Nx := (mem_inter.mp (by rw [hw_eq]; simp)).1
        have hwNy : w ∈ Ny := (mem_inter.mp (by rw [hw_eq]; simp)).2
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hwNx, hNx_card] : (Nx.erase w).card = 1) with ⟨p, hp_eq⟩
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hwNy, hNy_card] : (Ny.erase w).card = 1) with ⟨q, hq_eq⟩
        have hp_mem : p ∈ Nx.erase w := by rw [hp_eq]; simp
        have hq_mem : q ∈ Ny.erase w := by rw [hq_eq]; simp
        have hpNx : p ∈ Nx := (mem_erase.mp hp_mem).2
        have hqNy : q ∈ Ny := (mem_erase.mp hq_mem).2
        have hpw : p ≠ w := (mem_erase.mp hp_mem).1
        have hqw : q ≠ w := (mem_erase.mp hq_mem).1
        have hpq : p ≠ q := fun h => by
          have : p ∈ Nx ∩ Ny := mem_inter.mpr ⟨hpNx, h ▸ hqNy⟩
          rw [hw_eq, mem_singleton] at this; exact hpw this
        have hNx_pair : Nx = {w, p} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          · rw [hNx_card, Finset.card_pair hpw.symm]
        have hNy_pair : Ny = {w, q} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          · rw [hNy_card, Finset.card_pair hqw.symm]
        -- Must have w ∈ Nz (otherwise Nz = {p, q} and Nx ∪ Ny ∪ Nz = {w, p, q} has card 3 < 4!)
        have hwNz : w ∈ Nz := by
          by_contra hwnz
          rcases Finset.card_eq_one.mp hxz1 with ⟨u1, hu1⟩
          have hu1Nx : u1 ∈ Nx := (mem_inter.mp (by rw [hu1]; simp)).1
          have hu1Nz : u1 ∈ Nz := (mem_inter.mp (by rw [hu1]; simp)).2
          rw [hNx_pair, mem_insert, mem_singleton] at hu1Nx
          have hpNz : p ∈ Nz := by
            rcases hu1Nx with rfl | rfl
            · exact absurd hu1Nz hwnz
            · exact hu1Nz
          rcases Finset.card_eq_one.mp hyz1 with ⟨u2, hu2⟩
          have hu2Ny : u2 ∈ Ny := (mem_inter.mp (by rw [hu2]; simp)).1
          have hu2Nz : u2 ∈ Nz := (mem_inter.mp (by rw [hu2]; simp)).2
          rw [hNy_pair, mem_insert, mem_singleton] at hu2Ny
          have hqNz : q ∈ Nz := by
            rcases hu2Ny with rfl | rfl
            · exact absurd hu2Nz hwnz
            · exact hu2Nz
          have hNz_pair : Nz = {p, q} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
            · rw [hNz_card, Finset.card_pair hpq]
          have hU3 : (Nx ∪ Ny ∪ Nz).card ≤ 3 := by
            have hsub3 : Nx ∪ Ny ∪ Nz ⊆ {w, p, q} := by
              rw [hNx_pair, hNy_pair, hNz_pair]
              intro u hu; simp only [mem_union, mem_insert, mem_singleton] at hu ⊢
              rcases hu with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp
            exact le_trans (Finset.card_le_card hsub3) Finset.card_le_three
          rw [hU_eq, hR_eq4] at hU3; omega
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hwNz, hNz_card] : (Nz.erase w).card = 1) with ⟨r, hr_eq⟩
        have hr_mem : r ∈ Nz.erase w := by rw [hr_eq]; simp
        have hrNz : r ∈ Nz := (mem_erase.mp hr_mem).2
        have hrw : r ≠ w := (mem_erase.mp hr_mem).1
        have hpr : p ≠ r := fun h => by
          have : p ∈ Nx ∩ Nz := mem_inter.mpr ⟨hpNx, h ▸ hrNz⟩
          have hw_in : w ∈ Nx ∩ Nz := mem_inter.mpr ⟨hwNx, hwNz⟩
          have := Finset.card_le_one.mp hxz_le1 p this w hw_in
          exact hpw this
        have hqr : q ≠ r := fun h => by
          have : q ∈ Ny ∩ Nz := mem_inter.mpr ⟨hqNy, h ▸ hrNz⟩
          have hw_in : w ∈ Ny ∩ Nz := mem_inter.mpr ⟨hwNy, hwNz⟩
          have := Finset.card_le_one.mp hyz_le1 q this w hw_in
          exact hqw this
        rcases mk_R w p q r (hNx_sub hwNx) (hNx_sub hpNx) (hNy_sub hqNy) (hNz_sub hrNz)
          hpw.symm hqw.symm hrw.symm hpq hpr hqr with ⟨h10, hall⟩
        exact tri_star_case hdeg h10 hall hab hbc hca hax hby hcz
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hwNx).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hpNx).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hwNy).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hqNy).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hwNz).2)
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp hrNz).2)


private lemma petersen_c8_oriented {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {v a b c a1 a2 b1 b2 c1 c2 : V}
    (h10 : Function.Injective (fun i : Fin 10 => match i with
      | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
      | 6 => b1 | 7 => b2 | 8 => c1 | 9 => c2))
    (hAll : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = a1 ∨ u = a2 ∨
      u = b1 ∨ u = b2 ∨ u = c1 ∨ u = c2)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (haa1 : G.Adj a a1) (haa2 : G.Adj a a2)
    (hbb1 : G.Adj b b1) (hbb2 : G.Adj b b2)
    (_hcc1 : G.Adj c c1) (_hcc2 : G.Adj c c2)
    (ha1b1 : G.Adj a1 b1) (ha1c1 : G.Adj a1 c1) :
    ∃ (k : ℕ) (w : V) (walk : G.Walk w w), 2 ≤ k ∧ walk.IsCycle ∧ walk.length = 2 ^ k := by
  let g : Fin 10 → V := fun i => match i with
    | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
    | 6 => b1 | 7 => b2 | 8 => c1 | 9 => c2
  have hne : ∀ i j : Fin 10, i ≠ j → g i ≠ g j := fun i j hij h => hij (h10 h)
  -- Neighbors of a2 lie in {a, b2, c2}
  have ha2_sub : G.neighborFinset a2 ⊆ {a, b2, c2} := by
    intro u hu
    have h2u : G.Adj a2 u := (G.mem_neighborFinset a2 u).mp hu
    rcases hAll u with h | h | h | h | h | h | h | h | h | h <;> rw [h] at h2u ⊢
    · exact absurd haa2 (hno3 a2 v a h2u hva)
    · simp
    · rcases hno4 a a2 b v haa2 h2u hvb.symm hva with h1 | h2
      · exact absurd h1 (hne 1 2 (by decide))
      · exact absurd h2 (hne 5 0 (by decide))
    · rcases hno4 a a2 c v haa2 h2u hvc.symm hva with h1 | h2
      · exact absurd h1 (hne 1 3 (by decide))
      · exact absurd h2 (hne 5 0 (by decide))
    · exact absurd haa2 (hno3 a2 a1 a h2u haa1.symm)
    · exact absurd h2u (G.loopless.irrefl _)
    · rcases hno4 a a2 b1 a1 haa2 h2u ha1b1.symm haa1.symm with h1 | h2
      · exact absurd h1 (hne 1 6 (by decide))
      · exact absurd h2 (hne 5 4 (by decide))
    · simp
    · rcases hno4 a a2 c1 a1 haa2 h2u ha1c1.symm haa1.symm with h1 | h2
      · exact absurd h1 (hne 1 8 (by decide))
      · exact absurd h2 (hne 5 4 (by decide))
    · simp
  have ha2_eq : G.neighborFinset a2 = {a, b2, c2} := by
    refine Finset.eq_of_subset_of_card_le ha2_sub ?_
    rw [G.card_neighborFinset_eq_degree, hdeg a2]
    exact Finset.card_le_three
  have ha2b2 : G.Adj a2 b2 := (G.mem_neighborFinset a2 b2).mp (by rw [ha2_eq]; simp)
  have ha2c2 : G.Adj a2 c2 := (G.mem_neighborFinset a2 c2).mp (by rw [ha2_eq]; simp)
  -- Neighbors of b1 lie in {b, a1, c2}
  have hb1_sub : G.neighborFinset b1 ⊆ {b, a1, c2} := by
    intro u hu
    have h1u : G.Adj b1 u := (G.mem_neighborFinset b1 u).mp hu
    rcases hAll u with h | h | h | h | h | h | h | h | h | h <;> rw [h] at h1u ⊢
    · exact absurd hbb1 (hno3 b1 v b h1u hvb)
    · rcases hno4 b b1 a v hbb1 h1u hva.symm hvb with h1 | h2
      · exact absurd h1 (hne 2 1 (by decide))
      · exact absurd h2 (hne 6 0 (by decide))
    · simp
    · rcases hno4 b b1 c v hbb1 h1u hvc.symm hvb with h1 | h2
      · exact absurd h1 (hne 2 3 (by decide))
      · exact absurd h2 (hne 6 0 (by decide))
    · simp
    · rcases hno4 a a2 b1 a1 haa2 h1u.symm ha1b1.symm haa1.symm with h1 | h2
      · exact absurd h1 (hne 1 6 (by decide))
      · exact absurd h2 (hne 5 4 (by decide))
    · exact absurd h1u (G.loopless.irrefl _)
    · exact absurd hbb1 (hno3 b1 b2 b h1u hbb2.symm)
    · exact absurd ha1b1 (hno3 b1 c1 a1 h1u ha1c1.symm)
    · simp
  have hb1_eq : G.neighborFinset b1 = {b, a1, c2} := by
    refine Finset.eq_of_subset_of_card_le hb1_sub ?_
    rw [G.card_neighborFinset_eq_degree, hdeg b1]
    exact Finset.card_le_three
  have hb1c2 : G.Adj b1 c2 := (G.mem_neighborFinset b1 c2).mp (by rw [hb1_eq]; simp)
  -- Explicit C8: v - a - a1 - b1 - c2 - a2 - b2 - b - v
  let f : Fin 8 → V := fun i => match i with
    | 0 => v | 1 => a | 2 => a1 | 3 => b1 | 4 => c2 | 5 => a2 | 6 => b2 | 7 => b
  have hinj : Function.Injective f := by
    have hc : f = g ∘ (fun i : Fin 8 => match i with
      | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 9 | 5 => 5 | 6 => 7 | 7 => 2) := by
      funext i; fin_cases i <;> rfl
    rw [hc]; exact h10.comp (by decide)
  exact cycle8_of_oct f hinj hva haa1 ha1b1 hb1c2 ha2c2.symm ha2b2 hbb2.symm hvb.symm

private lemma cubic_c4free_trifree_has_C8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle : Fintype.card V ≤ 10)
    (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v = 3)
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  obtain ⟨v⟩ := hconn.nonempty
  have hv3 : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg v]
  rcases Finset.card_eq_three.mp hv3 with ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hNv⟩
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (by rw [hNv]; simp)
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (by rw [hNv]; simp)
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp (by rw [hNv]; simp)
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hvb
  have hvc_ne : v ≠ c := G.ne_of_adj hvc
  have ha2c : ((G.neighborFinset a).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hva.symm),
      G.card_neighborFinset_eq_degree, hdeg a]
  have hb2c : ((G.neighborFinset b).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvb.symm),
      G.card_neighborFinset_eq_degree, hdeg b]
  have hc2c : ((G.neighborFinset c).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvc.symm),
      G.card_neighborFinset_eq_degree, hdeg c]
  rcases Finset.card_eq_two.mp ha2c with ⟨a1, a2, ha12, hNa⟩
  rcases Finset.card_eq_two.mp hb2c with ⟨b1, b2, hb12, hNb⟩
  rcases Finset.card_eq_two.mp hc2c with ⟨c1, c2, hc12, hNc⟩
  have get_adj : ∀ {x y : V} {s : Finset V}, ((G.neighborFinset x).erase v) = s → y ∈ s →
      G.Adj x y ∧ y ≠ v := by
    intro x y s hs hy
    rw [← hs] at hy
    exact ⟨(G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
  obtain ⟨haa1, ha1v⟩ := get_adj hNa (by simp : a1 ∈ ({a1, a2} : Finset V))
  obtain ⟨haa2, ha2v⟩ := get_adj hNa (by simp : a2 ∈ ({a1, a2} : Finset V))
  obtain ⟨hbb1, hb1v⟩ := get_adj hNb (by simp : b1 ∈ ({b1, b2} : Finset V))
  obtain ⟨hbb2, hb2v⟩ := get_adj hNb (by simp : b2 ∈ ({b1, b2} : Finset V))
  obtain ⟨hcc1, hc1v⟩ := get_adj hNc (by simp : c1 ∈ ({c1, c2} : Finset V))
  obtain ⟨hcc2, hc2v⟩ := get_adj hNc (by simp : c2 ∈ ({c1, c2} : Finset V))
  have hdisj_ab : ∀ x y, G.Adj a x → x ≠ v → G.Adj b y → y ≠ v → x ≠ y := by
    intro x y hax hxv hby _ hxy; subst hxy
    rcases hno4 a x b v hax hby.symm hvb.symm hva with h | h
    · exact hab_ne h
    · exact hxv h
  have hdisj_ac : ∀ x y, G.Adj a x → x ≠ v → G.Adj c y → y ≠ v → x ≠ y := by
    intro x y hax hxv hcy _ hxy; subst hxy
    rcases hno4 a x c v hax hcy.symm hvc.symm hva with h | h
    · exact hac_ne h
    · exact hxv h
  have hdisj_bc : ∀ x y, G.Adj b x → x ≠ v → G.Adj c y → y ≠ v → x ≠ y := by
    intro x y hbx hxv hcy _ hxy; subst hxy
    rcases hno4 b x c v hbx hcy.symm hvc.symm hvb with h | h
    · exact hbc_ne h
    · exact hxv h
  have hno_edge_abc : ∀ {x y : V}, G.Adj v x → G.Adj v y → ¬ G.Adj x y :=
    fun hx hy hxy => hno3 v _ _ hx hxy hy.symm
  have hCore6 : Function.Injective (fun i : Fin 6 => match i with
      | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2) :=
    inj6 hva_ne hvb_ne hvc_ne ha1v.symm ha2v.symm
      hab_ne hac_ne (G.ne_of_adj haa1) (G.ne_of_adj haa2)
      hbc_ne (fun h => hno_edge_abc hvb hva (h ▸ haa1.symm)) (fun h => hno_edge_abc hvb hva (h ▸ haa2.symm))
      (fun h => hno_edge_abc hvc hva (h ▸ haa1.symm)) (fun h => hno_edge_abc hvc hva (h ▸ haa2.symm)) ha12
  have hRest4 : Function.Injective (fun i : Fin 4 => match i with
      | 0 => b1 | 1 => b2 | 2 => c1 | 3 => c2) :=
    inj4 hb12 (hdisj_bc b1 c1 hbb1 hb1v hcc1 hc1v) (hdisj_bc b1 c2 hbb1 hb1v hcc2 hc2v)
      (hdisj_bc b2 c1 hbb2 hb2v hcc1 hc1v) (hdisj_bc b2 c2 hbb2 hb2v hcc2 hc2v) hc12
  set R4 : Finset V := {b1, b2, c1, c2}
  have hdisj_CR : ∀ u ∈ R4, u ∉ ({v, a, b, c, a1, a2} : Finset V) := by
    intro u hu hC
    simp only [R4, mem_insert, mem_singleton] at hu
    simp only [mem_insert, mem_singleton] at hC
    rcases hu with hu | hu | hu | hu <;> rw [hu] at hC <;> rcases hC with h | h | h | h | h | h
    · exact hb1v h
    · exact hno_edge_abc hva hvb (h ▸ hbb1.symm)
    · exact (G.ne_of_adj hbb1).symm h
    · exact hno_edge_abc hvc hvb (h ▸ hbb1.symm)
    · exact hdisj_ab a1 b1 haa1 ha1v hbb1 hb1v h.symm
    · exact hdisj_ab a2 b1 haa2 ha2v hbb1 hb1v h.symm
    · exact hb2v h
    · exact hno_edge_abc hva hvb (h ▸ hbb2.symm)
    · exact (G.ne_of_adj hbb2).symm h
    · exact hno_edge_abc hvc hvb (h ▸ hbb2.symm)
    · exact hdisj_ab a1 b2 haa1 ha1v hbb2 hb2v h.symm
    · exact hdisj_ab a2 b2 haa2 ha2v hbb2 hb2v h.symm
    · exact hc1v h
    · exact hno_edge_abc hva hvc (h ▸ hcc1.symm)
    · exact hno_edge_abc hvb hvc (h ▸ hcc1.symm)
    · exact (G.ne_of_adj hcc1).symm h
    · exact hdisj_ac a1 c1 haa1 ha1v hcc1 hc1v h.symm
    · exact hdisj_ac a2 c1 haa2 ha2v hcc1 hc1v h.symm
    · exact hc2v h
    · exact hno_edge_abc hva hvc (h ▸ hcc2.symm)
    · exact hno_edge_abc hvb hvc (h ▸ hcc2.symm)
    · exact (G.ne_of_adj hcc2).symm h
    · exact hdisj_ac a1 c2 haa1 ha1v hcc2 hc2v h.symm
    · exact hdisj_ac a2 c2 haa2 ha2v hcc2 hc2v h.symm
  have h10 := inj10_of_disj hCore6 hRest4 hdisj_CR
    (by simp [R4]) (by simp [R4]) (by simp [R4]) (by simp [R4])
  let g : Fin 10 → V := fun i => match i with
    | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
    | 6 => b1 | 7 => b2 | 8 => c1 | 9 => c2
  have hAll : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = a1 ∨ u = a2 ∨
      u = b1 ∨ u = b2 ∨ u = c1 ∨ u = c2 := by
    have himg : (univ.image g).card = 10 := by
      rw [Finset.card_image_of_injective _ h10, Finset.card_univ, Fintype.card_fin]
    have heq : univ.image g = univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [himg, Finset.card_univ]; exact hle)
    intro u
    have hu : u ∈ univ.image g := by rw [heq]; exact mem_univ u
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    fin_cases i <;> simp [g]
  -- Neighbors of a1 lie in {a, b1, b2, c1, c2}
  have ha1_sub : G.neighborFinset a1 ⊆ {a, b1, b2, c1, c2} := by
    intro u hu
    have h1u : G.Adj a1 u := (G.mem_neighborFinset a1 u).mp hu
    rcases hAll u with h | h | h | h | h | h | h | h | h | h <;> rw [h] at h1u ⊢
    · exact absurd haa1 (hno3 a1 v a h1u hva)
    · simp
    · rcases hno4 a a1 b v haa1 h1u hvb.symm hva with h1 | h2
      · exact absurd h1 hab_ne
      · exact absurd h2 ha1v
    · rcases hno4 a a1 c v haa1 h1u hvc.symm hva with h1 | h2
      · exact absurd h1 hac_ne
      · exact absurd h2 ha1v
    · exact absurd h1u (G.loopless.irrefl _)
    · exact absurd haa1 (hno3 a1 a2 a h1u haa2.symm)
    · simp
    · simp
    · simp
    · simp
  have hnot_b12 : ¬ (G.Adj a1 b1 ∧ G.Adj a1 b2) := fun ⟨h1, h2⟩ => by
    rcases hno4 a1 b1 b b2 h1 hbb1.symm hbb2 h2.symm with h | h
    · exact hno_edge_abc hvb hva (h ▸ haa1.symm)
    · exact hb12 h
  have hnot_c12 : ¬ (G.Adj a1 c1 ∧ G.Adj a1 c2) := fun ⟨h1, h2⟩ => by
    rcases hno4 a1 c1 c c2 h1 hcc1.symm hcc2 h2.symm with h | h
    · exact hno_edge_abc hvc hva (h ▸ haa1.symm)
    · exact hc12 h
  have ha1_b : G.Adj a1 b1 ∨ G.Adj a1 b2 := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborFinset a1 ⊆ {a, c1, c2} := by
      intro u hu
      have hm := ha1_sub hu; simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ (G.mem_neighborFinset a1 u).mp hu) hnone.1
      · exact absurd (h ▸ (G.mem_neighborFinset a1 u).mp hu) hnone.2
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have heq : G.neighborFinset a1 = {a, c1, c2} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg a1]; exact Finset.card_le_three)
    exact hnot_c12 ⟨(G.mem_neighborFinset _ _).mp (by rw [heq]; simp),
      (G.mem_neighborFinset _ _).mp (by rw [heq]; simp)⟩
  have ha1_c : G.Adj a1 c1 ∨ G.Adj a1 c2 := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborFinset a1 ⊆ {a, b1, b2} := by
      intro u hu
      have hm := ha1_sub hu; simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (h ▸ (G.mem_neighborFinset a1 u).mp hu) hnone.1
      · exact absurd (h ▸ (G.mem_neighborFinset a1 u).mp hu) hnone.2
    have heq : G.neighborFinset a1 = {a, b1, b2} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg a1]; exact Finset.card_le_three)
    exact hnot_b12 ⟨(G.mem_neighborFinset _ _).mp (by rw [heq]; simp),
      (G.mem_neighborFinset _ _).mp (by rw [heq]; simp)⟩
  rcases ha1_b with hb | hb <;> rcases ha1_c with hc | hc
  · exact petersen_c8_oriented hdeg hno3 hno4 h10 hAll hva hvb hvc haa1 haa2 hbb1 hbb2 hcc1 hcc2 hb hc
  · let sw : Fin 10 → Fin 10
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 6 | 7 => 7 | 8 => 9 | 9 => 8
    have h10' : Function.Injective (fun i : Fin 10 => match i with
        | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
        | 6 => b1 | 7 => b2 | 8 => c2 | 9 => c1) := by
      have hcomp : (fun i : Fin 10 => match i with
          | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
          | 6 => b1 | 7 => b2 | 8 => c2 | 9 => c1) = g ∘ sw := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]; exact h10.comp (by decide)
    have hAll' : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = a1 ∨ u = a2 ∨
        u = b1 ∨ u = b2 ∨ u = c2 ∨ u = c1 := fun u => by
      rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact petersen_c8_oriented hdeg hno3 hno4 h10' hAll' hva hvb hvc haa1 haa2 hbb1 hbb2 hcc2 hcc1 hb hc
  · let sw : Fin 10 → Fin 10
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 6 | 8 => 8 | 9 => 9
    have h10' : Function.Injective (fun i : Fin 10 => match i with
        | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
        | 6 => b2 | 7 => b1 | 8 => c1 | 9 => c2) := by
      have hcomp : (fun i : Fin 10 => match i with
          | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
          | 6 => b2 | 7 => b1 | 8 => c1 | 9 => c2) = g ∘ sw := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]; exact h10.comp (by decide)
    have hAll' : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = a1 ∨ u = a2 ∨
        u = b2 ∨ u = b1 ∨ u = c1 ∨ u = c2 := fun u => by
      rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact petersen_c8_oriented hdeg hno3 hno4 h10' hAll' hva hvb hvc haa1 haa2 hbb2 hbb1 hcc1 hcc2 hb hc
  · let sw : Fin 10 → Fin 10
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8
    have h10' : Function.Injective (fun i : Fin 10 => match i with
        | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
        | 6 => b2 | 7 => b1 | 8 => c2 | 9 => c1) := by
      have hcomp : (fun i : Fin 10 => match i with
          | 0 => v | 1 => a | 2 => b | 3 => c | 4 => a1 | 5 => a2
          | 6 => b2 | 7 => b1 | 8 => c2 | 9 => c1) = g ∘ sw := by
        funext i; fin_cases i <;> rfl
      rw [hcomp]; exact h10.comp (by decide)
    have hAll' : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = a1 ∨ u = a2 ∨
        u = b2 ∨ u = b1 ∨ u = c2 ∨ u = c1 := fun u => by
      rcases hAll u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact petersen_c8_oriented hdeg hno3 hno4 h10' hAll' hva hvb hvc haa1 haa2 hbb2 hbb1 hcc2 hcc1 hb hc


private lemma cycle4_of_quad {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  refine ⟨2, a, w, le_rfl, ?_, rfl⟩
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : d ≠ a := G.ne_of_adj hda
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [w, Walk.edges, h1, h1.symm, h2, h3, h4, h4.symm, hac, hac.symm, hbd]
  · simp [w]
  · simp [w, h1.symm, h2, h3, h4, hac.symm, hbd]

private lemma c4free_four_min_deg_two_false {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hno4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {r0 r1 r2 r3 : W}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hdeg : ∀ x ∈ ({r0, r1, r2, r3} : Finset W),
      2 ≤ (({r0, r1, r2, r3} : Finset W).filter (H.Adj x)).card) :
    False := by
  have htwo : ∀ (u x y z : W), u ≠ x → u ≠ y → u ≠ z → x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (({u, x, y, z} : Finset W).filter (H.Adj u)).card →
      (H.Adj u x ∧ H.Adj u y) ∨ (H.Adj u x ∧ H.Adj u z) ∨ (H.Adj u y ∧ H.Adj u z) := by
    intro u x y z hux huy huz hxy hxz hyz hc
    by_contra hnone; push Not at hnone
    have hsub : (({u, x, y, z} : Finset W).filter (H.Adj u)) ⊆ ({x, y, z} : Finset W) := by
      intro w hw
      have hm := (mem_filter.mp hw).1
      have ha := (mem_filter.mp hw).2
      simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | h | h | h
      · exact absurd ha (H.loopless.irrefl _)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    by_cases hax : H.Adj u x
    · have hnay : ¬ H.Adj u y := hnone.1 hax
      have hnaz : ¬ H.Adj u z := hnone.2.1 hax
      have hsub1 : (({u, x, y, z} : Finset W).filter (H.Adj u)) ⊆ {x} := by
        intro w hw
        have hm := hsub hw; have ha := (mem_filter.mp hw).2
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd ha hnay
        · exact absurd ha hnaz
      have := Finset.card_le_card hsub1; simp at this; omega
    · by_cases hay : H.Adj u y
      · have hnaz : ¬ H.Adj u z := hnone.2.2 hay
        have hsub1 : (({u, x, y, z} : Finset W).filter (H.Adj u)) ⊆ {y} := by
          intro w hw
          have hm := hsub hw; have ha := (mem_filter.mp hw).2
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd ha hax
          · rfl
          · exact absurd ha hnaz
        have := Finset.card_le_card hsub1; simp at this; omega
      · have hsub1 : (({u, x, y, z} : Finset W).filter (H.Adj u)) ⊆ {z} := by
          intro w hw
          have hm := hsub hw; have ha := (mem_filter.mp hw).2
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd ha hax
          · exact absurd ha hay
          · rfl
        have := Finset.card_le_card hsub1; simp at this; omega
  have hstep : ∀ (u x y z : W), u ≠ x → u ≠ y → u ≠ z → x ≠ y → x ≠ z → y ≠ z →
      H.Adj u x → H.Adj u y →
      2 ≤ (({u, x, y, z} : Finset W).filter (H.Adj x)).card →
      2 ≤ (({u, x, y, z} : Finset W).filter (H.Adj y)).card →
      2 ≤ (({u, x, y, z} : Finset W).filter (H.Adj z)).card → False := by
    intro u x y z hux huy huz hxy hxz hyz h1 h2 hdx hdy hdz
    have hsetz : ({u, x, y, z} : Finset W) = {z, u, x, y} := by ext t; simp [or_comm, or_left_comm]
    rw [hsetz] at hdz
    rcases htwo z u x y huz.symm hxz.symm hyz.symm hux huy hxy hdz with
      ⟨hzu, hzx⟩ | ⟨hzu, hzy⟩ | ⟨hzx, hzy⟩
    · have hsety : ({u, x, y, z} : Finset W) = {y, u, x, z} := by ext t; simp [or_left_comm]
      rw [hsety] at hdy
      rcases htwo y u x z huy.symm hxy.symm hyz hux huz hxz hdy with
        ⟨_, hyx⟩ | ⟨_, hyz'⟩ | ⟨hyx, _⟩
      · rcases hno4 u z x y hzu.symm hzx hyx.symm h2.symm with h | h
        · exact hux h
        · exact hyz.symm h
      · rcases hno4 u x z y h1 hzx.symm hyz'.symm h2.symm with h | h
        · exact huz h
        · exact hxy h
      · rcases hno4 u z x y hzu.symm hzx hyx.symm h2.symm with h | h
        · exact hux h
        · exact hyz.symm h
    · have hsetx : ({u, x, y, z} : Finset W) = {x, u, y, z} := by ext t; simp [or_left_comm]
      rw [hsetx] at hdx
      rcases htwo x u y z hux.symm hxy hxz huy huz hyz hdx with
        ⟨_, hxy'⟩ | ⟨_, hxz'⟩ | ⟨hxy', _⟩
      · rcases hno4 u z y x hzu.symm hzy hxy'.symm h1.symm with h | h
        · exact huy h
        · exact hxz.symm h
      · rcases hno4 u y z x h2 hzy.symm hxz'.symm h1.symm with h | h
        · exact huz h
        · exact hxy.symm h
      · rcases hno4 u z y x hzu.symm hzy hxy'.symm h1.symm with h | h
        · exact huy h
        · exact hxz.symm h
    · rcases hno4 u x z y h1 hzx.symm hzy h2.symm with h | h
      · exact huz h
      · exact hxy h
  have hd0 := hdeg r0 (by simp)
  have hd1 := hdeg r1 (by simp)
  have hd2 := hdeg r2 (by simp)
  have hd3 := hdeg r3 (by simp)
  rcases htwo r0 r1 r2 r3 h01 h02 h03 h12 h13 h23 hd0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hstep r0 r1 r2 r3 h01 h02 h03 h12 h13 h23 h1 h2 hd1 hd2 hd3
  · have hswap : ({r0, r1, r2, r3} : Finset W) = {r0, r1, r3, r2} := by ext t; simp [or_comm]
    rw [hswap] at hd1 hd2 hd3
    exact hstep r0 r1 r3 r2 h01 h03 h02 h13 h12 h23.symm h1 h2 hd1 hd3 hd2
  · have hswap : ({r0, r1, r2, r3} : Finset W) = {r0, r2, r3, r1} := by ext t; simp [or_comm, or_left_comm]
    rw [hswap] at hd1 hd2 hd3
    exact hstep r0 r2 r3 r1 h02 h03 h01 h23 h12.symm h13.symm h1 h2 hd2 hd3 hd1

private lemma c8_from_two_triangles_path2 {W : Type*} {H : SimpleGraph W}
    {v a1 a2 b1 b2 p q x : W}
    (hinj : Function.Injective (fun i : Fin 8 => match i with
      | 0 => p | 1 => x | 2 => q | 3 => b1 | 4 => b2 | 5 => v | 6 => a2 | 7 => a1))
    (hpx : H.Adj p x) (hxq : H.Adj x q) (hqb1 : H.Adj q b1) (hb12 : H.Adj b1 b2)
    (hb2v : H.Adj b2 v) (hva2 : H.Adj v a2) (ha21 : H.Adj a2 a1) (ha1p : H.Adj a1 p) :
    ∃ (k : ℕ) (u : W) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  cycle8_of_oct _ hinj hpx hxq hqb1 hb12 hb2v hva2 ha21 ha1p

private lemma c4free_deg_ge4_has_C8 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hle : Fintype.card W ≤ 10)
    (hdeg : ∀ u, 3 ≤ H.degree u)
    (hno4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v : W} (hv : 4 ≤ H.degree v) :
    ∃ (k : ℕ) (u : W) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  set N1 : Finset W := H.neighborFinset v
  have hN1_card : 4 ≤ N1.card := by rwa [H.card_neighborFinset_eq_degree]
  set Nv : Finset W := insert v N1
  have hv_not_N1 : v ∉ N1 := by simp [N1]
  have hNv_card : Nv.card = N1.card + 1 := Finset.card_insert_of_notMem hv_not_N1
  set R : Finset W := univ \ Nv
  have hR_add : R.card + Nv.card = Fintype.card W := by
    have := Finset.card_sdiff_add_card_inter (univ : Finset W) Nv
    simpa [R] using this
  have hN1_inter_le1 : ∀ u ∈ N1, (H.neighborFinset u ∩ N1).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    have huv : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hu1 : H.Adj u w1 := (H.mem_neighborFinset u w1).mp (mem_inter.mp hw1).1
    have hv1 : H.Adj v w1 := (H.mem_neighborFinset v w1).mp (mem_inter.mp hw1).2
    have hu2 : H.Adj u w2 := (H.mem_neighborFinset u w2).mp (mem_inter.mp hw2).1
    have hv2 : H.Adj v w2 := (H.mem_neighborFinset v w2).mp (mem_inter.mp hw2).2
    rcases hno4 v w1 u w2 hv1 hu1.symm hu2 hv2.symm with h | h
    · exact absurd h (H.ne_of_adj huv)
    · exact h
  set P : W → Finset W := fun u => H.neighborFinset u ∩ R
  have hP_disj : Set.PairwiseDisjoint (N1 : Set W) P := by
    intro u1 hu1 u2 hu2 hne
    show Disjoint (P u1) (P u2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hvu1 : H.Adj v u1 := (H.mem_neighborFinset v u1).mp hu1
    have hvu2 : H.Adj v u2 := (H.mem_neighborFinset v u2).mp hu2
    have hu1x : H.Adj u1 x := (H.mem_neighborFinset u1 x).mp (mem_inter.mp hx1).1
    have hu2x : H.Adj u2 x := (H.mem_neighborFinset u2 x).mp (mem_inter.mp hx2).1
    have hxR : x ∈ R := (mem_inter.mp hx1).2
    have hxv : v ≠ x := fun h => by
      have : x ∈ Nv := h ▸ mem_insert_self v N1
      exact (mem_sdiff.mp hxR).2 this
    rcases hno4 v u1 x u2 hvu1 hu1x hu2x.symm hvu2.symm with h | h
    · exact hxv h
    · exact hne h
  set N1_tri : Finset W := N1.filter (fun u => ∃ w ∈ N1, H.Adj u w)
  set N1_iso : Finset W := N1.filter (fun u => ¬ ∃ w ∈ N1, H.Adj u w)
  have hP_card_ge1 : ∀ u ∈ N1, 1 ≤ (P u).card := by
    intro u hu
    have huv : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hsub : H.neighborFinset u ⊆ insert v ((H.neighborFinset u ∩ N1) ∪ P u) := by
      intro w hw
      by_cases hwv : w = v
      · exact mem_insert.mpr (Or.inl hwv)
      · by_cases hwN1 : w ∈ N1
        · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_inter.mpr ⟨hw, hwN1⟩)))
        · exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_inter.mpr ⟨hw,
            mem_sdiff.mpr ⟨mem_univ w, by simp [Nv, hwv, hwN1]⟩⟩)))
    have h1 := Finset.card_le_card hsub
    have h2 : (insert v ((H.neighborFinset u ∩ N1) ∪ P u)).card ≤
        1 + (H.neighborFinset u ∩ N1).card + (P u).card := by
      calc (insert v ((H.neighborFinset u ∩ N1) ∪ P u)).card
          ≤ ((H.neighborFinset u ∩ N1) ∪ P u).card + 1 := Finset.card_insert_le _ _
        _ ≤ (H.neighborFinset u ∩ N1).card + (P u).card + 1 := by
            have := Finset.card_union_le (H.neighborFinset u ∩ N1) (P u); omega
        _ = 1 + (H.neighborFinset u ∩ N1).card + (P u).card := by omega
    have h3 : 3 ≤ (H.neighborFinset u).card := by rw [H.card_neighborFinset_eq_degree]; exact hdeg u
    have h4 := hN1_inter_le1 u hu
    omega
  have hP_card_iso : ∀ u ∈ N1_iso, 2 ≤ (P u).card := by
    intro u hu
    have huN1 : u ∈ N1 := (mem_filter.mp hu).1
    have hno : ∀ w ∈ N1, ¬ H.Adj u w := by simpa using (mem_filter.mp hu).2
    have hsub : H.neighborFinset u ⊆ insert v (P u) := by
      intro w hw
      by_cases hwv : w = v
      · exact mem_insert.mpr (Or.inl hwv)
      · by_cases hwN1 : w ∈ N1
        · exact absurd ((H.mem_neighborFinset u w).mp hw) (hno w hwN1)
        · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hw,
            mem_sdiff.mpr ⟨mem_univ w, by simp [Nv, hwv, hwN1]⟩⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v (P u)
    have h3 : 3 ≤ (H.neighborFinset u).card := by rw [H.card_neighborFinset_eq_degree]; exact hdeg u
    omega
  have hsum_le_R : ∑ u ∈ N1, (P u).card ≤ R.card := by
    rw [← Finset.card_biUnion hP_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun u _ => Finset.inter_subset_right))
  have hunion : N1 = N1_tri ∪ N1_iso := by
    ext x
    rw [mem_union]
    constructor
    · intro hx
      by_cases hp : ∃ w ∈ N1, H.Adj x w
      · exact Or.inl (mem_filter.mpr ⟨hx, hp⟩)
      · exact Or.inr (mem_filter.mpr ⟨hx, hp⟩)
    · rintro (h | h)
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hsplit : N1_tri.card + N1_iso.card = N1.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)), ← hunion]
  have hsum_ge : N1_tri.card + 2 * N1_iso.card ≤ ∑ u ∈ N1, (P u).card := by
    have hdisj : Disjoint N1_tri N1_iso := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    conv_rhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    have h1 : N1_tri.card ≤ ∑ u ∈ N1_tri, (P u).card := by
      calc N1_tri.card = ∑ _u ∈ N1_tri, 1 := by simp
        _ ≤ ∑ u ∈ N1_tri, (P u).card := Finset.sum_le_sum (fun u hu => hP_card_ge1 u (mem_filter.mp hu).1)
    have h2 : 2 * N1_iso.card ≤ ∑ u ∈ N1_iso, (P u).card := by
      calc 2 * N1_iso.card = ∑ _u ∈ N1_iso, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ N1_iso, (P u).card := Finset.sum_le_sum (fun u hu => hP_card_iso u hu)
    omega
  have hN1_eq4 : N1.card = 4 := by omega
  have htri_ge3 : 3 ≤ N1_tri.card := by omega
  -- Extract two disjoint triangles (v, a1, a2) and (v, b1, b2)
  have htri_ne : N1_tri.Nonempty := Finset.card_pos.mp (by omega)
  rcases htri_ne with ⟨a1, ha1_tri⟩
  have ha1_N1 : a1 ∈ N1 := (mem_filter.mp ha1_tri).1
  rcases (mem_filter.mp ha1_tri).2 with ⟨a2, ha2_N1, ha12⟩
  have ha12_ne : a1 ≠ a2 := H.ne_of_adj ha12
  have hrem_tri : ((N1_tri.erase a1).erase a2).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.card_erase_le (s := N1_tri) (a := a1)
    have h2 : (N1_tri.erase a1).card = N1_tri.card - 1 := Finset.card_erase_of_mem ha1_tri
    have h3 : ((N1_tri.erase a1).erase a2).card ≥ (N1_tri.erase a1).card - 1 := by
      by_cases h : a2 ∈ N1_tri.erase a1
      · rw [Finset.card_erase_of_mem h]
      · rw [Finset.erase_eq_of_notMem h]; omega
    omega
  rcases hrem_tri with ⟨b1, hb1_er⟩
  have hb1_ne_a2 : b1 ≠ a2 := (mem_erase.mp hb1_er).1
  have hb1_ne_a1 : b1 ≠ a1 := (mem_erase.mp (mem_erase.mp hb1_er).2).1
  have hb1_tri : b1 ∈ N1_tri := (mem_erase.mp (mem_erase.mp hb1_er).2).2
  have hb1_N1 : b1 ∈ N1 := (mem_filter.mp hb1_tri).1
  rcases (mem_filter.mp hb1_tri).2 with ⟨b2, hb2_N1, hb12⟩
  have hb12_ne : b1 ≠ b2 := H.ne_of_adj hb12
  have hb2_ne_a1 : b2 ≠ a1 := by
    intro h
    have hle1 := hN1_inter_le1 a1 ha1_N1
    rw [Finset.card_le_one] at hle1
    have ha1b1 : H.Adj a1 b1 := h ▸ hb12.symm
    have := hle1 a2 (mem_inter.mpr ⟨(H.mem_neighborFinset a1 a2).mpr ha12, ha2_N1⟩)
      b1 (mem_inter.mpr ⟨(H.mem_neighborFinset a1 b1).mpr ha1b1, hb1_N1⟩)
    exact hb1_ne_a2 this.symm
  have hb2_ne_a2 : b2 ≠ a2 := by
    intro h
    have hle1 := hN1_inter_le1 a2 ha2_N1
    rw [Finset.card_le_one] at hle1
    have ha2b1 : H.Adj a2 b1 := h ▸ hb12.symm
    have := hle1 a1 (mem_inter.mpr ⟨(H.mem_neighborFinset a2 a1).mpr ha12.symm, ha1_N1⟩)
      b1 (mem_inter.mpr ⟨(H.mem_neighborFinset a2 b1).mpr ha2b1, hb1_N1⟩)
    exact hb1_ne_a1 this.symm
  -- Pick private neighbors p1, p2, q1, q2 in R
  rcases Finset.card_pos.mp (by have := hP_card_ge1 a1 ha1_N1; omega : 0 < (P a1).card) with ⟨p1, hp1⟩
  rcases Finset.card_pos.mp (by have := hP_card_ge1 a2 ha2_N1; omega : 0 < (P a2).card) with ⟨p2, hp2⟩
  rcases Finset.card_pos.mp (by have := hP_card_ge1 b1 hb1_N1; omega : 0 < (P b1).card) with ⟨q1, hq1⟩
  rcases Finset.card_pos.mp (by have := hP_card_ge1 b2 hb2_N1; omega : 0 < (P b2).card) with ⟨q2, hq2⟩
  have hp1R : p1 ∈ R := (mem_inter.mp hp1).2
  have hp2R : p2 ∈ R := (mem_inter.mp hp2).2
  have hq1R : q1 ∈ R := (mem_inter.mp hq1).2
  have hq2R : q2 ∈ R := (mem_inter.mp hq2).2
  have ha1p1 : H.Adj a1 p1 := (H.mem_neighborFinset a1 p1).mp (mem_inter.mp hp1).1
  have ha2p2 : H.Adj a2 p2 := (H.mem_neighborFinset a2 p2).mp (mem_inter.mp hp2).1
  have hb1q1 : H.Adj b1 q1 := (H.mem_neighborFinset b1 q1).mp (mem_inter.mp hq1).1
  have hb2q2 : H.Adj b2 q2 := (H.mem_neighborFinset b2 q2).mp (mem_inter.mp hq2).1
  have hdisj_ne : ∀ {u1 u2 x1 x2 : W}, u1 ∈ N1 → u2 ∈ N1 → u1 ≠ u2 → x1 ∈ P u1 → x2 ∈ P u2 → x1 ≠ x2 := by
    intro u1 u2 x1 x2 hu1 hu2 hne hx1 hx2 heq
    subst heq
    exact Finset.disjoint_left.mp (hP_disj hu1 hu2 hne) hx1 hx2
  have hp12 : p1 ≠ p2 := hdisj_ne ha1_N1 ha2_N1 ha12_ne hp1 hp2
  have hp1q1 : p1 ≠ q1 := hdisj_ne ha1_N1 hb1_N1 hb1_ne_a1.symm hp1 hq1
  have hp1q2 : p1 ≠ q2 := hdisj_ne ha1_N1 hb2_N1 hb2_ne_a1.symm hp1 hq2
  have hp2q1 : p2 ≠ q1 := hdisj_ne ha2_N1 hb1_N1 hb1_ne_a2.symm hp2 hq1
  have hp2q2 : p2 ≠ q2 := hdisj_ne ha2_N1 hb2_N1 hb2_ne_a2.symm hp2 hq2
  have hq12 : q1 ≠ q2 := hdisj_ne hb1_N1 hb2_N1 hb12_ne hq1 hq2
  -- Every vertex x ∈ R has degree ≥ 2 inside R
  have hR_deg2 : ∀ x ∈ R, 2 ≤ (R.filter (H.Adj x)).card := by
    intro x hxR
    have hx_not_Nv : x ∉ Nv := (mem_sdiff.mp hxR).2
    have hxv : ¬ H.Adj x v := fun h => hx_not_Nv (mem_insert_of_mem ((H.mem_neighborFinset v x).mpr h.symm))
    have hle1 : (H.neighborFinset x ∩ N1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u1 hu1 u2 hu2
      have hxu1 : H.Adj x u1 := (H.mem_neighborFinset x u1).mp (mem_inter.mp hu1).1
      have hvu1 : H.Adj v u1 := (H.mem_neighborFinset v u1).mp (mem_inter.mp hu1).2
      have hxu2 : H.Adj x u2 := (H.mem_neighborFinset x u2).mp (mem_inter.mp hu2).1
      have hvu2 : H.Adj v u2 := (H.mem_neighborFinset v u2).mp (mem_inter.mp hu2).2
      have hxv_ne : x ≠ v := fun h => hx_not_Nv (h ▸ mem_insert_self v N1)
      rcases hno4 x u1 v u2 hxu1 hvu1.symm hvu2 hxu2.symm with h | h
      · exact absurd h hxv_ne
      · exact h
    have hsub : H.neighborFinset x ⊆ (H.neighborFinset x ∩ N1) ∪ R.filter (H.Adj x) := by
      intro y hy
      have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
      by_cases hyv : y = v
      · exact absurd (hyv ▸ hxy) hxv
      · by_cases hyN1 : y ∈ N1
        · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyN1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, by simp [Nv, hyv, hyN1]⟩, hxy⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (H.neighborFinset x ∩ N1) (R.filter (H.Adj x))
    have h3 : 3 ≤ (H.neighborFinset x).card := by rw [H.card_neighborFinset_eq_degree]; exact hdeg x
    omega
  -- Size of R is 4 or 5
  have h4sub : ({p1, p2, q1, q2} : Finset W) ⊆ R := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4card : ({p1, p2, q1, q2} : Finset W).card = 4 := by
    simp [hp12, hp1q1, hp1q2, hp2q1, hp2q2, hq12]
  have hR_ge4 : 4 ≤ R.card := h4card ▸ Finset.card_le_card h4sub
  have hR_le5 : R.card ≤ 5 := by omega
  by_cases hR4 : R.card = 4
  · exfalso
    have hReq : R = {p1, p2, q1, q2} := (Finset.eq_of_subset_of_card_le h4sub (by omega)).symm
    rw [hReq] at hR_deg2
    exact c4free_four_min_deg_two_false hno4 hp12 hp1q1 hp1q2 hp2q1 hp2q2 hq12 hR_deg2
  · have hR5 : R.card = 5 := by omega
    have hsdiff_pos : 0 < (R \ {p1, p2, q1, q2}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h4sub, hR5, h4card]; omega
    rcases Finset.card_pos.mp hsdiff_pos with ⟨w, hw_sd⟩
    have hwR : w ∈ R := (mem_sdiff.mp hw_sd).1
    have hw_not4 : w ∉ ({p1, p2, q1, q2} : Finset W) := (mem_sdiff.mp hw_sd).2
    have hwp1 : w ≠ p1 := fun h => hw_not4 (by simp [h])
    have hwp2 : w ≠ p2 := fun h => hw_not4 (by simp [h])
    have hwq1 : w ≠ q1 := fun h => hw_not4 (by simp [h])
    have hwq2 : w ≠ q2 := fun h => hw_not4 (by simp [h])
    have hReq : R = {p1, p2, q1, q2, w} := by
      have hsub5 : ({p1, p2, q1, q2, w} : Finset W) ⊆ R := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hc5 : ({p1, p2, q1, q2, w} : Finset W).card = 5 := by
        simp [hp12, hp1q1, hp1q2, hp2q1, hp2q2, hq12, hwp1.symm, hwp2.symm, hwq1.symm, hwq2.symm]
      exact (Finset.eq_of_subset_of_card_le hsub5 (by omega)).symm
    -- Helper to build C8 from any length-2 path p - x - q in R
    have hva1 : H.Adj v a1 := (H.mem_neighborFinset v a1).mp ha1_N1
    have hva2 : H.Adj v a2 := (H.mem_neighborFinset v a2).mp ha2_N1
    have hvb1 : H.Adj v b1 := (H.mem_neighborFinset v b1).mp hb1_N1
    have hvb2 : H.Adj v b2 := (H.mem_neighborFinset v b2).mp hb2_N1
    have hNv_disj_R : ∀ y ∈ R, y ≠ v ∧ y ≠ a1 ∧ y ≠ a2 ∧ y ≠ b1 ∧ y ≠ b2 := by
      intro y hy
      have hyn := (mem_sdiff.mp hy).2
      refine ⟨fun h => hyn (h ▸ mem_insert_self v N1),
        fun h => hyn (mem_insert_of_mem (h ▸ ha1_N1)),
        fun h => hyn (mem_insert_of_mem (h ▸ ha2_N1)),
        fun h => hyn (mem_insert_of_mem (h ▸ hb1_N1)),
        fun h => hyn (mem_insert_of_mem (h ▸ hb2_N1))⟩
    have hv_ne_a1 : v ≠ a1 := H.ne_of_adj hva1
    have hv_ne_a2 : v ≠ a2 := H.ne_of_adj hva2
    have hv_ne_b1 : v ≠ b1 := H.ne_of_adj hvb1
    have hv_ne_b2 : v ≠ b2 := H.ne_of_adj hvb2
    have mkC8 : ∀ (p q x : W), p ∈ R → q ∈ R → x ∈ R →
        p ≠ q → p ≠ x → q ≠ x → H.Adj p x → H.Adj x q →
        (p = p1 ∨ p = p2) → (q = q1 ∨ q = q2) →
        ∃ (k : ℕ) (u : W) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      intro p q x hpR' hqR' hxR' hpq hpx hqx h_px h_xq hp_or hq_or
      have hpD := hNv_disj_R p hpR'
      have hqD := hNv_disj_R q hqR'
      have hxD := hNv_disj_R x hxR'
      have mkInj : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 : W),
          (∀ y ∈ ({u0, u1, u2} : Finset W), y ≠ u3 ∧ y ≠ u4 ∧ y ≠ u5 ∧ y ≠ u6 ∧ y ≠ u7) →
          u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 →
          u3 ≠ u4 → u3 ≠ u5 → u3 ≠ u6 → u3 ≠ u7 →
          u4 ≠ u5 → u4 ≠ u6 → u4 ≠ u7 →
          u5 ≠ u6 → u5 ≠ u7 → u6 ≠ u7 →
          Function.Injective (fun i : Fin 8 => match i with
            | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | 5 => u5 | 6 => u6 | 7 => u7) := by
        intro u0 u1 u2 u3 u4 u5 u6 u7 hdisj h01 h02 h12 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
        have d0 := hdisj u0 (by simp)
        have d1 := hdisj u1 (by simp)
        have d2 := hdisj u2 (by simp)
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only at hij ⊢ <;>
          (first
            | rfl
            | exact absurd hij h01 | exact absurd hij.symm h01
            | exact absurd hij h02 | exact absurd hij.symm h02
            | exact absurd hij h12 | exact absurd hij.symm h12
            | exact absurd hij h34 | exact absurd hij.symm h34
            | exact absurd hij h35 | exact absurd hij.symm h35
            | exact absurd hij h36 | exact absurd hij.symm h36
            | exact absurd hij h37 | exact absurd hij.symm h37
            | exact absurd hij h45 | exact absurd hij.symm h45
            | exact absurd hij h46 | exact absurd hij.symm h46
            | exact absurd hij h47 | exact absurd hij.symm h47
            | exact absurd hij h56 | exact absurd hij.symm h56
            | exact absurd hij h57 | exact absurd hij.symm h57
            | exact absurd hij h67 | exact absurd hij.symm h67
            | exact absurd hij d0.1 | exact absurd hij.symm d0.1
            | exact absurd hij d0.2.1 | exact absurd hij.symm d0.2.1
            | exact absurd hij d0.2.2.1 | exact absurd hij.symm d0.2.2.1
            | exact absurd hij d0.2.2.2.1 | exact absurd hij.symm d0.2.2.2.1
            | exact absurd hij d0.2.2.2.2 | exact absurd hij.symm d0.2.2.2.2
            | exact absurd hij d1.1 | exact absurd hij.symm d1.1
            | exact absurd hij d1.2.1 | exact absurd hij.symm d1.2.1
            | exact absurd hij d1.2.2.1 | exact absurd hij.symm d1.2.2.1
            | exact absurd hij d1.2.2.2.1 | exact absurd hij.symm d1.2.2.2.1
            | exact absurd hij d1.2.2.2.2 | exact absurd hij.symm d1.2.2.2.2
            | exact absurd hij d2.1 | exact absurd hij.symm d2.1
            | exact absurd hij d2.2.1 | exact absurd hij.symm d2.2.1
            | exact absurd hij d2.2.2.1 | exact absurd hij.symm d2.2.2.1
            | exact absurd hij d2.2.2.2.1 | exact absurd hij.symm d2.2.2.2.1
            | exact absurd hij d2.2.2.2.2 | exact absurd hij.symm d2.2.2.2.2)
      have h3inR : ∀ y ∈ ({p, x, q} : Finset W), y ∈ R := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      rcases hp_or with hp_eq | hp_eq <;> rcases hq_or with hq_eq | hq_eq
      · exact c8_from_two_triangles_path2 (v := v) (a1 := a1) (a2 := a2) (b1 := b1) (b2 := b2)
          (p := p) (q := q) (x := x)
          (mkInj p x q b1 b2 v a2 a1
            (fun y hy => by have d := hNv_disj_R y (h3inR y hy); exact ⟨d.2.2.2.1, d.2.2.2.2, d.1, d.2.2.1, d.2.1⟩)
            hpx hpq hqx.symm hb12_ne hv_ne_b1.symm hb1_ne_a2 hb1_ne_a1
            hv_ne_b2.symm hb2_ne_a2 hb2_ne_a1 hv_ne_a2 hv_ne_a1 ha12_ne.symm)
          h_px h_xq (hq_eq ▸ hb1q1.symm) hb12 hvb2.symm hva2 ha12.symm (hp_eq ▸ ha1p1)
      · exact c8_from_two_triangles_path2 (v := v) (a1 := a1) (a2 := a2) (b1 := b2) (b2 := b1)
          (p := p) (q := q) (x := x)
          (mkInj p x q b2 b1 v a2 a1
            (fun y hy => by have d := hNv_disj_R y (h3inR y hy); exact ⟨d.2.2.2.2, d.2.2.2.1, d.1, d.2.2.1, d.2.1⟩)
            hpx hpq hqx.symm hb12_ne.symm hv_ne_b2.symm hb2_ne_a2 hb2_ne_a1
            hv_ne_b1.symm hb1_ne_a2 hb1_ne_a1 hv_ne_a2 hv_ne_a1 ha12_ne.symm)
          h_px h_xq (hq_eq ▸ hb2q2.symm) hb12.symm hvb1.symm hva2 ha12.symm (hp_eq ▸ ha1p1)
      · exact c8_from_two_triangles_path2 (v := v) (a1 := a2) (a2 := a1) (b1 := b1) (b2 := b2)
          (p := p) (q := q) (x := x)
          (mkInj p x q b1 b2 v a1 a2
            (fun y hy => by have d := hNv_disj_R y (h3inR y hy); exact ⟨d.2.2.2.1, d.2.2.2.2, d.1, d.2.1, d.2.2.1⟩)
            hpx hpq hqx.symm hb12_ne hv_ne_b1.symm hb1_ne_a1 hb1_ne_a2
            hv_ne_b2.symm hb2_ne_a1 hb2_ne_a2 hv_ne_a1 hv_ne_a2 ha12_ne)
          h_px h_xq (hq_eq ▸ hb1q1.symm) hb12 hvb2.symm hva1 ha12 (hp_eq ▸ ha2p2)
      · exact c8_from_two_triangles_path2 (v := v) (a1 := a2) (a2 := a1) (b1 := b2) (b2 := b1)
          (p := p) (q := q) (x := x)
          (mkInj p x q b2 b1 v a1 a2
            (fun y hy => by have d := hNv_disj_R y (h3inR y hy); exact ⟨d.2.2.2.2, d.2.2.2.1, d.1, d.2.1, d.2.2.1⟩)
            hpx hpq hqx.symm hb12_ne.symm hv_ne_b2.symm hb2_ne_a1 hb2_ne_a2
            hv_ne_b1.symm hb1_ne_a1 hb1_ne_a2 hv_ne_a1 hv_ne_a2 ha12_ne)
          h_px h_xq (hq_eq ▸ hb2q2.symm) hb12.symm hvb1.symm hva1 ha12 (hp_eq ▸ ha2p2)
    -- Check w's neighbors in {p1, p2, q1, q2}
    by_cases hwp : H.Adj w p1 ∨ H.Adj w p2
    · by_cases hwq : H.Adj w q1 ∨ H.Adj w q2
      · rcases hwp with h1 | h1 <;> rcases hwq with h2 | h2
        · exact mkC8 p1 q1 w hp1R hq1R hwR hp1q1 hwp1.symm hwq1.symm h1.symm h2 (Or.inl rfl) (Or.inl rfl)
        · exact mkC8 p1 q2 w hp1R hq2R hwR hp1q2 hwp1.symm hwq2.symm h1.symm h2 (Or.inl rfl) (Or.inr rfl)
        · exact mkC8 p2 q1 w hp2R hq1R hwR hp2q1 hwp2.symm hwq1.symm h1.symm h2 (Or.inr rfl) (Or.inl rfl)
        · exact mkC8 p2 q2 w hp2R hq2R hwR hp2q2 hwp2.symm hwq2.symm h1.symm h2 (Or.inr rfl) (Or.inr rfl)
      · push Not at hwq
        -- w has ≥ 2 neighbors in R, none in {q1, q2, w}, so w is adj to both p1 and p2
        have hsubw : R.filter (H.Adj w) ⊆ {p1, p2} := by
          intro y hy
          have hyR : y ∈ R := (mem_filter.mp hy).1
          have hwy : H.Adj w y := (mem_filter.mp hy).2
          rw [hReq] at hyR; simp only [mem_insert, mem_singleton] at hyR ⊢
          rcases hyR with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hwy hwq.1
          · exact absurd hwy hwq.2
          · exact absurd hwy (H.loopless.irrefl _)
        have hweq : R.filter (H.Adj w) = {p1, p2} :=
          Finset.eq_of_subset_of_card_le hsubw (by
            have := hR_deg2 w hwR
            have hc2 : ({p1, p2} : Finset W).card = 2 := by simp [hp12]
            omega)
        have hwp1_adj : H.Adj w p1 := (mem_filter.mp (by rw [hweq]; simp)).2
        have hwp2_adj : H.Adj w p2 := (mem_filter.mp (by rw [hweq]; simp)).2
        -- Now q1 has ≥ 2 neighbors in {p1, p2, q2}, cannot be adj to both p1 and p2
        have hq1_not_both : ¬ (H.Adj q1 p1 ∧ H.Adj q1 p2) := fun ⟨h1, h2⟩ => by
          rcases hno4 w p1 q1 p2 hwp1_adj h1.symm h2 hwp2_adj.symm with h | h
          · exact hwq1 h
          · exact hp12 h
        have hsubq1 : R.filter (H.Adj q1) ⊆ {p1, p2, q2} := by
          intro y hy
          have hyR : y ∈ R := (mem_filter.mp hy).1
          have hq1y : H.Adj q1 y := (mem_filter.mp hy).2
          rw [hReq] at hyR; simp only [mem_insert, mem_singleton] at hyR ⊢
          rcases hyR with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hq1y (H.loopless.irrefl _)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hq1y.symm hwq.1
        have hq1_deg := hR_deg2 q1 hq1R
        have hq1_q2 : H.Adj q1 q2 := by
          by_contra hno
          have hsub' : R.filter (H.Adj q1) ⊆ {p1, p2} := by
            intro y hy
            have hm := hsubq1 hy; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (mem_filter.mp hy).2 hno
          have heq' : R.filter (H.Adj q1) = {p1, p2} :=
            Finset.eq_of_subset_of_card_le hsub' (by simp [hp12]; omega)
          exact hq1_not_both ⟨(mem_filter.mp (by rw [heq']; simp)).2, (mem_filter.mp (by rw [heq']; simp)).2⟩
        have hq1_p : H.Adj q1 p1 ∨ H.Adj q1 p2 := by
          by_contra hno; push Not at hno
          have hsub' : R.filter (H.Adj q1) ⊆ {q2} := by
            intro y hy
            have hm := hsubq1 hy; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact absurd (mem_filter.mp hy).2 hno.1
            · exact absurd (mem_filter.mp hy).2 hno.2
            · rfl
          have := Finset.card_le_card hsub'; simp at this; omega
        rcases hq1_p with h1 | h1
        · exact mkC8 p1 q2 q1 hp1R hq2R hq1R hp1q2 hp1q1 hq12.symm h1.symm hq1_q2 (Or.inl rfl) (Or.inr rfl)
        · exact mkC8 p2 q2 q1 hp2R hq2R hq1R hp2q2 hp2q1 hq12.symm h1.symm hq1_q2 (Or.inr rfl) (Or.inr rfl)
    · push Not at hwp
      -- Symmetric: w has ≥ 2 neighbors in R, none in {p1, p2, w}, so w is adj to both q1 and q2
      have hsubw : R.filter (H.Adj w) ⊆ {q1, q2} := by
        intro y hy
        have hyR : y ∈ R := (mem_filter.mp hy).1
        have hwy : H.Adj w y := (mem_filter.mp hy).2
        rw [hReq] at hyR; simp only [mem_insert, mem_singleton] at hyR ⊢
        rcases hyR with rfl | rfl | rfl | rfl | rfl
        · exact absurd hwy hwp.1
        · exact absurd hwy hwp.2
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hwy (H.loopless.irrefl _)
      have hweq : R.filter (H.Adj w) = {q1, q2} :=
        Finset.eq_of_subset_of_card_le hsubw (by
          have := hR_deg2 w hwR
          have hc2 : ({q1, q2} : Finset W).card = 2 := by simp [hq12]
          omega)
      have hwq1_adj : H.Adj w q1 := (mem_filter.mp (by rw [hweq]; simp)).2
      have hwq2_adj : H.Adj w q2 := (mem_filter.mp (by rw [hweq]; simp)).2
      have hp1_not_both : ¬ (H.Adj p1 q1 ∧ H.Adj p1 q2) := fun ⟨h1, h2⟩ => by
        rcases hno4 w q1 p1 q2 hwq1_adj h1.symm h2 hwq2_adj.symm with h | h
        · exact hwp1 h
        · exact hq12 h
      have hsubp1 : R.filter (H.Adj p1) ⊆ {p2, q1, q2} := by
        intro y hy
        have hyR : y ∈ R := (mem_filter.mp hy).1
        have hp1y : H.Adj p1 y := (mem_filter.mp hy).2
        rw [hReq] at hyR; simp only [mem_insert, mem_singleton] at hyR ⊢
        rcases hyR with rfl | rfl | rfl | rfl | rfl
        · exact absurd hp1y (H.loopless.irrefl _)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hp1y.symm hwp.1
      have hp1_deg := hR_deg2 p1 hp1R
      have hp1_p2 : H.Adj p1 p2 := by
        by_contra hno
        have hsub' : R.filter (H.Adj p1) ⊆ {q1, q2} := by
          intro y hy
          have hm := hsubp1 hy; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd (mem_filter.mp hy).2 hno
          · exact Or.inl rfl
          · exact Or.inr rfl
        have heq' : R.filter (H.Adj p1) = {q1, q2} :=
          Finset.eq_of_subset_of_card_le hsub' (by simp [hq12]; omega)
        exact hp1_not_both ⟨(mem_filter.mp (by rw [heq']; simp)).2, (mem_filter.mp (by rw [heq']; simp)).2⟩
      have hp1_q : H.Adj p1 q1 ∨ H.Adj p1 q2 := by
        by_contra hno; push Not at hno
        have hsub' : R.filter (H.Adj p1) ⊆ {p2} := by
          intro y hy
          have hm := hsubp1 hy; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact absurd (mem_filter.mp hy).2 hno.1
          · exact absurd (mem_filter.mp hy).2 hno.2
        have := Finset.card_le_card hsub'; simp at this; omega
      rcases hp1_q with h1 | h1
      · exact mkC8 p2 q1 p1 hp2R hq1R hp1R hp2q1 hp12.symm hp1q1.symm hp1_p2.symm h1 (Or.inr rfl) (Or.inl rfl)
      · exact mkC8 p2 q2 p1 hp2R hq2R hp1R hp2q2 hp12.symm hp1q2.symm hp1_p2.symm h1 (Or.inr rfl) (Or.inr rfl)


private lemma lift_cycle {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) (hf : Function.Injective f)
    {k : ℕ} {u : W} {c : H.Walk u u} (hk : 2 ≤ k) (hc : c.IsCycle) (hlen : c.length = 2 ^ k) :
    ∃ (k' : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k' ∧ w.IsCycle ∧ w.length = 2 ^ k' := by
  refine ⟨k, f u, c.map f, hk, ?_, by simp [hlen]⟩
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hc.ne_nil (by cases c <;> simp_all)
  · have htm : (c.support.map f).tail = c.support.tail.map f := by
      cases h : c.support <;> rfl
    rw [Walk.support_map, htm]
    exact hc.support_nodup.map hf

private lemma min_deg_3_le10_has_dyadic_cycle {W : Type} [Fintype W] [Nonempty W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hle : Fintype.card W ≤ 10)
    (hdeg : ∀ u, 3 ≤ H.degree u) :
    ∃ (k : ℕ) (u : W) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hc4 : ∃ a b c d : W, a ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a
  · rcases hc4 with ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
    exact cycle4_of_quad hac hbd h1 h2 h3 h4
  · push Not at hc4
    have hno4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y := by
      intro a x b y h1 h2 h3 h4
      by_contra h; push Not at h
      exact hc4 a x b y h.1 h.2 h1 h2 h3 h4
    by_cases h4 : ∃ v : W, 4 ≤ H.degree v
    · rcases h4 with ⟨v, hv⟩
      exact c4free_deg_ge4_has_C8 hle hdeg hno4 hv
    · push Not at h4
      have hreg : ∀ u : W, H.degree u = 3 := fun u => by have := hdeg u; have := h4 u; omega
      obtain ⟨v0⟩ := ‹Nonempty W›
      let C : Set W := {u : W | H.Reachable v0 u}
      let HC : SimpleGraph C := H.induce C
      have hC_le : Fintype.card C ≤ 10 := le_trans (Fintype.card_subtype_le _) hle
      have hC_conn : HC.Connected := by
        have hlift : ∀ {x y : W} (p : H.Walk x y) (hx : H.Reachable v0 x),
            HC.Reachable ⟨x, hx⟩ ⟨y, hx.trans ⟨p⟩⟩ := by
          intro x y p
          induction p with
          | nil => intro hx; exact .refl _
          | @cons a b c hab p ih =>
            intro ha
            have hb : H.Reachable v0 b := ha.trans hab.reachable
            have hab' : HC.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
            exact hab'.reachable.trans (ih hb)
        have : Nonempty C := ⟨⟨v0, SimpleGraph.Reachable.refl v0⟩⟩
        refine SimpleGraph.Connected.mk fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ?_
        rcases hu1 with ⟨p1⟩
        rcases hu2 with ⟨p2⟩
        exact (hlift p1 (.refl v0)).symm.trans (hlift p2 (.refl v0))
      have hC_deg : ∀ u : C, HC.degree u = 3 := by
        intro ⟨u, hu⟩
        rw [← HC.card_neighborFinset_eq_degree, ← hreg u, ← H.card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun (y : C) _ => y.1)
        · intro y hy
          exact (H.mem_neighborFinset u y.1).mpr ((HC.mem_neighborFinset ⟨u, hu⟩ y).mp hy)
        · intro y1 _ y2 _ heq; exact Subtype.ext heq
        · intro y hy
          have huy : H.Adj u y := (H.mem_neighborFinset u y).mp hy
          exact ⟨⟨y, hu.trans huy.reachable⟩, (HC.mem_neighborFinset ⟨u, hu⟩ _).mpr huy, rfl⟩
      have hC_no4 : ∀ a x b y : C, HC.Adj a x → HC.Adj x b → HC.Adj b y → HC.Adj y a → a = b ∨ x = y := by
        intro a x b y h1 h2 h3 h4
        rcases hno4 a.1 x.1 b.1 y.1 h1 h2 h3 h4 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      have hres : ∃ (k : ℕ) (u : C) (c : HC.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
        by_cases htri : ∃ a b c : C, HC.Adj a b ∧ HC.Adj b c ∧ HC.Adj c a
        · rcases htri with ⟨a, b, c, hab, hbc, hca⟩
          exact cubic_c4free_tri_has_C8 hC_le hC_deg hC_no4 hab hbc hca
        · push Not at htri
          exact cubic_c4free_trifree_has_C8 hC_le hC_conn hC_deg htri hC_no4
      rcases hres with ⟨k, u, c, hk, hc, hlen⟩
      exact lift_cycle (SimpleGraph.Embedding.induce C).toHom Subtype.val_injective hk hc hlen

end Erdos64MinDeg3Le10

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ a b hle _ _ _ _ _ hS
  classical
  rcases hS with ⟨S, hSne, hSdeg⟩
  let W := {x : V // x ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)
  have : Nonempty W := by rcases hSne with ⟨x, hx⟩; exact ⟨⟨x, hx⟩⟩
  have hW_le : Fintype.card W ≤ 10 := le_trans (Fintype.card_subtype_le _) hle
  have hW_deg : ∀ u : W, 3 ≤ H.degree u := by
    intro ⟨u, hu⟩
    rw [← H.card_neighborFinset_eq_degree]
    have hcard : (S.filter (G.Adj u)).card = (H.neighborFinset ⟨u, hu⟩).card := by
      apply Finset.card_bij (fun (y : V) (hy : y ∈ S.filter (G.Adj u)) => (⟨y, (mem_filter.mp hy).1⟩ : W))
      · intro y hy
        exact (H.mem_neighborFinset ⟨u, hu⟩ ⟨y, (mem_filter.mp hy).1⟩).mpr (mem_filter.mp hy).2
      · intro y1 _ y2 _ heq; exact congrArg Subtype.val heq
      · intro ⟨y, hy⟩ hyn
        exact ⟨y, mem_filter.mpr ⟨hy, (H.mem_neighborFinset ⟨u, hu⟩ ⟨y, hy⟩).mp hyn⟩, rfl⟩
    rw [← hcard]
    exact hSdeg u hu
  rcases Erdos64MinDeg3Le10.min_deg_3_le10_has_dyadic_cycle H hW_le hW_deg with ⟨k, u, c, hk, hc, hlen⟩
  rcases Erdos64MinDeg3Le10.lift_cycle (SimpleGraph.Embedding.induce (S : Set V)).toHom
      Subtype.val_injective hk hc hlen with ⟨k', v, w, hk', hw, hlen'⟩
  exact ⟨k', v, w, hk', hw, Or.inl hlen'⟩
