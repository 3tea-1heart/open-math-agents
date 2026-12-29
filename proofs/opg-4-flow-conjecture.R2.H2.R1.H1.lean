import OMAReductions.R_opg_4_flow_conjecture_R2_H2_R1

/-
Proof of opg-4-flow-conjecture.R2.H2.R1.H1:
Every bridgeless finite multigraph on at most 10 vertices with no Petersen minor
admits a nowhere-zero 4-flow.

Proof outline:
1. Reduce integer nowhere-zero 4-flows to nowhere-zero Klein-4 (ZMod 2 x ZMod 2) flows
   via Eulerian orientation of even subgraphs (f = 2*f1 + f2).
2. Delete loops (each loop receives flow 1) and normalize to loopless multigraphs on
   Fin n, Fin m with n <= 10.
3. Prove by strong induction on n + m that every loopless bridgeless multigraph on
   n <= 10 vertices either admits a nowhere-zero K4-flow or is isomorphic to the
   Petersen graph K(5, 2):
   - Disconnected graphs decompose into components.
   - Parallel edges contract to n - 1 vertices.
   - Vertices of degree <= 2 contract to n - 1 vertices.
   - Cut-vertices split into smaller bridgeless blocks.
   - 2-edge-cuts split via contraction and K4-automorphism gluing.
   - Vertices of degree >= 4 split via Fleischner's 3-edge-connected splitting lemma
     to m - 1 edges; the unique simple un-lift of Petersen up to S_5 has an explicit
     K4-flow.
   - Simple 3-regular graphs with a 3-cycle contract the triangle to n - 2 vertices.
   - Simple triangle-free 3-edge-connected 3-regular graphs with a 4-cycle reduce via
     submodularity to a bridgeless graph on n - 4 vertices.
   - Simple 3-regular graphs of girth >= 5 on n <= 10 vertices are isomorphic to the
     Petersen graph K(5, 2), contradicting no Petersen minor.
-/

namespace OMA.P_opg_4_flow_conjecture_R2_H2_R1_H1

open Finset BigOperators

abbrev K4 := ZMod 2 × ZMod 2

/- Section 1: Basic K4 algebra -/

private lemma k4_add_self (x : K4) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  ext <;> dsimp <;> fin_cases a <;> fin_cases b <;> decide

private lemma k4_eq_of_add_eq_zero {x y : K4} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, k4_add_self] using this

private lemma exists_k4_ne_three (x y : K4) : ∃ p : K4, p ≠ 0 ∧ p ≠ x ∧ p ≠ y := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> decide

private lemma exists_k4_sum {m : ℕ} (hm : 2 ≤ m) (x : K4) :
    ∃ c : Fin m → K4, (∀ i, c i ≠ 0) ∧ ∑ i, c i = x := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases h2 : m = 1
    · subst h2
      obtain ⟨p, hp0, hpx, _⟩ := exists_k4_ne_three x 0
      refine ⟨![p, x + p], ?_, ?_⟩
      · intro i; fin_cases i
        · exact hp0
        · intro h; apply hpx; exact (k4_eq_of_add_eq_zero h).symm
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [add_left_comm, k4_add_self, add_zero]
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨c', hc'0, hc'sum⟩ := ih hm2 (x + ((1 : ZMod 2), (0 : ZMod 2)))
      refine ⟨Fin.cons ((1 : ZMod 2), (0 : ZMod 2)) c', ?_, ?_⟩
      · intro i; refine Fin.cases ?_ hc'0 i
        rw [Fin.cons_zero]; decide
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hc'sum]
        have : ((1 : ZMod 2), (0 : ZMod 2)) + (x + ((1 : ZMod 2), (0 : ZMod 2))) = x := by
          rw [add_left_comm, k4_add_self, add_zero]
        exact this

private lemma exists_k4_aut {a b : K4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ φ : K4 ≃+ K4, φ a = b := by
  have h1 : ∀ x : K4, x ≠ 0 → ∃ φ : K4 ≃+ K4, φ ((1, 0) : K4) = x := by
    intro x hx
    rcases x with ⟨x1, x2⟩
    fin_cases x1 <;> fin_cases x2
    · exact absurd rfl hx
    · refine ⟨{
        toFun := fun p => (p.2, p.1)
        invFun := fun p => (p.2, p.1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }, rfl⟩
    · exact ⟨AddEquiv.refl K4, rfl⟩
    · refine ⟨{
        toFun := fun p => (p.1, p.1 + p.2)
        invFun := fun p => (p.1, p.1 + p.2)
        left_inv := fun ⟨u, v⟩ => by
          ext; rfl; dsimp; rw [← add_assoc]
          have : u + u = 0 := by fin_cases u <;> decide
          rw [this, zero_add]
        right_inv := fun ⟨u, v⟩ => by
          ext; rfl; dsimp; rw [← add_assoc]
          have : u + u = 0 := by fin_cases u <;> decide
          rw [this, zero_add]
        map_add' := fun ⟨u1, v1⟩ ⟨u2, v2⟩ => Prod.ext rfl (by dsimp; ring) }, by decide⟩
  obtain ⟨φa, hφa⟩ := h1 a ha
  obtain ⟨φb, hφb⟩ := h1 b hb
  refine ⟨φa.symm.trans φb, ?_⟩
  simp [← hφa, hφb]

/- Section 2: Multigraph definitions and cut characterization of bridgelessness -/

def IsLoopless {n m : ℕ} (src dst : Fin m → Fin n) : Prop :=
  ∀ e, src e ≠ dst e

def AdjWithout {n m : ℕ} (src dst : Fin m → Fin n) (e : Fin m) (x y : Fin n) : Prop :=
  ∃ e', e' ≠ e ∧ ((src e' = x ∧ dst e' = y) ∨ (src e' = y ∧ dst e' = x))

def IsBridgeless {n m : ℕ} (src dst : Fin m → Fin n) : Prop :=
  ∀ e, Relation.ReflTransGen (AdjWithout src dst e) (src e) (dst e)

def IsK4Flow {n m : ℕ} (src dst : Fin m → Fin n) (f : Fin m → K4) : Prop :=
  (∀ e, f e ≠ 0) ∧
  ∀ v : Fin n, (∑ e ∈ univ.filter (fun e => src e = v ∨ dst e = v), f e) = 0

def HasK4Flow {n m : ℕ} (src dst : Fin m → Fin n) : Prop :=
  ∃ f, IsK4Flow src dst f

def cutEdges {n m : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun e => (src e ∈ S ∧ dst e ∉ S) ∨ (dst e ∈ S ∧ src e ∉ S)

private lemma mem_cutEdges {n m : ℕ} {src dst : Fin m → Fin n} {S : Finset (Fin n)} {e : Fin m} :
    e ∈ cutEdges src dst S ↔ (src e ∈ S ∧ dst e ∉ S) ∨ (dst e ∈ S ∧ src e ∉ S) := by
  simp [cutEdges]

private lemma cutEdges_compl {n m : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin n)) :
    cutEdges src dst Sᶜ = cutEdges src dst S := by
  ext e; simp only [mem_cutEdges, mem_compl]; tauto

private lemma cutEdges_empty {n m : ℕ} (src dst : Fin m → Fin n) :
    cutEdges src dst ∅ = ∅ := by
  ext e; simp [cutEdges]

private lemma cutEdges_univ {n m : ℕ} (src dst : Fin m → Fin n) :
    cutEdges src dst univ = ∅ := by
  ext e; simp [cutEdges]

private lemma isBridgeless_iff_cut {n m : ℕ} (src dst : Fin m → Fin n) :
    IsBridgeless src dst ↔ ∀ S : Finset (Fin n), (cutEdges src dst S).card ≠ 1 := by
  constructor
  · intro hb S hcard
    obtain ⟨e, he⟩ := card_eq_one.mp hcard
    have heS : e ∈ cutEdges src dst S := by rw [he]; simp
    have hstay : ∀ x y, AdjWithout src dst e x y → (x ∈ S ↔ y ∈ S) := by
      rintro x y ⟨e', hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hnot : e' ∉ cutEdges src dst S := by rw [he]; simp [hne]
        rw [mem_cutEdges] at hnot; tauto
      · have hnot : e' ∉ cutEdges src dst S := by rw [he]; simp [hne]
        rw [mem_cutEdges] at hnot; tauto
    have hwalk : ∀ x y, Relation.ReflTransGen (AdjWithout src dst e) x y → (x ∈ S ↔ y ∈ S) := by
      intro x y hr
      induction hr with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hstay _ _ hstep)
    have hsd := hwalk (src e) (dst e) (hb e)
    rw [mem_cutEdges] at heS
    tauto
  · intro hcut e
    classical
    by_contra hnot
    let S : Finset (Fin n) := univ.filter fun x =>
      Relation.ReflTransGen (AdjWithout src dst e) (src e) x
    have hsrc : src e ∈ S := by simp [S, Relation.ReflTransGen.refl]
    have hdst : dst e ∉ S := by simp [S, hnot]
    have hcut_eq : cutEdges src dst S = {e} := by
      ext e'
      simp only [mem_cutEdges, mem_singleton]
      constructor
      · intro h
        by_contra hne
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have r1 : Relation.ReflTransGen (AdjWithout src dst e) (src e) (src e') := by
            simpa [S] using h1
          have r2 : Relation.ReflTransGen (AdjWithout src dst e) (src e) (dst e') :=
            r1.tail ⟨e', hne, Or.inl ⟨rfl, rfl⟩⟩
          exact h2 (by simpa [S] using r2)
        · have r1 : Relation.ReflTransGen (AdjWithout src dst e) (src e) (dst e') := by
            simpa [S] using h1
          have r2 : Relation.ReflTransGen (AdjWithout src dst e) (src e) (src e') :=
            r1.tail ⟨e', hne, Or.inr ⟨rfl, rfl⟩⟩
          exact h2 (by simpa [S] using r2)
      · rintro rfl; exact Or.inl ⟨hsrc, hdst⟩
    exact hcut S (by rw [hcut_eq, card_singleton])

private lemma cut_submod {n m : ℕ} (src dst : Fin m → Fin n) (A B : Finset (Fin n)) :
    (cutEdges src dst (A ∩ B)).card + (cutEdges src dst (A ∪ B)).card ≤
      (cutEdges src dst A).card + (cutEdges src dst B).card := by
  have hsum : ∀ S : Finset (Fin n),
      (cutEdges src dst S).card = ∑ e : Fin m, if e ∈ cutEdges src dst S then 1 else 0 := by
    intro S; simp
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [mem_cutEdges, mem_inter, mem_union]
  by_cases h1 : src e ∈ A <;> by_cases h2 : src e ∈ B <;>
    by_cases h3 : dst e ∈ A <;> by_cases h4 : dst e ∈ B <;> simp [h1, h2, h3, h4]

private lemma cut_four_corners {n m : ℕ} (src dst : Fin m → Fin n) (A B : Finset (Fin n)) :
    (cutEdges src dst (A ∩ B)).card + (cutEdges src dst (A \ B)).card +
      (cutEdges src dst (B \ A)).card + (cutEdges src dst (A ∪ B)ᶜ).card ≤
      2 * ((cutEdges src dst A).card + (cutEdges src dst B).card) := by
  have h1 := cut_submod src dst A B
  have h2 := cut_submod src dst A Bᶜ
  have h3 : A ∩ Bᶜ = A \ B := by ext x; simp [sdiff_eq_inter_compl]
  have h4 : (A ∪ Bᶜ)ᶜ = B \ A := by ext x; simp [and_comm]
  rw [h3, cutEdges_compl src dst B, ← cutEdges_compl src dst (A ∪ Bᶜ), h4] at h2
  rw [cutEdges_compl src dst (A ∪ B)]
  omega

/- Section 3: Petersen graph model on Fin 10 and unique simple un-lift K4-flow -/

def pAdj (x y : Fin 10) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 0 && b == 3) ||
  (a == 1 && b == 4) || (a == 1 && b == 5) ||
  (a == 2 && b == 6) || (a == 2 && b == 7) ||
  (a == 3 && b == 8) || (a == 3 && b == 9) ||
  (a == 4 && b == 6) || (a == 4 && b == 8) ||
  (a == 5 && b == 7) || (a == 5 && b == 9) ||
  (a == 6 && b == 9) || (a == 7 && b == 8)

def pPair : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {2, 4}
  | 3 => {3, 4}
  | 4 => {0, 4}
  | 5 => {1, 4}
  | 6 => {1, 3}
  | 7 => {0, 3}
  | 8 => {1, 2}
  | 9 => {0, 2}

private lemma pPair_card (x : Fin 10) : (pPair x).card = 2 := by
  fin_cases x <;> decide

private lemma pPair_inj : Function.Injective pPair := by
  decide

private lemma pAdj_iff_disjoint (x y : Fin 10) :
    pAdj x y = true ↔ Disjoint (pPair x) (pPair y) := by
  revert x y; decide

private lemma pAdj_symm (x y : Fin 10) : pAdj x y = pAdj y x := by
  revert x y; decide

private lemma pAdj_irrefl (x : Fin 10) : pAdj x x = false := by
  revert x; decide

/-- Standard simple un-lift of Petersen: replace edge (0,1) with (0,9) and (1,9). -/
def uAdj (x y : Fin 10) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  if a == 0 && b == 1 then false
  else if (a == 0 && b == 9) || (a == 1 && b == 9) then true
  else pAdj x y

def uFlow (x y : Fin 10) : K4 :=
  let a := min x.val y.val
  let b := max x.val y.val
  if a == 0 && b == 2 then (0, 1)
  else if a == 0 && b == 3 then (1, 1)
  else if a == 0 && b == 9 then (1, 0)
  else if a == 1 && b == 4 then (1, 0)
  else if a == 1 && b == 5 then (1, 1)
  else if a == 1 && b == 9 then (0, 1)
  else if a == 2 && b == 6 then (1, 0)
  else if a == 2 && b == 7 then (1, 1)
  else if a == 3 && b == 8 then (1, 0)
  else if a == 3 && b == 9 then (0, 1)
  else if a == 4 && b == 6 then (0, 1)
  else if a == 4 && b == 8 then (1, 1)
  else if a == 5 && b == 7 then (1, 0)
  else if a == 5 && b == 9 then (0, 1)
  else if a == 6 && b == 9 then (1, 1)
  else if a == 7 && b == 8 then (0, 1)
  else (0, 0)

private lemma uFlow_symm (x y : Fin 10) : uFlow x y = uFlow y x := by
  revert x y; decide

private lemma uFlow_ne_zero : ∀ x y : Fin 10, uAdj x y = true → uFlow x y ≠ 0 := by
  decide

private lemma uFlow_balanced :
    ∀ x : Fin 10, (∑ y ∈ univ.filter (fun y => uAdj x y = true), uFlow x y) = 0 := by
  decide

private def pPair2 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (2, 3)
  | 2 => (2, 4)
  | 3 => (3, 4)
  | 4 => (0, 4)
  | 5 => (1, 4)
  | 6 => (1, 3)
  | 7 => (0, 3)
  | 8 => (1, 2)
  | 9 => (0, 2)

private def pDecomp (u w v : Fin 10) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let (u1, u2) := pPair2 u
  let (w1, w2) := pPair2 w
  let (v1, v2) := pPair2 v
  let a := if u1 == v1 || u1 == v2 then u1 else u2
  let a' := if a == u1 then u2 else u1
  let b := if w1 == v1 || w1 == v2 then w1 else w2
  let b' := if b == w1 then w2 else w1
  let z :=
    if 0 != a && 0 != a' && 0 != b && 0 != b' then 0
    else if 1 != a && 1 != a' && 1 != b && 1 != b' then 1
    else if 2 != a && 2 != a' && 2 != b && 2 != b' then 2
    else if 3 != a && 3 != a' && 3 != b && 3 != b' then 3
    else 4
  (a, a', b, b', z)

private lemma pDecomp_spec :
    ∀ u w v : Fin 10, pAdj u w = true → v ≠ u → v ≠ w →
      pAdj v u = false → pAdj v w = false →
      let (a, a', b, b', z) := pDecomp u w v
      a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a ≠ z ∧ a' ≠ b ∧ a' ≠ b' ∧ a' ≠ z ∧ b ≠ b' ∧ b ≠ z ∧ b' ≠ z ∧
      pPair u = {a, a'} ∧ pPair w = {b, b'} ∧ pPair v = {a, b} := by
  decide

private lemma petersen_pair_decomp (u w v : Fin 10) (huw : pAdj u w = true)
    (hvu : v ≠ u) (hvw : v ≠ w) (hnv_u : pAdj v u = false) (hnv_w : pAdj v w = false) :
    ∃ (a a' b b' z : Fin 5),
      a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a ≠ z ∧ a' ≠ b ∧ a' ≠ b' ∧ a' ≠ z ∧ b ≠ b' ∧ b ≠ z ∧ b' ≠ z ∧
      pPair u = {a, a'} ∧ pPair w = {b, b'} ∧ pPair v = {a, b} := by
  have h := pDecomp_spec u w v huw hvu hvw hnv_u hnv_w
  rcases hdec : pDecomp u w v with ⟨a, a', b, b', z⟩
  rw [hdec] at h
  exact ⟨a, a', b, b', z, h⟩

/-- S_5 transitivity on (edge {u, w}, non-neighbor v) of Petersen. -/
private lemma petersen_unlift_aut :
    ∀ u w v : Fin 10, pAdj u w = true → v ≠ u → v ≠ w →
      pAdj v u = false → pAdj v w = false →
      ∃ σ : Equiv.Perm (Fin 10),
        (∀ x y, pAdj (σ x) (σ y) = pAdj x y) ∧
        σ u = 0 ∧ σ w = 1 ∧ σ v = 9 := by
  intro u w v huw hvu hvw hnv_u hnv_w
  obtain ⟨a, a', b, b', z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hu, hw, hv⟩ :=
    petersen_pair_decomp u w v huw hvu hvw hnv_u hnv_w
  let f : Fin 5 → Fin 5 := ![a, a', b, b', z]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij h1 | exact absurd hij h2 | exact absurd hij h3 |
      exact absurd hij h4 | exact absurd hij h5 | exact absurd hij h6 | exact absurd hij h7 |
      exact absurd hij h8 | exact absurd hij h9 | exact absurd hij h10 |
      exact absurd hij.symm h1 | exact absurd hij.symm h2 | exact absurd hij.symm h3 |
      exact absurd hij.symm h4 | exact absurd hij.symm h5 | exact absurd hij.symm h6 |
      exact absurd hij.symm h7 | exact absurd hij.symm h8 | exact absurd hij.symm h9 |
      exact absurd hij.symm h10
  let τ : Equiv.Perm (Fin 5) := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).symm
  have hτ_val : τ a = 0 ∧ τ a' = 1 ∧ τ b = 2 ∧ τ b' = 3 ∧ τ z = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Equiv.symm_apply_eq _ |>.mpr rfl
    · exact Equiv.symm_apply_eq _ |>.mpr rfl
    · exact Equiv.symm_apply_eq _ |>.mpr rfl
    · exact Equiv.symm_apply_eq _ |>.mpr rfl
    · exact Equiv.symm_apply_eq _ |>.mpr rfl
  have hτu : (pPair u).map τ.toEmbedding = pPair 0 := by
    rw [hu]; ext x; simp [pPair, hτ_val.1, hτ_val.2.1]
  have hτw : (pPair w).map τ.toEmbedding = pPair 1 := by
    rw [hw]; ext x; simp [pPair, hτ_val.2.2.1, hτ_val.2.2.2.1]
  have hτv : (pPair v).map τ.toEmbedding = pPair 9 := by
    rw [hv]; ext x; simp [pPair, hτ_val.1, hτ_val.2.2.1]
  have hbij : ∀ s : Finset (Fin 5), s.card = 2 → ∃! x : Fin 10, pPair x = s := by
    intro s hs
    have hex : ∃ x : Fin 10, pPair x = s := by
      have hcard_img : (univ.image pPair).card = 10 := by
        rw [card_image_of_injective _ pPair_inj, card_fin]
      have hsub_pow : univ.image pPair ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
        intro t ht
        rcases mem_image.mp ht with ⟨x, _, rfl⟩
        exact mem_powersetCard.mpr ⟨subset_univ _, pPair_card x⟩
      have hcard_pow : ((univ : Finset (Fin 5)).powersetCard 2).card = 10 := by decide
      have heq := eq_of_subset_of_card_le hsub_pow (by omega)
      have hmem : s ∈ univ.image pPair := by
        rw [heq]; exact mem_powersetCard.mpr ⟨subset_univ _, hs⟩
      obtain ⟨x, _, hx⟩ := mem_image.mp hmem
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => pPair_inj (hy.trans hx.symm)⟩
  let act (τ' : Equiv.Perm (Fin 5)) (x : Fin 10) : Fin 10 :=
    Classical.choose (hbij ((pPair x).map τ'.toEmbedding) (by rw [card_map, pPair_card]))
  have hact : ∀ τ' x, pPair (act τ' x) = (pPair x).map τ'.toEmbedding := fun τ' x =>
    (Classical.choose_spec (hbij ((pPair x).map τ'.toEmbedding) (by rw [card_map, pPair_card]))).1
  let σ : Equiv.Perm (Fin 10) := {
    toFun := act τ
    invFun := act τ.symm
    left_inv := fun x => pPair_inj (by
      rw [hact, hact, map_map]
      ext a; simp)
    right_inv := fun x => pPair_inj (by
      rw [hact, hact, map_map]
      ext a; simp) }
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Bool.eq_iff_iff.mpr
    rw [pAdj_iff_disjoint, pAdj_iff_disjoint]
    change Disjoint (pPair (act τ x)) (pPair (act τ y)) ↔ _
    rw [hact, hact]
    exact Finset.disjoint_map _
  · exact pPair_inj ((hact τ u).trans hτu)
  · exact pPair_inj ((hact τ w).trans hτw)
  · exact pPair_inj ((hact τ v).trans hτv)

def IsPetersen {n m : ℕ} (src dst : Fin m → Fin n) : Prop :=
  ∃ eV : Fin n ≃ Fin 10,
    (∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂) ∧
    (∀ x y : Fin n, (∃ e, s(src e, dst e) = s(x, y)) ↔ pAdj (eV x) (eV y) = true)

/- Section 4: Lifting a K4-flow to an integer nowhere-zero 4-flow -/

private lemma exists_euler_walk {n m : ℕ} (src dst : Fin m → Fin n) (hloop : IsLoopless src dst)
    (A : Finset (Fin m)) (hA_ne : A.Nonempty)
    (heven : ∀ v : Fin n, Even (A.filter fun e => src e = v ∨ dst e = v).card) :
    ∃ (L : List (Fin m)) (verts : List (Fin n)),
      L.Nodup ∧ 0 < L.length ∧ (∀ e ∈ L, e ∈ A) ∧
      verts.length = L.length + 1 ∧ verts.head? = verts.getLast? ∧
      ∀ (i : ℕ) (hi : i < L.length) (hi1 : i < verts.length) (hi2 : i + 1 < verts.length),
        let e := L[i]
        let x := verts[i]
        let y := verts[i + 1]
        (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y) := by
  classical
  let Valid (p : List (Fin m) × List (Fin n)) : Prop :=
    p.1.Nodup ∧ (∀ e ∈ p.1, e ∈ A) ∧ p.2.length = p.1.length + 1 ∧
    ∀ (i : ℕ) (hi : i < p.1.length) (hi1 : i < p.2.length) (hi2 : i + 1 < p.2.length),
      let e := p.1[i]
      let x := p.2[i]
      let y := p.2[i + 1]
      (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)
  have hex : ∃ k : ℕ, ∃ p, Valid p ∧ p.1.length = k ∧ 1 ≤ k := by
    obtain ⟨e₀, he₀⟩ := hA_ne
    refine ⟨1, ([e₀], [src e₀, dst e₀]), ⟨by simp, by simpa using he₀, rfl, ?_⟩, rfl, le_rfl⟩
    intro i hi _ _
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; left; exact ⟨rfl, rfl⟩
  have hbound : ∀ k, (∃ p, Valid p ∧ p.1.length = k ∧ 1 ≤ k) → k ≤ A.card := by
    rintro k ⟨⟨L, vs⟩, ⟨hnod, hsub, _, _⟩, rfl, _⟩
    have h1 : L.toFinset ⊆ A := fun e he => hsub e (List.mem_toFinset.mp he)
    have h2 := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hnod] at h2
  let K : Finset ℕ := (Finset.range (A.card + 1)).filter fun k => ∃ p, Valid p ∧ p.1.length = k ∧ 1 ≤ k
  have hKne : K.Nonempty := by
    obtain ⟨k, p, hp, hlen, h1⟩ := hex
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound k ⟨p, hp, hlen, h1⟩)), p, hp, hlen, h1⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := K.exists_max_image id hKne
  obtain ⟨⟨L, vs⟩, ⟨hnod, hsub, hvlen, hstep⟩, hLlen, hk1⟩ := (mem_filter.mp hkmax_mem).2
  dsimp only at hnod hsub hvlen hstep hLlen
  have hclosed : vs.head? = vs.getLast? := by
    have hvne : vs ≠ [] := by intro h; simp [h] at hvlen
    have hv0_lt : 0 < vs.length := by omega
    have hvr_lt : L.length < vs.length := by omega
    have hfirst_eq : vs.head? = some (vs[0]'hv0_lt) := by
      cases vs with
      | nil => exact absurd rfl hvne
      | cons a tl => rfl
    have hlast_eq : vs.getLast? = some (vs[L.length]'hvr_lt) := by
      rw [List.getLast?_eq_getElem?]
      simp [hvlen]
    rw [hfirst_eq, hlast_eq]
    congr 1
    by_contra hne_end
    set v0 := vs[0]'hv0_lt
    set vr := vs[L.length]'hvr_lt
    have hinc_odd : Odd (L.toFinset.filter fun e => src e = vr ∨ dst e = vr).card := by
      have hcard_eq : (L.toFinset.filter fun e => src e = vr ∨ dst e = vr).card =
          ∑ i : Fin L.length, ((if vs[i.val]'(by omega) = vr then 1 else 0) +
            (if vs[i.val + 1]'(by omega) = vr then 1 else 0)) := by
        have h1 : (L.toFinset.filter fun e => src e = vr ∨ dst e = vr).card =
            ∑ e ∈ L.toFinset, if src e = vr ∨ dst e = vr then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1]
        have h2 : ∑ e ∈ L.toFinset, (if src e = vr ∨ dst e = vr then (1 : ℕ) else 0) =
            ∑ i : Fin L.length, if src L[i.val] = vr ∨ dst L[i.val] = vr then 1 else 0 := by
          symm
          apply Finset.sum_nbij (fun i : Fin L.length => L[i.val])
          · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem _)
          · intro i _ j _ hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hij)
          · intro e he
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
            exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
          · intro i _; rfl
        rw [h2]
        apply Finset.sum_congr rfl
        intro i _
        have hst := hstep i.val i.isLt (by omega) (by omega)
        have hne_sd : src L[i.val] ≠ dst L[i.val] := hloop L[i.val]
        rcases hst with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · rw [← hs, ← hd]
          by_cases h1' : src L[i.val] = vr <;> by_cases h2' : dst L[i.val] = vr
          · exact absurd (h1'.trans h2'.symm) hne_sd
          · simp [h1', h2']
          · simp [h1', h2']
          · simp [h1', h2']
        · rw [← hs, ← hd]
          by_cases h1' : dst L[i.val] = vr <;> by_cases h2' : src L[i.val] = vr
          · exact absurd (h2'.trans h1'.symm) hne_sd
          · simp [h1', h2']
          · simp [h1', h2']
          · simp [h1', h2']
      rw [hcard_eq, Finset.sum_add_distrib]
      let f : ℕ → ℕ := fun j => if h : j < vs.length then (if vs[j] = vr then 1 else 0) else 0
      have hs1 : ∑ i : Fin L.length, (if vs[i.val]'(by omega) = vr then 1 else 0) =
          ∑ j ∈ Finset.range L.length, f j := by
        rw [← Fin.sum_univ_eq_sum_range f L.length]
        apply Finset.sum_congr rfl
        intro i _
        simp [f, show i.val < vs.length by omega]
      have hs2 : ∑ i : Fin L.length, (if vs[i.val + 1]'(by omega) = vr then 1 else 0) =
          ∑ j ∈ Finset.range L.length, f (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) L.length]
        apply Finset.sum_congr rfl
        intro i _
        simp [f, show i.val + 1 < vs.length by omega]
      rw [hs1, hs2]
      have hshift : ∑ j ∈ Finset.range L.length, f (j + 1) + f 0 =
          ∑ j ∈ Finset.range L.length, f j + f L.length := by
        have hA := Finset.sum_range_succ' f L.length
        have hB := Finset.sum_range_succ f L.length
        omega
      have hf0 : f 0 = 0 := by simp [f, hv0_lt, v0, hne_end]
      have hfr : f L.length = 1 := by simp [f, hvr_lt, vr]
      refine ⟨∑ j ∈ Finset.range L.length, f j, ?_⟩
      omega
    have hsub_inc : (L.toFinset.filter fun e => src e = vr ∨ dst e = vr) ⊆
        (A.filter fun e => src e = vr ∨ dst e = vr) := by
      intro e he
      rw [mem_filter] at he ⊢
      exact ⟨hsub e (List.mem_toFinset.mp he.1), he.2⟩
    have hlt_inc : (L.toFinset.filter fun e => src e = vr ∨ dst e = vr).card <
        (A.filter fun e => src e = vr ∨ dst e = vr).card := by
      have hle := Finset.card_le_card hsub_inc
      have hne_c : (L.toFinset.filter fun e => src e = vr ∨ dst e = vr).card ≠
          (A.filter fun e => src e = vr ∨ dst e = vr).card := by
        intro heq
        rcases heven vr with ⟨t, ht⟩
        rcases hinc_odd with ⟨s, hs⟩
        omega
      omega
    have hsdiff_ne : ((A.filter fun e => src e = vr ∨ dst e = vr) \
        (L.toFinset.filter fun e => src e = vr ∨ dst e = vr)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_inc]
      omega
    obtain ⟨e_new, he_new⟩ := hsdiff_ne
    rw [mem_sdiff, mem_filter, mem_filter] at he_new
    have heA : e_new ∈ A := he_new.1.1
    have he_inc : src e_new = vr ∨ dst e_new = vr := he_new.1.2
    have he_notL : e_new ∉ L := fun hL => he_new.2 ⟨List.mem_toFinset.mpr hL, he_inc⟩
    let v_next : Fin n := if src e_new = vr then dst e_new else src e_new
    let L' := L ++ [e_new]
    let vs' := vs ++ [v_next]
    have hvalid' : Valid (L', vs') := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hnod, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => he_notL (h ▸ hx)⟩
      · intro e he
        rcases List.mem_append.mp he with h | h
        · exact hsub e h
        · simp only [List.mem_singleton] at h; subst h; exact heA
      · simp [L', vs', hvlen]
      · intro i hi hi1 hi2
        dsimp only at hi hi1 hi2
        have hL'_len : L'.length = L.length + 1 := by simp [L']
        by_cases hilt : i < L.length
        · have h1 : L'[i] = L[i] := List.getElem_append_left hilt
          have h2 : vs'[i] = vs[i]'(by omega) := List.getElem_append_left (by omega)
          have h3 : vs'[i + 1] = vs[i + 1]'(by omega) := List.getElem_append_left (by omega)
          dsimp only
          rw [h1, h2, h3]
          exact hstep i hilt (by omega) (by omega)
        · have hieq : i = L.length := by omega
          subst hieq
          have h1 : L'[L.length] = e_new := by simp [L']
          have h2 : vs'[L.length] = vr := by
            have := List.getElem_append_left (as := vs) (bs := [v_next]) (i := L.length) hvr_lt (h' := hi1)
            simpa [vs', vr] using this
          have h3 : vs'[L.length + 1] = v_next := by
            simp [vs', hvlen]
          dsimp only
          rw [h1, h2, h3]
          by_cases hsr : src e_new = vr
          · left; exact ⟨hsr, by simp [v_next, hsr]⟩
          · right
            have hds : dst e_new = vr := he_inc.resolve_left hsr
            exact ⟨hds, by simp [v_next, hsr]⟩
    have hlen' : L'.length = kmax + 1 := by simp [L', hLlen]
    have hmem' : kmax + 1 ∈ K := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound (kmax + 1) ⟨(L', vs'), hvalid', hlen', by omega⟩)),
        (L', vs'), hvalid', hlen', by omega⟩
    have hle' := hkmax_ge (kmax + 1) hmem'
    simp at hle'
  exact ⟨L, vs, hnod, by omega, hsub, hvlen, hclosed, hstep⟩

private lemma exists_unit_int_flow {n m : ℕ} (src dst : Fin m → Fin n) (hloop : IsLoopless src dst)
    (a : Fin m → ZMod 2)
    (ha : ∀ v : Fin n, (∑ e ∈ univ.filter (fun e => src e = v ∨ dst e = v), a e) = 0) :
    ∃ f : Fin m → ℤ,
      (∀ e, a e = 0 → f e = 0) ∧
      (∀ e, a e ≠ 0 → f e = 1 ∨ f e = -1) ∧
      ∀ v : Fin n,
        (∑ e ∈ univ.filter (fun e => dst e = v), f e) =
        (∑ e ∈ univ.filter (fun e => src e = v), f e) := by
  classical
  -- Strong induction on the number of edges with a e = 1
  suffices h : ∀ k : ℕ, ∀ A : Finset (Fin m), A.card = k →
      (∀ v : Fin n, Even (A.filter fun e => src e = v ∨ dst e = v).card) →
      ∃ f : Fin m → ℤ,
        (∀ e, e ∉ A → f e = 0) ∧
        (∀ e, e ∈ A → f e = 1 ∨ f e = -1) ∧
        ∀ v : Fin n,
          (∑ e ∈ univ.filter (fun e => dst e = v), f e) =
          (∑ e ∈ univ.filter (fun e => src e = v), f e) by
    let A : Finset (Fin m) := univ.filter fun e => a e = 1
    have hA_even : ∀ v : Fin n, Even (A.filter fun e => src e = v ∨ dst e = v).card := by
      intro v
      have hzv := ha v
      have hcard_zmod : ((A.filter fun e => src e = v ∨ dst e = v).card : ZMod 2) = 0 := by
        rw [← hzv]
        have h1 : A.filter (fun e => src e = v ∨ dst e = v) =
            (univ.filter fun e => src e = v ∨ dst e = v).filter (fun e => a e = 1) := by
          ext e; simp [A, and_comm]
        rw [h1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        have h01 : a e = 0 ∨ a e = 1 := by
          rcases a e with ⟨val, hval⟩
          interval_cases val
          · left; rfl
          · right; rfl
        rcases h01 with h0 | h1'
        · simp [h0]
        · simp [h1']
      exact (ZMod.natCast_eq_zero_iff_even).mp hcard_zmod
    obtain ⟨f, hf0, hf1, hbal⟩ := h A.card A rfl hA_even
    refine ⟨f, ?_, ?_, hbal⟩
    · intro e he0
      exact hf0 e (by simp [A, he0])
    · intro e hene
      have he1 : a e = 1 := by
        have h01 : a e = 0 ∨ a e = 1 := by
          rcases a e with ⟨val, hval⟩
          interval_cases val
          · left; rfl
          · right; rfl
        exact h01.resolve_left hene
      exact hf1 e (by simp [A, he1])
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hcard heven
    by_cases h0 : A = ∅
    · subst h0
      exact ⟨fun _ => 0, fun _ _ => rfl, fun e he => absurd he (by simp), fun v => by simp⟩
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨L, vs, hnod, hLpos, hLsub, hvlen, hclosed, hstep⟩ :=
        exists_euler_walk src dst hloop A hne heven
      let g : Fin m → ℤ := fun e =>
        ∑ i : Fin L.length,
          if L[i.val] = e then
            if src e = vs[i.val]'(by omega) then (1 : ℤ) else -1
          else 0
      have hg_out : ∀ e, e ∉ L → g e = 0 := by
        intro e he
        dsimp only [g]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (fun h : L[i.val] = e => he (h ▸ List.getElem_mem _))]
      have hg_in : ∀ e ∈ L, g e = 1 ∨ g e = -1 := by
        intro e he
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem he
        dsimp only [g]
        rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp only [↓reduceIte]
          split_ifs <;> simp
        · intro j _ hne_j
          rw [if_neg]
          intro h
          exact hne_j (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h))
        · intro h; exact absurd (mem_univ _) h
      have hg_bal : ∀ v : Fin n,
          (∑ e ∈ univ.filter (fun e => dst e = v), g e) =
          (∑ e ∈ univ.filter (fun e => src e = v), g e) := by
        intro v
        suffices hdiff : (∑ e : Fin m, ((if dst e = v then g e else 0) -
            (if src e = v then g e else 0))) = 0 by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hdiff
          omega
        have hterm : ∀ e : Fin m,
            (if dst e = v then g e else 0) - (if src e = v then g e else 0) =
            ∑ i : Fin L.length,
              if L[i.val] = e then
                (if vs[i.val + 1]'(by omega) = v then (1 : ℤ) else 0) -
                (if vs[i.val]'(by omega) = v then (1 : ℤ) else 0)
              else 0 := by
          intro e
          dsimp only [g]
          have hmul : ∀ (p : Prop) [Decidable p] (t : Fin L.length → ℤ),
              (if p then ∑ i, t i else 0) = ∑ i, if p then t i else 0 := by
            intro p _ t; by_cases hp : p <;> simp [hp]
          rw [hmul, hmul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases he : L[i.val] = e
          · subst he
            simp only [↓reduceIte]
            have hst := hstep i.val i.isLt (by omega) (by omega)
            dsimp only at hst
            have hne_sd : src L[i.val] ≠ dst L[i.val] := hloop L[i.val]
            rcases hst with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · rw [← hs, ← hd, if_pos rfl]
            · rw [← hs, ← hd, if_neg hne_sd]
              by_cases h1 : dst L[i.val] = v <;> by_cases h2 : src L[i.val] = v <;> simp [h1, h2]
          · simp [he]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hcollapse : ∀ i : Fin L.length,
            (∑ e : Fin m, if L[i.val] = e then
              ((if vs[i.val + 1]'(by omega) = v then (1 : ℤ) else 0) -
               (if vs[i.val]'(by omega) = v then (1 : ℤ) else 0)) else 0) =
            (if vs[i.val + 1]'(by omega) = v then (1 : ℤ) else 0) -
            (if vs[i.val]'(by omega) = v then (1 : ℤ) else 0) := by
          intro i; simp
        simp_rw [hcollapse]
        let q : ℕ → ℤ := fun j => if h : j < vs.length then (if vs[j] = v then 1 else 0) else 0
        have htele : ∑ i : Fin L.length,
            ((if vs[i.val + 1]'(by omega) = v then (1 : ℤ) else 0) -
             (if vs[i.val]'(by omega) = v then (1 : ℤ) else 0)) =
            ∑ j ∈ Finset.range L.length, (q (j + 1) - q j) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => q (j + 1) - q j) L.length]
          apply Finset.sum_congr rfl
          intro i _
          simp [q, show i.val < vs.length by omega, show i.val + 1 < vs.length by omega]
        rw [htele, Finset.sum_range_sub]
        have hv0_eq : vs[0]'(by omega) = vs[L.length]'(by omega) := by
          have hvne : vs ≠ [] := by intro h; simp [h] at hvlen
          have hfirst : vs.head? = some (vs[0]'(by omega)) := by
            cases vs with | nil => exact absurd rfl hvne | cons _ _ => rfl
          have hlast : vs.getLast? = some (vs[L.length]'(by omega)) := by
            rw [List.getLast?_eq_getElem?]; simp [hvlen]
          rw [hfirst, hlast] at hclosed
          exact Option.some.inj hclosed
        simp [q, show 0 < vs.length by omega, show L.length < vs.length by omega, hv0_eq]
      have hL_even : ∀ v : Fin n, Even (L.toFinset.filter fun e => src e = v ∨ dst e = v).card := by
        intro v
        have h1 : (L.toFinset.filter fun e => src e = v ∨ dst e = v).card =
            ∑ i : Fin L.length, ((if vs[i.val]'(by omega) = v then 1 else 0) +
              (if vs[i.val + 1]'(by omega) = v then 1 else 0)) := by
          have ha1 : (L.toFinset.filter fun e => src e = v ∨ dst e = v).card =
              ∑ e ∈ L.toFinset, if src e = v ∨ dst e = v then 1 else 0 := by simp [Finset.sum_boole]
          rw [ha1]
          have ha2 : ∑ e ∈ L.toFinset, (if src e = v ∨ dst e = v then (1 : ℕ) else 0) =
              ∑ i : Fin L.length, if src L[i.val] = v ∨ dst L[i.val] = v then 1 else 0 := by
            symm
            apply Finset.sum_nbij (fun i : Fin L.length => L[i.val])
            · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem _)
            · intro i _ j _ hij; exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hij)
            · intro e he
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
              exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
            · intro i _; rfl
          rw [ha2]
          apply Finset.sum_congr rfl
          intro i _
          have hst := hstep i.val i.isLt (by omega) (by omega)
          dsimp only at hst
          have hne_sd := hloop L[i.val]
          rcases hst with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · rw [← hs, ← hd]
            by_cases h1' : src L[i.val] = v <;> by_cases h2' : dst L[i.val] = v
            · exact absurd (h1'.trans h2'.symm) hne_sd
            · simp [h1', h2']
            · simp [h1', h2']
            · simp [h1', h2']
          · rw [← hs, ← hd]
            by_cases h1' : dst L[i.val] = v <;> by_cases h2' : src L[i.val] = v
            · exact absurd (h2'.trans h1'.symm) hne_sd
            · simp [h1', h2']
            · simp [h1', h2']
            · simp [h1', h2']
        rw [h1, Finset.sum_add_distrib]
        let f : ℕ → ℕ := fun j => if h : j < vs.length then (if vs[j] = v then 1 else 0) else 0
        have hs1 : ∑ i : Fin L.length, (if vs[i.val]'(by omega) = v then 1 else 0) =
            ∑ j ∈ Finset.range L.length, f j := by
          rw [← Fin.sum_univ_eq_sum_range f L.length]
          apply Finset.sum_congr rfl; intro i _
          simp [f, show i.val < vs.length by omega]
        have hs2 : ∑ i : Fin L.length, (if vs[i.val + 1]'(by omega) = v then 1 else 0) =
            ∑ j ∈ Finset.range L.length, f (j + 1) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) L.length]
          apply Finset.sum_congr rfl; intro i _
          simp [f, show i.val + 1 < vs.length by omega]
        rw [hs1, hs2]
        have hshift : ∑ j ∈ Finset.range L.length, f (j + 1) + f 0 =
            ∑ j ∈ Finset.range L.length, f j + f L.length := by
          have hA := Finset.sum_range_succ' f L.length
          have hB := Finset.sum_range_succ f L.length
          omega
        have hv0_eq : vs[0]'(by omega) = vs[L.length]'(by omega) := by
          have hvne : vs ≠ [] := by intro h; simp [h] at hvlen
          have hfirst : vs.head? = some (vs[0]'(by omega)) := by
            cases vs with | nil => exact absurd rfl hvne | cons _ _ => rfl
          have hlast : vs.getLast? = some (vs[L.length]'(by omega)) := by
            rw [List.getLast?_eq_getElem?]; simp [hvlen]
          rw [hfirst, hlast] at hclosed
          exact Option.some.inj hclosed
        have hfeq : f 0 = f L.length := by
          simp [f, show 0 < vs.length by omega, show L.length < vs.length by omega, hv0_eq]
        refine ⟨∑ j ∈ Finset.range L.length, f j, ?_⟩
        omega
      let A' : Finset (Fin m) := A \ L.toFinset
      have hLsub' : L.toFinset ⊆ A := fun e he => hLsub e (List.mem_toFinset.mp he)
      have hcard_lt : A'.card < k := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub', List.toFinset_card_of_nodup hnod]
        have hle : L.length ≤ A.card := by
          rw [← List.toFinset_card_of_nodup hnod]; exact Finset.card_le_card hLsub'
        omega
      have hA'_even : ∀ v : Fin n, Even (A'.filter fun e => src e = v ∨ dst e = v).card := by
        intro v
        have hsub_v : (L.toFinset.filter fun e => src e = v ∨ dst e = v) ⊆
            (A.filter fun e => src e = v ∨ dst e = v) := fun e he => by
          rw [mem_filter] at he ⊢; exact ⟨hLsub' he.1, he.2⟩
        have hfilt_eq : (A'.filter fun e => src e = v ∨ dst e = v) =
            (A.filter fun e => src e = v ∨ dst e = v) \
            (L.toFinset.filter fun e => src e = v ∨ dst e = v) := by
          ext e; simp only [A', mem_filter, mem_sdiff]; tauto
        rw [hfilt_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_v]
        rcases heven v with ⟨t, ht⟩
        rcases hL_even v with ⟨s, hs⟩
        have hle := Finset.card_le_card hsub_v
        refine ⟨t - s, ?_⟩
        omega
      obtain ⟨f', hf'0, hf'1, hf'bal⟩ := ih A'.card hcard_lt A' rfl hA'_even
      refine ⟨fun e => f' e + g e, ?_, ?_, ?_⟩
      · intro e he
        dsimp only
        rw [hf'0 e (by simp [A', he]), hg_out e (fun hL => he (hLsub e hL)), add_zero]
      · intro e he
        dsimp only
        by_cases heL : e ∈ L
        · rw [hf'0 e (by simp [A', heL]), zero_add]; exact hg_in e heL
        · rw [hg_out e heL, add_zero]; exact hf'1 e (by simp [A', he, heL])
      · intro v
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf'bal v, hg_bal v]

private lemma int4flow_of_k4flow {n m : ℕ} (src dst : Fin m → Fin n) (hloop : IsLoopless src dst)
    (h : HasK4Flow src dst) :
    ∃ f : Fin m → ℤ,
      (∀ e, 0 < |f e| ∧ |f e| < 4) ∧
      ∀ v : Fin n,
        (∑ e ∈ univ.filter (fun e => dst e = v), f e) =
        (∑ e ∈ univ.filter (fun e => src e = v), f e) := by
  obtain ⟨g, hg0, hgbal⟩ := h
  have ha : ∀ v : Fin n, (∑ e ∈ univ.filter (fun e => src e = v ∨ dst e = v), (g e).1) = 0 := by
    intro v
    have := congrArg Prod.fst (hgbal v)
    simpa [Prod.fst_sum] using this
  have hb : ∀ v : Fin n, (∑ e ∈ univ.filter (fun e => src e = v ∨ dst e = v), (g e).2) = 0 := by
    intro v
    have := congrArg Prod.snd (hgbal v)
    simpa [Prod.snd_sum] using this
  obtain ⟨f₁, hf₁0, hf₁1, hf₁bal⟩ := exists_unit_int_flow src dst hloop (fun e => (g e).1) ha
  obtain ⟨f₂, hf₂0, hf₂1, hf₂bal⟩ := exists_unit_int_flow src dst hloop (fun e => (g e).2) hb
  refine ⟨fun e => 2 * f₁ e + f₂ e, ?_, ?_⟩
  · intro e
    dsimp only
    by_cases h1 : (g e).1 = 0
    · have h2 : (g e).2 ≠ 0 := by
        intro h2; apply hg0 e; exact Prod.ext h1 h2
      rw [hf₁0 e h1]
      rcases hf₂1 e h2 with h2' | h2' <;> simp [h2']
    · rcases hf₁1 e h1 with h1' | h1'
      · by_cases h2 : (g e).2 = 0
        · rw [h1', hf₂0 e h2]; norm_num
        · rcases hf₂1 e h2 with h2' | h2' <;> simp [h1', h2']
      · by_cases h2 : (g e).2 = 0
        · rw [h1', hf₂0 e h2]; norm_num
        · rcases hf₂1 e h2 with h2' | h2' <;> simp [h1', h2']
  · intro v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf₁bal v, hf₂bal v]

/- Section 5a: Contraction, restriction, and structural K4-flow reductions -/

def incEdges {n m : ℕ} (src dst : Fin m → Fin n) (v : Fin n) : Finset (Fin m) :=
  univ.filter fun e => src e = v ∨ dst e = v

def IsSimple {n m : ℕ} (src dst : Fin m → Fin n) : Prop :=
  ∀ e₁ e₂ : Fin m, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂

private lemma not_isPetersen_of_lt {n m : ℕ} {src dst : Fin m → Fin n} (hn : n < 10) :
    ¬ IsPetersen src dst := by
  rintro ⟨eV, -, -⟩
  have h := Fintype.card_congr eV
  simp at h
  omega

/-- Contract a nonempty subset `T` of vertices into a single vertex, deleting all edges with
both endpoints in `T`. Preserves looplessness and bridgelessness, and lifts a K4-flow on the
contracted graph back to a partial flow on the edges outside `T` whose cut-sum across `T` is 0. -/
private lemma contractSet_exists {n m : ℕ} (src dst : Fin m → Fin n)
    (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (T : Finset (Fin n)) (_hT_ne : T.Nonempty) :
    ∃ (n' m' : ℕ) (src' dst' : Fin m' → Fin n'),
      n' + T.card = n + 1 ∧ m' ≤ m ∧
      ((∃ e, src e ∈ T ∧ dst e ∈ T) → m' < m) ∧
      IsLoopless src' dst' ∧ IsBridgeless src' dst' ∧
      (HasK4Flow src' dst' →
        ∃ g : Fin m → K4,
          (∀ e, ¬(src e ∈ T ∧ dst e ∈ T) → g e ≠ 0) ∧
          (∀ v, v ∉ T → (∑ e ∈ incEdges src dst v, g e) = 0) ∧
          (∑ e ∈ cutEdges src dst T, g e) = 0) := by
  classical
  let V' := Option {v : Fin n // v ∉ T}
  let E' := {e : Fin m // ¬(src e ∈ T ∧ dst e ∈ T)}
  let eV : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let eE : E' ≃ Fin (Fintype.card E') := Fintype.equivFin E'
  let π : Fin n → V' := fun v => if h : v ∈ T then none else some ⟨v, h⟩
  let src' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e' => eV (π (src (eE.symm e').1))
  let dst' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e' => eV (π (dst (eE.symm e').1))
  have hn' : Fintype.card V' + T.card = n + 1 := by
    have h1 : Fintype.card V' = Fintype.card {v : Fin n // v ∉ T} + 1 := Fintype.card_option
    have h2 : Fintype.card {v : Fin n // v ∉ T} = Tᶜ.card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun ⟨v, hv⟩ => ⟨v, mem_compl.mpr hv⟩,
              invFun := fun ⟨v, hv⟩ => ⟨v, mem_compl.mp hv⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h3 : T.card + Tᶜ.card = n := by simp
    omega
  have hm'_le : Fintype.card E' ≤ m :=
    (Fintype.card_subtype_le (fun e : Fin m => ¬(src e ∈ T ∧ dst e ∈ T))).trans (by simp)
  have hm'_lt : (∃ e, src e ∈ T ∧ dst e ∈ T) → Fintype.card E' < m := by
    rintro ⟨e₀, he₀⟩
    have h1 : Fintype.card E' = (univ.filter fun e : Fin m => ¬(src e ∈ T ∧ dst e ∈ T)).card :=
      Fintype.card_subtype _
    rw [h1]
    have hss : (univ.filter fun e : Fin m => ¬(src e ∈ T ∧ dst e ∈ T)) ⊂ univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun heq => ?_⟩
      have : e₀ ∈ univ.filter (fun e : Fin m => ¬(src e ∈ T ∧ dst e ∈ T)) := by rw [heq]; simp
      simp [he₀] at this
    simpa using Finset.card_lt_card hss
  have hloop' : IsLoopless src' dst' := by
    intro e' heq
    have hπ : π (src (eE.symm e').1) = π (dst (eE.symm e').1) := eV.injective heq
    set e := (eE.symm e').1
    have hnot : ¬(src e ∈ T ∧ dst e ∈ T) := (eE.symm e').2
    by_cases hs : src e ∈ T <;> by_cases hd : dst e ∈ T
    · exact hnot ⟨hs, hd⟩
    · simp [π, hs, hd] at hπ
    · simp [π, hs, hd] at hπ
    · simp only [π, hs, hd, ↓reduceDIte] at hπ
      exact hloop e (congrArg Subtype.val (Option.some.inj hπ))
  have hb' : IsBridgeless src' dst' := by
    rw [isBridgeless_iff_cut]
    intro S'
    let S : Finset (Fin n) := univ.filter fun v => eV (π v) ∈ S'
    have hcard_eq : (cutEdges src' dst' S').card = (cutEdges src dst S).card := by
      apply Finset.card_bij (fun e' _ => (eE.symm e').1)
      · intro e' he'
        rw [mem_cutEdges] at he' ⊢
        simpa [S, src', dst'] using he'
      · intro e₁ _ e₂ _ heq
        apply eE.symm.injective
        exact Subtype.ext heq
      · intro e he
        rw [mem_cutEdges] at he
        have hnot : ¬(src e ∈ T ∧ dst e ∈ T) := by
          rintro ⟨hs, hd⟩
          have hπeq : π (src e) = π (dst e) := by simp [π, hs, hd]
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [S, hπeq] at h1 h2; exact h2 h1
          · simp [S, hπeq] at h1 h2; exact h2 h1
        refine ⟨eE ⟨e, hnot⟩, ?_, by simp⟩
        rw [mem_cutEdges]
        simpa [S, src', dst'] using he
    rw [hcard_eq]
    exact (isBridgeless_iff_cut src dst).mp hb S
  refine ⟨Fintype.card V', Fintype.card E', src', dst', hn', hm'_le, hm'_lt, hloop', hb', ?_⟩
  rintro ⟨f', hf'0, hf'bal⟩
  let g : Fin m → K4 := fun e => if h : ¬(src e ∈ T ∧ dst e ∈ T) then f' (eE ⟨e, h⟩) else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro e he; simp [g, he, hf'0]
  · intro v hv
    have hsum : (∑ e ∈ incEdges src dst v, g e) =
        ∑ e' ∈ univ.filter (fun e' => src' e' = eV (some ⟨v, hv⟩) ∨ dst' e' = eV (some ⟨v, hv⟩)), f' e' := by
      apply Finset.sum_bij (fun e he => eE ⟨e, by
        rw [incEdges, mem_filter] at he
        rintro ⟨hs, hd⟩; rcases he.2 with rfl | rfl <;> exact hv (by assumption)⟩)
      · intro e he
        rw [incEdges, mem_filter] at he
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        dsimp only [src', dst']
        simp only [Equiv.symm_apply_apply]
        rcases he.2 with hs | hd
        · left; simp [π, hs, hv]
        · right; simp [π, hd, hv]
      · intro e₁ _ e₂ _ heq
        have := congrArg Subtype.val (eE.injective heq)
        exact this
      · intro e' he'
        rw [mem_filter] at he'
        refine ⟨(eE.symm e').1, ?_, by simp⟩
        rw [incEdges, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases he'.2 with hs | hd
        · have hπ := eV.injective hs
          by_cases hT : src (eE.symm e').1 ∈ T
          · simp [π, hT] at hπ
          · simp only [π, hT, ↓reduceDIte] at hπ
            left; exact congrArg Subtype.val (Option.some.inj hπ)
        · have hπ := eV.injective hd
          by_cases hT : dst (eE.symm e').1 ∈ T
          · simp [π, hT] at hπ
          · simp only [π, hT, ↓reduceDIte] at hπ
            right; exact congrArg Subtype.val (Option.some.inj hπ)
      · intro e he
        have hnot : ¬(src e ∈ T ∧ dst e ∈ T) := by
          rw [incEdges, mem_filter] at he
          rintro ⟨hs, hd⟩; rcases he.2 with rfl | rfl <;> exact hv (by assumption)
        dsimp only [g]; rw [dif_pos hnot]
    rw [hsum]
    exact hf'bal (eV (some ⟨v, hv⟩))
  · have hsum : (∑ e ∈ cutEdges src dst T, g e) =
        ∑ e' ∈ univ.filter (fun e' => src' e' = eV none ∨ dst' e' = eV none), f' e' := by
      apply Finset.sum_bij (fun e he => eE ⟨e, by
        rw [mem_cutEdges] at he; rintro ⟨hs, hd⟩; rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by assumption)⟩)
      · intro e he
        rw [mem_cutEdges] at he
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        dsimp only [src', dst']
        simp only [Equiv.symm_apply_apply]
        rcases he with ⟨hs, _⟩ | ⟨hd, _⟩
        · left; simp [π, hs]
        · right; simp [π, hd]
      · intro e₁ _ e₂ _ heq
        exact congrArg Subtype.val (eE.injective heq)
      · intro e' he'
        rw [mem_filter] at he'
        refine ⟨(eE.symm e').1, ?_, by simp⟩
        rw [mem_cutEdges]
        have hnot := (eE.symm e').2
        rcases he'.2 with hs | hd
        · have hπ := eV.injective hs
          by_cases hT : src (eE.symm e').1 ∈ T
          · left; exact ⟨hT, fun hd' => hnot ⟨hT, hd'⟩⟩
          · simp [π, hT] at hπ
        · have hπ := eV.injective hd
          by_cases hT : dst (eE.symm e').1 ∈ T
          · right; exact ⟨hT, fun hs' => hnot ⟨hs', hT⟩⟩
          · simp [π, hT] at hπ
      · intro e he
        have hnot : ¬(src e ∈ T ∧ dst e ∈ T) := by
          rw [mem_cutEdges] at he; rintro ⟨hs, hd⟩; rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by assumption)
        dsimp only [g]; rw [dif_pos hnot]
    rw [hsum]
    exact hf'bal (eV none)

/-- Restrict a multigraph to a vertex subset `V₀` and edge subset `E₀` contained in `V₀`. -/
private lemma restrictSet_exists {n m : ℕ} (src dst : Fin m → Fin n)
    (hloop : IsLoopless src dst)
    (V₀ : Finset (Fin n)) (E₀ : Finset (Fin m))
    (hE₀ : ∀ e ∈ E₀, src e ∈ V₀ ∧ dst e ∈ V₀)
    (hb₀ : ∀ X : Finset (Fin n), X ⊆ V₀ → (E₀ ∩ cutEdges src dst X).card ≠ 1) :
    ∃ (n' m' : ℕ) (src' dst' : Fin m' → Fin n'),
      n' = V₀.card ∧ m' = E₀.card ∧
      IsLoopless src' dst' ∧ IsBridgeless src' dst' ∧
      (HasK4Flow src' dst' →
        ∃ g : Fin m → K4,
          (∀ e ∈ E₀, g e ≠ 0) ∧
          (∀ e ∉ E₀, g e = 0) ∧
          ∀ v : Fin n, (∑ e ∈ incEdges src dst v ∩ E₀, g e) = 0) := by
  classical
  let eV : {v : Fin n // v ∈ V₀} ≃ Fin V₀.card :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe V₀))
  let eE : {e : Fin m // e ∈ E₀} ≃ Fin E₀.card :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe E₀))
  let src' : Fin E₀.card → Fin V₀.card :=
    fun e' => eV ⟨src (eE.symm e').1, (hE₀ _ (eE.symm e').2).1⟩
  let dst' : Fin E₀.card → Fin V₀.card :=
    fun e' => eV ⟨dst (eE.symm e').1, (hE₀ _ (eE.symm e').2).2⟩
  have hloop' : IsLoopless src' dst' := by
    intro e' heq
    have := congrArg Subtype.val (eV.injective heq)
    exact hloop (eE.symm e').1 this
  have hb' : IsBridgeless src' dst' := by
    rw [isBridgeless_iff_cut]
    intro S'
    let X : Finset (Fin n) := V₀.filter fun v => ∃ hv : v ∈ V₀, eV ⟨v, hv⟩ ∈ S'
    have hXsub : X ⊆ V₀ := filter_subset _ _
    have hmemX : ∀ v (hv : v ∈ V₀), v ∈ X ↔ eV ⟨v, hv⟩ ∈ S' := by
      intro v hv; simp [X, hv]
    have hcard_eq : (cutEdges src' dst' S').card = (E₀ ∩ cutEdges src dst X).card := by
      apply Finset.card_bij (fun e' _ => (eE.symm e').1)
      · intro e' he'
        rw [mem_cutEdges] at he'
        rw [mem_inter, mem_cutEdges]
        refine ⟨(eE.symm e').2, ?_⟩
        have hs := (hE₀ _ (eE.symm e').2).1
        have hd := (hE₀ _ (eE.symm e').2).2
        simpa [src', dst', hmemX _ hs, hmemX _ hd] using he'
      · intro e₁ _ e₂ _ heq
        exact eE.symm.injective (Subtype.ext heq)
      · intro e he
        rw [mem_inter, mem_cutEdges] at he
        refine ⟨eE ⟨e, he.1⟩, ?_, by simp⟩
        rw [mem_cutEdges]
        have hs := (hE₀ _ he.1).1
        have hd := (hE₀ _ he.1).2
        simpa [src', dst', hmemX _ hs, hmemX _ hd] using he.2
    rw [hcard_eq]
    exact hb₀ X hXsub
  refine ⟨V₀.card, E₀.card, src', dst', rfl, rfl, hloop', hb', ?_⟩
  rintro ⟨f', hf'0, hf'bal⟩
  let g : Fin m → K4 := fun e => if h : e ∈ E₀ then f' (eE ⟨e, h⟩) else 0
  refine ⟨g, fun e he => by simp [g, he, hf'0], fun e he => by simp [g, he], ?_⟩
  intro v
  by_cases hv : v ∈ V₀
  · have hsum : (∑ e ∈ incEdges src dst v ∩ E₀, g e) =
        ∑ e' ∈ univ.filter (fun e' => src' e' = eV ⟨v, hv⟩ ∨ dst' e' = eV ⟨v, hv⟩), f' e' := by
      apply Finset.sum_bij (fun e he => eE ⟨e, (mem_inter.mp he).2⟩)
      · intro e he
        rw [mem_inter, incEdges, mem_filter] at he
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        dsimp only [src', dst']
        simp only [Equiv.symm_apply_apply]
        rcases he.1.2 with hs | hd
        · left; congr 1; exact Subtype.ext hs
        · right; congr 1; exact Subtype.ext hd
      · intro e₁ _ e₂ _ heq
        exact congrArg Subtype.val (eE.injective heq)
      · intro e' he'
        rw [mem_filter] at he'
        refine ⟨(eE.symm e').1, ?_, by simp⟩
        rw [mem_inter, incEdges, mem_filter]
        refine ⟨⟨mem_univ _, ?_⟩, (eE.symm e').2⟩
        rcases he'.2 with hs | hd
        · left; exact congrArg Subtype.val (eV.injective hs)
        · right; exact congrArg Subtype.val (eV.injective hd)
      · intro e he
        simp [g, (mem_inter.mp he).2]
    rw [hsum]
    exact hf'bal (eV ⟨v, hv⟩)
  · apply Finset.sum_eq_zero
    intro e he
    rw [mem_inter, incEdges, mem_filter] at he
    exfalso
    have := hE₀ e he.2
    rcases he.1.2 with rfl | rfl
    · exact hv this.1
    · exact hv this.2

/-- Step 1: Disconnected reduction. -/
private lemma disconnected_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty)
    (hcut0 : cutEdges src dst S = ∅)
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  have hS_lt : S.card < n := by
    have h1 : S.card + Sᶜ.card = n := by simp
    have h2 : 0 < Sᶜ.card := Finset.card_pos.mpr hSc_ne
    omega
  have hSc_lt : Sᶜ.card < n := by
    have h1 : S.card + Sᶜ.card = n := by simp
    have h2 : 0 < S.card := Finset.card_pos.mpr hS_ne
    omega
  have hnocross : ∀ e, src e ∈ S ↔ dst e ∈ S := by
    intro e
    have hnot : e ∉ cutEdges src dst S := by rw [hcut0]; simp
    rw [mem_cutEdges] at hnot; tauto
  let E₁ : Finset (Fin m) := univ.filter fun e => src e ∈ S
  let E₂ : Finset (Fin m) := univ.filter fun e => src e ∉ S
  have h1 := restrictSet_exists src dst hloop S E₁
    (fun e he => by
      have hs : src e ∈ S := (mem_filter.mp he).2
      exact ⟨hs, (hnocross e).mp hs⟩)
    (fun X hX => by
      have heq : E₁ ∩ cutEdges src dst X = cutEdges src dst X := by
        ext e; simp only [E₁, mem_inter, mem_filter, mem_univ, true_and, mem_cutEdges]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          rcases h with ⟨hs, _⟩ | ⟨hd, _⟩
          · exact hX hs
          · exact (hnocross e).mpr (hX hd)
      rw [heq]; exact (isBridgeless_iff_cut src dst).mp hb X)
  obtain ⟨n₁, m₁, s₁, d₁, hn₁, hm₁, hl₁, hb₁, hflow₁⟩ := h1
  have hm₁_le : m₁ ≤ m := by rw [hm₁]; exact (Finset.card_le_univ E₁).trans (by simp)
  have hf₁_or := ih n₁ m₁ (by omega) (by omega) s₁ d₁ hl₁ hb₁
  have hf₁ : HasK4Flow s₁ d₁ := hf₁_or.resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₁, hg₁_in, hg₁_out, hg₁_bal⟩ := hflow₁ hf₁
  have h2 := restrictSet_exists src dst hloop Sᶜ E₂
    (fun e he => by
      have hs : src e ∉ S := (mem_filter.mp he).2
      exact ⟨mem_compl.mpr hs, mem_compl.mpr (mt (hnocross e).mpr hs)⟩)
    (fun X hX => by
      have heq : E₂ ∩ cutEdges src dst X = cutEdges src dst X := by
        ext e; simp only [E₂, mem_inter, mem_filter, mem_univ, true_and, mem_cutEdges]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          rcases h with ⟨hs, _⟩ | ⟨hd, _⟩
          · exact mem_compl.mp (hX hs)
          · exact mt (hnocross e).mp (mem_compl.mp (hX hd))
      rw [heq]; exact (isBridgeless_iff_cut src dst).mp hb X)
  obtain ⟨n₂, m₂, s₂, d₂, hn₂, hm₂, hl₂, hb₂, hflow₂⟩ := h2
  have hm₂_le : m₂ ≤ m := by rw [hm₂]; exact (Finset.card_le_univ E₂).trans (by simp)
  have hf₂_or := ih n₂ m₂ (by omega) (by omega) s₂ d₂ hl₂ hb₂
  have hf₂ : HasK4Flow s₂ d₂ := hf₂_or.resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₂, hg₂_in, hg₂_out, hg₂_bal⟩ := hflow₂ hf₂
  refine ⟨fun e => if src e ∈ S then g₁ e else g₂ e, ?_, ?_⟩
  · intro e
    by_cases hs : src e ∈ S
    · simp [hs, hg₁_in e (mem_filter.mpr ⟨mem_univ _, hs⟩)]
    · simp [hs, hg₂_in e (mem_filter.mpr ⟨mem_univ _, hs⟩)]
  · intro v
    by_cases hv : v ∈ S
    · have heq : incEdges src dst v = incEdges src dst v ∩ E₁ := by
        ext e; simp only [incEdges, E₁, mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · intro h; refine ⟨h, ?_⟩
          rcases h with rfl | rfl
          · exact hv
          · exact (hnocross e).mpr hv
        · exact fun h => h.1
      rw [← hg₁_bal v]
      change (∑ e ∈ incEdges src dst v, if src e ∈ S then g₁ e else g₂ e) = _
      conv_lhs => rw [heq]
      apply Finset.sum_congr rfl
      intro e he
      have hs : src e ∈ S := (mem_filter.mp (mem_inter.mp he).2).2
      simp [hs]
    · have heq : incEdges src dst v = incEdges src dst v ∩ E₂ := by
        ext e; simp only [incEdges, E₂, mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · intro h; refine ⟨h, ?_⟩
          rcases h with rfl | rfl
          · exact hv
          · exact mt (hnocross e).mp hv
        · exact fun h => h.1
      rw [← hg₂_bal v]
      change (∑ e ∈ incEdges src dst v, if src e ∈ S then g₁ e else g₂ e) = _
      conv_lhs => rw [heq]
      apply Finset.sum_congr rfl
      intro e he
      have hs : src e ∉ S := (mem_filter.mp (mem_inter.mp he).2).2
      simp [hs]

/-- Step 2: Parallel edges reduction via `contractSet {u, v}`. -/
private lemma parallel_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (e₁ e₂ : Fin m) (hne : e₁ ≠ e₂) (hpar : s(src e₁, dst e₁) = s(src e₂, dst e₂))
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  set u := src e₁
  set v := dst e₁
  have huv : u ≠ v := hloop e₁
  let T : Finset (Fin n) := {u, v}
  have hT_card : T.card = 2 := Finset.card_pair huv
  obtain ⟨n', m', s', d', hn', hm'_le, hm'_lt, hl', hb', hflow'⟩ :=
    contractSet_exists src dst hloop hb T ⟨u, by simp [T]⟩
  have hm' : m' < m := hm'_lt ⟨e₁, by simp [T, u, v]⟩
  have hf'_or := ih n' m' (by omega) (by omega) s' d' hl' hb'
  have hf' : HasK4Flow s' d' := hf'_or.resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g, hg0, hgbal, hgcut⟩ := hflow' hf'
  let P : Finset (Fin m) := univ.filter fun e => src e ∈ T ∧ dst e ∈ T
  have he₁P : e₁ ∈ P := by simp [P, T, u, v]
  have he₂P : e₂ ∈ P := by
    have h := Sym2.eq_iff.mp hpar
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [P, T, u, v, ← h1, ← h2]
  have hP_ge2 : 2 ≤ P.card := by
    have hsub : ({e₁, e₂} : Finset (Fin m)) ⊆ P := by
      intro e he; rcases mem_insert.mp he with rfl | h
      · exact he₁P
      · rw [mem_singleton.mp h]; exact he₂P
    calc 2 = ({e₁, e₂} : Finset (Fin m)).card := (Finset.card_pair hne).symm
      _ ≤ P.card := Finset.card_le_card hsub
  let xu : K4 := ∑ e ∈ incEdges src dst u \ P, g e
  obtain ⟨c, hc0, hcsum⟩ := exists_k4_sum hP_ge2 xu
  let eP : {e : Fin m // e ∈ P} ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let f : Fin m → K4 := fun e => if h : e ∈ P then c (eP ⟨e, h⟩) else g e
  have hP_sum : (∑ e ∈ P, f e) = xu := by
    rw [← hcsum]
    apply Finset.sum_bij (fun e he => eP ⟨e, he⟩)
    · intro _ _; exact mem_univ _
    · intro a _ b _ hab; exact congrArg Subtype.val (eP.injective hab)
    · intro i _; exact ⟨(eP.symm i).1, (eP.symm i).2, by simp⟩
    · intro e he; simp [f, he]
  have hP_sub_u : P ⊆ incEdges src dst u := by
    intro e he
    dsimp only [P] at he
    rw [mem_filter] at he
    rw [incEdges, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he.2.1 with h1 | h1
    · left; exact h1
    · have h1' : src e = v := mem_singleton.mp h1
      rcases mem_insert.mp he.2.2 with h2 | h2
      · right; exact h2
      · exact absurd (h1'.trans (mem_singleton.mp h2).symm) (hloop e)
  have hP_sub_v : P ⊆ incEdges src dst v := by
    intro e he
    dsimp only [P] at he
    rw [mem_filter] at he
    rw [incEdges, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he.2.1 with h1 | h1
    · rcases mem_insert.mp he.2.2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (hloop e)
      · right; exact mem_singleton.mp h2
    · left; exact mem_singleton.mp h1
  have hcut_eq : cutEdges src dst T = (incEdges src dst u \ P) ∪ (incEdges src dst v \ P) := by
    ext e
    simp only [mem_cutEdges, mem_union, mem_sdiff, incEdges, P, T, mem_filter, mem_univ, true_and,
      mem_insert, mem_singleton]
    constructor
    · rintro (⟨hs, hd⟩ | ⟨hd, hs⟩)
      · rcases hs with hs | hs
        · left; exact ⟨Or.inl hs, fun h => hd h.2⟩
        · right; exact ⟨Or.inl hs, fun h => hd h.2⟩
      · rcases hd with hd | hd
        · left; exact ⟨Or.inr hd, fun h => hs h.1⟩
        · right; exact ⟨Or.inr hd, fun h => hs h.1⟩
    · rintro (⟨hu, hnot⟩ | ⟨hv, hnot⟩)
      · rcases hu with hs | hd
        · left; exact ⟨Or.inl hs, fun h => hnot ⟨Or.inl hs, h⟩⟩
        · right; exact ⟨Or.inl hd, fun h => hnot ⟨h, Or.inl hd⟩⟩
      · rcases hv with hs | hd
        · left; exact ⟨Or.inr hs, fun h => hnot ⟨Or.inr hs, h⟩⟩
        · right; exact ⟨Or.inr hd, fun h => hnot ⟨h, Or.inr hd⟩⟩
  have hdisj_uv : Disjoint (incEdges src dst u \ P) (incEdges src dst v \ P) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_sdiff, incEdges, mem_filter] at h1 h2
    apply h1.2
    dsimp only [P]; rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rcases h1.1.2 with hs | hd
      · simp [T, hs]
      · rcases h2.1.2 with hs' | hd'
        · simp [T, hs']
        · exact absurd (hd.symm.trans hd') huv
    · rcases h1.1.2 with hs | hd
      · rcases h2.1.2 with hs' | hd'
        · exact absurd (hs.symm.trans hs') huv
        · simp [T, hd']
      · simp [T, hd]
  have hxv : (∑ e ∈ incEdges src dst v \ P, g e) = xu := by
    have hsum_cut : xu + (∑ e ∈ incEdges src dst v \ P, g e) = 0 := by
      dsimp only [xu]
      rw [← Finset.sum_union hdisj_uv, ← hcut_eq]
      exact hgcut
    exact (k4_eq_of_add_eq_zero hsum_cut).symm
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h : e ∈ P
    · simp [f, h, hc0]
    · simp [f, h]
      exact hg0 e (by simpa [P] using h)
  · intro w
    change (∑ e ∈ incEdges src dst w, f e) = 0
    by_cases hwu : w = u
    · subst hwu
      rw [← Finset.sum_sdiff hP_sub_u, hP_sum]
      have h1 : (∑ e ∈ incEdges src dst u \ P, f e) = xu := by
        apply Finset.sum_congr rfl
        intro e he; simp [f, (mem_sdiff.mp he).2]
      rw [h1, k4_add_self]
    · by_cases hwv : w = v
      · subst hwv
        rw [← Finset.sum_sdiff hP_sub_v, hP_sum]
        have h1 : (∑ e ∈ incEdges src dst v \ P, f e) = ∑ e ∈ incEdges src dst v \ P, g e := by
          apply Finset.sum_congr rfl
          intro e he; simp [f, (mem_sdiff.mp he).2]
        rw [h1, hxv, k4_add_self]
      · have hwT : w ∉ T := by simp [T, hwu, hwv]
        have h1 : (∑ e ∈ incEdges src dst w, f e) = ∑ e ∈ incEdges src dst w, g e := by
          apply Finset.sum_congr rfl
          intro e he
          have hnP : e ∉ P := by
            intro heP
            rw [incEdges, mem_filter] at he
            dsimp only [P] at heP; rw [mem_filter] at heP
            rcases he.2 with rfl | rfl
            · exact hwT heP.2.1
            · exact hwT heP.2.2
          simp [f, hnP]
        rw [h1]
        exact hgbal w hwT

/-- Step 3: Degree-2 vertex reduction (in a simple graph) via `contractSet {u, v}`. -/
private lemma deg2_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (hsimp : IsSimple src dst)
    (v : Fin n) (hdeg2 : (incEdges src dst v).card = 2)
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  obtain ⟨e₁, e₂, hne12, hincv⟩ := Finset.card_eq_two.mp hdeg2
  have he₁_inc : src e₁ = v ∨ dst e₁ = v := by
    have h : e₁ ∈ incEdges src dst v := by rw [hincv]; simp
    exact (mem_filter.mp h).2
  have he₂_inc : src e₂ = v ∨ dst e₂ = v := by
    have h : e₂ ∈ incEdges src dst v := by rw [hincv]; simp
    exact (mem_filter.mp h).2
  let u : Fin n := if src e₁ = v then dst e₁ else src e₁
  let w : Fin n := if src e₂ = v then dst e₂ else src e₂
  have hu_ne : u ≠ v := by
    dsimp only [u]; split_ifs with h
    · exact (h ▸ hloop e₁).symm
    · exact h
  have hw_ne : w ≠ v := by
    dsimp only [w]; split_ifs with h
    · exact (h ▸ hloop e₂).symm
    · exact h
  have he₁_pair : s(src e₁, dst e₁) = s(v, u) := by
    dsimp only [u]; split_ifs with h
    · rw [h]
    · rw [he₁_inc.resolve_left h, Sym2.eq_swap]
  have he₂_pair : s(src e₂, dst e₂) = s(v, w) := by
    dsimp only [w]; split_ifs with h
    · rw [h]
    · rw [he₂_inc.resolve_left h, Sym2.eq_swap]
  have huw : u ≠ w := by
    intro h
    rw [h] at he₁_pair
    exact hne12 (hsimp e₁ e₂ (he₁_pair.trans he₂_pair.symm))
  let T : Finset (Fin n) := {u, v}
  have hT_card : T.card = 2 := Finset.card_pair hu_ne
  have he₁_inT : src e₁ ∈ T ∧ dst e₁ ∈ T := by
    have h := Sym2.eq_iff.mp he₁_pair
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [T, h1, h2]
  have honly : ∀ e, src e ∈ T ∧ dst e ∈ T → e = e₁ := by
    intro e ⟨hs, hd⟩
    apply hsimp e e₁
    rw [he₁_pair]
    rcases mem_insert.mp hs with h1 | h1 <;> rcases mem_insert.mp hd with h2 | h2
    · exact absurd (h1.trans h2.symm) (hloop e)
    · rw [h1, mem_singleton.mp h2, Sym2.eq_swap]
    · rw [mem_singleton.mp h1, h2]
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) (hloop e)
  obtain ⟨n', m', s', d', hn', hm'_le, hm'_lt, hl', hb', hflow'⟩ :=
    contractSet_exists src dst hloop hb T ⟨u, by simp [T]⟩
  have hm' : m' < m := hm'_lt ⟨e₁, he₁_inT⟩
  have hf'_or := ih n' m' (by omega) (by omega) s' d' hl' hb'
  have hf' : HasK4Flow s' d' := hf'_or.resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g, hg0, hgbal, hgcut⟩ := hflow' hf'
  have he₂_notT : ¬(src e₂ ∈ T ∧ dst e₂ ∈ T) := fun h => hne12 (honly e₂ h).symm
  let f : Fin m → K4 := fun e => if e = e₁ then g e₂ else g e
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h : e = e₁
    · simp [f, h, hg0 e₂ he₂_notT]
    · simp [f, h]
      exact hg0 e (fun hT => h (honly e hT))
  · intro x
    change (∑ e ∈ incEdges src dst x, f e) = 0
    by_cases hxv : x = v
    · subst hxv
      rw [hincv, Finset.sum_pair hne12]
      simp [f, k4_add_self]
    · by_cases hxu : x = u
      · subst hxu
        have he₁_inc_u : e₁ ∈ incEdges src dst u := by
          rw [incEdges, mem_filter]
          have h := Sym2.eq_iff.mp he₁_pair
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp [h2]
          · simp [h1]
        have he₂_not_u : e₂ ∉ incEdges src dst u := by
          rw [incEdges, mem_filter]; rintro ⟨_, h⟩
          have h2 := Sym2.eq_iff.mp he₂_pair
          rcases h2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases h with h' | h'
          · exact hu_ne (h'.symm.trans hs)
          · exact huw (h'.symm.trans hd)
          · exact huw (h'.symm.trans hs)
          · exact hu_ne (h'.symm.trans hd)
        have hcut_eq : cutEdges src dst T = insert e₂ (incEdges src dst u \ {e₁}) := by
          ext e
          simp only [mem_cutEdges, mem_insert, mem_sdiff, mem_singleton, incEdges, T,
            mem_filter, mem_univ, true_and]
          constructor
          · intro h
            by_cases hev : src e = v ∨ dst e = v
            · have he_in : e ∈ incEdges src dst v := by simp [incEdges, hev]
              rw [hincv] at he_in
              rcases mem_insert.mp he_in with rfl | h2
              · exfalso
                rcases h with ⟨_, hn⟩ | ⟨_, hn⟩
                · exact hn (by simpa [T] using he₁_inT.2)
                · exact hn (by simpa [T] using he₁_inT.1)
              · left; exact mem_singleton.mp h2
            · right
              push Not at hev
              refine ⟨?_, fun he1 => by subst he1; rcases he₁_inc with hs | hd; exact hev.1 hs; exact hev.2 hd⟩
              rcases h with ⟨hs, _⟩ | ⟨hd, _⟩
              · left; exact hs.resolve_right hev.1
              · right; exact hd.resolve_right hev.2
          · rintro (rfl | ⟨hu_e, hne1⟩)
            · have h2 := Sym2.eq_iff.mp he₂_pair
              rcases h2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
              · left; exact ⟨Or.inr hs, by push Not; exact ⟨hd ▸ huw.symm, hd ▸ hw_ne⟩⟩
              · right; exact ⟨Or.inr hd, by push Not; exact ⟨hs ▸ huw.symm, hs ▸ hw_ne⟩⟩
            · have hnotT : ¬(src e ∈ T ∧ dst e ∈ T) := fun hT => hne1 (honly e hT)
              rcases hu_e with hs | hd
              · left; exact ⟨Or.inl hs, fun hdT => hnotT ⟨by simp [T, hs], by simpa [T] using hdT⟩⟩
              · right; exact ⟨Or.inl hd, fun hsT => hnotT ⟨by simpa [T] using hsT, by simp [T, hd]⟩⟩
        rw [hcut_eq, Finset.sum_insert (fun h => he₂_not_u (mem_sdiff.mp h).1)] at hgcut
        rw [← Finset.add_sum_erase _ _ he₁_inc_u]
        have herase : (incEdges src dst u).erase e₁ = incEdges src dst u \ {e₁} := by
          ext e; simp [and_comm]
        rw [herase]
        have hsum_eq : (∑ e ∈ incEdges src dst u \ {e₁}, f e) =
            ∑ e ∈ incEdges src dst u \ {e₁}, g e := by
          apply Finset.sum_congr rfl
          intro e he
          have hne : e ≠ e₁ := by simpa using (mem_sdiff.mp he).2
          simp [f, hne]
        rw [hsum_eq]
        simpa [f] using hgcut
      · have hxT : x ∉ T := by simp [T, hxu, hxv]
        have h1 : (∑ e ∈ incEdges src dst x, f e) = ∑ e ∈ incEdges src dst x, g e := by
          apply Finset.sum_congr rfl
          intro e he
          have hne1 : e ≠ e₁ := by
            rintro rfl
            rw [incEdges, mem_filter] at he
            rcases he.2 with rfl | rfl
            · exact hxT he₁_inT.1
            · exact hxT he₁_inT.2
          simp [f, hne1]
        rw [h1]
        exact hgbal x hxT

/-- Step 4: Cut-vertex reduction via `restrictSet`. -/
private lemma cutVertex_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (v : Fin n) (A : Finset (Fin n)) (hvA : v ∉ A) (hA_ne : A.Nonempty)
    (hB_ne : (univ \ insert v A).Nonempty)
    (hsep : ∀ e, ¬((src e ∈ A ∧ dst e ∈ univ \ insert v A) ∨
                   (dst e ∈ A ∧ src e ∈ univ \ insert v A)))
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  let B : Finset (Fin n) := univ \ insert v A
  let V₁ : Finset (Fin n) := insert v A
  let V₂ : Finset (Fin n) := insert v B
  let E₁ : Finset (Fin m) := univ.filter fun e => src e ∈ A ∨ dst e ∈ A
  let E₂ : Finset (Fin m) := univ.filter fun e => ¬(src e ∈ A ∨ dst e ∈ A)
  have hV₁_lt : V₁.card < n := by
    have hss : V₁ ⊂ univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun heq => ?_⟩
      obtain ⟨b, hbB⟩ := hB_ne
      have hbV₁ : b ∈ V₁ := heq ▸ mem_univ b
      exact (mem_sdiff.mp hbB).2 hbV₁
    simpa using Finset.card_lt_card hss
  have hV₂_lt : V₂.card < n := by
    have hss : V₂ ⊂ univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun heq => ?_⟩
      obtain ⟨a, haA⟩ := hA_ne
      have haV₂ : a ∈ V₂ := heq ▸ mem_univ a
      rcases mem_insert.mp haV₂ with rfl | haB
      · exact hvA haA
      · exact (mem_sdiff.mp haB).2 (mem_insert_of_mem haA)
    simpa using Finset.card_lt_card hss
  have hE₁_in : ∀ e ∈ E₁, src e ∈ V₁ ∧ dst e ∈ V₁ := by
    intro e he
    have h := (mem_filter.mp he).2
    have hne := hsep e
    by_cases hs : src e ∈ V₁ <;> by_cases hd : dst e ∈ V₁
    · exact ⟨hs, hd⟩
    · exfalso
      have hdB : dst e ∈ B := mem_sdiff.mpr ⟨mem_univ _, hd⟩
      rcases h with hsA | hdA
      · exact hne (Or.inl ⟨hsA, hdB⟩)
      · exact hd (mem_insert_of_mem hdA)
    · exfalso
      have hsB : src e ∈ B := mem_sdiff.mpr ⟨mem_univ _, hs⟩
      rcases h with hsA | hdA
      · exact hs (mem_insert_of_mem hsA)
      · exact hne (Or.inr ⟨hdA, hsB⟩)
    · exfalso
      rcases h with hsA | hdA
      · exact hs (mem_insert_of_mem hsA)
      · exact hd (mem_insert_of_mem hdA)
  have hE₂_in : ∀ e ∈ E₂, src e ∈ V₂ ∧ dst e ∈ V₂ := by
    intro e he
    have h := (mem_filter.mp he).2
    push Not at h
    constructor
    · by_cases hsv : src e = v
      · exact hsv ▸ mem_insert_self v B
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hsv, h.1]⟩)
    · by_cases hdv : dst e = v
      · exact hdv ▸ mem_insert_self v B
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hdv, h.2]⟩)
  have hb₁_aux : ∀ X : Finset (Fin n), X ⊆ V₁ → (E₁ ∩ cutEdges src dst X).card ≠ 1 := by
    intro X hX
    have hcut_sub : ∀ Y : Finset (Fin n), Y ⊆ A → E₁ ∩ cutEdges src dst Y = cutEdges src dst Y := by
      intro Y hY
      ext e; simp only [E₁, mem_inter, mem_filter, mem_univ, true_and, mem_cutEdges]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rcases h with ⟨hs, _⟩ | ⟨hd, _⟩
        · exact Or.inl (hY hs)
        · exact Or.inr (hY hd)
    by_cases hvX : v ∈ X
    · let Y := V₁ \ X
      have hYA : Y ⊆ A := by
        intro x hx
        rcases mem_insert.mp (mem_sdiff.mp hx).1 with rfl | hxA
        · exact absurd hvX (mem_sdiff.mp hx).2
        · exact hxA
      have heq : E₁ ∩ cutEdges src dst X = E₁ ∩ cutEdges src dst Y := by
        ext e; simp only [mem_inter, mem_cutEdges]
        constructor
        · rintro ⟨he1, h⟩
          have ⟨hs, hd⟩ := hE₁_in e he1
          refine ⟨he1, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨mem_sdiff.mpr ⟨hd, h2⟩, fun hx => (mem_sdiff.mp hx).2 h1⟩
          · left; exact ⟨mem_sdiff.mpr ⟨hs, h2⟩, fun hx => (mem_sdiff.mp hx).2 h1⟩
        · rintro ⟨he1, h⟩
          have ⟨hs, hd⟩ := hE₁_in e he1
          refine ⟨he1, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨by by_contra h'; exact h2 (mem_sdiff.mpr ⟨hd, h'⟩), (mem_sdiff.mp h1).2⟩
          · left; exact ⟨by by_contra h'; exact h2 (mem_sdiff.mpr ⟨hs, h'⟩), (mem_sdiff.mp h1).2⟩
      rw [heq, hcut_sub Y hYA]
      exact (isBridgeless_iff_cut src dst).mp hb Y
    · have hXA : X ⊆ A := by
        intro x hx
        rcases mem_insert.mp (hX hx) with rfl | hxA
        · exact absurd hx hvX
        · exact hxA
      rw [hcut_sub X hXA]
      exact (isBridgeless_iff_cut src dst).mp hb X
  have hb₂_aux : ∀ X : Finset (Fin n), X ⊆ V₂ → (E₂ ∩ cutEdges src dst X).card ≠ 1 := by
    intro X hX
    have hcut_sub : ∀ Y : Finset (Fin n), Y ⊆ B → E₂ ∩ cutEdges src dst Y = cutEdges src dst Y := by
      intro Y hY
      ext e; simp only [E₂, mem_inter, mem_filter, mem_univ, true_and, mem_cutEdges]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rintro (hsA | hdA)
        · rcases h with ⟨hsY, _⟩ | ⟨hdY, _⟩
          · exact (mem_sdiff.mp (hY hsY)).2 (mem_insert_of_mem hsA)
          · exact hsep e (Or.inl ⟨hsA, hY hdY⟩)
        · rcases h with ⟨hsY, _⟩ | ⟨hdY, _⟩
          · exact hsep e (Or.inr ⟨hdA, hY hsY⟩)
          · exact (mem_sdiff.mp (hY hdY)).2 (mem_insert_of_mem hdA)
    by_cases hvX : v ∈ X
    · let Y := V₂ \ X
      have hYB : Y ⊆ B := by
        intro x hx
        rcases mem_insert.mp (mem_sdiff.mp hx).1 with rfl | hxB
        · exact absurd hvX (mem_sdiff.mp hx).2
        · exact hxB
      have heq : E₂ ∩ cutEdges src dst X = E₂ ∩ cutEdges src dst Y := by
        ext e; simp only [mem_inter, mem_cutEdges]
        constructor
        · rintro ⟨he2, h⟩
          have ⟨hs, hd⟩ := hE₂_in e he2
          refine ⟨he2, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨mem_sdiff.mpr ⟨hd, h2⟩, fun hx => (mem_sdiff.mp hx).2 h1⟩
          · left; exact ⟨mem_sdiff.mpr ⟨hs, h2⟩, fun hx => (mem_sdiff.mp hx).2 h1⟩
        · rintro ⟨he2, h⟩
          have ⟨hs, hd⟩ := hE₂_in e he2
          refine ⟨he2, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨by by_contra h'; exact h2 (mem_sdiff.mpr ⟨hd, h'⟩), (mem_sdiff.mp h1).2⟩
          · left; exact ⟨by by_contra h'; exact h2 (mem_sdiff.mpr ⟨hs, h'⟩), (mem_sdiff.mp h1).2⟩
      rw [heq, hcut_sub Y hYB]
      exact (isBridgeless_iff_cut src dst).mp hb Y
    · have hXB : X ⊆ B := by
        intro x hx
        rcases mem_insert.mp (hX hx) with rfl | hxB
        · exact absurd hx hvX
        · exact hxB
      rw [hcut_sub X hXB]
      exact (isBridgeless_iff_cut src dst).mp hb X
  obtain ⟨n₁, m₁, s₁, d₁, hn₁, hm₁, hl₁, hb₁, hflow₁⟩ :=
    restrictSet_exists src dst hloop V₁ E₁ hE₁_in hb₁_aux
  have hm₁_le : m₁ ≤ m := by rw [hm₁]; exact (Finset.card_le_univ E₁).trans (by simp)
  have hf₁ : HasK4Flow s₁ d₁ :=
    (ih n₁ m₁ (by omega) (by omega) s₁ d₁ hl₁ hb₁).resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₁, hg₁_in, hg₁_out, hg₁_bal⟩ := hflow₁ hf₁
  obtain ⟨n₂, m₂, s₂, d₂, hn₂, hm₂, hl₂, hb₂, hflow₂⟩ :=
    restrictSet_exists src dst hloop V₂ E₂ hE₂_in hb₂_aux
  have hm₂_le : m₂ ≤ m := by rw [hm₂]; exact (Finset.card_le_univ E₂).trans (by simp)
  have hf₂ : HasK4Flow s₂ d₂ :=
    (ih n₂ m₂ (by omega) (by omega) s₂ d₂ hl₂ hb₂).resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₂, hg₂_in, hg₂_out, hg₂_bal⟩ := hflow₂ hf₂
  refine ⟨fun e => if e ∈ E₁ then g₁ e else g₂ e, ?_, ?_⟩
  · intro e
    by_cases h : e ∈ E₁
    · simp [h, hg₁_in e h]
    · simp [h]
      exact hg₂_in e (mem_filter.mpr ⟨mem_univ _, by simpa [E₁] using h⟩)
  · intro x
    change (∑ e ∈ incEdges src dst x, if e ∈ E₁ then g₁ e else g₂ e) = 0
    have hdisj : Disjoint (incEdges src dst x ∩ E₁) (incEdges src dst x ∩ E₂) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have a1 := (mem_filter.mp (mem_inter.mp h1).2).2
      have a2 := (mem_filter.mp (mem_inter.mp h2).2).2
      exact a2 a1
    have hunion : incEdges src dst x = (incEdges src dst x ∩ E₁) ∪ (incEdges src dst x ∩ E₂) := by
      ext e; simp only [mem_union, mem_inter, E₁, E₂, mem_filter, mem_univ, true_and]; tauto
    rw [hunion, Finset.sum_union hdisj]
    have hsum1 : (∑ e ∈ incEdges src dst x ∩ E₁, if e ∈ E₁ then g₁ e else g₂ e) = 0 := by
      rw [← hg₁_bal x]
      apply Finset.sum_congr rfl
      intro e he; simp [(mem_inter.mp he).2]
    have hsum2 : (∑ e ∈ incEdges src dst x ∩ E₂, if e ∈ E₁ then g₁ e else g₂ e) = 0 := by
      rw [← hg₂_bal x]
      apply Finset.sum_congr rfl
      intro e he
      have hn : e ∉ E₁ := by
        have h2 := (mem_filter.mp (mem_inter.mp he).2).2
        simp [E₁, h2]
      simp [hn]
    rw [hsum1, hsum2, add_zero]

/-- Step 5: 2-edge-cut reduction via `contractSet Sᶜ`, `contractSet S`, and K4-automorphism gluing. -/
private lemma twoEdgeCut_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) (hSc2 : 2 ≤ Sᶜ.card)
    (hcut2 : (cutEdges src dst S).card = 2)
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  obtain ⟨e₁, e₂, hne12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2
  obtain ⟨n₁, m₁, s₁, d₁, hn₁, hm₁_le, _, hl₁, hb₁, hflow₁⟩ :=
    contractSet_exists src dst hloop hb Sᶜ (Finset.card_pos.mp (by omega))
  have hf₁ : HasK4Flow s₁ d₁ :=
    (ih n₁ m₁ (by omega) (by omega) s₁ d₁ hl₁ hb₁).resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₁, hg₁_0, hg₁_bal, hg₁_cut⟩ := hflow₁ hf₁
  obtain ⟨n₂, m₂, s₂, d₂, hn₂, hm₂_le, _, hl₂, hb₂, hflow₂⟩ :=
    contractSet_exists src dst hloop hb S (Finset.card_pos.mp (by omega))
  have hf₂ : HasK4Flow s₂ d₂ :=
    (ih n₂ m₂ (by omega) (by omega) s₂ d₂ hl₂ hb₂).resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g₂, hg₂_0, hg₂_bal, hg₂_cut⟩ := hflow₂ hf₂
  have h1_eq : g₁ e₁ = g₁ e₂ := by
    rw [cutEdges_compl, hcut_eq, Finset.sum_pair hne12] at hg₁_cut
    exact k4_eq_of_add_eq_zero hg₁_cut
  have h2_eq : g₂ e₁ = g₂ e₂ := by
    rw [hcut_eq, Finset.sum_pair hne12] at hg₂_cut
    exact k4_eq_of_add_eq_zero hg₂_cut
  have he₁_cut : e₁ ∈ cutEdges src dst S := hcut_eq ▸ mem_insert_self e₁ {e₂}
  have he₁_not_Sc : ¬(src e₁ ∈ Sᶜ ∧ dst e₁ ∈ Sᶜ) := by
    rw [mem_cutEdges] at he₁_cut
    rintro ⟨hs, hd⟩
    rcases he₁_cut with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (mem_compl.mp hs) h1
    · exact (mem_compl.mp hd) h1
  have he₁_not_S : ¬(src e₁ ∈ S ∧ dst e₁ ∈ S) := by
    rw [mem_cutEdges] at he₁_cut
    rintro ⟨hs, hd⟩
    rcases he₁_cut with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 hd
    · exact h2 hs
  obtain ⟨φ, hφ⟩ := exists_k4_aut (hg₂_0 e₁ he₁_not_S) (hg₁_0 e₁ he₁_not_Sc)
  have hφ2 : φ (g₂ e₂) = g₁ e₂ := by rw [← h2_eq, hφ, h1_eq]
  let f : Fin m → K4 := fun e => if src e ∈ S ∨ dst e ∈ S then g₁ e else φ (g₂ e)
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h : src e ∈ S ∨ dst e ∈ S
    · simp only [f, h, ↓reduceIte]
      apply hg₁_0 e
      rintro ⟨hs, hd⟩
      rcases h with h1 | h1
      · exact (mem_compl.mp hs) h1
      · exact (mem_compl.mp hd) h1
    · simp only [f, h, ↓reduceIte]
      push Not at h
      have hg2ne : g₂ e ≠ 0 := hg₂_0 e (fun ⟨hs, _⟩ => h.1 hs)
      intro h0
      exact hg2ne (φ.injective (h0.trans (map_zero φ).symm))
  · intro v
    change (∑ e ∈ incEdges src dst v, f e) = 0
    by_cases hv : v ∈ S
    · have hsum : (∑ e ∈ incEdges src dst v, f e) = ∑ e ∈ incEdges src dst v, g₁ e := by
        apply Finset.sum_congr rfl
        intro e he
        have h : src e ∈ S ∨ dst e ∈ S := by
          rcases (mem_filter.mp he).2 with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr hv
        simp [f, h]
      rw [hsum]
      exact hg₁_bal v (by simp [hv])
    · have hsum : (∑ e ∈ incEdges src dst v, f e) = ∑ e ∈ incEdges src dst v, φ (g₂ e) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : src e ∈ S ∨ dst e ∈ S
        · simp only [f, h, ↓reduceIte]
          have hcut_e : e ∈ cutEdges src dst S := by
            rw [mem_cutEdges]
            rcases (mem_filter.mp he).2 with hs | hd
            · right; exact ⟨h.resolve_left (hs ▸ hv), hs ▸ hv⟩
            · left; exact ⟨h.resolve_right (hd ▸ hv), hd ▸ hv⟩
          rw [hcut_eq] at hcut_e
          rcases mem_insert.mp hcut_e with rfl | h2
          · exact hφ.symm
          · rw [mem_singleton.mp h2]; exact hφ2.symm
        · simp [f, h]
      rw [hsum, ← map_sum, hg₂_bal v hv, map_zero]

/-- Step 7: Triangle reduction in a simple 3-regular graph via `contractSet {a, b, c}`. -/
private lemma triangle_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (hsimp : IsSimple src dst)
    (hreg3 : ∀ v : Fin n, (incEdges src dst v).card = 3)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab ebc eca : Fin m)
    (heab : s(src eab, dst eab) = s(a, b))
    (hebc : s(src ebc, dst ebc) = s(b, c))
    (heca : s(src eca, dst eca) = s(c, a))
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  let T : Finset (Fin n) := {a, b, c}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hca.symm]
  have hab_ne_bc : eab ≠ ebc := fun h => by
    subst h; have := Sym2.eq_iff.mp (heab.symm.trans hebc)
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hca h1.symm
  have hbc_ne_ca : ebc ≠ eca := fun h => by
    subst h; have := Sym2.eq_iff.mp (hebc.symm.trans heca)
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hab h1.symm
  have hca_ne_ab : eca ≠ eab := fun h => by
    subst h; have := Sym2.eq_iff.mp (heca.symm.trans heab)
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca h1
    · exact hbc h1.symm
  let P : Finset (Fin m) := univ.filter fun e => src e ∈ T ∧ dst e ∈ T
  have hP_eq : P = {eab, ebc, eca} := by
    ext e
    simp only [P, T, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, hd⟩
      rcases hs with h1 | h1 | h1 <;> rcases hd with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) (hloop e)
      · left; exact hsimp e eab (by rw [h1, h2, heab])
      · right; right; exact hsimp e eca (by rw [h1, h2, heca, Sym2.eq_swap])
      · left; exact hsimp e eab (by rw [h1, h2, heab, Sym2.eq_swap])
      · exact absurd (h1.trans h2.symm) (hloop e)
      · right; left; exact hsimp e ebc (by rw [h1, h2, hebc])
      · right; right; exact hsimp e eca (by rw [h1, h2, heca])
      · right; left; exact hsimp e ebc (by rw [h1, h2, hebc, Sym2.eq_swap])
      · exact absurd (h1.trans h2.symm) (hloop e)
    · rintro (rfl | rfl | rfl)
      · rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases Sym2.eq_iff.mp heca with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  obtain ⟨n', m', s', d', hn', hm'_le, hm'_lt, hl', hb', hflow'⟩ :=
    contractSet_exists src dst hloop hb T ⟨a, by simp [T]⟩
  have hm' : m' < m := hm'_lt ⟨eab, by
    have : eab ∈ P := by rw [hP_eq]; simp
    exact (mem_filter.mp this).2⟩
  have hf' : HasK4Flow s' d' :=
    (ih n' m' (by omega) (by omega) s' d' hl' hb').resolve_right (not_isPetersen_of_lt (by omega))
  obtain ⟨g, hg0, hgbal, hgcut⟩ := hflow' hf'
  let Ea := incEdges src dst a \ P
  let Eb := incEdges src dst b \ P
  let Ec := incEdges src dst c \ P
  have ha_sub : ({eab, eca} : Finset (Fin m)) ⊆ incEdges src dst a := by
    intro e he; rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he with rfl | h2
    · rcases Sym2.eq_iff.mp heab with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; exact h1
      · right; exact h2
    · rw [mem_singleton.mp h2]
      rcases Sym2.eq_iff.mp heca with ⟨_, h2'⟩ | ⟨h1', _⟩
      · right; exact h2'
      · left; exact h1'
  have hb_sub : ({eab, ebc} : Finset (Fin m)) ⊆ incEdges src dst b := by
    intro e he; rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he with rfl | h2
    · rcases Sym2.eq_iff.mp heab with ⟨_, h2⟩ | ⟨h1, _⟩
      · right; exact h2
      · left; exact h1
    · rw [mem_singleton.mp h2]
      rcases Sym2.eq_iff.mp hebc with ⟨h1', _⟩ | ⟨_, h2'⟩
      · left; exact h1'
      · right; exact h2'
  have hc_sub : ({ebc, eca} : Finset (Fin m)) ⊆ incEdges src dst c := by
    intro e he; rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he with rfl | h2
    · rcases Sym2.eq_iff.mp hebc with ⟨_, h2⟩ | ⟨h1, _⟩
      · right; exact h2
      · left; exact h1
    · rw [mem_singleton.mp h2]
      rcases Sym2.eq_iff.mp heca with ⟨h1', _⟩ | ⟨_, h2'⟩
      · left; exact h1'
      · right; exact h2'
  have hinc_a_P : incEdges src dst a ∩ P = {eab, eca} := by
    ext e; simp only [mem_inter, hP_eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, rfl | rfl | rfl⟩
      · left; rfl
      · exfalso
        rcases (mem_filter.mp he).2 with hs | hd <;>
        rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hab (hs.symm.trans h1)
        · exact hca (h1.symm.trans hs)
        · exact hca (h2.symm.trans hd)
        · exact hab (hd.symm.trans h2)
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨ha_sub (mem_insert_self _ _), Or.inl rfl⟩
      · exact ⟨ha_sub (mem_insert_of_mem (mem_singleton_self _)), Or.inr (Or.inr rfl)⟩
  have hinc_b_P : incEdges src dst b ∩ P = {eab, ebc} := by
    ext e; simp only [mem_inter, hP_eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, rfl | rfl | rfl⟩
      · left; rfl
      · right; rfl
      · exfalso
        rcases (mem_filter.mp he).2 with hs | hd <;>
        rcases Sym2.eq_iff.mp heca with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hbc (hs.symm.trans h1)
        · exact hab (h1.symm.trans hs)
        · exact hab (h2.symm.trans hd)
        · exact hbc (hd.symm.trans h2)
    · rintro (rfl | rfl)
      · exact ⟨hb_sub (mem_insert_self _ _), Or.inl rfl⟩
      · exact ⟨hb_sub (mem_insert_of_mem (mem_singleton_self _)), Or.inr (Or.inl rfl)⟩
  have hinc_c_P : incEdges src dst c ∩ P = {ebc, eca} := by
    ext e; simp only [mem_inter, hP_eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, rfl | rfl | rfl⟩
      · exfalso
        rcases (mem_filter.mp he).2 with hs | hd <;>
        rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hca (hs.symm.trans h1)
        · exact hbc (h1.symm.trans hs)
        · exact hbc (h2.symm.trans hd)
        · exact hca (hd.symm.trans h2)
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨hc_sub (mem_insert_self _ _), Or.inr (Or.inl rfl)⟩
      · exact ⟨hc_sub (mem_insert_of_mem (mem_singleton_self _)), Or.inr (Or.inr rfl)⟩
  have hEa_card : Ea.card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (incEdges src dst a) P
    rw [hreg3 a, hinc_a_P, Finset.card_pair hca_ne_ab.symm] at h; dsimp only [Ea]; omega
  have hEb_card : Eb.card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (incEdges src dst b) P
    rw [hreg3 b, hinc_b_P, Finset.card_pair hab_ne_bc] at h; dsimp only [Eb]; omega
  have hEc_card : Ec.card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (incEdges src dst c) P
    rw [hreg3 c, hinc_c_P, Finset.card_pair hbc_ne_ca] at h; dsimp only [Ec]; omega
  let sa : K4 := ∑ e ∈ Ea, g e
  let sb : K4 := ∑ e ∈ Eb, g e
  let sc : K4 := ∑ e ∈ Ec, g e
  have hsa0 : sa ≠ 0 := by
    obtain ⟨ea, hea⟩ := Finset.card_eq_one.mp hEa_card
    have : sa = g ea := by simp [sa, hea]
    rw [this]; apply hg0 ea
    have hnot : ea ∉ P := (mem_sdiff.mp (hea ▸ mem_singleton_self ea)).2
    simpa [P] using hnot
  have hsb0 : sb ≠ 0 := by
    obtain ⟨eb, heb⟩ := Finset.card_eq_one.mp hEb_card
    have : sb = g eb := by simp [sb, heb]
    rw [this]; apply hg0 eb
    have hnot : eb ∉ P := (mem_sdiff.mp (heb ▸ mem_singleton_self eb)).2
    simpa [P] using hnot
  have hsc0 : sc ≠ 0 := by
    obtain ⟨ec, hec⟩ := Finset.card_eq_one.mp hEc_card
    have : sc = g ec := by simp [sc, hec]
    rw [this]; apply hg0 ec
    have hnot : ec ∉ P := (mem_sdiff.mp (hec ▸ mem_singleton_self ec)).2
    simpa [P] using hnot
  have hdisj_ab : Disjoint Ea Eb := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [mem_sdiff, incEdges, mem_filter] at h1 h2
    apply h1.2; dsimp only [P]; rw [mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
    · rcases h1.1.2 with hs | hd
      · simp [T, hs]
      · rcases h2.1.2 with hs' | hd'
        · simp [T, hs']
        · exact absurd (hd.symm.trans hd') hab
    · rcases h1.1.2 with hs | hd
      · rcases h2.1.2 with hs' | hd'
        · exact absurd (hs.symm.trans hs') hab
        · simp [T, hd']
      · simp [T, hd]
  have hdisj_ac : Disjoint Ea Ec := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [mem_sdiff, incEdges, mem_filter] at h1 h2
    apply h1.2; dsimp only [P]; rw [mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
    · rcases h1.1.2 with hs | hd
      · simp [T, hs]
      · rcases h2.1.2 with hs' | hd'
        · simp [T, hs']
        · exact absurd (hd.symm.trans hd') hca.symm
    · rcases h1.1.2 with hs | hd
      · rcases h2.1.2 with hs' | hd'
        · exact absurd (hs.symm.trans hs') hca.symm
        · simp [T, hd']
      · simp [T, hd]
  have hdisj_bc : Disjoint Eb Ec := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [mem_sdiff, incEdges, mem_filter] at h1 h2
    apply h1.2; dsimp only [P]; rw [mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
    · rcases h1.1.2 with hs | hd
      · simp [T, hs]
      · rcases h2.1.2 with hs' | hd'
        · simp [T, hs']
        · exact absurd (hd.symm.trans hd') hbc
    · rcases h1.1.2 with hs | hd
      · rcases h2.1.2 with hs' | hd'
        · exact absurd (hs.symm.trans hs') hbc
        · simp [T, hd']
      · simp [T, hd]
  have hcut_eq : cutEdges src dst T = Ea ∪ Eb ∪ Ec := by
    ext e
    simp only [mem_cutEdges, mem_union, Ea, Eb, Ec, mem_sdiff, incEdges, P, T, mem_filter,
      mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro (⟨hs, hd⟩ | ⟨hd, hs⟩)
      · rcases hs with hs | hs | hs
        · left; left; exact ⟨Or.inl hs, fun h => hd h.2⟩
        · left; right; exact ⟨Or.inl hs, fun h => hd h.2⟩
        · right; exact ⟨Or.inl hs, fun h => hd h.2⟩
      · rcases hd with hd | hd | hd
        · left; left; exact ⟨Or.inr hd, fun h => hs h.1⟩
        · left; right; exact ⟨Or.inr hd, fun h => hs h.1⟩
        · right; exact ⟨Or.inr hd, fun h => hs h.1⟩
    · rintro ((⟨ha, hnot⟩ | ⟨hb, hnot⟩) | ⟨hc, hnot⟩)
      · rcases ha with hs | hd
        · left; exact ⟨Or.inl hs, fun h => hnot ⟨Or.inl hs, h⟩⟩
        · right; exact ⟨Or.inl hd, fun h => hnot ⟨h, Or.inl hd⟩⟩
      · rcases hb with hs | hd
        · left; exact ⟨Or.inr (Or.inl hs), fun h => hnot ⟨Or.inr (Or.inl hs), h⟩⟩
        · right; exact ⟨Or.inr (Or.inl hd), fun h => hnot ⟨h, Or.inr (Or.inl hd)⟩⟩
      · rcases hc with hs | hd
        · left; exact ⟨Or.inr (Or.inr hs), fun h => hnot ⟨Or.inr (Or.inr hs), h⟩⟩
        · right; exact ⟨Or.inr (Or.inr hd), fun h => hnot ⟨h, Or.inr (Or.inr hd)⟩⟩
  have hsabc : sa + sb + sc = 0 := by
    dsimp only [sa, sb, sc]
    rw [← Finset.sum_union hdisj_ab, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩),
      ← hcut_eq]
    exact hgcut
  let f : Fin m → K4 := fun e =>
    if e = eab then sc else if e = ebc then sa else if e = eca then sb else g e
  refine ⟨f, ?_, ?_⟩
  · intro e
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact hsc0
    · exact hsa0
    · exact hsb0
    · apply hg0 e
      intro hT
      have : e ∈ P := mem_filter.mpr ⟨mem_univ _, hT⟩
      rw [hP_eq] at this
      simp [h1, h2, h3] at this
  · intro v
    change (∑ e ∈ incEdges src dst v, f e) = 0
    have hfe_out : ∀ S : Finset (Fin m), (∀ e ∈ S, e ∉ P) → (∑ e ∈ S, f e) = ∑ e ∈ S, g e := by
      intro S hS; apply Finset.sum_congr rfl; intro e he
      have hn := hS e he; rw [hP_eq] at hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      simp [f, hn.1, hn.2.1, hn.2.2]
    by_cases hva : v = a
    · subst v
      have hsplit : incEdges src dst a = Ea ∪ (incEdges src dst a ∩ P) :=
        (Finset.sdiff_union_inter (incEdges src dst a) P).symm
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2)]
      rw [hfe_out Ea (fun e he => (mem_sdiff.mp he).2), hinc_a_P, Finset.sum_pair hca_ne_ab.symm]
      simp only [f, ↓reduceIte, hca_ne_ab, hbc_ne_ca.symm]
      change sa + (sc + sb) = 0
      rw [add_comm sc sb, ← add_assoc, hsabc]
    · by_cases hvb : v = b
      · subst v
        have hsplit : incEdges src dst b = Eb ∪ (incEdges src dst b ∩ P) :=
          (Finset.sdiff_union_inter (incEdges src dst b) P).symm
        rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2)]
        rw [hfe_out Eb (fun e he => (mem_sdiff.mp he).2), hinc_b_P, Finset.sum_pair hab_ne_bc]
        simp only [f, ↓reduceIte, hab_ne_bc.symm]
        change sb + (sc + sa) = 0
        rw [add_comm sc sa, add_left_comm, ← add_assoc, hsabc]
      · by_cases hvc : v = c
        · subst v
          have hsplit : incEdges src dst c = Ec ∪ (incEdges src dst c ∩ P) :=
            (Finset.sdiff_union_inter (incEdges src dst c) P).symm
          rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2)]
          rw [hfe_out Ec (fun e he => (mem_sdiff.mp he).2), hinc_c_P, Finset.sum_pair hbc_ne_ca]
          simp only [f, ↓reduceIte, hab_ne_bc.symm, hca_ne_ab, hbc_ne_ca.symm]
          change sc + (sa + sb) = 0
          rw [add_comm, hsabc]
        · have hvT : v ∉ T := by simp [T, hva, hvb, hvc]
          rw [hfe_out (incEdges src dst v) (fun e he heP => by
            rcases (mem_filter.mp he).2 with rfl | rfl
            · exact hvT (mem_filter.mp heP).2.1
            · exact hvT (mem_filter.mp heP).2.2)]
          exact hgbal v hvT

/- Section 5b: Fleischner splitting, 4-cycle reduction, and Petersen characterization -/

private def otherEnd {n m : ℕ} (src dst : Fin m → Fin n) (v : Fin n) (e : Fin m) : Fin n :=
  if src e = v then dst e else src e

private lemma otherEnd_spec {n m : ℕ} {src dst : Fin m → Fin n} (hloop : IsLoopless src dst)
    {v : Fin n} {e : Fin m} (he : e ∈ incEdges src dst v) :
    otherEnd src dst v e ≠ v ∧ s(src e, dst e) = s(v, otherEnd src dst v e) := by
  have hinc : src e = v ∨ dst e = v := (mem_filter.mp he).2
  dsimp only [otherEnd]
  split_ifs with h
  · exact ⟨(h ▸ hloop e).symm, by rw [h]⟩
  · have hd : dst e = v := hinc.resolve_left h
    exact ⟨h, by rw [hd, Sym2.eq_swap]⟩

private lemma otherEnd_inj {n m : ℕ} {src dst : Fin m → Fin n} (hloop : IsLoopless src dst)
    (hsimp : IsSimple src dst) {v : Fin n} {e₁ e₂ : Fin m}
    (he₁ : e₁ ∈ incEdges src dst v) (he₂ : e₂ ∈ incEdges src dst v)
    (heq : otherEnd src dst v e₁ = otherEnd src dst v e₂) : e₁ = e₂ := by
  have h1 := (otherEnd_spec hloop he₁).2
  have h2 := (otherEnd_spec hloop he₂).2
  rw [heq] at h1
  exact hsimp e₁ e₂ (h1.trans h2.symm)

private def cutNoV {n m : ℕ} (src dst : Fin m → Fin n) (v : Fin n) (S : Finset (Fin n)) :
    Finset (Fin m) :=
  (cutEdges src dst S).filter fun e => src e ≠ v ∧ dst e ≠ v

private lemma cutNoV_submod {n m : ℕ} (src dst : Fin m → Fin n) (v : Fin n)
    (A B : Finset (Fin n)) :
    (cutNoV src dst v (A ∩ B)).card + (cutNoV src dst v (A ∪ B)).card ≤
      (cutNoV src dst v A).card + (cutNoV src dst v B).card := by
  have hsum : ∀ S : Finset (Fin n),
      (cutNoV src dst v S).card = ∑ e : Fin m, if e ∈ cutNoV src dst v S then 1 else 0 := by
    intro S; simp
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [cutNoV, mem_filter, mem_cutEdges, mem_inter, mem_union]
  by_cases hv : src e ≠ v ∧ dst e ≠ v
  · by_cases h1 : src e ∈ A <;> by_cases h2 : src e ∈ B <;>
      by_cases h3 : dst e ∈ A <;> by_cases h4 : dst e ∈ B <;> simp [hv, h1, h2, h3, h4]
  · simp [hv]

private lemma cutEdges_split_v {n m : ℕ} (src dst : Fin m → Fin n) (_hloop : IsLoopless src dst)
    (v : Fin n) (Y : Finset (Fin n)) (hvY : v ∉ Y) :
    (cutEdges src dst Y).card =
      (cutNoV src dst v Y).card +
      ((incEdges src dst v).filter fun e => otherEnd src dst v e ∈ Y).card := by
  have hdisj : Disjoint (cutNoV src dst v Y)
      ((incEdges src dst v).filter fun e => otherEnd src dst v e ∈ Y) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hnv := (mem_filter.mp h1).2
    have hinc := (mem_filter.mp (mem_filter.mp h2).1).2
    rcases hinc with hs | hd
    · exact hnv.1 hs
    · exact hnv.2 hd
  have hunion : cutEdges src dst Y =
      cutNoV src dst v Y ∪ ((incEdges src dst v).filter fun e => otherEnd src dst v e ∈ Y) := by
    ext e
    simp only [mem_union, cutNoV, mem_filter, mem_cutEdges, incEdges, mem_univ, true_and]
    constructor
    · intro hcut
      by_cases hv : src e = v ∨ dst e = v
      · right; refine ⟨hv, ?_⟩
        dsimp only [otherEnd]
        split_ifs with hs
        · rcases hcut with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (hs ▸ h1) hvY
          · exact h1
        · have hd : dst e = v := hv.resolve_left hs
          rcases hcut with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd (hd ▸ h1) hvY
      · push Not at hv; left; exact ⟨hcut, hv⟩
    · rintro (⟨hcut, _⟩ | ⟨hv, hoth⟩)
      · exact hcut
      · dsimp only [otherEnd] at hoth
        split_ifs at hoth with hs
        · right; exact ⟨hoth, hs ▸ hvY⟩
        · have hd : dst e = v := hv.resolve_left hs
          left; exact ⟨hoth, hd ▸ hvY⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Helper for Step 6: try lifting edges `(ea, eb)` incident to `v`. Either the lifted graph
is bridgeless (yielding a K4-flow on `G` directly or via Petersen un-lift), or it has a bridge
witnessed by a set `Y` with `v ∉ Y`, `ua, ub ∈ Y`, `(cutNoV v Y).card = 1`, and no other neighbor
of `v` in `Y`. -/
private lemma deg4_try_lift {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst)
    (hsimp : IsSimple src dst)
    (h3ec : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges src dst S).card)
    (h2conn : ∀ x : Fin n, ∀ A : Finset (Fin n), x ∉ A → A.Nonempty →
      (univ \ insert x A).Nonempty →
      ∃ e, (src e ∈ A ∧ dst e ∈ univ \ insert x A) ∨ (dst e ∈ A ∧ src e ∈ univ \ insert x A))
    (v : Fin n) (hdeg4 : 4 ≤ (incEdges src dst v).card)
    (ea eb : Fin m) (hea : ea ∈ incEdges src dst v) (heb : eb ∈ incEdges src dst v) (hne_ab : ea ≠ eb)
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst ∨
    ∃ Y : Finset (Fin n), v ∉ Y ∧ otherEnd src dst v ea ∈ Y ∧ otherEnd src dst v eb ∈ Y ∧
      (cutNoV src dst v Y).card = 1 ∧
      ∀ e ∈ incEdges src dst v, otherEnd src dst v e ∈ Y → e = ea ∨ e = eb := by
  classical
  let I := incEdges src dst v
  have hI_card : 4 ≤ I.card := hdeg4
  set ua := otherEnd src dst v ea
  set ub := otherEnd src dst v eb
  have hua_v : ua ≠ v := (otherEnd_spec hloop hea).1
  have hub_v : ub ≠ v := (otherEnd_spec hloop heb).1
  have huab : ua ≠ ub := fun h => hne_ab (otherEnd_inj hloop hsimp hea heb h)
  have hea_pair : s(src ea, dst ea) = s(v, ua) := (otherEnd_spec hloop hea).2
  have heb_pair : s(src eb, dst eb) = s(v, ub) := (otherEnd_spec hloop heb).2
  let E_rem : Finset (Fin m) := (univ : Finset (Fin m)) \ {ea, eb}
  let E' := Option {e : Fin m // e ∈ E_rem}
  let eE : E' ≃ Fin (Fintype.card E') := Fintype.equivFin E'
  let src' : Fin (Fintype.card E') → Fin n := fun e' =>
    match eE.symm e' with
    | none => ua
    | some ⟨e, _⟩ => src e
  let dst' : Fin (Fintype.card E') → Fin n := fun e' =>
    match eE.symm e' with
    | none => ub
    | some ⟨e, _⟩ => dst e
  have hm'_lt : Fintype.card E' < m := by
    have h1 : Fintype.card E' = E_rem.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have h2 : E_rem.card = m - 2 := by
      have hsub : ({ea, eb} : Finset (Fin m)) ⊆ univ := subset_univ _
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hne_ab, Finset.card_univ, Fintype.card_fin] at hc
      dsimp only [E_rem]; omega
    have hm2 : 2 ≤ m := by
      have : ({ea, eb} : Finset (Fin m)).card ≤ (univ : Finset (Fin m)).card :=
        Finset.card_le_card (subset_univ _)
      rw [Finset.card_pair hne_ab, Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  have hloop' : IsLoopless src' dst' := by
    intro e'
    dsimp only [src', dst']
    cases h : eE.symm e' with
    | none => exact huab
    | some x => exact hloop x.1
  by_cases hb' : IsBridgeless src' dst'
  · left
    rcases ih n (Fintype.card E') (by omega) hn src' dst' hloop' hb' with ⟨f', hf'0, hf'bal⟩ | hpet
    · -- Case 1: G' has a K4-flow; lift directly by setting f ea = f eb = f' (eE none)
      let f : Fin m → K4 := fun e =>
        if h : e ∈ E_rem then f' (eE (some ⟨e, h⟩)) else f' (eE none)
      refine ⟨f, ?_, ?_⟩
      · intro e; dsimp only [f]; split_ifs <;> exact hf'0 _
      · intro x
        change (∑ e ∈ incEdges src dst x, f e) = 0
        have hrem_sum : (∑ e ∈ incEdges src dst x ∩ E_rem, f e) =
            ∑ e' ∈ (incEdges src' dst' x).filter (fun e' => e' ≠ eE none), f' e' := by
          apply Finset.sum_bij (fun e he => eE (some ⟨e, (mem_inter.mp he).2⟩))
          · intro e he
            rw [mem_inter, incEdges, mem_filter] at he
            rw [mem_filter, incEdges, mem_filter]
            refine ⟨⟨mem_univ _, ?_⟩, fun h => by have := eE.injective h; simp at this⟩
            dsimp only [src', dst']; simp only [Equiv.symm_apply_apply]; exact he.1.2
          · intro a _ b _ hab
            have h1 := eE.injective hab
            exact congrArg Subtype.val (Option.some.inj h1)
          · intro e' he'
            rw [mem_filter, incEdges, mem_filter] at he'
            cases h : eE.symm e' with
            | none =>
              exfalso; apply he'.2; exact eE.symm.injective (by simp [h])
            | some y =>
              refine ⟨y.1, ?_, by apply eE.symm.injective; simp [h]⟩
              rw [mem_inter, incEdges, mem_filter]
              refine ⟨⟨mem_univ _, ?_⟩, y.2⟩
              have := he'.1.2; dsimp only [src', dst'] at this; rw [h] at this; exact this
          · intro e he
            dsimp only [f]; rw [dif_pos (mem_inter.mp he).2]
        have hea_not_rem : ea ∉ E_rem := by simp [E_rem]
        have heb_not_rem : eb ∉ E_rem := by simp [E_rem]
        have hfe_a : f ea = f' (eE none) := by dsimp only [f]; rw [dif_neg hea_not_rem]
        have hfe_b : f eb = f' (eE none) := by dsimp only [f]; rw [dif_neg heb_not_rem]
        have hmem_a : ∀ y, ea ∈ incEdges src dst y ↔ y = v ∨ y = ua := by
          intro y; rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
          rcases Sym2.eq_iff.mp hea_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; constructor <;> rintro (h | h) <;> simp [h]
          · rw [h1, h2]; constructor <;> rintro (h | h) <;> simp [h]
        have hmem_b : ∀ y, eb ∈ incEdges src dst y ↔ y = v ∨ y = ub := by
          intro y; rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
          rcases Sym2.eq_iff.mp heb_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; constructor <;> rintro (h | h) <;> simp [h]
          · rw [h1, h2]; constructor <;> rintro (h | h) <;> simp [h]
        have hmem_none : ∀ y, eE none ∈ incEdges src' dst' y ↔ y = ua ∨ y = ub := by
          intro y; rw [incEdges, mem_filter]; dsimp only [src', dst']
          simp only [mem_univ, true_and, Equiv.symm_apply_apply]
          constructor <;> rintro (h | h) <;> simp [h]
        have hbal_x : (∑ e' ∈ incEdges src' dst' x, f' e') = 0 := hf'bal x
        by_cases hxv : x = v
        · subst x
          have hpart : incEdges src dst v = {ea, eb} ∪ (incEdges src dst v ∩ E_rem) := by
            ext e; simp only [mem_union, mem_insert, mem_singleton, mem_inter, E_rem, mem_sdiff,
              mem_univ, true_and]
            constructor
            · intro he; by_cases h1 : e = ea ∨ e = eb
              · exact Or.inl h1
              · exact Or.inr ⟨he, h1⟩
            · rintro ((rfl | rfl) | ⟨he, _⟩)
              · exact hea
              · exact heb
              · exact he
          have hdisj : Disjoint ({ea, eb} : Finset (Fin m)) (incEdges src dst v ∩ E_rem) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases mem_insert.mp h1 with rfl | h1'
            · exact hea_not_rem (mem_inter.mp h2).2
            · rw [mem_singleton.mp h1'] at h2; exact heb_not_rem (mem_inter.mp h2).2
          rw [hpart, Finset.sum_union hdisj, Finset.sum_pair hne_ab, hfe_a, hfe_b, k4_add_self,
            zero_add, hrem_sum]
          have hfilt_eq : (incEdges src' dst' v).filter (fun e' => e' ≠ eE none) =
              incEdges src' dst' v := by
            apply Finset.filter_true_of_mem; intro e' he' hEq
            rw [hEq, hmem_none] at he'
            rcases he' with h | h
            · exact hua_v h.symm
            · exact hub_v h.symm
          rw [hfilt_eq]; exact hbal_x
        · by_cases hxua : x = ua
          · subst x
            have hpart : incEdges src dst ua = insert ea (incEdges src dst ua ∩ E_rem) := by
              ext e; simp only [mem_insert, mem_inter, E_rem, mem_sdiff, mem_univ, true_and,
                mem_singleton]
              constructor
              · intro he; by_cases h1 : e = ea
                · exact Or.inl h1
                · right; refine ⟨he, fun h2 => ?_⟩
                  rcases h2 with rfl | rfl
                  · exact h1 rfl
                  · rcases (hmem_b ua).mp he with h | h
                    · exact hua_v h
                    · exact huab h
              · rintro (rfl | ⟨he, _⟩)
                · exact (hmem_a ua).mpr (Or.inr rfl)
                · exact he
            rw [hpart, Finset.sum_insert (fun h => hea_not_rem (mem_inter.mp h).2), hfe_a, hrem_sum]
            have hpart' : incEdges src' dst' ua =
                insert (eE none) ((incEdges src' dst' ua).filter (fun e' => e' ≠ eE none)) := by
              ext e'; simp only [mem_insert, mem_filter]
              constructor
              · intro he'; by_cases h : e' = eE none
                · exact Or.inl h
                · exact Or.inr ⟨he', h⟩
              · rintro (rfl | ⟨he', _⟩)
                · exact (hmem_none ua).mpr (Or.inl rfl)
                · exact he'
            rw [hpart', Finset.sum_insert (by simp)] at hbal_x
            exact hbal_x
          · by_cases hxub : x = ub
            · subst x
              have hpart : incEdges src dst ub = insert eb (incEdges src dst ub ∩ E_rem) := by
                ext e; simp only [mem_insert, mem_inter, E_rem, mem_sdiff, mem_univ, true_and,
                  mem_singleton]
                constructor
                · intro he; by_cases h1 : e = eb
                  · exact Or.inl h1
                  · right; refine ⟨he, fun h2 => ?_⟩
                    rcases h2 with rfl | rfl
                    · rcases (hmem_a ub).mp he with h | h
                      · exact hub_v h
                      · exact huab h.symm
                    · exact h1 rfl
                · rintro (rfl | ⟨he, _⟩)
                  · exact (hmem_b ub).mpr (Or.inr rfl)
                  · exact he
              rw [hpart, Finset.sum_insert (fun h => heb_not_rem (mem_inter.mp h).2), hfe_b, hrem_sum]
              have hpart' : incEdges src' dst' ub =
                  insert (eE none) ((incEdges src' dst' ub).filter (fun e' => e' ≠ eE none)) := by
                ext e'; simp only [mem_insert, mem_filter]
                constructor
                · intro he'; by_cases h : e' = eE none
                  · exact Or.inl h
                  · exact Or.inr ⟨he', h⟩
                · rintro (rfl | ⟨he', _⟩)
                  · exact (hmem_none ub).mpr (Or.inr rfl)
                  · exact he'
              rw [hpart', Finset.sum_insert (by simp)] at hbal_x
              exact hbal_x
            · have hpart : incEdges src dst x = incEdges src dst x ∩ E_rem := by
                ext e; simp only [mem_inter, E_rem, mem_sdiff, mem_univ, true_and, mem_insert,
                  mem_singleton]
                constructor
                · intro he; refine ⟨he, ?_⟩
                  rintro (rfl | rfl)
                  · rcases (hmem_a x).mp he with h | h
                    · exact hxv h
                    · exact hxua h
                  · rcases (hmem_b x).mp he with h | h
                    · exact hxv h
                    · exact hxub h
                · exact fun h => h.1
              rw [hpart, hrem_sum]
              have hfilt_eq : (incEdges src' dst' x).filter (fun e' => e' ≠ eE none) =
                  incEdges src' dst' x := by
                apply Finset.filter_true_of_mem; intro e' he' hEq
                rw [hEq, hmem_none] at he'
                rcases he' with h | h
                · exact hxua h
                · exact hxub h
              rw [hfilt_eq]; exact hbal_x
    · -- Case 2: G' is isomorphic to Petersen; transport explicit K4-flow uFlow via S_5
      obtain ⟨eV, hsimp', hadj'⟩ := hpet
      have hp_uab : pAdj (eV ua) (eV ub) = true := by
        rw [← hadj']
        refine ⟨eE none, ?_⟩
        dsimp only [src', dst']; simp
      have hnv_ua : pAdj (eV v) (eV ua) = false := by
        cases h : pAdj (eV v) (eV ua)
        · rfl
        · exfalso
          obtain ⟨e', he'⟩ := (hadj' v ua).mpr h
          dsimp only [src', dst'] at he'
          cases h' : eE.symm e' with
          | none =>
            rw [h'] at he'; dsimp only at he'
            rcases Sym2.eq_iff.mp he' with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hua_v h1
            · exact hub_v h2
          | some y =>
            rw [h'] at he'; dsimp only at he'
            have hy_eq : y.1 = ea := hsimp y.1 ea (he'.trans hea_pair.symm)
            have : ea ∈ E_rem := hy_eq ▸ y.2
            simp [E_rem] at this
      have hnv_ub : pAdj (eV v) (eV ub) = false := by
        cases h : pAdj (eV v) (eV ub)
        · rfl
        · exfalso
          obtain ⟨e', he'⟩ := (hadj' v ub).mpr h
          dsimp only [src', dst'] at he'
          cases h' : eE.symm e' with
          | none =>
            rw [h'] at he'; dsimp only at he'
            rcases Sym2.eq_iff.mp he' with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hua_v h1
            · exact hub_v h2
          | some y =>
            rw [h'] at he'; dsimp only at he'
            have hy_eq : y.1 = eb := hsimp y.1 eb (he'.trans heb_pair.symm)
            have : eb ∈ E_rem := hy_eq ▸ y.2
            simp [E_rem] at this
      obtain ⟨σ, hσ_adj, hσ_ua, hσ_ub, hσ_v⟩ :=
        petersen_unlift_aut (eV ua) (eV ub) (eV v) hp_uab
          (fun h => hua_v (eV.injective h).symm)
          (fun h => hub_v (eV.injective h).symm)
          hnv_ua hnv_ub
      let φ : Fin n ≃ Fin 10 := eV.trans σ
      have hφ_ua : φ ua = 0 := hσ_ua
      have hφ_ub : φ ub = 1 := hσ_ub
      have hφ_v : φ v = 9 := hσ_v
      have hφ_adj' : ∀ x y, (∃ e', s(src' e', dst' e') = s(x, y)) ↔ pAdj (φ x) (φ y) = true := by
        intro x y; rw [hadj']; simp only [φ, Equiv.trans_apply, hσ_adj]
      have huAdj_iff : ∀ x y : Fin n,
          (∃ e, s(src e, dst e) = s(x, y)) ↔ uAdj (φ x) (φ y) = true := by
        intro x y
        have hpair01 : (min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 1) = true ↔
            s(x, y) = s(ua, ub) := by
          have hfin : ∀ a b : Fin 10,
              ((min a.val b.val == 0 && max a.val b.val == 1) = true) ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by decide
          rw [hfin, Sym2.eq_iff, ← hφ_ua, ← hφ_ub]
          simp [φ.injective.eq_iff]
        have hpair09 : (min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 9) = true ↔
            s(x, y) = s(v, ua) := by
          have hfin : ∀ a b : Fin 10,
              ((min a.val b.val == 0 && max a.val b.val == 9) = true) ↔
              ((a = 0 ∧ b = 9) ∨ (a = 9 ∧ b = 0)) := by decide
          rw [hfin, Sym2.eq_iff, ← hφ_ua, ← hφ_v]
          simp [φ.injective.eq_iff, or_comm]
        have hpair19 : (min (φ x).val (φ y).val == 1 && max (φ x).val (φ y).val == 9) = true ↔
            s(x, y) = s(v, ub) := by
          have hfin : ∀ a b : Fin 10,
              ((min a.val b.val == 1 && max a.val b.val == 9) = true) ↔
              ((a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1)) := by decide
          rw [hfin, Sym2.eq_iff, ← hφ_ub, ← hφ_v]
          simp [φ.injective.eq_iff, or_comm]
        have hu_unfold : uAdj (φ x) (φ y) = true ↔
            (s(x, y) = s(v, ua) ∨ s(x, y) = s(v, ub)) ∨
            (s(x, y) ≠ s(ua, ub) ∧ pAdj (φ x) (φ y) = true) := by
          dsimp only [uAdj]
          by_cases h01 : (min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 1) = true
          · have hs01 : s(x, y) = s(ua, ub) := hpair01.mp h01
            have hne09 : s(x, y) ≠ s(v, ua) := by
              intro h; rw [hs01, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hua_v h1
              · exact hub_v h2
            have hne19 : s(x, y) ≠ s(v, ub) := by
              intro h; rw [hs01, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hua_v h1
              · exact hub_v h2
            simp only [h01, ↓reduceIte, Bool.false_eq_true, false_iff, not_or, not_and]
            exact ⟨⟨hne09, hne19⟩, fun h => absurd hs01 h⟩
          · have h01f : (min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 1) = false :=
              Bool.eq_false_iff.mpr h01
            have hne01 : s(x, y) ≠ s(ua, ub) := mt hpair01.mpr h01
            simp only [h01f, Bool.false_eq_true, ↓reduceIte, hne01, ne_eq, not_false_eq_true, true_and]
            by_cases h09 : ((min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 9) ||
                            (min (φ x).val (φ y).val == 1 && max (φ x).val (φ y).val == 9)) = true
            · simp only [h09, ↓reduceIte, true_iff]
              rcases Bool.or_eq_true_iff.mp h09 with h1 | h2
              · left; left; exact hpair09.mp h1
              · left; right; exact hpair19.mp h2
            · have h09f : ((min (φ x).val (φ y).val == 0 && max (φ x).val (φ y).val == 9) ||
                            (min (φ x).val (φ y).val == 1 && max (φ x).val (φ y).val == 9)) = false :=
                Bool.eq_false_iff.mpr h09
              have hnot1 : s(x, y) ≠ s(v, ua) := fun h => h09 (Bool.or_eq_true_iff.mpr (Or.inl (hpair09.mpr h)))
              have hnot2 : s(x, y) ≠ s(v, ub) := fun h => h09 (Bool.or_eq_true_iff.mpr (Or.inr (hpair19.mpr h)))
              simp [h09f, hnot1, hnot2]
        rw [hu_unfold]
        constructor
        · rintro ⟨e, he⟩
          by_cases h1 : e = ea
          · subst h1; left; left; exact he.symm.trans hea_pair
          · by_cases h2 : e = eb
            · subst h2; left; right; exact he.symm.trans heb_pair
            · have hrem : e ∈ E_rem := by simp [E_rem, h1, h2]
              right
              have hex' : ∃ e', s(src' e', dst' e') = s(x, y) := by
                refine ⟨eE (some ⟨e, hrem⟩), ?_⟩
                dsimp only [src', dst']; simp [he]
              refine ⟨?_, (hφ_adj' x y).mp hex'⟩
              intro hEq
              have heq' : eE (some ⟨e, hrem⟩) = eE none := by
                apply hsimp'
                dsimp only [src', dst']; simp [he, hEq]
              have := eE.injective heq'; simp at this
        · rintro ((h1 | h2) | ⟨hne01, hp⟩)
          · exact ⟨ea, hea_pair.trans h1.symm⟩
          · exact ⟨eb, heb_pair.trans h2.symm⟩
          · obtain ⟨e', he'⟩ := (hφ_adj' x y).mpr hp
            dsimp only [src', dst'] at he'
            cases h' : eE.symm e' with
            | none => rw [h'] at he'; exact absurd he'.symm hne01
            | some z => rw [h'] at he'; exact ⟨z.1, he'⟩
      refine ⟨fun e => uFlow (φ (src e)) (φ (dst e)), ?_, ?_⟩
      · intro e
        apply uFlow_ne_zero
        exact (huAdj_iff (src e) (dst e)).mp ⟨e, rfl⟩
      · intro x
        change (∑ e ∈ incEdges src dst x, uFlow (φ (src e)) (φ (dst e))) = 0
        have hsum : (∑ e ∈ incEdges src dst x, uFlow (φ (src e)) (φ (dst e))) =
            ∑ y ∈ univ.filter (fun y => uAdj (φ x) y = true), uFlow (φ x) y := by
          apply Finset.sum_bij (fun e _ => φ (otherEnd src dst x e))
          · intro e he
            rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            exact (huAdj_iff x (otherEnd src dst x e)).mp ⟨e, (otherEnd_spec hloop he).2⟩
          · intro e₁ he₁ e₂ he₂ heq
            exact otherEnd_inj hloop hsimp he₁ he₂ (φ.injective heq)
          · intro y hy
            rw [mem_filter] at hy
            have hy' : uAdj (φ x) (φ (φ.symm y)) = true := by simpa using hy.2
            obtain ⟨e, he⟩ := (huAdj_iff x (φ.symm y)).mpr hy'
            have he_inc : e ∈ incEdges src dst x := by
              rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
              · left; exact h1
              · right; exact h2
            refine ⟨e, he_inc, ?_⟩
            have hspec := (otherEnd_spec hloop he_inc).2
            have heq_s : s(x, otherEnd src dst x e) = s(x, φ.symm y) := hspec.symm.trans he
            rcases Sym2.eq_iff.mp heq_s with ⟨_, h2⟩ | ⟨h1, h2⟩
            · rw [h2, Equiv.apply_symm_apply]
            · rw [h2, h1, Equiv.apply_symm_apply]
          · intro e he
            have hspec := (otherEnd_spec hloop he).2
            rcases Sym2.eq_iff.mp hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, uFlow_symm]
        rw [hsum]
        exact uFlow_balanced (φ x)
  · -- G' is NOT bridgeless: extract witness set Y with v ∉ Y, ua, ub ∈ Y, cutNoV Y = 1
    right
    rw [isBridgeless_iff_cut] at hb'
    push Not at hb'
    obtain ⟨S₀, hS₀_card⟩ := hb'
    let Y : Finset (Fin n) := if v ∈ S₀ then S₀ᶜ else S₀
    have hvY : v ∉ Y := by
      dsimp only [Y]; split_ifs with h
      · simp [h]
      · exact h
    have hY_card' : (cutEdges src' dst' Y).card = 1 := by
      dsimp only [Y]; split_ifs
      · rw [cutEdges_compl]; exact hS₀_card
      · exact hS₀_card
    have hrem_cut : ((cutEdges src' dst' Y).filter (fun e' => e' ≠ eE none)).card =
        (cutEdges src dst Y \ {ea, eb}).card := by
      apply Finset.card_bij (fun e' _ =>
        match eE.symm e' with
        | none => ea
        | some z => z.1)
      · intro e' he'
        rw [mem_filter, mem_cutEdges] at he'
        cases h : eE.symm e' with
        | none =>
          exfalso; apply he'.2; exact eE.symm.injective (by simp [h])
        | some z =>
          rw [mem_sdiff, mem_cutEdges]
          have hz_rem : z.1 ∈ E_rem := z.2
          have hnotab : z.1 ∉ ({ea, eb} : Finset (Fin m)) := (mem_sdiff.mp hz_rem).2
          refine ⟨?_, hnotab⟩
          have hcut := he'.1; dsimp only [src', dst'] at hcut; rw [h] at hcut; exact hcut
      · intro e₁ h₁ e₂ h₂ heq
        rw [mem_filter] at h₁ h₂
        cases h1 : eE.symm e₁ with
        | none => exfalso; apply h₁.2; exact eE.symm.injective (by simp [h1])
        | some z₁ =>
          cases h2 : eE.symm e₂ with
          | none => exfalso; apply h₂.2; exact eE.symm.injective (by simp [h2])
          | some z₂ =>
            rw [h1, h2] at heq
            apply eE.symm.injective
            rw [h1, h2]; congr 1; exact Subtype.ext heq
      · intro e he
        rw [mem_sdiff, mem_cutEdges] at he
        have hrem : e ∈ E_rem := mem_sdiff.mpr ⟨mem_univ _, he.2⟩
        refine ⟨eE (some ⟨e, hrem⟩), ?_, ?_⟩
        · rw [mem_filter, mem_cutEdges]
          refine ⟨?_, fun h => by have := eE.injective h; simp at this⟩
          dsimp only [src', dst']; simp only [Equiv.symm_apply_apply]; exact he.1
        · simp only [Equiv.symm_apply_apply]
    have hnone_mem : eE none ∈ cutEdges src' dst' Y ↔ (ua ∈ Y ∧ ub ∉ Y) ∨ (ub ∈ Y ∧ ua ∉ Y) := by
      rw [mem_cutEdges]; dsimp only [src', dst']; simp
    have hea_mem : ea ∈ cutEdges src dst Y ↔ ua ∈ Y := by
      rw [mem_cutEdges]
      rcases Sym2.eq_iff.mp hea_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [hvY]
      · rw [h1, h2]; simp [hvY]
    have heb_mem : eb ∈ cutEdges src dst Y ↔ ub ∈ Y := by
      rw [mem_cutEdges]
      rcases Sym2.eq_iff.mp heb_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [hvY]
      · rw [h1, h2]; simp [hvY]
    have hsplit_prime : (cutEdges src' dst' Y).card =
        ((cutEdges src' dst' Y).filter (fun e' => e' ≠ eE none)).card +
        (if eE none ∈ cutEdges src' dst' Y then 1 else 0) := by
      by_cases hm : eE none ∈ cutEdges src' dst' Y
      · rw [if_pos hm]
        have heq : (cutEdges src' dst' Y).filter (fun e' => e' ≠ eE none) =
            (cutEdges src' dst' Y).erase (eE none) := by ext e'; simp [and_comm]
        rw [heq, Finset.card_erase_add_one hm]
      · rw [if_neg hm, add_zero]
        congr 1; symm
        exact Finset.filter_true_of_mem fun e' he' hEq => hm (by subst hEq; exact he')
    have hsplit_orig : (cutEdges src dst Y).card =
        (cutEdges src dst Y \ {ea, eb}).card +
        (if ea ∈ cutEdges src dst Y then 1 else 0) +
        (if eb ∈ cutEdges src dst Y then 1 else 0) := by
      have h1 := Finset.card_sdiff_add_card_inter (cutEdges src dst Y) {ea, eb}
      have h2 : (cutEdges src dst Y ∩ {ea, eb}).card =
          (if ea ∈ cutEdges src dst Y then 1 else 0) +
          (if eb ∈ cutEdges src dst Y then 1 else 0) := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
          Finset.sum_pair hne_ab]
      omega
    have hY_nonempty : Y.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, cutEdges_empty, card_empty] at hY_card'
      omega
    have h3 : 3 ≤ (cutEdges src dst Y).card :=
      h3ec Y hY_nonempty ⟨v, mem_compl.mpr hvY⟩
    have huab_in : ua ∈ Y ∧ ub ∈ Y := by
      rw [hY_card', hrem_cut] at hsplit_prime
      by_cases ha : ua ∈ Y <;> by_cases hb_ : ub ∈ Y
      · exact ⟨ha, hb_⟩
      · have hne : eE none ∈ cutEdges src' dst' Y := hnone_mem.mpr (Or.inl ⟨ha, hb_⟩)
        have h1 : ea ∈ cutEdges src dst Y := hea_mem.mpr ha
        have h2 : eb ∉ cutEdges src dst Y := fun h => hb_ (heb_mem.mp h)
        rw [if_pos hne] at hsplit_prime
        rw [if_pos h1, if_neg h2] at hsplit_orig
        omega
      · have hne : eE none ∈ cutEdges src' dst' Y := hnone_mem.mpr (Or.inr ⟨hb_, ha⟩)
        have h1 : ea ∉ cutEdges src dst Y := fun h => ha (hea_mem.mp h)
        have h2 : eb ∈ cutEdges src dst Y := heb_mem.mpr hb_
        rw [if_pos hne] at hsplit_prime
        rw [if_neg h1, if_pos h2] at hsplit_orig
        omega
      · have hne : eE none ∉ cutEdges src' dst' Y := by rw [hnone_mem]; simp [ha, hb_]
        have h1 : ea ∉ cutEdges src dst Y := fun h => ha (hea_mem.mp h)
        have h2 : eb ∉ cutEdges src dst Y := fun h => hb_ (heb_mem.mp h)
        rw [if_neg hne] at hsplit_prime
        rw [if_neg h1, if_neg h2] at hsplit_orig
        omega
    have hcutY_3 : (cutEdges src dst Y).card = 3 := by
      rw [hY_card', hrem_cut] at hsplit_prime
      have hne : eE none ∉ cutEdges src' dst' Y := by rw [hnone_mem]; simp [huab_in.1, huab_in.2]
      have h1 : ea ∈ cutEdges src dst Y := hea_mem.mpr huab_in.1
      have h2 : eb ∈ cutEdges src dst Y := heb_mem.mpr huab_in.2
      rw [if_neg hne] at hsplit_prime
      rw [if_pos h1, if_pos h2] at hsplit_orig
      omega
    let F := I.filter fun e => otherEnd src dst v e ∈ Y
    have hsub_ab : ({ea, eb} : Finset (Fin m)) ⊆ F := by
      intro e he; rw [mem_filter]
      rcases mem_insert.mp he with rfl | h2
      · exact ⟨hea, huab_in.1⟩
      · rw [mem_singleton.mp h2]; exact ⟨heb, huab_in.2⟩
    have hF_ge2 : 2 ≤ F.card := by
      calc 2 = ({ea, eb} : Finset (Fin m)).card := (Finset.card_pair hne_ab).symm
        _ ≤ F.card := Finset.card_le_card hsub_ab
    have hsp := cutEdges_split_v src dst hloop v Y hvY
    change (cutEdges src dst Y).card = (cutNoV src dst v Y).card + F.card at hsp
    have hcutNoV_pos : 1 ≤ (cutNoV src dst v Y).card := by
      by_contra h0
      have hF3 : F.card = 3 := by omega
      have hF_lt : F.card < I.card := by omega
      have hF_sub : F ⊆ I := filter_subset _ _
      have hne_rem : (I \ F).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hF_sub]
        omega
      obtain ⟨ec, hec⟩ := hne_rem
      have hecI : ec ∈ I := (mem_sdiff.mp hec).1
      have huc_notY : otherEnd src dst v ec ∉ Y := fun h =>
        (mem_sdiff.mp hec).2 (mem_filter.mpr ⟨hecI, h⟩)
      have huc_notv : otherEnd src dst v ec ≠ v := (otherEnd_spec hloop hecI).1
      have hB_ne : (univ \ insert v Y).Nonempty :=
        ⟨otherEnd src dst v ec, mem_sdiff.mpr ⟨mem_univ _, by simp [huc_notv, huc_notY]⟩⟩
      obtain ⟨e_cross, he_cross⟩ := h2conn v Y hvY hY_nonempty hB_ne
      have he_in_cutNoV : e_cross ∈ cutNoV src dst v Y := by
        rw [cutNoV, mem_filter, mem_cutEdges]
        rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2' := (mem_sdiff.mp h2).2
          simp only [mem_insert, not_or] at h2'
          exact ⟨Or.inl ⟨h1, h2'.2⟩, fun hs => hvY (hs ▸ h1), h2'.1⟩
        · have h2' := (mem_sdiff.mp h2).2
          simp only [mem_insert, not_or] at h2'
          exact ⟨Or.inr ⟨h1, h2'.2⟩, h2'.1, fun hd => hvY (hd ▸ h1)⟩
      have : 0 < (cutNoV src dst v Y).card := Finset.card_pos.mpr ⟨e_cross, he_in_cutNoV⟩
      omega
    have hcutNoV_1 : (cutNoV src dst v Y).card = 1 := by omega
    have hF_2 : F.card = 2 := by omega
    have hF_eq : F = {ea, eb} :=
      (Finset.eq_of_subset_of_card_le hsub_ab (by rw [Finset.card_pair hne_ab, hF_2])).symm
    refine ⟨Y, hvY, huab_in.1, huab_in.2, hcutNoV_1, ?_⟩
    intro e heI hoth
    have : e ∈ F := mem_filter.mpr ⟨heI, hoth⟩
    rw [hF_eq] at this
    simpa using this

/-- Step 6: Vertex of degree ≥ 4 reduction via Fleischner's 3-edge-connected splitting lemma
and the unique simple un-lift of the Petersen graph. -/
private lemma deg4_fleischner_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (_hb : IsBridgeless src dst)
    (hsimp : IsSimple src dst)
    (h3ec : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges src dst S).card)
    (h2conn : ∀ x : Fin n, ∀ A : Finset (Fin n), x ∉ A → A.Nonempty →
      (univ \ insert x A).Nonempty →
      ∃ e, (src e ∈ A ∧ dst e ∈ univ \ insert x A) ∨ (dst e ∈ A ∧ src e ∈ univ \ insert x A))
    (v : Fin n) (hdeg4 : 4 ≤ (incEdges src dst v).card)
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  let I := incEdges src dst v
  have hI_card : 4 ≤ I.card := hdeg4
  obtain ⟨e₀, he₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  have hI1 : 3 ≤ (I.erase e₀).card := by rw [Finset.card_erase_of_mem he₀]; omega
  obtain ⟨e₁, he₁'⟩ : (I.erase e₀).Nonempty := Finset.card_pos.mp (by omega)
  have he₁ : e₁ ∈ I := Finset.mem_of_mem_erase he₁'
  have hne01 : e₀ ≠ e₁ := (Finset.ne_of_mem_erase he₁').symm
  have hI2 : 2 ≤ ((I.erase e₀).erase e₁).card := by rw [Finset.card_erase_of_mem he₁']; omega
  obtain ⟨e₂, he₂''⟩ : ((I.erase e₀).erase e₁).Nonempty := Finset.card_pos.mp (by omega)
  have he₂' : e₂ ∈ I.erase e₀ := Finset.mem_of_mem_erase he₂''
  have he₂ : e₂ ∈ I := Finset.mem_of_mem_erase he₂'
  have hne02 : e₀ ≠ e₂ := (Finset.ne_of_mem_erase he₂').symm
  have hne12 : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂'').symm
  have hI3 : 1 ≤ (((I.erase e₀).erase e₁).erase e₂).card := by
    rw [Finset.card_erase_of_mem he₂'']; omega
  obtain ⟨e₃, he₃'''⟩ : (((I.erase e₀).erase e₁).erase e₂).Nonempty := Finset.card_pos.mp (by omega)
  have he₃'' : e₃ ∈ (I.erase e₀).erase e₁ := Finset.mem_of_mem_erase he₃'''
  have he₃' : e₃ ∈ I.erase e₀ := Finset.mem_of_mem_erase he₃''
  have he₃ : e₃ ∈ I := Finset.mem_of_mem_erase he₃'
  have hne03 : e₀ ≠ e₃ := (Finset.ne_of_mem_erase he₃').symm
  have hne13 : e₁ ≠ e₃ := (Finset.ne_of_mem_erase he₃'').symm
  have hne23 : e₂ ≠ e₃ := (Finset.ne_of_mem_erase he₃''').symm
  set u₀ := otherEnd src dst v e₀
  set u₃ := otherEnd src dst v e₃
  have hu₃_v : u₃ ≠ v := (otherEnd_spec hloop he₃).1
  rcases deg4_try_lift src dst hn hloop hsimp h3ec h2conn v hdeg4 e₀ e₁ he₀ he₁ hne01 ih with
    hflow | ⟨Y₁, hv1, hu0_1, _, hc1, honly1⟩
  · exact hflow
  rcases deg4_try_lift src dst hn hloop hsimp h3ec h2conn v hdeg4 e₀ e₂ he₀ he₂ hne02 ih with
    hflow | ⟨Y₂, hv2, hu0_2, _, hc2, honly2⟩
  · exact hflow
  -- Contradiction from submodularity of cutNoV on Y₁ and Y₂
  exfalso
  have hu3_not1 : u₃ ∉ Y₁ := fun h => by
    rcases honly1 e₃ he₃ h with h' | h'
    · exact hne03 h'.symm
    · exact hne13 h'.symm
  have hu3_not2 : u₃ ∉ Y₂ := fun h => by
    rcases honly2 e₃ he₃ h with h' | h'
    · exact hne03 h'.symm
    · exact hne23 h'.symm
  have hv_inter : v ∉ Y₁ ∩ Y₂ := fun h => hv1 (mem_inter.mp h).1
  have hv_union : v ∉ Y₁ ∪ Y₂ := fun h => by
    rcases mem_union.mp h with h1 | h2; exact hv1 h1; exact hv2 h2
  have hcut_pos : ∀ Z : Finset (Fin n), v ∉ Z → u₀ ∈ Z → u₃ ∉ Z →
      1 ≤ (cutNoV src dst v Z).card := by
    intro Z hvZ hu0Z hu3Z
    have hZ_ne : Z.Nonempty := ⟨u₀, hu0Z⟩
    have hB_ne : (univ \ insert v Z).Nonempty :=
      ⟨u₃, mem_sdiff.mpr ⟨mem_univ _, by simp [hu₃_v, hu3Z]⟩⟩
    obtain ⟨ec, hec⟩ := h2conn v Z hvZ hZ_ne hB_ne
    have hmem : ec ∈ cutNoV src dst v Z := by
      rw [cutNoV, mem_filter, mem_cutEdges]
      rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' := (mem_sdiff.mp h2).2; simp only [mem_insert, not_or] at h2'
        exact ⟨Or.inl ⟨h1, h2'.2⟩, fun hs => hvZ (hs ▸ h1), h2'.1⟩
      · have h2' := (mem_sdiff.mp h2).2; simp only [mem_insert, not_or] at h2'
        exact ⟨Or.inr ⟨h1, h2'.2⟩, h2'.1, fun hd => hvZ (hd ▸ h1)⟩
    exact Finset.card_pos.mpr ⟨ec, hmem⟩
  have h1 := hcut_pos (Y₁ ∩ Y₂) hv_inter (mem_inter.mpr ⟨hu0_1, hu0_2⟩) (fun h => hu3_not1 (mem_inter.mp h).1)
  have h2 := hcut_pos (Y₁ ∪ Y₂) hv_union (mem_union.mpr (Or.inl hu0_1)) (by simp [hu3_not1, hu3_not2])
  have hsub := cutNoV_submod src dst v Y₁ Y₂
  have hinter_1 : (cutNoV src dst v (Y₁ ∩ Y₂)).card = 1 := by omega
  have hF_inter : (I.filter fun e => otherEnd src dst v e ∈ Y₁ ∩ Y₂) = {e₀} := by
    ext e; simp only [mem_filter, mem_inter, mem_singleton]
    constructor
    · rintro ⟨heI, h1', h2'⟩
      rcases honly1 e heI h1' with rfl | he1
      · rfl
      · rw [he1] at h2'
        rcases honly2 e₁ he₁ h2' with h | h
        · exact absurd h.symm hne01
        · exact absurd h hne12
    · rintro rfl; exact ⟨he₀, hu0_1, hu0_2⟩
  have hcut_inter := cutEdges_split_v src dst hloop v (Y₁ ∩ Y₂) hv_inter
  change (cutEdges src dst (Y₁ ∩ Y₂)).card =
    (cutNoV src dst v (Y₁ ∩ Y₂)).card + (I.filter fun e => otherEnd src dst v e ∈ Y₁ ∩ Y₂).card at hcut_inter
  rw [hinter_1, hF_inter, Finset.card_singleton] at hcut_inter
  have h3 := h3ec (Y₁ ∩ Y₂) ⟨u₀, mem_inter.mpr ⟨hu0_1, hu0_2⟩⟩ ⟨v, mem_compl.mpr hv_inter⟩
  omega

/-- Helper 1 for Step 8: lift a K4-flow on the paired graph `H + {(u1, u2), (u3, u4)}` back to `G`. -/
private lemma fourCycle_pair_flow {n m : ℕ} (src dst : Fin m → Fin n)
    (C : Finset (Fin n)) (E_rem : Finset (Fin m))
    (hE_rem_def : E_rem = univ.filter fun e => src e ∉ C ∧ dst e ∉ C)
    (x1 x2 x3 x4 : Fin n) (e12 e23 e34 e41 e1 e2 e3 e4 : Fin m) (u1 u2 u3 u4 : Fin n)
    (hCeq : ({x1, x2, x3, x4} : Finset (Fin n)) = C)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx14 : x1 ≠ x4)
    (hx23 : x2 ≠ x3) (hx24 : x2 ≠ x4) (hx34 : x3 ≠ x4)
    (h12 : s(src e12, dst e12) = s(x1, x2)) (h23 : s(src e23, dst e23) = s(x2, x3))
    (h34 : s(src e34, dst e34) = s(x3, x4)) (h41 : s(src e41, dst e41) = s(x4, x1))
    (he1 : s(src e1, dst e1) = s(x1, u1)) (he2 : s(src e2, dst e2) = s(x2, u2))
    (he3 : s(src e3, dst e3) = s(x3, u3)) (he4 : s(src e4, dst e4) = s(x4, u4))
    (hi1 : incEdges src dst x1 = {e12, e41, e1})
    (hi2 : incEdges src dst x2 = {e12, e23, e2})
    (hi3 : incEdges src dst x3 = {e23, e34, e3})
    (hi4 : incEdges src dst x4 = {e34, e41, e4})
    (hu1C : u1 ∉ C) (hu2C : u2 ∉ C) (hu3C : u3 ∉ C) (hu4C : u4 ∉ C)
    (hu12 : u1 ≠ u2) (hu34 : u3 ≠ u4)
    (eV : {v : Fin n // v ∉ C} ≃ Fin (Fintype.card {v : Fin n // v ∉ C}))
    (eE : (Bool ⊕ {e : Fin m // e ∈ E_rem}) ≃ Fin (Fintype.card (Bool ⊕ {e : Fin m // e ∈ E_rem})))
    (src' dst' : Fin (Fintype.card (Bool ⊕ {e : Fin m // e ∈ E_rem})) →
      Fin (Fintype.card {v : Fin n // v ∉ C}))
    (hsrc' : ∀ e', src' e' = match eE.symm e' with
      | Sum.inl false => eV ⟨u1, hu1C⟩
      | Sum.inl true => eV ⟨u3, hu3C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨src e, (mem_filter.mp (hE_rem_def ▸ he)).2.1⟩)
    (hdst' : ∀ e', dst' e' = match eE.symm e' with
      | Sum.inl false => eV ⟨u2, hu2C⟩
      | Sum.inl true => eV ⟨u4, hu4C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨dst e, (mem_filter.mp (hE_rem_def ▸ he)).2.2⟩)
    (hf' : HasK4Flow src' dst') :
    HasK4Flow src dst := by
  classical
  obtain ⟨f', hf'0, hf'bal⟩ := hf'
  set x : K4 := f' (eE (Sum.inl false))
  set z : K4 := f' (eE (Sum.inl true))
  have hx0 : x ≠ 0 := hf'0 _
  have hz0 : z ≠ 0 := hf'0 _
  obtain ⟨p, hp0, hpx, hpz⟩ := exists_k4_ne_three x z
  have hpx0 : p + x ≠ 0 := fun h => hpx (k4_eq_of_add_eq_zero h)
  have hpz0 : p + z ≠ 0 := fun h => hpz (k4_eq_of_add_eq_zero h)
  have hne_ext : ∀ (e_a e_b : Fin m) (xa ya xb yb : Fin n),
      s(src e_a, dst e_a) = s(xa, ya) → s(src e_b, dst e_b) = s(xb, yb) →
      xa ∈ C → xb ∈ C → xa ≠ xb → (ya ∉ C ∨ yb ∉ C) → e_a ≠ e_b := by
    intro e_a e_b xa ya xb yb ha hb_ hxa hxb hne hy hEq
    subst hEq; rcases Sym2.eq_iff.mp (ha.symm.trans hb_) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hne h1
    · rcases hy with hy1 | hy2; exact hy1 (h2 ▸ hxb); exact hy2 (h1 ▸ hxa)
  have hx1C : x1 ∈ C := by rw [← hCeq]; simp
  have hx2C : x2 ∈ C := by rw [← hCeq]; simp
  have hx3C : x3 ∈ C := by rw [← hCeq]; simp
  have hx4C : x4 ∈ C := by rw [← hCeq]; simp
  have h_e1_e2 : e1 ≠ e2 := hne_ext e1 e2 x1 u1 x2 u2 he1 he2 hx1C hx2C hx12 (Or.inl hu1C)
  have h_e1_e3 : e1 ≠ e3 := hne_ext e1 e3 x1 u1 x3 u3 he1 he3 hx1C hx3C hx13 (Or.inl hu1C)
  have h_e1_e4 : e1 ≠ e4 := hne_ext e1 e4 x1 u1 x4 u4 he1 he4 hx1C hx4C hx14 (Or.inl hu1C)
  have h_e2_e3 : e2 ≠ e3 := hne_ext e2 e3 x2 u2 x3 u3 he2 he3 hx2C hx3C hx23 (Or.inl hu2C)
  have h_e2_e4 : e2 ≠ e4 := hne_ext e2 e4 x2 u2 x4 u4 he2 he4 hx2C hx4C hx24 (Or.inl hu2C)
  have h_e3_e4 : e3 ≠ e4 := hne_ext e3 e4 x3 u3 x4 u4 he3 he4 hx3C hx4C hx34 (Or.inl hu3C)
  have h_12_23 : e12 ≠ e23 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h12.symm.trans h23) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx12 h
    · exact hx13 h
  have h_12_34 : e12 ≠ e34 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h12.symm.trans h34) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx13 h
    · exact hx14 h
  have h_12_41 : e12 ≠ e41 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h12.symm.trans h41) with ⟨h, _⟩ | ⟨_, h⟩
    · exact hx14 h
    · exact hx24 h
  have h_23_34 : e23 ≠ e34 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h23.symm.trans h34) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx23 h
    · exact hx24 h
  have h_23_41 : e23 ≠ e41 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h23.symm.trans h41) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx24 h
    · exact hx12 h.symm
  have h_34_41 : e34 ≠ e41 := fun h => by
    subst h; rcases Sym2.eq_iff.mp (h34.symm.trans h41) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx34 h
    · exact hx13 h.symm
  have h_ext_ne_cyc : ∀ (ee ec : Fin m) (xe ue xc yc : Fin n),
      s(src ee, dst ee) = s(xe, ue) → s(src ec, dst ec) = s(xc, yc) →
      ue ∉ C → xc ∈ C → yc ∈ C → ee ≠ ec := by
    intro ee ec xe ue xc yc h1 h2 hue hxc hyc hEq
    subst hEq; rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨_, h⟩ | ⟨_, h⟩
    · exact hue (h ▸ hyc)
    · exact hue (h ▸ hxc)
  have h_e1_12 : e1 ≠ e12 := h_ext_ne_cyc e1 e12 x1 u1 x1 x2 he1 h12 hu1C hx1C hx2C
  have h_e1_23 : e1 ≠ e23 := h_ext_ne_cyc e1 e23 x1 u1 x2 x3 he1 h23 hu1C hx2C hx3C
  have h_e1_34 : e1 ≠ e34 := h_ext_ne_cyc e1 e34 x1 u1 x3 x4 he1 h34 hu1C hx3C hx4C
  have h_e1_41 : e1 ≠ e41 := h_ext_ne_cyc e1 e41 x1 u1 x4 x1 he1 h41 hu1C hx4C hx1C
  have h_e2_12 : e2 ≠ e12 := h_ext_ne_cyc e2 e12 x2 u2 x1 x2 he2 h12 hu2C hx1C hx2C
  have h_e2_23 : e2 ≠ e23 := h_ext_ne_cyc e2 e23 x2 u2 x2 x3 he2 h23 hu2C hx2C hx3C
  have h_e2_34 : e2 ≠ e34 := h_ext_ne_cyc e2 e34 x2 u2 x3 x4 he2 h34 hu2C hx3C hx4C
  have h_e2_41 : e2 ≠ e41 := h_ext_ne_cyc e2 e41 x2 u2 x4 x1 he2 h41 hu2C hx4C hx1C
  have h_e3_12 : e3 ≠ e12 := h_ext_ne_cyc e3 e12 x3 u3 x1 x2 he3 h12 hu3C hx1C hx2C
  have h_e3_23 : e3 ≠ e23 := h_ext_ne_cyc e3 e23 x3 u3 x2 x3 he3 h23 hu3C hx2C hx3C
  have h_e3_34 : e3 ≠ e34 := h_ext_ne_cyc e3 e34 x3 u3 x3 x4 he3 h34 hu3C hx3C hx4C
  have h_e3_41 : e3 ≠ e41 := h_ext_ne_cyc e3 e41 x3 u3 x4 x1 he3 h41 hu3C hx4C hx1C
  have h_e4_12 : e4 ≠ e12 := h_ext_ne_cyc e4 e12 x4 u4 x1 x2 he4 h12 hu4C hx1C hx2C
  have h_e4_23 : e4 ≠ e23 := h_ext_ne_cyc e4 e23 x4 u4 x2 x3 he4 h23 hu4C hx2C hx3C
  have h_e4_34 : e4 ≠ e34 := h_ext_ne_cyc e4 e34 x4 u4 x3 x4 he4 h34 hu4C hx3C hx4C
  have h_e4_41 : e4 ≠ e41 := h_ext_ne_cyc e4 e41 x4 u4 x4 x1 he4 h41 hu4C hx4C hx1C
  let f : Fin m → K4 := fun e =>
    if h : e ∈ E_rem then f' (eE (Sum.inr ⟨e, h⟩))
    else if e = e1 ∨ e = e2 then x
    else if e = e3 ∨ e = e4 then z
    else if e = e12 then p + x
    else if e = e34 then p + z
    else p
  have hnot_rem : ∀ (e : Fin m) (w y : Fin n), s(src e, dst e) = s(w, y) → w ∈ C → e ∉ E_rem := by
    intro e w y h hw hmem
    have := (mem_filter.mp (hE_rem_def ▸ hmem)).2
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact this.1 (h1 ▸ hw)
    · exact this.2 (h2 ▸ hw)
  have hf_e1 : f e1 = x := by
    dsimp only [f]; rw [dif_neg (hnot_rem e1 x1 u1 he1 hx1C)]; simp
  have hf_e2 : f e2 = x := by
    dsimp only [f]; rw [dif_neg (hnot_rem e2 x2 u2 he2 hx2C)]; simp
  have hf_e3 : f e3 = z := by
    dsimp only [f]; rw [dif_neg (hnot_rem e3 x3 u3 he3 hx3C)]
    simp [h_e1_e3.symm, h_e2_e3.symm]
  have hf_e4 : f e4 = z := by
    dsimp only [f]; rw [dif_neg (hnot_rem e4 x4 u4 he4 hx4C)]
    simp [h_e1_e4.symm, h_e2_e4.symm]
  have hf_12 : f e12 = p + x := by
    dsimp only [f]; rw [dif_neg (hnot_rem e12 x1 x2 h12 hx1C)]
    simp [h_e1_12.symm, h_e2_12.symm, h_e3_12.symm, h_e4_12.symm]
  have hf_23 : f e23 = p := by
    dsimp only [f]; rw [dif_neg (hnot_rem e23 x2 x3 h23 hx2C)]
    simp [h_e1_23.symm, h_e2_23.symm, h_e3_23.symm, h_e4_23.symm, h_12_23.symm, h_23_34]
  have hf_34 : f e34 = p + z := by
    dsimp only [f]; rw [dif_neg (hnot_rem e34 x3 x4 h34 hx3C)]
    simp [h_e1_34.symm, h_e2_34.symm, h_e3_34.symm, h_e4_34.symm, h_12_34.symm]
  have hf_41 : f e41 = p := by
    dsimp only [f]; rw [dif_neg (hnot_rem e41 x4 x1 h41 hx4C)]
    simp [h_e1_41.symm, h_e2_41.symm, h_e3_41.symm, h_e4_41.symm, h_12_41.symm, h_34_41.symm]
  refine ⟨f, ?_, ?_⟩
  · intro e; dsimp only [f]; split_ifs
    · exact hf'0 _
    · exact hx0
    · exact hz0
    · exact hpx0
    · exact hpz0
    · exact hp0
  · intro v
    change (∑ e ∈ incEdges src dst v, f e) = 0
    by_cases hvC : v ∈ C
    · rw [← hCeq] at hvC; simp only [mem_insert, mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl
      · rw [hi1, Finset.sum_insert (by simp [h_12_41, h_e1_12.symm]),
          Finset.sum_pair h_e1_41.symm, hf_12, hf_41, hf_e1]
        exact k4_add_self (p + x)
      · rw [hi2, Finset.sum_insert (by simp [h_12_23, h_e2_12.symm]),
          Finset.sum_pair h_e2_23.symm, hf_12, hf_23, hf_e2]
        exact k4_add_self (p + x)
      · rw [hi3, Finset.sum_insert (by simp [h_23_34, h_e3_23.symm]),
          Finset.sum_pair h_e3_34.symm, hf_23, hf_34, hf_e3]
        rw [add_assoc, k4_add_self, add_zero, k4_add_self]
      · rw [hi4, Finset.sum_insert (by simp [h_34_41, h_e4_34.symm]),
          Finset.sum_pair h_e4_41.symm, hf_34, hf_41, hf_e4]
        exact k4_add_self (p + z)
    · have hrem_sum : (∑ e ∈ incEdges src dst v ∩ E_rem, f e) =
          ∑ e' ∈ (incEdges src' dst' (eV ⟨v, hvC⟩)).filter
            (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true)), f' e' := by
        apply Finset.sum_bij (fun e he => eE (Sum.inr ⟨e, (mem_inter.mp he).2⟩))
        · intro e he
          rw [mem_inter, incEdges, mem_filter] at he
          rw [mem_filter, incEdges, mem_filter]
          refine ⟨⟨mem_univ _, ?_⟩,
            fun h => by have := eE.injective h; simp at this,
            fun h => by have := eE.injective h; simp at this⟩
          rw [hsrc', hdst']; simp only [Equiv.symm_apply_apply]
          rcases he.1.2 with hs | hd
          · left; congr 1; exact Subtype.ext hs
          · right; congr 1; exact Subtype.ext hd
        · intro ea_ _ eb_ _ hab_
          have := eE.injective hab_; exact congrArg Subtype.val (Sum.inr.inj this)
        · intro e' he'
          rw [mem_filter, incEdges, mem_filter] at he'
          cases h : eE.symm e' with
          | inl b =>
            exfalso; cases b
            · exact he'.2.1 (eE.symm.injective (by simp [h]))
            · exact he'.2.2 (eE.symm.injective (by simp [h]))
          | inr y =>
            refine ⟨y.1, ?_, by apply eE.symm.injective; simp [h]⟩
            rw [mem_inter, incEdges, mem_filter]
            refine ⟨⟨mem_univ _, ?_⟩, y.2⟩
            have := he'.1.2; rw [hsrc', hdst', h] at this
            rcases this with hs | hd
            · left; exact congrArg Subtype.val (eV.injective hs)
            · right; exact congrArg Subtype.val (eV.injective hd)
        · intro e he; dsimp only [f]; rw [dif_pos (mem_inter.mp he).2]
      have hpart_v : incEdges src dst v =
          (incEdges src dst v ∩ E_rem) ∪ (incEdges src dst v ∩ {e1, e2, e3, e4}) := by
        ext e; simp only [mem_union, mem_inter, mem_insert, mem_singleton]
        constructor
        · intro he
          by_cases hr : e ∈ E_rem
          · exact Or.inl ⟨he, hr⟩
          · right; refine ⟨he, ?_⟩
            have hmeet : src e ∈ C ∨ dst e ∈ C := by
              rw [hE_rem_def, mem_filter] at hr; push Not at hr
              by_cases hs : src e ∈ C; exact Or.inl hs; exact Or.inr (hr (mem_univ _) hs)
            have hnot_cyc : e ≠ e12 ∧ e ≠ e23 ∧ e ≠ e34 ∧ e ≠ e41 := by
              have hincv := (mem_filter.mp he).2
              refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
              · rcases Sym2.eq_iff.mp h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hincv with hv | hv <;>
                  exact hvC (by rw [← hv]; first | rw [h1]; exact hx1C | rw [h2]; exact hx2C | rw [h1]; exact hx2C | rw [h2]; exact hx1C)
              · rcases Sym2.eq_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hincv with hv | hv <;>
                  exact hvC (by rw [← hv]; first | rw [h1]; exact hx2C | rw [h2]; exact hx3C | rw [h1]; exact hx3C | rw [h2]; exact hx2C)
              · rcases Sym2.eq_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hincv with hv | hv <;>
                  exact hvC (by rw [← hv]; first | rw [h1]; exact hx3C | rw [h2]; exact hx4C | rw [h1]; exact hx4C | rw [h2]; exact hx3C)
              · rcases Sym2.eq_iff.mp h41 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hincv with hv | hv <;>
                  exact hvC (by rw [← hv]; first | rw [h1]; exact hx4C | rw [h2]; exact hx1C | rw [h1]; exact hx1C | rw [h2]; exact hx4C)
            have hinc_mem : e ∈ incEdges src dst x1 ∨ e ∈ incEdges src dst x2 ∨
                e ∈ incEdges src dst x3 ∨ e ∈ incEdges src dst x4 := by
              rcases hmeet with hs | hd <;> rw [← hCeq] at * <;> simp only [mem_insert, mem_singleton] at *
              · rcases hs with h | h | h | h
                · left; simp [incEdges, h]
                · right; left; simp [incEdges, h]
                · right; right; left; simp [incEdges, h]
                · right; right; right; simp [incEdges, h]
              · rcases hd with h | h | h | h
                · left; simp [incEdges, h]
                · right; left; simp [incEdges, h]
                · right; right; left; simp [incEdges, h]
                · right; right; right; simp [incEdges, h]
            rcases hinc_mem with h | h | h | h
            · rw [hi1] at h; simp [hnot_cyc.1, hnot_cyc.2.2.2] at h; exact Or.inl h
            · rw [hi2] at h; simp [hnot_cyc.1, hnot_cyc.2.1] at h; exact Or.inr (Or.inl h)
            · rw [hi3] at h; simp [hnot_cyc.2.1, hnot_cyc.2.2.1] at h; exact Or.inr (Or.inr (Or.inl h))
            · rw [hi4] at h; simp [hnot_cyc.2.2.1, hnot_cyc.2.2.2] at h; exact Or.inr (Or.inr (Or.inr h))
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hdisj_v : Disjoint (incEdges src dst v ∩ E_rem) (incEdges src dst v ∩ {e1, e2, e3, e4}) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hr := (mem_inter.mp h1).2
        have hmem : e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by simpa using (mem_inter.mp h2).2
        rcases hmem with h | h | h | h
        · rw [h] at hr; exact hnot_rem e1 x1 u1 he1 hx1C hr
        · rw [h] at hr; exact hnot_rem e2 x2 u2 he2 hx2C hr
        · rw [h] at hr; exact hnot_rem e3 x3 u3 he3 hx3C hr
        · rw [h] at hr; exact hnot_rem e4 x4 u4 he4 hx4C hr
      have he1_v : e1 ∈ incEdges src dst v ↔ v = u1 := by
        rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
        rcases Sym2.eq_iff.mp he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); exact absurd hx1C hvC; rfl
          · rintro rfl; exact Or.inr rfl
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); rfl; exact absurd hx1C hvC
          · rintro rfl; exact Or.inl rfl
      have he2_v : e2 ∈ incEdges src dst v ↔ v = u2 := by
        rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
        rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); exact absurd hx2C hvC; rfl
          · rintro rfl; exact Or.inr rfl
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); rfl; exact absurd hx2C hvC
          · rintro rfl; exact Or.inl rfl
      have he3_v : e3 ∈ incEdges src dst v ↔ v = u3 := by
        rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
        rcases Sym2.eq_iff.mp he3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); exact absurd hx3C hvC; rfl
          · rintro rfl; exact Or.inr rfl
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); rfl; exact absurd hx3C hvC
          · rintro rfl; exact Or.inl rfl
      have he4_v : e4 ∈ incEdges src dst v ↔ v = u4 := by
        rw [incEdges, mem_filter]; simp only [mem_univ, true_and]
        rcases Sym2.eq_iff.mp he4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); exact absurd hx4C hvC; rfl
          · rintro rfl; exact Or.inr rfl
        · rw [h1, h2]; constructor
          · rintro (rfl | rfl); rfl; exact absurd hx4C hvC
          · rintro rfl; exact Or.inl rfl
      have hsum_4 : (∑ e ∈ incEdges src dst v ∩ {e1, e2, e3, e4}, f e) =
          (if v = u1 ∨ v = u2 then x else 0) + (if v = u3 ∨ v = u4 then z else 0) := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
          Finset.sum_insert (by simp [h_e1_e2, h_e1_e3, h_e1_e4]),
          Finset.sum_insert (by simp [h_e2_e3, h_e2_e4]),
          Finset.sum_pair h_e3_e4, hf_e1, hf_e2, hf_e3, hf_e4]
        simp only [he1_v, he2_v, he3_v, he4_v]
        have h12_sum : (if v = u1 then x else 0) + (if v = u2 then x else 0) =
            if v = u1 ∨ v = u2 then x else 0 := by
          by_cases h1 : v = u1 <;> by_cases h2 : v = u2
          · exact absurd (h1.symm.trans h2) hu12
          · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero]
          · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
          · rw [if_neg h1, if_neg h2, if_neg (fun h => h.elim h1 h2), add_zero]
        have h34_sum : (if v = u3 then z else 0) + (if v = u4 then z else 0) =
            if v = u3 ∨ v = u4 then z else 0 := by
          by_cases h3 : v = u3 <;> by_cases h4 : v = u4
          · exact absurd (h3.symm.trans h4) hu34
          · rw [if_pos h3, if_neg h4, if_pos (Or.inl h3), add_zero]
          · rw [if_neg h3, if_pos h4, if_pos (Or.inr h4), zero_add]
          · rw [if_neg h3, if_neg h4, if_neg (fun h => h.elim h3 h4), add_zero]
        rw [← add_assoc, h12_sum, h34_sum]
      have hbal_v : (∑ e' ∈ incEdges src' dst' (eV ⟨v, hvC⟩), f' e') = 0 :=
        hf'bal (eV ⟨v, hvC⟩)
      have hpart_v' : incEdges src' dst' (eV ⟨v, hvC⟩) =
          ((incEdges src' dst' (eV ⟨v, hvC⟩)).filter
            (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true))) ∪
          (incEdges src' dst' (eV ⟨v, hvC⟩) ∩ {eE (Sum.inl false), eE (Sum.inl true)}) := by
        ext e'; simp only [mem_union, mem_filter, mem_inter, mem_insert, mem_singleton]
        constructor
        · intro h
          by_cases h1 : e' = eE (Sum.inl false)
          · exact Or.inr ⟨h, Or.inl h1⟩
          · by_cases h2 : e' = eE (Sum.inl true)
            · exact Or.inr ⟨h, Or.inr h2⟩
            · exact Or.inl ⟨h, h1, h2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj_v' : Disjoint
          ((incEdges src' dst' (eV ⟨v, hvC⟩)).filter
            (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true)))
          (incEdges src' dst' (eV ⟨v, hvC⟩) ∩ {eE (Sum.inl false), eE (Sum.inl true)}) := by
        rw [Finset.disjoint_left]; intro e' h1 h2
        have hn := (mem_filter.mp h1).2
        rcases (by simpa using (mem_inter.mp h2).2 : e' = eE (Sum.inl false) ∨ e' = eE (Sum.inl true)) with rfl | rfl
        · exact hn.1 rfl
        · exact hn.2 rfl
      have hp1_v : eE (Sum.inl false) ∈ incEdges src' dst' (eV ⟨v, hvC⟩) ↔ v = u1 ∨ v = u2 := by
        rw [incEdges, mem_filter, hsrc', hdst']
        simp only [mem_univ, true_and, Equiv.symm_apply_apply, eV.injective.eq_iff, Subtype.mk.injEq]
        constructor <;> rintro (h | h) <;> simp [h]
      have hp2_v : eE (Sum.inl true) ∈ incEdges src' dst' (eV ⟨v, hvC⟩) ↔ v = u3 ∨ v = u4 := by
        rw [incEdges, mem_filter, hsrc', hdst']
        simp only [mem_univ, true_and, Equiv.symm_apply_apply, eV.injective.eq_iff, Subtype.mk.injEq]
        constructor <;> rintro (h | h) <;> simp [h]
      have hne_p12 : eE (Sum.inl false) ≠ eE (Sum.inl true) := fun h => by
        have := eE.injective h; simp at this
      have hsum_2' : (∑ e' ∈ incEdges src' dst' (eV ⟨v, hvC⟩) ∩ {eE (Sum.inl false), eE (Sum.inl true)}, f' e') =
          (if v = u1 ∨ v = u2 then x else 0) + (if v = u3 ∨ v = u4 then z else 0) := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
          Finset.sum_pair hne_p12]
        simp only [hp1_v, hp2_v, x, z]
      rw [hpart_v, Finset.sum_union hdisj_v, hrem_sum, hsum_4, ← hsum_2',
        ← Finset.sum_union hdisj_v', ← hpart_v']
      exact hbal_v

/-- Helper 2 for Step 8: if the paired graph `H + {(u1, u2), (u3, u4)}` is not bridgeless,
extract a subset `X ⊆ Cᶜ` separating `{u1, u2}` from `{u3, u4}` with `(cutH X).card = 1`. -/
private lemma fourCycle_pair_cut {n m : ℕ} (src dst : Fin m → Fin n)
    (hb : IsBridgeless src dst)
    (C : Finset (Fin n)) (E_rem : Finset (Fin m))
    (hE_rem_def : E_rem = univ.filter fun e => src e ∉ C ∧ dst e ∉ C)
    (e1 : Fin m) (u1 u2 u3 u4 : Fin n)
    (hu1C : u1 ∉ C) (hu2C : u2 ∉ C) (hu3C : u3 ∉ C) (hu4C : u4 ∉ C)
    (hcut_u : ∀ X : Finset (Fin n), X ⊆ Cᶜ →
      (cutEdges src dst X).card = (E_rem ∩ cutEdges src dst X).card +
        (if u1 ∈ X then 1 else 0) + (if u2 ∈ X then 1 else 0) +
        (if u3 ∈ X then 1 else 0) + (if u4 ∈ X then 1 else 0))
    (eV : {v : Fin n // v ∉ C} ≃ Fin (Fintype.card {v : Fin n // v ∉ C}))
    (eE : (Bool ⊕ {e : Fin m // e ∈ E_rem}) ≃ Fin (Fintype.card (Bool ⊕ {e : Fin m // e ∈ E_rem})))
    (src' dst' : Fin (Fintype.card (Bool ⊕ {e : Fin m // e ∈ E_rem})) →
      Fin (Fintype.card {v : Fin n // v ∉ C}))
    (hsrc' : ∀ e', src' e' = match eE.symm e' with
      | Sum.inl false => eV ⟨u1, hu1C⟩
      | Sum.inl true => eV ⟨u3, hu3C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨src e, (mem_filter.mp (hE_rem_def ▸ he)).2.1⟩)
    (hdst' : ∀ e', dst' e' = match eE.symm e' with
      | Sum.inl false => eV ⟨u2, hu2C⟩
      | Sum.inl true => eV ⟨u4, hu4C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨dst e, (mem_filter.mp (hE_rem_def ▸ he)).2.2⟩)
    (hnb' : ¬ IsBridgeless src' dst') :
    ∃ X : Finset (Fin n), X ⊆ Cᶜ ∧ u1 ∈ X ∧ u2 ∈ X ∧ u3 ∉ X ∧ u4 ∉ X ∧
      (E_rem ∩ cutEdges src dst X).card = 1 := by
  classical
  let cutH (X : Finset (Fin n)) : Finset (Fin m) := E_rem ∩ cutEdges src dst X
  rw [isBridgeless_iff_cut] at hnb'
  push Not at hnb'
  obtain ⟨S₀, hS₀_card⟩ := hnb'
  let S' : Finset (Fin (Fintype.card {v : Fin n // v ∉ C})) :=
    if eV ⟨u1, hu1C⟩ ∈ S₀ then S₀ else S₀ᶜ
  have hS'_card : (cutEdges src' dst' S').card = 1 := by
    dsimp only [S']; split_ifs
    · exact hS₀_card
    · rw [cutEdges_compl]; exact hS₀_card
  have hu1_S' : eV ⟨u1, hu1C⟩ ∈ S' := by
    dsimp only [S']; split_ifs with h; exact h; exact mem_compl.mpr h
  let X : Finset (Fin n) := Cᶜ.filter fun v => ∃ hv : v ∉ C, eV ⟨v, hv⟩ ∈ S'
  have hXC : X ⊆ Cᶜ := filter_subset _ _
  have hmemX : ∀ v (hv : v ∉ C), v ∈ X ↔ eV ⟨v, hv⟩ ∈ S' := by
    intro v hv; simp [X, hv]
  have hu1X : u1 ∈ X := (hmemX u1 hu1C).mpr hu1_S'
  have hrem_cut : ((cutEdges src' dst' S').filter
      (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true))).card = (cutH X).card := by
    apply Finset.card_bij (fun e' _ =>
      match eE.symm e' with
      | Sum.inl _ => e1
      | Sum.inr z => z.1)
    · intro e' he'
      rw [mem_filter, mem_cutEdges] at he'
      cases h : eE.symm e' with
      | inl b =>
        exfalso; cases b
        · exact he'.2.1 (eE.symm.injective (by simp [h]))
        · exact he'.2.2 (eE.symm.injective (by simp [h]))
      | inr z =>
        dsimp only [cutH]
        rw [mem_inter, mem_cutEdges]
        refine ⟨z.2, ?_⟩
        have hcut := he'.1; rw [hsrc', hdst', h] at hcut
        have hz : z.1 ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact z.2
        have hs := (mem_filter.mp hz).2.1
        have hd := (mem_filter.mp hz).2.2
        simpa [hmemX _ hs, hmemX _ hd] using hcut
    · intro e₁ h₁ e₂ h₂ heq
      rw [mem_filter] at h₁ h₂
      cases h1 : eE.symm e₁ with
      | inl b => exfalso; cases b <;> [exact h₁.2.1 (eE.symm.injective (by simp [h1])); exact h₁.2.2 (eE.symm.injective (by simp [h1]))]
      | inr z₁ =>
        cases h2 : eE.symm e₂ with
        | inl b => exfalso; cases b <;> [exact h₂.2.1 (eE.symm.injective (by simp [h2])); exact h₂.2.2 (eE.symm.injective (by simp [h2]))]
        | inr z₂ =>
          rw [h1, h2] at heq
          apply eE.symm.injective; rw [h1, h2]; congr 1; exact Subtype.ext heq
    · intro e he
      dsimp only [cutH] at he; rw [mem_inter, mem_cutEdges] at he
      refine ⟨eE (Sum.inr ⟨e, he.1⟩), ?_, by simp⟩
      rw [mem_filter, mem_cutEdges]
      refine ⟨?_, fun h => by have := eE.injective h; simp at this,
                  fun h => by have := eE.injective h; simp at this⟩
      rw [hsrc', hdst']; simp only [Equiv.symm_apply_apply]
      have hhe : e ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact he.1
      have hs := (mem_filter.mp hhe).2.1
      have hd := (mem_filter.mp hhe).2.2
      simpa [hmemX _ hs, hmemX _ hd] using he.2
  have hp1_c : eE (Sum.inl false) ∈ cutEdges src' dst' S' ↔ (u1 ∈ X ∧ u2 ∉ X) ∨ (u2 ∈ X ∧ u1 ∉ X) := by
    rw [mem_cutEdges, hsrc', hdst']; simp [hmemX u1 hu1C, hmemX u2 hu2C]
  have hp2_c : eE (Sum.inl true) ∈ cutEdges src' dst' S' ↔ (u3 ∈ X ∧ u4 ∉ X) ∨ (u4 ∈ X ∧ u3 ∉ X) := by
    rw [mem_cutEdges, hsrc', hdst']; simp [hmemX u3 hu3C, hmemX u4 hu4C]
  have hne_p12 : eE (Sum.inl false) ≠ eE (Sum.inl true) := fun h => by
    have := eE.injective h; simp at this
  have hS'_split : (cutEdges src' dst' S').card = (cutH X).card +
      (if eE (Sum.inl false) ∈ cutEdges src' dst' S' then 1 else 0) +
      (if eE (Sum.inl true) ∈ cutEdges src' dst' S' then 1 else 0) := by
    rw [← hrem_cut]
    have hpart : cutEdges src' dst' S' =
        ((cutEdges src' dst' S').filter (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true))) ∪
        (cutEdges src' dst' S' ∩ {eE (Sum.inl false), eE (Sum.inl true)}) := by
      ext e'; simp only [mem_union, mem_filter, mem_inter, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases h1 : e' = eE (Sum.inl false)
        · exact Or.inr ⟨h, Or.inl h1⟩
        · by_cases h2 : e' = eE (Sum.inl true)
          · exact Or.inr ⟨h, Or.inr h2⟩
          · exact Or.inl ⟨h, h1, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint
        ((cutEdges src' dst' S').filter (fun e' => e' ≠ eE (Sum.inl false) ∧ e' ≠ eE (Sum.inl true)))
        (cutEdges src' dst' S' ∩ {eE (Sum.inl false), eE (Sum.inl true)}) := by
      rw [Finset.disjoint_left]; intro e' h1 h2
      have hn := (mem_filter.mp h1).2
      rcases (by simpa using (mem_inter.mp h2).2 : e' = eE (Sum.inl false) ∨ e' = eE (Sum.inl true)) with rfl | rfl
      · exact hn.1 rfl
      · exact hn.2 rfl
    have h2c : (cutEdges src' dst' S' ∩ {eE (Sum.inl false), eE (Sum.inl true)}).card =
        (if eE (Sum.inl false) ∈ cutEdges src' dst' S' then 1 else 0) +
        (if eE (Sum.inl true) ∈ cutEdges src' dst' S' then 1 else 0) := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
        Finset.sum_pair hne_p12]
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hdisj, h2c]; omega
  have hcutH_compl : (cutH (Cᶜ \ X)).card = (cutH X).card := by
    congr 1; ext e; simp only [cutH, mem_inter, mem_cutEdges, mem_sdiff]
    constructor
    · rintro ⟨hr, (⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩)⟩
      · have hhr : e ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact hr
        have hd : dst e ∈ Cᶜ := mem_compl.mpr (mem_filter.mp hhr).2.2
        exact ⟨hr, Or.inr ⟨by by_contra hn; exact h2 ⟨hd, hn⟩, h1⟩⟩
      · have hhr : e ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact hr
        have hs : src e ∈ Cᶜ := mem_compl.mpr (mem_filter.mp hhr).2.1
        exact ⟨hr, Or.inl ⟨by by_contra hn; exact h2 ⟨hs, hn⟩, h1⟩⟩
    · rintro ⟨hr, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · have hhr : e ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact hr
        have hd : dst e ∈ Cᶜ := mem_compl.mpr (mem_filter.mp hhr).2.2
        exact ⟨hr, Or.inr ⟨⟨hd, h2⟩, fun h => h.2 h1⟩⟩
      · have hhr : e ∈ univ.filter fun e => src e ∉ C ∧ dst e ∉ C := by rw [← hE_rem_def]; exact hr
        have hs : src e ∈ Cᶜ := mem_compl.mpr (mem_filter.mp hhr).2.1
        exact ⟨hr, Or.inl ⟨⟨hs, h2⟩, fun h => h.2 h1⟩⟩
  have hb_X : (cutEdges src dst X).card ≠ 1 := (isBridgeless_iff_cut src dst).mp hb X
  have hb_Y : (cutEdges src dst (Cᶜ \ X)).card ≠ 1 := (isBridgeless_iff_cut src dst).mp hb (Cᶜ \ X)
  have hcutX := hcut_u X hXC
  have hcutY := hcut_u (Cᶜ \ X) sdiff_subset
  change (cutEdges src dst X).card = (cutH X).card + _ + _ + _ + _ at hcutX
  change (cutEdges src dst (Cᶜ \ X)).card = (cutH (Cᶜ \ X)).card + _ + _ + _ + _ at hcutY
  rw [hcutH_compl] at hcutY
  have hu1_nY : u1 ∉ Cᶜ \ X := fun h => (mem_sdiff.mp h).2 hu1X
  have hu2_Y : u2 ∈ Cᶜ \ X ↔ u2 ∉ X := by simp [hu2C]
  have hu3_Y : u3 ∈ Cᶜ \ X ↔ u3 ∉ X := by simp [hu3C]
  have hu4_Y : u4 ∈ Cᶜ \ X ↔ u4 ∉ X := by simp [hu4C]
  rw [hS'_card] at hS'_split
  by_cases h2 : u2 ∈ X <;> by_cases h3 : u3 ∈ X <;> by_cases h4 : u4 ∈ X
  · have hp1 : eE (Sum.inl false) ∉ cutEdges src' dst' S' := by rw [hp1_c]; simp [hu1X, h2]
    have hp2 : eE (Sum.inl true) ∉ cutEdges src' dst' S' := by rw [hp2_c]; simp [h3, h4]
    rw [if_neg hp1, if_neg hp2] at hS'_split
    simp only [hu1_nY, hu2_Y, hu3_Y, hu4_Y, h2, h3, h4, not_true_eq_false, ↓reduceIte] at hcutY
    omega
  · have hp1 : eE (Sum.inl false) ∉ cutEdges src' dst' S' := by rw [hp1_c]; simp [hu1X, h2]
    have hp2 : eE (Sum.inl true) ∈ cutEdges src' dst' S' := hp2_c.mpr (Or.inl ⟨h3, h4⟩)
    rw [if_neg hp1, if_pos hp2] at hS'_split
    simp only [hu1_nY, hu2_Y, hu3_Y, hu4_Y, h2, h3, h4, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hcutY
    omega
  · have hp1 : eE (Sum.inl false) ∉ cutEdges src' dst' S' := by rw [hp1_c]; simp [hu1X, h2]
    have hp2 : eE (Sum.inl true) ∈ cutEdges src' dst' S' := hp2_c.mpr (Or.inr ⟨h4, h3⟩)
    rw [if_neg hp1, if_pos hp2] at hS'_split
    simp only [hu1_nY, hu2_Y, hu3_Y, hu4_Y, h2, h3, h4, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hcutY
    omega
  · have hp1 : eE (Sum.inl false) ∉ cutEdges src' dst' S' := by rw [hp1_c]; simp [hu1X, h2]
    have hp2 : eE (Sum.inl true) ∉ cutEdges src' dst' S' := by rw [hp2_c]; simp [h3, h4]
    rw [if_neg hp1, if_neg hp2] at hS'_split
    exact ⟨X, hXC, hu1X, h2, h3, h4, by dsimp only [cutH] at hS'_split; omega⟩
  · have hp1 : eE (Sum.inl false) ∈ cutEdges src' dst' S' := hp1_c.mpr (Or.inl ⟨hu1X, h2⟩)
    have hp2 : eE (Sum.inl true) ∉ cutEdges src' dst' S' := by rw [hp2_c]; simp [h3, h4]
    rw [if_pos hp1, if_neg hp2] at hS'_split
    simp only [hu1_nY, hu2_Y, hu3_Y, hu4_Y, h2, h3, h4, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hcutY
    omega
  · have hp1 : eE (Sum.inl false) ∈ cutEdges src' dst' S' := hp1_c.mpr (Or.inl ⟨hu1X, h2⟩)
    have hp2 : eE (Sum.inl true) ∈ cutEdges src' dst' S' := hp2_c.mpr (Or.inl ⟨h3, h4⟩)
    rw [if_pos hp1, if_pos hp2] at hS'_split
    omega
  · have hp1 : eE (Sum.inl false) ∈ cutEdges src' dst' S' := hp1_c.mpr (Or.inl ⟨hu1X, h2⟩)
    have hp2 : eE (Sum.inl true) ∈ cutEdges src' dst' S' := hp2_c.mpr (Or.inr ⟨h4, h3⟩)
    rw [if_pos hp1, if_pos hp2] at hS'_split
    omega
  · have hp1 : eE (Sum.inl false) ∈ cutEdges src' dst' S' := hp1_c.mpr (Or.inl ⟨hu1X, h2⟩)
    have hp2 : eE (Sum.inl true) ∉ cutEdges src' dst' S' := by rw [hp2_c]; simp [h3, h4]
    rw [if_pos hp1, if_neg hp2] at hS'_split
    simp only [hu1X, h2, h3, h4, ↓reduceIte] at hcutX
    omega

/-- Step 8: 4-cycle reduction in a simple, 3-edge-connected, 3-regular, triangle-free graph. -/
private lemma fourCycle_reduce {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hloop : IsLoopless src dst) (hb : IsBridgeless src dst)
    (hsimp : IsSimple src dst)
    (h3ec : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges src dst S).card)
    (hreg3 : ∀ v : Fin n, (incEdges src dst v).card = 3)
    (htri : ∀ x y z : Fin n, x ≠ y → y ≠ z → z ≠ x →
      (∃ e, s(src e, dst e) = s(x, y)) → (∃ e, s(src e, dst e) = s(y, z)) →
      ¬ ∃ e, s(src e, dst e) = s(z, x))
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab ebc ecd eda : Fin m)
    (heab : s(src eab, dst eab) = s(a, b))
    (hebc : s(src ebc, dst ebc) = s(b, c))
    (hecd : s(src ecd, dst ecd) = s(c, d))
    (heda : s(src eda, dst eda) = s(d, a))
    (ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
      ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
        HasK4Flow s' d' ∨ IsPetersen s' d') :
    HasK4Flow src dst := by
  classical
  let C : Finset (Fin n) := {a, b, c, d}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  -- Helper: unique external edge at a vertex x of the 4-cycle given its 2 cycle edges
  have hex_ext : ∀ (x y z : Fin n) (exy exz : Fin m),
      x ∈ C → y ∈ C → z ∈ C → y ≠ z → x ≠ y → x ≠ z →
      s(src exy, dst exy) = s(x, y) → s(src exz, dst exz) = s(x, z) →
      (∀ w ∈ C, w ≠ x → w ≠ y → w ≠ z → ¬ ∃ e, s(src e, dst e) = s(x, w)) →
      ∃ ex : Fin m, ex ∈ incEdges src dst x ∧ ex ≠ exy ∧ ex ≠ exz ∧
        incEdges src dst x = {exy, exz, ex} ∧ otherEnd src dst x ex ∉ C := by
    intro x y z exy exz _ _ _ hyz hxy hxz h1 h2 hno
    have hne_yz : exy ≠ exz := fun h => by
      subst h; rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨_, hy⟩ | ⟨hy, _⟩
      · exact hyz hy
      · exact hxz hy
    have hxy_inc : exy ∈ incEdges src dst x := by
      rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
      rcases Sym2.eq_iff.mp h1 with ⟨hs, _⟩ | ⟨_, hd⟩; exact Or.inl hs; exact Or.inr hd
    have hxz_inc : exz ∈ incEdges src dst x := by
      rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
      rcases Sym2.eq_iff.mp h2 with ⟨hs, _⟩ | ⟨_, hd⟩; exact Or.inl hs; exact Or.inr hd
    have hsub : ({exy, exz} : Finset (Fin m)) ⊆ incEdges src dst x := by
      intro e he; rcases mem_insert.mp he with rfl | h'
      · exact hxy_inc
      · rw [mem_singleton.mp h']; exact hxz_inc
    have hrem_card : (incEdges src dst x \ {exy, exz}).card = 1 := by
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hne_yz, hreg3 x] at hc; omega
    obtain ⟨ex, hex_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hex_mem : ex ∈ incEdges src dst x \ {exy, exz} := by rw [hex_eq]; simp
    have hex_inc : ex ∈ incEdges src dst x := (mem_sdiff.mp hex_mem).1
    have hex_ne : ex ≠ exy ∧ ex ≠ exz := by
      have h' := (mem_sdiff.mp hex_mem).2; simpa [not_or] using h'
    have hinc_eq : incEdges src dst x = {exy, exz, ex} := by
      have h1' := Finset.sdiff_union_of_subset hsub
      rw [hex_eq] at h1'
      ext e; rw [← h1']; simp only [mem_union, mem_singleton, mem_insert]; tauto
    have hoth_notC : otherEnd src dst x ex ∉ C := by
      intro hw
      have hspec := otherEnd_spec hloop hex_inc
      by_cases hwy : otherEnd src dst x ex = y
      · apply hex_ne.1; exact hsimp ex exy (hspec.2.trans (by rw [hwy, h1]))
      · by_cases hwz : otherEnd src dst x ex = z
        · apply hex_ne.2; exact hsimp ex exz (hspec.2.trans (by rw [hwz, h2]))
        · exact hno (otherEnd src dst x ex) hw hspec.1 hwy hwz ⟨ex, hspec.2⟩
    exact ⟨ex, hex_inc, hex_ne.1, hex_ne.2, hinc_eq, hoth_notC⟩
  have hno_ac : ¬ ∃ e, s(src e, dst e) = s(a, c) := fun ⟨e, he⟩ =>
    htri a b c hab hbc hac.symm ⟨eab, heab⟩ ⟨ebc, hebc⟩ ⟨e, he.trans Sym2.eq_swap⟩
  have hno_bd : ¬ ∃ e, s(src e, dst e) = s(b, d) := fun ⟨e, he⟩ =>
    htri b c d hbc hcd hbd.symm ⟨ebc, hebc⟩ ⟨ecd, hecd⟩ ⟨e, he.trans Sym2.eq_swap⟩
  obtain ⟨ea, hea_inc, hea_ne_ab, hea_ne_da, hinc_a, hua_notC⟩ :=
    hex_ext a b d eab eda (by simp [C]) (by simp [C]) (by simp [C]) hbd hab had
      heab (heda.trans Sym2.eq_swap) (fun w hw hwa hwb hwd => by
        have hwc : w = c := by simp [C] at hw; tauto
        subst hwc; exact hno_ac)
  obtain ⟨eb, heb_inc, heb_ne_ab, heb_ne_bc, hinc_b, hub_notC⟩ :=
    hex_ext b a c eab ebc (by simp [C]) (by simp [C]) (by simp [C]) hac hab.symm hbc
      (heab.trans Sym2.eq_swap) hebc (fun w hw hwb hwa hwc => by
        have hwd : w = d := by simp [C] at hw; tauto
        subst hwd; exact hno_bd)
  obtain ⟨ec, hec_inc, hec_ne_bc, hec_ne_cd, hinc_c, huc_notC⟩ :=
    hex_ext c b d ebc ecd (by simp [C]) (by simp [C]) (by simp [C]) hbd hbc.symm hcd
      (hebc.trans Sym2.eq_swap) hecd (fun w hw hwc hwb hwd => by
        have hwa : w = a := by simp [C] at hw; tauto
        subst hwa; exact fun ⟨e, he⟩ => hno_ac ⟨e, he.trans Sym2.eq_swap⟩)
  obtain ⟨ed, hed_inc, hed_ne_cd, hed_ne_da, hinc_d, hud_notC⟩ :=
    hex_ext d c a ecd eda (by simp [C]) (by simp [C]) (by simp [C]) hac.symm hcd.symm had.symm
      (hecd.trans Sym2.eq_swap) heda (fun w hw hwd hwc hwa => by
        have hwb : w = b := by simp [C] at hw; tauto
        subst hwb; exact fun ⟨e, he⟩ => hno_bd ⟨e, he.trans Sym2.eq_swap⟩)
  set ua := otherEnd src dst a ea
  set ub := otherEnd src dst b eb
  set uc := otherEnd src dst c ec
  set ud := otherEnd src dst d ed
  have hea_p : s(src ea, dst ea) = s(a, ua) := (otherEnd_spec hloop hea_inc).2
  have heb_p : s(src eb, dst eb) = s(b, ub) := (otherEnd_spec hloop heb_inc).2
  have hec_p : s(src ec, dst ec) = s(c, uc) := (otherEnd_spec hloop hec_inc).2
  have hed_p : s(src ed, dst ed) = s(d, ud) := (otherEnd_spec hloop hed_inc).2
  have huab : ua ≠ ub := fun h => by
    apply htri a b ua hab (fun h' => hua_notC (by simp [C, h'])) (fun h' => hua_notC (by simp [C, h'.symm]))
      ⟨eab, heab⟩ ⟨eb, heb_p.trans (by rw [← h])⟩ ⟨ea, hea_p.trans Sym2.eq_swap⟩
  have hubc : ub ≠ uc := fun h => by
    apply htri b c ub hbc (fun h' => hub_notC (by simp [C, h'])) (fun h' => hub_notC (by simp [C, h'.symm]))
      ⟨ebc, hebc⟩ ⟨ec, hec_p.trans (by rw [← h])⟩ ⟨eb, heb_p.trans Sym2.eq_swap⟩
  have hucd : uc ≠ ud := fun h => by
    apply htri c d uc hcd (fun h' => huc_notC (by simp [C, h'])) (fun h' => huc_notC (by simp [C, h'.symm]))
      ⟨ecd, hecd⟩ ⟨ed, hed_p.trans (by rw [← h])⟩ ⟨ec, hec_p.trans Sym2.eq_swap⟩
  have huda : ud ≠ ua := fun h => by
    apply htri d a ud had.symm (fun h' => hud_notC (by simp [C, h'])) (fun h' => hud_notC (by simp [C, h'.symm]))
      ⟨eda, heda⟩ ⟨ea, hea_p.trans (by rw [← h])⟩ ⟨ed, hed_p.trans Sym2.eq_swap⟩
  -- Pairwise distinctness of the 8 edges meeting C
  have hpair_ne : ∀ (e₁ e₂ : Fin m) (x₁ y₁ x₂ y₂ : Fin n),
      s(src e₁, dst e₁) = s(x₁, y₁) → s(src e₂, dst e₂) = s(x₂, y₂) →
      x₁ ∈ C → x₂ ∈ C → x₁ ≠ x₂ → (y₁ ∉ C ∨ y₂ ∉ C) → e₁ ≠ e₂ := by
    intro e₁ e₂ x₁ y₁ x₂ y₂ h1 h2 hx₁ hx₂ hne hy hEq
    subst hEq
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, hb1⟩
    · exact hne ha1
    · rcases hy with hy1 | hy2
      · exact hy1 (hb1 ▸ hx₂)
      · exact hy2 (ha1 ▸ hx₁)
  have h_ea_eb : ea ≠ eb := hpair_ne ea eb a ua b ub hea_p heb_p (by simp [C]) (by simp [C]) hab (Or.inl hua_notC)
  have h_ea_ec : ea ≠ ec := hpair_ne ea ec a ua c uc hea_p hec_p (by simp [C]) (by simp [C]) hac (Or.inl hua_notC)
  have h_ea_ed : ea ≠ ed := hpair_ne ea ed a ua d ud hea_p hed_p (by simp [C]) (by simp [C]) had (Or.inl hua_notC)
  have h_eb_ec : eb ≠ ec := hpair_ne eb ec b ub c uc heb_p hec_p (by simp [C]) (by simp [C]) hbc (Or.inl hub_notC)
  have h_eb_ed : eb ≠ ed := hpair_ne eb ed b ub d ud heb_p hed_p (by simp [C]) (by simp [C]) hbd (Or.inl hub_notC)
  have h_ec_ed : ec ≠ ed := hpair_ne ec ed c uc d ud hec_p hed_p (by simp [C]) (by simp [C]) hcd (Or.inl huc_notC)
  have h_ab_bc : eab ≠ ebc := fun h => by
    subst h; rcases Sym2.eq_iff.mp (heab.symm.trans hebc) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have h_ab_cd : eab ≠ ecd := fun h => by
    subst h; rcases Sym2.eq_iff.mp (heab.symm.trans hecd) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hac h1
    · exact had h1
  have h_ab_da : eab ≠ eda := fun h => by
    subst h; rcases Sym2.eq_iff.mp (heab.symm.trans heda) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact had h1
    · exact hbd h2
  have h_bc_cd : ebc ≠ ecd := fun h => by
    subst h; rcases Sym2.eq_iff.mp (hebc.symm.trans hecd) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hbd h1
  have h_bc_da : ebc ≠ eda := fun h => by
    subst h; rcases Sym2.eq_iff.mp (hebc.symm.trans heda) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbd h1
    · exact hab h1.symm
  have h_cd_da : ecd ≠ eda := fun h => by
    subst h; rcases Sym2.eq_iff.mp (hecd.symm.trans heda) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcd h1
    · exact hac h1.symm
  let E_rem : Finset (Fin m) := univ.filter fun e => src e ∉ C ∧ dst e ∉ C
  have hE_rem_card_lt : E_rem.card + 2 < m := by
    have hdisj : Disjoint E_rem ({eab, ebc, ecd} : Finset (Fin m)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hnot := (mem_filter.mp h1).2
      rcases mem_insert.mp h2 with rfl | h2'
      · rcases Sym2.eq_iff.mp heab with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact hnot.1 (by simp [C, hs])
        · exact hnot.2 (by simp [C, hd])
      · rcases mem_insert.mp h2' with rfl | h2''
        · rcases Sym2.eq_iff.mp hebc with ⟨hs, _⟩ | ⟨_, hd⟩
          · exact hnot.1 (by simp [C, hs])
          · exact hnot.2 (by simp [C, hd])
        · rw [mem_singleton.mp h2''] at hnot
          rcases Sym2.eq_iff.mp hecd with ⟨hs, _⟩ | ⟨_, hd⟩
          · exact hnot.1 (by simp [C, hs])
          · exact hnot.2 (by simp [C, hd])
    have h3card : ({eab, ebc, ecd} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h_bc_cd]
      simp [h_ab_bc, h_ab_cd]
    have hle : (E_rem ∪ {eab, ebc, ecd}).card ≤ m := by
      simpa using Finset.card_le_univ (E_rem ∪ {eab, ebc, ecd})
    rw [Finset.card_union_of_disjoint hdisj, h3card] at hle
    omega
  -- Helper: cut size of X ⊆ Cᶜ in G equals cutH X + #{i ∈ {a,b,c,d} | u_i ∈ X}
  let cutH (X : Finset (Fin n)) : Finset (Fin m) := E_rem ∩ cutEdges src dst X
  have hcut_C : ∀ X : Finset (Fin n), X ⊆ Cᶜ →
      (cutEdges src dst X).card = (cutH X).card +
        (if ua ∈ X then 1 else 0) + (if ub ∈ X then 1 else 0) +
        (if uc ∈ X then 1 else 0) + (if ud ∈ X then 1 else 0) := by
    intro X hXC
    have hX_notC : ∀ w ∈ C, w ∉ X := fun w hw hX => (mem_compl.mp (hXC hX)) hw
    have ha_nX := hX_notC a (by simp [C])
    have hb_nX := hX_notC b (by simp [C])
    have hc_nX := hX_notC c (by simp [C])
    have hd_nX := hX_notC d (by simp [C])
    have hea_c : ea ∈ cutEdges src dst X ↔ ua ∈ X := by
      rw [mem_cutEdges]; rcases Sym2.eq_iff.mp hea_p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha_nX]
    have heb_c : eb ∈ cutEdges src dst X ↔ ub ∈ X := by
      rw [mem_cutEdges]; rcases Sym2.eq_iff.mp heb_p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hb_nX]
    have hec_c : ec ∈ cutEdges src dst X ↔ uc ∈ X := by
      rw [mem_cutEdges]; rcases Sym2.eq_iff.mp hec_p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hc_nX]
    have hed_c : ed ∈ cutEdges src dst X ↔ ud ∈ X := by
      rw [mem_cutEdges]; rcases Sym2.eq_iff.mp hed_p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hd_nX]
    have hpart : cutEdges src dst X = cutH X ∪ (cutEdges src dst X ∩ {ea, eb, ec, ed}) := by
      ext e; simp only [mem_union, cutH, mem_inter, mem_insert, mem_singleton]
      constructor
      · intro he
        by_cases hrem : e ∈ E_rem
        · exact Or.inl ⟨hrem, he⟩
        · right; refine ⟨he, ?_⟩
          have hmeet : src e ∈ C ∨ dst e ∈ C := by
            dsimp only [E_rem] at hrem; rw [mem_filter] at hrem; push Not at hrem
            by_cases hs : src e ∈ C; exact Or.inl hs; exact Or.inr (hrem (mem_univ _) hs)
          -- e cannot be a cycle edge since X ⊆ Cᶜ
          have hnot_cyc : e ≠ eab ∧ e ≠ ebc ∧ e ≠ ecd ∧ e ≠ eda := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; rw [mem_cutEdges] at he)
            · rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha_nX, hb_nX] at he
            · rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hb_nX, hc_nX] at he
            · rcases Sym2.eq_iff.mp hecd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hc_nX, hd_nX] at he
            · rcases Sym2.eq_iff.mp heda with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hd_nX, ha_nX] at he
          have hinc_mem : e ∈ incEdges src dst a ∨ e ∈ incEdges src dst b ∨
              e ∈ incEdges src dst c ∨ e ∈ incEdges src dst d := by
            rcases hmeet with hs | hd
            · simp only [C, mem_insert, mem_singleton] at hs
              rcases hs with h | h | h | h
              · left; simp [incEdges, h]
              · right; left; simp [incEdges, h]
              · right; right; left; simp [incEdges, h]
              · right; right; right; simp [incEdges, h]
            · simp only [C, mem_insert, mem_singleton] at hd
              rcases hd with h | h | h | h
              · left; simp [incEdges, h]
              · right; left; simp [incEdges, h]
              · right; right; left; simp [incEdges, h]
              · right; right; right; simp [incEdges, h]
          rcases hinc_mem with h | h | h | h
          · rw [hinc_a] at h; simp [hnot_cyc.1, hnot_cyc.2.2.2] at h; exact Or.inl h
          · rw [hinc_b] at h; simp [hnot_cyc.1, hnot_cyc.2.1] at h; exact Or.inr (Or.inl h)
          · rw [hinc_c] at h; simp [hnot_cyc.2.1, hnot_cyc.2.2.1] at h; exact Or.inr (Or.inr (Or.inl h))
          · rw [hinc_d] at h; simp [hnot_cyc.2.2.1, hnot_cyc.2.2.2] at h; exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨_, he⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint (cutH X) (cutEdges src dst X ∩ {ea, eb, ec, ed}) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hrem := (mem_filter.mp (mem_inter.mp h1).1).2
      have hmem := (mem_inter.mp h2).2
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rcases Sym2.eq_iff.mp hea_p with ⟨h, _⟩ | ⟨_, h⟩
        · exact hrem.1 (by simp [C, h])
        · exact hrem.2 (by simp [C, h])
      · rcases Sym2.eq_iff.mp heb_p with ⟨h, _⟩ | ⟨_, h⟩
        · exact hrem.1 (by simp [C, h])
        · exact hrem.2 (by simp [C, h])
      · rcases Sym2.eq_iff.mp hec_p with ⟨h, _⟩ | ⟨_, h⟩
        · exact hrem.1 (by simp [C, h])
        · exact hrem.2 (by simp [C, h])
      · rcases Sym2.eq_iff.mp hed_p with ⟨h, _⟩ | ⟨_, h⟩
        · exact hrem.1 (by simp [C, h])
        · exact hrem.2 (by simp [C, h])
    have h4card : (cutEdges src dst X ∩ {ea, eb, ec, ed}).card =
        (if ua ∈ X then 1 else 0) + (if ub ∈ X then 1 else 0) +
        (if uc ∈ X then 1 else 0) + (if ud ∈ X then 1 else 0) := by
      have hsum : (cutEdges src dst X ∩ {ea, eb, ec, ed}).card =
          ∑ e ∈ ({ea, eb, ec, ed} : Finset (Fin m)), if e ∈ cutEdges src dst X then 1 else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      rw [hsum, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h_ec_ed]
      · simp only [hea_c, heb_c, hec_c, hed_c]; omega
      · simp [h_eb_ec, h_eb_ed]
      · simp [h_ea_eb, h_ea_ec, h_ea_ed]
    rw [hpart, Finset.card_union_of_disjoint hdisj, h4card]; omega
  -- Helper: test pairing (u1, u2) and (u3, u4) on H = G - C
  have htry_pair : ∀ (x1 x2 x3 x4 : Fin n) (e12 e23 e34 e41 e1 e2 e3 e4 : Fin m)
      (u1 u2 u3 u4 : Fin n),
      ({x1, x2, x3, x4} : Finset (Fin n)) = C →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      s(src e12, dst e12) = s(x1, x2) → s(src e23, dst e23) = s(x2, x3) →
      s(src e34, dst e34) = s(x3, x4) → s(src e41, dst e41) = s(x4, x1) →
      s(src e1, dst e1) = s(x1, u1) → s(src e2, dst e2) = s(x2, u2) →
      s(src e3, dst e3) = s(x3, u3) → s(src e4, dst e4) = s(x4, u4) →
      incEdges src dst x1 = {e12, e41, e1} →
      incEdges src dst x2 = {e12, e23, e2} →
      incEdges src dst x3 = {e23, e34, e3} →
      incEdges src dst x4 = {e34, e41, e4} →
      u1 ∉ C → u2 ∉ C → u3 ∉ C → u4 ∉ C →
      u1 ≠ u2 → u3 ≠ u4 →
      ({e1, e2, e3, e4} : Finset (Fin m)) = {ea, eb, ec, ed} →
      (∀ X : Finset (Fin n), X ⊆ Cᶜ → (cutEdges src dst X).card = (cutH X).card +
        (if u1 ∈ X then 1 else 0) + (if u2 ∈ X then 1 else 0) +
        (if u3 ∈ X then 1 else 0) + (if u4 ∈ X then 1 else 0)) →
      HasK4Flow src dst ∨
      ∃ X : Finset (Fin n), X ⊆ Cᶜ ∧ u1 ∈ X ∧ u2 ∈ X ∧ u3 ∉ X ∧ u4 ∉ X ∧ (cutH X).card = 1 := by
    intro x1 x2 x3 x4 e12 e23 e34 e41 e1 e2 e3 e4 u1 u2 u3 u4 hCeq
      hx12 hx13 hx14 hx23 hx24 hx34 h12 h23 h34 h41 he1 he2 he3 he4
      hi1 hi2 hi3 hi4 hu1C hu2C hu3C hu4C hu12 hu34 h4eq hcut_u
    let V' := {v : Fin n // v ∉ C}
    let E' := Bool ⊕ {e : Fin m // e ∈ E_rem}
    let eV : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
    let eE : E' ≃ Fin (Fintype.card E') := Fintype.equivFin E'
    let src' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e' =>
      match eE.symm e' with
      | Sum.inl false => eV ⟨u1, hu1C⟩
      | Sum.inl true => eV ⟨u3, hu3C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨src e, (mem_filter.mp he).2.1⟩
    let dst' : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e' =>
      match eE.symm e' with
      | Sum.inl false => eV ⟨u2, hu2C⟩
      | Sum.inl true => eV ⟨u4, hu4C⟩
      | Sum.inr ⟨e, he⟩ => eV ⟨dst e, (mem_filter.mp he).2.2⟩
    have hn'_eq : Fintype.card V' = n - 4 := by
      have h1 : Fintype.card V' = Cᶜ.card := by
        rw [← Fintype.card_coe]; apply Fintype.card_congr
        exact { toFun := fun ⟨v, hv⟩ => ⟨v, mem_compl.mpr hv⟩,
                invFun := fun ⟨v, hv⟩ => ⟨v, mem_compl.mp hv⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h2 : C.card + Cᶜ.card = n := by simp
      omega
    have hm'_eq : Fintype.card E' = E_rem.card + 2 := by
      rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe]; omega
    have hloop' : IsLoopless src' dst' := by
      intro e' heq
      dsimp only [src', dst'] at heq
      cases h : eE.symm e' with
      | inl b =>
        rw [h] at heq; cases b
        · exact hu12 (congrArg Subtype.val (eV.injective heq))
        · exact hu34 (congrArg Subtype.val (eV.injective heq))
      | inr z =>
        rw [h] at heq
        exact hloop z.1 (congrArg Subtype.val (eV.injective heq))
    by_cases hb' : IsBridgeless src' dst'
    · left
      have hf' : HasK4Flow src' dst' :=
        (ih (Fintype.card V') (Fintype.card E') (by omega) (by omega) src' dst' hloop' hb').resolve_right
          (not_isPetersen_of_lt (by omega))
      exact fourCycle_pair_flow src dst C E_rem rfl x1 x2 x3 x4 e12 e23 e34 e41 e1 e2 e3 e4
        u1 u2 u3 u4 hCeq hx12 hx13 hx14 hx23 hx24 hx34 h12 h23 h34 h41 he1 he2 he3 he4
        hi1 hi2 hi3 hi4 hu1C hu2C hu3C hu4C hu12 hu34 eV eE src' dst' (fun _ => rfl) (fun _ => rfl) hf'
    · right
      exact fourCycle_pair_cut src dst hb C E_rem rfl e1 u1 u2 u3 u4 hu1C hu2C hu3C hu4C
        hcut_u eV eE src' dst' (fun _ => rfl) (fun _ => rfl) hb'
  -- Try pairing 1: (ua, ub) & (uc, ud)
  rcases htry_pair a b c d eab ebc ecd eda ea eb ec ed ua ub uc ud
      rfl hab hac had hbc hbd hcd heab hebc hecd heda hea_p heb_p hec_p hed_p
      hinc_a hinc_b hinc_c hinc_d hua_notC hub_notC huc_notC hud_notC huab hucd rfl hcut_C with
    hflow | ⟨X₁, hX₁C, hua1, hub1, huc1, hud1, hcutH1⟩
  · exact hflow
  -- Try pairing 2: (ua, ud) & (uc, ub) via reversed cycle (a, d, c, b)
  have hC_rev : ({a, d, c, b} : Finset (Fin n)) = C := by
    ext x; simp only [C, mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have h4_rev : ({ea, ed, ec, eb} : Finset (Fin m)) = {ea, eb, ec, ed} := by
    ext e; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hinc_a' : incEdges src dst a = {eda, eab, ea} := by
    rw [hinc_a]; ext e; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hinc_d' : incEdges src dst d = {eda, ecd, ed} := by
    rw [hinc_d]; ext e; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hinc_c' : incEdges src dst c = {ecd, ebc, ec} := by
    rw [hinc_c]; ext e; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hinc_b' : incEdges src dst b = {ebc, eab, eb} := by
    rw [hinc_b]; ext e; simp only [mem_insert, mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  rcases htry_pair a d c b eda ecd ebc eab ea ed ec eb ua ud uc ub
      hC_rev had hac hab hcd.symm hbd.symm hbc.symm
      (heda.trans Sym2.eq_swap) (hecd.trans Sym2.eq_swap) (hebc.trans Sym2.eq_swap) (heab.trans Sym2.eq_swap)
      hea_p hed_p hec_p heb_p
      hinc_a' hinc_d' hinc_c' hinc_b' hua_notC hud_notC huc_notC hub_notC huda.symm hubc.symm
      h4_rev (fun X hX => by have := hcut_C X hX; omega) with
    hflow | ⟨X₂, hX₂C, hua2, hud2, huc2, hub2, hcutH2⟩
  · exact hflow
  -- Both failed: 4 corners contradiction (8 ≤ 4) via cut_four_corners on H!
  exfalso
  let eH : {e : Fin m // e ∈ E_rem} ≃ Fin E_rem.card := Fintype.equivFinOfCardEq (Fintype.card_coe E_rem)
  let sH : Fin E_rem.card → Fin n := fun e' => src (eH.symm e').1
  let dH : Fin E_rem.card → Fin n := fun e' => dst (eH.symm e').1
  have hcutH_eq : ∀ Z : Finset (Fin n), (cutEdges sH dH Z).card = (cutH Z).card := by
    intro Z
    apply Finset.card_bij (fun e' _ => (eH.symm e').1)
    · intro e' he'; rw [mem_cutEdges] at he'
      dsimp only [cutH]; rw [mem_inter, mem_cutEdges]; exact ⟨(eH.symm e').2, he'⟩
    · intro e₁ _ e₂ _ h; exact eH.symm.injective (Subtype.ext h)
    · intro e he; dsimp only [cutH] at he; rw [mem_inter, mem_cutEdges] at he
      exact ⟨eH ⟨e, he.1⟩, by rw [mem_cutEdges]; simpa [sH, dH] using he.2, by simp⟩
  have hfc := cut_four_corners sH dH X₁ X₂
  have hZ4_eq : (cutEdges sH dH (X₁ ∪ X₂)ᶜ).card = (cutH (Cᶜ \ (X₁ ∪ X₂))).card := by
    rw [hcutH_eq]
    congr 1; ext e; simp only [cutH, mem_inter, mem_cutEdges, mem_compl, mem_sdiff]
    constructor
    · rintro ⟨hr, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · have hs : src e ∉ C := (mem_filter.mp hr).2.1
        have hd : dst e ∉ C := (mem_filter.mp hr).2.2
        exact ⟨hr, Or.inl ⟨⟨hs, h1⟩, fun h => h2 h.2⟩⟩
      · have hs : src e ∉ C := (mem_filter.mp hr).2.1
        have hd : dst e ∉ C := (mem_filter.mp hr).2.2
        exact ⟨hr, Or.inr ⟨⟨hd, h1⟩, fun h => h2 h.2⟩⟩
    · rintro ⟨hr, (⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩)⟩
      · have hd : dst e ∉ C := (mem_filter.mp hr).2.2
        exact ⟨hr, Or.inl ⟨h1, fun hn => h2 ⟨hd, hn⟩⟩⟩
      · have hs : src e ∉ C := (mem_filter.mp hr).2.1
        exact ⟨hr, Or.inr ⟨h1, fun hn => h2 ⟨hs, hn⟩⟩⟩
  rw [hcutH_eq X₁, hcutH_eq X₂, hcutH_eq (X₁ ∩ X₂), hcutH_eq (X₁ \ X₂), hcutH_eq (X₂ \ X₁), hZ4_eq,
    hcutH1, hcutH2] at hfc
  -- Each of the 4 corners contains exactly 1 of {ua, ub, uc, ud} and lies in Cᶜ
  have hZ1_ge : 2 ≤ (cutH (X₁ ∩ X₂)).card := by
    have hsub : X₁ ∩ X₂ ⊆ Cᶜ := Finset.inter_subset_left.trans hX₁C
    have hc := hcut_C (X₁ ∩ X₂) hsub
    have h3 := h3ec (X₁ ∩ X₂) ⟨ua, mem_inter.mpr ⟨hua1, hua2⟩⟩
      ⟨a, mem_compl.mpr (fun h => (mem_compl.mp (hsub h)) (by simp [C]))⟩
    simp [hua1, hua2, hub2, huc1, hud1] at hc; omega
  have hZ2_ge : 2 ≤ (cutH (X₁ \ X₂)).card := by
    have hsub : X₁ \ X₂ ⊆ Cᶜ := sdiff_subset.trans hX₁C
    have hc := hcut_C (X₁ \ X₂) hsub
    have h3 := h3ec (X₁ \ X₂) ⟨ub, mem_sdiff.mpr ⟨hub1, hub2⟩⟩
      ⟨a, mem_compl.mpr (fun h => (mem_compl.mp (hsub h)) (by simp [C]))⟩
    simp [hua2, hub1, hub2, huc1, hud1] at hc; omega
  have hZ3_ge : 2 ≤ (cutH (X₂ \ X₁)).card := by
    have hsub : X₂ \ X₁ ⊆ Cᶜ := sdiff_subset.trans hX₂C
    have hc := hcut_C (X₂ \ X₁) hsub
    have h3 := h3ec (X₂ \ X₁) ⟨ud, mem_sdiff.mpr ⟨hud2, hud1⟩⟩
      ⟨a, mem_compl.mpr (fun h => (mem_compl.mp (hsub h)) (by simp [C]))⟩
    simp [hua1, hub2, huc2, hud1, hud2] at hc; omega
  have hZ4_ge : 2 ≤ (cutH (Cᶜ \ (X₁ ∪ X₂))).card := by
    have hsub : Cᶜ \ (X₁ ∪ X₂) ⊆ Cᶜ := sdiff_subset
    have hc := hcut_C (Cᶜ \ (X₁ ∪ X₂)) hsub
    have h3 := h3ec (Cᶜ \ (X₁ ∪ X₂)) ⟨uc, mem_sdiff.mpr ⟨mem_compl.mpr huc_notC, by simp [huc1, huc2]⟩⟩
      ⟨a, mem_compl.mpr (fun h => (mem_compl.mp (hsub h)) (by simp [C]))⟩
    simp [hua1, hub1, huc1, huc2, hud2, huc_notC] at hc; omega
  omega

private lemma inj_vec10 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : α)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h06 : v0 ≠ v6) (h07 : v0 ≠ v7) (h08 : v0 ≠ v8) (h09 : v0 ≠ v9)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7) (h18 : v1 ≠ v8) (h19 : v1 ≠ v9)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h27 : v2 ≠ v7) (h28 : v2 ≠ v8) (h29 : v2 ≠ v9)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h38 : v3 ≠ v8) (h39 : v3 ≠ v9)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7) (h48 : v4 ≠ v8) (h49 : v4 ≠ v9)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7) (h58 : v5 ≠ v8) (h59 : v5 ≠ v9)
    (h67 : v6 ≠ v7) (h68 : v6 ≠ v8) (h69 : v6 ≠ v9)
    (h78 : v7 ≠ v8) (h79 : v7 ≠ v9) (h89 : v8 ≠ v9) :
    Function.Injective (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) := by
  have hlt : ∀ i j : Fin 10, i.val < j.val →
      (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) i ≠
      (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    match i with
    | 0 => match j with
      | 1 => exact h01 | 2 => exact h02 | 3 => exact h03 | 4 => exact h04 | 5 => exact h05
      | 6 => exact h06 | 7 => exact h07 | 8 => exact h08 | 9 => exact h09 | 0 => omega | _ + 10 => omega
    | 1 => match j with
      | 2 => exact h12 | 3 => exact h13 | 4 => exact h14 | 5 => exact h15 | 6 => exact h16
      | 7 => exact h17 | 8 => exact h18 | 9 => exact h19 | 0 => omega | 1 => omega | _ + 10 => omega
    | 2 => match j with
      | 3 => exact h23 | 4 => exact h24 | 5 => exact h25 | 6 => exact h26 | 7 => exact h27
      | 8 => exact h28 | 9 => exact h29 | 0 => omega | 1 => omega | 2 => omega | _ + 10 => omega
    | 3 => match j with
      | 4 => exact h34 | 5 => exact h35 | 6 => exact h36 | 7 => exact h37 | 8 => exact h38
      | 9 => exact h39 | 0 => omega | 1 => omega | 2 => omega | 3 => omega | _ + 10 => omega
    | 4 => match j with
      | 5 => exact h45 | 6 => exact h46 | 7 => exact h47 | 8 => exact h48 | 9 => exact h49
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | _ + 10 => omega
    | 5 => match j with
      | 6 => exact h56 | 7 => exact h57 | 8 => exact h58 | 9 => exact h59
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | _ + 10 => omega
    | 6 => match j with
      | 7 => exact h67 | 8 => exact h68 | 9 => exact h69
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | _ + 10 => omega
    | 7 => match j with
      | 8 => exact h78 | 9 => exact h79
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | 7 => omega | _ + 10 => omega
    | 8 => match j with
      | 9 => exact h89
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | 7 => omega | 8 => omega | _ + 10 => omega
    | 9 => omega
    | _ + 10 => omega
  intro i j hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact absurd hij (hlt i j h)
  · exact Fin.ext h
  · exact absurd hij.symm (hlt j i h)

private lemma pAdj_imp_of_15 {α : Type*} (R : α → α → Prop) (hR : ∀ {x y}, R x y → R y x)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : α)
    (h01 : R v0 v1) (h02 : R v0 v2) (h03 : R v0 v3)
    (h14 : R v1 v4) (h15 : R v1 v5) (h26 : R v2 v6) (h27 : R v2 v7)
    (h38 : R v3 v8) (h39 : R v3 v9) (h46 : R v4 v6) (h48 : R v4 v8)
    (h57 : R v5 v7) (h59 : R v5 v9) (h69 : R v6 v9) (h78 : R v7 v8) :
    ∀ i j : Fin 10, pAdj i j = true →
      R ((![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) i)
        ((![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) j) := by
  have hlt : ∀ i j : Fin 10, i.val < j.val → pAdj i j = true →
      R ((![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) i)
        ((![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : Fin 10 → α) j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hlt_ij hp
    dsimp only at hlt_ij
    match i with
    | 0 => match j with
      | 1 => exact h01 | 2 => exact h02 | 3 => exact h03
      | 4 => exact absurd hp (by change pAdj 0 4 ≠ true; decide)
      | 5 => exact absurd hp (by change pAdj 0 5 ≠ true; decide)
      | 6 => exact absurd hp (by change pAdj 0 6 ≠ true; decide)
      | 7 => exact absurd hp (by change pAdj 0 7 ≠ true; decide)
      | 8 => exact absurd hp (by change pAdj 0 8 ≠ true; decide)
      | 9 => exact absurd hp (by change pAdj 0 9 ≠ true; decide)
      | 0 => omega | _ + 10 => omega
    | 1 => match j with
      | 4 => exact h14 | 5 => exact h15
      | 2 => exact absurd hp (by change pAdj 1 2 ≠ true; decide)
      | 3 => exact absurd hp (by change pAdj 1 3 ≠ true; decide)
      | 6 => exact absurd hp (by change pAdj 1 6 ≠ true; decide)
      | 7 => exact absurd hp (by change pAdj 1 7 ≠ true; decide)
      | 8 => exact absurd hp (by change pAdj 1 8 ≠ true; decide)
      | 9 => exact absurd hp (by change pAdj 1 9 ≠ true; decide)
      | 0 => omega | 1 => omega | _ + 10 => omega
    | 2 => match j with
      | 6 => exact h26 | 7 => exact h27
      | 3 => exact absurd hp (by change pAdj 2 3 ≠ true; decide)
      | 4 => exact absurd hp (by change pAdj 2 4 ≠ true; decide)
      | 5 => exact absurd hp (by change pAdj 2 5 ≠ true; decide)
      | 8 => exact absurd hp (by change pAdj 2 8 ≠ true; decide)
      | 9 => exact absurd hp (by change pAdj 2 9 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | _ + 10 => omega
    | 3 => match j with
      | 8 => exact h38 | 9 => exact h39
      | 4 => exact absurd hp (by change pAdj 3 4 ≠ true; decide)
      | 5 => exact absurd hp (by change pAdj 3 5 ≠ true; decide)
      | 6 => exact absurd hp (by change pAdj 3 6 ≠ true; decide)
      | 7 => exact absurd hp (by change pAdj 3 7 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | _ + 10 => omega
    | 4 => match j with
      | 6 => exact h46 | 8 => exact h48
      | 5 => exact absurd hp (by change pAdj 4 5 ≠ true; decide)
      | 7 => exact absurd hp (by change pAdj 4 7 ≠ true; decide)
      | 9 => exact absurd hp (by change pAdj 4 9 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | _ + 10 => omega
    | 5 => match j with
      | 7 => exact h57 | 9 => exact h59
      | 6 => exact absurd hp (by change pAdj 5 6 ≠ true; decide)
      | 8 => exact absurd hp (by change pAdj 5 8 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | _ + 10 => omega
    | 6 => match j with
      | 9 => exact h69
      | 7 => exact absurd hp (by change pAdj 6 7 ≠ true; decide)
      | 8 => exact absurd hp (by change pAdj 6 8 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | _ + 10 => omega
    | 7 => match j with
      | 8 => exact h78
      | 9 => exact absurd hp (by change pAdj 7 9 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | 7 => omega | _ + 10 => omega
    | 8 => match j with
      | 9 => exact absurd hp (by change pAdj 8 9 ≠ true; decide)
      | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | 7 => omega | 8 => omega | _ + 10 => omega
    | 9 => omega
    | _ + 10 => omega
  intro i j hp
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact hlt i j h hp
  · have : i = j := Fin.ext h
    subst this; rw [pAdj_irrefl] at hp; exact absurd hp (by decide)
  · rw [pAdj_symm] at hp
    exact hR (hlt j i h hp)

/-- Step 9: Every simple 3-regular graph of girth ≥ 5 on 0 < n ≤ 10 vertices is Petersen. -/
private lemma girth5_cubic_le10_isPetersen {n m : ℕ} (src dst : Fin m → Fin n)
    (hn : n ≤ 10) (hn_pos : 0 < n) (hloop : IsLoopless src dst) (hsimp : IsSimple src dst)
    (hreg3 : ∀ v : Fin n, (incEdges src dst v).card = 3)
    (htri : ∀ x y z : Fin n, x ≠ y → y ≠ z → z ≠ x →
      (∃ e, s(src e, dst e) = s(x, y)) → (∃ e, s(src e, dst e) = s(y, z)) →
      ¬ ∃ e, s(src e, dst e) = s(z, x))
    (hc4 : ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∃ e, s(src e, dst e) = s(a, b)) → (∃ e, s(src e, dst e) = s(b, c)) →
      (∃ e, s(src e, dst e) = s(c, d)) → ¬ ∃ e, s(src e, dst e) = s(d, a)) :
    IsPetersen src dst := by
  classical
  let adj (x y : Fin n) : Prop := ∃ e, s(src e, dst e) = s(x, y)
  have adj_symm : ∀ {x y}, adj x y → adj y x := fun ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩
  have adj_irrefl : ∀ {x}, ¬ adj x x := fun ⟨e, he⟩ => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)
  let N (x : Fin n) : Finset (Fin n) := univ.filter fun y => adj x y
  have hN_card : ∀ x : Fin n, (N x).card = 3 := by
    intro x
    rw [← hreg3 x]
    symm
    apply Finset.card_bij (fun e _ => otherEnd src dst x e)
    · intro e he
      rw [mem_filter]
      exact ⟨mem_univ _, ⟨e, (otherEnd_spec hloop he).2⟩⟩
    · intro e₁ h₁ e₂ h₂ heq
      exact otherEnd_inj hloop hsimp h₁ h₂ heq
    · intro y hy
      obtain ⟨e, he⟩ := (mem_filter.mp hy).2
      have he_inc : e ∈ incEdges src dst x := by
        rw [incEdges, mem_filter]; refine ⟨mem_univ _, ?_⟩
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
      refine ⟨e, he_inc, ?_⟩
      have hspec := (otherEnd_spec hloop he_inc).2
      rcases Sym2.eq_iff.mp (hspec.symm.trans he) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  have hmemN : ∀ {x y}, y ∈ N x ↔ adj x y := by intro x y; simp [N]
  have hextract2 : ∀ (v p : Fin n), adj v p →
      ∃ x y : Fin n, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ v ∧ y ≠ v ∧
        N v = {p, x, y} ∧ adj v x ∧ adj v y := by
    intro v p hvp
    have hpN : p ∈ N v := hmemN.mpr hvp
    have hc2 : ((N v).erase p).card = 2 := by rw [Finset.card_erase_of_mem hpN, hN_card v]
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hc2
    have hx_er : x ∈ (N v).erase p := heq ▸ mem_insert_self x {y}
    have hy_er : y ∈ (N v).erase p := heq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hxp : x ≠ p := Finset.ne_of_mem_erase hx_er
    have hyp : y ≠ p := Finset.ne_of_mem_erase hy_er
    have hxv : adj v x := hmemN.mp (Finset.mem_of_mem_erase hx_er)
    have hyv : adj v y := hmemN.mp (Finset.mem_of_mem_erase hy_er)
    have hNv : N v = {p, x, y} := by rw [← Finset.insert_erase hpN, heq]
    exact ⟨x, y, hxy, hxp, hyp, fun h => adj_irrefl (h ▸ hxv), fun h => adj_irrefl (h ▸ hyv),
      hNv, hxv, hyv⟩
  -- Level 0 and Level 1
  let v₀ : Fin n := ⟨0, hn_pos⟩
  obtain ⟨v₁, hv₁_mem⟩ : (N v₀).Nonempty := Finset.card_pos.mp (by rw [hN_card]; omega)
  have ha01 : adj v₀ v₁ := hmemN.mp hv₁_mem
  obtain ⟨v₂, v₃, h23, h21, h31, h20, h30, hNv0, ha02, ha03⟩ := hextract2 v₀ v₁ ha01
  have h10 : v₁ ≠ v₀ := fun h => adj_irrefl (h ▸ ha01)
  -- Level 2
  obtain ⟨v₄, v₅, h45, h40, h50, h41, h51, hNv1, ha14, ha15⟩ := hextract2 v₁ v₀ (adj_symm ha01)
  obtain ⟨v₆', v₇', h67', h60', h70', h62', h72', hNv2', ha26', ha27'⟩ := hextract2 v₂ v₀ (adj_symm ha02)
  obtain ⟨v₈', v₉', h89', h80', h90', h83', h93', hNv3', ha38', ha39'⟩ := hextract2 v₃ v₀ (adj_symm ha03)
  -- No edges among {v₁, v₂, v₃} (triangle-free)
  have hna12 : ¬ adj v₁ v₂ := fun h => htri v₀ v₁ v₂ h10.symm h21.symm h20 ha01 h (adj_symm ha02)
  have hna13 : ¬ adj v₁ v₃ := fun h => htri v₀ v₁ v₃ h10.symm h31.symm h30 ha01 h (adj_symm ha03)
  have hna23 : ¬ adj v₂ v₃ := fun h => htri v₀ v₂ v₃ h20.symm h23 h30 ha02 h (adj_symm ha03)
  -- Distinctness of level 2 from level 1
  have h42 : v₄ ≠ v₂ := fun h => hna12 (h ▸ ha14)
  have h43 : v₄ ≠ v₃ := fun h => hna13 (h ▸ ha14)
  have h52 : v₅ ≠ v₂ := fun h => hna12 (h ▸ ha15)
  have h53 : v₅ ≠ v₃ := fun h => hna13 (h ▸ ha15)
  have h61' : v₆' ≠ v₁ := fun h => hna12 (adj_symm (h ▸ ha26'))
  have h63' : v₆' ≠ v₃ := fun h => hna23 (h ▸ ha26')
  have h71' : v₇' ≠ v₁ := fun h => hna12 (adj_symm (h ▸ ha27'))
  have h73' : v₇' ≠ v₃ := fun h => hna23 (h ▸ ha27')
  have h81' : v₈' ≠ v₁ := fun h => hna13 (adj_symm (h ▸ ha38'))
  have h82' : v₈' ≠ v₂ := fun h => hna23 (adj_symm (h ▸ ha38'))
  have h91' : v₉' ≠ v₁ := fun h => hna13 (adj_symm (h ▸ ha39'))
  have h92' : v₉' ≠ v₂ := fun h => hna23 (adj_symm (h ▸ ha39'))
  -- Disjointness across level-2 pairs (C4-free)
  have hdisj_l2 : ∀ (x y a b : Fin n),
      x ≠ v₀ → y ≠ v₀ → x ≠ y → a ≠ v₀ → a ≠ x → a ≠ y →
      adj v₀ x → adj v₀ y → adj x a → adj y b → a ≠ b := by
    intro x y a b hx0 hy0 hxy ha0 hax hay h0x h0y hxa hyb hEq
    subst hEq
    exact hc4 v₀ x a y hx0.symm ha0.symm hy0.symm hax.symm hxy hay h0x hxa (adj_symm hyb) (adj_symm h0y)
  have h46' : v₄ ≠ v₆' := hdisj_l2 v₁ v₂ v₄ v₆' h10 h20 h21.symm h40 h41 h42 ha01 ha02 ha14 ha26'
  have h47' : v₄ ≠ v₇' := hdisj_l2 v₁ v₂ v₄ v₇' h10 h20 h21.symm h40 h41 h42 ha01 ha02 ha14 ha27'
  have h56' : v₅ ≠ v₆' := hdisj_l2 v₁ v₂ v₅ v₆' h10 h20 h21.symm h50 h51 h52 ha01 ha02 ha15 ha26'
  have h57' : v₅ ≠ v₇' := hdisj_l2 v₁ v₂ v₅ v₇' h10 h20 h21.symm h50 h51 h52 ha01 ha02 ha15 ha27'
  have h48' : v₄ ≠ v₈' := hdisj_l2 v₁ v₃ v₄ v₈' h10 h30 h31.symm h40 h41 h43 ha01 ha03 ha14 ha38'
  have h49' : v₄ ≠ v₉' := hdisj_l2 v₁ v₃ v₄ v₉' h10 h30 h31.symm h40 h41 h43 ha01 ha03 ha14 ha39'
  have h58' : v₅ ≠ v₈' := hdisj_l2 v₁ v₃ v₅ v₈' h10 h30 h31.symm h50 h51 h53 ha01 ha03 ha15 ha38'
  have h59' : v₅ ≠ v₉' := hdisj_l2 v₁ v₃ v₅ v₉' h10 h30 h31.symm h50 h51 h53 ha01 ha03 ha15 ha39'
  have h68' : v₆' ≠ v₈' := hdisj_l2 v₂ v₃ v₆' v₈' h20 h30 h23 h60' h62' h63' ha02 ha03 ha26' ha38'
  have h69' : v₆' ≠ v₉' := hdisj_l2 v₂ v₃ v₆' v₉' h20 h30 h23 h60' h62' h63' ha02 ha03 ha26' ha39'
  have h78' : v₇' ≠ v₈' := hdisj_l2 v₂ v₃ v₇' v₈' h20 h30 h23 h70' h72' h73' ha02 ha03 ha27' ha38'
  have h79' : v₇' ≠ v₉' := hdisj_l2 v₂ v₃ v₇' v₉' h20 h30 h23 h70' h72' h73' ha02 ha03 ha27' ha39'
  -- All 10 vertices cover univ!
  let f₀ : Fin 10 → Fin n := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆', v₇', v₈', v₉']
  have hf₀_inj : Function.Injective f₀ :=
    inj_vec10 v₀ v₁ v₂ v₃ v₄ v₅ v₆' v₇' v₈' v₉'
      h10.symm h20.symm h30.symm h40.symm h50.symm h60'.symm h70'.symm h80'.symm h90'.symm
      h21.symm h31.symm h41.symm h51.symm h61'.symm h71'.symm h81'.symm h91'.symm
      h23 h42.symm h52.symm h62'.symm h72'.symm h82'.symm h92'.symm
      h43.symm h53.symm h63'.symm h73'.symm h83'.symm h93'.symm
      h45 h46' h47' h48' h49'
      h56' h57' h58' h59'
      h67' h68' h69' h78' h79' h89'
  have hn10 : n = 10 := by
    have hle : 10 ≤ n := by simpa using Fintype.card_le_of_injective f₀ hf₀_inj
    omega
  have huniv10 : ∀ w : Fin n, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨
      w = v₅ ∨ w = v₆' ∨ w = v₇' ∨ w = v₈' ∨ w = v₉' := by
    have hsurj : Function.Surjective f₀ :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hn10]))).mp hf₀_inj
    intro w
    obtain ⟨i, rfl⟩ := hsurj w
    fin_cases i <;> simp [f₀]
  -- Non-adjacencies from level 2 to {v₀, v₁, v₂, v₃} and within pairs
  have hna0_l2 : ∀ w, w = v₄ ∨ w = v₅ ∨ w = v₆' ∨ w = v₇' ∨ w = v₈' ∨ w = v₉' → ¬ adj v₀ w := by
    intro w hw h
    have hwN : w ∈ N v₀ := hmemN.mpr h
    rw [hNv0] at hwN; simp only [mem_insert, mem_singleton] at hwN
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hwN with h' | h' | h'
    all_goals first
      | exact h41 h' | exact h42 h' | exact h43 h'
      | exact h51 h' | exact h52 h' | exact h53 h'
      | exact h61' h' | exact h62' h' | exact h63' h'
      | exact h71' h' | exact h72' h' | exact h73' h'
      | exact h81' h' | exact h82' h' | exact h83' h'
      | exact h91' h' | exact h92' h' | exact h93' h'
  have hna1_other : ∀ w, w = v₆' ∨ w = v₇' ∨ w = v₈' ∨ w = v₉' → ¬ adj v₁ w := by
    intro w hw h
    have hwN : w ∈ N v₁ := hmemN.mpr h
    rw [hNv1] at hwN; simp only [mem_insert, mem_singleton] at hwN
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hwN with h' | h' | h'
    all_goals first
      | exact h60' h' | exact h46' h'.symm | exact h56' h'.symm
      | exact h70' h' | exact h47' h'.symm | exact h57' h'.symm
      | exact h80' h' | exact h48' h'.symm | exact h58' h'.symm
      | exact h90' h' | exact h49' h'.symm | exact h59' h'.symm
  have hna2_other : ∀ w, w = v₄ ∨ w = v₅ ∨ w = v₈' ∨ w = v₉' → ¬ adj v₂ w := by
    intro w hw h
    have hwN : w ∈ N v₂ := hmemN.mpr h
    rw [hNv2'] at hwN; simp only [mem_insert, mem_singleton] at hwN
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hwN with h' | h' | h'
    all_goals first
      | exact h40 h' | exact h46' h' | exact h47' h'
      | exact h50 h' | exact h56' h' | exact h57' h'
      | exact h80' h' | exact h68' h'.symm | exact h78' h'.symm
      | exact h90' h' | exact h69' h'.symm | exact h79' h'.symm
  have hna3_other : ∀ w, w = v₄ ∨ w = v₅ ∨ w = v₆' ∨ w = v₇' → ¬ adj v₃ w := by
    intro w hw h
    have hwN : w ∈ N v₃ := hmemN.mpr h
    rw [hNv3'] at hwN; simp only [mem_insert, mem_singleton] at hwN
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hwN with h' | h' | h'
    all_goals first
      | exact h40 h' | exact h48' h' | exact h49' h'
      | exact h50 h' | exact h58' h' | exact h59' h'
      | exact h60' h' | exact h68' h' | exact h69' h'
      | exact h70' h' | exact h78' h' | exact h79' h'
  have hna45 : ¬ adj v₄ v₅ := fun h => htri v₁ v₄ v₅ h41.symm h45 h51 ha14 h (adj_symm ha15)
  have hna67' : ¬ adj v₆' v₇' := fun h => htri v₂ v₆' v₇' h62'.symm h67' h72' ha26' h (adj_symm ha27')
  have hna89' : ¬ adj v₈' v₉' := fun h => htri v₃ v₈' v₉' h83'.symm h89' h93' ha38' h (adj_symm ha39')
  -- Analyze N v₄ \ {v₁}: must have 1 vertex in {v₆', v₇'} and 1 in {v₈', v₉'}
  obtain ⟨y₁, y₂, hy12, hy1_1, hy2_1, hy1_4, hy2_4, hNv4, ha4y1, ha4y2⟩ :=
    hextract2 v₄ v₁ (adj_symm ha14)
  have hy_in_4 : ∀ y, adj v₄ y → y ≠ v₁ → y = v₆' ∨ y = v₇' ∨ y = v₈' ∨ y = v₉' := by
    intro y hay hy1
    rcases huniv10 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (adj_symm hay) (hna0_l2 v₄ (Or.inl rfl))
    · exact absurd rfl hy1
    · exact absurd (adj_symm hay) (hna2_other v₄ (Or.inl rfl))
    · exact absurd (adj_symm hay) (hna3_other v₄ (Or.inl rfl))
    · exact absurd hay adj_irrefl
    · exact absurd hay hna45
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hnot_both_67 : ¬ (adj v₄ v₆' ∧ adj v₄ v₇') := fun ⟨h1, h2⟩ =>
    hc4 v₄ v₆' v₂ v₇' h46' h42 h47' h62' h67' h72'.symm h1 (adj_symm ha26') ha27' (adj_symm h2)
  have hnot_both_89 : ¬ (adj v₄ v₈' ∧ adj v₄ v₉') := fun ⟨h1, h2⟩ =>
    hc4 v₄ v₈' v₃ v₉' h48' h43 h49' h83' h89' h93'.symm h1 (adj_symm ha38') ha39' (adj_symm h2)
  have h4_hits_67 : adj v₄ v₆' ∨ adj v₄ v₇' := by
    rcases hy_in_4 y₁ ha4y1 hy1_1 with rfl | rfl | rfl | rfl
    · exact Or.inl ha4y1
    · exact Or.inr ha4y1
    · rcases hy_in_4 y₂ ha4y2 hy2_1 with rfl | rfl | rfl | rfl
      · exact Or.inl ha4y2
      · exact Or.inr ha4y2
      · exact absurd rfl hy12
      · exact absurd ⟨ha4y1, ha4y2⟩ hnot_both_89
    · rcases hy_in_4 y₂ ha4y2 hy2_1 with rfl | rfl | rfl | rfl
      · exact Or.inl ha4y2
      · exact Or.inr ha4y2
      · exact absurd ⟨ha4y2, ha4y1⟩ hnot_both_89
      · exact absurd rfl hy12
  have h4_hits_89 : adj v₄ v₈' ∨ adj v₄ v₉' := by
    rcases hy_in_4 y₁ ha4y1 hy1_1 with rfl | rfl | rfl | rfl
    · rcases hy_in_4 y₂ ha4y2 hy2_1 with rfl | rfl | rfl | rfl
      · exact absurd rfl hy12
      · exact absurd ⟨ha4y1, ha4y2⟩ hnot_both_67
      · exact Or.inl ha4y2
      · exact Or.inr ha4y2
    · rcases hy_in_4 y₂ ha4y2 hy2_1 with rfl | rfl | rfl | rfl
      · exact absurd ⟨ha4y2, ha4y1⟩ hnot_both_67
      · exact absurd rfl hy12
      · exact Or.inl ha4y2
      · exact Or.inr ha4y2
    · exact Or.inl ha4y1
    · exact Or.inr ha4y1
  -- Orient (v₆, v₇) and (v₈, v₉) as opaque variables so adj v₄ v₆ and adj v₄ v₈
  have horient67 : ∃ v₆ v₇ : Fin n,
      adj v₄ v₆ ∧ ¬ adj v₄ v₇ ∧ adj v₂ v₆ ∧ adj v₂ v₇ ∧ v₆ ≠ v₇ ∧ ¬ adj v₆ v₇ ∧
      (∀ w, (w = v₆ ∨ w = v₇) ↔ (w = v₆' ∨ w = v₇')) ∧
      v₄ ≠ v₆ ∧ v₄ ≠ v₇ ∧ v₅ ≠ v₆ ∧ v₅ ≠ v₇ ∧
      v₆ ≠ v₀ ∧ v₆ ≠ v₁ ∧ v₆ ≠ v₂ ∧ v₆ ≠ v₃ ∧
      v₇ ≠ v₀ ∧ v₇ ≠ v₁ ∧ v₇ ≠ v₂ ∧ v₇ ≠ v₃ ∧
      v₆ ≠ v₈' ∧ v₆ ≠ v₉' ∧ v₇ ≠ v₈' ∧ v₇ ≠ v₉' := by
    by_cases h : adj v₄ v₆'
    · exact ⟨v₆', v₇', h, fun h7 => hnot_both_67 ⟨h, h7⟩, ha26', ha27', h67', hna67',
        fun _ => Iff.rfl, h46', h47', h56', h57', h60', h61', h62', h63', h70', h71', h72', h73',
        h68', h69', h78', h79'⟩
    · have h7 : adj v₄ v₇' := h4_hits_67.resolve_left h
      exact ⟨v₇', v₆', h7, h, ha27', ha26', h67'.symm, fun h' => hna67' (adj_symm h'),
        fun _ => or_comm, h47', h46', h57', h56', h70', h71', h72', h73', h60', h61', h62', h63',
        h78', h79', h68', h69'⟩
  obtain ⟨v₆, v₇, ha46, hna47, ha26, ha27, h67, hna67, h67_set,
    h46, h47, h56, h57, h60, h61, h62, h63, h70, h71, h72, h73, h68', h69', h78', h79'⟩ := horient67
  have horient89 : ∃ v₈ v₉ : Fin n,
      adj v₄ v₈ ∧ adj v₃ v₈ ∧ adj v₃ v₉ ∧ v₈ ≠ v₉ ∧
      (∀ w, (w = v₈ ∨ w = v₉) ↔ (w = v₈' ∨ w = v₉')) ∧
      v₄ ≠ v₈ ∧ v₄ ≠ v₉ ∧ v₅ ≠ v₈ ∧ v₅ ≠ v₉ ∧
      v₈ ≠ v₀ ∧ v₈ ≠ v₁ ∧ v₈ ≠ v₂ ∧ v₈ ≠ v₃ ∧
      v₉ ≠ v₀ ∧ v₉ ≠ v₁ ∧ v₉ ≠ v₂ ∧ v₉ ≠ v₃ ∧
      v₆ ≠ v₈ ∧ v₆ ≠ v₉ ∧ v₇ ≠ v₈ ∧ v₇ ≠ v₉ := by
    by_cases h : adj v₄ v₈'
    · exact ⟨v₈', v₉', h, ha38', ha39', h89', fun _ => Iff.rfl,
        h48', h49', h58', h59', h80', h81', h82', h83', h90', h91', h92', h93',
        h68', h69', h78', h79'⟩
    · have h9 : adj v₄ v₉' := h4_hits_89.resolve_left h
      exact ⟨v₉', v₈', h9, ha39', ha38', h89'.symm, fun _ => or_comm,
        h49', h48', h59', h58', h90', h91', h92', h93', h80', h81', h82', h83',
        h69', h68', h79', h78'⟩
  obtain ⟨v₈, v₉, ha48, ha38, ha39, h89, h89_set,
    h48, h49, h58, h59, h80, h81, h82, h83, h90, h91, h92, h93, h68, h69, h78, h79⟩ := horient89
  have huniv_new : ∀ w : Fin n, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨
      w = v₅ ∨ w = v₆ ∨ w = v₇ ∨ w = v₈ ∨ w = v₉ := by
    intro w
    rcases huniv10 w with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rcases (h67_set w).mpr (Or.inl h) with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
    · rcases (h67_set w).mpr (Or.inr h) with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
    · rcases (h89_set w).mpr (Or.inl h) with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))))
    · rcases (h89_set w).mpr (Or.inr h) with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))))
  -- Determine v₅'s two remaining neighbors: MUST be v₇ and v₉
  have hna56 : ¬ adj v₅ v₆ := fun h =>
    hc4 v₁ v₄ v₆ v₅ h41.symm h61.symm h51.symm h46 h45 h56.symm ha14 ha46 (adj_symm h) (adj_symm ha15)
  have hna58 : ¬ adj v₅ v₈ := fun h =>
    hc4 v₁ v₄ v₈ v₅ h41.symm h81.symm h51.symm h48 h45 h58.symm ha14 ha48 (adj_symm h) (adj_symm ha15)
  obtain ⟨z₁, z₂, hz12, hz1_1, hz2_1, hz1_5, hz2_5, _, ha5z1, ha5z2⟩ :=
    hextract2 v₅ v₁ (adj_symm ha15)
  have hz_in_2 : ∀ z, adj v₅ z → z ≠ v₁ → z = v₇ ∨ z = v₉ := by
    intro z haz hz1
    rcases huniv_new z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (adj_symm haz) (hna0_l2 v₅ (Or.inr (Or.inl rfl)))
    · exact absurd rfl hz1
    · exact absurd (adj_symm haz) (hna2_other v₅ (Or.inr (Or.inl rfl)))
    · exact absurd (adj_symm haz) (hna3_other v₅ (Or.inr (Or.inl rfl)))
    · exact absurd (adj_symm haz) hna45
    · exact absurd haz adj_irrefl
    · exact absurd haz hna56
    · exact Or.inl rfl
    · exact absurd haz hna58
    · exact Or.inr rfl
  have ha57 : adj v₅ v₇ := by
    rcases hz_in_2 z₁ ha5z1 hz1_1 with rfl | rfl
    · exact ha5z1
    · rcases hz_in_2 z₂ ha5z2 hz2_1 with rfl | rfl
      · exact ha5z2
      · exact absurd rfl hz12
  have ha59 : adj v₅ v₉ := by
    rcases hz_in_2 z₁ ha5z1 hz1_1 with rfl | rfl
    · rcases hz_in_2 z₂ ha5z2 hz2_1 with rfl | rfl
      · exact absurd rfl hz12
      · exact ha5z2
    · exact ha5z1
  -- Determine v₆'s third neighbor: MUST be v₉
  have ha69 : adj v₆ v₉ := by
    have hsub : ({v₂, v₄} : Finset (Fin n)) ⊆ N v₆ := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hmemN.mpr (adj_symm ha26)
      · rw [mem_singleton.mp hx']; exact hmemN.mpr (adj_symm ha46)
    have hrem : (N v₆ \ {v₂, v₄}).Nonempty := by
      rw [← Finset.card_pos]
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair h42.symm, hN_card v₆] at hc; omega
    obtain ⟨w, hw⟩ := hrem
    have haw : adj v₆ w := hmemN.mp (mem_sdiff.mp hw).1
    have hne24 : w ≠ v₂ ∧ w ≠ v₄ := by simpa [not_or] using (mem_sdiff.mp hw).2
    have hna68 : ¬ adj v₆ v₈ := fun h => htri v₄ v₆ v₈ h46 h68 h48.symm ha46 h (adj_symm ha48)
    rcases huniv_new w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hna0_l2 v₆ _ (adj_symm haw); rcases (h67_set v₆).mp (Or.inl rfl) with h | h <;> simp [h]
    · exfalso; apply hna1_other v₆ _ (adj_symm haw); rcases (h67_set v₆).mp (Or.inl rfl) with h | h <;> simp [h]
    · exact absurd rfl hne24.1
    · exfalso; apply hna3_other v₆ _ (adj_symm haw); rcases (h67_set v₆).mp (Or.inl rfl) with h | h <;> simp [h]
    · exact absurd rfl hne24.2
    · exact absurd (adj_symm haw) hna56
    · exact absurd haw adj_irrefl
    · exact absurd haw hna67
    · exact absurd haw hna68
    · exact haw
  -- Determine v₇'s third neighbor: MUST be v₈
  have ha78 : adj v₇ v₈ := by
    have hsub : ({v₂, v₅} : Finset (Fin n)) ⊆ N v₇ := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hmemN.mpr (adj_symm ha27)
      · rw [mem_singleton.mp hx']; exact hmemN.mpr (adj_symm ha57)
    have hrem : (N v₇ \ {v₂, v₅}).Nonempty := by
      rw [← Finset.card_pos]
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair h52.symm, hN_card v₇] at hc; omega
    obtain ⟨w, hw⟩ := hrem
    have haw : adj v₇ w := hmemN.mp (mem_sdiff.mp hw).1
    have hne25 : w ≠ v₂ ∧ w ≠ v₅ := by simpa [not_or] using (mem_sdiff.mp hw).2
    have hna76 : ¬ adj v₇ v₆ := fun h => hna67 (adj_symm h)
    have hna74 : ¬ adj v₇ v₄ := fun h => hna47 (adj_symm h)
    have hna79 : ¬ adj v₇ v₉ := fun h => htri v₅ v₇ v₉ h57 h79 h59.symm ha57 h (adj_symm ha59)
    rcases huniv_new w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hna0_l2 v₇ _ (adj_symm haw); rcases (h67_set v₇).mp (Or.inr rfl) with h | h <;> simp [h]
    · exfalso; apply hna1_other v₇ _ (adj_symm haw); rcases (h67_set v₇).mp (Or.inr rfl) with h | h <;> simp [h]
    · exact absurd rfl hne25.1
    · exfalso; apply hna3_other v₇ _ (adj_symm haw); rcases (h67_set v₇).mp (Or.inr rfl) with h | h <;> simp [h]
    · exact absurd haw hna74
    · exact absurd rfl hne25.2
    · exact absurd haw hna76
    · exact absurd haw adj_irrefl
    · exact haw
    · exact absurd haw hna79
  -- Assemble the bijection φ : Fin 10 ≃ Fin n matching pAdj exactly!
  let φ : Fin 10 → Fin n := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉]
  have hφ_inj : Function.Injective φ :=
    inj_vec10 v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
      h10.symm h20.symm h30.symm h40.symm h50.symm h60.symm h70.symm h80.symm h90.symm
      h21.symm h31.symm h41.symm h51.symm h61.symm h71.symm h81.symm h91.symm
      h23 h42.symm h52.symm h62.symm h72.symm h82.symm h92.symm
      h43.symm h53.symm h63.symm h73.symm h83.symm h93.symm
      h45 h46 h47 h48 h49
      h56 h57 h58 h59
      h67 h68 h69 h78 h79 h89
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hn10]))).mp hφ_inj⟩
  let eV : Fin n ≃ Fin 10 := (Equiv.ofBijective φ hφ_bij).symm
  have hφ_adj_imp : ∀ i j : Fin 10, pAdj i j = true → adj (φ i) (φ j) :=
    pAdj_imp_of_15 adj adj_symm v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
      ha01 ha02 ha03 ha14 ha15 ha26 ha27 ha38 ha39 ha46 ha48 ha57 ha59 ha69 ha78
  have hpAdj_deg3 : ∀ i : Fin 10, (univ.filter fun j => pAdj i j = true).card = 3 := by decide
  have hN_eq : ∀ i : Fin 10, (univ.filter fun j => pAdj i j = true).image φ = N (φ i) := by
    intro i
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hmemN.mpr (hφ_adj_imp i j (mem_filter.mp hj).2)
    · rw [Finset.card_image_of_injective _ hφ_inj, hpAdj_deg3 i, hN_card (φ i)]
  refine ⟨eV, hsimp, ?_⟩
  intro x y
  have hx : x = φ (eV x) := (Equiv.apply_symm_apply (Equiv.ofBijective φ hφ_bij) x).symm
  have hy : y = φ (eV y) := (Equiv.apply_symm_apply (Equiv.ofBijective φ hφ_bij) y).symm
  conv_lhs => rw [hx, hy]
  change adj (φ (eV x)) (φ (eV y)) ↔ pAdj (eV x) (eV y) = true
  rw [← hmemN, ← hN_eq (eV x), mem_image]
  constructor
  · rintro ⟨j, hj, hjeq⟩
    have := hφ_inj hjeq
    subst this
    exact (mem_filter.mp hj).2
  · intro h
    exact ⟨eV y, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/- Section 6: Unified theorem `nz4flow_or_petersen` -/

private theorem nz4flow_or_petersen :
    ∀ {n m : ℕ} (src dst : Fin m → Fin n),
      n ≤ 10 → IsLoopless src dst → IsBridgeless src dst →
      HasK4Flow src dst ∨ IsPetersen src dst := by
  classical
  suffices h : ∀ k : ℕ, ∀ (n m : ℕ), n + m = k → n ≤ 10 →
      ∀ (src dst : Fin m → Fin n), IsLoopless src dst → IsBridgeless src dst →
        HasK4Flow src dst ∨ IsPetersen src dst by
    intro n m src dst hn hl hb
    exact h (n + m) n m rfl hn src dst hl hb
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih_k =>
    intro n m hnm hn src dst hloop hb
    have ih : ∀ n' m', n' + m' < n + m → n' ≤ 10 →
        ∀ (s' d' : Fin m' → Fin n'), IsLoopless s' d' → IsBridgeless s' d' →
          HasK4Flow s' d' ∨ IsPetersen s' d' :=
      fun n' m' hlt hn' s' d' hl' hb' => ih_k (n' + m') (by omega) n' m' rfl hn' s' d' hl' hb'
    -- Case 0: m = 0
    by_cases hm0 : m = 0
    · subst hm0
      left
      exact ⟨Fin.elim0, fun e => Fin.elim0 e, fun v => by simp⟩
    -- Now m > 0, so n ≥ 2 (since loopless)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have e0 : Fin m := ⟨0, hm_pos⟩
    have hn_pos : 0 < n := Fin.pos (src e0)
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      have : src e0 = dst e0 := Fin.ext (by omega)
      exact hloop e0 this
    -- Case 1: Disconnected
    by_cases hdisc : ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges src dst S = ∅
    · obtain ⟨S, hS, hSc, hcut0⟩ := hdisc
      exact Or.inl (disconnected_reduce src dst hn hloop hb S hS hSc hcut0 ih)
    push Not at hdisc
    -- Now connected: every proper nonempty cut is nonempty, and every vertex has degree ≥ 2
    have hcut_pos : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 1 ≤ (cutEdges src dst S).card := by
      intro S hS hSc
      exact Finset.card_pos.mpr (hdisc S hS hSc)
    have hcut_singleton : ∀ v : Fin n, cutEdges src dst {v} = incEdges src dst v := by
      intro v; ext e; simp only [mem_cutEdges, mem_singleton, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hd, _⟩); exact Or.inl hs; exact Or.inr hd
      · rintro (hs | hd)
        · left; exact ⟨hs, fun hd => hloop e (hs.trans hd.symm)⟩
        · right; exact ⟨hd, fun hs => hloop e (hs.trans hd.symm)⟩
    have hdeg_ge2 : ∀ v : Fin n, 2 ≤ (incEdges src dst v).card := by
      intro v
      have hSc : ({v} : Finset (Fin n))ᶜ.Nonempty := by
        rw [← Finset.card_pos]
        have h1 : ({v} : Finset (Fin n)).card + ({v} : Finset (Fin n))ᶜ.card = n := by
          simpa using Finset.card_add_card_compl ({v} : Finset (Fin n))
        rw [Finset.card_singleton] at h1; omega
      have h1 := hcut_pos {v} (Finset.singleton_nonempty v) hSc
      have hne1 := (isBridgeless_iff_cut src dst).mp hb {v}
      rw [hcut_singleton] at h1 hne1
      omega
    -- Case 2: Parallel edges
    by_cases hpar : ∃ e₁ e₂ : Fin m, e₁ ≠ e₂ ∧ s(src e₁, dst e₁) = s(src e₂, dst e₂)
    · obtain ⟨e₁, e₂, hne, hp⟩ := hpar
      exact Or.inl (parallel_reduce src dst hn hloop hb e₁ e₂ hne hp ih)
    have hsimp : IsSimple src dst := by
      intro e₁ e₂ heq
      by_contra hne
      exact hpar ⟨e₁, e₂, hne, heq⟩
    -- Case 3: Vertex of degree 2
    by_cases hdeg2 : ∃ v : Fin n, (incEdges src dst v).card = 2
    · obtain ⟨v, hv⟩ := hdeg2
      exact Or.inl (deg2_reduce src dst hn hloop hb hsimp v hv ih)
    have hdeg_ge3 : ∀ v : Fin n, 3 ≤ (incEdges src dst v).card := by
      intro v
      have h2 := hdeg_ge2 v
      have hne2 : (incEdges src dst v).card ≠ 2 := fun h => hdeg2 ⟨v, h⟩
      omega
    -- Case 4: Cut-vertex
    by_cases hcutv : ∃ (v : Fin n) (A : Finset (Fin n)),
        v ∉ A ∧ A.Nonempty ∧ (univ \ insert v A).Nonempty ∧
        ∀ e, ¬((src e ∈ A ∧ dst e ∈ univ \ insert v A) ∨ (dst e ∈ A ∧ src e ∈ univ \ insert v A))
    · obtain ⟨v, A, hvA, hA, hB, hsep⟩ := hcutv
      exact Or.inl (cutVertex_reduce src dst hn hloop hb v A hvA hA hB hsep ih)
    have h2conn : ∀ (v : Fin n) (A : Finset (Fin n)),
        v ∉ A → A.Nonempty → (univ \ insert v A).Nonempty →
        ∃ e, (src e ∈ A ∧ dst e ∈ univ \ insert v A) ∨ (dst e ∈ A ∧ src e ∈ univ \ insert v A) := by
      intro v A hvA hA hB
      by_contra hno
      exact hcutv ⟨v, A, hvA, hA, hB, fun e he => hno ⟨e, he⟩⟩
    -- Case 5: Nontrivial 2-edge-cut
    by_cases h2cut : ∃ S : Finset (Fin n), 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (cutEdges src dst S).card = 2
    · obtain ⟨S, hS2, hSc2, hc2⟩ := h2cut
      exact Or.inl (twoEdgeCut_reduce src dst hn hloop hb S hS2 hSc2 hc2 ih)
    have h3ec : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges src dst S).card := by
      intro S hS hSc
      have h1 := hcut_pos S hS hSc
      have hne1 := (isBridgeless_iff_cut src dst).mp hb S
      by_contra hlt
      have hc2 : (cutEdges src dst S).card = 2 := by omega
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS
      have hScpos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc
      by_cases hS1 : S.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
        rw [hcut_singleton] at hc2
        have := hdeg_ge3 v; omega
      · by_cases hSc1 : Sᶜ.card = 1
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hSc1
          rw [← cutEdges_compl, hv, hcut_singleton] at hc2
          have := hdeg_ge3 v; omega
        · exact h2cut ⟨S, by omega, by omega, hc2⟩
    -- Case 6: Vertex of degree ≥ 4
    by_cases hdeg4 : ∃ v : Fin n, 4 ≤ (incEdges src dst v).card
    · obtain ⟨v, hv⟩ := hdeg4
      exact Or.inl (deg4_fleischner_reduce src dst hn hloop hb hsimp h3ec h2conn v hv ih)
    have hreg3 : ∀ v : Fin n, (incEdges src dst v).card = 3 := by
      intro v
      have h3 := hdeg_ge3 v
      have hle3 : ¬ 4 ≤ (incEdges src dst v).card := fun h => hdeg4 ⟨v, h⟩
      omega
    -- Case 7: Triangle
    by_cases htri : ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        (∃ e, s(src e, dst e) = s(a, b)) ∧ (∃ e, s(src e, dst e) = s(b, c)) ∧
        (∃ e, s(src e, dst e) = s(c, a))
    · obtain ⟨a, b, c, hab, hbc, hca, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨eca, heca⟩⟩ := htri
      exact Or.inl (triangle_reduce src dst hn hloop hb hsimp hreg3 a b c hab hbc hca eab ebc eca heab hebc heca ih)
    have htri_free : ∀ x y z : Fin n, x ≠ y → y ≠ z → z ≠ x →
        (∃ e, s(src e, dst e) = s(x, y)) → (∃ e, s(src e, dst e) = s(y, z)) →
        ¬ ∃ e, s(src e, dst e) = s(z, x) :=
      fun x y z h1 h2 h3 e1 e2 e3 => htri ⟨x, y, z, h1, h2, h3, e1, e2, e3⟩
    -- Case 8: 4-cycle
    by_cases hc4 : ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        (∃ e, s(src e, dst e) = s(a, b)) ∧ (∃ e, s(src e, dst e) = s(b, c)) ∧
        (∃ e, s(src e, dst e) = s(c, d)) ∧ (∃ e, s(src e, dst e) = s(d, a))
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
        ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := hc4
      exact Or.inl (fourCycle_reduce src dst hn hloop hb hsimp h3ec hreg3 htri_free
        a b c d hab hac had hbc hbd hcd eab ebc ecd eda heab hebc hecd heda ih)
    have hc4_free : ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∃ e, s(src e, dst e) = s(a, b)) → (∃ e, s(src e, dst e) = s(b, c)) →
        (∃ e, s(src e, dst e) = s(c, d)) → ¬ ∃ e, s(src e, dst e) = s(d, a) :=
      fun a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 =>
        hc4 ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, e1, e2, e3, e4⟩
    -- Case 9: Simple 3-regular graph of girth ≥ 5 on n ≤ 10 vertices → Petersen!
    exact Or.inr (girth5_cubic_le10_isPetersen src dst hn hn_pos hloop hsimp hreg3 htri_free hc4_free)

/- Section 7: Final theorem for opg-4-flow-conjecture.R2.H2.R1.H1 -/

private lemma pPair_surj (p : {s : Finset (Fin 5) // s.card = 2}) :
    ∃ i : Fin 10, pPair i = p.1 := by
  have hcard_img : (univ.image pPair).card = 10 := by
    rw [card_image_of_injective _ pPair_inj, card_fin]
  have hsub : univ.image pPair ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
    intro t ht; rcases mem_image.mp ht with ⟨x, _, rfl⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, pPair_card x⟩
  have hcard_pow : ((univ : Finset (Fin 5)).powersetCard 2).card = 10 := by decide
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have hmem : p.1 ∈ univ.image pPair := by
    rw [heq]; exact mem_powersetCard.mpr ⟨subset_univ _, p.2⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp hmem
  exact ⟨i, hi⟩

theorem solution : OMA.R_opg_4_flow_conjecture_R2_H2_R1.H1 := by
  classical
  intro V E _ _ _ tail head hcardV hbridge hnoPet _hnot4ec
  -- Delete loops and normalize to Fin n, Fin m
  let E₀ := {e : E // tail e ≠ head e}
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eE : E₀ ≃ Fin (Fintype.card E₀) := Fintype.equivFin E₀
  let src : Fin (Fintype.card E₀) → Fin (Fintype.card V) := fun e' => eV (tail (eE.symm e').1)
  let dst : Fin (Fintype.card E₀) → Fin (Fintype.card V) := fun e' => eV (head (eE.symm e').1)
  have hloop : IsLoopless src dst := fun e' h => (eE.symm e').2 (eV.injective h)
  have hb : IsBridgeless src dst := by
    intro e'
    set e := (eE.symm e').1
    have hwalk := hbridge e
    have hlift : ∀ u w : V,
        Relation.ReflTransGen (OMA.S_opg_4_flow_conjecture.AdjWithout tail head e) u w →
        Relation.ReflTransGen (AdjWithout src dst e') (eV u) (eV w) := by
      intro u w hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e₁, hne1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_cases hl1 : tail e₁ = head e₁
          · rw [← hl1]; exact ih
          · refine ih.tail ⟨eE ⟨e₁, hl1⟩, ?_, Or.inl ⟨by simp [src], by simp [dst]⟩⟩
            intro hEq
            have := congrArg (fun x => (eE.symm x).1) hEq
            simp at this
            exact hne1 this
        · by_cases hl1 : tail e₁ = head e₁
          · rw [hl1]; exact ih
          · refine ih.tail ⟨eE ⟨e₁, hl1⟩, ?_, Or.inr ⟨by simp [src], by simp [dst]⟩⟩
            intro hEq
            have := congrArg (fun x => (eE.symm x).1) hEq
            simp at this
            exact hne1 this
    exact hlift (tail e) (head e) hwalk
  rcases nz4flow_or_petersen src dst hcardV hloop hb with hk4 | hpet
  · -- Lift K4-flow on loopless graph to integer NZ4-flow, assigning 1 to every loop
    obtain ⟨f₀, hf₀_val, hf₀_bal⟩ := int4flow_of_k4flow src dst hloop hk4
    let f : E → ℤ := fun e => if h : tail e ≠ head e then f₀ (eE ⟨e, h⟩) else 1
    refine ⟨f, ?_, ?_⟩
    · intro e
      dsimp only [f]
      split_ifs with h
      · exact hf₀_val _
      · norm_num
    · intro v
      let H_v := (univ : Finset E).filter fun e => head e = v
      let T_v := (univ : Finset E).filter fun e => tail e = v
      let L_v := (univ : Finset E).filter fun e => tail e = v ∧ head e = v
      let H_nl := (univ : Finset E).filter fun e => head e = v ∧ tail e ≠ head e
      let T_nl := (univ : Finset E).filter fun e => tail e = v ∧ tail e ≠ head e
      have hH_split : H_v = H_nl ∪ L_v := by
        ext e; simp only [H_v, H_nl, L_v, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; by_cases hne : tail e = head e
          · right; exact ⟨hne.trans h, h⟩
          · left; exact ⟨h, hne⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
      have hH_disj : Disjoint H_nl L_v := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_filter.mp h1).2.2 ((mem_filter.mp h2).2.1.trans (mem_filter.mp h2).2.2.symm)
      have hT_split : T_v = T_nl ∪ L_v := by
        ext e; simp only [T_v, T_nl, L_v, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; by_cases hne : tail e = head e
          · right; exact ⟨h, hne.symm.trans h⟩
          · left; exact ⟨h, hne⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hT_disj : Disjoint T_nl L_v := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_filter.mp h1).2.2 ((mem_filter.mp h2).2.1.trans (mem_filter.mp h2).2.2.symm)
      have hH_nl : (∑ e ∈ H_nl, f e) = ∑ e' ∈ univ.filter (fun e' => dst e' = eV v), f₀ e' := by
        apply Finset.sum_bij (fun e he => eE ⟨e, (mem_filter.mp he).2.2⟩)
        · intro e he; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          dsimp only [dst]; simp [(mem_filter.mp he).2.1]
        · intro e₁ _ e₂ _ heq; exact congrArg Subtype.val (eE.injective heq)
        · intro e' he'
          refine ⟨(eE.symm e').1, ?_, by simp⟩
          rw [mem_filter]; refine ⟨mem_univ _, eV.injective (mem_filter.mp he').2, (eE.symm e').2⟩
        · intro e he; dsimp only [f]; rw [dif_pos (mem_filter.mp he).2.2]
      have hT_nl : (∑ e ∈ T_nl, f e) = ∑ e' ∈ univ.filter (fun e' => src e' = eV v), f₀ e' := by
        apply Finset.sum_bij (fun e he => eE ⟨e, (mem_filter.mp he).2.2⟩)
        · intro e he; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          dsimp only [src]; simp [(mem_filter.mp he).2.1]
        · intro e₁ _ e₂ _ heq; exact congrArg Subtype.val (eE.injective heq)
        · intro e' he'
          refine ⟨(eE.symm e').1, ?_, by simp⟩
          rw [mem_filter]; refine ⟨mem_univ _, eV.injective (mem_filter.mp he').2, (eE.symm e').2⟩
        · intro e he; dsimp only [f]; rw [dif_pos (mem_filter.mp he).2.2]
      change (∑ e ∈ H_v, f e) = ∑ e ∈ T_v, f e
      rw [hH_split, Finset.sum_union hH_disj, hT_split, Finset.sum_union hT_disj, hH_nl, hT_nl,
        hf₀_bal (eV v)]
  · -- Contradiction: IsPetersen src dst implies HasMinor tail head petersen
    exfalso
    apply hnoPet
    obtain ⟨eP, _, hadjP⟩ := hpet
    let idx (p : {s : Finset (Fin 5) // s.card = 2}) : Fin 10 := Classical.choose (pPair_surj p)
    have hidx : ∀ p, pPair (idx p) = p.1 := fun p => Classical.choose_spec (pPair_surj p)
    let B (p : {s : Finset (Fin 5) // s.card = 2}) : Set V := {eV.symm (eP.symm (idx p))}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro p; exact ⟨eV.symm (eP.symm (idx p)), rfl⟩
    · intro p q hpq
      rw [Set.disjoint_singleton]
      intro hEq
      have hi : idx p = idx q := eP.symm.injective (eV.symm.injective hEq)
      apply hpq
      exact Subtype.ext ((hidx p).symm.trans (by rw [hi, hidx q]))
    · intro p u hu w hw
      rw [Set.mem_singleton_iff] at hu hw
      rw [hu, hw]
    · intro p q hpq
      have hdisj : Disjoint p.1 q.1 := by
        rw [OMA.S_opg_4_flow_conjecture.petersen, SimpleGraph.fromRel_adj] at hpq
        rcases hpq.2 with h | h; exact h; exact h.symm
      have hp_adj : pAdj (idx p) (idx q) = true := by
        rw [pAdj_iff_disjoint, hidx p, hidx q]
        exact hdisj
      have hp_adj' : pAdj (eP (eP.symm (idx p))) (eP (eP.symm (idx q))) = true := by simpa using hp_adj
      obtain ⟨e', he'⟩ := (hadjP (eP.symm (idx p)) (eP.symm (idx q))).mpr hp_adj'
      refine ⟨(eE.symm e').1, ?_⟩
      rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hs : tail (eE.symm e').1 = eV.symm (eP.symm (idx p)) :=
          eV.injective (by simpa [src] using h1)
        have hd : head (eE.symm e').1 = eV.symm (eP.symm (idx q)) :=
          eV.injective (by simpa [dst] using h2)
        exact ⟨hs, hd⟩
      · right
        have hs : tail (eE.symm e').1 = eV.symm (eP.symm (idx q)) :=
          eV.injective (by simpa [src] using h1)
        have hd : head (eE.symm e').1 = eV.symm (eP.symm (idx p)) :=
          eV.injective (by simpa [dst] using h2)
        exact ⟨hs, hd⟩

end OMA.P_opg_4_flow_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R2_H2_R1.H1 :=
  OMA.P_opg_4_flow_conjecture_R2_H2_R1_H1.solution
