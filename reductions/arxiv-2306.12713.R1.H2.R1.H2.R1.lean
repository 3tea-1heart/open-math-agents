import OMAReductions.R_arxiv_2306_12713_R1_H2_R1

-- Reduction arxiv-2306.12713.R1.H2.R1.H2.R1 of step arxiv-2306.12713.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_2306_12713_R1_H2_R1_H2_R1

/-!
Packing after deleting one point

Freeze one copy of F. On the remaining vertices ask only that the other
rows cover its nonedges, with at most one missed partner per vertex in
even order. Each row is just an injection into the original vertex set.

Extend each injection by its unique missing value. At every neighbor of
the deleted point the union already has full degree capacity. This
forces all incident edges to occur just once, in particular those to
the deleted point. The latter therefore also has full capacity and has
at most one nonneighbor. A repeated edge would need two distinct endpoints
outside the saturated set. This gives disjointness and determines the
degree of the complement.

Three families are settled directly. For equal prime cycles on a prime
power of the same base, label the cycles by additive cosets and scale by
opposite pairs of field differences. For squares, quotient by equal
neighborhoods and play a round robin on the pairs. For one triangle and
squares, delete a triangle vertex and replace the two lost adjacencies
by loops. The pair quotient then has one fixed class, which takes label
zero in the analogous rotation on the remaining vertices.
-/

open SimpleGraph

private lemma missing_degree {v : ℕ} (G : SimpleGraph (Fin v)) (x : Fin v) :
    (G.neighborSet x).ncard + (Gᶜ.neighborSet x).ncard + 1 = v := by
  have h : (G.neighborSet x)ᶜ = insert x (Gᶜ.neighborSet x) := by
    ext y
    simp only [Set.mem_compl_iff, mem_neighborSet, Set.mem_insert_iff, compl_adj]
    by_cases he : x = y
    · subst y
      simp
    · simp [he, Ne.symm he]
  have hsum := Set.ncard_add_ncard_compl (G.neighborSet x)
  rw [h, Set.ncard_insert_of_notMem (by simp), Nat.card_eq_fintype_card,
    Fintype.card_fin] at hsum
  omega

private lemma local_count {v : ℕ} {I : Type} [Fintype I] (H : I → SimpleGraph (Fin v))
    (reg : ∀ i x, ((H i).neighborSet x).ncard = 2) (x : Fin v) :
    ((⨆ i, H i).neighborSet x).ncard ≤ 2 * Fintype.card I ∧
      (2 * Fintype.card I ≤ ((⨆ i, H i).neighborSet x).ncard ↔
      ∀ y i j, (H i).Adj x y → (H j).Adj x y → i = j) := by
  classical
  let A (i : I) := (H i).neighborSet x
  let B := (⨆ i, H i).neighborSet x
  let f : (Σ i, ↥(A i)) → ↥B := fun p => ⟨p.2.val, iSup_adj.mpr ⟨p.1, p.2.property⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := iSup_adj.mp (show (⨆ i, H i).Adj x y from hy)
    exact ⟨⟨i, y, hi⟩, rfl⟩
  have inj : Function.Injective f ↔ ∀ y i j, (H i).Adj x y → (H j).Adj x y → i = j := by
    constructor
    · intro hi y i j h1 h2
      exact congrArg Sigma.fst (hi (a₁ := ⟨i,y,h1⟩) (a₂ := ⟨j,y,h2⟩) rfl)
    · rintro hi ⟨i, y, h1⟩ ⟨j, z, h2⟩ he
      have hy : y = z := congrArg Subtype.val he
      subst z
      have hij := hi y i j h1 h2
      subst j
      rfl
  have ca : ∀ i, Fintype.card ↥(A i) = 2 := by
    intro i
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact reg i x
  have c : Fintype.card (Σ i, ↥(A i)) = 2 * Fintype.card I := by
    simp [Fintype.card_sigma, ca, Nat.mul_comm]
  change B.ncard ≤ _ ∧ (_ ≤ B.ncard ↔ _)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← c, ← inj]
  have le := Fintype.card_le_of_surjective f onto
  refine ⟨le, fun hl => ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto, le_antisymm hl le⟩).1, fun h => Fintype.card_le_of_injective f h⟩

/-- If every vertex away from r misses at most the parity allowance among the
other vertices away from r, then there are no repeated edges anywhere. -/
private lemma punctured_disjoint {v : ℕ} {I : Type} [Fintype I] (H : I → SimpleGraph (Fin v))
    (reg : ∀ i x, ((H i).neighborSet x).ncard = 2)
    (r : Fin v) (d : ℕ) (hd : d ≤ 1) (size : 2 * Fintype.card I + d + 1 = v)
    (enough : ∀ x, x ≠ r → ({y | y ≠ r ∧ x ≠ y ∧ ¬ (⨆ i, H i).Adj x y} : Set (Fin v)).ncard ≤ d) :
    Pairwise (fun i j => Disjoint (H i) (H j)) := by
  let G := ⨆ i, H i
  have atNbr : ∀ x, G.Adj x r → ∀ y i j, (H i).Adj x y → (H j).Adj x y → i = j := by
    intro x hx
    have eq : Gᶜ.neighborSet x = {y | y ≠ r ∧ x ≠ y ∧ ¬ G.Adj x y} := by
      ext y
      rw [mem_neighborSet, compl_adj]
      exact ⟨fun h => ⟨fun he => h.2 (he.symm ▸ hx), h⟩, fun h => h.2⟩
    have hle : (Gᶜ.neighborSet x).ncard ≤ d := by
      rw [eq]
      exact enough x hx.ne
    have hm := missing_degree G x
    apply (local_count H reg x).2.mp
    change 2 * Fintype.card I ≤ (G.neighborSet x).ncard
    omega
  have atRoot : ∀ y i j, (H i).Adj r y → (H j).Adj r y → i = j := by
    intro y i j hi hj
    exact atNbr y (iSup_adj.mpr ⟨i, hi.symm⟩) r i j hi.symm hj.symm
  have one : (Gᶜ.neighborSet r).ncard ≤ 1 := by
    have hu : 2 * Fintype.card I ≤ (G.neighborSet r).ncard :=
      (local_count H reg r).2.mpr atRoot
    have hm := missing_degree G r
    omega
  intro i j hij
  apply disjoint_left.mpr
  intro x y hi hj
  by_cases xr : x = r
  · subst x
    exact hij (atRoot y i j hi hj)
  by_cases yr : y = r
  · subst y
    exact hij (atRoot x i j hi.symm hj.symm)
  by_cases hx : G.Adj x r
  · exact hij (atNbr x hx y i j hi hj)
  by_cases hy : G.Adj y r
  · exact hij (atNbr y hy x i j hi.symm hj.symm)
  have hmx : x ∈ Gᶜ.neighborSet r :=
    (G.compl_adj r x).mpr ⟨Ne.symm xr, fun h => hx h.symm⟩
  have hmy : y ∈ Gᶜ.neighborSet r :=
    (G.compl_adj r y).mpr ⟨Ne.symm yr, fun h => hy h.symm⟩
  exact hi.ne ((Set.ncard_le_one (Set.toFinite _)).mp one x hmx y hmy)

private lemma pull_degree {v : ℕ} (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2) (e : Equiv.Perm (Fin v)) (x : Fin v) :
    ((F.comap e).neighborSet x).ncard = 2 := by
  rw [← reg (e x)]
  apply Set.ncard_congr (fun y _ => e y)
  · exact fun _ h => h
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change F.Adj (e x) (e (e.symm y))
    rw [e.apply_symm_apply]
    exact hy

private lemma finish_rows {v : ℕ} (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    {I : Type} [Fintype I] (e : I → Equiv.Perm (Fin v)) (r : Fin v)
    (size : 2 * Fintype.card I + (1 - v % 2) + 1 = v)
    (cover : ∀ x, x ≠ r →
      ({y | y ≠ r ∧ x ≠ y ∧ ¬ ∃ i, F.Adj (e i x) (e i y)} : Set (Fin v)).ncard ≤ 1 - v % 2) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  let s := (Fintype.equivFin I).symm
  let H : Fin (Fintype.card I) → SimpleGraph (Fin v) := fun i => F.comap (e (s i))
  let G := ⨆ i, H i
  have hreg : ∀ i x, ((H i).neighborSet x).ncard = 2 := fun i => pull_degree F reg (e (s i))
  have hpair : Pairwise (fun i j => Disjoint (H i) (H j)) := by
    refine punctured_disjoint H hreg r (1 - v % 2) (by omega) (by rwa [Fintype.card_fin]) ?_
    intro x hx
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (cover x hx)
    rintro y ⟨hy, hxy, h⟩
    refine ⟨hy, hxy, ?_⟩
    rintro ⟨i, hi⟩
    apply h
    refine iSup_adj.mpr ⟨s.symm i, ?_⟩
    change F.Adj (e (s (s.symm i)) x) (e (s (s.symm i)) y)
    rwa [s.apply_symm_apply]
  have miss : ∀ x, (Gᶜ.neighborSet x).ncard = 1 - v % 2 := by
    intro x
    obtain ⟨hle, he⟩ := local_count H hreg x
    have hge := he.mpr (by
      intro y i j hi hj
      by_contra hij
      exact disjoint_left.mp (hpair hij) x y hi hj)
    rw [Fintype.card_fin] at hge hle
    have hm := missing_degree G x
    change (G.neighborSet x).ncard ≤ _ at hle
    change _ ≤ (G.neighborSet x).ncard at hge
    omega
  refine ⟨Gᶜ, Fintype.card I, H, ?_, ?_, fun i =>
    ⟨(SimpleGraph.Iso.comap (e (s i)) F).symm⟩, hpair, ?_, sup_compl_eq_top⟩
  · intro hv
    apply le_bot_iff.mp
    intro x y h
    have hn : Gᶜ.neighborSet x = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by rw [miss, hv])
    have hy : y ∈ Gᶜ.neighborSet x := h
    rw [hn] at hy
    exact hy.elim
  · intro hv x
    rw [miss, hv]
  · intro i
    exact disjoint_compl_right.mono_left (le_iSup H i)

/-- Only ask for coverage outside one star, with the first row fixed. -/
private lemma from_core {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    (hc :
    ∃ (r : Fin v) (f : Fin ((v - 3) / 2) → {x : Fin v // x ≠ r} ↪ Fin v),
      ∀ x : {x : Fin v // x ≠ r},
        ({y : {x : Fin v // x ≠ r} | x ≠ y ∧ ¬ F.Adj x y ∧
          ¬ ∃ i, F.Adj (f i x) (f i y)} : Set _).ncard ≤ 1 - v % 2) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  obtain ⟨r, f, hf⟩ := hc
  let t (i : Fin ((v - 3) / 2)) := Equiv.ofInjective (f i) (f i).injective
  let e : Option (Fin ((v - 3) / 2)) → Equiv.Perm (Fin v)
    | none => Equiv.refl _
    | some i => (t i).extendSubtype
  have he : ∀ i x (hx : x ≠ r), e (some i) x = f i ⟨x, hx⟩ := by
    intro i x hx
    change (t i).extendSubtype x = _
    rw [Equiv.extendSubtype_apply_of_mem _ x hx]
    rfl
  refine finish_rows F reg e r ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    omega
  intro x hx
  let a : {x : Fin v // x ≠ r} := ⟨x, hx⟩
  let S := {y : {x : Fin v // x ≠ r} | a ≠ y ∧ ¬ F.Adj a y ∧ ¬ ∃ i, F.Adj (f i a) (f i y)}
  have hsize : (Subtype.val '' S).ncard ≤ 1 - v % 2 :=
    le_trans (Set.ncard_image_le (s := S) (f := Subtype.val)) (hf a)
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hsize
  rintro y ⟨hy, xy, no⟩
  refine ⟨⟨y, hy⟩, ⟨fun eq => xy (congrArg Subtype.val eq), fun h => no ⟨none, h⟩, ?_⟩, rfl⟩
  rintro ⟨i, hi⟩
  apply no
  refine ⟨some i, ?_⟩
  rw [he i x hx, he i y hy]
  exact hi

private lemma pair_mates {A : Type} [AddCommGroup A]
    (half : ∀ a : A, ∃ b, b + b = a) (u w : Option A) (hne : u ≠ w) :
    ∃ c : A, (u.map (fun a => a - c)).getD 0 + (w.map (fun a => a - c)).getD 0 = 0 := by
  cases u with
  | none =>
    cases w with
    | none => exact (hne rfl).elim
    | some b => exact ⟨b, by simp⟩
  | some a =>
    cases w with
    | none => exact ⟨a, by simp⟩
    | some b =>
      obtain ⟨c, hc⟩ := half (a + b)
      refine ⟨c, ?_⟩
      change (a - c) + (b - c) = 0
      rw [sub_add_sub_comm, hc, sub_self]

private lemma paired_cycles {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    {A : Type} [AddCommGroup A] (half : ∀ a : A, ∃ b, b + b = a)
    (p : Fin v ≃ Option A × Bool)
    (lab : ∀ x y, F.Adj x y ↔ (p x).1 ≠ (p y).1 ∧
      (p x).1.getD 0 + (p y).1.getD 0 = 0) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  let : Fintype A := Fintype.ofInjective (fun a : A => p.symm (some a, false)) (by
    intro a b he
    exact Option.some.inj (congrArg Prod.fst (p.symm.injective he)))
  have c := Fintype.card_congr p
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_option, Fintype.card_bool] at c
  let t (a : A) := (Equiv.subRight a).optionCongr
  let e (a : A) := p.trans (((t a).prodCongr (Equiv.refl Bool)).trans p.symm)
  have trans (a : A) (x : Fin v) : (p (e a x)).1 = t a (p x).1 := by
    simp [e]
  have cover : ∀ x y, (p x).1 ≠ (p y).1 → ∃ a, F.Adj (e a x) (e a y) := by
    intro x y h
    obtain ⟨a, ha⟩ := pair_mates half _ _ h
    refine ⟨a, (lab _ _).mpr ?_⟩
    rw [trans, trans]
    exact ⟨fun H => h ((t a).injective H), ha⟩
  have same : ∀ x y, x ≠ y → (¬ ∃ a, F.Adj (e a x) (e a y)) → (p y).2 = !(p x).2 ∧ (p x).1 = (p y).1 := by
    intro x y hxy hy
    have h : (p x).1 = (p y).1 := by
      by_contra hh
      exact hy (cover x y hh)
    have hn : (p x).2 ≠ (p y).2 := fun he => hxy (p.injective (Prod.ext h he))
    refine ⟨?_, h⟩
    cases hx : (p x).2 <;> cases hy' : (p y).2 <;> simp_all only [Bool.not_true, Bool.not_false,
      ne_eq, not_true_eq_false]
  refine finish_rows F reg e ⟨0, by omega⟩ (by omega) ?_
  intro x _
  rw [show 1 - v % 2 = 1 by omega]
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  rintro y ⟨_, hxy, hy⟩ z ⟨_, hxz, hz⟩
  obtain ⟨by', ay⟩ := same x y hxy hy
  obtain ⟨bz, az⟩ := same x z hxz hz
  exact p.injective (Prod.ext (ay.symm.trans az) (by'.trans bz.symm))

private lemma split_pairs {A : Type} [Fintype A] (s : A → A)
    (invol : Function.Involutive s) (free : ∀ x, s x ≠ x) :
    ∃ (B : Type) (_ : Fintype B) (p : B × Bool ≃ A),
      ∀ (i : B) (b : Bool), s (p (i, b)) = p (i, !b) := by
  classical
  let r := Fintype.equivFin A
  let B := {a : A // r a < r (s a)}
  let f : B × Bool → A := fun z => if z.2 then s z.1.val else z.1.val
  have inj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨u, w⟩ h
    have ha := a.property
    have hu := u.property
    cases b <;> cases w <;> simp only [f, Bool.false_eq_true, if_false, if_true] at h
    · rw [show a = u from Subtype.ext h]
    · rw [h, invol] at ha
      exact (not_lt.mpr hu.le ha).elim
    · rw [← h, invol] at hu
      exact (not_lt.mpr ha.le hu).elim
    · rw [show a = u from Subtype.ext (invol.injective h)]
  have surj : Function.Surjective f := by
    intro x
    rcases lt_or_gt_of_ne (show r x ≠ r (s x) from fun he => free x (r.injective he).symm) with h | h
    · exact ⟨(⟨x, h⟩, false), rfl⟩
    · have h' : r (s x) < r (s (s x)) := by rwa [invol]
      exact ⟨(⟨s x, h'⟩, true), invol x⟩
  refine ⟨B, inferInstance, Equiv.ofBijective f ⟨inj, surj⟩, ?_⟩
  intro i b
  cases b
  · rfl
  · exact invol i.val

/-- One row per pair of opposite nonzero differences. -/
private lemma field_rows {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    {K : Type} [Field K] (oddK : (1 : K) ≠ -1) (p : Fin v ≃ K)
    (lab : ∀ x y, p y - p x = 1 → F.Adj x y) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  let : Fintype K := Fintype.ofEquiv (Fin v) p
  have free : ∀ a : Kˣ, -a ≠ a := by
    intro a h
    apply oddK
    apply mul_right_cancel₀ (Units.ne_zero a)
    rw [one_mul, neg_one_mul]
    exact (congrArg Units.val h).symm
  obtain ⟨B, fb, e, flip⟩ := split_pairs (fun a : Kˣ => -a) neg_neg free
  let a : B → K := fun i => (e (i, false)).val
  have nz (i : B) : a i ≠ 0 := (e (i, false)).ne_zero
  have size := Fintype.card_congr e
  have cardK := Fintype.card_congr p
  rw [Fintype.card_fin] at cardK
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_units, ← cardK] at size
  let T (i : B) := p.trans ((Equiv.mulLeft₀ (a i)⁻¹ (inv_ne_zero (nz i))).trans p.symm)
  have hT (i : B) (x : Fin v) : p (T i x) = (a i)⁻¹ * p x := by
    simp [T]
  have cover (x y : Fin v) (hxy : x ≠ y) : ∃ i, F.Adj (T i x) (T i y) := by
    let d := Units.mk0 (p y - p x) (sub_ne_zero.mpr (p.injective.ne hxy.symm))
    obtain ⟨⟨i, b⟩, hb⟩ := e.surjective d
    have diff : (e (i, b)).val = p y - p x := congrArg Units.val hb
    refine ⟨i, ?_⟩
    cases b
    · apply lab
      rw [hT, hT, ← mul_sub, ← diff]
      exact inv_mul_cancel₀ (nz i)
    · have hneg : -(e (i, false)) = e (i, true) := flip i false
      apply Adj.symm
      apply lab
      rw [hT, hT, ← mul_sub, ← neg_sub (p y) (p x), ← diff, ← hneg, Units.val_neg, neg_neg]
      exact inv_mul_cancel₀ (nz i)
  refine finish_rows F reg T ⟨0, by omega⟩ (by omega) ?_
  intro x _
  have emp : {y : Fin v | y ≠ (⟨0, by omega⟩ : Fin v) ∧ x ≠ y ∧ ¬ ∃ i, F.Adj (T i x) (T i y)} = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun y h => h.2.2 (cover x y h.2.1)
  rw [emp, Set.ncard_empty]
  exact Nat.zero_le _

private lemma relabel_pairs {A C : Type} [Fintype A] [Fintype C]
    (s : A → A) (t : C → C) (is : Function.Involutive s) (it : Function.Involutive t)
    (fs : ∀ x, s x ≠ x) (ft : ∀ x, t x ≠ x) (h : Fintype.card A = Fintype.card C) :
    ∃ p : A ≃ C, ∀ x, p (s x) = t (p x) := by
  obtain ⟨B, b, e, he⟩ := split_pairs s is fs
  obtain ⟨D, d, f, hf⟩ := split_pairs t it ft
  have eb := Fintype.card_congr e
  have fd := Fintype.card_congr f
  rw [Fintype.card_prod, Fintype.card_bool] at eb fd
  let q : B ≃ D := Fintype.equivOfCardEq (by omega)
  let p := e.symm.trans ((q.prodCongr (Equiv.refl Bool)).trans f)
  have pe (i : B) (a : Bool) : p (e (i, a)) = f (q i, a) := by simp [p]
  refine ⟨p, ?_⟩
  intro x
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
  rw [he, pe, pe, hf]

private lemma round_matching {A : Type} [AddCommGroup A] [Fintype A]
    (half : ∀ a : A, ∃ b, b + b = a) :
    ∃ s : Option A → Option A, Function.Involutive s ∧ (∀ x, s x ≠ x) ∧
      ∀ x y : Option A, s x = y ↔ x ≠ y ∧ x.getD 0 + y.getD 0 = 0 := by
  classical
  have inj : Function.Injective (fun a : A => a + a) :=
    Finite.injective_iff_surjective.mpr (fun a => half a)
  let s : Option A → Option A
    | none => some 0
    | some a => if a = 0 then none else some (-a)
  have test : ∀ x y : Option A, s x = y ↔ x ≠ y ∧ x.getD 0 + y.getD 0 = 0 := by
    rintro (_ | a) (_ | b)
    · simp [s]
    · simp [s, eq_comm]
    · by_cases ha : a = 0 <;> simp [s, ha]
    · by_cases ha : a = 0
      · subst a
        simp [s]
        tauto
      simp only [s, ha, if_false, Option.some.injEq, ne_eq, Option.getD_some]
      constructor
      · rintro rfl
        refine ⟨fun h => ha (inj ?_), add_neg_cancel _⟩
        change a + a = (0 : A) + 0
        calc
          _ = a + -a := congrArg (a + ·) h
          _ = _ := by simp
      · rintro ⟨_, h⟩
        exact neg_eq_of_add_eq_zero_right h
  refine ⟨s, ?_, fun x => ((test x (s x)).mp rfl).1.symm, test⟩
  intro x
  obtain ⟨hne, h⟩ := (test x (s x)).mp rfl
  exact (test (s x) x).mpr ⟨hne.symm, (add_comm _ _).trans h⟩

/-- Equal two-element neighborhoods give pair fibers and an involution
on their quotient. The relation is allowed to have loops. -/
private lemma twin_quotient {V : Type} [Fintype V] (N : V → Set V)
    (sym : ∀ {x y}, y ∈ N x → x ∈ N y)
    (reg : ∀ x, (N x).ncard = 2)
    (twins : ∀ x, ∃ y, x ≠ y ∧ N x = N y) :
    ∃ (B : Type) (_ : Fintype B) (p : V ≃ B × Bool) (s : B → B),
      Function.Involutive s ∧
      ∀ x y, y ∈ N x ↔ s (p x).1 = (p y).1 := by
  classical
  let B := Set.range N
  let g : V → ↥B := Set.rangeFactorization N
  have sur : Function.Surjective g := Set.rangeFactorization_surjective
  have key : ∀ x y, y ∈ N x → N x = {z | g z = g y} := by
    intro x y h
    obtain ⟨z, hyz, he⟩ := twins y
    have sub : {z | g z = g y} ⊆ N x := by
      intro w hw
      have e : N w = N y :=
        congrArg Subtype.val (show g w = g y from hw)
      apply sym
      rw [e]
      exact sym h
    symm
    refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
    rw [reg, ← Set.ncard_pair hyz]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro w (rfl | rfl)
    · rfl
    · exact Subtype.ext he.symm
  have nbr : ∀ x, ∃ y, y ∈ N x := fun x =>
    (Set.ncard_pos (Set.toFinite (N x))).mp (by rw [reg]; decide)
  choose r hr using sur
  choose u hu using nbr
  let s : ↥B → ↥B := fun b => g (u (r b))
  have eq : ∀ x y, y ∈ N x ↔ s (g x) = g y := by
    intro x y
    have e : N (r (g x)) = N x := congrArg Subtype.val (hr (g x))
    rw [← e, key _ _ (hu (r (g x)))]
    exact eq_comm
  have pair (b : ↥B) : ({x | g x = b} : Set (V)).ncard = 2 := by
    have he := key _ _ (sym (hu (r b)))
    rw [hr] at he
    rw [← he, reg]
  let q (b : ↥B) : {x // g x = b} ≃ Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_bool, ← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {x | g x = b}).trans (pair b))
  let p : V ≃ ↥B × Bool :=
    (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaEquivProdOfEquiv q)
  have it : Function.Involutive s := by
    intro b
    obtain ⟨x, rfl⟩ := (show ∃ x, g x = b from ⟨r b, hr b⟩)
    have he := (eq x (u x)).mp (hu x)
    rw [he]
    exact (eq _ _).mp (sym (hu x))
  exact ⟨↥B, inferInstance, p, s, it, eq⟩

private lemma solve_twins {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    (twins : ∀ x, ∃ y, x ≠ y ∧ F.neighborSet x = F.neighborSet y) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  obtain ⟨B, b, p, s, is, lab⟩ := twin_quotient F.neighborSet (fun h => Adj.symm h) reg twins
  have fs (u : B) : s u ≠ u := by
    intro h
    let z := p.symm (u, false)
    have hz : (p z).1 = u := by simp [z]
    have loop : F.Adj z z := (lab z z).mpr (by rwa [hz])
    exact loop.ne rfl
  obtain ⟨D, d, f, _⟩ := split_pairs s is fs
  have sz := Fintype.card_congr p
  have ev := Fintype.card_congr f
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at sz
  rw [Fintype.card_prod, Fintype.card_bool] at ev
  let n := Fintype.card B - 1
  have sn : n + 1 = Fintype.card B := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  have half : ∀ a : ZMod n, ∃ u, u + u = a := by
    intro a
    refine ⟨Fintype.card D • a, ?_⟩
    rw [← add_smul, show Fintype.card D + Fintype.card D = n + 1 by omega,
      add_smul, one_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
  obtain ⟨t, it, ft, ht⟩ := round_matching half
  obtain ⟨q, hq⟩ := relabel_pairs s t is it fs ft (by
    rw [Fintype.card_option, ZMod.card, sn])
  let u := p.trans (q.prodCongr (Equiv.refl Bool))
  apply paired_cycles F hv reg half u
  intro x y
  change F.Adj x y ↔ q (p x).1 ≠ q (p y).1 ∧
    (q (p x).1).getD 0 + (q (p y).1).getD 0 = 0
  rw [← mem_neighborSet, lab, ← ht, ← hq, q.apply_eq_iff_eq]

private lemma cyclic_order {v p : ℕ} [NeZero p] (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    (C : F.ConnectedComponent) (size : C.supp.ncard = p) :
    ∃ q : ZMod p ≃ {x // F.connectedComponentMk x = C},
      ∀ i, F.Adj (q i) (q (i + 1)) := by
  classical
  obtain ⟨x, rfl⟩ := C.exists_rep
  let c := F.connectedComponentMk x
  have cycles : F.IsCycles := fun {z} _ => reg z
  have hmem : x ∈ c.supp := (c.mem_supp_iff x).mpr rfl
  have hn := (Set.ncard_pos (Set.toFinite (F.neighborSet x))).mp (by rw [reg]; decide)
  obtain ⟨w, hw, cover⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hmem hn
  have pos := Walk.not_nil_iff_lt_length.mp hw.not_nil
  let t : ℕ → ↥c.supp := fun i => ⟨w.getVert i, by
    rw [← cover, w.mem_verts_toSubgraph]
    exact w.getVert_mem_support i⟩
  let f : Fin w.length → ↥c.supp := fun i => t i.val
  have inj : Function.Injective f := by
    intro a b h
    apply Fin.ext
    apply hw.getVert_injOn' _ _ (congrArg Subtype.val h)
    · exact Nat.le_sub_one_of_lt a.isLt
    · exact Nat.le_sub_one_of_lt b.isLt
  have sur : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← cover, w.mem_verts_toSubgraph] at hy
    obtain ⟨i, hi, le⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rcases le.eq_or_lt with hi' | hi'
    · refine ⟨⟨0, pos⟩, Subtype.ext ?_⟩
      change w.getVert 0 = y
      rw [hi', w.getVert_length] at hi
      rwa [w.getVert_zero]
    · exact ⟨⟨i, hi'⟩, Subtype.ext hi⟩
  have length := Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at length
  have len : w.length = p := length.trans size
  let z : ZMod p → Fin w.length := fun i => ⟨i.val, by rw [len]; exact i.val_lt⟩
  have bij : Function.Bijective z := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b h => ZMod.val_injective p (congrArg Fin.val h), ?_⟩
    rw [ZMod.card, Fintype.card_fin, len]
  refine ⟨(Equiv.ofBijective z bij).trans (Equiv.ofBijective f ⟨inj, sur⟩), ?_⟩
  intro i
  change F.Adj (w.getVert i.val) (w.getVert (i + 1).val)
  have hi : i.val < w.length := len.symm ▸ i.val_lt
  have hs : (i + 1).val = (i.val + 1) % p := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hs]
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
  · change i.val + 1 = w.length at h
    rw [h, len, Nat.mod_self, w.getVert_zero]
    have ha := w.adj_getVert_succ hi
    rwa [h, w.getVert_length] at ha
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact w.adj_getVert_succ hi

private lemma prime_cosets {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] :
    ∃ (I : Type) (_ : Fintype I) (e : I × ZMod p ≃ K),
      ∀ i a, e (i, a + 1) = e (i, a) + 1 := by
  classical
  let j : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let S := j.toAddMonoidHom.range
  let Q := K ⧸ S
  let r : Q → K := fun i => Quotient.out i
  have repr (i : Q) : (↑(r i) : K ⧸ S) = i := Quotient.out_eq i
  let f : Q × ZMod p → K := fun t => r t.1 + j t.2
  have cls (t : Q × ZMod p) : (↑(f t) : K ⧸ S) = t.1 := by
    calc
      _ = (↑(r t.1) : K ⧸ S) := by
        symm
        apply QuotientAddGroup.eq.mpr
        refine ⟨t.2, ?_⟩
        change j t.2 = -r t.1 + (r t.1 + j t.2)
        simp
      _ = _ := repr _
  have inj : Function.Injective f := by
    rintro ⟨u, a⟩ ⟨w, b⟩ he
    have h : u = w := (cls (u, a)).symm.trans ((congrArg (fun z : K => (z : K ⧸ S)) he).trans (cls (w, b)))
    subst w
    change r u + j a = r u + j b at he
    rw [j.injective (add_left_cancel he)]
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := QuotientAddGroup.eq.mp (repr (z : K ⧸ S))
    change j a = -r (z : K ⧸ S) + z at ha
    exact ⟨((z : K ⧸ S), a), by simp [f, ha]⟩
  refine ⟨Q, inferInstance, Equiv.ofBijective f ⟨inj, sur⟩, ?_⟩
  intro i a
  change r i + j (a + 1) = r i + j a + 1
  rw [map_add, map_one, add_assoc]

private lemma prime_label {v p : ℕ} [Fact p.Prime] (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    (sizes : ∀ C : F.ConnectedComponent, C.supp.ncard = p)
    (K : Type) [Field K] [Fintype K] [CharP K p] (card : Fintype.card K = v) :
    ∃ t : Fin v ≃ K, ∀ x y, t y - t x = 1 → F.Adj x y := by
  classical
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  choose q prop using fun C => cyclic_order F reg C (sizes C)
  let g : F.ConnectedComponent × ZMod p ≃ Fin v :=
    (Equiv.sigmaEquivProdOfEquiv (fun C => (q C).symm)).symm.trans
      (Equiv.sigmaFiberEquiv F.connectedComponentMk)
  have adj (C : F.ConnectedComponent) (i : ZMod p) :
      F.Adj (g (C, i)) (g (C, i + 1)) := prop C i
  obtain ⟨I, fi, e, step⟩ := prime_cosets (p := p) K
  have ce := Fintype.card_congr e
  have cg := Fintype.card_congr g
  rw [Fintype.card_prod, card] at ce
  rw [Fintype.card_prod, Fintype.card_fin] at cg
  let a : F.ConnectedComponent ≃ I := Fintype.equivOfCardEq
    (Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := ZMod p)) (cg.trans ce.symm))
  let t := g.symm.trans ((a.prodCongr (Equiv.refl (ZMod p))).trans e)
  have tg (C : F.ConnectedComponent) (i : ZMod p) : t (g (C, i)) = e (a C, i) := by
    simp [t]
  refine ⟨t, ?_⟩
  intro x y h
  obtain ⟨⟨C, i⟩, rfl⟩ := g.surjective x
  have eq : y = g (C, i + 1) := by
    apply t.injective
    rw [sub_eq_iff_eq_add.mp h, tg, tg, step, add_comm]
  rw [eq]
  exact adj C i

private lemma solve_prime_cycles {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    {p d : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hd : d ≠ 0)
    (card : v = p ^ d) (sizes : ∀ C : F.ConnectedComponent, C.supp.ncard = p) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let K := GaloisField p d
  let : Fintype K := Fintype.ofFinite _
  have hk : Fintype.card K = v :=
    ((Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p d hd)).trans card.symm
  have oddK : (1 : K) ≠ -1 := by
    intro he
    have hz : ((2 : ℕ) : K) = 0 := by
      rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
      exact eq_neg_iff_add_eq_zero.mp he
    have dvd := (CharP.cast_eq_zero_iff K p 2).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  obtain ⟨t, lab⟩ := prime_label (p := p) F reg sizes K hk
  exact field_rows F hv reg oddK t lab

/-- Redirect the two edges to r into loops. On a triangle and squares,
the resulting neighborhoods pair up. Exactly one pair has loops. -/
private lemma punctured_pairs {v : ℕ} (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2) (r : Fin v)
    (tw : ∀ x : {x : Fin v // x ≠ r},
      ∃ z : {x : Fin v // x ≠ r}, x ≠ z ∧ ∀ y : {x : Fin v // x ≠ r},
        (F.Adj x y ∨ x = y ∧ F.Adj x r) ↔ (F.Adj z y ∨ z = y ∧ F.Adj z r)) :
    ∃ (B : Type) (_ : Fintype B) (p : {x : Fin v // x ≠ r} ≃ B × Bool) (s : B → B),
      Function.Involutive s ∧ (∃! b, s b = b) ∧
      ∀ x y, x ≠ y → s (p x).1 = (p y).1 → F.Adj x y := by
  classical
  let U := {x : Fin v // x ≠ r}
  let N (x : U) := {y : U | F.Adj x y ∨ x = y ∧ F.Adj x r}
  have sym : ∀ {x y : U}, y ∈ N x → x ∈ N y := by
    rintro x y (h | ⟨rfl, h⟩)
    · exact Or.inl (Adj.symm h)
    · exact Or.inr ⟨rfl, h⟩
  have size (x : U) : (N x).ncard = 2 := by
    rw [← reg x.val]
    let f := Equiv.swap x.val r
    refine Set.ncard_congr (fun y _ => f y) ?_ ?_ ?_
    · rintro y (h | ⟨rfl, h⟩)
      · rw [show f y = y from Equiv.swap_apply_of_ne_of_ne h.ne.symm y.property]
        exact h
      · rw [show f x = r from Equiv.swap_apply_left _ _]
        exact h
    · exact fun _ _ _ _ h => Subtype.ext (f.injective h)
    · intro y hy
      have hxy : F.Adj x y := hy
      by_cases hr : y = r
      · subst y
        exact ⟨x, Or.inr ⟨rfl, hxy⟩, Equiv.swap_apply_left _ _⟩
      · exact ⟨⟨y, hr⟩, Or.inl hxy, Equiv.swap_apply_of_ne_of_ne hxy.ne.symm hr⟩
  have twins : ∀ x : U, ∃ y, x ≠ y ∧ N x = N y := by
    intro x
    obtain ⟨y, h, e⟩ := tw x
    exact ⟨y, h, Set.ext e⟩
  obtain ⟨B, b, p, s, is, lab⟩ := twin_quotient N sym size twins
  have loop (x : U) : F.Adj r x ↔ s (p x).1 = (p x).1 := by
    rw [← lab]
    change F.Adj r x ↔ F.Adj x x ∨ x = x ∧ F.Adj x r
    simp [adj_comm]
  obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite (F.neighborSet r))).mp (by rw [reg]; decide)
  let z' : U := ⟨z, (show F.Adj r z from hz).ne.symm⟩
  let u := (p z').1
  have fixed : s u = u := (loop z').mp hz
  let a (i : B) (e : Bool) : U := p.symm (i,e)
  have pa (i : B) (e : Bool) : (p (a i e)).1 = i := by simp [a]
  have hit (i : B) (hi : s i = i) (e : Bool) : (a i e).val ∈ F.neighborSet r :=
    (loop _).mpr (by rwa [pa])
  have diff : (a u true).val ≠ (a u false).val := by
    intro h
    have h' := p.symm.injective (show p.symm (u,true) = p.symm (u,false) from Subtype.ext h)
    simp at h'
  have exactly : {(a u true).val, (a u false).val} = F.neighborSet r := by
    refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_pair diff, reg]) (Set.toFinite _)
    rintro w (rfl | rfl)
    · exact hit u fixed _
    · exact hit u fixed _
  refine ⟨B, b, p, s, is, ⟨u, fixed, ?_⟩, ?_⟩
  · intro i hi
    have h := hit i hi true
    rw [← exactly] at h
    rcases h with h | h
    · exact (pa i true).symm.trans ((congrArg (fun x => (p x).1) (Subtype.ext h)).trans (pa _ _))
    · exact (pa i true).symm.trans ((congrArg (fun x => (p x).1) (Subtype.ext h)).trans (pa _ _))
  · intro x y ne h
    exact ((lab x y).mpr h).resolve_right (fun e => ne e.1)

private lemma label_one_fixed {B : Type} [Fintype B] (s : B → B)
    (is : Function.Involutive s) (one : ∃! b, s b = b) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (q : B ≃ A),
      (∀ a : A, ∃ w, w + w = a) ∧ ∀ b, q (s b) = - q b := by
  classical
  obtain ⟨u, hu, only⟩ := one
  let C := {b : B // b ≠ u}
  let t (x : C) : C := ⟨s x, fun h => x.property (is.injective (h.trans hu.symm))⟩
  have it : Function.Involutive t := fun x => Subtype.ext (is _)
  have ft : ∀ x, t x ≠ x := fun x h => x.property (only x (congrArg Subtype.val h))
  obtain ⟨D, d, g, _⟩ := split_pairs t it ft
  have ds := Fintype.card_congr g
  rw [Fintype.card_prod, Fintype.card_bool] at ds
  let n := Fintype.card C + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let A := ZMod n
  have half : ∀ a : A, ∃ w, w + w = a := by
    intro a
    refine ⟨(Fintype.card D + 1) • a, ?_⟩
    have hn : Fintype.card D + 1 + (Fintype.card D + 1) = n + 1 := by unfold n; omega
    rw [← add_smul, hn, add_smul, one_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
  have inj : Function.Injective (fun a : A => a + a) :=
    Finite.injective_iff_surjective.mpr (fun a => half a)
  let E := {a : A // a ≠ 0}
  let neg (x : E) : E := ⟨-x.val, neg_ne_zero.mpr x.property⟩
  have ine : Function.Involutive neg := fun x => Subtype.ext (neg_neg _)
  have fne (x : E) : neg x ≠ x := by
    intro h
    have e : -x.val = x.val := congrArg Subtype.val h
    apply x.property
    apply inj
    change x.val + x.val = (0 : A) + 0
    exact (congrArg (x.val + ·) e.symm).trans ((add_neg_cancel _).trans (zero_add _).symm)
  have sz := Fintype.card_congr (Equiv.optionSubtypeNe (0 : A))
  rw [Fintype.card_option, ZMod.card] at sz
  obtain ⟨q, hq⟩ := relabel_pairs t neg it ine ft fne
    (Nat.succ.inj (show Fintype.card C + 1 = Fintype.card E + 1 from sz.symm))
  let p := (Equiv.optionSubtypeNe u).symm.trans
    (q.optionCongr.trans (Equiv.optionSubtypeNe (0 : A)))
  have p0 : p u = 0 := by
    have h : (Equiv.optionSubtypeNe u).symm u = none := by
      rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_none]
    simp [p, h]
    exact Equiv.optionSubtypeNe_none (0 : A)
  have pc (x : C) : p x.val = (q x).val := by
    have h : (Equiv.optionSubtypeNe u).symm x.val = some x := by
      rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_some]
    simp [p, h]
    exact Equiv.optionSubtypeNe_some (0 : A) (q x)
  refine ⟨A, inferInstance, inferInstance, p, half, ?_⟩
  intro b
  by_cases h : b = u
  · rw [h, hu, p0, neg_zero]
  let z : C := ⟨b,h⟩
  change p (t z).val = -p z.val
  rw [pc, pc, hq]

private lemma solve_punctured_pairs {v : ℕ} (F : SimpleGraph (Fin v))
    (reg : ∀ x, (F.neighborSet x).ncard = 2)
    (tw : ∃ r : Fin v, ∀ x : {x : Fin v // x ≠ r},
      ∃ z : {x : Fin v // x ≠ r}, x ≠ z ∧ ∀ y : {x : Fin v // x ≠ r},
        (F.Adj x y ∨ x = y ∧ F.Adj x r) ↔ (F.Adj z y ∨ z = y ∧ F.Adj z r)) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  classical
  obtain ⟨r, ht⟩ := tw
  obtain ⟨B, b, p, s, is, one, adj⟩ := punctured_pairs F reg r ht
  obtain ⟨A, add, fa, q, half, neg⟩ := label_one_fixed s is one
  let U := {x : Fin v // x ≠ r}
  let f := p.trans (q.prodCongr (Equiv.refl Bool))
  let t (a : A) := f.trans (((Equiv.subRight a).prodCongr (Equiv.refl Bool)).trans f.symm)
  have trans (a : A) (x : U) : q (p (t a x)).1 = q (p x).1 - a := by
    change (f (t a x)).1 = (f x).1 - a
    simp [t]
  have sz := Fintype.card_congr (Equiv.optionSubtypeNe r)
  have prod := Fintype.card_congr f
  rw [Fintype.card_option, Fintype.card_fin] at sz
  rw [Fintype.card_prod, Fintype.card_bool] at prod
  let e : A → Equiv.Perm (Fin v) := fun a => Equiv.Perm.extendDomain (t a) (Equiv.refl U)
  have act (a : A) (x : U) : e a x.val = (t a x).val :=
    Equiv.Perm.extendDomain_apply_image (t a) (Equiv.refl U) x
  have hit (x y : U) (ne : x ≠ y) : ∃ a, F.Adj (e a x.val) (e a y.val) := by
    obtain ⟨a, ha⟩ := half (q (p x).1 + q (p y).1)
    refine ⟨a, ?_⟩
    rw [act, act]
    apply adj _ _ ((t a).injective.ne ne)
    apply q.injective
    rw [neg, trans, trans]
    apply neg_eq_of_add_eq_zero_right
    rw [sub_add_sub_comm, ha, sub_self]
  refine finish_rows F reg e r (by omega) ?_
  intro x hx
  have emp : {y : Fin v | y ≠ r ∧ x ≠ y ∧ ¬ ∃ i, F.Adj (e i x) (e i y)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨hy, ne, no⟩
    exact no (hit ⟨x,hx⟩ ⟨y,hy⟩ (fun h => ne (congrArg Subtype.val h)))
  rw [emp, Set.ncard_empty]
  exact Nat.zero_le _
/-- Odd residual problem. Cover only the nonedges of the fixed first row
away from a point, by injections on that smaller set. -/
def H1 : Prop :=
  ∀ v : ℕ, 300 < v → v % 2 = 1 → ∀ F : SimpleGraph (Fin v),
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    (¬ ∃ p d : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ d ≠ 0 ∧ v = p ^ d ∧
      ∀ C : F.ConnectedComponent, C.supp.ncard = p) →
    (¬ ∃ r : Fin v, ∀ x : {x : Fin v // x ≠ r},
      ∃ z : {x : Fin v // x ≠ r}, x ≠ z ∧ ∀ y : {x : Fin v // x ≠ r},
        (F.Adj x y ∨ x = y ∧ F.Adj x r) ↔ (F.Adj z y ∨ z = y ∧ F.Adj z r)) →
    ∃ (r : Fin v) (f : Fin ((v - 3) / 2) → {x : Fin v // x ≠ r} ↪ Fin v),
      ∀ x y : {x : Fin v // x ≠ r}, x ≠ y → ¬ F.Adj x y →
        ∃ i, F.Adj (f i x) (f i y)

/-- Even residual problem. At each remaining vertex one nonedge may be
missed. The omissions need not be specified or matched in advance. -/
def H2 : Prop :=
  ∀ v : ℕ, 300 < v → v % 2 = 0 → ∀ F : SimpleGraph (Fin v),
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    (¬ ∀ x, ∃ y, x ≠ y ∧ F.neighborSet x = F.neighborSet y) →
    ∃ (r : Fin v) (f : Fin ((v - 3) / 2) → {x : Fin v // x ≠ r} ↪ Fin v),
      ∀ x : {x : Fin v // x ≠ r},
        ({y : {x : Fin v // x ≠ r} | x ≠ y ∧ ¬ F.Adj x y ∧
          ¬ ∃ i, F.Adj (f i x) (f i y)} : Set _).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_arxiv_2306_12713_R1_H2_R1.H2 := by
  intro oddCase evenCase v hv F h6 reg disc _
  have h3 : 3 ≤ v := by omega
  rcases Nat.mod_two_eq_zero_or_one v with ev | odd
  · by_cases tw : ∀ x, ∃ y, x ≠ y ∧ F.neighborSet x = F.neighborSet y
    · exact solve_twins F h3 reg tw
    apply from_core F h3 reg
    rw [ev]
    exact evenCase v hv ev F reg disc tw
  · by_cases pow : ∃ p d : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ d ≠ 0 ∧ v = p ^ d ∧
      ∀ C : F.ConnectedComponent, C.supp.ncard = p
    · obtain ⟨p, d, hp, h3p, hd, card, sizes⟩ := pow
      exact solve_prime_cycles F h3 reg hp h3p hd card sizes
    by_cases tw : ∃ r : Fin v, ∀ x : {x : Fin v // x ≠ r},
      ∃ z : {x : Fin v // x ≠ r}, x ≠ z ∧ ∀ y : {x : Fin v // x ≠ r},
        (F.Adj x y ∨ x = y ∧ F.Adj x r) ↔ (F.Adj z y ∨ z = y ∧ F.Adj z r)
    · exact solve_punctured_pairs F reg tw
    obtain ⟨r, f, cover⟩ := oddCase v hv odd F reg disc pow tw
    apply from_core F h3 reg
    refine ⟨r, f, ?_⟩
    intro x
    rw [odd, Nat.sub_self]
    apply le_of_eq
    apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨ne, nedge, no⟩
    exact no (cover x y ne nedge)

end OMA.R_arxiv_2306_12713_R1_H2_R1_H2_R1
