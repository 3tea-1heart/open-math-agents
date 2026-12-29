import OMAReductions.R_max_minimal_dominating_sets_R1_H2_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Orders 7, 8 and 9

Enumerate all labelled graphs on seven vertices in parallel over bit positions.
On eight and nine vertices first normalize a pair of equal-degree vertices.
Their mutual edge is a Boolean, and the remaining vertices have four possible
neighborhoods within the pair. Two classes have equal size.

Each table checks one threshold, using a unary counter with one Boolean
coordinate per graph. The graph index is the same in every row and operation.
All computations are replayed by the kernel. No external graphs are used.
-/

namespace MdsFinite

open OMA.S_max_minimal_dominating_sets

section Tables

/-- Bit j of a column is the value of variable i under assignment j.
Doubling the current table extends it by one independent Boolean variable. -/
theorem column_bit (i t j : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k prev ↦
      if i = k then (((1 : ℕ) <<< (2^k)) - 1) <<< (2^k)
      else prev ||| (prev <<< (2^k))) t).testBit j =
    (decide (j < 2^t) && j.testBit i) := by
  let m := Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k prev ↦
    if i = k then (((1 : ℕ) <<< (2^k)) - 1) <<< (2^k)
    else prev ||| (prev <<< (2^k)))
  have succ (k : ℕ) : m (k+1) = if i = k then (((1 : ℕ) <<< (2^k)) - 1) <<< (2^k)
      else m k ||| (m k <<< (2^k)) := rfl
  change (m t).testBit j = _
  induction t generalizing j with
  | zero =>
    change (0 : ℕ).testBit j = _
    by_cases h : j = 0
    · simp [h]
    · simp [show ¬ j < 1 by omega]
  | succ t ih =>
    have bound : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ, Nat.mul_two]
    rw [succ]
    by_cases e : i = t
    · subst i
      rw [if_pos rfl, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow_sub_one]
      by_cases a : j < 2^t
      · simp [Nat.testBit_lt_two_pow a, show ¬j ≥ 2^t by omega]
      by_cases b : j < 2^(t+1)
      · simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt a) b,
          b, show j ≥ 2^t by omega, show j - 2^t < 2^t by omega]
      · simp [b, show ¬ j - 2^t < 2^t by omega]
    · rw [if_neg e, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases a : j < 2^t
      · simp [a, show ¬ j ≥ 2^t by omega, show j < 2^(t+1) by omega]
      by_cases b : j < 2^(t+1)
      · have eq : j.testBit i = (j - 2^t).testBit i := by
          rcases lt_or_gt_of_ne e with h | h
          · have hh := Nat.testBit_two_pow_add_gt h (j - 2^t)
            rwa [Nat.add_sub_of_le (Nat.le_of_not_gt a)] at hh
          · have hi : j < 2^i := b.trans_le (Nat.pow_le_pow_right (by decide) h)
            rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow
              (show j - 2^t < 2^i by omega)]
        simp [a, b, show j ≥ 2^t by omega, show j - 2^t < 2^t by omega, eq]
      · simp [a, b, show ¬ j - 2^t < 2^t by omega]

/-- No Boolean assignment is missed by the table. -/
theorem bit_assignment (a : ℕ → Bool) (n : ℕ) :
    ∃ j < 2^n, ∀ i < n, j.testBit i = a i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj, spec⟩ := ih
    cases hn : a n
    · refine ⟨j, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases h : i = n
      · subst i
        exact (Nat.testBit_lt_two_pow hj).trans hn.symm
      · exact spec i (by omega)
    · have lt : 2^n + j < 2^(n+1) := by rw [pow_succ]; omega
      refine ⟨2^n + j, lt, ?_⟩
      intro i hi
      by_cases h : i = n
      · subst i
        exact (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) lt).trans hn.symm
      · have h' : i < n := by omega
        exact (Nat.testBit_two_pow_add_gt h' j).trans (spec i h')

theorem or_bit {α : Type} (L : List α) (f : α → ℕ) (j : ℕ) :
    (L.foldr (fun x s ↦ f x ||| s) 0).testBit j = true ↔
      ∃ x ∈ L, (f x).testBit j = true := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

theorem and_bit {α : Type} (L : List α) (f : α → ℕ) {j full : ℕ}
    (h : full.testBit j = true) :
    (L.foldr (fun x s ↦ f x &&& s) full).testBit j = true ↔
      ∀ x ∈ L, (f x).testBit j = true := by
  induction L with
  | nil => simp [h]
  | cons x L ih => simp [ih]

/-- Unary threshold DP. Every operation is pointwise in the same bit j.
No arithmetic additions across assignments are involved. -/
theorem threshold_bit {α : Type} (L : List α) (good : α → ℕ) {full j : ℕ}
    (on : full.testBit j = true) (k : ℕ) :
    let step := fun S (f : ℕ → ℕ) k ↦ if k = 0 then full else f k ||| (f (k-1) &&& good S)
    let base := fun k : ℕ ↦ if k = 0 then full else 0
    (L.foldr step base k).testBit j = true ↔
      k ≤ (L.filter fun x ↦ (good x).testBit j).length := by
  dsimp only
  induction L generalizing k with
  | nil => cases k <;> simp [on]
  | cons x L ih =>
    cases k with
    | zero => simp [on]
    | succ k =>
      rw [List.foldr_cons, if_neg (Nat.succ_ne_zero _), Nat.testBit_or, Nat.testBit_and,
        Bool.or_eq_true, Bool.and_eq_true, ih, ih, List.filter_cons]
      cases hx : (good x).testBit j <;> simp; omega

/-- Read a packed threshold certificate against the exact imported definition.
Every minimal dominating set supplies its sorted duplicate-free sublist. -/
theorem table_bound {n : ℕ} (G : SimpleGraph (Fin n)) (edge : Fin n → Fin n → ℕ)
    {full j : ℕ} (on : full.testBit j = true)
    (edgeBit : ∀ u v, (edge u v).testBit j = true ↔ u = v ∨ G.Adj u v) (k : ℕ)
    (cert :
      let L := List.finRange n
      let dom := fun S : List (Fin n) ↦
        L.foldr (fun v acc ↦ S.foldr (fun u t ↦ edge u v ||| t) 0 &&& acc) full
      let good := fun S : List (Fin n) ↦
        dom S &&& (full ^^^ S.foldr (fun u acc ↦ dom (S.erase u) ||| acc) 0)
      let step := fun S (f : ℕ → ℕ) k ↦ if k = 0 then full else f k ||| (f (k-1) &&& good S)
      let base := fun k : ℕ ↦ if k = 0 then full else 0
      L.sublists.foldr step base (k+1) = 0) :
    count G ≤ k := by
  classical
  let L := List.finRange n
  let dom := fun S : List (Fin n) ↦
    L.foldr (fun v acc ↦ S.foldr (fun u t ↦ edge u v ||| t) 0 &&& acc) full
  let good := fun S : List (Fin n) ↦
    dom S &&& (full ^^^ S.foldr (fun u acc ↦ dom (S.erase u) ||| acc) 0)
  let accepted := L.sublists.filter fun S ↦ (good S).testBit j
  have cap : accepted.length ≤ k := by
    by_contra! lt
    have t := (threshold_bit L.sublists good on (k+1)).mpr lt
    rw [cert, Nat.zero_testBit] at t
    contradiction
  have dom_iff (S : List (Fin n)) (D : Finset (Fin n)) (hs : ∀ v, v ∈ S ↔ v ∈ D) :
      (dom S).testBit j = true ↔ Dominates G D := by
    unfold dom
    rw [and_bit L (fun v ↦ S.foldr (fun u t ↦ edge u v ||| t) 0) on]
    constructor
    · intro h v
      obtain ⟨u, hu, he⟩ := (or_bit S (fun u ↦ edge u v) j).mp (h v (List.mem_finRange _))
      rcases (edgeBit u v).mp he with eq | adj
      · exact Or.inl (eq ▸ (hs u).mp hu)
      · exact Or.inr ⟨u, (hs u).mp hu, adj⟩
    · intro h v _
      apply (or_bit S (fun u ↦ edge u v) j).mpr
      rcases h v with hv | ⟨u, hu, adj⟩
      · exact ⟨v, (hs _).mpr hv, (edgeBit v v).mpr (.inl rfl)⟩
      · exact ⟨u, (hs _).mpr hu, (edgeBit u v).mpr (.inr adj)⟩
  let encode := fun D : Finset (Fin n) ↦ L.filter (fun u ↦ decide (u ∈ D))
  have mem (D) (u) : u ∈ encode D ↔ u ∈ D := by simp [encode, L]
  have hgood (D) (hd : OMA.S_max_minimal_dominating_sets.Minimal G D) :
      (good (encode D)).testBit j = true := by
    have nd : (encode D).Nodup := (List.nodup_finRange n).filter _
    unfold good
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, on, Bool.true_xor, Bool.not_eq_true',
        ← Bool.not_eq_true, or_bit]
    refine ⟨(dom_iff _ D (mem D)).mpr hd.1, ?_⟩
    rintro ⟨u, hu, smaller⟩
    refine hd.2 u ((mem D _).mp hu) ((dom_iff _ (D.erase u) ?_).mp smaller)
    intro v
    rw [nd.mem_erase_iff, Finset.mem_erase, mem]
  unfold count
  refine le_trans ?_ ((List.toFinset_card_le accepted).trans cap)
  refine Finset.card_le_card_of_injOn encode ?_ ?_
  · intro D hd
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist, hgood _ (Finset.mem_filter.mp hd).2⟩)
  · intro D _ E _ he
    ext x
    rw [← mem, ← mem, he]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
/-- No one of the 2^21 labelled seven-vertex graphs reaches 23 minimal sets. -/
theorem checked_seven :
  let L := List.finRange 7
  let full := ((1 : ℕ) <<< (2^21)) - 1
  let col := fun i : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun t prev ↦
    if i = t then (((1 : ℕ) <<< (2^t)) - 1) <<< (2^t)
    else prev ||| (prev <<< (2^t))) 21
  let edge := fun v w : Fin 7 ↦
    let a := min v.val w.val
    let b := max v.val w.val
    if a = b then full
    else col (b * (b-1) / 2 + a)
  let dom := fun S : List (Fin 7) ↦
    L.foldr (fun v acc ↦ S.foldr (fun u t ↦ edge u v ||| t) 0 &&& acc) full
  let good := fun S : List (Fin 7) ↦
    dom S &&& (full ^^^ S.foldr (fun u acc ↦ dom (S.erase u) ||| acc) 0)
  let step := fun S (f : ℕ → ℕ) k ↦ if k = 0 then full else f k ||| (f (k-1) &&& good S)
  let base := fun k : ℕ ↦ if k = 0 then full else 0
  L.sublists.foldr step base 23 = 0 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- Convert the packed result to a statement about every simple graph on Fin 7. -/
theorem seven_bound (G : SimpleGraph (Fin 7)) : count G ≤ 22 := by
  classical
  let addr := fun u v : Fin 7 ↦
    let a := min u.val v.val
    let b := max u.val v.val
    b * (b-1) / 2 + a
  have range : ∀ u v, u ≠ v → addr u v < 21 := by decide +kernel
  have unique : ∀ u v a b, u ≠ v → a ≠ b → addr a b = addr u v →
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by decide +kernel
  let bit := fun i ↦ decide (∃ u v, G.Adj u v ∧ addr u v = i)
  obtain ⟨j, lt, val⟩ := bit_assignment bit 21
  let full := ((1 : ℕ) <<< (2^21)) - 1
  let col := fun i : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun t prev ↦
    if i = t then (((1 : ℕ) <<< (2^t)) - 1) <<< (2^t)
    else prev ||| (prev <<< (2^t))) 21
  let edge := fun u v : Fin 7 ↦
    if min u.val v.val = max u.val v.val then full else col (addr u v)
  have on : full.testBit j = true := by
    unfold full
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true lt]
  have link (u v : Fin 7) : (edge u v).testBit j = true ↔ u = v ∨ G.Adj u v := by
    by_cases same : u = v
    · subst v
      simp only [edge, min_self, max_self, if_true, on, true_or]
    have ne : min u.val v.val ≠ max u.val v.val := by omega
    unfold edge col
    rw [if_neg ne, column_bit, decide_eq_true lt, Bool.true_and, val _ (range _ _ same)]
    simp only [bit, decide_eq_true_eq, same, false_or]
    constructor
    · rintro ⟨a, b, ab, h⟩
      rcases unique u v a b same ab.ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ab
      · exact ab.symm
    · exact fun h ↦ ⟨u, v, h, rfl⟩
  exact table_bound G edge on link 22 checked_seven

end Tables

section Pivots

variable {m : ℕ}

/-- The graph is relabelled, including the deletion tests in minimality. -/
theorem reindex_bound (G : SimpleGraph (Fin m)) (σ : Equiv.Perm (Fin m)) :
    count G ≤ count (G.comap σ) := by
  classical
  let H := G.comap σ
  let f := fun D : Finset (Fin m) ↦ D.map σ.symm.toEmbedding
  have mem (D : Finset (Fin m)) (i : Fin m) : i ∈ f D ↔ σ i ∈ D := by
    rw [show f D = D.map σ.symm.toEmbedding by rfl, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · exact fun h ↦ ⟨σ i, h, σ.symm_apply_apply i⟩
  have transfer (D : Finset (Fin m)) : Dominates H (f D) ↔ Dominates G D := by
    constructor
    · intro h v
      obtain ⟨i, rfl⟩ := σ.surjective v
      rcases h i with hi | ⟨j, hj, e⟩
      · exact Or.inl ((mem _ _).mp hi)
      · exact Or.inr ⟨σ j, (mem _ _).mp hj, e⟩
    · intro h i
      rcases h (σ i) with hi | ⟨v, hv, e⟩
      · exact Or.inl ((mem _ _).mpr hi)
      obtain ⟨j, rfl⟩ := σ.surjective v
      exact Or.inr ⟨j, (mem _ _).mpr hv, e⟩
  unfold count
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro D hd
    obtain ⟨dom, minD⟩ := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (transfer D).mpr dom, ?_⟩
    intro i hi
    have eq : f (D.erase (σ i)) = (f D).erase i := by
      simp [f, Finset.map_erase]
    rw [← eq, transfer]
    exact minD _ ((mem _ _).mp hi)
  · intro D _ E _ h
    ext v
    obtain ⟨i, rfl⟩ := σ.surjective v
    rw [← mem, ← mem, h]

/-- In a simple graph, degrees zero and the largest possible degree cannot
occur together. Hence two vertices have the same degree. -/
theorem equal_degree (G : SimpleGraph (Fin (m+2))) [DecidableRel G.Adj] :
    ∃ x y, x ≠ y ∧ G.degree x = G.degree y := by
  let d := fun x ↦ (⟨G.degree x, by simpa using G.degree_lt_card_verts x⟩ : Fin (m+2))
  by_contra! h
  have inj : Function.Injective d := fun x y e ↦ by
    by_contra ne
    exact h x y ne (congrArg Fin.val e)
  have sur := Finite.surjective_of_injective inj
  obtain ⟨x, hx⟩ := sur ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := sur ⟨m+1, by omega⟩
  have dx : G.degree x = 0 := congrArg Fin.val hx
  have dy : G.degree y = m+1 := congrArg Fin.val hy
  have xy : x ≠ y := by intro e; subst y; omega
  have eq : G.neighborFinset y = Finset.univ.erase y := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne.symm,
        Finset.mem_univ _⟩
    · simp [dy]
  have adj : G.Adj y x := (G.mem_neighborFinset y x).mp (by simp [eq, xy])
  exact (G.degree_pos_iff_exists_adj _ |>.mpr ⟨y, adj.symm⟩).ne' dx

/-- Sorted colors below t occupy exactly an initial segment. -/
theorem prefix_size (f : Fin m → ℕ) (t : ℕ) (i : Fin m) :
    f (Tuple.sort f i) < t ↔ i.val < (Finset.univ.filter (fun x ↦ f x < t)).card := by
  let σ := Tuple.sort f
  let A := Finset.univ.filter fun v ↦ f (σ v) < t
  have card : A.card = (Finset.univ.filter (fun x ↦ f x < t)).card := by
    have h := Equiv.sum_comp σ (fun x ↦ if f x < t then (1 : ℕ) else 0)
    simpa only [A, Finset.sum_boole, Nat.cast_id] using h
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  rw [← card]
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ A := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (mono (Finset.mem_Iic.mp hj)) h⟩
    have hle := Finset.card_le_card sub
    rw [Fin.card_Iic] at hle
    exact hle
  · intro h
    by_contra! hi
    have sub : A ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact (Finset.mem_filter.mp hj).2.not_ge (hi.trans (mono hji))
    have hle := Finset.card_le_card sub
    rw [Fin.card_Iio] at hle
    exact h.not_ge hle

set_option maxHeartbeats 900000 in
/-- Sort the remaining m vertices by their relation to a pair of equal degree.
The order is both, first only, second only, neither, then the two pivots. -/
theorem pivot_form (G : SimpleGraph (Fin (m+2))) :
    ∃ (H : SimpleGraph (Fin (m+2))) (a b : ℕ) (e : Bool), count G ≤ count H ∧
      a + 2*b ≤ m ∧
      ∀ u v : Fin (m+2), u.val < v.val → m ≤ v.val →
        (H.Adj u v ↔ if v.val = m then u.val < a + b
          else if u.val = m then e = true
          else u.val < a ∨ (a + b ≤ u.val ∧ u.val < a + 2*b)) := by
  classical
  obtain ⟨x, y, ne, eq⟩ := equal_degree G
  let color := fun v ↦ if v = x then 4 else if v = y then 5 else
    if G.Adj x v then (if G.Adj y v then 0 else 1) else if G.Adj y v then 2 else 3
  let A := fun t ↦ Finset.univ.filter fun v ↦ color v < t
  let a := (A 1).card
  let b := (A 2).card - a
  let e := decide (G.Adj x y)
  let σ := Tuple.sort color
  let H := G.comap σ
  have pref (i t) : color (σ i) < t ↔ i.val < (A t).card := prefix_size color t i
  have shift (v : Fin (m+2)) :
      2 * (if color v < 2 then 1 else 0) + (if G.Adj y v then 1 else 0) +
        (if v = y then e.toNat else 0) =
      (if color v < 1 then 1 else 0) + (if color v < 3 then 1 else 0) +
        (if G.Adj x v then 1 else 0) + (if v = x then e.toNat else 0) := by
    by_cases vx : v = x
    · subst v
      by_cases h : G.Adj x y <;> simp [color, e, ne, h, G.adj_comm y x]
    by_cases vy : v = y
    · subst v
      by_cases h : G.Adj x y <;> simp [color, e, ne.symm, h]
    by_cases hi : G.Adj x v <;> by_cases hj : G.Adj y v <;> simp [color, vx, vy, hi, hj]
  have mid : 2 * (A 2).card = (A 1).card + (A 3).card := by
    have sum := Finset.sum_congr (Finset.Subset.antisymm
      (Finset.Subset.refl (Finset.univ : Finset (Fin (m+2)))) (Finset.Subset.refl _))
      (fun v _ ↦ shift v)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
      ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at sum
    unfold A
    omega
  have h4 : A 4 = ({x,y} : Finset (Fin (m+2)))ᶜ := by
    ext v
    by_cases vx : v = x <;> by_cases vy : v = y <;>
      simp [A, color, vx, vy, ne, ne.symm]
    split_ifs <;> decide
  have h5 : A 5 = ({y} : Finset (Fin (m+2)))ᶜ := by
    ext v
    by_cases vx : v = x <;> by_cases vy : v = y <;>
      simp [A, color, vx, vy, ne, ne.symm]
    split_ifs <;> decide
  have c4 : (A 4).card = m := by rw [h4]; simp [Finset.card_compl, ne]
  have c5 : (A 5).card = m + 1 := by rw [h5]; simp [Finset.card_compl]
  have le12 : (A 1).card ≤ (A 2).card :=
    Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hv).2).trans (by decide)⟩
  have le34 : (A 3).card ≤ (A 4).card :=
    Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hv).2).trans (by decide)⟩
  have c2 : (A 2).card = a+b := by unfold b a; omega
  have c3 : (A 3).card = a+2*b := by unfold b a; omega
  have mov (i) : σ i ≠ x ∧ σ i ≠ y ↔ i.val < m := by
    have h : σ i ∈ A 4 ↔ i.val < m := by simp only [A, Finset.mem_filter, Finset.mem_univ,
      true_and, pref i 4, c4]
    rwa [h4, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have second (i) : σ i ≠ y ↔ i.val < m+1 := by
    have h : σ i ∈ A 5 ↔ i.val < m+1 := by simp only [A, Finset.mem_filter, Finset.mem_univ,
      true_and, pref i 5, c5]
    rwa [h5, Finset.mem_compl, Finset.mem_singleton] at h
  have first (i) (hi : i.val = m) : σ i = x := by
    by_contra nn
    have := (mov i).mp ⟨nn, (second i).mpr (by omega)⟩
    omega
  refine ⟨H, a, b, e, reindex_bound G σ, by omega, ?_⟩
  intro u v uv mv
  change G.Adj (σ u) (σ v) ↔ _
  by_cases vx : v.val = m
  · have ⟨ux, uy⟩ := (mov u).mpr (by omega)
    have k := pref u 2
    rw [c2] at k
    rw [if_pos vx, first v vx, G.adj_comm, ← k]
    by_cases hx : G.Adj x (σ u) <;> by_cases hy : G.Adj y (σ u) <;>
      simp [color, ux, uy, hx, hy]
  · have vy : σ v = y := by
      by_contra nn
      have := (second v).mp nn
      omega
    rw [if_neg vx, vy]
    by_cases um : u.val = m
    · rw [if_pos um, first u um]
      exact (decide_eq_true_iff).symm
    have ⟨ux, uy⟩ := (mov u).mpr (by omega)
    have h1 := pref u 1
    have h2 := pref u 2
    have h3 := pref u 3
    change _ ↔ u.val < a at h1
    rw [c2] at h2
    rw [c3] at h3
    rw [if_neg um, G.adj_comm, ← h1, ← not_lt, ← h2, ← h3]
    by_cases hx : G.Adj x (σ u) <;> by_cases hy : G.Adj y (σ u) <;>
      simp [color, ux, uy, hx, hy]

theorem addr_mono {i j l : ℕ} (ij : i < j) (jl : j < l) :
    j * (j-1) / 2 + i < l * (l-1) / 2 := by
  have h := Nat.mul_le_mul (show j+1 ≤ l by omega) (show j ≤ l-1 by omega)
  have eq : (j+1)*j = j*(j-1)+2*j := by
    cases j with
    | zero => decide
    | succ j => rw [Nat.add_sub_cancel]; ring
  rw [eq] at h
  omega

/-- Strict upper-triangle coordinates use distinct bits. -/
theorem addr_inj {a b u v : ℕ} (ab : a < b) (uv : u < v)
    (h : b*(b-1)/2+a = v*(v-1)/2+u) : a = u ∧ b = v := by
  rcases lt_trichotomy b v with lt | eq | gt
  · have := addr_mono ab lt
    omega
  · subst b
    omega
  · have := addr_mono uv gt
    omega

set_option maxHeartbeats 850000 in
/-- Cover every graph by a degree-pair chart. The low r edges are varied
in parallel, and the remaining s bits are explicit chart parameters. -/
theorem by_pivots (m r s k : ℕ) (width : m * (m-1) / 2 ≤ r + s)
    (cert : ∀ (p c : Fin (m+1)) (e : Bool) (w : Fin (2^s)), p.val + 2*c.val ≤ m →
      let L := List.finRange (m+2)
      let full := ((1 : ℕ) <<< (2^r)) - 1
      let col := fun i : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun t prev ↦
        if i = t then (((1 : ℕ) <<< (2^t)) - 1) <<< (2^t)
        else prev ||| (prev <<< (2^t))) r
      let edge := fun u v : Fin (m+2) ↦
        let a := min u.val v.val
        let b := max u.val v.val
        let i := b * (b-1) / 2 + a
        if a = b then full else if b < m then
          if i < r then col i else if w.val.testBit (i-r) then full else 0
        else if (if b = m then a < p.val+c.val
          else if a = m then e = true
          else a < p.val ∨ (p.val+c.val ≤ a ∧ a < p.val+2*c.val)) then full else 0
      let dom := fun S : List (Fin (m+2)) ↦
        L.foldr (fun v acc ↦ S.foldr (fun u t ↦ edge u v ||| t) 0 &&& acc) full
      let good := fun S : List (Fin (m+2)) ↦
        dom S &&& (full ^^^ S.foldr (fun u acc ↦ dom (S.erase u) ||| acc) 0)
      let step := fun S (f : ℕ → ℕ) k ↦ if k = 0 then full else f k ||| (f (k-1) &&& good S)
      let base := fun k : ℕ ↦ if k = 0 then full else 0
      L.sublists.foldr step base (k+1) = 0)
    (G : SimpleGraph (Fin (m+2))) : count G ≤ k := by
  classical
  obtain ⟨H, a₀, b₀, e, le, len, spec⟩ := pivot_form G
  let p : Fin (m+1) := ⟨a₀, by omega⟩
  let c : Fin (m+1) := ⟨b₀, by omega⟩
  let bit := fun i ↦ decide (∃ u v : Fin (m+2), H.Adj u v ∧ u.val < v.val ∧
    v.val * (v.val-1) / 2 + u.val = i)
  obtain ⟨j, lt, lo⟩ := bit_assignment bit r
  obtain ⟨z, zlt, hi⟩ := bit_assignment (fun a ↦ bit (a+r)) s
  let w : Fin (2^s) := ⟨z, zlt⟩
  let full := ((1 : ℕ) <<< (2^r)) - 1
  let col := fun i : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun t prev ↦
    if i = t then (((1 : ℕ) <<< (2^t)) - 1) <<< (2^t)
    else prev ||| (prev <<< (2^t))) r
  let label := fun a b : ℕ ↦
    let i := b * (b-1) / 2 + a
    if a = b then full else if b < m then
      if i < r then col i else if w.val.testBit (i-r) then full else 0
    else if (if b = m then a < p.val+c.val
      else if a = m then e = true
      else a < p.val ∨ (p.val+c.val ≤ a ∧ a < p.val+2*c.val)) then full else 0
  let edge := fun u v : Fin (m+2) ↦ label (min u.val v.val) (max u.val v.val)
  have on : full.testBit j = true := by
    unfold full
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true lt]
  have test (P : Prop) [Decidable P] : (if P then full else 0).testBit j = true ↔ P := by
    by_cases h : P <;> simp [h, on]
  have upper (u v : Fin (m+2)) (uv : u.val < v.val) :
      (label u.val v.val).testBit j = true ↔ H.Adj u v := by
    dsimp only [label]
    rw [if_neg uv.ne]
    by_cases vm : v.val < m
    · rw [if_pos vm]
      let i := v.val * (v.val-1) / 2 + u.val
      have ij : i < r + s := (addr_mono uv vm).trans_le width
      have eq : bit i = true ↔ H.Adj u v := by
        simp only [bit, decide_eq_true_eq]
        constructor
        · rintro ⟨a,b,ab,h,eq⟩
          have ⟨e₁,e₂⟩ := addr_inj h uv eq
          rwa [Fin.ext e₁, Fin.ext e₂] at ab
        · exact fun h ↦ ⟨u,v,h,uv,rfl⟩
      rw [← eq]
      by_cases small : i < r
      · rw [if_pos small]
        unfold col
        rw [column_bit, decide_eq_true lt, Bool.true_and, lo _ small]
      · rw [if_neg small, test]
        change z.testBit (i-r) = true ↔ bit i = true
        rw [hi (i-r) (by omega), Nat.sub_add_cancel (by omega)]
    · rw [if_neg vm, test, spec u v uv (Nat.le_of_not_gt vm)]
  have link (u v : Fin (m+2)) : (edge u v).testBit j = true ↔ u = v ∨ H.Adj u v := by
    rcases lt_trichotomy u v with l | e' | g
    · unfold edge
      rw [min_eq_left (show u.val ≤ v.val from l.le),
        max_eq_right (show u.val ≤ v.val from l.le), upper u v l, or_iff_right l.ne]
    · subst v
      simp [edge, label, on]
    · unfold edge
      rw [min_eq_right (show v.val ≤ u.val from g.le),
        max_eq_left (show v.val ≤ u.val from g.le), upper v u g, H.adj_comm v u,
        or_iff_right g.ne.symm]
  exact le.trans (table_bound H edge on link k (cert p c e w len))

end Pivots

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
/-- With two equal-degree pivots only 15 edges are left undetermined. -/
theorem eight_bound (G : SimpleGraph (Fin 8)) : count G ≤ 36 := by
  refine by_pivots 6 15 0 36 (by decide) ?_ G
  intro p c e w
  fin_cases p <;> fin_cases c <;> cases e <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 13000000 in
/-- Forty pivot patterns. Split off one bit and check 20 other edges in parallel. -/
theorem nine_bound (G : SimpleGraph (Fin 9)) : count G ≤ 54 := by
  refine by_pivots 7 20 1 54 (by decide) ?_ G
  intro p c e w
  fin_cases p <;> fin_cases c <;> cases e <;> fin_cases w <;> decide +kernel

end MdsFinite

theorem OMA.solution : OMA.R_max_minimal_dominating_sets_R1_H2_R1.H1 := by
  intro n h₇ h₉ G
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 by omega) with rfl | rfl | rfl
  · exact (Nat.pow_le_pow_left (MdsFinite.seven_bound G) 6).trans (by decide)
  · exact (Nat.pow_le_pow_left (MdsFinite.eight_bound G) 6).trans (by decide)
  · exact (Nat.pow_le_pow_left (MdsFinite.nine_bound G) 6).trans (by decide)
