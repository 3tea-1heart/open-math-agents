import OMAStatements.S_mo_67334_c2

namespace OMA.P_mo_67334_c2
open OMA.S_mo_67334_c2

abbrev P := Fin 19

/-- The example with six blocks. -/
def W : Finset (Finset P) :=
  {{0,9,10,11,12,13,14}, {0,1,2,3,4,5,15}, {1,2,6,7,8,16,17}, {3,4,5,6,7,8,18},
    {9,10,11,15,16,17,18}, {12,13,14,15,16,17,18}}

/-- Triples without a covered pair after a deletion. -/
def T : List (P × P × P) :=
  [(0, 1, 18), (0, 2, 18), (0, 3, 16), (0, 4, 16), (0, 5, 16), (0, 6, 9), (0, 6, 10), (0, 6, 11),
   (0, 6, 12), (0, 6, 13), (0, 6, 14), (0, 6, 15), (0, 6, 16), (0, 6, 17), (0, 6, 18), (0, 7, 16),
   (0, 7, 18), (0, 8, 16), (0, 8, 18), (1, 6, 9), (1, 9, 18), (1, 10, 18), (1, 11, 18), (1, 12, 18),
   (1, 13, 18), (1, 14, 18), (2, 6, 9), (3, 6, 9), (3, 9, 16), (3, 9, 17), (3, 12, 16), (3, 12, 17),
   (4, 6, 9), (5, 6, 9), (6, 9, 15), (6, 12, 15)]

lemma two_le {J b : Finset P} : 2 ≤ (J ∩ b).card ↔ ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ x ∈ b ∧ y ∈ b := by
  rw [show (2 ≤ (J ∩ b).card) = (1 < (J ∩ b).card) from rfl, Finset.one_lt_card]
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, y, ⟨h3, h4⟩, h⟩
    exact ⟨x, h1, y, h3, h, h2, h4⟩
  · rintro ⟨x, h1, y, h3, h, h2, h4⟩
    exact ⟨x, ⟨h1, h2⟩, y, ⟨h3, h4⟩, h⟩

/-- Bit `19 x + y` tells whether `x` and `y` lie in a common block. -/
def N : ℕ := 4697022451720873531076470008861053488222700476891620984819983165065872027262486894312894847032455959240310335

lemma N_spec : ∀ x y : P, N.testBit (19 * x.val + y.val) = true → ∃ b ∈ W, x ∈ b ∧ y ∈ b := by
  decide +kernel

lemma N_cover : ∀ x y z : P, x ≠ y → x ≠ z → y ≠ z →
    (N.testBit (19 * x.val + y.val) || (N.testBit (19 * x.val + z.val) ||
      N.testBit (19 * y.val + z.val))) = true := by
  decide +kernel

lemma W_cover (x y z : P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ b ∈ W, (x ∈ b ∧ y ∈ b) ∨ (x ∈ b ∧ z ∈ b) ∨ (y ∈ b ∧ z ∈ b) := by
  have h := N_cover x y z hxy hxz hyz
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h
  · obtain ⟨b, hb, h⟩ := N_spec _ _ h
    exact ⟨b, hb, Or.inl h⟩
  · obtain ⟨b, hb, h⟩ := N_spec _ _ h
    exact ⟨b, hb, Or.inr (Or.inl h)⟩
  · obtain ⟨b, hb, h⟩ := N_spec _ _ h
    exact ⟨b, hb, Or.inr (Or.inr h)⟩

lemma pair_of_triple {x y z u v : P} {b : Finset P} (hu : u ∈ ({x, y, z} : Finset P))
    (hv : v ∈ ({x, y, z} : Finset P)) (huv : u ≠ v) (hub : u ∈ b) (hvb : v ∈ b) :
    (x ∈ b ∧ y ∈ b) ∨ (x ∈ b ∧ z ∈ b) ∨ (y ∈ b ∧ z ∈ b) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv
    | simp [hub, hvb]

lemma W_k : ∀ b ∈ W, b.card ≤ 7 := by
  simp only [W, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  decide +kernel

lemma W_wheel : IsWheel 19 7 3 W := by
  refine ⟨W_k, fun J hJ => ?_⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hJ
  obtain ⟨b, hb, h⟩ := W_cover x y z hxy hxz hyz
  refine ⟨b, hb, two_le.2 ?_⟩
  rcases h with h | h | h
  · exact ⟨x, by simp, y, by simp, hxy, h⟩
  · exact ⟨x, by simp, z, by simp, hxz, h⟩
  · exact ⟨y, by simp, z, by simp, hyz, h⟩

/-- No pair of the triple `t` lies in `b`. -/
abbrev Free (t : P × P × P) (b : Finset P) : Prop :=
  ¬ (t.1 ∈ b ∧ t.2.1 ∈ b) ∧ ¬ (t.1 ∈ b ∧ t.2.2 ∈ b) ∧ ¬ (t.2.1 ∈ b ∧ t.2.2 ∈ b)

/-- The blocks of `W`, listed. -/
def blk : Fin 6 → Finset P :=
  ![{0,9,10,11,12,13,14}, {0,1,2,3,4,5,15}, {1,2,6,7,8,16,17}, {3,4,5,6,7,8,18},
    {9,10,11,15,16,17,18}, {12,13,14,15,16,17,18}]

lemma W_blk : ∀ b ∈ W, ∃ i, blk i = b := by
  simp only [W, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩⟩

lemma W_del0 : ∀ i : Fin 6, ∀ p : P, p ∈ blk i →
    ∃ t ∈ T, (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ Free t ((blk i).erase p) ∧
      ∀ j : Fin 6, j = i ∨ Free t (blk j) := by
  decide +kernel

lemma W_del (b : Finset P) (hb : b ∈ W) (p : P) (hp : p ∈ b) :
    ∃ t ∈ T, (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
      ∀ b' ∈ insert (b.erase p) (W.erase b), Free t b' := by
  obtain ⟨i, rfl⟩ := W_blk b hb
  obtain ⟨t, ht, h1, h2, h3⟩ := W_del0 i p hp
  refine ⟨t, ht, h1, fun b' hb' => ?_⟩
  rcases Finset.mem_insert.1 hb' with rfl | hb'
  · exact h2
  · obtain ⟨hne, hb'⟩ := Finset.mem_erase.1 hb'
    obtain ⟨j, rfl⟩ := W_blk b' hb'
    exact (h3 j).resolve_left (fun e => hne (by rw [e]))

lemma W_min : ∀ b ∈ W, ∀ p ∈ b, ¬ IsWheel 19 7 3 (insert (b.erase p) (W.erase b)) := by
  intro b hb p hp hw
  obtain ⟨⟨x, y, z⟩, -, ⟨hxy, hxz, hyz⟩, h⟩ := W_del b hb p hp
  obtain ⟨b', hb', h2⟩ := hw.2 {x, y, z} (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
  obtain ⟨u, hu, v, hv, huv, hub, hvb⟩ := two_le.1 h2
  obtain ⟨f1, f2, f3⟩ := h b' hb'
  rcases pair_of_triple hu hv huv hub hvb with g | g | g
  · exact f1 g
  · exact f2 g
  · exact f3 g

lemma W_cycle0 : ∀ i : Fin 6, ¬ ((0 : P) ∈ blk i ∧ (6 : P) ∈ blk i) ∧
    ¬ ((6 : P) ∈ blk i ∧ (9 : P) ∈ blk i) ∧ ¬ ((9 : P) ∈ blk i ∧ (1 : P) ∈ blk i) ∧
    ¬ ((1 : P) ∈ blk i ∧ (18 : P) ∈ blk i) ∧ ¬ ((18 : P) ∈ blk i ∧ (0 : P) ∈ blk i) := by
  decide +kernel

lemma W_cycle (b : Finset P) (hb : b ∈ W) : ¬ ((0 : P) ∈ b ∧ (6 : P) ∈ b) ∧
    ¬ ((6 : P) ∈ b ∧ (9 : P) ∈ b) ∧ ¬ ((9 : P) ∈ b ∧ (1 : P) ∈ b) ∧
    ¬ ((1 : P) ∈ b ∧ (18 : P) ∈ b) ∧ ¬ ((18 : P) ∈ b ∧ (0 : P) ∈ b) := by
  obtain ⟨i, rfl⟩ := W_blk b hb
  exact W_cycle0 i

lemma W_not : ¬ ClassesCovered 19 3 W := by
  rintro ⟨c, hc⟩
  have key : ∀ x y : P, x ≠ y → (∀ b ∈ W, ¬ (x ∈ b ∧ y ∈ b)) → (c x).val ≠ (c y).val := by
    intro x y hxy h e
    obtain ⟨b, hb, h'⟩ := hc x y hxy (Fin.ext e)
    exact h b hb h'
  have a1 := key 0 6 (by decide) (fun b hb => (W_cycle b hb).1)
  have a2 := key 6 9 (by decide) (fun b hb => (W_cycle b hb).2.1)
  have a3 := key 9 1 (by decide) (fun b hb => (W_cycle b hb).2.2.1)
  have a4 := key 1 18 (by decide) (fun b hb => (W_cycle b hb).2.2.2.1)
  have a5 := key 18 0 (by decide) (fun b hb => (W_cycle b hb).2.2.2.2)
  have b1 := (c 0).isLt
  have b2 := (c 6).isLt
  have b3 := (c 9).isLt
  have b4 := (c 1).isLt
  have b5 := (c 18).isLt
  omega

/-- Double counting of incidences. -/
lemma incid {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → Finset P) (R : Finset P) :
    ∑ x ∈ R, (I.filter (fun i => x ∈ f i)).card = ∑ i ∈ I, (R ∩ f i).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- A point that shares a block with all points of `R` has large degree. -/
lemma deg_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → Finset P)
    (hf : ∀ i ∈ I, (f i).card ≤ 7) (R : Finset P) (y : P) (hy : y ∈ R)
    (h : ∀ z ∈ R, y ≠ z → ∃ i ∈ I, y ∈ f i ∧ z ∈ f i) :
    R.card ≤ 6 * (I.filter (fun i => y ∈ f i)).card + 1 := by
  have h1 : R.erase y ⊆ (I.filter (fun i => y ∈ f i)).biUnion (fun i => (f i).erase y) := by
    intro z hz
    obtain ⟨hzy, hz⟩ := Finset.mem_erase.1 hz
    obtain ⟨i, hi, h1, h2⟩ := h z hz (Ne.symm hzy)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    exact ⟨i, ⟨hi, h1⟩, hzy, h2⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ 6 (by
      intro i hi
      obtain ⟨hi, hy⟩ := Finset.mem_filter.1 hi
      have := hf i hi
      rw [Finset.card_erase_of_mem hy]
      omega))
  rw [Finset.card_erase_of_mem hy] at h2
  omega

lemma types : ∀ S : Finset (Fin 4), 2 ≤ S.card →
    3 ≤ S.card + ((if S = {0,1} then 1 else 0) + (if S = {2,3} then 1 else 0)
      + (if S = {0,2} then 1 else 0) + (if S = {1,3} then 1 else 0)
      + (if S = {0,3} then 1 else 0) + (if S = {1,2} then 1 else 0)) := by
  decide

/-- Twelve points cannot be pairwise covered by four blocks of size at most seven. -/
lemma no_four (C : Fin 4 → Finset P) (hC : ∀ i, (C i).card ≤ 7) (R : Finset P) (hR : R.card = 12)
    (h : ∀ y ∈ R, ∀ z ∈ R, y ≠ z → ∃ i, y ∈ C i ∧ z ∈ C i) : False := by
  set S : P → Finset (Fin 4) := fun y => Finset.univ.filter (fun i => y ∈ C i) with hS
  have mS : ∀ y i, i ∈ S y ↔ y ∈ C i := by intro y i; simp [hS]
  have hinc : ∑ y ∈ R, (S y).card = ∑ i, (R ∩ C i).card := incid Finset.univ C R
  have hle : ∑ i, (R ∩ C i).card ≤ 28 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ 7 fun i _ =>
      (Finset.card_le_card Finset.inter_subset_right).trans (hC i)).trans ?_
    simp
  have hdeg : ∀ y ∈ R, 2 ≤ (S y).card := by
    intro y hy
    have : R.card ≤ 6 * (S y).card + 1 := deg_bound Finset.univ C (fun i _ => hC i) R y hy
      (fun z hz hyz => by
        obtain ⟨i, hi⟩ := h y hy z hz hyz
        exact ⟨i, Finset.mem_univ _, hi⟩)
    omega
  -- each type occurs at most twice
  have hn : ∀ i j : Fin 4, i ≠ j → (R.filter (fun y => S y = {i, j})).card ≤ 2 := by
    intro i j hij
    rcases (R.filter (fun y => S y = {i, j})).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · simp [h0]
    obtain ⟨hyR, hyS⟩ := Finset.mem_filter.1 hy
    have hsub : R ⊆ C i ∪ C j := by
      intro z hz
      rw [Finset.mem_union]
      by_cases hyz : y = z
      · subst hyz
        left
        rw [← mS, hyS]; simp
      · obtain ⟨l, h1, h2⟩ := h y hyR z hz hyz
        rw [← mS, hyS] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact Or.inl h2
        · exact Or.inr h2
    have h1 : R.filter (fun y => S y = {i, j}) ⊆ C i ∩ C j := by
      intro z hz
      obtain ⟨-, hz⟩ := Finset.mem_filter.1 hz
      rw [Finset.mem_inter, ← mS, ← mS, hz]
      simp
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.card_union_add_card_inter (C i) (C j)
    have := hC i
    have := hC j
    omega
  -- complementary types exclude each other
  have hx : ∀ A A' : Finset (Fin 4), Disjoint A A' → A ≠ A' →
      (R.filter (fun y => S y = A)).card = 0 ∨ (R.filter (fun y => S y = A')).card = 0 := by
    intro A A' hd hne
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcon.1)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcon.2)
    obtain ⟨hyR, hyS⟩ := Finset.mem_filter.1 hy
    obtain ⟨hzR, hzS⟩ := Finset.mem_filter.1 hz
    have hyz : y ≠ z := by
      rintro rfl
      exact hne (hyS.symm.trans hzS)
    obtain ⟨l, h1, h2⟩ := h y hyR z hzR hyz
    rw [← mS, hyS] at h1
    rw [← mS, hzS] at h2
    exact Finset.disjoint_left.1 hd h1 h2
  have hsum := Finset.sum_le_sum fun y hy => types (S y) (hdeg y hy)
  simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, hR, smul_eq_mul]
    at hsum
  have n1 := hn 0 1 (by decide)
  have n2 := hn 2 3 (by decide)
  have n3 := hn 0 2 (by decide)
  have n4 := hn 1 3 (by decide)
  have n5 := hn 0 3 (by decide)
  have n6 := hn 1 2 (by decide)
  have x1 := hx {0,1} {2,3} (by decide) (by decide)
  have x2 := hx {0,2} {1,3} (by decide) (by decide)
  have x3 := hx {0,3} {1,2} (by decide) (by decide)
  omega

/-- A family of at most `n` sets, listed by `Fin n` with empty sets as padding. -/
lemma listing (F : Finset (Finset P)) (n : ℕ) (hF : F.card ≤ n) :
    ∃ f : Fin n → Finset P, (∀ b ∈ F, ∃ i, f i = b) ∧ ∀ i, f i ∈ F ∨ f i = ∅ := by
  refine ⟨fun i => if h : i.val < F.card then (F.equivFin.symm ⟨i, h⟩).val else ∅, ?_, ?_⟩
  · intro b hb
    refine ⟨⟨(F.equivFin ⟨b, hb⟩).val, (F.equivFin ⟨b, hb⟩).isLt.trans_le hF⟩, ?_⟩
    simp
  · intro i
    by_cases h : i.val < F.card
    · left; simp [h]
    · right; simp [h]

lemma lower (B : Finset (Finset P)) (hB : IsWheel 19 7 3 B) : 6 ≤ B.card := by
  by_contra hlt
  have h5 : B.card ≤ 5 := by omega
  obtain ⟨hk, hJ⟩ := hB
  have hinc := incid B (fun b => b) Finset.univ
  have htot : ∑ b ∈ B, (Finset.univ ∩ b).card ≤ 35 := by
    refine (Finset.sum_le_card_nsmul B _ 7 fun b hb => by simpa using hk b hb).trans ?_
    simp only [smul_eq_mul]
    omega
  -- a point of degree at most one
  obtain ⟨x, hx⟩ : ∃ x : P, (B.filter (fun b => x ∈ b)).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_nsmul_le_sum Finset.univ
      (fun x : P => (B.filter (fun b => x ∈ b)).card) 2 (fun x _ => hcon x)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hpair : ∀ y z : P, x ≠ y → x ≠ z → y ≠ z → (∀ b ∈ B, x ∈ b → y ∉ b) →
      (∀ b ∈ B, x ∈ b → z ∉ b) → ∃ b ∈ B, y ∈ b ∧ z ∈ b := by
    intro y z hxy hxz hyz hy hz
    obtain ⟨b, hb, h2⟩ := hJ {x, y, z} (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
    obtain ⟨u, hu, v, hv, huv, hub, hvb⟩ := two_le.1 h2
    rcases pair_of_triple hu hv huv hub hvb with g | g | g
    · exact absurd g.2 (hy b hb g.1)
    · exact absurd g.2 (hz b hb g.1)
    · exact ⟨b, hb, g⟩
  rcases Nat.lt_or_ge (B.filter (fun b => x ∈ b)).card 1 with h0 | h1
  · -- degree zero
    have hno : ∀ b ∈ B, x ∉ b := by
      intro b hb hxb
      have : 0 < (B.filter (fun b => x ∈ b)).card :=
        Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hxb⟩⟩
      omega
    have hd : ∀ y ∈ Finset.univ.erase x, 3 ≤ (B.filter (fun b => y ∈ b)).card := by
      intro y hy
      have := deg_bound B (fun b => b) hk (Finset.univ.erase x) y hy (by
        intro z hz hyz
        exact hpair y z (Finset.ne_of_mem_erase hy).symm (Finset.ne_of_mem_erase hz).symm hyz
          (fun b hb h => absurd h (hno b hb)) (fun b hb h => absurd h (hno b hb)))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    have h2 := Finset.card_nsmul_le_sum _ _ 3 hd
    have h3 := Finset.sum_le_sum_of_subset (f := fun y : P => (B.filter (fun b => y ∈ b)).card)
      (Finset.erase_subset x Finset.univ)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at h2
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  · -- degree one
    obtain ⟨b0, hb0⟩ := Finset.card_eq_one.1 (le_antisymm hx h1)
    have hmem : ∀ b, (b ∈ B ∧ x ∈ b) ↔ b = b0 := by
      intro b
      simpa using Finset.ext_iff.1 hb0 b
    obtain ⟨hb0B, hxb0⟩ := (hmem b0).2 rfl
    have hc : 12 ≤ (Finset.univ \ b0).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b0)
      have h2 := hk b0 hb0B
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨R, hRs, hR⟩ := Finset.exists_subset_card_eq hc
    have hRn : ∀ y ∈ R, y ∉ b0 := fun y hy => (Finset.mem_sdiff.1 (hRs hy)).2
    obtain ⟨C, hC1, hC2⟩ := listing (B.erase b0) 4 (by
      rw [Finset.card_erase_of_mem hb0B]; omega)
    refine no_four C ?_ R hR ?_
    · intro i
      rcases hC2 i with h | h
      · exact hk _ (Finset.mem_of_mem_erase h)
      · simp [h]
    · intro y hy z hz hyz
      have hyx : x ≠ y := by rintro rfl; exact hRn _ hy hxb0
      have hzx : x ≠ z := by rintro rfl; exact hRn _ hz hxb0
      obtain ⟨b, hb, hyb, hzb⟩ := hpair y z hyx hzx hyz
        (fun b hb h => by rw [(hmem b).1 ⟨hb, h⟩]; exact hRn y hy)
        (fun b hb h => by rw [(hmem b).1 ⟨hb, h⟩]; exact hRn z hz)
      have hne : b ≠ b0 := by rintro rfl; exact hRn y hy hyb
      obtain ⟨i, rfl⟩ := hC1 b (Finset.mem_erase.2 ⟨hne, hb⟩)
      exact ⟨i, hyb, hzb⟩

end OMA.P_mo_67334_c2

open OMA.P_mo_67334_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_67334_c2.main := by
  refine ⟨W, ⟨W_wheel, fun B' hB' => ?_, W_min⟩, W_not⟩
  have h : W.card = 6 := by decide +kernel
  rw [h]
  exact lower B' hB'
