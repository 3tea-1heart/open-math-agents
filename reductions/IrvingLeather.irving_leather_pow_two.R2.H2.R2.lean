import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2
-- Credit: @kumagi

/-!
# Double path decompositions and antichain packing

Use sets of matchings as vertices, ordered by inclusion. Each supported
pair labels a directed edge from a strict rank prefix to a weak prefix.
Both endpoints agree on the row and the reversed column. In particular
each row and each column is a path between the same two terminals.

One bit per interior vertex separates the matchings. Only the minimal
true bits need to be retained. Each such vertex uses at least two rows,
and incomparable vertices use disjoint rows. This gives both an antichain
code and a relaxation by disjoint pairs for every choice of representatives.
The remaining estimate H1 is purely about antichains, with no preferences.

For example, take four rows and three successive layers of swaps
(01,23), (02,13), (01,23), starting from the identity. The two vertices
of each layer precede both vertices of the next. The six labels alone
allow 12 packings. Pivoting on the chain 01,02,01 leaves four packings
avoiding the chain and two at each pivot, giving the sharp bound 10.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R2
open StableMarriage IrvingLeather Finset
open scoped Classical
variable {n : ℕ}

/-- A bound on antichains of a poset carrying two path decompositions.
The last premise discards systems eliminated by any one of the pair packings.
E marks active edges, L and R are their endpoints, b and t are the terminals. -/
def H1 : Prop := ∀ (k : ℕ) (α : Type) [PartialOrder α] (b t : α)
    (E : Fin (2^k) → Fin (2^k) → Prop) (L R : Fin (2^k) → Fin (2^k) → α)
    (V : Finset α),
    (∀ i j, i ≤ j → E i j) →
    (∀ i j, E i j → L i j < R i j) →
    (∀ i j, E i j →
      (L i j = b ∨ ∃ u, E i u ∧ R i u = L i j) ∧
      (R i j = t ∨ ∃ u, E i u ∧ L i u = R i j) ∧
      ∀ u, E i u → j ≠ u → R i j ≤ L i u ∨ R i u ≤ L i j) →
    (∀ i j, E i j →
      (L i j = b ∨ ∃ u, E u j ∧ R u j = L i j) ∧
      (R i j = t ∨ ∃ u, E u j ∧ L u j = R i j) ∧
      ∀ u, E u j → i ≠ u → R i j ≤ L u j ∨ R u j ≤ L i j) →
    (∀ v, v ∈ V ↔ v ≠ b ∧ ∃ i j, E i j ∧ L i j = v) →
    (∀ A : Finset α, A ⊆ V → IsAntichain (· ≤ ·) (A : Set α) → 2*A.card ≤ 2^k) →
    (∀ M : α → Finset (Fin (2^k)), (∀ v ∈ V, (M v).card = 2 ∧
        ∀ i ∈ M v, ∃ j, E i j ∧ L i j = v) →
      ∀ C : Finset α, IsChain (· ≤ ·) (C : Set α) →
      irvingLeatherCount k <
        ((V \ C).powerset.filter fun A : Finset α => (A : Set α).PairwiseDisjoint M).card +
        ∑ v ∈ C, (((V \ C).filter fun w => ¬ v ≤ w ∧ ¬ w ≤ v).powerset.filter
          fun A : Finset α => (A : Set α).PairwiseDisjoint M).card) →
    (V.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)).card ≤ irvingLeatherCount k

/-- A family of monotone tests that separates points codes them by antichains. -/
def H2 : Prop := ∀ (α β : Type) [PartialOrder α] (V : Finset α) (s : Finset β)
    (P : α → β → Prop), (∀ v w, v ≤ w → ∀ a, P v a → P w a) →
    (∀ a ∈ s, ∀ b ∈ s, (∀ v ∈ V, P v a ↔ P v b) → a = b) →
    s.card ≤ (V.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)).card

theorem H2_holds : H2 := by
  intro α β inst V s P mono sep
  let U (a : β) := V.filter fun v => P v a
  let f (a : β) := (U a).filter fun v => Minimal (fun w => w ∈ U a) v
  have decode (a : β) (v) (hv : v ∈ V) : P v a ↔ ∃ w ∈ f a, w ≤ v := by
    constructor
    · intro h
      obtain ⟨w,le,hw⟩ := (U a).exists_le_minimal (a := v) (mem_filter.mpr ⟨hv,h⟩)
      exact ⟨w,mem_filter.mpr ⟨hw.1,hw⟩,le⟩
    · rintro ⟨w,hw,le⟩
      exact mono w v le a (mem_filter.mp (mem_filter.mp hw).1).2
  apply card_le_card_of_injOn f
  · intro a _
    refine mem_filter.mpr ⟨mem_powerset.mpr fun v hv =>
      (mem_filter.mp (mem_filter.mp hv).1).1, ?_⟩
    intro u hu v hv ne le
    exact ne (le_antisymm le ((mem_filter.mp hv).2.2 (mem_filter.mp hu).1 le))
  · intro a ha b hb eq
    apply sep a ha b hb
    intro v hv
    rw [decode a v hv,decode b v hv,eq]

lemma narrow {β : Type} {s : Finset β} {P Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a → Q a) : s.filter P ≤ s.filter Q := by
  intro a ha
  exact mem_filter.mpr ((mem_filter.mp ha).imp_right (h a))

/-- Consecutive bins in one ordered partition of a finite sample. -/
lemma bins {β : Type} (s : Finset β) (f : β → Fin n) (r : Equiv.Perm (Fin n))
    (E : Fin n → Prop) (L R : Fin n → Finset β)
    (supp : ∀ j, E j ↔ ∃ a ∈ s, f a = j)
    (lo : ∀ j, E j → L j = s.filter fun a => r (f a) < r j)
    (hi : ∀ j, E j → R j = s.filter fun a => r (f a) ≤ r j)
    (j) (hj : E j) :
    L j < R j ∧
    ((L j = ∅ ∨ ∃ u, E u ∧ R u = L j) ∧
     (R j = s ∨ ∃ u, E u ∧ L u = R j) ∧
      ∀ u, E u → j ≠ u → R j ≤ L u ∨ R u ≤ L j) := by
  rw [lo j hj,hi j hj]
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,ha,eq⟩ := (supp j).mp hj
    refine lt_of_le_not_ge (narrow (fun _ h => le_of_lt h)) ?_
    intro h
    have hh := h (show a ∈ s.filter (fun b => r (f b) ≤ r j) from
      mem_filter.mpr ⟨ha, by rw [eq]⟩)
    exact (lt_irrefl (r j)) (by simpa only [eq] using (mem_filter.mp hh).2)
  · by_cases h : (s.filter fun a => r (f a) < r j).Nonempty
    · obtain ⟨a,ha,hm⟩ := exists_max_image _ (fun a => r (f a)) h
      have he := (supp (f a)).mpr ⟨a,(mem_filter.mp ha).1,rfl⟩
      right
      refine ⟨f a,he,?_⟩
      rw [hi _ he]
      ext b
      simp only [mem_filter]
      exact and_congr_right fun hb => ⟨fun hle => hle.trans_lt (mem_filter.mp ha).2,
        fun hl => hm b (mem_filter.mpr ⟨hb,hl⟩)⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
  · by_cases h : (s.filter fun a => r j < r (f a)).Nonempty
    · obtain ⟨a,ha,hm⟩ := exists_min_image _ (fun a => r (f a)) h
      have he := (supp (f a)).mpr ⟨a,(mem_filter.mp ha).1,rfl⟩
      right
      refine ⟨f a,he,?_⟩
      rw [lo _ he]
      ext b
      simp only [mem_filter]
      exact and_congr_right fun hb => ⟨fun hl => le_of_not_gt fun gt =>
        hl.not_ge (hm b (mem_filter.mpr ⟨hb,gt⟩)),
        fun le => le.trans_lt (mem_filter.mp ha).2⟩
    · left
      exact filter_true_of_mem fun a ha => le_of_not_gt fun gt =>
        h ⟨a,mem_filter.mpr ⟨ha,gt⟩⟩
  · intro u hu ne
    rw [lo u hu,hi u hu]
    rcases lt_or_gt_of_ne (r.injective.ne ne) with h | h
    · exact Or.inl (narrow fun _ hle => hle.trans_lt h)
    · exact Or.inr (narrow fun _ hle => hle.trans_lt h)

/-- An interior vertex has two distinct outgoing rows. Take the column
predecessor of one outgoing edge and continue along its row. -/
lemma two_rows {α : Type} [PartialOrder α] (b t : α)
    (E : Fin n → Fin n → Prop) (L R : Fin n → Fin n → α)
    (rise : ∀ i j, E i j → L i j < R i j)
    (next : ∀ i j, E i j → R i j = t ∨ ∃ u, E i u ∧ L i u = R i j)
    (prev : ∀ i j, E i j → L i j = b ∨ ∃ u, E u j ∧ R u j = L i j)
    {v : α} (hb : v ≠ b) (ht : v ≠ t) (hv : ∃ i j, E i j ∧ L i j = v) :
    ∃ M : Finset (Fin n), M.card = 2 ∧ ∀ i ∈ M, ∃ j, E i j ∧ L i j = v := by
  obtain ⟨i,j,hij,rfl⟩ := hv
  obtain ⟨u,hu,eq⟩ := (prev i j hij).resolve_left hb
  have ne : i ≠ u := by
    rintro rfl
    exact (rise i j hij).ne eq.symm
  obtain ⟨w,hw,he⟩ := (next u j hu).resolve_left (fun h => ht (eq.symm.trans h))
  refine ⟨{i,u},card_pair ne,?_⟩
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨j,hij,rfl⟩
  · exact ⟨w,hw,he.trans eq⟩

/-- All choices of incident rows, even the full sets of incident rows,
give simultaneous packing constraints. -/
lemma pack {α : Type} [PartialOrder α] (V : Finset α)
    (E : Fin n → Fin n → Prop) (L R : Fin n → Fin n → α)
    (rise : ∀ i j, E i j → L i j < R i j)
    (ord : ∀ i j, E i j → ∀ u, E i u → j ≠ u → R i j ≤ L i u ∨ R i u ≤ L i j)
    (M : α → Finset (Fin n)) (inc : ∀ v ∈ V, ∀ i ∈ M v, ∃ j, E i j ∧ L i j = v)
    {A : Finset α} (sub : A ⊆ V) (anti : IsAntichain (· ≤ ·) (A : Set α)) :
    (A : Set α).PairwiseDisjoint M := by
  intro v hv w hw ne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,ea⟩ := inc v (sub hv) i hi
  obtain ⟨c,hc,ec⟩ := inc w (sub hw) i hj
  subst v w
  rcases ord i a ha c hc (fun eq => ne (congrArg (L i) eq)) with h | h
  · exact anti hv hw ne ((rise i a ha).le.trans h)
  · exact anti hw hv ne.symm ((rise i c hc).le.trans h)

lemma width {α : Type} (M : α → Finset (Fin n)) (A : Finset α)
    (size : ∀ v ∈ A, (M v).card = 2) (dis : (A : Set α).PairwiseDisjoint M) :
    2 * A.card ≤ n := by
  have h := card_le_univ (A.biUnion M)
  rw [card_biUnion dis,Fintype.card_fin,sum_congr rfl size,sum_const,smul_eq_mul,mul_comm] at h
  exact h


/-- Branch along any chain. An antichain either avoids it or meets
it once, leaving only vertices incomparable with the chosen pivot. -/
lemma pivot {α : Type} [PartialOrder α] (V C : Finset α)
    (chain : IsChain (· ≤ ·) (C : Set α)) (M : α → Finset (Fin n))
    (packs : ∀ A : Finset α, A ⊆ V → IsAntichain (· ≤ ·) (A : Set α) →
      (A : Set α).PairwiseDisjoint M) :
    (V.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)).card ≤
      ((V \ C).powerset.filter fun A : Finset α => (A : Set α).PairwiseDisjoint M).card +
      ∑ v ∈ C, (((V \ C).filter fun w => ¬ v ≤ w ∧ ¬ w ≤ v).powerset.filter
        fun A : Finset α => (A : Set α).PairwiseDisjoint M).card := by
  let P (U : Finset α) := U.powerset.filter fun A : Finset α => (A : Set α).PairwiseDisjoint M
  let I (v : α) := (V \ C).filter fun w => ¬ v ≤ w ∧ ¬ w ≤ v
  let D (v : α) := (P (I v)).image fun A => insert v A
  have sub : (V.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)) ⊆
      P (V \ C) ∪ C.biUnion D := by
    intro A hA
    obtain ⟨h,anti⟩ := mem_filter.mp hA
    have hV := mem_powerset.mp h
    by_cases hit : ∃ v ∈ C, v ∈ A
    · obtain ⟨v,hv,ha⟩ := hit
      have rest : A.erase v ⊆ I v := by
        intro w hw
        obtain ⟨ne,hw'⟩ := mem_erase.mp hw
        have miss : w ∉ C := by
          intro hc
          exact (chain hv hc ne.symm).elim (anti ha hw' ne.symm) (anti hw' ha ne)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hV hw',miss⟩,anti ha hw' ne.symm,anti hw' ha ne⟩
      have subA := erase_subset v A
      have rem : A.erase v ∈ P (I v) :=
        mem_filter.mpr ⟨mem_powerset.mpr rest,packs _ (subA.trans hV)
          (fun _ hu _ hw ne => anti (subA hu) (subA hw) ne)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_image.mpr
        ⟨A.erase v,rem,insert_erase ha⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr fun w hw =>
        mem_sdiff.mpr ⟨hV hw,fun hc => hit ⟨w,hc,hw⟩⟩,packs A hV anti⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/18320 (via LTS Wiki)
-- Conflict-of-interest comparison from @MrSeizy's parent reduction.
private theorem opposite (p : Profile n) {a b : Matching n}
    (ha : IsStable p a) (hb : IsStable p b) (m : Fin n) :
    p.manRank m (a m) < p.manRank m (b m) ↔
      p.womanRank (b m) m < p.womanRank (b m) (a.symm (b m)) := by
  classical
  let S := Finset.univ.filter (fun i => p.manRank i (a i) < p.manRank i (b i))
  let T := Finset.univ.filter (fun w => p.womanRank w (b.symm w) < p.womanRank w (a.symm w))
  have hST : S.image a ⊆ T := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have h : p.manRank i (a i) < p.manRank i (b i) := (Finset.mem_filter.mp hi).2
    have hn : b i ≠ a i := fun e => (ne_of_lt h) (congrArg (p.manRank i) e.symm)
    have hne : i ≠ b.symm (a i) := by
      intro e
      exact hn (by simpa using congrArg b e)
    have hle := not_lt.mp (fun hl => hb i (a i) ⟨hn, h, hl⟩)
    have hlt := lt_of_le_of_ne hle (fun e => hne ((p.womanRank (a i)).injective e.symm))
    simpa [T] using hlt
  have hTS : T.image b.symm ⊆ S := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    have h : p.womanRank w (b.symm w) < p.womanRank w (a.symm w) := (Finset.mem_filter.mp hw).2
    have hn : a (b.symm w) ≠ w := by
      intro e
      have he : b.symm w = a.symm w := by simpa using congrArg a.symm e
      exact (ne_of_lt h) (congrArg (p.womanRank w) he)
    have hle := not_lt.mp (fun hl => ha (b.symm w) w ⟨hn, hl, h⟩)
    have hlt := lt_of_le_of_ne hle (fun e => hn ((p.manRank (b.symm w)).injective e))
    simpa [S] using hlt
  have hc := Finset.card_le_card hST
  rw [Finset.card_image_of_injective _ a.injective] at hc
  have he : T.image b.symm = S := Finset.eq_of_subset_of_card_le hTS
    ((Finset.card_image_of_injective _ b.symm.injective).symm ▸ hc)
  have hm : m ∈ S ↔ b m ∈ T := by
    rw [← he]
    constructor
    · intro h
      obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp h
      have hw' : w = b m := by simpa using congrArg b hew
      simpa only [hw'] using hw
    · intro h
      exact Finset.mem_image.mpr ⟨b m, h, b.symm_apply_apply _⟩
  simpa [S, T] using hm

/-- No well-founded family of column comparisons can exceed the bound,
assuming the paired path estimate. The weighted tests are unnecessary. -/
lemma compress (bound : H1) (code : H2) (k : ℕ) (s : Finset (Matching (2^k)))
    (p : Profile (2^k)) (stable : ∀ a ∈ s, IsStable p a)
    (cover : ∀ i j, i ≤ j → ∃ a ∈ s, a i = j) :
    s.card ≤ irvingLeatherCount k := by
  let E := fun i j : Fin (2^k) => ∃ a ∈ s, a i = j
  let L := fun i j : Fin (2^k) => s.filter fun a => p.manRank i (a i) < p.manRank i j
  let R := fun i j : Fin (2^k) => s.filter fun a => p.manRank i (a i) ≤ p.manRank i j
  have row (i j) (e : E i j) :=
    bins s (fun a => a i) (p.manRank i) (E i) (L i) (R i)
      (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) j e
  have rise (i j) (e : E i j) : L i j < R i j := (row i j e).1
  let c := fun j => (p.womanRank j).trans Fin.revPerm
  have colL (j i) (e : E i j) :
      L i j = s.filter fun a => c j (a.symm j) < c j i := by
    obtain ⟨b,hb,rfl⟩ := e
    ext a
    simp only [L,mem_filter]
    exact and_congr_right fun ha =>
      (opposite p (stable a ha) (stable b hb) i).trans Fin.rev_lt_rev.symm
  have colR (j i) (e : E i j) :
      R i j = s.filter fun a => c j (a.symm j) ≤ c j i := by
    have h := colL j i e
    ext a
    simp only [R,mem_filter]
    apply and_congr_right
    intro ha
    have eq : p.manRank i (a i) < p.manRank i j ↔ c j (a.symm j) < c j i := by
      have hh := Finset.ext_iff.mp h a
      simpa only [L,mem_filter,ha,true_and] using hh
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq,eq,(p.manRank i).injective.eq_iff,
      (c j).injective.eq_iff,Equiv.symm_apply_eq,eq_comm (a := j)]
  have col (i j) (e : E i j) :=
    bins s (fun a => a.symm j) (c j) (fun u => E u j) (fun u => L u j) (fun u => R u j)
      (by intro u; simp only [E,Equiv.symm_apply_eq,eq_comm (a := j)])
      (colL j) (colR j) i e
  let V := s.powerset.filter fun v => v ≠ ∅ ∧ ∃ i j, E i j ∧ L i j = v
  have vertex (v) : v ∈ V ↔ v ≠ ∅ ∧ ∃ i j, E i j ∧ L i j = v := by
    refine ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
    obtain ⟨i,j,_,rfl⟩ := hv.2
    exact mem_powerset.mpr (filter_subset _ _)
  have sep (a) (ha : a ∈ s) (b) (hb : b ∈ s) (h : ∀ v ∈ V, a ∈ v ↔ b ∈ v) : a = b := by
    apply Equiv.ext
    intro i
    apply (p.manRank i).injective
    rcases lt_trichotomy (p.manRank i (a i)) (p.manRank i (b i)) with lt | eq | gt
    · have mem : a ∈ L i (b i) := mem_filter.mpr ⟨ha,lt⟩
      have hv := (vertex _).mpr ⟨nonempty_iff_ne_empty.mp ⟨a,mem⟩,i,b i,⟨b,hb,rfl⟩,rfl⟩
      exact (lt_irrefl _ (mem_filter.mp ((h _ hv).mp mem)).2).elim
    · exact eq
    · have mem : b ∈ L i (a i) := mem_filter.mpr ⟨hb,gt⟩
      have hv := (vertex _).mpr ⟨nonempty_iff_ne_empty.mp ⟨b,mem⟩,i,a i,⟨a,ha,rfl⟩,rfl⟩
      exact (lt_irrefl _ (mem_filter.mp ((h _ hv).mpr mem)).2).elim
  have size := code _ _ V s (fun v a => a ∈ v) (fun _ _ le _ ha => le ha) sep
  have choosePair (v) (hv : v ∈ V) : ∃ M : Finset (Fin (2^k)),
      M.card = 2 ∧ ∀ i ∈ M, ∃ j, E i j ∧ L i j = v := by
    obtain ⟨ne,edges⟩ := (vertex v).mp hv
    have nt : v ≠ s := by
      obtain ⟨i,j,e,rfl⟩ := edges
      exact (lt_of_lt_of_le (rise i j e) (show R i j ≤ s from filter_subset _ _)).ne
    exact two_rows ∅ s E L R rise (fun i j e => (row i j e).2.2.1)
      (fun i j e => (col i j e).2.1) ne nt edges
  choose! M hM using choosePair
  have packing := pack V E L R rise (fun i j e => (row i j e).2.2.2)
  by_contra! big
  refine big.not_ge (size.trans (bound k _ ∅ s E L R V cover rise (fun i j e => (row i j e).2)
    (fun i j e => (col i j e).2) vertex ?_ ?_))
  · intro A sub anti
    exact width M A (fun v hv => (hM v (sub hv)).1)
      (packing M (fun v hv => (hM v hv).2) sub anti)
  · intro N hN C chain
    exact big.trans_le (size.trans (pivot V C chain N fun _ =>
      packing N (fun v hv => (hN v hv).2)))

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R2.H2 := by
  intro bound code k s r card cover _ _
  by_contra! acyclic
  obtain ⟨p,_,stable⟩ :=
    OMA.R_IrvingLeather_irving_leather_pow_two_R2.realize_acyclic s r acyclic
  have := compress bound code k s p stable cover
  omega

end OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R2
