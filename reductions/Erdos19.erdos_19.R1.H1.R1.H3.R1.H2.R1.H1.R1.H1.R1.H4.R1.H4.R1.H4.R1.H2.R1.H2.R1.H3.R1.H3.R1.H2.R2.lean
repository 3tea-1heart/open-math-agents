import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# One four-point block and eleven three-point blocks: normal form and labelings

Code a block by its mask `∑ 2^i`. The points are numbered so that the four-point block is
`{9,10,11,12}` (mask `7680`) and the decreasing list `l` of the other masks is largest among all
numberings which keep this block. It is enough to find a labeling `q` of the points by `Fin 13` and
colors `c` of the blocks such that intersecting blocks have different colors and such that at every
point of a block of color `c` the pair with `q i + q j = c` lies in a block (or is one point): then
each remaining pair `{i,j}` gets the color `q i + q j`, and this colors everything with 13 colors.
The cases cut the possible first five blocks of `l` into intervals of the lexicographic order.
-/

namespace E19TwelveBlocks

open Finset

theorem exists_desc (F : Finset ℕ) :
    ∃ l : List ℕ, l.Pairwise (· > ·) ∧ ∀ m, m ∈ l ↔ m ∈ F := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨[], List.Pairwise.nil, by simp⟩
  | insert a F ha ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨a :: l, List.Pairwise.cons (fun b hb => ha b ((h2 b).mp hb)) h1, fun m => ?_⟩
    rw [List.mem_cons, Finset.mem_insert, h2]

/-- Every set of points has a mask. -/
theorem exists_code : ∃ code : Finset (Fin 13) → ℕ,
    (∀ s (i : Fin 13), (code s).testBit i = decide (i ∈ s)) ∧ (∀ s, code s < 2^13) ∧
    ∀ s, code s = Nat.ofBits fun i : Fin 13 => decide (i ∈ s) :=
  ⟨fun s => Nat.ofBits fun i : Fin 13 => decide (i ∈ s),
    fun s i => Nat.testBit_ofBits_lt _ _ i.isLt, fun _ => Nat.ofBits_lt_two_pow _, fun _ => rfl⟩

/-- Order the blocks by their masks, for a labeling of the points which makes the list largest. -/
theorem exists_list (code : Finset (Fin 13) → ℕ)
    (hbit : ∀ s (i : Fin 13), (code s).testBit i = decide (i ∈ s)) (hlt : ∀ s, code s < 2^13)
    (hdef : ∀ s, code s = Nat.ofBits fun i : Fin 13 => decide (i ∈ s))
    (t : ℕ) (T : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (hb : b.card = 4) (hbT : b ∉ T) (hT : T.card = t) (h3 : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ insert b T, ∀ c ∈ insert b T, a ≠ c → (a ∩ c).card ≤ 1)
    (hdeg : ∀ v, ((insert b T).filter fun a => v ∈ a).card ≤ 4) :
    ∃ (e : Equiv.Perm (Fin 13)) (l : List ℕ),
      (l.length = t ∧ l.Pairwise (· > ·) ∧
      (∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3) ∧
      ((7680 :: l).Pairwise fun a b =>
        (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1) ∧
      (∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4) ∧
      ∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
        (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤
          (l.map (2 ^ ·)).sum) ∧
      ∀ m, m ∈ 7680 :: l ↔ ∃ a ∈ insert b T, code (a.map e.toEmbedding) = m := by
  have hinj0 : ∀ s t, code s = code t → s = t := by
    intro s t h
    ext i
    have := hbit s i
    rw [h, hbit t i, decide_eq_decide] at this
    exact this.symm
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin 13), Q = {9,10,11,12} := ⟨_, rfl⟩
  have hQbit : ∀ i : Fin 13, (7680).testBit i = decide (i ∈ Q) := by rw [hQ]; decide
  have hcQ : code Q = 7680 := by rw [hdef, hQ]; decide
  obtain ⟨e0, he0⟩ : ∃ e : Equiv.Perm (Fin 13), b.map e.toEmbedding = Q := by
    have hQ4 : Q.card = 4 := by rw [hQ]; rfl
    let f : {x // x ∈ b} ≃ {x // x ∈ Q} := Finset.equivOfCardEq (by rw [hb, hQ4])
    refine ⟨f.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact f.extendSubtype_mem x hx
    · rw [Finset.card_map, hb, hQ4]
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun e : Equiv.Perm (Fin 13) => b.map e.toEmbedding = Q)
    (fun e : Equiv.Perm (Fin 13) => ∑ a ∈ T, 2^(code (a.map e.toEmbedding))) ⟨e0, by simp [he0]⟩
  have he : b.map e.toEmbedding = Q := (Finset.mem_filter.mp he).2
  have hinj : Function.Injective fun a : Finset (Fin 13) => code (a.map e.toEmbedding) :=
    fun a c h => Finset.map_injective _ (hinj0 _ _ h)
  have hmem2 : ∀ (a : Finset (Fin 13)) (x : Fin 13), (code (a.map e.toEmbedding)).testBit x = true ↔ e.symm x ∈ a := by
    intro a x
    rw [hbit, decide_eq_true_eq, Finset.mem_map_equiv]
  obtain ⟨l, hl, hmem⟩ := exists_desc (T.image fun a : Finset (Fin 13) => code (a.map e.toEmbedding))
  have hnd : l.Nodup := hl.imp fun h => ne_of_gt h
  have hfin : l.toFinset = T.image fun a : Finset (Fin 13) => code (a.map e.toEmbedding) := by
    ext m; rw [List.mem_toFinset, hmem]
  have hsum : ∀ f : ℕ → ℕ, (l.map f).sum = ∑ a ∈ T, f (code (a.map e.toEmbedding)) := by
    intro f
    rw [← List.sum_toFinset f hnd, hfin, Finset.sum_image fun a _ c _ h => hinj h]
  have hall : ∀ m, m ∈ 7680 :: l ↔ ∃ a ∈ insert b T, code (a.map e.toEmbedding) = m := by
    intro m
    rw [List.mem_cons, hmem, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ha, h⟩)
      · exact ⟨b, Finset.mem_insert_self _ _, by rw [he, hcQ]⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, h⟩
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl (by rw [he, hcQ])
      · exact Or.inr ⟨a, ha, rfl⟩
  have hquad : 7680 ∉ l := by
    rw [hmem, Finset.mem_image]
    rintro ⟨a, ha, h⟩
    rw [← hcQ, ← he] at h
    exact hbT (hinj h ▸ ha)
  have hnd' : (7680 :: l).Nodup := List.nodup_cons.mpr ⟨hquad, hnd⟩
  refine ⟨e, l, ⟨?_, hl, ?_, ?_, ?_, ?_⟩, hall⟩
  · rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_image_of_injective _ hinj, hT]
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ((hmem m).mp hm)
    refine ⟨hlt _, ?_⟩
    rw [← h3 a ha, ← Finset.card_map (s := a) e.toEmbedding]
    congr 1
    ext x
    rw [Finset.mem_filter, hbit, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  · refine List.Pairwise.imp_of_mem (fun {m n} hm hn hne => ?_) hnd'
    obtain ⟨a, ha, rfl⟩ := (hall m).mp hm
    obtain ⟨c, hc, rfl⟩ := (hall n).mp hn
    refine le_trans (le_of_eq ?_) (hlin a ha c hc (by rintro rfl; exact hne rfl))
    rw [← Finset.card_map (s := a ∩ c) e.toEmbedding, Finset.map_inter]
    congr 1
    ext x
    rw [Finset.mem_filter, hbit, hbit, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  · intro i
    rw [← List.toFinset_card_of_nodup (hnd'.filter _)]
    refine le_trans ?_ (hdeg (e.symm i))
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro m hm
    rw [List.mem_toFinset, List.mem_filter, hall] at hm
    obtain ⟨⟨a, ha, rfl⟩, h⟩ := hm
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, (hmem2 a i).mp h⟩, rfl⟩
  · intro σ hσ
    have hcomp : ∀ a : Finset (Fin 13), (Nat.ofBits fun i : Fin 13 =>
        (code (a.map e.toEmbedding)).testBit (σ i)) =
          code (a.map (e.trans σ.symm).toEmbedding) := by
      intro a
      rw [hdef (a.map (e.trans σ.symm).toEmbedding)]
      congr 1
      funext i
      rw [hbit, decide_eq_decide, Finset.mem_map_equiv, Finset.mem_map_equiv]
      rfl
    rw [hsum, hsum]
    simp only [hcomp]
    refine hmax (e.trans σ.symm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    ext i
    have h1 := hσ i
    rw [hQbit, hQbit, decide_eq_decide, ← he, Finset.mem_map_equiv, Finset.mem_map_equiv] at h1
    rw [Finset.mem_map_equiv, ← he, Finset.mem_map_equiv, ← h1]
    rfl

open scoped Classical in
/-- Give the pair `{x,y}` the color `q x + q y`. If the big blocks have colors as in `H1`, this colors
the whole hypergraph with 13 colors, so no pair is left over. -/
theorem no_labeling (code : Finset (Fin 13) → ℕ)
    (hbit : ∀ s (i : Fin 13), (code s).testBit i = decide (i ∈ s))
    (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (M : Finset (Finset (Fin 13))) (hML : M ⊆ L)
    (hM : ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
        (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (e : Equiv.Perm (Fin 13)) (G : List ℕ)
    (hG : ∀ m, m ∈ G ↔ ∃ a ∈ L.filter (fun b => 3 ≤ b.card), code (a.map e.toEmbedding) = m)
    (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13)
    (h1 : ∀ m ∈ G, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
      ∃ a ∈ G, a.testBit i = true ∧ a.testBit j = true)
    (h2 : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
      b.testBit i = true → c a ≠ c b) : False := by
  have hinj : ∀ a b : Finset (Fin 13),
      code (a.map e.toEmbedding) = code (b.map e.toEmbedding) → a = b := by
    intro a b h
    apply Finset.map_injective e.toEmbedding
    ext i
    have := hbit (a.map e.toEmbedding) i
    rw [h, hbit, decide_eq_decide] at this
    exact this.symm
  have hmem : ∀ (a : Finset (Fin 13)) (x : Fin 13), (code (a.map e.toEmbedding)).testBit (e x) = true ↔ x ∈ a := by
    intro a x
    rw [hbit, decide_eq_true_eq, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  let N : Fin 13 → Finset (Finset (Fin 13)) := fun k =>
    (M.filter fun d => d.card = 2).filter fun d => ∃ x y, x ≠ y ∧ d = {x,y} ∧ q (e x) + q (e y) = k
  have hR : ∀ k, ∀ d ∈ N k, ∀ x ∈ d, ∃ y, x ≠ y ∧ d = {x,y} ∧ q (e x) + q (e y) = k := by
    intro k d hd x hx
    obtain ⟨a, b, hab, rfl, hc⟩ := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨b, hab, rfl, hc⟩
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨a, hab.symm, Finset.pair_comm _ _, by rw [add_comm]; exact hc⟩
  have hempty : ∀ d ∈ M.filter (fun d => d.card = 2), d ∈ Finset.univ.biUnion N := by
    intro d hd
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hd).2
    exact Finset.mem_biUnion.mpr ⟨q (e x) + q (e y), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hd, x, y, hxy, rfl, rfl⟩⟩
  have hin : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), code (A.1.map e.toEmbedding) ∈ G :=
    fun A => (hG _).mpr ⟨A.1, A.2, rfl⟩
  apply hM
  refine ⟨13, fun A => c (code (A.1.map e.toEmbedding)), N, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hne ⟨x, hx⟩
    exact h2 _ (hin A) _ (hin B) (fun h => hne (Subtype.ext (hinj _ _ h))) (e x)
      ((hmem _ _).mpr (Finset.mem_inter.mp hx).1) ((hmem _ _).mpr (Finset.mem_inter.mp hx).2)
  · intro k d hd d' hd' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl, hy⟩ := hR k d hd x hx
    obtain ⟨z, -, rfl, hz⟩ := hR k d' hd' x hx'
    have : y = z := e.injective (q.injective (add_left_cancel (hy.trans hz.symm)))
    exact hne (by rw [this])
  · intro A d hd
    rw [Finset.disjoint_left]
    intro x hxA hx
    obtain ⟨y, hxy, rfl, hy⟩ := hR _ d hd x hx
    obtain ⟨j, hj, m, hm, b1, b2⟩ := h1 _ (hin A) (e x) ((hmem _ _).mpr hxA)
    have hjy : j = e y := q.injective (add_left_cancel (hj.trans hy.symm))
    rw [hjy] at b2
    obtain ⟨B, hB, rfl⟩ := (hG m).mp hm
    have hB := Finset.mem_filter.mp hB
    have hdM := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    have hle := hlin B hB.1 {x,y} (hML hdM.1) (by
      rintro rfl; have := hB.2; rw [hdM.2] at this; omega)
    have hsub : ({x,y} : Finset (Fin 13)) ⊆ B ∩ {x,y} := Finset.subset_inter
      (Finset.insert_subset ((hmem _ _).mp b1) (Finset.singleton_subset_iff.mpr ((hmem _ _).mp b2)))
        (Finset.Subset.refl _)
    have := Finset.card_le_card hsub
    rw [hdM.2] at this
    omega
  · intro v
    rw [Finset.sdiff_eq_empty_iff_subset.mpr, Finset.card_empty]
    intro d hd
    have hd := Finset.mem_filter.mp hd
    exact hempty d (Finset.mem_filter.mpr ⟨hd.1, hd.2.1⟩)
  · intro B _ ⟨x, hx⟩
    refine ⟨x, hx, ?_⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hempty, Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le 1

end E19TwelveBlocks

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2

/-- The lists which begin at `[4480,4192,4120,2368,292]` or higher. -/
def H1 : Prop := ∀ l : List ℕ,
  l.length = 11 → l.Pairwise (· > ·) →
  (∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3) →
  ((7680 :: l).Pairwise fun a b =>
    (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1) →
  (∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4) →
  (∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
    (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤ (l.map (2 ^ ·)).sum) →
  [4480,4192,4120,2368,292] ≤ l.take 5 →
  ∃ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13),
    (∀ m ∈ 7680 :: l, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
      ∃ a ∈ 7680 :: l, a.testBit i = true ∧ a.testBit j = true) ∧
    ∀ a ∈ 7680 :: l, ∀ b ∈ 7680 :: l, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
      b.testBit i = true → c a ≠ c b

/-- The lists between `[4480,4192,4120,2368,292]` and `[4480,4192,2368,2072,1284]`. -/
def H2 : Prop := ∀ l : List ℕ,
  l.length = 11 → l.Pairwise (· > ·) →
  (∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3) →
  ((7680 :: l).Pairwise fun a b =>
    (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1) →
  (∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4) →
  (∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
    (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤ (l.map (2 ^ ·)).sum) →
  (¬ [4480,4192,4120,2368,292] ≤ l.take 5) → [4480,4192,2368,2072,1284] ≤ l.take 5 →
  ∃ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13),
    (∀ m ∈ 7680 :: l, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
      ∃ a ∈ 7680 :: l, a.testBit i = true ∧ a.testBit j = true) ∧
    ∀ a ∈ 7680 :: l, ∀ b ∈ 7680 :: l, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
      b.testBit i = true → c a ≠ c b

/-- The lists between `[4480,4192,2368,2072,1284]` and `[4480,4192,2320,2060,1160]`. -/
def H3 : Prop := ∀ l : List ℕ,
  l.length = 11 → l.Pairwise (· > ·) →
  (∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3) →
  ((7680 :: l).Pairwise fun a b =>
    (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1) →
  (∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4) →
  (∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
    (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤ (l.map (2 ^ ·)).sum) →
  (¬ [4480,4192,2368,2072,1284] ≤ l.take 5) → [4480,4192,2320,2060,1160] ≤ l.take 5 →
  ∃ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13),
    (∀ m ∈ 7680 :: l, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
      ∃ a ∈ 7680 :: l, a.testBit i = true ∧ a.testBit j = true) ∧
    ∀ a ∈ 7680 :: l, ∀ b ∈ 7680 :: l, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
      b.testBit i = true → c a ≠ c b

/-- The lists below `[4480,4192,2320,2060,1160]`. -/
def H4 : Prop := ∀ l : List ℕ,
  l.length = 11 → l.Pairwise (· > ·) →
  (∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3) →
  ((7680 :: l).Pairwise fun a b =>
    (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1) →
  (∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4) →
  (∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
    (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤ (l.map (2 ^ ·)).sum) →
  (¬ [4480,4192,2320,2060,1160] ≤ l.take 5) →
  ∃ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13),
    (∀ m ∈ 7680 :: l, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
      ∃ a ∈ 7680 :: l, a.testBit i = true ∧ a.testBit j = true) ∧
    ∀ a ∈ 7680 :: l, ∀ b ∈ 7680 :: l, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
      b.testBit i = true → c a ≠ c b

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 L L3 _ hlin _ hMcore hcard _ _ _ b hbL hb4 hb3 _ hd4 _
  obtain ⟨code, hbit, hlt, hdef⟩ := E19TwelveBlocks.exists_code
  obtain ⟨M, hML, -, -, hM⟩ := hMcore
  have hbL3 : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  have hins : insert b (L3.erase b) = L3 := Finset.insert_erase hbL3
  have hsub : ∀ a ∈ L3, a ∈ L ∧ 3 ≤ a.card := fun a ha => Finset.mem_filter.mp ha
  obtain ⟨e, l, ⟨s1, s2, s3, s4, s5, s6⟩, hl⟩ := E19TwelveBlocks.exists_list code hbit hlt hdef 11 (L3.erase b) b
    hb4 (Finset.notMem_erase _ _) (by rw [Finset.card_erase_of_mem hbL3, hcard])
    (fun a ha => by
      obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
      have := hsub a ha; have := hb3 a this.1 hne; omega)
    (by rw [hins]; exact fun a ha c hc => hlin a (hsub a ha).1 c (hsub c hc).1)
    (by rw [hins]; intro v; convert hd4 v)
  rw [hins] at hl
  have key : ∀ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13), _ → _ → False :=
    E19TwelveBlocks.no_labeling code hbit L hlin M hML hM e (7680 :: l) hl
  by_cases g1 : [4480,4192,4120,2368,292] ≤ l.take 5
  · obtain ⟨q, c, k1, k2⟩ := h1 l s1 s2 s3 s4 s5 s6 g1
    exact key q c k1 k2
  by_cases g2 : [4480,4192,2368,2072,1284] ≤ l.take 5
  · obtain ⟨q, c, k1, k2⟩ := h2 l s1 s2 s3 s4 s5 s6 g1 g2
    exact key q c k1 k2
  by_cases g3 : [4480,4192,2320,2060,1160] ≤ l.take 5
  · obtain ⟨q, c, k1, k2⟩ := h3 l s1 s2 s3 s4 s5 s6 g2 g3
    exact key q c k1 k2
  obtain ⟨q, c, k1, k2⟩ := h4 l s1 s2 s3 s4 s5 s6 g3
  exact key q c k1 k2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
