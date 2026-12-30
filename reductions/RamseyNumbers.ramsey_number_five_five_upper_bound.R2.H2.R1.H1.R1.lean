import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1

-- Reduction RamseyNumbers.ramsey_number_five_five_upper_bound.R2.H2.R1.H1.R1 of step RamseyNumbers.ramsey_number_five_five_upper_bound.R2.H2.R1.H1

-- Credit: @czm111111
-- Source: Angeltveit and McKay, R(5,5) ≤ 46, arXiv:2409.15709, §3 (gluing).
-- We derive constraints on the common link directly, without a graph catalogue.

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

section

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Handshake parity on a subset, avoiding conversion to a graph on a subtype. -/
lemma handshake (S : Finset V) : Even (∑ x ∈ S, (S.filter (G.Adj x)).card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (S.filter (G.Adj a)).card, ?_⟩
    have reverse : ∑ x ∈ S, (if G.Adj x a then 1 else 0) = (S.filter (G.Adj a)).card := by
      rw [Finset.card_filter]
      exact sum_congr rfl fun x _ => by simp [adj_comm]
    have step (x : V) : ((insert a S).filter (G.Adj x)).card =
        (if G.Adj x a then 1 else 0) + (S.filter (G.Adj x)).card := by
      rw [Finset.card_filter, sum_insert ha, Finset.card_filter]
    rw [sum_insert ha, step]
    simp_rw [step]
    rw [sum_add_distrib, reverse, hk]
    rw [if_neg (show ¬ G.Adj a a from fun h => h.ne rfl)]
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cap {n : ℕ} (h : G.CliqueFree n) (U : Finset V) (hU : G.IsClique ↑U) :
    U.card < n := by
  by_contra! hn
  obtain ⟨W, hW, he⟩ := exists_subset_card_eq hn
  exact h W ⟨hU.subset (coe_subset.mpr hW), he⟩

variable {S : Finset V}

omit [DecidableEq V] in
lemma independent_link (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    {x : V} (hx : x ∈ S) : Gᶜ.IsClique ↑(S.filter (G.Adj x)) := by
  intro y hy z hz hyz
  obtain ⟨hy, xy⟩ := mem_filter.mp hy
  obtain ⟨hz, xz⟩ := mem_filter.mp hz
  exact ⟨hyz, ht x hx y hy z hz xy xz⟩

lemma partition (x : V) (hx : x ∈ S) :
    (S.filter (G.Adj x)).card + ((S.erase x).filter (fun a => ¬ G.Adj x a)).card + 1 =
      S.card := by
  have h : (S.erase x).filter (G.Adj x) = S.filter (G.Adj x) := by
    ext a
    simp only [mem_filter, mem_erase]
    exact ⟨fun p => ⟨p.1.2, p.2⟩, fun p => ⟨⟨p.2.ne.symm, p.1⟩, p.2⟩⟩
  rw [← h, card_filter_add_card_filter_not, card_erase_add_one hx]

lemma drop_one {k : ℕ} (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ k + 1)
    (x : V) (hx : x ∈ S) :
    ∀ U ⊆ ((S.erase x).filter (fun a => ¬ G.Adj x a)), Gᶜ.IsClique ↑U → U.card ≤ k := by
  intro U hU h
  have hu (y) (hy : y ∈ U) := mem_filter.mp (hU hy)
  have hxU : x ∉ U := fun hx' => (mem_erase.mp (hu x hx').1).1 rfl
  have h' := hi (insert x U) (insert_subset hx fun y hy => mem_of_mem_erase (hu y hy).1)
    (by rw [coe_insert, isClique_insert]; exact ⟨h, fun y hy hxy => ⟨hxy, (hu y hy).2⟩⟩)
  rw [card_insert_of_notMem hxU] at h'
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma two (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 1) : S.card ≤ 2 := by
  have hc : G.IsClique (S : Set V) := by
    intro x hx y hy hxy
    by_contra e
    have h := hi {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [coe_insert, coe_singleton, isClique_pair]; exact fun h => ⟨h, e⟩)
    simp [hxy] at h
  by_contra! h
  obtain ⟨U, hu, he⟩ := exists_subset_card_eq (show 3 ≤ S.card from h)
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ :=
    is3Clique_iff.mp (show G.IsNClique 3 U from ⟨hc.subset (coe_subset.mpr hu), he⟩)
  exact ht x (hu (by simp)) y (hu (by simp)) z (hu (by simp)) xy xz yz

lemma degree_bounds {k b : ℕ}
    (ih : ∀ U : Finset V,
      (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ W ⊆ U, Gᶜ.IsClique ↑W → W.card ≤ k) → U.card ≤ b)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ k + 1) (x : V) (hx : x ∈ S) :
    (S.filter (G.Adj x)).card ≤ k + 1 ∧ S.card ≤ (S.filter (G.Adj x)).card + b + 1 := by
  let U := (S.erase x).filter (fun a => ¬ G.Adj x a)
  have sub : U ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have hb := ih U (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd))
    (drop_one G hi x hx)
  refine ⟨hi _ (filter_subset _ _) (independent_link G ht hx), ?_⟩
  exact (partition G x hx).symm.le.trans (by gcongr)

lemma five (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 2) : S.card ≤ 5 := by
  by_contra! h
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have := degree_bounds G (k := 1) (b := 2) (fun _ => two G) ht hi x hx
  omega

lemma eight (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 3) : S.card ≤ 8 := by
  by_contra! h
  have hb := degree_bounds G (k := 2) (b := 5) (fun _ => five G) ht hi
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have := hb x hx
  have he : ∑ a ∈ S, (S.filter (G.Adj a)).card = S.card * 3 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact sum_congr rfl fun a ha => by have := hb a ha; omega
  obtain ⟨w, hw⟩ := handshake G S
  omega

lemma shape (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) :
    ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 4 ∧ S.card ≤ (S.filter (G.Adj x)).card + 9 :=
  degree_bounds G (k := 3) (b := 8) (fun _ => eight G) ht hi

omit [DecidableRel G.Adj] in
lemma link_free {v u : V} (hu : G.Adj v u) (hg : G.CliqueFree 5)
    (hv : ∀ x ∈ S, G.Adj v x) (hw : ∀ x ∈ S, G.Adj u x) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
  intro x hx y hy z hz xy xz yz
  have vx := hv x hx
  have vy := hv y hy
  have vz := hv z hz
  have ux := hw x hx
  have uy := hw y hy
  have uz := hw z hz
  refine hg {v,u,x,y,z} ⟨?_, ?_⟩
  · simp only [coe_insert, coe_singleton, isClique_insert, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact isClique_singleton _
    · rintro _ rfl _
      exact yz
    · rintro _ (rfl | rfl) _
      · exact xy
      · exact xz
    · rintro _ (rfl | rfl | rfl) _
      · exact ux
      · exact uy
      · exact uz
    · rintro _ (rfl | rfl | rfl | rfl) _
      · exact hu
      · exact vx
      · exact vy
      · exact vz
  · simp [hu.ne, vx.ne, vy.ne, vz.ne, ux.ne, uy.ne, uz.ne, xy.ne, xz.ne, yz.ne]

lemma link_partition (x : V) (y : V) (hxy : ¬ G.Adj x y) :
    ((S.filter (G.Adj x)).filter (G.Adj y)).card +
      (((S.erase x).filter (fun a => ¬ G.Adj x a)).filter (G.Adj y)).card =
        (S.filter (G.Adj y)).card := by
  have rev : ¬ G.Adj y x := fun h => hxy h.symm
  have a : (S.filter (G.Adj x)).filter (G.Adj y) =
      (S.filter (G.Adj y)).filter (G.Adj x) := by ext; simp [and_comm, and_assoc, and_left_comm]
  have b : ((S.erase x).filter (fun a => ¬ G.Adj x a)).filter (G.Adj y) =
      (S.filter (G.Adj y)).filter (fun a => ¬ G.Adj x a) := by
    ext z
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.1.1.2,h.2⟩,h.1.2⟩, fun h =>
      ⟨⟨⟨fun e => rev (e ▸ h.1.2), h.1.1⟩,h.2⟩, h.1.2⟩⟩
  rw [a,b,card_filter_add_card_filter_not]

/-- In a link of order thirteen each non-edge has one or two common
neighbours. The eight vertices opposite x have independence at most three. -/
lemma second_shell (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hne : y ≠ x) (hxy : ¬ G.Adj x y) :
    let A := S.filter (G.Adj x)
    1 ≤ (A.filter (G.Adj y)).card ∧ (A.filter (G.Adj y)).card ≤ 2 := by
  let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have hB : y ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hy⟩, hxy⟩
  have hb := degree_bounds G (S := B) (k := 2) (b := 5) (fun _ => five G)
    (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd)) (drop_one G hi x hx) y hB
  have hx' := shape G ht hi x hx
  have hy' := shape G ht hi y hy
  have hp := partition G x hx
  have hq := link_partition G (S := S) x y hxy
  dsimp only
  unfold B at hb
  omega

omit [DecidableEq V] in
lemma between (A B : Finset V) :
    ∑ y ∈ B, (A.filter (G.Adj y)).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by simp [adj_comm]

lemma other_three (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) (a : V) (ha : a ∈ S.filter (G.Adj x)) :
    (((S.erase x).filter (fun y => ¬ G.Adj x y)).filter (G.Adj a)).card = 3 := by
  obtain ⟨ha, hxa⟩ := mem_filter.mp ha
  have h : ((S.erase x).filter (fun y => ¬ G.Adj x y)).filter (G.Adj a) =
      (S.filter (G.Adj a)).erase x := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun e => ⟨e.1.1.1,e.1.1.2,e.2⟩, fun e =>
      ⟨⟨⟨e.1,e.2.1⟩, fun hxy => ht x hx a ha y e.2.1 hxa hxy e.2.2⟩, e.2.2⟩⟩
  rw [h, card_erase_of_mem (mem_filter.mpr ⟨hx,hxa.symm⟩)]
  have := shape G ht hi a ha
  omega

lemma private_unique (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4)
    {A : Finset V} (hA : Gᶜ.IsClique ↑A) (hsub : A ⊆ S) (hc : A.card = 4)
    {y z a : V} (hy : y ∈ S) (hz : z ∈ S)
    (fy : A.filter (G.Adj y) = {a}) (fz : A.filter (G.Adj z) = {a}) : y = z := by
  have adj (w : V) (fw : A.filter (G.Adj w) = {a}) :
      a ∈ A ∧ G.Adj a w := by
    have h := mem_filter.mp (show a ∈ A.filter (G.Adj w) by simp [fw])
    exact ⟨h.1,h.2.symm⟩
  obtain ⟨ha, hay⟩ := adj y fy
  have haz := (adj z fz).2
  have dis (w : V) (fw : A.filter (G.Adj w) = {a}) (b : V) (hb : b ∈ A.erase a) :
      ¬ G.Adj w b := by
    intro e
    have h : b ∈ A.filter (G.Adj w) := mem_filter.mpr ⟨mem_of_mem_erase hb, e⟩
    exact (mem_erase.mp hb).1 (mem_singleton.mp (fw ▸ h))
  have yy : y ∉ A.erase a := fun h => (hA ha (mem_of_mem_erase h) hay.ne).2 hay
  have zz : z ∉ A.erase a := fun h => (hA ha (mem_of_mem_erase h) haz.ne).2 haz
  by_contra n
  have lower := hi (insert y (insert z (A.erase a)))
    (insert_subset hy (insert_subset hz ((erase_subset _ _).trans hsub))) (by
      rw [coe_insert, coe_insert, isClique_insert, isClique_insert]
      refine ⟨⟨hA.subset (coe_subset.mpr (erase_subset _ _)),
        fun b hb h => ⟨h, dis z fz b hb⟩⟩, ?_⟩
      rintro b (rfl | hb) h
      · exact ⟨h, ht a (hsub ha) y hy _ hz hay haz⟩
      · exact ⟨h, dis y fy b hb⟩)
  rw [card_insert_of_notMem (by simp [n,yy]), card_insert_of_notMem zz, card_erase_of_mem ha,
    hc] at lower
  omega

/-- The four private positions in the second neighbourhood exhaust the
four possible singleton labels. -/
lemma private_point (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
    ∀ a ∈ A, ∃! y, y ∈ B ∧ A.filter (G.Adj y) = {a} := by
  intro A B
  let label (y : V) := A.filter (G.Adj y)
  let D := B.filter (fun y => (label y).card = 1)
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have hA : A.card = 4 := by
    have := shape G ht hi x hx
    unfold A
    omega
  have hB : B.card = 8 := by
    have h := partition G x hx
    change A.card + B.card + 1 = S.card at h
    omega
  have hsum : ∑ y ∈ B, (label y).card = 12 := by
    unfold label
    rw [between, sum_congr rfl (other_three G ht hi hs x hx), sum_const, smul_eq_mul, hA]
  have pos (y : V) (hy : y ∈ B) : 1 ≤ (label y).card := by
    have h := mem_filter.mp hy
    exact (second_shell G ht hi hs x hx y (sub hy) (mem_erase.mp h.1).1 h.2).1
  have hD : 4 ≤ D.card := by
    have h : ∑ _y ∈ B, 2 ≤ ∑ y ∈ B, ((label y).card + if (label y).card = 1 then 1 else 0) := by
      refine sum_le_sum fun y hy => ?_
      have := pos y hy
      split <;> omega
    rw [sum_const, smul_eq_mul, hB, sum_add_distrib, hsum, ← Finset.card_filter] at h
    unfold D
    omega
  have only (y : V) (hy : y ∈ D) : ∃ a ∈ A, label y = {a} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hy).2
    exact ⟨a, (mem_filter.mp (show a ∈ label y by rw [ha]; simp)).1, ha⟩
  have unique {y z a : V} (hy : y ∈ B) (hz : z ∈ B) (e : label y = {a}) (f : label z = {a}) :
      y = z := private_unique G ht hi (independent_link G ht hx) (filter_subset _ _) hA
        (sub hy) (sub hz) e f
  have inj : Set.InjOn label (D : Set V) := by
    intro y hy z hz eq
    obtain ⟨a, _, e⟩ := only y hy
    exact unique (mem_filter.mp hy).1 (mem_filter.mp hz).1 e (eq.symm.trans e)
  have im : D.image label = A.image (fun a => ({a} : Finset V)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨a,ha,e⟩ := only y hy
      exact mem_image.mpr ⟨a,ha,e.symm⟩
    · rw [card_image_of_injOn inj]
      exact card_image_le.trans (hA.le.trans hD)
  intro a ha
  have h : ({a} : Finset V) ∈ D.image label := im.symm ▸ mem_image_of_mem _ ha
  obtain ⟨y, hy, e⟩ := mem_image.mp h
  have hyB := (mem_filter.mp hy).1
  exact ⟨y, ⟨hyB,e⟩, fun z hz => unique hz.1 hyB hz.2 e⟩

/-- Two distinct doubletons cannot have the same label: its two elements
would have three common neighbours, including the centre. -/
lemma distinct_labels (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
    Set.InjOn (fun y => A.filter (G.Adj y)) (B : Set V) := by
  intro A B y hy z hz eq
  change A.filter (G.Adj y) = A.filter (G.Adj z) at eq
  have by' := mem_filter.mp (show y ∈ B from hy)
  have bz := mem_filter.mp (show z ∈ B from hz)
  obtain ⟨yx,ys⟩ := mem_erase.mp by'.1
  obtain ⟨zx,zs⟩ := mem_erase.mp bz.1
  have h : 1 ≤ (A.filter (G.Adj y)).card ∧ (A.filter (G.Adj y)).card ≤ 2 :=
    second_shell G ht hi hs x hx y ys yx by'.2
  by_cases e : (A.filter (G.Adj y)).card = 1
  · obtain ⟨a,ha⟩ := card_eq_one.mp e
    have haA := (mem_filter.mp (show a ∈ A.filter (G.Adj y) by simp [ha])).1
    exact (private_point G ht hi hs x hx a haA).unique ⟨hy,ha⟩ ⟨hz,eq.symm.trans ha⟩
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show (A.filter (G.Adj y)).card = 2 by omega)
  have f (w) (hw : w ∈ ({a,b} : Finset V)) :
      (w ∈ S ∧ G.Adj x w) ∧ G.Adj y w ∧ G.Adj z w := by
    have p := mem_filter.mp (show w ∈ A.filter (G.Adj y) from he.symm ▸ hw)
    exact ⟨mem_filter.mp p.1,p.2,(mem_filter.mp (show w ∈ A.filter (G.Adj z)
      from (eq.symm.trans he).symm ▸ hw)).2⟩
  obtain ⟨⟨ha,xa⟩,ya,za⟩ := f a (by simp)
  obtain ⟨⟨hb,xb⟩,yb,zb⟩ := f b (by simp)
  have bound := (second_shell G ht hi hs a ha b hb hab.symm
    (ht x hx a ha b hb xa xb)).2
  by_contra ne
  have sub : ({y,z,x} : Finset V) ⊆ (S.filter (G.Adj a)).filter (G.Adj b) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨⟨ys,ya.symm⟩,yb.symm⟩, ⟨⟨zs,za.symm⟩,zb.symm⟩, ⟨hx,xa.symm⟩,xb.symm⟩
  have bad := (card_le_card sub).trans bound
  simp [ne,yx,zx] at bad

/-- Each of the four neighbours has exactly one opposite. In particular,
the pairs realised as labels form a four-cycle on the neighbours. -/
lemma opposite (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
    ∀ a ∈ A, ∃! b, b ∈ A ∧ b ≠ a ∧ ¬ ∃ y ∈ B, G.Adj a y ∧ G.Adj b y := by
  intro A B a ha
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  let P := S.filter (G.Adj a)
  let Q := (S.erase a).filter (fun c => ¬ G.Adj a c)
  have h : ∃! b, b ∈ Q ∧ P.filter (G.Adj b) = {x} :=
    private_point G ht hi hs a ha x (mem_filter.mpr ⟨hx,xa.symm⟩)
  refine (existsUnique_congr (p := fun b => b ∈ Q ∧ P.filter (G.Adj b) = {x}) ?_).mp h
  intro b
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨ba,hb⟩ := mem_erase.mp (mem_filter.mp hb).1
    have bx := (mem_filter.mp (show x ∈ P.filter (G.Adj b) by simp [he])).2
    refine ⟨mem_filter.mpr ⟨hb,bx.symm⟩,ba,?_⟩
    rintro ⟨y,hy,ay,by'⟩
    obtain ⟨yx,ys⟩ := mem_erase.mp (mem_filter.mp hy).1
    have m : y ∈ P.filter (G.Adj b) := mem_filter.mpr ⟨mem_filter.mpr ⟨ys,ay⟩,by'⟩
    exact yx (mem_singleton.mp (he ▸ m))
  · rintro ⟨hb,ba,hn⟩
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ba,hb⟩,ht x hx a ha b hb xa xb⟩,?_⟩
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨p,by'⟩ := mem_filter.mp hy
      obtain ⟨ys,ay⟩ := mem_filter.mp p
      by_contra yx
      exact hn ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨yx,ys⟩, fun xy =>
        ht x hx a ha y ys xa xy ay⟩, ay, by'⟩
    · rintro rfl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,xa.symm⟩,xb.symm⟩

/-- Whenever a pair is present, its two private vertices must be adjacent:
otherwise those three vertices together with the two unused neighbours
would be an independent five-set. -/
lemma forced (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 13)
    (x : V) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
    let L := fun y => A.filter (G.Adj y)
    ∀ y ∈ B, ∀ z ∈ B, ∀ a b, a ≠ b → L y = {a} → L z = {b} →
      (∃ w ∈ B, a ∈ L w ∧ b ∈ L w) → G.Adj y z := by
  intro A B L y hy z hz a b ab ey ez hp
  obtain ⟨w, hw, wa, wb⟩ := hp
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have asub : A ⊆ S := filter_subset _ _
  obtain ⟨ha,wa'⟩ := mem_filter.mp wa
  obtain ⟨hb,wb'⟩ := mem_filter.mp wb
  have ya := (mem_filter.mp (show a ∈ L y by simp [ey])).2
  have zb := (mem_filter.mp (show b ∈ L z by simp [ez])).2
  have ew : L w = {a,b} := by
    have p := mem_filter.mp hw
    symm
    apply eq_of_subset_of_card_le (show ({a,b} : Finset V) ⊆ L w by
      simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨wa,wb⟩)
    rw [card_pair ab]
    exact (second_shell G ht hi hs x hx w (sub hw) (mem_erase.mp p.1).1 p.2).2
  have yz : y ≠ z := by
    intro e
    have p := ey.symm.trans ((congrArg L e).trans ez)
    exact ab (by simpa using p)
  have yw : y ≠ w := by
    intro e
    have p : b ∈ L y := e.symm ▸ wb
    exact ab.symm (mem_singleton.mp (ey ▸ p))
  have zw : z ≠ w := by
    intro e
    have p : a ∈ L z := e.symm ▸ wa
    exact ab (mem_singleton.mp (ez ▸ p))
  let T := A \ {a,b}
  have ts : T ⊆ A := sdiff_subset
  have ti : Gᶜ.IsClique ↑T := (independent_link G ht hx).subset (coe_subset.mpr ts)
  have tc : T.card = 2 := by
    have ac : A.card = 4 := by have := shape G ht hi x hx; unfold A; omega
    have pab : ({a,b} : Finset V) ⊆ A := by
      simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb⟩
    unfold T
    rw [card_sdiff_of_subset pab, ac, card_pair ab]
  have out (t) (h : t ∈ B) : t ∉ T := fun e =>
    (mem_filter.mp h).2 (mem_filter.mp (ts e)).2
  have avoid (t) (h : L t ⊆ {a,b}) (c) (hc : c ∈ T) : ¬ G.Adj t c :=
    fun e => (mem_sdiff.mp hc).2 (h (mem_filter.mpr ⟨ts hc,e⟩))
  by_contra nyz
  have bound := hi (insert y (insert z (insert w T)))
    (insert_subset (sub hy) (insert_subset (sub hz)
      (insert_subset (sub hw) (ts.trans asub)))) (by
        simp only [coe_insert, isClique_insert]
        refine ⟨⟨⟨ti,fun c hc h => ⟨h,avoid w ew.subset c hc⟩⟩,?_⟩,?_⟩
        · rintro c (rfl | hc) h
          · exact ⟨h,ht b (asub hb) z (sub hz) _ (sub hw) zb.symm wb'.symm⟩
          · exact ⟨h,avoid z (by simp [ez]) c hc⟩
        · rintro c (rfl | rfl | hc) h
          · exact ⟨h,nyz⟩
          · exact ⟨h,ht a (asub ha) y (sub hy) _ (sub hw) ya.symm wa'.symm⟩
          · exact ⟨h,avoid y (by simp [ey]) c hc⟩)
  rw [card_insert_of_notMem (by simp [yz, yw, out y hy]),
    card_insert_of_notMem (by simp [zw, out z hz]), card_insert_of_notMem (out w hw),
    tc] at bound
  omega

/-- Double count after deleting the closed neighbourhood of x. Its
neighbours are independent and all their edges are counted twice. -/
lemma cut_sum (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (x : V) (hx : x ∈ S) :
    let A := S.filter (G.Adj x)
    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
    ∑ y ∈ S, (S.filter (G.Adj y)).card =
      (∑ y ∈ B, (B.filter (G.Adj y)).card) + 2 * ∑ y ∈ A, (S.filter (G.Adj y)).card := by
  intro A B
  let C := S.filter (fun a => ¬ G.Adj x a)
  have part (f : V → ℕ) : ∑ y ∈ S, f y = (∑ y ∈ A, f y) + ∑ y ∈ C, f y :=
    (sum_filter_add_sum_filter_not S (G.Adj x) f).symm
  have ci : C = insert x B := by
    ext y
    simp only [C,B,mem_insert,mem_filter,mem_erase]
    by_cases e : y = x
    · subst y; simp [hx]
    · simp [e]
  have inc : ∑ y ∈ A, (S.filter (G.Adj y)).card = ∑ y ∈ C, (A.filter (G.Adj y)).card := by
    rw [between,part,add_eq_right]
    apply sum_eq_zero
    intro y hy
    obtain ⟨ys,xy⟩ := mem_filter.mp hy
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    obtain ⟨p,yz⟩ := mem_filter.mp hz
    obtain ⟨zs,xz⟩ := mem_filter.mp p
    exact ht x hx y ys z zs xy xz yz
  have inner : ∑ y ∈ C, (S.filter (G.Adj y)).card =
      (∑ y ∈ C, (A.filter (G.Adj y)).card) + ∑ y ∈ B, (B.filter (G.Adj y)).card := by
    have xn : x ∉ B := by simp [B]
    have none : (B.filter (G.Adj x)).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun y h =>
        (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp h).2)
    have eq : ∑ y ∈ C, (B.filter (G.Adj y)).card = ∑ y ∈ B, (B.filter (G.Adj y)).card := by
      rw [ci, sum_insert xn, none, zero_add]
    rw [← eq, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => (link_partition G x y (mem_filter.mp hy).2).symm
  rw [part,inner,← inc]
  omega

/-- With few high-degree vertices, some minimum-degree vertex is next
to one of them, unless the graph is regular. -/
lemma dense_pair {k : ℕ} (bounds : ∀ y ∈ S,
      k ≤ (S.filter (G.Adj y)).card ∧ (S.filter (G.Adj y)).card ≤ k + 1)
    (size : k + 1 ≤ S.card)
    (hupper : (∑ y ∈ S, (S.filter (G.Adj y)).card) < k * S.card + (k + 2)) :
    ∃ x ∈ S, (S.filter (G.Adj x)).card = k ∧
      (∑ y ∈ S.filter (G.Adj x), (S.filter (G.Adj y)).card) ≥
        k * k + min 1 ((∑ y ∈ S, (S.filter (G.Adj y)).card) - k * S.card) := by
  let D (y : V) := (S.filter (G.Adj y)).card
  let H := S.filter (fun y => k < D y)
  have hc : (∑ y ∈ S, D y) = k * S.card + H.card := by
    have h (y : V) (hy : y ∈ S) : D y = k + if k < D y then 1 else 0 := by
      have b := bounds y hy
      unfold D
      split <;> omega
    rw [sum_congr rfl h, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← Finset.card_filter]
  change (∑ y ∈ S, D y) < _ at hupper
  have small : H.card ≤ k + 1 := by omega
  by_cases e : H.Nonempty
  · obtain ⟨a,ha⟩ := e
    obtain ⟨as',da⟩ := mem_filter.mp ha
    let A := S.filter (G.Adj a)
    have ah : a ∈ H := mem_filter.mpr ⟨as',da⟩
    have outside : ¬ A ⊆ H := by
      intro sub
      have lb := card_le_card (insert_subset ah sub)
      rw [card_insert_of_notMem (by simp [A])] at lb
      change k < A.card at da
      omega
    obtain ⟨x,hx,hx'⟩ := not_subset.mp outside
    obtain ⟨xs,ax⟩ := mem_filter.mp hx
    have ex : D x = k := le_antisymm
      (le_of_not_gt (fun p => hx' (mem_filter.mpr ⟨xs,p⟩))) (bounds x xs).1
    let N := S.filter (G.Adj x)
    have more : (∑ _y ∈ N, k) < ∑ y ∈ N, D y := by
      exact sum_lt_sum (fun y hy => (bounds y (mem_filter.mp hy).1).1)
        ⟨a,mem_filter.mpr ⟨as',ax.symm⟩,da⟩
    change N.card = k at ex
    rw [sum_const, smul_eq_mul, ex] at more
    refine ⟨x,xs,ex,?_⟩
    change (∑ y ∈ N, D y) ≥ k * k + min 1 ((∑ y ∈ S, D y) - k * S.card)
    omega
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    have low (y) (hy : y ∈ S) : D y = k :=
      le_antisymm (le_of_not_gt (fun p => e ⟨y,mem_filter.mpr ⟨hy,p⟩⟩)) (bounds y hy).1
    have h (y) (hy : y ∈ S.filter (G.Adj x)) := low y (mem_filter.mp hy).1
    refine ⟨x,hx,low x hx,?_⟩
    change (∑ y ∈ S.filter (G.Adj x), D y) ≥ k * k + min 1 ((∑ y ∈ S, D y) - k * S.card)
    have dx := low x hx
    unfold D at dx
    rw [sum_congr rfl h, sum_const, smul_eq_mul, dx, hc, not_nonempty_iff_eq_empty.mp e,
      card_empty]
    omega

lemma ten_edges (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 3) (hs : S.card = 8) :
    20 ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
  have bounds := degree_bounds G (k := 2) (b := 5) (fun _ => five G) ht hi
  by_contra! small
  obtain ⟨x,hx,dx,more⟩ := dense_pair G (S := S) (k := 2)
    (fun y hy => by have := bounds y hy; omega) (by omega) (by omega)
  let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have bc : B.card = 5 := by
    have := partition G x hx
    unfold B
    omega
  have lower : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, (B.filter (G.Adj y)).card := by
    refine sum_le_sum fun y hy => ?_
    have := degree_bounds G (S := B) (k := 1) (b := 2) (fun _ => two G)
      (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd))
      (drop_one G hi x hx) y hy
    omega
  rw [sum_const, smul_eq_mul,bc] at lower
  have he := cut_sum G ht x hx
  unfold B at lower
  omega

/-- A triangle-free 12-set with no independent five-set has at least
twenty edges. The argument also gives local degree-sum constraints. -/
lemma twenty_edges (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 12) :
    40 ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
  by_contra! small
  obtain ⟨x,hx,dx,more⟩ := dense_pair G (S := S) (k := 3)
    (fun y hy => by have := shape G ht hi y hy; omega) (by omega) (by omega)
  let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have bc : B.card = 8 := by
    have := partition G x hx
    unfold B
    omega
  have lower := ten_edges G (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd))
    (drop_one G hi x hx) bc
  have he := cut_sum G ht x hx
  unfold B at lower
  omega

omit [DecidableEq V] in
/-- At most three isolated vertices can remain outside the closed
neighbourhood. Count every other such vertex at least once. -/
lemma not_isolated (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 3) :
    S.card ≤ 3 + ∑ y ∈ S, (S.filter (G.Adj y)).card := by
  let I := S.filter (fun y => (S.filter (G.Adj y)).card = 0)
  have small : I.card ≤ 3 := by
    refine hi I (filter_subset _ _) ?_
    intro x hx y hy xy
    refine ⟨xy, fun e => ?_⟩
    have h : 0 < (S.filter (G.Adj x)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_filter.mp hy).1,e⟩⟩
    exact h.ne' (mem_filter.mp hx).2
  have h : (∑ _y ∈ S, 1) ≤ ∑ y ∈ S, ((if (S.filter (G.Adj y)).card = 0 then 1 else 0) +
      (S.filter (G.Adj y)).card) := by
    apply sum_le_sum
    intro y _
    split <;> omega
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← Finset.card_filter] at h
  unfold I at small
  omega

/-- Write N for a pivot neighbourhood and S for the common link at
a maximum-degree vertex of N. Bound the edges between S and the rest
from the far side, charging for non-isolated vertices on that side. -/
lemma pivot_cap {N : Finset V}
    (hi : ∀ U ⊆ N, Gᶜ.IsClique ↑U → U.card ≤ 4)
    (u : V) (hu : u ∈ N) (e : S = N.filter (G.Adj u))
    (hmax : ∀ y ∈ N, (N.filter (G.Adj y)).card ≤ S.card)
    (hd : ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 4) :
    let b := N.card - 1 - S.card
    (∑ y ∈ N, (N.filter (G.Adj y)).card) + b ≤ 6 * S.card + 2 * (b * S.card) + 3 := by
  let B := (N.erase u).filter (fun a => ¬ G.Adj u a)
  let D (y : V) := (N.filter (G.Adj y)).card
  let E (y : V) := (S.filter (G.Adj y)).card
  let F (y : V) := (B.filter (G.Adj y)).card
  have sub : B ⊆ N := (filter_subset _ _).trans (erase_subset _ _)
  have hb : B.card = N.card - 1 - S.card := by
    have h := partition G u hu
    rw [← e] at h
    unfold B
    omega
  have p (f : V → ℕ) :
      ∑ y ∈ N, f y = f u + (∑ y ∈ S, f y) + ∑ y ∈ B, f y := by
    have he : (N.erase u).filter (G.Adj u) = S := by
      rw [e]
      ext a
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    rw [add_assoc,← he]
    unfold B
    rw [sum_filter_add_sum_filter_not, add_sum_erase _ _ hu]
  have hu' : D u = S.card := by rw [e]
  have hu'' : E u = S.card := by simp [E,e,filter_filter]
  have h1 : (∑ y ∈ B, D y) ≤ B.card * S.card := by
    simpa using sum_le_sum (s := B) (f := D) (g := fun _ => S.card)
      (fun y hy => hmax y (sub hy))
  have h2 : (∑ y ∈ S, E y) ≤ S.card * 4 := by
    simpa using sum_le_sum (s := S) (f := E) (g := fun _ => 4) hd
  have h3 : (∑ y ∈ B, D y) = (∑ y ∈ B, E y) + ∑ y ∈ B, F y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    unfold E
    rw [e]
    exact (link_partition G u y (mem_filter.mp hy).2).symm
  have h4 : (∑ y ∈ S, D y) = E u + (∑ y ∈ S, E y) + ∑ y ∈ B, E y := by
    rw [← p E]
    exact between G N S
  have h5 : B.card ≤ 3 + ∑ y ∈ B, F y := not_isolated G (drop_one G hi u hu)
  dsimp only
  rw [← hb]
  change (∑ y ∈ N, D y) + _ ≤ _
  rw [p D]
  omega

lemma pivot_interval (d q t : ℕ) (hd : d ≤ 45) (hs : q + 1 ≤ d)
    (hm : t ≤ d * q) (hw : 20 * d + 1530 ≤ 2 * t + 3 * d * (45 - d))
    (hj : t + (d - 1 - q) ≤ 6 * q + 2 * ((d - 1 - q) * q) + 3) :
    (q = 12 → 20 ≤ d ∧ d ≤ 28) ∧ (q = 13 → 20 ≤ d ∧ d ≤ 30) := by
  have hx : 45 - d + d = 45 := by omega
  have hprod : d * (45 - d) + d ^ 2 = 45 * d := by
    nlinarith only [congrArg (fun x => x * d) hx]
  constructor
  · intro hq
    subst q
    have h : t + 224 ≤ 23 * d := by omega
    constructor
    · by_contra! e
      nlinarith [show d ≤ 19 by omega]
    · by_contra! e
      nlinarith [show 29 ≤ d by omega]
  · intro hq
    subst q
    have h : t + 269 ≤ 25 * d := by omega
    constructor
    · by_contra! e
      nlinarith [show d ≤ 19 by omega]
    · by_contra! e
      nlinarith [show 31 ≤ d by omega]

lemma link_twelve (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hi : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4) (hs : S.card = 12)
    (x : V) (hx : x ∈ S) :
    let D := fun y => (S.filter (G.Adj y)).card
    let A := S.filter (G.Adj x)
    (3 ≤ D x ∧ D x ≤ 4) ∧
    (D x = 3 → 20 + 2 * (∑ y ∈ A, D y) ≤ ∑ y ∈ S, D y) ∧
    (∀ y ∈ S, y ≠ x → ¬ G.Adj x y →
      let m := (A.filter (G.Adj y)).card
      D y ≤ m + 3 ∧ m + 5 ≤ D x + D y) := by
  intro D A
  let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
  have sub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have t := partition G x hx
  change D x + B.card + 1 = S.card at t
  refine ⟨?_,?_,?_⟩
  · have := shape G ht hi x hx
    unfold D
    omega
  · intro e
    have lower := ten_edges G (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd))
      (drop_one G hi x hx) (show B.card = 8 by omega)
    exact (Nat.add_le_add_right lower _).trans (cut_sum G ht x hx).symm.le
  · intro y hy yx hxy m
    have ym : y ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨yx,hy⟩,hxy⟩
    have bound := degree_bounds G (S := B) (k := 2) (b := 5) (fun _ => five G)
      (fun a ha c hc d hd => ht a (sub ha) c (sub hc) d (sub hd))
      (drop_one G hi x hx) y ym
    have he : m + (B.filter (G.Adj y)).card = D y := link_partition G x y hxy
    omega

end

/-- Remaining extension problem for a common link of order twelve. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj],
    G.CliqueFree 5 → Gᶜ.CliqueFree 5 →
    ∀ v, let d := G.degree v
         let N := G.neighborFinset v
         let C := fun u => (N.filter (G.Adj u)).card
         20 * d + 1530 ≤ 2 * (∑ u ∈ N, C u) + 3 * d * (45 - d) →
         ∀ u ∈ N, let S := N.filter (G.Adj u)
                  let D := fun y => (S.filter (G.Adj y)).card
                  S.card = 12 → 20 ≤ d → d ≤ 28 → (∀ w ∈ N, C w ≤ 12) →
                  40 ≤ (∑ y ∈ S, D y) →
                  (∀ x ∈ S,
                    let A := S.filter (G.Adj x)
                    (3 ≤ D x ∧ D x ≤ 4) ∧
                    (D x = 3 → 20 + 2 * (∑ y ∈ A, D y) ≤ ∑ y ∈ S, D y) ∧
                    (∀ y ∈ S, y ≠ x → ¬ G.Adj x y →
                      let m := (A.filter (G.Adj y)).card
                      D y ≤ m + 3 ∧ m + 5 ≤ D x + D y)) → False

/-- Remaining extension problem for a common link of order thirteen.
Each vertex has four neighbours; the eight remaining labels are the
four singletons and the four edges of a cycle. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj],
    G.CliqueFree 5 → Gᶜ.CliqueFree 5 →
    ∀ v, let d := G.degree v
         let N := G.neighborFinset v
         let C := fun u => (N.filter (G.Adj u)).card
         20 * d + 1530 ≤ 2 * (∑ u ∈ N, C u) + 3 * d * (45 - d) →
         ∀ u ∈ N, let S := N.filter (G.Adj u)
                  let D := fun y => (S.filter (G.Adj y)).card
                  S.card = 13 → 20 ≤ d → d ≤ 30 → (∀ w ∈ N, C w ≤ 13) →
                  (∀ x ∈ S,
                    let A := S.filter (G.Adj x)
                    let B := (S.erase x).filter (fun a => ¬ G.Adj x a)
                    let L := fun y => A.filter (G.Adj y)
                    D x = 4 ∧ B.card = 8 ∧
                    (∀ y ∈ B, 1 ≤ (L y).card ∧ (L y).card ≤ 2) ∧
                    Set.InjOn L (B : Set (Fin 46)) ∧
                    (∀ a ∈ A, ∃! y, y ∈ B ∧ L y = {a}) ∧
                    (∀ a ∈ A, ∃! b, b ∈ A ∧ b ≠ a ∧ ¬ ∃ y ∈ B, G.Adj a y ∧ G.Adj b y) ∧
                    (∀ y ∈ B, ∀ z ∈ B, ∀ a b, a ≠ b → L y = {a} → L z = {b} →
                      (∃ w ∈ B, a ∈ L w ∧ b ∈ L w) → G.Adj y z)) → False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1.H1 := by
  intro h₁ h₂ G _ hg hb v d C hw w hwN hwC
  let N := G.neighborFinset v
  obtain ⟨u,hu,hmax⟩ := exists_max_image N C ⟨w,hwN⟩
  let S := N.filter (G.Adj u)
  have low : 12 ≤ S.card := hwC.trans (hmax w hwN)
  have high : ∀ y ∈ N, (N.filter (G.Adj y)).card ≤ S.card := hmax
  have ht := link_free G (u := u) (v := v) (S := S) ((G.mem_neighborFinset v u).mp hu) hg
    (fun x hx => (G.mem_neighborFinset v x).mp (mem_filter.mp hx).1)
    (fun x hx => (mem_filter.mp hx).2)
  have hi : ∀ U ⊆ N, Gᶜ.IsClique ↑U → U.card ≤ 4 :=
    fun _ _ e => Nat.le_of_lt_succ (cap Gᶜ hb _ e)
  have indep : ∀ U ⊆ S, Gᶜ.IsClique ↑U → U.card ≤ 4 :=
    fun U hU => hi U (hU.trans (filter_subset _ _))
  have deg := shape G ht indep
  have bound : S.card ≤ 13 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have := deg x hx
    omega
  have upper := pivot_cap G hi u hu (S := S) rfl high (fun y hy => (deg y hy).1)
  have hd : d ≤ 45 := by
    have := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    exact Nat.le_of_lt_succ this
  have hc : S.card + 1 ≤ N.card := by
    have := partition G u hu
    unfold S
    omega
  have sm : (∑ y ∈ N, C y) ≤ N.card * S.card := by
    simpa using sum_le_sum (s := N) (f := C) (g := fun _ => S.card) high
  obtain ⟨a,b⟩ := pivot_interval d S.card (∑ y ∈ N, C y) hd hc sm hw upper
  rcases (show S.card = 12 ∨ S.card = 13 by omega) with e | e
  · exact h₁ G hg hb v hw u hu e (a e).1 (a e).2 (fun y hy => (high y hy).trans e.le)
      (twenty_edges G ht indep e) (link_twelve G ht indep e)
  · refine h₂ G hg hb v hw u hu e (b e).1 (b e).2 (fun y hy => (high y hy).trans e.le) ?_
    intro x hx A B L
    have dx : A.card = 4 := by
      have := deg x hx
      change (S.filter (G.Adj x)).card = 4
      omega
    have bx : B.card = 8 := by
      have hp := partition G x hx
      change A.card + B.card + 1 = S.card at hp
      omega
    refine ⟨dx,bx,?_,distinct_labels G ht indep e x hx,private_point G ht indep e x hx,
      opposite G ht indep e x hx,forced G ht indep e x hx⟩
    intro y hy
    obtain ⟨ey,xy⟩ := mem_filter.mp hy
    obtain ⟨yx,ys⟩ := mem_erase.mp ey
    exact second_shell G ht indep e x hx y ys yx xy

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1_H1_R1
