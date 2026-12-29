import OMAStatements.S_arxiv_2204_04299

/-!
# An extremal reduction for the Brualdi–Busch conjecture

Credit: @MattGaiser (xg9, n3 and n4, building on the x1 and x2 investigations).
The row exchange uses Cameron-Lyons's R2 and bravehon8690's transfer idea.
The graphicality argument follows Tripathi, Venugopalan and West (2010).

Both steps concern only degree lists on which every upward transfer fails.
The first has a split realization. In the second the two Tyshkevich cores
are ordered and overlap in at most one vertex.
-/

namespace OMA.R_arxiv_2204_04299_R3
open OMA.S_arxiv_2204_04299 Finset
open scoped Classical

/-- Split residual list, expressed by the split degree sum identity. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 0 < k → ∀ r : Fin n → ℕ,
  let adm := fun s : Fin n → ℕ =>
    (∀ i, s i + k ≤ n - 1) ∧ IsGraphic s ∧ IsGraphic (fun i => s i + k)
  adm r → Antitone r →
  (∀ i j : Fin n, i < j → r i + 1 + k ≤ n - 1 → 0 < r j →
    ¬ adm (fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z)) →
  ∀ K : Finset (Fin n),
  (∑ u ∈ K, r u) = K.card * (K.card - 1) + ∑ v ∈ univ \ K, r v →
  ∃ R : SimpleGraph (Fin n), IsRealization R r ∧ HasDisjointOneFactors Rᶜ k

/-- Two nonempty ordered cores at tight Erdős–Gallai indices. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 0 < k → ∀ r : Fin n → ℕ,
  let adm := fun s : Fin n → ℕ =>
    (∀ i, s i + k ≤ n - 1) ∧ IsGraphic s ∧ IsGraphic (fun i => s i + k)
  adm r → Antitone r →
  (∀ i j : Fin n, i < j → r i + 1 + k ≤ n - 1 → 0 < r j →
    ¬ adm (fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z)) →
  let b := fun i : Fin n => n - 1 - k - r i.rev
  let tight := fun (s : Fin n → ℕ) (t : ℕ) =>
    (∑ i ∈ univ.filter (fun i : Fin n => i.val < t), s i) =
      t * (t - 1) + ∑ j ∈ univ.filter (fun j : Fin n => t ≤ j.val), min t (s j)
  ∀ a z : ℕ, a ≤ n → z ≤ n → tight r a → tight b z →
  let X := univ.filter (fun i : Fin n => a ≤ i.val ∧ a < r i)
  let Y := (univ.filter (fun j : Fin n => z ≤ j.val ∧ z < b j)).image Fin.rev
  X.Nonempty → Y.Nonempty → (X ∩ Y).card ≤ 1 →
  (∀ i ∈ X, ∀ j ∈ Y, i.val ≤ j.val) →
  ∃ R : SimpleGraph (Fin n), IsRealization R r ∧ HasDisjointOneFactors Rᶜ k

/-! ### Unit transfers -/
theorem switch_chain {V I : Type*} [Fintype V] [DecidableEq V]
    (T A B : Finset V) (a b : I → V)
    (ha : A ⊆ T) (hsize : B.card < A.card)
    (ha' : ∀ i, a i ∉ A) (hb' : ∀ i, b i ∉ B)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ht : ∀ i, b i ∈ T → a i ∈ T) :
    ∃ S ⊆ T, (S ∩ A).card = 1 ∧ Disjoint S B ∧ ∀ i, a i ∈ S ↔ b i ∈ S := by
  classical
  let P := fun (w : V) (S : Finset V) =>
    w ∈ T ∧ S ⊆ T ∧ w ∉ S ∧ ((insert w S) ∩ A).card = 1 ∧ Disjoint S B ∧
      ∀ i, a i ∈ insert w S ↔ b i ∈ S
  let R := univ.filter fun w => ∃ S, P w S
  have hr (w : V) : w ∈ R ↔ ∃ S, P w S := by simp [R]
  have hrA : A ⊆ R := by
    intro w hw
    refine (hr w).mpr ⟨∅, ha hw, empty_subset _, notMem_empty _, ?_, disjoint_empty_left _, ?_⟩
    · simp [hw]
    intro i
    have hn : a i ≠ w := fun he => ha' i (he.symm ▸ hw)
    simp [hn]
  have step (i : I) (hi : b i ∈ R) : a i ∈ R := by
    obtain ⟨S, hw, hs, hw', hc, hd, hm⟩ := (hr _).mp hi
    have hn : a i ∉ insert (b i) S := mt (hm i).mp hw'
    refine (hr _).mpr ⟨insert (b i) S, ht i hw, insert_subset hw hs, hn, ?_, ?_, ?_⟩
    · have he : insert (a i) (insert (b i) S) ∩ A = insert (b i) S ∩ A := by
        ext z
        by_cases hz : z = a i
        · subst z; simp [ha']
        simp [hz]
      rw [he, hc]
    · exact disjoint_insert_left.mpr ⟨hb' i, hd⟩
    intro j
    rw [mem_insert, hm j, mem_insert, hai.eq_iff, hbi.eq_iff]
  have terminal : ∃ w ∈ R \ B, ¬ ∃ i, b i = w := by
    by_contra h
    have hex : ∀ w ∈ R \ B, ∃ i, b i = w := by
      intro w hw
      by_contra hn
      exact h ⟨w, hw, hn⟩
    have hu := card_le_card hrA
    have hl := le_card_sdiff B R
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (R \ B).card by omega)
    have : Nonempty I := ⟨(hex w hw).choose⟩
    choose! f hf using hex
    have hle : (R \ B).card ≤ (R \ A).card := by
      apply card_le_card_of_injOn (fun w => a (f w))
      · intro w hw
        exact mem_sdiff.mpr ⟨step _ (by rw [hf w hw]; exact (mem_sdiff.mp hw).1), ha' _⟩
      intro w hw z hz he
      exact (hf _ hw).symm.trans ((congrArg b (hai he)).trans (hf _ hz))
    rw [card_sdiff_of_subset hrA] at hle
    omega
  obtain ⟨w, hw, hne⟩ := terminal
  obtain ⟨hwR, hwB⟩ := mem_sdiff.mp hw
  obtain ⟨S, ht', hs, _, hc, hd, hm⟩ := (hr _).mp hwR
  refine ⟨insert w S, insert_subset ht' hs, hc, disjoint_insert_left.mpr ⟨hwB, hd⟩, ?_⟩
  intro i
  rw [hm i, mem_insert]
  exact (or_iff_right (fun he => hne ⟨i, he⟩)).symm

theorem row_switch {V : Type*} [Finite V] [DecidableEq V] {u v : V}
    (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ F : SimpleGraph V → SimpleGraph V,
      (∀ G : SimpleGraph V, ∀ x y, (F G).Adj x y ↔
        G.Adj (if y ∈ S then Equiv.swap u v x else x)
          (if x ∈ S then Equiv.swap u v y else y)) ∧
      (∀ G H, Disjoint G H → Disjoint (F G) (F H)) ∧
      (∀ G, ∀ z, z ≠ u → z ≠ v →
        ((F G).neighborSet z).ncard = (G.neighborSet z).ncard) ∧
      (∀ G, ((F G).neighborSet u).ncard + (G.neighborSet u ∩ (S : Set V)).ncard =
        (G.neighborSet u).ncard + (G.neighborSet v ∩ (S : Set V)).ncard) ∧
      (∀ G, ((F G).neighborSet v).ncard + (G.neighborSet v ∩ (S : Set V)).ncard =
        (G.neighborSet v).ncard + (G.neighborSet u ∩ (S : Set V)).ncard) := by
  let e := Equiv.swap u v
  let p := fun (x y : V) => if y ∈ S then e x else x
  let F : SimpleGraph V → SimpleGraph V := fun G =>
    { Adj := fun x y => G.Adj (p x y) (p y x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hf (G : SimpleGraph V) (x y : V) : (F G).Adj x y ↔ G.Adj (p x y) (p y x) := Iff.rfl
  have hs (G : SimpleGraph V) (x : V) (hx : x ∉ S) :
      ((F G).neighborSet x).ncard + (G.neighborSet x ∩ (S : Set V)).ncard =
        (G.neighborSet x).ncard + (G.neighborSet (e x) ∩ (S : Set V)).ncard := by
    have h₁ : (F G).neighborSet x ∩ (S : Set V) = G.neighborSet (e x) ∩ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have h₂ : (F G).neighborSet x \ (S : Set V) = G.neighborSet x \ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard ((F G).neighborSet x) (S : Set V)
    rw [h₁, h₂] at a
    have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (S : Set V)
    omega
  refine ⟨F, hf, ?_, ?_, fun G => ?_, fun G => ?_⟩
  · intro G H hd
    exact SimpleGraph.disjoint_left.mpr fun _ _ h₁ h₂ =>
      SimpleGraph.disjoint_left.mp hd _ _ h₁ h₂
  · intro G z hzu hzv
    have hz (y : V) : p z y = z := by simp [p, e, Equiv.swap_apply_of_ne_of_ne hzu hzv]
    by_cases hm : z ∈ S
    · have he : (F G).neighborSet z = e ⁻¹' (G.neighborSet z) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, hf, hz, Set.mem_preimage]
        simp [p, hm]
      rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
        (by simp [e.surjective.range_eq])]
    have he : (F G).neighborSet z = G.neighborSet z := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, hf, hz]
      simp [p, hm]
    rw [he]
  · simpa only [e, Equiv.swap_apply_left] using hs G u hu
  · simpa only [e, Equiv.swap_apply_right] using hs G v hv

theorem transfer_set {n k : ℕ} {R : SimpleGraph (Fin n)}
    {M : Fin k → SimpleGraph (Fin n)} (hp : ∀ i, IsOneFactorOf (M i) Rᶜ)
    (hd : Pairwise fun i j => Disjoint (M i) (M j)) {u v : Fin n}
    (hlt : (R.neighborSet v).ncard < (R.neighborSet u).ncard) :
    ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧ (R.neighborSet u ∩ (S : Set (Fin n))).ncard = 1 ∧
      (R.neighborSet v ∩ (S : Set (Fin n))).ncard = 0 ∧
      ∀ i, ((M i).neighborSet u ∩ (S : Set (Fin n))).ncard =
        ((M i).neighborSet v ∩ (S : Set (Fin n))).ncard := by
  classical
  choose a ha hu using fun i z => (hp i).2 z
  have hinj (z : Fin n) : Function.Injective (fun i => a i z) := by
    intro i j he
    by_contra hn
    change a i z = a j z at he
    exact SimpleGraph.disjoint_left.mp (hd hn) _ _ (ha i z) (he.symm ▸ ha j z)
  have havoid (i : Fin k) (z : Fin n) : ¬ R.Adj z (a i z) :=
    ((R.compl_adj _ _).mp ((hp i).1 (ha i z))).2
  let A := (R.neighborFinset u).erase v
  let B := (R.neighborFinset v).erase u
  let T := (univ.erase u).erase v
  have ht (x : Fin n) : x ∈ T ↔ x ≠ v ∧ x ≠ u := by simp [T]
  have hat : A ⊆ T := by
    intro w hw
    obtain ⟨hwv, hw⟩ := mem_erase.mp hw
    exact (ht w).mpr ⟨hwv, (R.ne_of_adj ((R.mem_neighborFinset u w).mp hw)).symm⟩
  have hsize : B.card < A.card := by
    rw [← R.coe_neighborFinset v, Set.ncard_coe_finset, ← R.coe_neighborFinset u,
      Set.ncard_coe_finset] at hlt
    by_cases h : R.Adj u v
    · have a₁ : v ∈ R.neighborFinset u := (R.mem_neighborFinset _ _).mpr h
      have b₁ : u ∈ R.neighborFinset v := (R.mem_neighborFinset _ _).mpr h.symm
      dsimp only [A, B]
      rw [card_erase_of_mem b₁, card_erase_of_mem a₁]
      have := card_pos.mpr ⟨u, b₁⟩
      omega
    have h' : ¬ R.Adj v u := fun e => h e.symm
    simpa [B, A, erase_eq_of_notMem (show v ∉ R.neighborFinset u by simpa using h),
      erase_eq_of_notMem (show u ∉ R.neighborFinset v by simpa using h')] using hlt
  have hta (i : Fin k) (h : a i v ∈ T) : a i u ∈ T := by
    refine (ht _).mpr ⟨?_, (ha i u).ne.symm⟩
    intro he
    have hu' : (M i).Adj v u := by simpa [he] using (ha i u).symm
    exact ((ht _).mp h).2 (hu i v u hu').symm
  obtain ⟨S, hs, hA, hB, hm⟩ := switch_chain T A B (fun i => a i u) (fun i => a i v)
    hat hsize (fun i => by simp [A, havoid]) (fun i => by simp [B, havoid])
    (hinj u) (hinj v) hta
  have hsu : u ∉ S := fun h => ((ht _).mp (hs h)).2 rfl
  have hsv : v ∉ S := fun h => ((ht _).mp (hs h)).1 rfl
  refine ⟨S, hsu, hsv, ?_, ?_, ?_⟩
  · have he : R.neighborSet u ∩ (S : Set (Fin n)) = ↑(S ∩ A) := by
      ext w
      by_cases hw : w ∈ S
      · simp [hw, A, ((ht _).mp (hs hw)).1]
      simp [hw]
    rw [he, Set.ncard_coe_finset, hA]
  · have he : R.neighborSet v ∩ (S : Set (Fin n)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw, hsw⟩
      exact Finset.disjoint_left.mp hB hsw
        (mem_erase.mpr ⟨((ht _).mp (hs hsw)).2, (R.mem_neighborFinset _ _).mpr hw⟩)
    rw [he, Set.ncard_empty]
  intro i
  have aux (z : Fin n) : (M i).neighborSet z = {a i z} := by
    ext w
    exact ⟨hu i z w, fun he => by rw [Set.mem_singleton_iff.mp he]; exact ha i z⟩
  rw [aux u, aux v]
  by_cases haS : a i u ∈ S
  · have hbS := (hm i).mp haS
    simp [Set.singleton_inter_of_mem, haS, hbS]
  have hbS := mt (hm i).mpr haS
  simp [Set.singleton_inter_of_notMem, haS, hbS]
lemma isRealization_compl {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) :
    IsRealization Gᶜ (fun i => n - 1 - d i) := by
  intro i
  have hsub : G.neighborSet i ⊆ ({i}ᶜ : Set (Fin n)) := by
    intro w hw; exact (G.ne_of_adj hw).symm
  have hcompl : Gᶜ.neighborSet i = ({i}ᶜ : Set (Fin n)) \ G.neighborSet i := by
    ext w; simp [SimpleGraph.compl_adj, eq_comm]
  rw [hcompl, Set.ncard_sdiff hsub (Set.toFinite _)]
  have hci : ({i}ᶜ : Set (Fin n)).ncard = n - 1 := by
    have : ({i}ᶜ : Set (Fin n)) = ↑(Finset.univ.erase i) := by ext w; simp
    rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hci, hG i]

lemma isRealization_le_pred {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) (i : Fin n) : d i ≤ n - 1 := by
  rw [← hG i]
  have hsub : G.neighborSet i ⊆ ↑(Finset.univ.erase i) := by
    intro w hw
    simp [(G.ne_of_adj hw).symm]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] at hle
  exact hle
lemma isRealization_comap {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) (e : Fin n ≃ Fin n) :
    IsRealization (G.comap e) (d ∘ e) := by
  intro i
  have hnbhd : (G.comap e).neighborSet i = e ⁻¹' (G.neighborSet (e i)) := by
    ext w; simp [SimpleGraph.comap_adj]
  rw [hnbhd, Set.ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq]), hG (e i)]
  rfl

lemma isGraphic_comp_equiv {n : ℕ} {d : Fin n → ℕ} (e : Fin n ≃ Fin n) :
    IsGraphic (d ∘ e) ↔ IsGraphic d := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.comap e.symm, ?_⟩
    have h := isRealization_comap hG e.symm
    convert h using 1; ext i; simp
  · rintro ⟨G, hG⟩
    exact ⟨G.comap e, isRealization_comap hG e⟩

/- Constructive graphicality test for sorted lists. -/
set_option maxHeartbeats 16000000 in
lemma graphicality {m : ℕ} {s : Fin m → ℕ} (hs : Antitone s)
    (he : Even (∑ i, s i) ∧ ∀ t : ℕ, t ≤ m →
      (∑ i ∈ univ.filter (fun i : Fin m => i.val < t), s i) ≤
        t * (t - 1) + ∑ j ∈ univ.filter (fun j : Fin m => t ≤ j.val), min t (s j)) :
    IsGraphic s := by
  let gdeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card

  have gdeg_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
      gdeg G v = (G.neighborSet v).ncard := by
    unfold gdeg
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp [SimpleGraph.mem_neighborSet]

  have isRealization_iff_gdeg {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) :
      IsRealization G d ↔ ∀ v : Fin n, gdeg G v = d v := by
    simp only [IsRealization, gdeg_eq_ncard]

  have even_sum_gdeg {n : ℕ} (G : SimpleGraph (Fin n)) :
      Even (∑ v : Fin n, gdeg G v) := by
    have hdeg (v : Fin n) : gdeg G v = G.degree v := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp_rw [hdeg]
    rw [G.sum_degrees_eq_twice_card_edges, two_mul]
    exact ⟨_, rfl⟩

  let EGCond {n : ℕ} (d : Fin n → ℕ) : Prop :=
    Even (∑ i : Fin n, d i) ∧
    ∀ t : ℕ, t ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), d i ≤
        t * (t - 1) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val), min t (d j)

  let addE {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (hab : a ≠ b) :
      SimpleGraph (Fin n) := {
      Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
        (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h2, h1⟩))
          (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h2, h1⟩)))⟩
      loopless := ⟨fun u h => h.elim (G.loopless.irrefl u)
        (fun h => h.elim (fun ⟨h1, h2⟩ => hab (h1.symm.trans h2))
          (fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)))⟩ }

  let delE {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) : SimpleGraph (Fin n) := {
      Adj u v := G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim (fun ⟨x, y⟩ => Or.inr ⟨y, x⟩)
        (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩))⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }

  have gdeg_addE {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : a ≠ b)
      (hn : ¬ G.Adj a b) (v : Fin n) :
      gdeg (addE G a b hab) v = gdeg G v + if v = a ∨ v = b then 1 else 0 := by
    let N (H : SimpleGraph (Fin n)) := univ.filter (fun w => H.Adj v w)
    change (N (addE G a b hab)).card = (N G).card + _
    by_cases ha : v = a
    · have hn' : b ∉ N G := by simp [N, ha, hn]
      have ht : N (addE G a b hab) = insert b (N G) := by
        ext w
        simp [N, addE, ha, hab, or_comm]
      rw [ht, card_insert_of_notMem hn', if_pos (Or.inl ha)]
    · by_cases hb : v = b
      · have hn' : a ∉ N G := by
          have hn2 : ¬ G.Adj b a := fun h => hn h.symm
          simp [N, hb, hn2]
        have ht : N (addE G a b hab) = insert a (N G) := by
          ext w
          simp [N, addE, hb, hab.symm, or_comm]
        rw [ht, card_insert_of_notMem hn', if_pos (Or.inr hb)]
      · have ht : N (addE G a b hab) = N G := by ext w; simp [N, addE, ha, hb]
        rw [ht]; simp [ha,hb]

  have gdeg_delE {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hadj : G.Adj a b)
      (v : Fin n) :
      gdeg (delE G a b) v + (if v = a ∨ v = b then 1 else 0) = gdeg G v := by
    have hab : a ≠ b := G.ne_of_adj hadj
    have h1 : addE (delE G a b) a b hab = G := by
      ext u w; simp only [addE, delE]
      by_cases he : (u = a ∧ w = b) ∨ (u = b ∧ w = a)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hadj, hadj.symm]
      · simp [he]
    have h2 : ¬ (delE G a b).Adj a b := fun ⟨_, h⟩ => h (Or.inl ⟨rfl, rfl⟩)
    have h3 := gdeg_addE (delE G a b) hab h2 v
    rw [h1] at h3; exact h3.symm

  have isGraphic_of_egCond {n : ℕ} {d : Fin n → ℕ}
      (hant : Antitone d) (heg : EGCond d) : IsGraphic d := by
    let Valid (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      r ≤ n ∧ (∀ v, gdeg G v ≤ d v) ∧
      (∀ i : Fin n, i.val < r → gdeg G i = d i) ∧
      (∀ u v : Fin n, r < u.val → r < v.val → ¬ G.Adj u v)
    let score (G : SimpleGraph (Fin n)) (r : ℕ) : ℕ :=
      r * (n + 1) + if hr : r < n then gdeg G ⟨r, hr⟩ else 0
    have hscore_le : ∀ G r, Valid G r → score G r ≤ n * (n + 1) := by
      intro G r ⟨hr, hle, _, _⟩
      dsimp only [score]
      by_cases hlt : r < n
      · rw [dif_pos hlt]
        have hd0 : gdeg G ⟨r, hlt⟩ ≤ n := by
          unfold gdeg
          exact (Finset.card_le_univ _).trans (by simp)
        have h1 : r + 1 ≤ n := hlt
        calc r * (n + 1) + gdeg G ⟨r, hlt⟩ ≤ r * (n + 1) + n := Nat.add_le_add_left hd0 _
          _ ≤ (r + 1) * (n + 1) := by ring_nf; omega
          _ ≤ n * (n + 1) := Nat.mul_le_mul_right _ h1
      · rw [dif_neg hlt, Nat.add_zero]; exact Nat.mul_le_mul_right _ hr
    have hstep : ∀ gap : ℕ, ∀ G r, Valid G r → n * (n + 1) - score G r ≤ gap → IsGraphic d := by
      intro gap
      induction gap with
      | zero =>
        intro G r hV hgap
        have hle := hscore_le G r hV
        have heq : score G r = n * (n + 1) := by omega
        have hrn : r = n := by
          by_contra hne
          have hlt : r < n := lt_of_le_of_ne hV.1 hne
          have hdeg_lt : gdeg G ⟨r, hlt⟩ < n := by
            unfold gdeg
            have hsub : Finset.univ.filter (fun w => G.Adj ⟨r, hlt⟩ w) ⊆
                Finset.univ.erase ⟨r, hlt⟩ := fun w hw => by
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨(G.ne_of_adj hw).symm, trivial⟩
            calc (Finset.univ.filter (fun w => G.Adj ⟨r, hlt⟩ w)).card
                ≤ (Finset.univ.erase (⟨r, hlt⟩ : Fin n)).card := Finset.card_le_card hsub
              _ = n - 1 := by simp
              _ < n := by omega
          dsimp only [score] at heq
          rw [dif_pos hlt] at heq
          have : r * (n + 1) + gdeg G ⟨r, hlt⟩ < (r + 1) * (n + 1) := by nlinarith
          have : (r + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hlt
          omega
        refine ⟨G, (isRealization_iff_gdeg G d).mpr fun v => hV.2.2.1 v (hrn ▸ v.isLt)⟩
      | succ gap ih =>
        intro G r hV hgap
        rcases hV with ⟨hr_le, hdeg_le, hpref, hind⟩
        by_cases hrn : r = n
        · exact ⟨G, (isRealization_iff_gdeg G d).mpr fun v => hpref v (hrn ▸ v.isLt)⟩
        have hlt : r < n := lt_of_le_of_ne hr_le hrn
        let vr : Fin n := ⟨r, hlt⟩
        by_cases hsat : gdeg G vr = d vr
        · have hV' : Valid G (r + 1) := by
            refine ⟨hlt, hdeg_le, fun i hi => ?_, fun u v hu hv => hind u v (by omega) (by omega)⟩
            by_cases hir : i.val < r
            · exact hpref i hir
            · have : i = vr := Fin.ext (by dsimp [vr]; omega)
              rw [this, hsat]
          have hsc : score G r < score G (r + 1) := by
            dsimp only [score]
            rw [dif_pos hlt]
            have h1 : gdeg G vr ≤ n := (Finset.card_le_univ _).trans (by simp)
            by_cases hlt2 : r + 1 < n
            · rw [dif_pos hlt2]; nlinarith
            · rw [dif_neg hlt2]; nlinarith
          exact ih G (r + 1) hV' (by omega)
        have hvr_lt : gdeg G vr < d vr := lt_of_le_of_ne (hdeg_le vr) hsat
        have finish : ∀ G' : SimpleGraph (Fin n),
            (∀ v, gdeg G' v ≤ d v) →
            (∀ i : Fin n, i.val < r → gdeg G' i = d i) →
            (∀ u v : Fin n, r < u.val → r < v.val → ¬ G'.Adj u v) →
            gdeg G vr < gdeg G' vr → IsGraphic d := by
          intro G' h1 h2 h3 h4
          have hsc : score G r < score G' r := by
            dsimp only [score]; rw [dif_pos hlt, dif_pos hlt]; exact Nat.add_lt_add_left h4 _
          exact ih G' r ⟨hr_le, h1, h2, h3⟩ (by omega)
        have exists_priv : ∀ u : Fin n, u.val < r →
            ∃ w : Fin n, G.Adj u w ∧ ¬ G.Adj vr w ∧ w ≠ vr := by
          intro u hu
          have hdu : d vr ≤ d u := hant (Fin.le_def.mpr (le_of_lt hu))
          have hgu : gdeg G vr < gdeg G u := by rw [hpref u hu]; omega
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ.filter (fun w => G.Adj u w)).erase vr ⊆
              (Finset.univ.filter (fun w => G.Adj vr w)).erase u := by
            intro w hw
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hadj_rw : G.Adj vr w := by
              by_contra hno; exact hw.1 (hall w hw.2 hno)
            exact ⟨(G.ne_of_adj hw.2).symm, hadj_rw⟩
          have hcard := Finset.card_le_card hsub
          by_cases hur : G.Adj u vr
          · have h1 : ((Finset.univ.filter (fun w => G.Adj u w)).erase vr).card = gdeg G u - 1 :=
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩)
            have h2 : ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).card = gdeg G vr - 1 :=
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur.symm⟩)
            have hpos : 0 < gdeg G vr := Finset.card_pos.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur.symm⟩⟩
            omega
          · have h1 : ((Finset.univ.filter (fun w => G.Adj u w)).erase vr).card = gdeg G u :=
              by rw [Finset.erase_eq_of_notMem (by simp [hur])]
            have h2 : ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).card ≤ gdeg G vr :=
              Finset.card_erase_le
            omega
        have exists_nonadj : (∀ j : Fin n, r < j.val → gdeg G j = min (r + 1) (d j)) →
            ∃ u v : Fin n, u.val < v.val ∧ v.val ≤ r ∧ ¬ G.Adj u v := by
          intro htail
          let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < r + 1)
          let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r + 1 ≤ j.val)
          have hAcard : A.card = r + 1 := by
            have hbij : A.card = (Finset.univ : Finset (Fin (r + 1))).card :=
              Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hlt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
            simpa using hbij
          have hlt_sum : ∑ i ∈ A, gdeg G i < ∑ i ∈ A, d i :=
            Finset.sum_lt_sum (fun i _ => hdeg_le i)
              ⟨vr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [vr]; omega⟩, hvr_lt⟩
          have heg_r : (∑ i ∈ A, d i) ≤ (r + 1) * (r + 1 - 1) + ∑ j ∈ B, min (r + 1) (d j) := heg.2 (r + 1) hlt
          have hBsum : ∑ j ∈ B, gdeg G j = ∑ j ∈ B, min (r + 1) (d j) :=
            Finset.sum_congr rfl fun j hj => htail j (by
              have := (Finset.mem_filter.mp hj).2; omega)
          have hsplit : ∑ i ∈ A, gdeg G i =
              ∑ i ∈ A, (A.filter (fun w => G.Adj i w)).card + ∑ j ∈ B, gdeg G j := by
            have h1 : ∀ i ∈ A, gdeg G i =
                (A.filter (fun w => G.Adj i w)).card + (B.filter (fun w => G.Adj i w)).card := by
              intro i _; unfold gdeg
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext w; simp only [A, B, Finset.mem_union, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                by_cases hw : w.val < r + 1
                · simp [hw, Nat.not_le.mpr hw]
                · simp [hw, Nat.not_lt.mp hw]
              · exact Finset.disjoint_left.mpr fun w h1 h2 => by
                  simp only [A, B, Finset.mem_filter] at h1 h2; omega
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            congr 1
            have hswap : ∑ i ∈ A, (B.filter (fun w => G.Adj i w)).card =
                ∑ j ∈ B, (A.filter (fun i => G.Adj j i)).card := by
              simp only [Finset.card_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              by_cases h : G.Adj i j
              · simp [h, h.symm]
              · have h' : ¬ G.Adj j i := fun hji => h hji.symm
                simp [h, h']
            rw [hswap]
            refine Finset.sum_congr rfl fun j hj => ?_
            unfold gdeg; congr 1; ext i
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            constructor
            · exact fun h => h.2
            · intro hji
              refine ⟨?_, hji⟩
              by_contra hge
              exact hind j i (by omega) (by omega) hji
          have hlt_A : ∑ i ∈ A, (A.filter (fun w => G.Adj i w)).card < (r + 1) * r := by
            have : (r + 1) * ((r + 1) - 1) = (r + 1) * r := by simp
            omega
          by_contra hclq
          push Not at hclq
          have hge_A : (r + 1) * r ≤ ∑ i ∈ A, (A.filter (fun w => G.Adj i w)).card := by
            calc (r + 1) * r = ∑ _i ∈ A, r := by simp [hAcard]
              _ ≤ ∑ i ∈ A, (A.filter (fun w => G.Adj i w)).card := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hsub : A.erase i ⊆ A.filter (fun w => G.Adj i w) := fun w hw => by
                  simp only [Finset.mem_erase, Finset.mem_filter, A, Finset.mem_univ, true_and] at hi hw ⊢
                  refine ⟨hw.2, ?_⟩
                  rcases lt_or_gt_of_ne (show w.val ≠ i.val from fun h => hw.1 (Fin.ext h)) with h1 | h2
                  · exact (hclq w i h1 (by omega)).symm
                  · exact hclq i w h2 (by omega)
                calc r = A.card - 1 := by omega
                  _ = (A.erase i).card := (Finset.card_erase_of_mem hi).symm
                  _ ≤ (A.filter (fun w => G.Adj i w)).card := Finset.card_le_card hsub
          omega
        by_cases hexj : ∃ j : Fin n, r < j.val ∧ gdeg G j < d j
        · -- Case 1: `∃ j > r` with `gdeg G j < d j ∧ ¬ G.Adj vr j`
          by_cases hc1 : ∃ j : Fin n, r < j.val ∧ gdeg G j < d j ∧ ¬ G.Adj vr j
          · obtain ⟨j, hjr, hjlt, hnrj⟩ := hc1
            have hne : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            let G' := addE G vr j hne
            refine finish G' (fun v => ?_) (fun i hi => ?_) (fun u v hu hv => ?_) ?_
            · unfold G'; rw [gdeg_addE G hne hnrj v]
              by_cases h1 : v = vr
              · subst h1; simp; omega
              · by_cases h2 : v = j
                · subst h2; simp; omega
                · simp [h1, h2, hdeg_le v]
            · unfold G'; rw [gdeg_addE G hne hnrj i]
              have h1 : i ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              have h2 : i ≠ j := fun h => by have := congrArg Fin.val h; omega
              simp [h1, h2, hpref i hi]
            · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hind u v hu hv h
              · have := congrArg Fin.val h1; dsimp [vr] at this; omega
              · have := congrArg Fin.val h2; dsimp [vr] at this; omega
            · unfold G'; rw [gdeg_addE G hne hnrj vr]; simp
          by_cases hc2 : ∃ i j : Fin n, i.val < r ∧ r < j.val ∧ gdeg G j < d j ∧ ¬ G.Adj i j
          · obtain ⟨i, j, hir, hjr, hjlt, hnij⟩ := hc2
            obtain ⟨w, hiw, hnrw, hwr⟩ := exists_priv i hir
            have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
            have hwj : w ≠ j := fun h => hnij (h ▸ hiw)
            have hwi : w ≠ i := (G.ne_of_adj hiw).symm
            have hir_ne : i ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            have hne_rw : vr ≠ w := hwr.symm
            let G1 := delE G i w
            have hnij1 : ¬ G1.Adj i j := fun h => hnij h.1
            let G2 := addE G1 i j hij
            have hnrw2' : ¬ G2.Adj vr w := by
              rintro (⟨h, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hnrw h
              · exact hir_ne h1.symm
              · have := congrArg Fin.val h1; dsimp [vr] at this; omega
            let G' := addE G2 vr w hne_rw
            have hgdeg' : ∀ v, gdeg G' v = gdeg G v +
                (if v = vr then 1 else 0) + (if v = j then 1 else 0) := by
              intro v
              have h3 := gdeg_addE G2 hne_rw hnrw2' v
              have h2 := gdeg_addE G1 hij hnij1 v
              have h1 := gdeg_delE G hiw v
              change gdeg G1 v + _ = gdeg G v at h1
              change gdeg G2 v = _ at h2
              change gdeg G' v = _ at h3
              by_cases hvi : v = i
              · subst hvi; simp [hir_ne, hij, hwi.symm] at h1 h2 h3 ⊢; omega
              · by_cases hvw : v = w
                · subst hvw; simp [hwr, hwj, hwi] at h1 h2 h3 ⊢; omega
                · by_cases hvr' : v = vr
                  · subst hvr'
                    have hrj : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                    simp [hvi, hvw, hrj] at h1 h2 h3 ⊢; omega
                  · by_cases hvj : v = j
                    · subst hvj; simp [hvi, hvw, hvr'] at h1 h2 h3 ⊢; omega
                    · simp [hvi, hvw, hvr', hvj] at h1 h2 h3 ⊢; omega
            refine finish G' (fun v => ?_) (fun k hk => ?_) (fun u v hu hv => ?_) ?_
            · rw [hgdeg' v]
              by_cases hvr' : v = vr
              · subst hvr'
                have hrj : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                simp [hrj]; omega
              · by_cases hvj : v = j
                · subst hvj; simp [hvr']; omega
                · simp [hvr', hvj, hdeg_le v]
            · rw [hgdeg' k]
              have h1 : k ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              have h2 : k ≠ j := fun h => by have := congrArg Fin.val h; omega
              simp [h1, h2, hpref k hk]
            · rintro ((⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hind u v hu hv h
              · have := congrArg Fin.val h1; omega
              · have := congrArg Fin.val h2; omega
              · have := congrArg Fin.val h1; dsimp [vr] at this; omega
              · have := congrArg Fin.val h2; dsimp [vr] at this; omega
            · rw [hgdeg' vr]; simp <;> omega
          push Not at hc1 hc2
          have htail : ∀ j : Fin n, r < j.val → gdeg G j = min (r + 1) (d j) := by
            intro j hjr
            by_cases hjsat : gdeg G j = d j
            · have hjle : gdeg G j ≤ r + 1 := by
                have hsub : Finset.univ.filter (fun w => G.Adj j w) ⊆
                    Finset.univ.filter (fun w : Fin n => w.val < r + 1) := fun w hw => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                  by_contra hge; exact hind j w hjr (by omega) hw
                calc gdeg G j ≤ (Finset.univ.filter (fun w : Fin n => w.val < r + 1)).card :=
                      Finset.card_le_card hsub
                  _ = r + 1 := by
                    have hbij : (Finset.univ.filter (fun w : Fin n => w.val < r + 1)).card =
                        (Finset.univ : Finset (Fin (r + 1))).card :=
                      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                        (fun _ _ => Finset.mem_univ _)
                        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                        (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hlt⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
                    simpa using hbij
              rw [hjsat] at hjle ⊢; omega
            · have hjlt : gdeg G j < d j := lt_of_le_of_ne (hdeg_le j) hjsat
              have hset : Finset.univ.filter (fun w => G.Adj j w) =
                  Finset.univ.filter (fun w : Fin n => w.val < r + 1) := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hw; by_contra hge; exact hind j w hjr (by omega) hw
                · intro hw
                  by_cases hwr : w.val < r
                  · exact (hc2 w j hwr hjr hjlt).symm
                  · have : w = vr := Fin.ext (by dsimp [vr]; omega)
                    rw [this]; exact (hc1 j hjr hjlt).symm
              have hjcard : gdeg G j = r + 1 := by
                unfold gdeg; rw [hset]
                have hbij : (Finset.univ.filter (fun w : Fin n => w.val < r + 1)).card =
                    (Finset.univ : Finset (Fin (r + 1))).card :=
                  Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hlt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
                simpa using hbij
              omega
          obtain ⟨u, v, huv, hvr_le, hnuv⟩ := exists_nonadj htail
          obtain ⟨j, hjr, hjlt⟩ := hexj
          by_cases hvr_eq : v.val = r
          · have hv_eq : v = vr := Fin.ext hvr_eq
            subst hv_eq
            have hur : u.val < r := huv
            have huj : G.Adj u j := hc2 u j hur hjr hjlt
            have hur_ne : u ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            let G1 := delE G u j
            have hnuv1 : ¬ G1.Adj u vr := fun h => hnuv h.1
            let G' := addE G1 u vr hur_ne
            have hgdeg' : ∀ x, gdeg G' x + (if x = j then 1 else 0) =
                gdeg G x + (if x = vr then 1 else 0) := by
              intro x
              have h2 := gdeg_addE G1 hur_ne hnuv1 x
              have h1 := gdeg_delE G huj x
              change gdeg G1 x + _ = gdeg G x at h1
              change gdeg G' x = _ at h2
              have huj_ne : u ≠ j := G.ne_of_adj huj
              have hrj_ne : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              by_cases hxu : x = u
              · subst hxu; simp [hur_ne, huj_ne] at h1 h2 ⊢; omega
              · by_cases hxr : x = vr
                · subst hxr; simp [hxu, hrj_ne] at h1 h2 ⊢; omega
                · by_cases hxj : x = j
                  · subst hxj; simp [hxu, hxr] at h1 h2 ⊢; omega
                  · simp [hxu, hxr, hxj] at h1 h2 ⊢; omega
            refine finish G' (fun x => ?_) (fun k hk => ?_) (fun x y hx hy => ?_) ?_
            · have h := hgdeg' x
              by_cases hxr : x = vr
              · subst hxr
                have hrj_ne : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                simp [hrj_ne] at h; omega
              · by_cases hxj : x = j
                · have hjle := hdeg_le j; subst hxj; simp [hxr] at h; omega
                · simp [hxr, hxj] at h; rw [h]; exact hdeg_le x
            · have h := hgdeg' k
              have h1 : k ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              have h2 : k ≠ j := fun h => by have := congrArg Fin.val h; omega
              simp [h1, h2] at h; rw [h, hpref k hk]
            · rintro (⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hind x y hx hy h
              · have := congrArg Fin.val h1; omega
              · have := congrArg Fin.val h2; omega
            · have h := hgdeg' vr
              have hrj_ne : vr ≠ j := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              simp [hrj_ne] at h; omega
          · -- Case 3b: `u < v < r`, `¬ G.Adj u v`, `j > r`, `G.Adj v j`, `G.Adj vr j`
            have hvr' : v.val < r := lt_of_le_of_ne hvr_le hvr_eq
            have hur : u.val < r := lt_trans huv hvr'
            obtain ⟨w, huw, hnrw, hwr⟩ := exists_priv u hur
            have hvj : G.Adj v j := hc2 v j hvr' hjr hjlt
            have hrj : G.Adj vr j := hc1 j hjr hjlt
            have hwj : w ≠ j := fun h => hnrw (h ▸ hrj)
            have hwu : w ≠ u := (G.ne_of_adj huw).symm
            have hwv : w ≠ v := fun h => hnuv (h ▸ huw)
            have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
            have hur_ne : u ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            have hvr_ne : v ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            have huj_ne : u ≠ j := fun h => by have := congrArg Fin.val h; omega
            have hvj_ne : v ≠ j := G.ne_of_adj hvj
            have hrj_ne : vr ≠ j := G.ne_of_adj hrj
            let G1 := delE G u w
            have hvj1 : G1.Adj v j := ⟨hvj, by
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact huv_ne h1.symm
              · exact huj_ne h2.symm⟩
            let G2 := delE G1 v j
            have hnuv2 : ¬ G2.Adj u v := fun h => hnuv h.1.1
            let G3 := addE G2 u v huv_ne
            have hnrw3 : ¬ G3.Adj vr w := by
              rintro (⟨⟨h, _⟩, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hnrw h
              · exact hur_ne h1.symm
              · exact hvr_ne h1.symm
            let G' := addE G3 vr w hwr.symm
            have hgdeg' : ∀ x, gdeg G' x + (if x = j then 1 else 0) =
                gdeg G x + (if x = vr then 1 else 0) := by
              intro x
              have h4 := gdeg_addE G3 hwr.symm hnrw3 x
              have h3 := gdeg_addE G2 huv_ne hnuv2 x
              have h2 := gdeg_delE G1 hvj1 x
              have h1 := gdeg_delE G huw x
              change gdeg G1 x + _ = gdeg G x at h1
              change gdeg G2 x + _ = gdeg G1 x at h2
              change gdeg G3 x = gdeg G2 x + _ at h3
              change gdeg G' x = gdeg G3 x + _ at h4
              by_cases hxu : x = u
              · subst hxu; simp [huv_ne, hur_ne, huj_ne, hwu.symm] at h1 h2 h3 h4 ⊢; omega
              · by_cases hxv : x = v
                · subst hxv; simp [hxu, hvr_ne, hvj_ne, hwv.symm] at h1 h2 h3 h4 ⊢; omega
                · by_cases hxw : x = w
                  · subst hxw; simp [hxu, hxv, hwr, hwj] at h1 h2 h3 h4 ⊢; omega
                  · by_cases hxr : x = vr
                    · subst hxr; simp [hxu, hxv, hxw, hrj_ne] at h1 h2 h3 h4 ⊢; omega
                    · by_cases hxj : x = j
                      · subst hxj; simp [hxu, hxv, hxw, hxr] at h1 h2 h3 h4 ⊢; omega
                      · simp [hxu, hxv, hxw, hxr, hxj] at h1 h2 h3 h4 ⊢; omega
            refine finish G' (fun x => ?_) (fun k hk => ?_) (fun x y hx hy => ?_) ?_
            · have h := hgdeg' x
              by_cases hxr : x = vr
              · subst hxr; simp [hrj_ne] at h; omega
              · by_cases hxj : x = j
                · have hjle := hdeg_le j; subst hxj; simp [hxr] at h; omega
                · simp [hxr, hxj] at h; rw [h]; exact hdeg_le x
            · have h := hgdeg' k
              have h1 : k ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              have h2 : k ≠ j := fun h => by have := congrArg Fin.val h; omega
              simp [h1, h2] at h; rw [h, hpref k hk]
            · rintro ((⟨⟨h, _⟩, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hind x y hx hy h
              · have := congrArg Fin.val h1; omega
              · have := congrArg Fin.val h2; omega
              · have := congrArg Fin.val h1; dsimp [vr] at this; omega
              · have := congrArg Fin.val h2; dsimp [vr] at this; omega
            · have h := hgdeg' vr; simp [hrj_ne] at h; omega
        · -- Case 4: `∀ j > r, gdeg G j = d j`!
          push Not at hexj
          have htail_eq : ∀ j : Fin n, r < j.val → gdeg G j = d j :=
            fun j hj => le_antisymm (hdeg_le j) (hexj j hj)
          have hdef_even : Even (d vr - gdeg G vr) := by
            have hdiff : ∑ i : Fin n, (d i - gdeg G i) = d vr - gdeg G vr := by
              rw [Finset.sum_eq_single vr]
              · intro i _ hne
                rcases lt_or_gt_of_ne (show i.val ≠ vr.val from fun h => hne (Fin.ext h)) with h1 | h2
                · rw [hpref i h1]; simp
                · rw [htail_eq i h2]; simp
              · intro h; exact False.elim (h (Finset.mem_univ _))
            have hadd : ∑ i : Fin n, (d i - gdeg G i) + ∑ i : Fin n, gdeg G i = ∑ i : Fin n, d i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hdeg_le i)
            rw [hdiff] at hadd
            obtain ⟨a, ha⟩ := heg.1
            obtain ⟨b, hb⟩ := even_sum_gdeg G
            exact ⟨a - b, by omega⟩
          have hdef2 : gdeg G vr + 2 ≤ d vr := by
            obtain ⟨m, hm⟩ := hdef_even; omega
          have htail : ∀ j : Fin n, r < j.val → gdeg G j = min (r + 1) (d j) := by
            intro j hjr
            have hjle : gdeg G j ≤ r + 1 := by
              have hsub : Finset.univ.filter (fun w => G.Adj j w) ⊆
                  Finset.univ.filter (fun w : Fin n => w.val < r + 1) := fun w hw => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                by_contra hge; exact hind j w hjr (by omega) hw
              calc gdeg G j ≤ (Finset.univ.filter (fun w : Fin n => w.val < r + 1)).card :=
                    Finset.card_le_card hsub
                _ = r + 1 := by
                  have hbij : (Finset.univ.filter (fun w : Fin n => w.val < r + 1)).card =
                      (Finset.univ : Finset (Fin (r + 1))).card :=
                    Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                      (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                      (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hlt⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
                  simpa using hbij
            rw [htail_eq j hjr] at hjle ⊢; omega
          have case4a : ∀ u : Fin n, u.val < r → ¬ G.Adj u vr → IsGraphic d := by
            intro u hur hnur
            obtain ⟨w, huw, hnrw, hwr⟩ := exists_priv u hur
            have hur_ne : u ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
            have hwu : w ≠ u := (G.ne_of_adj huw).symm
            let G1 := delE G u w
            have hnur1 : ¬ G1.Adj u vr := fun h => hnur h.1
            let G2 := addE G1 u vr hur_ne
            have hnrw2 : ¬ G2.Adj vr w := by
              rintro (⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hnrw h
              · exact hur_ne h1.symm
              · exact hwu h2
            let G' := addE G2 vr w hwr.symm
            have hgdeg' : ∀ x, gdeg G' x = gdeg G x + if x = vr then 2 else 0 := by
              intro x
              have h3 := gdeg_addE G2 hwr.symm hnrw2 x
              have h2 := gdeg_addE G1 hur_ne hnur1 x
              have h1 := gdeg_delE G huw x
              change gdeg G1 x + _ = gdeg G x at h1
              change gdeg G2 x = gdeg G1 x + _ at h2
              change gdeg G' x = gdeg G2 x + _ at h3
              by_cases hxu : x = u
              · subst hxu; simp [hur_ne, hwu.symm] at h1 h2 h3 ⊢; omega
              · by_cases hxw : x = w
                · subst hxw; simp [hxu, hwr] at h1 h2 h3 ⊢; omega
                · by_cases hxr : x = vr
                  · subst hxr; simp [hxu, hxw] at h1 h2 h3 ⊢; omega
                  · simp [hxu, hxw, hxr] at h1 h2 h3 ⊢; omega
            refine finish G' (fun x => ?_) (fun k hk => ?_) (fun x y hx hy => ?_) ?_
            · rw [hgdeg' x]
              by_cases hxr : x = vr
              · subst hxr; simp; omega
              · simp [hxr, hdeg_le x]
            · rw [hgdeg' k]
              have h1 : k ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
              simp [h1, hpref k hk]
            · rintro ((⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hind x y hx hy h
              · have := congrArg Fin.val h1; omega
              · have := congrArg Fin.val h2; omega
              · have := congrArg Fin.val h1; dsimp [vr] at this; omega
              · have := congrArg Fin.val h2; dsimp [vr] at this; omega
            · rw [hgdeg' vr]; simp <;> omega
          obtain ⟨u, v, huv, hvr_le, hnuv⟩ := exists_nonadj htail
          by_cases hvr_eq : v.val = r
          · exact case4a u (by omega) (by have : v = vr := Fin.ext hvr_eq; rwa [← this])
          · have hvr' : v.val < r := lt_of_le_of_ne hvr_le hvr_eq
            have hur : u.val < r := lt_trans huv hvr'
            by_cases hur_adj : G.Adj u vr
            · by_cases hvr_adj : G.Adj v vr
              · -- Case 4b: `u < v < r`, `¬ G.Adj u v`, `G.Adj u vr`, `G.Adj v vr`, `gdeg G vr + 2 ≤ d vr`!
                let Su := Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj vr w ∧ w ≠ vr)
                let Sv := Finset.univ.filter (fun w => G.Adj v w ∧ ¬ G.Adj vr w ∧ w ≠ vr)
                have hSu_card : 2 ≤ Su.card := by
                  have hpart : Finset.univ.filter (fun w => G.Adj u w) ⊆
                      insert vr (Su ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v) := by
                    intro w hw
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_union, Finset.mem_erase, Su] at hw ⊢
                    by_cases hwr : w = vr
                    · exact Or.inl hwr
                    · by_cases hnrw : G.Adj vr w
                      · refine Or.inr (Or.inr ⟨fun hwv => hnuv (hwv ▸ hw),
                          fun hwu => G.loopless.irrefl u (hwu ▸ hw), hnrw⟩)
                      · exact Or.inr (Or.inl ⟨hw, hnrw, hwr⟩)
                  have h1 := Finset.card_le_card hpart
                  have h2 : (insert vr (Su ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v)).card ≤
                      1 + Su.card + (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card := by
                    calc _ ≤ (Su ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card + 1 := Finset.card_insert_le _ _
                      _ ≤ Su.card + (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
                      _ = _ := by omega
                  have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
                  have h3 : (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card =
                      gdeg G vr - 2 := by
                    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
                    · rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur_adj.symm⟩
                    · exact Finset.mem_erase.mpr ⟨huv_ne.symm,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr_adj.symm⟩⟩
                  have hge2 : 2 ≤ gdeg G vr := by
                    have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun w => G.Adj vr w) := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur_adj.symm⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr_adj.symm⟩
                    calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv_ne).symm
                      _ ≤ gdeg G vr := Finset.card_le_card hsub
                  have hdu : d vr ≤ gdeg G u := by rw [hpref u hur]; exact hant (Fin.le_def.mpr (le_of_lt hur))
                  change gdeg G u ≤ _ at h1
                  omega
                have hSv_card : 2 ≤ Sv.card := by
                  have hpart : Finset.univ.filter (fun w => G.Adj v w) ⊆
                      insert vr (Sv ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v) := by
                    intro w hw
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_union, Finset.mem_erase, Sv] at hw ⊢
                    by_cases hwr : w = vr
                    · exact Or.inl hwr
                    · by_cases hnrw : G.Adj vr w
                      · refine Or.inr (Or.inr ⟨fun hwv => G.loopless.irrefl v (hwv ▸ hw),
                          fun hwu => hnuv (hwu ▸ hw.symm), hnrw⟩)
                      · exact Or.inr (Or.inl ⟨hw, hnrw, hwr⟩)
                  have h1 := Finset.card_le_card hpart
                  have h2 : (insert vr (Sv ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v)).card ≤
                      1 + Sv.card + (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card := by
                    calc _ ≤ (Sv ∪ ((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card + 1 := Finset.card_insert_le _ _
                      _ ≤ Sv.card + (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
                      _ = _ := by omega
                  have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
                  have h3 : (((Finset.univ.filter (fun w => G.Adj vr w)).erase u).erase v).card =
                      gdeg G vr - 2 := by
                    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
                    · rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur_adj.symm⟩
                    · exact Finset.mem_erase.mpr ⟨huv_ne.symm,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr_adj.symm⟩⟩
                  have hge2 : 2 ≤ gdeg G vr := by
                    have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun w => G.Adj vr w) := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur_adj.symm⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr_adj.symm⟩
                    calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv_ne).symm
                      _ ≤ gdeg G vr := Finset.card_le_card hsub
                  have hdv : d vr ≤ gdeg G v := by rw [hpref v hvr']; exact hant (Fin.le_def.mpr (le_of_lt hvr'))
                  change gdeg G v ≤ _ at h1
                  omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Su.card)
                have hSv_pos : 0 < (Sv.erase w).card := by
                  have := Finset.card_erase_le (s := Sv) (a := w)
                  by_cases hmem : w ∈ Sv
                  · rw [Finset.card_erase_of_mem hmem]; omega
                  · rw [Finset.erase_eq_of_notMem hmem]; omega
                obtain ⟨z, hz⟩ := Finset.card_pos.mp hSv_pos
                simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                simp only [Sv, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                rcases hw with ⟨huw, hnrw, hwr⟩
                rcases hz with ⟨hzw, hvz, hnrz, hzr⟩
                have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
                have hur_ne : u ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                have hvr_ne : v ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                have hwu : w ≠ u := (G.ne_of_adj huw).symm
                have hwv : w ≠ v := fun h => hnuv (h ▸ huw)
                have hzu : z ≠ u := fun h => hnuv (h ▸ hvz.symm)
                have hzv : z ≠ v := (G.ne_of_adj hvz).symm
                let G1 := delE G u w
                have hvz1 : G1.Adj v z := ⟨hvz, by
                  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact huv_ne h1.symm
                  · exact hzu h2⟩
                let G2 := delE G1 v z
                have hnuv2 : ¬ G2.Adj u v := fun h => hnuv h.1.1
                let G3 := addE G2 u v huv_ne
                have hnrw3 : ¬ G3.Adj vr w := by
                  rintro (⟨⟨h, _⟩, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hnrw h
                  · exact hur_ne h1.symm
                  · exact hvr_ne h1.symm
                let G4 := addE G3 vr w hwr.symm
                have hnrz4 : ¬ G4.Adj vr z := by
                  rintro ((⟨⟨h, _⟩, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩ | ⟨h1, _⟩)
                  · exact hnrz h
                  · exact hur_ne h1.symm
                  · exact hvr_ne h1.symm
                  · exact hzw h2
                  · exact hwr h1.symm
                let G' := addE G4 vr z hzr.symm
                have hgdeg' : ∀ x, gdeg G' x = gdeg G x + if x = vr then 2 else 0 := by
                  intro x
                  have h5 := gdeg_addE G4 hzr.symm hnrz4 x
                  have h4 := gdeg_addE G3 hwr.symm hnrw3 x
                  have h3 := gdeg_addE G2 huv_ne hnuv2 x
                  have h2 := gdeg_delE G1 hvz1 x
                  have h1 := gdeg_delE G huw x
                  change gdeg G1 x + _ = gdeg G x at h1; change gdeg G2 x + _ = gdeg G1 x at h2
                  change gdeg G3 x = _ at h3; change gdeg G4 x = _ at h4
                  change gdeg G' x = _ at h5
                  by_cases hxu : x = u
                  · subst hxu; simp [huv_ne, hur_ne, hwu.symm, hzu.symm] at h1 h2 h3 h4 h5 ⊢; omega
                  · by_cases hxv : x = v
                    · subst hxv; simp [hxu, hvr_ne, hwv.symm, hzv.symm] at h1 h2 h3 h4 h5 ⊢; omega
                    · by_cases hxw : x = w
                      · subst hxw; simp [hxu, hxv, hwr, hzw.symm] at h1 h2 h3 h4 h5 ⊢; omega
                      · by_cases hxz : x = z
                        · subst hxz; simp [hxu, hxv, hxw, hzr] at h1 h2 h3 h4 h5 ⊢; omega
                        · by_cases hxr : x = vr
                          · subst hxr; simp [hxu, hxv, hxw, hxz] at h1 h2 h3 h4 h5 ⊢; omega
                          · simp [hxu, hxv, hxw, hxz, hxr] at h1 h2 h3 h4 h5 ⊢; omega
                refine finish G' (fun x => ?_) (fun k hk => ?_) (fun x y hx hy => ?_) ?_
                · rw [hgdeg' x]
                  by_cases hxr : x = vr
                  · subst hxr; simp; omega
                  · simp [hxr, hdeg_le x]
                · rw [hgdeg' k]
                  have h1 : k ≠ vr := fun h => by have := congrArg Fin.val h; dsimp [vr] at this; omega
                  simp [h1, hpref k hk]
                · rintro (((⟨⟨h, _⟩, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact hind x y hx hy h
                  · have := congrArg Fin.val h1; omega
                  · have := congrArg Fin.val h2; omega
                  · have := congrArg Fin.val h1; dsimp [vr] at this; omega
                  · have := congrArg Fin.val h2; dsimp [vr] at this; omega
                  · have := congrArg Fin.val h1; dsimp [vr] at this; omega
                  · have := congrArg Fin.val h2; dsimp [vr] at this; omega
                · rw [hgdeg' vr]; simp <;> omega
              · exact case4a v hvr' hvr_adj
            · exact case4a u hur hur_adj
    have hinit : Valid ⊥ 0 := ⟨Nat.zero_le n, fun v => by simp [gdeg], fun i hi => by omega,
      fun _ _ _ _ h => h⟩
    exact hstep (n * (n + 1)) ⊥ 0 hinit (Nat.sub_le _ _)

  exact isGraphic_of_egCond hs he

/- At the last tight cut the residual core is an interval. An upward
transfer inside a common degree block, or between consecutive singletons,
is possible in both lists if the cores overlap in at least two vertices. -/
set_option maxHeartbeats 24000000 in
lemma extremal (h₁ : H1) (h₂ : H2) {m l : ℕ} (he : Even m) (hl : 0 < l)
    (s : Fin m → ℕ) :
    let adm := fun s : Fin m → ℕ =>
      (∀ i, s i + l ≤ m - 1) ∧ IsGraphic s ∧ IsGraphic (fun i => s i + l)
    adm s → Antitone s →
    (∀ i j : Fin m, i < j → s i + 1 + l ≤ m - 1 → 0 < s j →
      ¬ adm (fun z => if z = i then s i + 1 else if z = j then s j - 1 else s z)) →
    ∃ R : SimpleGraph (Fin m), IsRealization R s ∧ HasDisjointOneFactors Rᶜ l := by
  let IsGood {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    ∃ R : SimpleGraph (Fin n), IsRealization R r ∧ HasDisjointOneFactors Rᶜ k

  have isGood_iff_exists_realization {n k : ℕ} {r : Fin n → ℕ} :
      IsGood r k ↔ ∃ G : SimpleGraph (Fin n), IsRealization G (fun i => r i + k) ∧
        HasDisjointOneFactors G k := by
    constructor
    · rintro ⟨R, hR, M, hM, hD⟩
      let F : SimpleGraph (Fin n) := ⨆ i : Fin k, M i
      let G : SimpleGraph (Fin n) := R ⊔ F
      refine ⟨G, ?_, M, fun i => ⟨le_trans (le_iSup M i) le_sup_right, (hM i).2⟩, hD⟩
      intro v
      have hdisj_RF : Disjoint (R.neighborSet v) (F.neighborSet v) := by
        rw [Set.disjoint_left]
        intro w hRw hFw
        change (⨆ i : Fin k, M i).Adj v w at hFw
        rw [SimpleGraph.iSup_adj] at hFw
        obtain ⟨i, hi⟩ := hFw
        exact ((R.compl_adj v w).mp ((hM i).1 hi)).2 hRw
      have hGnbhd : G.neighborSet v = R.neighborSet v ∪ F.neighborSet v := by
        ext w; simp [G]
      have hFcard : (F.neighborSet v).ncard = k := by
        choose a ha hu using fun i => (hM i).2 v
        have hset : F.neighborSet v = ↑(Finset.univ.image a) := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, F, SimpleGraph.iSup_adj, Finset.coe_image,
            Finset.coe_univ, Set.image_univ, Set.mem_range]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨i, (hu i w hi).symm⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, ha i⟩
        have hinj : Function.Injective a := by
          intro i j heq
          by_contra hne
          exact SimpleGraph.disjoint_left.mp (hD hne) v (a i) (ha i) (heq.symm ▸ ha j)
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
      rw [hGnbhd, Set.ncard_union_eq hdisj_RF (Set.toFinite _) (Set.toFinite _), hR v, hFcard]
    · rintro ⟨G, hG, M, hM, hD⟩
      let F : SimpleGraph (Fin n) := ⨆ i : Fin k, M i
      let R : SimpleGraph (Fin n) := G \ F
      refine ⟨R, ?_, M, ?_, hD⟩
      · intro v
        have hFleG : F ≤ G := iSup_le fun i => (hM i).1
        have hsub : F.neighborSet v ⊆ G.neighborSet v := fun w hw => hFleG hw
        have hRnbhd : R.neighborSet v = G.neighborSet v \ F.neighborSet v := by
          ext w; simp [R]
        have hFcard : (F.neighborSet v).ncard = k := by
          choose a ha hu using fun i => (hM i).2 v
          have hset : F.neighborSet v = ↑(Finset.univ.image a) := by
            ext w
            simp only [SimpleGraph.mem_neighborSet, F, SimpleGraph.iSup_adj, Finset.coe_image,
              Finset.coe_univ, Set.image_univ, Set.mem_range]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, (hu i w hi).symm⟩
            · rintro ⟨i, rfl⟩; exact ⟨i, ha i⟩
          have hinj : Function.Injective a := by
            intro i j heq
            by_contra hne
            exact SimpleGraph.disjoint_left.mp (hD hne) v (a i) (ha i) (heq.symm ▸ ha j)
          rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
            Finset.card_univ, Fintype.card_fin]
        have hGv : (G.neighborSet v).ncard = r v + k := hG v
        rw [hRnbhd, Set.ncard_sdiff hsub (Set.toFinite _), hGv, hFcard]
        omega
      · intro i
        refine ⟨fun x y hxy => ?_, (hM i).2⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hxy.ne, fun hR => hR.2 ?_⟩
        change (⨆ j : Fin k, M j).Adj x y
        rw [SimpleGraph.iSup_adj]
        exact ⟨i, hxy⟩

  have isGood_compl {n k : ℕ} {r : Fin n → ℕ} (hle : ∀ i, r i + k ≤ n - 1) :
      IsGood r k ↔ IsGood (fun i => n - 1 - k - r i) k := by
    have h1 : ∀ r' : Fin n → ℕ, (∀ i, r' i + k ≤ n - 1) →
        IsGood r' k → IsGood (fun i => n - 1 - k - r' i) k := by
      intro r' hle' hgood
      rw [isGood_iff_exists_realization] at hgood
      obtain ⟨G, hG, hF⟩ := hgood
      refine ⟨Gᶜ, ?_, ?_⟩
      · intro i
        have hc := isRealization_compl hG i
        have := hle' i
        simp only at hc ⊢
        omega
      · simpa [compl_compl] using hF
    refine ⟨h1 r hle, fun h => ?_⟩
    have h2 := h1 (fun i => n - 1 - k - r i) (fun i => by have := hle i; omega) h
    convert h2 using 1
    ext i; have := hle i; omega

  have isGood_comp_equiv {n k : ℕ} {r : Fin n → ℕ} (e : Fin n ≃ Fin n) :
      IsGood (r ∘ e) k ↔ IsGood r k := by
    have fwd : ∀ (r' : Fin n → ℕ) (e' : Fin n ≃ Fin n), IsGood r' k → IsGood (r' ∘ e') k := by
      rintro r' e' ⟨R, hR, M, hM, hD⟩
      refine ⟨R.comap e', isRealization_comap hR e', fun i => (M i).comap e', ?_, ?_⟩
      · intro i
        refine ⟨fun x y hxy => ?_, fun v => ?_⟩
        · have h := (hM i).1 hxy
          rw [SimpleGraph.compl_adj] at h ⊢
          exact ⟨fun heq => h.1 (congrArg e' heq), h.2⟩
        · obtain ⟨w, hw, huniq⟩ := (hM i).2 (e' v)
          refine ⟨e'.symm w, by simpa using hw, fun w' hw' => ?_⟩
          have heq := huniq (e' w') hw'
          exact e'.injective (by simpa using heq)
      · intro i j hij
        rw [SimpleGraph.disjoint_left]
        intro x y h1 h2
        exact SimpleGraph.disjoint_left.mp (hD hij) (e' x) (e' y) h1 h2
    refine ⟨fun h => ?_, fwd r e⟩
    have h' := fwd (r ∘ e) e.symm h
    convert h' using 1; ext i; simp

  let IsAdmissible {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    (∀ i, r i + k ≤ n - 1) ∧ IsGraphic r ∧ IsGraphic (fun i => r i + k)

  let IsMaximalAdmissible {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    IsAdmissible r k ∧ Antitone r ∧
    ∀ i j : Fin n, i < j → r i + 1 + k ≤ n - 1 → 0 < r j →
      ¬ IsAdmissible (fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z) k

  let gdeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card

  have gdeg_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
      gdeg G v = (G.neighborSet v).ncard := by
    unfold gdeg
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp [SimpleGraph.mem_neighborSet]

  have isRealization_iff_gdeg {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) :
      IsRealization G d ↔ ∀ v : Fin n, gdeg G v = d v := by
    simp only [IsRealization, gdeg_eq_ncard]

  have even_sum_gdeg {n : ℕ} (G : SimpleGraph (Fin n)) :
      Even (∑ v : Fin n, gdeg G v) := by
    have hdeg (v : Fin n) : gdeg G v = G.degree v := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp_rw [hdeg]
    rw [G.sum_degrees_eq_twice_card_edges, two_mul]
    exact ⟨_, rfl⟩

  let EGCond {n : ℕ} (d : Fin n → ℕ) : Prop :=
    Even (∑ i : Fin n, d i) ∧
    ∀ t : ℕ, t ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), d i ≤
        t * (t - 1) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val), min t (d j)

  have egCond_of_isRealization {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
      (hG : IsRealization G d) : EGCond d := by
    have hd : ∀ v, gdeg G v = d v := (isRealization_iff_gdeg G d).mp hG
    refine ⟨?_, fun t ht => ?_⟩
    · simpa [hd] using even_sum_gdeg G
    · let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < t)
      let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => t ≤ j.val)
      have hAcard : A.card = t := by
        have hbij : A.card = (Finset.univ : Finset (Fin t)).card :=
          Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt ht⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
        simpa using hbij
      have hsplit : ∀ u ∈ A,
          d u = (A.filter (fun w => G.Adj u w)).card + (B.filter (fun w => G.Adj u w)).card := by
        intro u _
        rw [← hd u]; unfold gdeg
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hw : w.val < t <;> simp [hw, Nat.not_lt.mp]
        · exact Finset.disjoint_left.mpr fun w h1 h2 => by
            simp only [A, B, Finset.mem_filter] at h1 h2; omega
      calc ∑ u ∈ A, d u
          = ∑ u ∈ A, ((A.filter (fun w => G.Adj u w)).card +
              (B.filter (fun w => G.Adj u w)).card) := Finset.sum_congr rfl hsplit
        _ = ∑ u ∈ A, (A.filter (fun w => G.Adj u w)).card +
            ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card := Finset.sum_add_distrib
        _ ≤ t * (t - 1) + ∑ v ∈ B, min t (d v) := by
            apply Nat.add_le_add
            · calc ∑ u ∈ A, (A.filter (fun w => G.Adj u w)).card
                  ≤ ∑ _u ∈ A, (t - 1) := Finset.sum_le_sum fun u hu => by
                    have hsub : A.filter (fun w => G.Adj u w) ⊆ A.erase u := fun w hw => by
                      simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
                      exact ⟨fun heq => G.loopless.irrefl u (heq ▸ hw.2), hw.1⟩
                    calc (A.filter (fun w => G.Adj u w)).card
                        ≤ (A.erase u).card := Finset.card_le_card hsub
                      _ = A.card - 1 := Finset.card_erase_of_mem hu
                      _ = t - 1 := by rw [hAcard]
                _ = t * (t - 1) := by simp [hAcard]
            · have hswap : ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card =
                  ∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card := by
                simp only [Finset.card_filter]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
                by_cases h : G.Adj u v
                · simp [h, h.symm]
                · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
                  simp [h, h']
              rw [hswap]
              refine Finset.sum_le_sum fun v _ => le_min ?_ ?_
              · calc (A.filter (fun u => G.Adj v u)).card ≤ A.card := Finset.card_filter_le _ _
                  _ = t := hAcard
              · rw [← hd v]; unfold gdeg
                exact Finset.card_le_card fun u hu => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2

  have egCond_of_isGraphic {n : ℕ} {d : Fin n → ℕ} (h : IsGraphic d) : EGCond d := by
    obtain ⟨G, hG⟩ := h; exact egCond_of_isRealization hG

  have isGraphic_of_egCond {n : ℕ} {d : Fin n → ℕ} (hant : Antitone d)
      (heg : EGCond d) : IsGraphic d := graphicality hant heg

  let egLhs {n : ℕ} (d : Fin n → ℕ) (t : ℕ) : ℕ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), d i

  let egRhs {n : ℕ} (d : Fin n → ℕ) (t : ℕ) : ℕ :=
    t * (t - 1) + ∑ j ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val), min t (d j)

  let egSlack {n : ℕ} (d : Fin n → ℕ) (t : ℕ) : ℕ :=
    egRhs d t - egLhs d t

  have egSlack_zero {n : ℕ} (d : Fin n → ℕ) : egSlack d 0 = 0 := by
    simp [egSlack, egRhs, egLhs]

  let tStar {n : ℕ} (d : Fin n → ℕ) : ℕ :=
    ((Finset.range (n + 1)).filter (fun t => egSlack d t = 0)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), egSlack_zero d⟩⟩

  have tStar_le {n : ℕ} (d : Fin n → ℕ) : tStar d ≤ n := by
    have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter (fun t => egSlack d t = 0))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), egSlack_zero d⟩⟩
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

  have egSlack_tStar {n : ℕ} (d : Fin n → ℕ) : egSlack d (tStar d) = 0 := by
    have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter (fun t => egSlack d t = 0))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), egSlack_zero d⟩⟩
    exact (Finset.mem_filter.mp hmem).2

  have egSlack_pos_of_gt_tStar {n : ℕ} (d : Fin n → ℕ) {t : ℕ} (ht1 : tStar d < t) (ht2 : t ≤ n) :
      0 < egSlack d t := by
    by_contra h
    have h0 : egSlack d t = 0 := by omega
    have hle : t ≤ tStar d := Finset.le_max' _ t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht2), h0⟩)
    omega

  let tyshCore {n : ℕ} (d : Fin n → ℕ) : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => tStar d ≤ i.val ∧ tStar d < d i)

  have tyshkevich_forced_structure {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
      (hG : IsRealization G d) {t : ℕ} (ht : t ≤ n) (hslack : egSlack d t = 0) :
      (∀ u v : Fin n, u.val < t → v.val < t → u ≠ v → G.Adj u v) ∧
      (∀ u v : Fin n, u.val < t → t ≤ v.val → t ≤ d v → G.Adj u v) ∧
      (∀ v w : Fin n, t ≤ v.val → d v ≤ t → G.Adj v w → w.val < t) := by
    have hd : ∀ v, gdeg G v = d v := (isRealization_iff_gdeg G d).mp hG
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < t)
    let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => t ≤ j.val)
    have hAcard : A.card = t := by
      have hbij : A.card = (Finset.univ : Finset (Fin t)).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt ht⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
      simpa using hbij
    have hsplit : ∑ u ∈ A, d u =
        ∑ u ∈ A, (A.filter (fun w => G.Adj u w)).card +
        ∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card := by
      have h1 : ∀ u ∈ A, d u =
          (A.filter (fun w => G.Adj u w)).card + (B.filter (fun w => G.Adj u w)).card := by
        intro u _; rw [← hd u]; unfold gdeg
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hw : w.val < t <;> simp [hw, Nat.not_lt.mp]
        · exact Finset.disjoint_left.mpr fun w h1 h2 => by
            simp only [A, B, Finset.mem_filter] at h1 h2; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        simp [h, h']
    have hleA : ∀ u ∈ A, (A.filter (fun w => G.Adj u w)).card ≤ t - 1 := fun u hu => by
      have hsub : A.filter (fun w => G.Adj u w) ⊆ A.erase u := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
        exact ⟨fun heq => G.loopless.irrefl u (heq ▸ hw.2), hw.1⟩
      calc (A.filter (fun w => G.Adj u w)).card ≤ (A.erase u).card := Finset.card_le_card hsub
        _ = A.card - 1 := Finset.card_erase_of_mem hu
        _ = t - 1 := by rw [hAcard]
    have hleB : ∀ v ∈ B, (A.filter (fun u => G.Adj v u)).card ≤ min t (d v) := fun v _ => by
      refine le_min ((Finset.card_filter_le _ _).trans (by rw [hAcard])) ?_
      rw [← hd v]; unfold gdeg
      exact Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
    have hsumA_le : ∑ u ∈ A, (A.filter (fun w => G.Adj u w)).card ≤ t * (t - 1) := by
      calc _ ≤ ∑ _u ∈ A, (t - 1) := Finset.sum_le_sum hleA
        _ = t * (t - 1) := by simp [hAcard]
    have hsumB_le : ∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card ≤ ∑ v ∈ B, min t (d v) :=
      Finset.sum_le_sum hleB
    have heg : egLhs d t ≤ egRhs d t := (egCond_of_isRealization hG).2 t ht
    have heq : egLhs d t = egRhs d t := by unfold egSlack at hslack; omega
    change ∑ u ∈ A, d u = t * (t - 1) + ∑ v ∈ B, min t (d v) at heq
    have heqA : ∑ u ∈ A, (A.filter (fun w => G.Adj u w)).card = ∑ _u ∈ A, (t - 1) := by
      have : ∑ _u ∈ A, (t - 1) = t * (t - 1) := by simp [hAcard]
      omega
    have heqB : ∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card = ∑ v ∈ B, min t (d v) := by omega
    have hallA : ∀ u ∈ A, (A.filter (fun w => G.Adj u w)).card = t - 1 := by
      intro u hu
      by_contra hne
      have hlt : (A.filter (fun w => G.Adj u w)).card < t - 1 := lt_of_le_of_ne (hleA u hu) hne
      have := Finset.sum_lt_sum hleA ⟨u, hu, hlt⟩
      omega
    have hallB : ∀ v ∈ B, (A.filter (fun u => G.Adj v u)).card = min t (d v) := by
      intro v hv
      by_contra hne
      have hlt : (A.filter (fun u => G.Adj v u)).card < min t (d v) := lt_of_le_of_ne (hleB v hv) hne
      have := Finset.sum_lt_sum hleB ⟨v, hv, hlt⟩
      omega
    refine ⟨fun u v hu hv huv => ?_, fun u v hu hv hdv => ?_, fun v w hv hdv hvw => ?_⟩
    · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hsub : A.filter (fun w => G.Adj u w) ⊆ A.erase u := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
        exact ⟨fun heq => G.loopless.irrefl u (heq ▸ hw.2), hw.1⟩
      have hcard_eq : (A.filter (fun w => G.Adj u w)).card = (A.erase u).card := by
        rw [hallA u huA, Finset.card_erase_of_mem huA, hAcard]
      have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hv_mem : v ∈ A.filter (fun w => G.Adj u w) := by
        rw [hset_eq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      exact (Finset.mem_filter.mp hv_mem).2
    · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hcard_eq : (A.filter (fun x => G.Adj v x)).card = A.card := by
        rw [hallB v hvB, hAcard, min_eq_left hdv]
      have hset_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (le_of_eq hcard_eq.symm)
      have hu_mem : u ∈ A.filter (fun x => G.Adj v x) := by
        rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      exact (Finset.mem_filter.mp hu_mem).2.symm
    · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hsub : A.filter (fun x => G.Adj v x) ⊆ Finset.univ.filter (fun x => G.Adj v x) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcard_eq : (A.filter (fun x => G.Adj v x)).card =
          (Finset.univ.filter (fun x => G.Adj v x)).card := by
        change (A.filter (fun x => G.Adj v x)).card = gdeg G v
        rw [hallB v hvB, hd v, min_eq_right hdv]
      have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hw_mem : w ∈ A.filter (fun x => G.Adj v x) := by
        rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw_mem).1).2

  have split_of_tyshCore_empty {n : ℕ} {d : Fin n → ℕ}
      (hgr : IsGraphic d) (hempty : tyshCore d = ∅) :
      let K := Finset.univ.filter (fun i : Fin n => i.val < tStar d)
      ∑ u ∈ K, d u = K.card * (K.card - 1) + ∑ v ∈ Finset.univ \ K, d v := by
    intro K
    have ht : tStar d ≤ n := tStar_le d
    have hKcard : K.card = tStar d := by
      have hbij : K.card = (Finset.univ : Finset (Fin (tStar d))).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt ht⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
      simpa using hbij
    have heg : egLhs d (tStar d) ≤ egRhs d (tStar d) := (egCond_of_isGraphic hgr).2 (tStar d) ht
    have hslack := egSlack_tStar d
    have heq : egLhs d (tStar d) = egRhs d (tStar d) := by unfold egSlack at hslack; omega
    have hcompl : Finset.univ \ K = Finset.univ.filter (fun j : Fin n => tStar d ≤ j.val) := by
      ext j; simp [K, Nat.not_lt]
    rw [hKcard, hcompl]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin n => tStar d ≤ j.val), min (tStar d) (d j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => tStar d ≤ j.val), d j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjge : tStar d ≤ j.val := (Finset.mem_filter.mp hj).2
      have hnot : j ∉ tyshCore d := by rw [hempty]; exact Finset.notMem_empty j
      have hle : d j ≤ tStar d := by
        simp only [tyshCore, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        exact hnot hjge
      exact min_eq_right hle
    simpa [egLhs, egRhs, K, htail] using heq

  have two_le_card_tyshCore {n : ℕ} {d : Fin n → ℕ} (hgr : IsGraphic d)
      (hne : (tyshCore d).Nonempty) : 2 ≤ (tyshCore d).card := by
    obtain ⟨G, hG⟩ := hgr
    obtain ⟨v, hv⟩ := hne
    have htv := Finset.mem_filter.mp hv
    rcases htv with ⟨_, htv_ge, hdv_gt⟩
    have hstruct := tyshkevich_forced_structure hG (tStar_le d) (egSlack_tStar d)
    have hd : ∀ x, gdeg G x = d x := (isRealization_iff_gdeg G d).mp hG
    have hAcard : (Finset.univ.filter (fun w : Fin n => w.val < tStar d)).card = tStar d := by
      have hbij : (Finset.univ.filter (fun w : Fin n => w.val < tStar d)).card =
          (Finset.univ : Finset (Fin (tStar d))).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (tStar_le d)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
      simpa using hbij
    have hex : ∃ w : Fin n, G.Adj v w ∧ tStar d ≤ w.val := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.filter (fun w => G.Adj v w) ⊆
          Finset.univ.filter (fun w : Fin n => w.val < tStar d) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall w (Finset.mem_filter.mp hw).2⟩
      have hle := Finset.card_le_card hsub
      change gdeg G v ≤ _ at hle
      rw [hd v, hAcard] at hle; omega
    obtain ⟨w, hvw, hwge⟩ := hex
    have hw_core : w ∈ tyshCore d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwge, ?_⟩
      by_contra hle
      have hlt := hstruct.2.2 w v hwge (Nat.not_lt.mp hle) hvw.symm
      omega
    have hne_vw : v ≠ w := G.ne_of_adj hvw
    have hsub : ({v, w} : Finset (Fin n)) ⊆ tyshCore d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({v, w} : Finset (Fin n)).card := (Finset.card_pair hne_vw).symm
      _ ≤ (tyshCore d).card := Finset.card_le_card hsub

  have lt_of_mem_tyshCore_of_lt_tStar {n : ℕ} {d : Fin n → ℕ}
      (hant : Antitone d) (hgr : IsGraphic d)
      {u v : Fin n} (hu : u.val < tStar d) (hv : v ∈ tyshCore d) : d v < d u := by
    obtain ⟨G, hG⟩ := hgr
    have hstruct := tyshkevich_forced_structure hG (tStar_le d) (egSlack_tStar d)
    have hd : ∀ x, gdeg G x = d x := (isRealization_iff_gdeg G d).mp hG
    have hv_mem := (Finset.mem_filter.mp hv).2
    have hle : d v ≤ d u := hant (Fin.le_def.mpr (by omega))
    by_contra hge
    have heq : d v = d u := by omega
    let A := Finset.univ.filter (fun x : Fin n => x.val < tStar d)
    let C := tyshCore d
    have hAcard : A.card = tStar d := by
      have hbij : A.card = (Finset.univ : Finset (Fin (tStar d))).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (tStar_le d)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
      simpa using hbij
    have hdis : Disjoint A C := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hu_nbrs : (A.erase u) ∪ C ⊆ Finset.univ.filter (fun w => G.Adj u w) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, A, C, tyshCore] at hw ⊢
      rcases hw with ⟨hwu, hwt⟩ | ⟨hwt, hdw⟩
      · exact hstruct.1 u w hu hwt hwu.symm
      · exact hstruct.2.1 u w hu hwt (le_of_lt hdw)
    have hdu_ge : (tStar d - 1) + C.card ≤ d u := by
      have h1 := Finset.card_le_card hu_nbrs
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdis),
        Finset.card_erase_of_mem (show u ∈ A from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), hAcard] at h1
      change _ ≤ gdeg G u at h1; rwa [hd u] at h1
    have hv_nbrs : Finset.univ.filter (fun w => G.Adj v w) ⊆ A ∪ (C.erase v) := by
      intro w hw
      have hvw := (Finset.mem_filter.mp hw).2
      by_cases hwt : w.val < tStar d
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hwt, ?_⟩⟩)
        by_contra hdw
        have := hstruct.2.2 w v (Nat.not_lt.mp hwt) (Nat.not_lt.mp hdw) hvw.symm
        omega
    have hdv_le : d v ≤ tStar d + (C.card - 1) := by
      have h1 := Finset.card_le_card hv_nbrs
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis),
        Finset.card_erase_of_mem hv, hAcard] at h1
      change gdeg G v ≤ _ at h1; rwa [hd v] at h1
    have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨v, hv⟩
    have htpos : 0 < tStar d := by omega
    have hdv_eq : d v = tStar d + C.card - 1 := by omega
    have ht_lt_n : tStar d < n := lt_of_le_of_lt hv_mem.1 v.isLt
    let v0 : Fin n := ⟨tStar d, ht_lt_n⟩
    have hdv0_ge : d v ≤ d v0 := hant (Fin.le_def.mpr hv_mem.1)
    have hdv0_le : d v0 ≤ d u := hant (Fin.le_def.mpr (le_of_lt hu))
    have hdv0_eq : d v0 = tStar d + C.card - 1 := by omega
    have heg_t := egSlack_tStar d
    have hle_t : egLhs d (tStar d) ≤ egRhs d (tStar d) := (egCond_of_isRealization hG).2 (tStar d) (tStar_le d)
    have heq_t : egLhs d (tStar d) = egRhs d (tStar d) := by unfold egSlack at heg_t; omega
    have hpos_t1 : 0 < egSlack d (tStar d + 1) := egSlack_pos_of_gt_tStar d (Nat.lt_succ_self _) ht_lt_n
    have hlhs1 : egLhs d (tStar d + 1) = egLhs d (tStar d) + d v0 := by
      unfold egLhs
      have hset : Finset.univ.filter (fun i : Fin n => i.val < tStar d + 1) =
          insert v0 (Finset.univ.filter (fun i : Fin n => i.val < tStar d)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, v0]
        omega
      rw [hset, Finset.sum_insert (by simp [v0]), add_comm]
    have hv0_mem : v0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, by omega⟩
    have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => tStar d + 1 ≤ j.val), min (tStar d + 1) (d j) +
        tStar d =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => tStar d ≤ j.val), min (tStar d) (d j) + (C.card - 1) := by
      let T0 := Finset.univ.filter (fun j : Fin n => tStar d ≤ j.val)
      let T1 := Finset.univ.filter (fun j : Fin n => tStar d + 1 ≤ j.val)
      have hT0 : T0 = insert v0 T1 := by
        ext j; simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, v0]
        omega
      have hv0_not : v0 ∉ T1 := by simp [T1, v0]
      change ∑ j ∈ T1, min (tStar d + 1) (d j) + tStar d = ∑ j ∈ T0, min (tStar d) (d j) + (C.card - 1)
      rw [hT0, Finset.sum_insert hv0_not]
      have hmin_v0 : min (tStar d) (d v0) = tStar d := min_eq_left (by omega)
      rw [hmin_v0]
      have hdiff : ∑ j ∈ T1, min (tStar d + 1) (d j) =
          ∑ j ∈ T1, (min (tStar d) (d j) + if tStar d < d j then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => by by_cases h : tStar d < d j <;> simp [h] <;> omega
      rw [hdiff, Finset.sum_add_distrib]
      have hcnt : ∑ j ∈ T1, (if tStar d < d j then 1 else 0) = C.card - 1 := by
        rw [← Finset.card_filter]
        have hfilt : T1.filter (fun j => tStar d < d j) = C.erase v0 := by
          ext j; simp only [T1, C, tyshCore, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq, Fin.ext_iff, v0]
          omega
        rw [hfilt, Finset.card_erase_of_mem hv0_mem]
      rw [hcnt]; omega
    have hrhs1 : egRhs d (tStar d + 1) = egRhs d (tStar d) + (tStar d + C.card - 1) := by
      unfold egRhs
      have hmul : (tStar d + 1) * (tStar d + 1 - 1) = tStar d * (tStar d - 1) + 2 * tStar d := by
        cases h : tStar d with
        | zero => omega
        | succ m => simp; ring
      omega
    unfold egSlack at hpos_t1
    omega

  have core_block_transfer {n : ℕ} {d : Fin n → ℕ}
      (hant : Antitone d) (hgr : IsGraphic d)
      {a b : Fin n} (hab : a < b)
      (ha_core : a ∈ tyshCore d) (hb_core : b ∈ tyshCore d)
      (ha_first : ∀ i : Fin n, i < a → d a < d i)
      (hb_last : ∀ j : Fin n, b < j → d j < d b)
      (hmid : ∀ j : Fin n, a.val < j.val → j.val ≤ b.val → d j = d b) :
      IsGraphic (fun z => if z = a then d a + 1 else if z = b then d b - 1 else d z) := by
    let d' : Fin n → ℕ := fun z => if z = a then d a + 1 else if z = b then d b - 1 else d z
    have hne : a ≠ b := ne_of_lt hab
    have ha_mem := (Finset.mem_filter.mp ha_core).2
    have hb_mem := (Finset.mem_filter.mp hb_core).2
    have hdb_pos : 0 < d b := by omega
    have hant' : Antitone d' := by
      intro x y hxy
      by_cases heq : x = y
      · subst heq; exact le_refl _
      have hlt : x < y := lt_of_le_of_ne hxy heq
      dsimp only [d']
      by_cases hxa : x = a
      · have hya : y ≠ a := ne_of_gt (hxa ▸ hlt)
        by_cases hyb : y = b
        · rw [hxa, hyb]; simp [hne.symm]; have := hant (le_of_lt (hxa ▸ hyb ▸ hlt)); omega
        · rw [hxa]; simp [hya, hyb]; have := hant (le_of_lt (hxa ▸ hlt)); omega
      · by_cases hxb : x = b
        · have hya : y ≠ a := ne_of_gt (lt_trans hab (hxb ▸ hlt))
          have hyb : y ≠ b := ne_of_gt (hxb ▸ hlt)
          rw [hxb]; simp [hne.symm, hya, hyb]; have := hb_last y (hxb ▸ hlt); omega
        · by_cases hya : y = a
          · rw [hya]; simp [hxa, hxb]; have := ha_first x (hya ▸ hlt); omega
          · by_cases hyb : y = b
            · rw [hyb]; simp [hxa, hxb, hne.symm]; have := hant (le_of_lt (hyb ▸ hlt)); omega
            · simp [hxa, hxb, hya, hyb]; exact hant (le_of_lt hlt)
    apply isGraphic_of_egCond hant'
    have heg := egCond_of_isGraphic hgr
    refine ⟨?_, fun t ht => ?_⟩
    · -- Sum unchanged, hence still even!
      have hsum : ∑ z : Fin n, d' z = ∑ z : Fin n, d z := by
        have ha_m : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
        have hb_m : b ∈ (Finset.univ.erase a) := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ ha_m, ← Finset.add_sum_erase _ _ hb_m]
        conv_rhs => rw [← Finset.add_sum_erase _ _ ha_m, ← Finset.add_sum_erase _ _ hb_m]
        have hrest : ∑ z ∈ (Finset.univ.erase a).erase b, d' z =
            ∑ z ∈ (Finset.univ.erase a).erase b, d z := Finset.sum_congr rfl fun z hz => by
          have hzb := (Finset.mem_erase.mp hz).1
          have hza := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [d', hza, hzb]
        rw [hrest]; simp [d', hne.symm]; omega
      rw [hsum]; exact heg.1
    · -- Erdős–Gallai inequality at `t ≤ n`: split into 3 regimes!
      change egLhs d' t ≤ egRhs d' t
      have hle_t : egLhs d t ≤ egRhs d t := heg.2 t ht
      by_cases ht1 : t ≤ a.val
      · -- Regime 1: `t ≤ a.val` (both `a, b` in tail `≥ t`)
        have hlhs : egLhs d' t = egLhs d t := Finset.sum_congr rfl fun z hz => by
          have hzt := (Finset.mem_filter.mp hz).2
          have hza : z ≠ a := fun h => by subst h; omega
          have hzb : z ≠ b := fun h => by subst h; have := Fin.lt_def.mp hab; omega
          simp [d', hza, hzb]
        have ha_in : a ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
        have hb_in : b ∈ (Finset.univ.filter (fun j : Fin n => t ≤ j.val)).erase a :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans ht1 (le_of_lt (Fin.lt_def.mp hab))⟩⟩
        have hrhs_diff : egRhs d' t + min t (d a) + min t (d b) =
            egRhs d t + min t (d a + 1) + min t (d b - 1) := by
          unfold egRhs
          rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
          conv_rhs => rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
          have hrest : ∑ j ∈ ((Finset.univ.filter (fun j : Fin n => t ≤ j.val)).erase a).erase b, min t (d' j) =
              ∑ j ∈ ((Finset.univ.filter (fun j : Fin n => t ≤ j.val)).erase a).erase b, min t (d j) :=
            Finset.sum_congr rfl fun j hj => by
              have hjb := (Finset.mem_erase.mp hj).1
              have hja := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [d', hja, hjb]
          rw [hrest]; simp [d', hne.symm]; omega
        by_cases htdb : d b ≤ t
        · have hpos := egSlack_pos_of_gt_tStar d (lt_of_lt_of_le hb_mem.2 htdb) ht
          unfold egSlack at hpos; omega
        · have hminb : min t (d b - 1) = min t (d b) := by omega
          omega
      · by_cases ht2 : b.val < t
        · -- Regime 2: `b.val < t` (both `a, b` in prefix `< t`)
          have ha_in : a ∈ Finset.univ.filter (fun i : Fin n => i.val < t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Fin.lt_def.mp hab) ht2⟩
          have hb_in : b ∈ (Finset.univ.filter (fun i : Fin n => i.val < t)).erase a :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩⟩
          have hlhs : egLhs d' t = egLhs d t := by
            unfold egLhs
            rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
            conv_rhs => rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
            have hrest : ∑ i ∈ ((Finset.univ.filter (fun i : Fin n => i.val < t)).erase a).erase b, d' i =
                ∑ i ∈ ((Finset.univ.filter (fun i : Fin n => i.val < t)).erase a).erase b, d i :=
              Finset.sum_congr rfl fun i hi => by
                have hib := (Finset.mem_erase.mp hi).1
                have hia := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [d', hia, hib]
            rw [hrest]; simp [d', hne.symm]; omega
          have hrhs : egRhs d' t = egRhs d t := by
            unfold egRhs; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjt := (Finset.mem_filter.mp hj).2
            have hja : j ≠ a := fun h => by subst h; have := Fin.lt_def.mp hab; omega
            have hjb : j ≠ b := fun h => by subst h; omega
            simp [d', hja, hjb]
          omega
        · -- Regime 3: `a.val < t ≤ b.val` (`a` in prefix, `b` in tail!)
          have hpos := egSlack_pos_of_gt_tStar d (by omega : tStar d < t) ht
          have ha_in : a ∈ Finset.univ.filter (fun i : Fin n => i.val < t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hlhs : egLhs d' t = egLhs d t + 1 := by
            unfold egLhs
            rw [← Finset.add_sum_erase _ _ ha_in]
            conv_rhs => rw [← Finset.add_sum_erase _ _ ha_in]
            have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < t)).erase a, d' i =
                ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < t)).erase a, d i :=
              Finset.sum_congr rfl fun i hi => by
                have hia := (Finset.mem_erase.mp hi).1
                have hit := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                have hib : i ≠ b := fun h => by subst h; omega
                simp [d', hia, hib]
            rw [hrest]; simp [d']; omega
          have hb_in : b ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hrhs_diff : egRhs d' t + min t (d b) = egRhs d t + min t (d b - 1) := by
            unfold egRhs
            rw [← Finset.add_sum_erase _ _ hb_in]
            conv_rhs => rw [← Finset.add_sum_erase _ _ hb_in]
            have hrest : ∑ j ∈ (Finset.univ.filter (fun j : Fin n => t ≤ j.val)).erase b, min t (d' j) =
                ∑ j ∈ (Finset.univ.filter (fun j : Fin n => t ≤ j.val)).erase b, min t (d j) :=
              Finset.sum_congr rfl fun j hj => by
                have hjb := (Finset.mem_erase.mp hj).1
                have hjt := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                have hja : j ≠ a := fun h => by subst h; omega
                simp [d', hja, hjb]
            rw [hrest]; simp [d', hne.symm]; omega
          by_cases htdb : d b ≤ t
          · -- Every `j ≥ t` has `d j ≤ t`, so `egSlack d t` is EVEN and positive, hence `≥ 2`!
            have hall_le : ∀ j : Fin n, t ≤ j.val → d j ≤ t := by
              intro j hjt
              by_cases hjb : j.val ≤ b.val
              · rw [hmid j (by omega) hjb]; exact htdb
              · exact le_trans (hant (Fin.le_def.mpr (by omega))) htdb
            have hrhs_exact : egRhs d t = t * (t - 1) +
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val), d j := by
              unfold egRhs; congr 1
              exact Finset.sum_congr rfl fun j hj => min_eq_right (hall_le j (Finset.mem_filter.mp hj).2)
            have hsum_split : egLhs d t + ∑ j ∈ Finset.univ.filter (fun j : Fin n => t ≤ j.val), d j =
                ∑ i : Fin n, d i := by
              unfold egLhs
              rw [← Finset.sum_union]
              · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact lt_or_ge i.val t
              · exact Finset.disjoint_left.mpr fun i h1 h2 => by
                  simp only [Finset.mem_filter] at h1 h2; omega
            have heven_mul : Even (t * (t - 1)) := by
              rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact ⟨m * (t - 1), by rw [hm]; ring⟩
              · exact ⟨t * m, by
                  have : t - 1 = 2 * m := by omega
                  rw [this]; ring⟩
            have heven_slack : Even (egSlack d t) := by
              obtain ⟨p, hp⟩ := heven_mul
              obtain ⟨q, hq⟩ := heg.1
              unfold egSlack
              exact ⟨p + q - egLhs d t, by omega⟩
            obtain ⟨m, hm⟩ := heven_slack
            unfold egSlack at hpos hm
            omega
          · have hminb : min t (d b - 1) = min t (d b) := by omega
            unfold egSlack at hpos; omega

  let bRev {n : ℕ} (r : Fin n → ℕ) (k : ℕ) (j : Fin n) : ℕ :=
    (n - 1 - k) - r j.rev

  have antitone_bRev {n k : ℕ} {r : Fin n → ℕ} (hant : Antitone r) :
      Antitone (bRev r k) := by
    intro i j hij
    unfold bRev
    have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have hr : r i.rev ≤ r j.rev := hant hrev
    omega

  let finRevEquiv (n : ℕ) : Fin n ≃ Fin n :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

  have isGraphic_bRev_iff {n k : ℕ} {r : Fin n → ℕ} (hle : ∀ i, r i + k ≤ n - 1) :
      IsGraphic (bRev r k) ↔ IsGraphic (fun i => r i + k) := by
    have heq : bRev r k = (fun i => n - 1 - (r i + k)) ∘ finRevEquiv n := by
      ext j; simp [bRev, finRevEquiv]; omega
    rw [heq, isGraphic_comp_equiv (finRevEquiv n)]
    constructor
    · rintro ⟨G, hG⟩
      refine ⟨Gᶜ, ?_⟩
      have hc := isRealization_compl hG
      convert hc using 1; ext i; have := hle i; omega
    · rintro ⟨G, hG⟩
      exact ⟨Gᶜ, isRealization_compl hG⟩

  have theorem_1_maximal_classification {n k : ℕ} {r : Fin n → ℕ}
      (hmax : IsMaximalAdmissible r k) :
      tyshCore r = ∅ ∨
      tyshCore (bRev r k) = ∅ ∨
      (let Cr := tyshCore r
       let Cb := (tyshCore (bRev r k)).image Fin.rev
       Cr.Nonempty ∧ Cb.Nonempty ∧ (Cr ∩ Cb).card ≤ 1 ∧
       ∀ i ∈ Cr, ∀ j ∈ Cb, i.val ≤ j.val) := by
    rcases hmax with ⟨⟨hle, hr_gr, hd_gr⟩, hr_anti, hno_up⟩
    by_cases hCr0 : tyshCore r = ∅
    · exact Or.inl hCr0
    by_cases hCb0 : tyshCore (bRev r k) = ∅
    · exact Or.inr (Or.inl hCb0)
    right; right
    let b := bRev r k
    have hb_anti : Antitone b := antitone_bRev hr_anti
    have hb_gr : IsGraphic b := (isGraphic_bRev_iff hle).mpr hd_gr
    let Cr := tyshCore r
    let Cb := (tyshCore b).image Fin.rev
    have hCr_ne : Cr.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCr0
    have hCb_ne : Cb.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hCb0).image Fin.rev
    have mem_Cb_iff : ∀ i : Fin n, i ∈ Cb ↔ i.rev ∈ tyshCore b := by
      intro i; simp only [Cb, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩; simpa using hj
      · intro hi; exact ⟨i.rev, hi, Fin.rev_rev i⟩
    have contra_transfer : ∀ i j : Fin n, i < j → r i + 1 + k ≤ n - 1 → 0 < r j →
        IsGraphic (fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z) →
        IsGraphic (fun z => if z = j.rev then b j.rev + 1 else if z = i.rev then b i.rev - 1 else b z) →
        False := by
      intro i j hij htop hbot hr'_gr hb'_gr
      let r' := fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z
      have hle' : ∀ z, r' z + k ≤ n - 1 := fun z => by
        dsimp only [r']
        by_cases hzi : z = i
        · subst hzi; simp; exact htop
        · by_cases hzj : z = j
          · subst hzj; simp [hzi]; have := hle z; omega
          · simp [hzi, hzj]; exact hle z
      have hbr' : bRev r' k =
          fun z => if z = j.rev then b j.rev + 1 else if z = i.rev then b i.rev - 1 else b z := by
        ext z
        have hne : i ≠ j := ne_of_lt hij
        dsimp only [bRev, b, r']
        by_cases hzj : z = j.rev
        · subst hzj; rw [Fin.rev_rev]; simp [hne.symm]; have := hle j; omega
        · by_cases hzi : z = i.rev
          · subst hzi; rw [Fin.rev_rev]; simp [hzj]; have := hle i; omega
          · have h1 : z.rev ≠ i := fun h => hzi (by rw [← h, Fin.rev_rev])
            have h2 : z.rev ≠ j := fun h => hzj (by rw [← h, Fin.rev_rev])
            simp [hzj, hzi, h1, h2]
      have hd'_gr : IsGraphic (fun z => r' z + k) :=
        (isGraphic_bRev_iff hle').mp (hbr'.symm ▸ hb'_gr)
      exact hno_up i j hij htop hbot ⟨hle', hr'_gr, hd'_gr⟩
    have Cr_eq_closed : ∀ x y : Fin n, x ∈ Cr → r y = r x → y ∈ Cr := by
      intro x y hx hxy
      have hx_m := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by omega⟩
      by_contra hlt
      have := lt_of_mem_tyshCore_of_lt_tStar hr_anti hr_gr (Nat.not_le.mp hlt) hx
      omega
    have Cb_eq_closed : ∀ x y : Fin n, x ∈ Cb → r y = r x → y ∈ Cb := by
      intro x y hx hxy
      rw [mem_Cb_iff] at hx ⊢
      have hby : b y.rev = b x.rev := by simp [b, bRev, hxy]
      have hx_m := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by omega⟩
      by_contra hlt
      have := lt_of_mem_tyshCore_of_lt_tStar hb_anti hb_gr (Nat.not_le.mp hlt) hx
      omega
    have hinter : (Cr ∩ Cb).card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (Cr ∩ Cb).card := by omega
      have hne_I : (Cr ∩ Cb).Nonempty := Finset.card_pos.mp (by omega)
      let x0 := (Cr ∩ Cb).min' hne_I
      have hx0_mem : x0 ∈ Cr ∩ Cb := Finset.min'_mem _ hne_I
      have hx0_Cr : x0 ∈ Cr := (Finset.mem_inter.mp hx0_mem).1
      have hx0_Cb : x0 ∈ Cb := (Finset.mem_inter.mp hx0_mem).2
      have hx0_first : ∀ i : Fin n, i < x0 → r x0 < r i := by
        intro i hi
        have hge := hr_anti (le_of_lt hi)
        by_contra hle'
        have heq : r i = r x0 := by omega
        have hi_I : i ∈ Cr ∩ Cb := Finset.mem_inter.mpr
          ⟨Cr_eq_closed x0 i hx0_Cr heq, Cb_eq_closed x0 i hx0_Cb heq⟩
        have := Finset.min'_le _ i hi_I
        exact not_le_of_gt hi this
      let B0 := Finset.univ.filter (fun z : Fin n => r z = r x0)
      have hB0_ne : B0.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let y0 := B0.max' hB0_ne
      have hy0_eq : r y0 = r x0 := (Finset.mem_filter.mp (Finset.max'_mem _ hB0_ne)).2
      have hy0_last : ∀ j : Fin n, y0 < j → r j < r y0 := by
        intro j hj
        have hle' := hr_anti (le_of_lt hj)
        by_contra hge'
        have heq : r j = r x0 := by omega
        have := Finset.le_max' B0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact not_le_of_gt hj this
      have hy0_Cr : y0 ∈ Cr := Cr_eq_closed x0 y0 hx0_Cr hy0_eq
      have hy0_Cb : y0 ∈ Cb := Cb_eq_closed x0 y0 hx0_Cb hy0_eq
      by_cases hxy : x0 < y0
      · -- Same-value block `[x0 .. y0]` inside `Cr ∩ Cb`!
        have hmid_r : ∀ j : Fin n, x0.val < j.val → j.val ≤ y0.val → r j = r y0 := fun j h1 h2 => by
          have := hr_anti (Fin.le_def.mpr (le_of_lt h1))
          have := hr_anti (Fin.le_def.mpr h2)
          omega
        have hr'_gr := core_block_transfer hr_anti hr_gr hxy hx0_Cr hy0_Cr hx0_first hy0_last hmid_r
        have hrev_lt : y0.rev < x0.rev := Fin.rev_lt_rev.mpr hxy
        have hb_first : ∀ i : Fin n, i < y0.rev → b y0.rev < b i := by
          intro i hi
          have hlt : y0 < i.rev := by simpa using Fin.rev_lt_rev.mpr hi
          have h1 := hy0_last i.rev hlt
          have h2 := hle y0
          simp only [b, bRev, Fin.rev_rev]; omega
        have hb_last : ∀ j : Fin n, x0.rev < j → b j < b x0.rev := by
          intro j hj
          have hlt : j.rev < x0 := by simpa using Fin.rev_lt_rev.mpr hj
          have h1 := hx0_first j.rev hlt
          have h2 := hle j.rev
          simp only [b, bRev, Fin.rev_rev]; omega
        have hmid_b : ∀ j : Fin n, y0.rev.val < j.val → j.val ≤ x0.rev.val → b j = b x0.rev := by
          intro j h1 h2
          have h1' : x0.val ≤ j.rev.val := by
            have hx := Fin.val_rev x0; have hj := Fin.val_rev j; omega
          have h2' : j.rev.val < y0.val := by
            have hy := Fin.val_rev y0; have hj := Fin.val_rev j; omega
          have := hr_anti (Fin.le_def.mpr h1')
          have := hr_anti (Fin.le_def.mpr (le_of_lt h2'))
          simp only [b, bRev, Fin.rev_rev]; omega
        have hb'_gr := core_block_transfer hb_anti hb_gr hrev_lt
          ((mem_Cb_iff y0).mp hy0_Cb) ((mem_Cb_iff x0).mp hx0_Cb) hb_first hb_last hmid_b
        have htop : r x0 + 1 + k ≤ n - 1 := by
          have h1 := (Finset.mem_filter.mp ((mem_Cb_iff x0).mp hx0_Cb)).2.2
          have h2 := hle x0
          simp only [b, bRev, Fin.rev_rev] at h1; omega
        have hbot : 0 < r y0 := by
          have h1 := (Finset.mem_filter.mp hy0_Cr).2.2; omega
        exact contra_transfer x0 y0 hxy htop hbot hr'_gr hb'_gr
      · -- `x0 = y0`: `x0` is a SINGLETON block! Look at the next element `x1 = min ((Cr ∩ Cb).erase x0)`!
        have hx0_eq_y0 : x0 = y0 := le_antisymm (Finset.le_max' B0 x0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
          (not_lt.mp hxy)
        have hrest_ne : ((Cr ∩ Cb).erase x0).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hx0_mem]; omega)
        let x1 := ((Cr ∩ Cb).erase x0).min' hrest_ne
        have hx1_er := Finset.min'_mem _ hrest_ne
        have hx1_ne : x1 ≠ x0 := (Finset.mem_erase.mp hx1_er).1
        have hx1_I : x1 ∈ Cr ∩ Cb := (Finset.mem_erase.mp hx1_er).2
        have hx0_lt_x1 : x0 < x1 := lt_of_le_of_ne (Finset.min'_le _ x1 hx1_I) hx1_ne.symm
        have hx1_val : x1.val = x0.val + 1 := by
          by_contra hne'
          have hlt_mid : x0.val + 1 < x1.val := by have := Fin.lt_def.mp hx0_lt_x1; omega
          let xm : Fin n := ⟨x0.val + 1, lt_trans hlt_mid x1.isLt⟩
          have hxm_Cr : xm ∈ Cr := by
            have h1 := (Finset.mem_filter.mp hx0_Cr).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1_I).1).2
            have hge := hr_anti (show xm ≤ x1 from Fin.le_def.mpr (le_of_lt hlt_mid))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [xm]; omega, by omega⟩
          have hxm_Cb : xm ∈ Cb := by
            rw [mem_Cb_iff]
            have h1 := (Finset.mem_filter.mp ((mem_Cb_iff x0).mp hx0_Cb)).2
            have h2 := (Finset.mem_filter.mp ((mem_Cb_iff x1).mp (Finset.mem_inter.mp hx1_I).2)).2
            have hge := hb_anti (show xm.rev ≤ x0.rev from Fin.rev_le_rev.mpr (Fin.le_def.mpr (by dsimp [xm]; omega)))
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by omega⟩
            have hrev_lt : x1.rev.val < xm.rev.val := by simp [Fin.val_rev, xm]; omega
            omega
          have hxm_er : xm ∈ (Cr ∩ Cb).erase x0 := Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [xm] at this; omega,
             Finset.mem_inter.mpr ⟨hxm_Cr, hxm_Cb⟩⟩
          have := Finset.min'_le _ xm hxm_er
          have : x1.val ≤ xm.val := Fin.le_def.mp this
          dsimp [xm] at this; omega
        let B1 := Finset.univ.filter (fun z : Fin n => r z = r x1)
        have hB1_ne : B1.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let y1 := B1.max' hB1_ne
        have hy1_eq : r y1 = r x1 := (Finset.mem_filter.mp (Finset.max'_mem _ hB1_ne)).2
        have hx1_Cr : x1 ∈ Cr := (Finset.mem_inter.mp hx1_I).1
        have hx1_Cb : x1 ∈ Cb := (Finset.mem_inter.mp hx1_I).2
        have hy1_Cr : y1 ∈ Cr := Cr_eq_closed x1 y1 hx1_Cr hy1_eq
        have hy1_Cb : y1 ∈ Cb := Cb_eq_closed x1 y1 hx1_Cb hy1_eq
        have hy1_last : ∀ j : Fin n, y1 < j → r j < r y1 := by
          intro j hj
          have hle' := hr_anti (le_of_lt hj)
          by_contra hge'
          have := Finset.le_max' B1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          exact not_le_of_gt hj this
        have hx1_first : ∀ i : Fin n, i < x1 → r x1 < r i := by
          intro i hi
          have hle' : i ≤ x0 := Fin.le_def.mpr (by have := Fin.lt_def.mp hi; omega)
          have h1 := hr_anti hle'
          have h2 := hy0_last x1 (hx0_eq_y0 ▸ hx0_lt_x1)
          omega
        by_cases hxy1 : x1 < y1
        · -- Same-value block `[x1 .. y1]` inside `Cr ∩ Cb`!
          have hmid_r : ∀ j : Fin n, x1.val < j.val → j.val ≤ y1.val → r j = r y1 := fun j h1 h2 => by
            have := hr_anti (Fin.le_def.mpr (le_of_lt h1))
            have := hr_anti (Fin.le_def.mpr h2)
            omega
          have hr'_gr := core_block_transfer hr_anti hr_gr hxy1 hx1_Cr hy1_Cr hx1_first hy1_last hmid_r
          have hrev_lt : y1.rev < x1.rev := Fin.rev_lt_rev.mpr hxy1
          have hb_first : ∀ i : Fin n, i < y1.rev → b y1.rev < b i := by
            intro i hi
            have hlt : y1 < i.rev := by simpa using Fin.rev_lt_rev.mpr hi
            have h1 := hy1_last i.rev hlt; have h2 := hle y1
            simp only [b, bRev, Fin.rev_rev]; omega
          have hb_last : ∀ j : Fin n, x1.rev < j → b j < b x1.rev := by
            intro j hj
            have hlt : j.rev < x1 := by simpa using Fin.rev_lt_rev.mpr hj
            have h1 := hx1_first j.rev hlt; have h2 := hle j.rev
            simp only [b, bRev, Fin.rev_rev]; omega
          have hmid_b : ∀ j : Fin n, y1.rev.val < j.val → j.val ≤ x1.rev.val → b j = b x1.rev := by
            intro j h1 h2
            have h1' : x1.val ≤ j.rev.val := by
              have hx := Fin.val_rev x1; have hj := Fin.val_rev j; omega
            have h2' : j.rev.val < y1.val := by
              have hy := Fin.val_rev y1; have hj := Fin.val_rev j; omega
            have := hr_anti (Fin.le_def.mpr h1'); have := hr_anti (Fin.le_def.mpr (le_of_lt h2'))
            simp only [b, bRev, Fin.rev_rev]; omega
          have hb'_gr := core_block_transfer hb_anti hb_gr hrev_lt
            ((mem_Cb_iff y1).mp hy1_Cb) ((mem_Cb_iff x1).mp hx1_Cb) hb_first hb_last hmid_b
          have htop : r x1 + 1 + k ≤ n - 1 := by
            have h1 := (Finset.mem_filter.mp ((mem_Cb_iff x1).mp hx1_Cb)).2.2
            have h2 := hle x1; simp only [b, bRev, Fin.rev_rev] at h1; omega
          have hbot : 0 < r y1 := by have h1 := (Finset.mem_filter.mp hy1_Cr).2.2; omega
          exact contra_transfer x1 y1 hxy1 htop hbot hr'_gr hb'_gr
        · -- Both `x0` AND `x1` are adjacent singletons (`x1.val = x0.val + 1`)!
          have hx1_eq_y1 : x1 = y1 := le_antisymm
            (Finset.le_max' B1 x1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) (not_lt.mp hxy1)
          have hmid_r : ∀ j : Fin n, x0.val < j.val → j.val ≤ x1.val → r j = r x1 := fun j h1 h2 => by
            have : j = x1 := Fin.ext (by omega)
            rw [this]
          have hr'_gr := core_block_transfer hr_anti hr_gr hx0_lt_x1 hx0_Cr hx1_Cr
            hx0_first (hx1_eq_y1 ▸ hy1_last) hmid_r
          have hrev_lt : x1.rev < x0.rev := Fin.rev_lt_rev.mpr hx0_lt_x1
          have hb_first : ∀ i : Fin n, i < x1.rev → b x1.rev < b i := by
            intro i hi
            have hlt : x1 < i.rev := by simpa using Fin.rev_lt_rev.mpr hi
            have h1 := (hx1_eq_y1 ▸ hy1_last) i.rev hlt; have h2 := hle x1
            simp only [b, bRev, Fin.rev_rev]; omega
          have hb_last : ∀ j : Fin n, x0.rev < j → b j < b x0.rev := by
            intro j hj
            have hlt : j.rev < x0 := by simpa using Fin.rev_lt_rev.mpr hj
            have h1 := hx0_first j.rev hlt; have h2 := hle j.rev
            simp only [b, bRev, Fin.rev_rev]; omega
          have hmid_b : ∀ j : Fin n, x1.rev.val < j.val → j.val ≤ x0.rev.val → b j = b x0.rev := by
            intro j h1 h2
            have : j = x0.rev := Fin.ext (by simp [Fin.val_rev] at h1 h2 ⊢; omega)
            rw [this]
          have hb'_gr := core_block_transfer hb_anti hb_gr hrev_lt
            ((mem_Cb_iff x1).mp hx1_Cb) ((mem_Cb_iff x0).mp hx0_Cb) hb_first hb_last hmid_b
          have htop : r x0 + 1 + k ≤ n - 1 := by
            have h1 := (Finset.mem_filter.mp ((mem_Cb_iff x0).mp hx0_Cb)).2.2
            have h2 := hle x0; simp only [b, bRev, Fin.rev_rev] at h1; omega
          have hbot : 0 < r x1 := by have h1 := (Finset.mem_filter.mp hx1_Cr).2.2; omega
          exact contra_transfer x0 x1 hx0_lt_x1 htop hbot hr'_gr hb'_gr
    refine ⟨hCr_ne, hCb_ne, hinter, fun i hi j hj => ?_⟩
    by_contra hlt
    have hji : j.val < i.val := Nat.not_le.mp hlt
    have hCr2 : 2 ≤ Cr.card := two_le_card_tyshCore hr_gr hCr_ne
    have hCb2 : 2 ≤ Cb.card := by
      rw [Finset.card_image_of_injective _ Fin.rev_injective]
      exact two_le_card_tyshCore hb_gr (Finset.nonempty_iff_ne_empty.mpr hCb0)
    have htb_le : tStar b ≤ n := tStar_le b
    have htr_le : tStar r ≤ n := tStar_le r
    have hcross : n - 1 - tStar b ≤ tStar r := by
      by_contra hgt
      have htr_lt : tStar r < n := lt_of_le_of_lt (Finset.mem_filter.mp hi).2.1 i.isLt
      have htb_lt : tStar b < n := lt_of_le_of_lt (Finset.mem_filter.mp ((mem_Cb_iff j).mp hj)).2.1 j.rev.isLt
      let p0 : Fin n := ⟨tStar r, htr_lt⟩
      let q0 : Fin n := ⟨n - 1 - tStar b, by omega⟩
      have hp0_Cr : p0 ∈ Cr := by
        have hi_m := (Finset.mem_filter.mp hi).2
        have := hr_anti (show p0 ≤ i from Fin.le_def.mpr hi_m.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, by omega⟩
      have hq0_Cb : q0 ∈ Cb := by
        rw [mem_Cb_iff]
        have hj_m := (Finset.mem_filter.mp ((mem_Cb_iff j).mp hj)).2
        have hqrev : q0.rev.val = tStar b := by simp [Fin.val_rev, q0]; omega
        have := hb_anti (show q0.rev ≤ j.rev from Fin.le_def.mpr (by rw [hqrev]; exact hj_m.1))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hj_le_q0 : j.val ≤ q0.val := by
        have hj_m := (Finset.mem_filter.mp ((mem_Cb_iff j).mp hj)).2.1
        simp [Fin.val_rev] at hj_m; dsimp [q0]; omega
      have hp0_le_i : p0.val ≤ i.val := (Finset.mem_filter.mp hi).2.1
      have in_Cr : ∀ x : Fin n, p0 ≤ x → x ≤ i → x ∈ Cr := fun x h1 h2 => by
        have hi_m := (Finset.mem_filter.mp hi).2
        have := hr_anti h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mp h1, by omega⟩
      have in_Cb : ∀ x : Fin n, j ≤ x → x ≤ q0 → x ∈ Cb := fun x h1 h2 => by
        rw [mem_Cb_iff]
        have hj_m := (Finset.mem_filter.mp ((mem_Cb_iff j).mp hj)).2
        have hrev1 : x.rev ≤ j.rev := Fin.rev_le_rev.mpr h1
        have := hb_anti hrev1
        have hx_le : x.val ≤ n - 1 - tStar b := Fin.le_def.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_rev]; omega, by omega⟩
      have hq0_pos : 1 ≤ q0.val := by dsimp [q0, p0] at *; omega
      let q1 : Fin n := ⟨q0.val - 1, by omega⟩
      have hq1_Cb : q1 ∈ Cb := by
        have hex : ∃ j' ∈ Cb, j' ≠ q0 := by
          by_contra hall; push Not at hall
          have hsub : Cb ⊆ {q0} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub; simp at this; omega
        obtain ⟨j', hj', hj'ne⟩ := hex
        have hj'_le : j'.val ≤ q0.val := by
          have hm := (Finset.mem_filter.mp ((mem_Cb_iff j').mp hj')).2.1
          simp [Fin.val_rev] at hm; dsimp [q0]; omega
        have hj'_lt : j'.val < q0.val := lt_of_le_of_ne hj'_le (fun h => hj'ne (Fin.ext h))
        rw [mem_Cb_iff]
        have hm := (Finset.mem_filter.mp ((mem_Cb_iff j').mp hj')).2
        have := hb_anti (show q1.rev ≤ j'.rev from Fin.rev_le_rev.mpr (Fin.le_def.mpr (by dsimp [q1]; omega)))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_rev, q1, q0]; omega, by omega⟩
      let p1 : Fin n := ⟨p0.val + 1, by dsimp [p0, q0] at *; omega⟩
      have hp1_Cr : p1 ∈ Cr := by
        have hex : ∃ i' ∈ Cr, i' ≠ p0 := by
          by_contra hall; push Not at hall
          have hsub : Cr ⊆ {p0} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub; simp at this; omega
        obtain ⟨i', hi', hi'ne⟩ := hex
        have hi'_ge : p0.val ≤ i'.val := (Finset.mem_filter.mp hi').2.1
        have hi'_gt : p0.val < i'.val := lt_of_le_of_ne hi'_ge (fun h => hi'ne (Fin.ext h.symm))
        have hm := (Finset.mem_filter.mp hi').2
        have := hr_anti (show p1 ≤ i' from Fin.le_def.mpr (by dsimp [p1]; omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p1, p0]; omega, by omega⟩
      by_cases hqi : q0.val ≤ i.val
      · -- Then `p0 ≤ q1 < q0 ≤ i`, so BOTH `q1` and `q0` lie in `Cr ∩ Cb`!
        have hq1_Cr : q1 ∈ Cr := in_Cr q1 (Fin.le_def.mpr (by dsimp [p0, q1, q0] at *; omega))
          (Fin.le_def.mpr (by dsimp [q1]; omega))
        have hq0_Cr : q0 ∈ Cr := in_Cr q0 (Fin.le_def.mpr (by dsimp [p0, q0] at *; omega))
          (Fin.le_def.mpr hqi)
        have hne_q : q1 ≠ q0 := fun h => by have := congrArg Fin.val h; dsimp [q1] at this; omega
        have hsub : ({q1, q0} : Finset (Fin n)) ⊆ Cr ∩ Cb := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hq1_Cr, hq1_Cb⟩
          · exact Finset.mem_inter.mpr ⟨hq0_Cr, hq0_Cb⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne_q] at this; omega
      · -- `i.val < q0.val`: then `j < i < q0`, so `i ∈ Cb`!
        by_cases hjp : j.val < p0.val
        · have hp0_Cb : p0 ∈ Cb := in_Cb p0 (Fin.le_def.mpr (le_of_lt hjp))
            (Fin.le_def.mpr (by dsimp [p0, q0] at *; omega))
          have hp1_Cb : p1 ∈ Cb := in_Cb p1 (Fin.le_def.mpr (by dsimp [p1]; omega))
            (Fin.le_def.mpr (by dsimp [p1, p0, q0] at *; omega))
          have hne_p : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
          have hsub : ({p0, p1} : Finset (Fin n)) ⊆ Cr ∩ Cb := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hp0_Cr, hp0_Cb⟩
            · exact Finset.mem_inter.mpr ⟨hp1_Cr, hp1_Cb⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne_p] at this; omega
        · have hj_Cr : j ∈ Cr := in_Cr j (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (le_of_lt hji))
          have hi_Cb : i ∈ Cb := in_Cb i (Fin.le_def.mpr (le_of_lt hji)) (Fin.le_def.mpr (by omega))
          have hne_ji : j ≠ i := fun h => by have := congrArg Fin.val h; omega
          have hsub : ({j, i} : Finset (Fin n)) ⊆ Cr ∩ Cb := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hj_Cr, hj⟩
            · exact Finset.mem_inter.mpr ⟨hi, hi_Cb⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne_ji] at this; omega
    have hex_v : ∃ v ∈ Cb, v.val < tStar r := by
      by_contra hall; push Not at hall
      have hsub : Cb ⊆ Finset.univ.filter (fun v : Fin n => v.val = tStar r) := by
        intro v hv
        have h1 := hall v hv
        have h2 := (Finset.mem_filter.mp ((mem_Cb_iff v).mp hv)).2.1
        simp [Fin.val_rev] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hcard1 : (Finset.univ.filter (fun v : Fin n => v.val = tStar r)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have := Finset.card_le_card hsub; omega
    obtain ⟨v, hv_Cb, hv_lt⟩ := hex_v
    obtain ⟨R, hR⟩ := hr_gr
    have hstruct := tyshkevich_forced_structure hR (tStar_le r) (egSlack_tStar r)
    have hdR : ∀ x, gdeg R x = r x := (isRealization_iff_gdeg R r).mp hR
    let Ar := Finset.univ.filter (fun x : Fin n => x.val < tStar r)
    have hArcard : Ar.card = tStar r := by
      have hbij : Ar.card = (Finset.univ : Finset (Fin (tStar r))).card :=
        Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (tStar_le r)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
      simpa using hbij
    have hdis : Disjoint Ar Cr := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hv_nbrs : (Ar.erase v) ∪ Cr ⊆ Finset.univ.filter (fun w => R.Adj v w) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Ar, Cr, tyshCore] at hw ⊢
      rcases hw with ⟨hwv, hwt⟩ | ⟨hwt, hrw⟩
      · exact hstruct.1 v w hv_lt hwt hwv.symm
      · exact hstruct.2.1 v w hv_lt hwt (le_of_lt hrw)
    have hrv_ge : (tStar r - 1) + Cr.card ≤ r v := by
      have h1 := Finset.card_le_card hv_nbrs
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdis),
        Finset.card_erase_of_mem (show v ∈ Ar from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩), hArcard] at h1
      change _ ≤ gdeg R v at h1; rwa [hdR v] at h1
    have hbv_gt : tStar b < (n - 1 - k) - r v := by
      have hm := (Finset.mem_filter.mp ((mem_Cb_iff v).mp hv_Cb)).2.2
      simpa [b, bRev] using hm
    omega

  intro adm hA hsort hup
  have hMax : IsMaximalAdmissible s l := ⟨hA, hsort, hup⟩
  have hsplit (v : Fin m → ℕ) (hm : IsMaximalAdmissible v l)
      (hc : tyshCore v = ∅) : IsGood v l :=
    h₁ m he l hl v hm.1 hm.2.1 hm.2.2 _ (split_of_tyshCore_empty hm.1.2.1 hc)
  rcases theorem_1_maximal_classification hMax with hr | hb | h
  · exact hsplit s hMax hr
  · have dual {n k : ℕ} {r : Fin n → ℕ} (hMax : IsMaximalAdmissible r k) :
        IsMaximalAdmissible (bRev r k) k := by
        obtain ⟨⟨hle, hr_gr, hd_gr⟩, hr_anti, hno_up⟩ := hMax
        have hle_b : ∀ i, bRev r k i + k ≤ n - 1 := fun i => by have := hle i.rev; simp only [bRev]; omega
        have hbb : bRev (bRev r k) k = r := by
          ext i; simp only [bRev, Fin.rev_rev]; have := hle i; omega
        refine ⟨⟨hle_b, (isGraphic_bRev_iff hle).mpr hd_gr, (isGraphic_bRev_iff hle_b).mp (hbb.symm ▸ hr_gr)⟩,
          antitone_bRev hr_anti, fun i j hij htop hbot hAd' => ?_⟩
        have hlt_r : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
        let b' := fun z => if z = i then bRev r k i + 1 else if z = j then bRev r k j - 1 else bRev r k z
        let r' := fun z => if z = j.rev then r j.rev + 1 else if z = i.rev then r i.rev - 1 else r z
        simp only [bRev] at hbot htop
        have hbr' : bRev b' k = r' := by
          ext z; have hne : i ≠ j := ne_of_lt hij
          dsimp only [bRev, b', r']
          by_cases h1 : z = j.rev
          · subst h1; rw [Fin.rev_rev]; simp [hne.symm]; have := hle j.rev; omega
          · by_cases h2 : z = i.rev
            · subst h2; rw [Fin.rev_rev]; simp [h1]; have := hle i.rev; omega
            · have h1' : z.rev ≠ i := fun h => h2 (by rw [← h, Fin.rev_rev])
              have h2' : z.rev ≠ j := fun h => h1 (by rw [← h, Fin.rev_rev])
              simp [h1, h2, h1', h2']; have := hle z; omega
        have htop_r : r j.rev + 1 + k ≤ n - 1 := by have := hle j.rev; omega
        have hbot_r : 0 < r i.rev := by have := hle i.rev; omega
        have hle_r' : ∀ z, r' z + k ≤ n - 1 := fun z => by
          dsimp only [r']; by_cases h1 : z = j.rev
          · subst h1; simp [htop_r]
          · by_cases h2 : z = i.rev
            · subst h2; simp [h1]; have := hle i.rev; omega
            · simp [h1, h2]; exact hle z
        have hr'_gr : IsGraphic r' := hbr' ▸ (isGraphic_bRev_iff hAd'.1).mpr hAd'.2.2
        have hd'_gr : IsGraphic (fun z => r' z + k) := (isGraphic_bRev_iff hle_r').mp (by
          have : bRev r' k = b' := by
            ext z; dsimp only [bRev, r', b']
            by_cases h1 : z = i
            · subst z; simp [ne_of_lt hij, Fin.rev_rev]; have := hle i.rev; omega
            · by_cases h2 : z = j
              · subst z; simp [h1, Fin.rev_rev]; have := hle j.rev; omega
              · have h1' : z.rev ≠ j.rev := fun h => h2 (Fin.rev_injective h)
                have h2' : z.rev ≠ i.rev := fun h => h1 (Fin.rev_injective h)
                simp [h1, h2, h1', h2']
          rw [this]; exact hAd'.2.1)
        exact hno_up j.rev i.rev hlt_r htop_r hbot_r ⟨hle_r', hr'_gr, hd'_gr⟩
    apply (isGood_compl hMax.1.1).mpr
    exact (isGood_comp_equiv (finRevEquiv m)).mp (hsplit _ (dual hMax) hb)
  · have teq (v : Fin m → ℕ) (hg : IsGraphic v) :
        egLhs v (tStar v) = egRhs v (tStar v) := by
      have hx : egLhs v (tStar v) ≤ egRhs v (tStar v) :=
        (egCond_of_isGraphic hg).2 _ (tStar_le v)
      have hy := egSlack_tStar v
      unfold egSlack at hy
      omega
    exact h₂ m he l hl s hA hsort hup _ _ (tStar_le s) (tStar_le (bRev s l))
      (teq s hA.2.1) (teq _ ((isGraphic_bRev_iff hA.1).mpr hA.2.2))
      h.1 h.2.1 h.2.2.1 h.2.2.2

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_04299.main := by
  let IsGood {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    ∃ R : SimpleGraph (Fin n), IsRealization R r ∧ HasDisjointOneFactors Rᶜ k

  have transfer {n k : ℕ} {r d : Fin n → ℕ} {u v : Fin n}
      (h₀ : r v < r u) (h₁ : r u = d u + 1) (h₂ : r v + 1 = d v)
      (h₃ : ∀ z, z ≠ u → z ≠ v → r z = d z)
      (h : IsGood r k) : IsGood d k := by
    obtain ⟨R, hR, M, hM, hD⟩ := h
    obtain ⟨S, hu, hv, ha, hb, hm⟩ := transfer_set hM hD
      (show (R.neighborSet v).ncard < (R.neighborSet u).ncard by rw [hR v, hR u]; exact h₀)
    obtain ⟨F, _, hd, ho, hl, hr⟩ := row_switch S hu hv
    refine ⟨F R, ?_, fun i => F (M i), ?_, fun _ _ hij => hd _ _ (hD hij)⟩
    · intro z
      by_cases hzu : z = u
      · subst z
        have hz := hl R
        rw [ha, hb, hR u] at hz
        omega
      by_cases hzv : z = v
      · subst z
        have hz := hr R
        rw [ha, hb, hR v] at hz
        omega
      rw [ho _ z hzu hzv, hR, h₃ z hzu hzv]
    intro i
    refine ⟨?_, ?_⟩
    · have he : Disjoint (M i) R := SimpleGraph.disjoint_left.mpr
        (fun _ _ h => ((R.compl_adj _ _).mp ((hM i).1 h)).2)
      intro x y hxy
      exact ((F R).compl_adj x y).mpr ⟨hxy.ne, SimpleGraph.disjoint_left.mp (hd _ _ he) _ _ hxy⟩
    intro z
    have hq : ((F (M i)).neighborSet z).ncard = ((M i).neighborSet z).ncard := by
      by_cases hzu : z = u
      · subst z
        have h' := hl (M i)
        rw [hm] at h'
        exact Nat.add_right_cancel h'
      by_cases hzv : z = v
      · subst z
        have h' := hr (M i)
        rw [hm] at h'
        exact Nat.add_right_cancel h'
      exact ho _ _ hzu hzv
    obtain ⟨w, hw, hw'⟩ := (hM i).2 z
    have hw₀ : (M i).neighborSet z = {w} := by
      ext t
      exact ⟨hw' t, fun he => by rw [Set.mem_singleton_iff.mp he]; exact hw⟩
    rw [hw₀, Set.ncard_singleton, Set.ncard_eq_one] at hq
    obtain ⟨t, ht⟩ := hq
    simp only [← SimpleGraph.mem_neighborSet, ht, Set.mem_singleton_iff]
    exact ⟨t, rfl, fun _ h => h⟩

  have isGood_iff_exists_realization {n k : ℕ} {r : Fin n → ℕ} :
      IsGood r k ↔ ∃ G : SimpleGraph (Fin n), IsRealization G (fun i => r i + k) ∧
        HasDisjointOneFactors G k := by
    constructor
    · rintro ⟨R, hR, M, hM, hD⟩
      let F : SimpleGraph (Fin n) := ⨆ i : Fin k, M i
      let G : SimpleGraph (Fin n) := R ⊔ F
      refine ⟨G, ?_, M, fun i => ⟨le_trans (le_iSup M i) le_sup_right, (hM i).2⟩, hD⟩
      intro v
      have hdisj_RF : Disjoint (R.neighborSet v) (F.neighborSet v) := by
        rw [Set.disjoint_left]
        intro w hRw hFw
        change (⨆ i : Fin k, M i).Adj v w at hFw
        rw [SimpleGraph.iSup_adj] at hFw
        obtain ⟨i, hi⟩ := hFw
        exact ((R.compl_adj v w).mp ((hM i).1 hi)).2 hRw
      have hGnbhd : G.neighborSet v = R.neighborSet v ∪ F.neighborSet v := by
        ext w; simp [G]
      have hFcard : (F.neighborSet v).ncard = k := by
        choose a ha hu using fun i => (hM i).2 v
        have hset : F.neighborSet v = ↑(Finset.univ.image a) := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, F, SimpleGraph.iSup_adj, Finset.coe_image,
            Finset.coe_univ, Set.image_univ, Set.mem_range]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨i, (hu i w hi).symm⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, ha i⟩
        have hinj : Function.Injective a := by
          intro i j heq
          by_contra hne
          exact SimpleGraph.disjoint_left.mp (hD hne) v (a i) (ha i) (heq.symm ▸ ha j)
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
      rw [hGnbhd, Set.ncard_union_eq hdisj_RF (Set.toFinite _) (Set.toFinite _), hR v, hFcard]
    · rintro ⟨G, hG, M, hM, hD⟩
      let F : SimpleGraph (Fin n) := ⨆ i : Fin k, M i
      let R : SimpleGraph (Fin n) := G \ F
      refine ⟨R, ?_, M, ?_, hD⟩
      · intro v
        have hFleG : F ≤ G := iSup_le fun i => (hM i).1
        have hsub : F.neighborSet v ⊆ G.neighborSet v := fun w hw => hFleG hw
        have hRnbhd : R.neighborSet v = G.neighborSet v \ F.neighborSet v := by
          ext w; simp [R]
        have hFcard : (F.neighborSet v).ncard = k := by
          choose a ha hu using fun i => (hM i).2 v
          have hset : F.neighborSet v = ↑(Finset.univ.image a) := by
            ext w
            simp only [SimpleGraph.mem_neighborSet, F, SimpleGraph.iSup_adj, Finset.coe_image,
              Finset.coe_univ, Set.image_univ, Set.mem_range]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, (hu i w hi).symm⟩
            · rintro ⟨i, rfl⟩; exact ⟨i, ha i⟩
          have hinj : Function.Injective a := by
            intro i j heq
            by_contra hne
            exact SimpleGraph.disjoint_left.mp (hD hne) v (a i) (ha i) (heq.symm ▸ ha j)
          rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
            Finset.card_univ, Fintype.card_fin]
        have hGv : (G.neighborSet v).ncard = r v + k := hG v
        rw [hRnbhd, Set.ncard_sdiff hsub (Set.toFinite _), hGv, hFcard]
        omega
      · intro i
        refine ⟨fun x y hxy => ?_, (hM i).2⟩
        rw [SimpleGraph.compl_adj]
        refine ⟨hxy.ne, fun hR => hR.2 ?_⟩
        change (⨆ j : Fin k, M j).Adj x y
        rw [SimpleGraph.iSup_adj]
        exact ⟨i, hxy⟩

  have isGood_comp_equiv {n k : ℕ} {r : Fin n → ℕ} (e : Fin n ≃ Fin n) :
      IsGood (r ∘ e) k ↔ IsGood r k := by
    have fwd : ∀ (r' : Fin n → ℕ) (e' : Fin n ≃ Fin n), IsGood r' k → IsGood (r' ∘ e') k := by
      rintro r' e' ⟨R, hR, M, hM, hD⟩
      refine ⟨R.comap e', isRealization_comap hR e', fun i => (M i).comap e', ?_, ?_⟩
      · intro i
        refine ⟨fun x y hxy => ?_, fun v => ?_⟩
        · have h := (hM i).1 hxy
          rw [SimpleGraph.compl_adj] at h ⊢
          exact ⟨fun heq => h.1 (congrArg e' heq), h.2⟩
        · obtain ⟨w, hw, huniq⟩ := (hM i).2 (e' v)
          refine ⟨e'.symm w, by simpa using hw, fun w' hw' => ?_⟩
          have heq := huniq (e' w') hw'
          exact e'.injective (by simpa using heq)
      · intro i j hij
        rw [SimpleGraph.disjoint_left]
        intro x y h1 h2
        exact SimpleGraph.disjoint_left.mp (hD hij) (e' x) (e' y) h1 h2
    refine ⟨fun h => ?_, fwd r e⟩
    have h' := fwd (r ∘ e) e.symm h
    convert h' using 1; ext i; simp

  let IsAdmissible {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    (∀ i, r i + k ≤ n - 1) ∧ IsGraphic r ∧ IsGraphic (fun i => r i + k)

  let IsMaximalAdmissible {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Prop :=
    IsAdmissible r k ∧ Antitone r ∧
    ∀ i j : Fin n, i < j → r i + 1 + k ≤ n - 1 → 0 < r j →
      ¬ IsAdmissible (fun z => if z = i then r i + 1 else if z = j then r j - 1 else r z) k

  have isAdmissible_comp_equiv {n k : ℕ} {r : Fin n → ℕ} (e : Fin n ≃ Fin n) :
      IsAdmissible (r ∘ e) k ↔ IsAdmissible r k := by
    constructor
    · rintro ⟨hle, hr, hd⟩
      refine ⟨fun i => by simpa using hle (e.symm i),
        (isGraphic_comp_equiv e).mp hr, ?_⟩
      exact (isGraphic_comp_equiv e).mp hd
    · rintro ⟨hle, hr, hd⟩
      exact ⟨fun i => hle (e i), (isGraphic_comp_equiv e).mpr hr,
        (isGraphic_comp_equiv e).mpr hd⟩

  have majorization_reduction {n k : ℕ}
      (hmax : ∀ r : Fin n → ℕ, IsMaximalAdmissible r k → IsGood r k) :
      ∀ r : Fin n → ℕ, IsAdmissible r k → IsGood r k := by
    let maxEnergy := n * (n * n)
    let deficit (r : Fin n → ℕ) := maxEnergy - ∑ i : Fin n, r i * r i
    have hsum_le : ∀ r : Fin n → ℕ, (∀ i, r i + k ≤ n - 1) →
        ∑ i : Fin n, r i * r i ≤ maxEnergy := by
      intro r hle
      calc ∑ i : Fin n, r i * r i ≤ ∑ _i : Fin n, n * n :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul (by have := hle i; omega) (by have := hle i; omega)
        _ = maxEnergy := by simp [maxEnergy]
    suffices h : ∀ m : ℕ, ∀ r : Fin n → ℕ, deficit r = m → IsAdmissible r k → IsGood r k by
      intro r hadm; exact h (deficit r) r rfl hadm
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro r hm hadm
      let e : Fin n ≃ Fin n := Tuple.sort (fun i => OrderDual.toDual (r i))
      let rs : Fin n → ℕ := r ∘ e
      have hrs_anti : Antitone rs := by
        intro i j hij
        exact Tuple.monotone_sort (fun i => OrderDual.toDual (r i)) hij
      have hrs_adm : IsAdmissible rs k := (isAdmissible_comp_equiv e).mpr hadm
      have hrs_def : deficit rs = m := by
        rw [← hm]; dsimp only [deficit, rs]
        congr 1
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [← isGood_comp_equiv e]
      by_cases hM : IsMaximalAdmissible rs k
      · exact hmax rs hM
      · unfold IsMaximalAdmissible at hM
        push Not at hM
        obtain ⟨i, j, hij, htop, hbot, hup_adm⟩ := hM hrs_adm hrs_anti
        let r' : Fin n → ℕ := fun z => if z = i then rs i + 1 else if z = j then rs j - 1 else rs z
        have hne : i ≠ j := ne_of_lt hij
        have hrs_ge : rs j ≤ rs i := hrs_anti (le_of_lt hij)
        have hsq_lt : ∑ z : Fin n, rs z * rs z < ∑ z : Fin n, r' z * r' z := by
          have hdiff : ∑ z : Fin n, r' z * r' z + (rs i * rs i + rs j * rs j) =
              ∑ z : Fin n, rs z * rs z + (r' i * r' i + r' j * r' j) := by
            have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
            have hj_mem : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
            conv_rhs =>
              rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
            have hrest : ∑ z ∈ (Finset.univ.erase i).erase j, r' z * r' z =
                ∑ z ∈ (Finset.univ.erase i).erase j, rs z * rs z := by
              refine Finset.sum_congr rfl fun z hz => ?_
              have hzj : z ≠ j := (Finset.mem_erase.mp hz).1
              have hzi : z ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
              simp [r', hzi, hzj]
            rw [hrest]; ring
          have hri : r' i = rs i + 1 := by simp [r']
          have hrj : r' j = rs j - 1 := by simp [r', hne.symm]
          rw [hri, hrj] at hdiff
          have hcalc : rs i * rs i + rs j * rs j <
              (rs i + 1) * (rs i + 1) + (rs j - 1) * (rs j - 1) := by
            have : (rs j - 1) + 1 = rs j := by omega
            nlinarith
          omega
        have hle_r' := hsum_le r' hup_adm.1
        have hle_rs := hsum_le rs hrs_adm.1
        have hdef_lt : deficit r' < m := by
          rw [← hrs_def]; dsimp only [deficit]; omega
        have hgood_r' : IsGood r' k := ih (deficit r') hdef_lt r' rfl hup_adm
        exact transfer
          (show r' j < r' i by simp [r', hne.symm]; omega)
          (show r' i = rs i + 1 by simp [r'])
          (show r' j + 1 = rs j by simp [r', hne.symm]; omega)
          (fun z hzi hzj => by simp [r', rs, hzi, hzj])
          hgood_r'

  intro h₁ h₂ n he d hg k
  constructor
  · rintro ⟨G, hG, hF⟩
    have hk : ∀ i, k ≤ d i := by
      intro i
      obtain ⟨M,hM,hD⟩ := hF
      choose f hf hu using fun j => (hM j).2 i
      have hin : Function.Injective f := by
        intro a b hab
        by_contra hne
        exact SimpleGraph.disjoint_left.mp (hD hne) i (f a) (hf a) (hab.symm ▸ hf b)
      have hs : ↑(univ.image f) ⊆ G.neighborSet i := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        exact (hM a).1 (hf a)
      have := Set.ncard_le_ncard hs (Set.toFinite _)
      rw [Set.ncard_coe_finset, card_image_of_injective _ hin, card_univ, Fintype.card_fin, hG i] at this
      exact this
    refine ⟨hk, ?_⟩
    have eq : (fun i => d i - k + k) = d := funext fun i => Nat.sub_add_cancel (hk i)
    obtain ⟨R, hR, _⟩ := (isGood_iff_exists_realization (r := fun i => d i - k) (k := k)).mpr
      ⟨G, eq.symm ▸ hG, hF⟩
    exact ⟨R, hR⟩
  · rintro ⟨hk, hr⟩
    by_cases hz : k = 0
    · subst k
      obtain ⟨G,hG⟩ := hg
      exact ⟨G, hG, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have eq : (fun i => d i - k + k) = d := funext fun i => Nat.sub_add_cancel (hk i)
    have hmax (r : Fin n → ℕ) (hm : IsMaximalAdmissible r k) : IsGood r k :=
      extremal h₁ h₂ he (Nat.pos_of_ne_zero hz) r hm.1 hm.2.1 hm.2.2
    have had : IsAdmissible (fun i => d i - k) k := by
      refine ⟨?_, hr, by rw [eq]; exact hg⟩
      obtain ⟨G,hG⟩ := hg
      intro i
      rw [Nat.sub_add_cancel (hk i)]
      exact isRealization_le_pred hG i
    have hx := isGood_iff_exists_realization.mp (majorization_reduction hmax _ had)
    rw [eq] at hx
    exact hx

end OMA.R_arxiv_2204_04299_R3
