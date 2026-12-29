-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2511_18952_R1

namespace OMA.P_arxiv_2511_18952_R1_H1

open OMA.S_arxiv_2511_18952

private lemma branching_image {n e a : ℕ} {ι : Type} [Fintype ι] (G : MixedGraph n e a)
    (rv : Fin e → Bool) (f : Fin n → ℕ) (q : ι → Fin n) (hq : Function.Injective q)
    (p : ι → Sum (Fin e) (Fin a))
    (h : ∀ i, (direction G rv (p i)).2 = q i ∧ f (direction G rv (p i)).1 < f (q i)) :
    branching G (Finset.univ.image p) ∧ (Finset.univ.image p).card = Fintype.card ι := by
  refine ⟨⟨rv, fun y => Finset.card_le_one.mpr ?_, fun x hx => ?_⟩,
    Finset.card_image_of_injective _ fun i j hij => hq (by rw [← (h i).1, hij, (h j).1])⟩
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩
    rw [(h i).1] at hi
    rw [(h j).1] at hj
    rw [hq (hi.trans hj.symm)]
  · simpa [Relation.transGen_eq_self, Function.onFun] using Relation.TransGen.lift (p := (· < ·)) f
      (fun b c ⟨l, hl, hd⟩ => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
        simpa [Function.onFun, ← (h i).1, hd] using (h i).2) x x hx

private lemma branching_singleton {n e a : ℕ} (G : MixedGraph n e a)
    (l : Sum (Fin e) (Fin a)) : branching G {l} := by
  have h : direction G (fun _ => false) l = G.ends l := by cases l <;> rfl
  simpa using (branching_image G (fun _ => false) (fun v => if v = (G.ends l).2 then 1 else 0)
    (fun _ : Unit => (G.ends l).2) (Function.injective_of_subsingleton _) (fun _ => l)
    fun _ => by simp [h, G.loopless l]).1

private lemma exists_tree {n e a k d : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n)
    (hG : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∃ F : Links e a, spanningTree G F := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let E : Fin n → Fin n → Prop := fun u v =>
    (∃ i, G.ends (.inl i) = (u, v) ∨ G.ends (.inl i) = (v, u)) ∨ ∃ i, G.ends (.inr i) = (u, v)
  let R := Relation.ReflTransGen E
  let A v := Finset.univ.filter (R · v)
  have hA : ∀ u v, u ∈ A v ↔ R u v := by simp [A]
  have hne : ∀ v, (A v).Nonempty := fun v => ⟨v, (hA _ _).mpr .refl⟩
  obtain ⟨r, hr⟩ := Finite.exists_min fun v => (A v).card
  have hreach : ∀ v, R r v := fun v => by_contra fun hnv => by
    have hdisj : Disjoint (A r) (A v) := Finset.disjoint_left.mpr fun w hwr hwv => by
      have h := Finset.eq_of_subset_of_card_le (s := A w)
        (fun x hx => (hA _ _).mpr (((hA _ _).mp hx).trans ((hA _ _).mp hwr))) (hr w)
      exact hnv (((hA _ _).mp (h ▸ (hA _ _).mpr .refl : r ∈ A w)).trans ((hA _ _).mp hwv))
    have hc : ∀ Z ∈ ({A r, A v} : Finset _), ∀ x y, E x y → y ∈ Z → x ∈ Z := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro Z (rfl | rfl) x y h hy <;> exact (hA _ _).mpr (((hA _ _).mp hy).head h)
    have h0 : crossing G {A r, A v} = 0 := by
      refine Nat.add_eq_zero_iff.mpr ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_),
        Finset.sum_eq_zero fun Z hZ => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)⟩
      · rintro i - ⟨Z, hZ, h⟩
        exact h (propext ⟨hc Z hZ _ _ (.inl ⟨i, .inr rfl⟩), hc Z hZ _ _ (.inl ⟨i, .inl rfl⟩)⟩)
      · exact fun i _ h => h.1 (hc Z hZ _ _ (.inr ⟨i, rfl⟩) h.2)
    simpa [h0] using hG {A r, A v} (by simp [subpartition, hne, hdisj, hdisj.symm])
      (Finset.card_pair (hdisj.ne (hne r).ne_empty)).ge
  let S : ℕ → Set (Fin n) := Nat.rec {r} fun _ s => s ∪ {v | ∃ u ∈ s, E u v}
  have hS : ∀ v, ∃ j, v ∈ S j := fun v => by
    induction hreach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, Or.inr ⟨_, hj, h⟩⟩
  let D (v : Fin n) := sInf {j | v ∈ S j}
  let rv : Fin e → Bool := fun i => D (G.ends (.inl i)).2 < D (G.ends (.inl i)).1
  have hp (v : {v // v ≠ r}) : ∃ l, (direction G rv l).2 = v ∧ D (direction G rv l).1 < D v := by
    obtain ⟨v, hv⟩ := v
    have hD : v ∈ S (D v) := Nat.sInf_mem (hS v)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := D v) fun h => hv (by rwa [h] at hD)
    rw [hj] at hD
    obtain h | ⟨u, hu, h⟩ := hD
    · exact absurd h (Nat.notMem_of_lt_sInf (show j < D v by omega))
    have hlt : D u < D v := (Nat.sInf_le (show j ∈ {k | u ∈ S k} from hu)).trans_lt (by omega)
    rcases h with ⟨i, h | h⟩ | ⟨i, h⟩
    iterate 2 exact ⟨.inl i, by simp [direction, rv, h, hlt, hlt.not_gt]⟩
    exact ⟨.inr i, by simp [direction, h, hlt]⟩
  choose p hp using hp
  obtain ⟨h1, h2⟩ := branching_image G rv D _ Subtype.val_injective p hp
  exact ⟨_, h1, by simp [h2]⟩

end OMA.P_arxiv_2511_18952_R1_H1

open OMA.S_arxiv_2511_18952 OMA.P_arxiv_2511_18952_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2511_18952_R1.H1 :=
by
  intro n e a k d G hn hd hcase hG
  classical
  have hkey : (k * d + (d - 1)) * (n - 1) < d * (e + a) := by
    have hs : subpartition (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
      simp [subpartition, eq_comm]
    have h := hG _ hs
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin] at h
    refine (h hn).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin e)) ?_))
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin a)
    · exact fun X hX Y hY hne => Finset.disjoint_left.mpr fun i hi hj =>
        Finset.disjoint_left.mp (hs.2 X hX Y hY hne) (Finset.mem_filter.mp hi).2.2
          (Finset.mem_filter.mp hj).2.2
  rcases hcase with rfl | rfl | ⟨rfl, rfl⟩
  · obtain ⟨F, hF⟩ := exists_tree G hn hG
    refine ⟨nofun, F, nofun, nofun, nofun, hF.1, ?_, (absurd hF ·)⟩
    rw [hF.2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · have hk : k < e + a := by simp at hkey; nlinarith
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (k + 1))
      (β := Sum (Fin e) (Fin a)) (by simp; omega)
    have hs l : spanningTree G {l} := ⟨branching_singleton G l, rfl⟩
    exact ⟨fun j => {f j.castSucc}, {f (Fin.last k)}, fun _ => hs _, fun i j h => by simpa,
      fun i => by simp [Fin.castSucc_ne_last], (hs _).1, by simp; omega, fun h => absurd (hs _) h⟩
  · obtain ⟨T, hT⟩ := exists_tree G hn hG
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := .univ)
      (by simpa [hT.2] using hkey)
    exact ⟨fun _ => T, {l}, fun _ => hT, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => by simpa, branching_singleton G l, by simp, fun _ => ⟨(G.ends l).1,
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self l, .refl⟩⟩⟩⟩
