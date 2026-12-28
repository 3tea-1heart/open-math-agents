import OMAStatements.S_arxiv_2401_02765_c2

namespace OMA.P_arxiv_2401_02765_c2
open OMA.S_arxiv_2401_02765_c2 Finset

/-- Index vertices: a 4-subset of 7 copies and a point. -/
abbrev W := {J : Finset (Fin 7) // J.card = 4} × Fin 100
/-- Hub vertices: a copy and a pair of points. -/
abbrev H := Fin 7 × {e : Finset (Fin 100) // e.card = 2}
abbrev V := W ⊕ H

def adj : V → V → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr y => y.1 ∈ x.1.1 ∧ x.2 ∈ y.2.1
  | .inr y, .inl x => y.1 ∈ x.1.1 ∧ x.2 ∈ y.2.1
  | .inr x, .inr y => x ≠ y

def G : SimpleGraph V where
  Adj := adj
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h
    · exact h
    · exact h
    · exact fun e => h e.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h
    · exact h rfl⟩

lemma card_len (n k m : ℕ) (h : n.choose k = m) :
    Fintype.card {J : Finset (Fin n) // J.card = k} = m := by
  rw [Fintype.card_finset_len, Fintype.card_fin, h]

lemma card_gen (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D] (a b c d m : ℕ)
    (ha : Fintype.card A = a) (hb : Fintype.card B = b) (hc : Fintype.card C = c)
    (hd : Fintype.card D = d) (h : a * b + c * d = m) : Fintype.card (A × B ⊕ C × D) = m := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ha, hb, hc, hd, h]

lemma choose_a : Nat.choose 7 4 = 35 := by decide

lemma choose_b : Nat.choose 100 2 = 4950 := by rw [Nat.choose_two_right]

lemma card_V : Fintype.card V = 38150 :=
  card_gen _ _ _ _ 35 100 7 4950 38150 (card_len 7 4 35 choose_a) (Fintype.card_fin 100)
    (Fintype.card_fin 7) (card_len 100 2 4950 choose_b) (by norm_num)

/-- Which vertices touch the point `a`. -/
def touch (a : Fin 100) : V → Prop
  | .inl x => x.2 = a
  | .inr y => a ∈ y.2.1

instance (a : Fin 100) : DecidablePred (touch a) := fun x => by
  cases x <;> unfold touch <;> infer_instance

lemma touch_le (x : V) : (univ.filter fun a => touch a x).card ≤ 2 := by
  rcases x with x | y
  · have : (univ.filter fun a => touch a (.inl x : V)) = {x.2} := by
      ext a; simp [touch, eq_comm]
    rw [this]; simp
  · have : (univ.filter fun a => touch a (.inr y : V)) = y.2.1 := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.1 h).2,
        fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    rw [this, y.2.2]

lemma four_le (D : Finset V) (hD : IsDominating G D) (a : Fin 100) :
    4 ≤ (D.filter (touch a)).card := by
  classical
  let C : Finset (Fin 7) := univ.filter fun i => ∃ e, (.inr (i, e) : V) ∈ D ∧ a ∈ e.1
  let A := D.filter fun x => touch a x ∧ x.isRight = true
  let B := D.filter fun x => touch a x ∧ ¬ x.isRight = true
  have hAB : (D.filter (touch a)).card = A.card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := D.filter (touch a))
      (fun x => x.isRight = true), Finset.filter_filter, Finset.filter_filter]
  have hA : C.card ≤ A.card := by
    have : C ⊆ A.image (fun x : V => Sum.elim (fun _ => (0 : Fin 7)) (fun y => y.1) x) := by
      intro i hi
      obtain ⟨e, he, hae⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_image.2 ⟨.inr (i, e), Finset.mem_filter.2 ⟨he, hae, rfl⟩, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have hB : (powersetCard 4 Cᶜ).card ≤ B.card := by
    have : powersetCard 4 Cᶜ ⊆
        B.image (fun x : V => Sum.elim (fun z => z.1.1) (fun _ => (∅ : Finset (Fin 7))) x) := by
      intro J hJ
      obtain ⟨hJC, hJ4⟩ := Finset.mem_powersetCard.1 hJ
      refine Finset.mem_image.2 ⟨.inl (⟨J, hJ4⟩, a), Finset.mem_filter.2 ⟨?_, rfl, by simp⟩, rfl⟩
      by_contra hn
      obtain ⟨u, hu, huv⟩ := hD _ hn
      rcases u with u | ⟨i, e⟩
      · exact huv
      · have h1 : i ∈ J := huv.1
        have h2 : a ∈ e.1 := huv.2
        exact (Finset.mem_compl.1 (hJC h1)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, hu, h2⟩)
    exact (Finset.card_le_card this).trans Finset.card_image_le
  rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] at hB
  have hC : C.card ≤ 7 := by simpa using Finset.card_le_univ C
  rw [hAB]
  generalize C.card = c at *
  have key : ∀ c ≤ 7, 4 ≤ c + (7 - c).choose 4 := by decide
  have := key c hC
  omega

lemma dom_ge (D : Finset V) (hD : IsDominating G D) : 200 ≤ D.card := by
  have h1 : ∑ a : Fin 100, (D.filter (touch a)).card
      = ∑ x ∈ D, (univ.filter fun a => touch a x).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∑ _a : Fin 100, 4 ≤ ∑ a : Fin 100, (D.filter (touch a)).card :=
    Finset.sum_le_sum fun a _ => four_le D hD a
  have h3 : ∑ x ∈ D, (univ.filter fun a => touch a x).card ≤ ∑ _x ∈ D, 2 :=
    Finset.sum_le_sum fun x _ => touch_le x
  simp at h2 h3
  omega

lemma ecc_two {X : Type} [Nonempty X] (K : SimpleGraph X)
    (h1 : ∀ u, ∃ v, u ≠ v ∧ ¬ K.Adj u v)
    (h2 : ∀ u v, u ≠ v → ¬ K.Adj u v → ∃ w, K.Adj u w ∧ K.Adj w v) :
    K.radius = 2 ∧ K.ediam = 2 := by
  have key : ∀ u, K.eccent u = 2 := by
    intro u
    apply le_antisymm
    · rw [SimpleGraph.eccent_le_iff]
      intro v
      by_cases huv : u = v
      · subst huv; simp
      by_cases ha : K.Adj u v
      · rw [SimpleGraph.edist_eq_one_iff_adj.2 ha]; norm_num
      obtain ⟨w, hw1, hw2⟩ := h2 u v huv ha
      exact SimpleGraph.Walk.edist_le (.cons hw1 (.cons hw2 .nil))
    · obtain ⟨v, hv, hna⟩ := h1 u
      by_contra hlt
      have : K.eccent u ≤ 1 := by
        have h : K.eccent u < 1 + 1 := by rw [one_add_one_eq_two]; exact not_le.1 hlt
        exact Order.le_of_lt_add_one h
      exact hna ((SimpleGraph.eccent_le_one_iff u).1 this v hv)
  constructor
  · simp [SimpleGraph.radius, key]
  · simp [SimpleGraph.ediam, key]

lemma ex_pair (a b : Fin 100) : ∃ e : {e : Finset (Fin 100) // e.card = 2}, a ∈ e.1 ∧ b ∈ e.1 := by
  by_cases h : a = b
  · obtain ⟨c, hc⟩ := exists_ne a
    exact ⟨⟨{a, c}, Finset.card_pair hc.symm⟩, by simp, by simp [h]⟩
  · exact ⟨⟨{a, b}, Finset.card_pair h⟩, by simp, by simp⟩

lemma ex_not (e f : {e : Finset (Fin 100) // e.card = 2}) : ∃ a, a ∉ e.1 ∧ a ∉ f.1 := by
  have h : (e.1 ∪ f.1).card < (univ : Finset (Fin 100)).card := by
    have := Finset.card_union_le e.1 f.1
    rw [e.2, f.2] at this
    simp; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨a, by simpa using ha⟩

lemma ex_common (J K : {J : Finset (Fin 7) // J.card = 4}) : ∃ i, i ∈ J.1 ∧ i ∈ K.1 := by
  by_contra h
  push Not at h
  have hd : Disjoint J.1 K.1 := Finset.disjoint_left.2 h
  have := Finset.card_le_univ (J.1 ∪ K.1)
  rw [Finset.card_union_of_disjoint hd, J.2, K.2] at this
  simp at this

def J0 : {J : Finset (Fin 7) // J.card = 4} := ⟨{0, 1, 2, 3}, by decide⟩

lemma ex_J (i : Fin 7) : ∃ J : {J : Finset (Fin 7) // J.card = 4}, i ∈ J.1 := by
  have : ∀ i : Fin 7, i ∈ ({0, 1, 2, 3} : Finset (Fin 7)) ∨ i ∈ ({3, 4, 5, 6} : Finset (Fin 7)) := by
    decide
  rcases this i with h | h
  · exact ⟨⟨_, by decide⟩, h⟩
  · exact ⟨⟨_, by decide⟩, h⟩

lemma scc : IsSCC2 G := by
  have : Nonempty V := ⟨.inl (J0, 0)⟩
  have hub : ∀ y : H, ∃ x : W, ¬ G.Adj (.inr y) (.inl x) := by
    intro y
    obtain ⟨a, ha, _⟩ := ex_not y.2 y.2
    exact ⟨(J0, a), fun h => ha h.2⟩
  have g := ecc_two G (by
      rintro (x | y)
      · obtain ⟨a, ha⟩ := exists_ne x.2
        exact ⟨.inl (x.1, a), fun h => ha (by simpa using (congrArg Prod.snd (Sum.inl.inj h)).symm),
          fun h => h⟩
      · obtain ⟨x, hx⟩ := hub y
        exact ⟨.inl x, by simp, hx⟩) (by
      rintro (x | x) (y | y) hne hna
      · obtain ⟨i, hi1, hi2⟩ := ex_common x.1 y.1
        obtain ⟨e, he1, he2⟩ := ex_pair x.2 y.2
        exact ⟨.inr (i, e), ⟨hi1, he1⟩, ⟨hi2, he2⟩⟩
      · obtain ⟨i, hi1, _⟩ := ex_common x.1 x.1
        obtain ⟨e, he1, _⟩ := ex_pair x.2 x.2
        refine ⟨.inr (i, e), ⟨hi1, he1⟩, ?_⟩
        rintro rfl
        exact hna ⟨hi1, he1⟩
      · obtain ⟨i, hi1, _⟩ := ex_common y.1 y.1
        obtain ⟨e, he1, _⟩ := ex_pair y.2 y.2
        refine ⟨.inr (i, e), ?_, ⟨hi1, he1⟩⟩
        rintro rfl
        exact hna ⟨hi1, he1⟩
      · exact absurd (fun h => hne (congrArg _ h)) hna)
  have c := ecc_two Gᶜ (by
      rintro (x | y)
      · obtain ⟨i, hi1, _⟩ := ex_common x.1 x.1
        obtain ⟨e, he1, _⟩ := ex_pair x.2 x.2
        exact ⟨.inr (i, e), by simp, fun h => (SimpleGraph.compl_adj _ _ _ |>.1 h).2 ⟨hi1, he1⟩⟩
      · obtain ⟨a, b, hab, hy⟩ := Finset.card_eq_two.1 y.2.2
        obtain ⟨J, hJ⟩ := ex_J y.1
        exact ⟨.inl (J, a), by simp,
          fun h => (SimpleGraph.compl_adj _ _ _ |>.1 h).2 ⟨hJ, by simp [hy]⟩⟩) (by
      have ww : ∀ x y : W, x ≠ y → Gᶜ.Adj (.inl x) (.inl y) := fun x y h =>
        (SimpleGraph.compl_adj _ _ _).2 ⟨fun e => h (Sum.inl.inj e), fun h => h⟩
      have hw : ∀ (y : H) (x : W), ¬ G.Adj (.inr y) (.inl x) → Gᶜ.Adj (.inr y) (.inl x) :=
        fun y x h => (SimpleGraph.compl_adj _ _ _).2 ⟨by simp, h⟩
      rintro (x | x) (y | y) hne hna
      · exact absurd (ww x y fun h => hne (congrArg _ h)) hna
      · obtain ⟨z, hz⟩ := hub y
        refine ⟨.inl z, ww x z ?_, (hw y z hz).symm⟩
        rintro rfl
        exact hna (hw y _ hz).symm
      · obtain ⟨z, hz⟩ := hub x
        refine ⟨.inl z, hw x z hz, ww z y ?_⟩
        rintro rfl
        exact hna (hw x _ hz)
      · obtain ⟨a, ha, hb⟩ := ex_not x.2 y.2
        exact ⟨.inl (J0, a), hw x _ fun h => ha h.2, (hw y _ fun h => hb h.2).symm⟩)
  exact ⟨g.1, g.2, c.1, c.2⟩

end OMA.P_arxiv_2401_02765_c2

open OMA.P_arxiv_2401_02765_c2 OMA.S_arxiv_2401_02765_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_02765_c2.main) := by
  intro h
  have h1 := (h V G scc).1
  have h2 : ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ≤ 196 := by
    rw [Nat.ceil_le, Real.sqrt_le_iff, card_V]
    norm_num
  have h3 : ({k | ∃ D : Finset V, IsDominating G D ∧ D.card = k} : Set ℕ).Nonempty :=
    ⟨_, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, rfl⟩
  obtain ⟨D, hD, hc⟩ := Nat.sInf_mem h3
  have h4 := dom_ge D hD
  have h5 : dominationNumber G = D.card := hc.symm
  omega
