import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1
import Mathlib
-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.

/-! Reduction of Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R2.H1.R1.H2:
splits the n = 7 templates into H1 (mask 8757838336) and the three independence-number
branches H2 (α = 4), H3 (α = 5), H4 (α = 6) for mask 33688088, discharging α ≥ 7 directly
and establishing α ≥ 4 via R(3, 4) = 9 ≤ 13. -/


/-! Glue lemmas combining the independence-number branches for `n = 6, 7`. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
open SimpleGraph Finset

lemma not_adj_of_cliqueFree_three {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    (ht : C.CliqueFree 3) {u v w : V} (huv : C.Adj u v) (huw : C.Adj u w) : ¬ C.Adj v w := by
  intro hvw
  exact ht {u, v, w} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)

lemma neighbor_indep {V : Type*} [Fintype V] [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : V) :
    ∀ x ∈ C.neighborFinset v, ∀ y ∈ C.neighborFinset v, ¬ C.Adj x y := by
  intro x hx y hy
  exact not_adj_of_cliqueFree_three ht ((C.mem_neighborFinset v x).mp hx)
    ((C.mem_neighborFinset v y).mp hy)


lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (S : Finset V) (hS : 6 ≤ S.card) :
    ∃ J ⊆ S, J.card = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y := by
  by_cases hhi : ∃ v ∈ S, 3 ≤ (S.filter (C.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := hhi
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdv
    refine ⟨J, hJsub.trans (Finset.filter_subset _ _), hJcard, ?_⟩
    intro x hx y hy
    exact not_adj_of_cliqueFree_three ht
      (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2
  · push Not at hhi
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let N := S.filter (C.Adj x)
    let R := (S.erase x) \ N
    have hNx : x ∉ N := by simp [N]
    have hN_le : N.card ≤ 2 := Nat.le_of_lt_succ (hhi x hx)
    have hR_card : 3 ≤ R.card := by
      have hsub : N ⊆ S.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      have h1 : R.card = (S.erase x).card - N.card := Finset.card_sdiff_of_subset hsub
      have h2 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      omega
    obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hR_card
    have hx_not_adj_T : ∀ y ∈ T, ¬ C.Adj x y := by
      intro y hy
      have hyR := hTR hy
      intro hadj
      exact (Finset.mem_sdiff.mp hyR).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hyR).1, hadj⟩)
    have hx_not_T : x ∉ T := fun hxT => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hxT)).1).1 rfl
    by_cases hind : ∀ a ∈ T, ∀ b ∈ T, ¬ C.Adj a b
    · exact ⟨T, hTR.trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _)), hTcard, hind⟩
    · push Not at hind
      obtain ⟨a, ha, b, hb, hab⟩ := hind
      have hne_ab : a ≠ b := hab.ne
      have hrest : 1 ≤ ((T.erase a).erase b).card := by
        have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_ab.symm, hb⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc).2
      have hno_both : ¬ C.Adj c a ∨ ¬ C.Adj c b := by
        by_contra! h
        exact not_adj_of_cliqueFree_three ht hab h.1.symm h.2.symm
      rcases hno_both with hna | hnb
      · refine ⟨{x, a, c}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR ha)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxa : x ≠ a := fun h => hx_not_T (h ▸ ha)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxa, hxc, hca.symm]
        · intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
          · exact C.loopless.irrefl _
          · exact hx_not_adj_T a ha
          · exact hx_not_adj_T c hcT
          · exact fun h => hx_not_adj_T a ha h.symm
          · exact C.loopless.irrefl _
          · exact fun h => hna h.symm
          · exact fun h => hx_not_adj_T c hcT h.symm
          · exact hna
          · exact C.loopless.irrefl _
      · refine ⟨{x, b, c}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hb)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxb : x ≠ b := fun h => hx_not_T (h ▸ hb)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxb, hxc, hcb.symm]
        · intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
          · exact C.loopless.irrefl _
          · exact hx_not_adj_T b hb
          · exact hx_not_adj_T c hcT
          · exact fun h => hx_not_adj_T b hb h.symm
          · exact C.loopless.irrefl _
          · exact fun h => hnb h.symm
          · exact fun h => hx_not_adj_T c hcT h.symm
          · exact hnb
          · exact C.loopless.irrefl _

/-- If `I` is an independent set of size 3 in `C` and `w ∉ I` has at most 1 neighbor in `I`,
then `K_4 - e` (mask `2048`) embeds in `Cᶜ`. -/

private def Emb (N n mask : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ e : Fin n ↪ Fin N, ∀ i j, i ≠ j → mask.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)

private def Ind (N k : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ l : Fin k ↪ Fin N, ∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)

theorem emb_of_finset {N n mask : Nat} (C : SimpleGraph (Fin N)) (I : Finset (Fin N)) (hcard : n ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) : Emb N n mask C := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card (Fin n) = Fintype.card J := by simp [hJcard]
  let iso : Fin n ≃ J := Fintype.equivOfCardEq heq
  refine ⟨iso.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _
  exact hind _ (hJI (iso i).property) _ (hJI (iso j).property)

theorem ind_of_finset {N k : Nat} (C : SimpleGraph (Fin N)) (I : Finset (Fin N)) (hcard : k ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) : Ind N k C := by
  obtain ⟨e, he⟩ := emb_of_finset (mask := 0) C I hcard hind
  exact ⟨e, fun i j hij => he i j hij (by simp)⟩

theorem finset_of_ind {N k : Nat} {C : SimpleGraph (Fin N)} (h : Ind N k C) :
    ∃ I : Finset (Fin N), I.card = k ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
  obtain ⟨l, hl⟩ := h
  refine ⟨Finset.univ.image l, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ l.injective]; simp
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij

theorem emb_of_ind {N n mask : Nat} {C : SimpleGraph (Fin N)} (h : Ind N n C) : Emb N n mask C := by
  obtain ⟨I, hcard, hind⟩ := finset_of_ind h
  exact emb_of_finset C I hcard.ge hind

/-- Triangle-free graphs on 13 vertices have an independent set of size 4 (`R(3,4) = 9`). -/
theorem exists_indep_four (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) : Ind 13 4 C := by
  classical
  by_cases hd : ∃ v, 4 ≤ C.degree v
  · obtain ⟨v, hv⟩ := hd
    apply ind_of_finset C (C.neighborFinset v) (by simpa using hv)
    exact neighbor_indep ht v
  · push Not at hd
    let v : Fin 13 := 0
    let S := Finset.univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hScard : 9 ≤ S.card := by
      have hcard_ins : (insert v (C.neighborFinset v)).card = C.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : S.card = (Finset.univ : Finset (Fin 13)).card - (insert v (C.neighborFinset v)).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin, hcard_ins] at hsub
      have := hd v
      omega
    obtain ⟨J, hJS, hJcard, hJind⟩ := exists_indep_three C ht S (by omega)
    have hvS : ∀ x ∈ S, x ≠ v ∧ ¬ C.Adj v x := by
      intro x hx
      have := (Finset.mem_sdiff.mp hx).2
      simp only [Finset.mem_insert, C.mem_neighborFinset, not_or] at this
      exact this
    have hvJ : v ∉ J := fun h => (hvS v (hJS h)).1 rfl
    apply ind_of_finset C (insert v J)
    · rw [Finset.card_insert_of_notMem hvJ, hJcard]
    · intro x hx y hy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact C.loopless.irrefl _
      · exact (hvS y (hJS hy)).2
      · exact fun a => (hvS x (hJS hx)).2 a.symm
      · exact hJind x hx y hy




private theorem n7_combine {mask : Nat} (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3)
    (c4 : ∀ l : Fin 4 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C)
    (c5 : ∀ l : Fin 5 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 6 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C)
    (c6 : ∀ l : Fin 6 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C) :
    Emb 13 7 mask C := by
  by_cases h7 : Ind 13 7 C
  · exact emb_of_ind h7
  · by_cases h6 : Ind 13 6 C
    · obtain ⟨l, hl⟩ := h6
      exact c6 l hl h7
    · by_cases h5 : Ind 13 5 C
      · obtain ⟨l, hl⟩ := h5
        exact c5 l hl h6
      · obtain ⟨l, hl⟩ := exists_indep_four C ht
        exact c4 l hl h5

/-- n = 7 template 8757838336. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
    ∃ e : Fin 7 ↪ Fin 13,
      ∀ i j, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 4. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 4 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 5. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 5 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 6 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 6. -/
def H4 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 6 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 m hm C ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h1 C ht
  · exact n7_combine C ht (h2 C ht) (h3 C ht) (h4 C ht)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1

namespace Child0

-- Credit: @wholien
/-! A triangle-free graph on thirteen vertices contains the seven-slot template
in its complement. We work around a maximum independent set. -/
open Finset OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
open scoped Classical

namespace SevenTree
abbrev V := Fin 13
variable {C : SimpleGraph V} {I : Finset V}

def Good (C : SimpleGraph V) (I : Finset V) := ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y

def Fits (C : SimpleGraph V) := ∃ e : Fin 7 ↪ V, ∀ i j, i ≠ j →
  (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

-- The permitted edges form the path b-x-y-z-c with a leaf d at y, and an isolate a.
set_option maxHeartbeats 1500000 in
lemma slots (a b x y z c d : V) (hd : [a,b,x,y,z,c,d].Nodup)
    (h : ¬ C.Adj a b ∧ ¬ C.Adj a x ∧ ¬ C.Adj a y ∧ ¬ C.Adj a z ∧ ¬ C.Adj a c ∧ ¬ C.Adj a d ∧
      ¬ C.Adj b y ∧ ¬ C.Adj b z ∧ ¬ C.Adj b c ∧ ¬ C.Adj b d ∧
      ¬ C.Adj x z ∧ ¬ C.Adj x c ∧ ¬ C.Adj x d ∧ ¬ C.Adj y c ∧ ¬ C.Adj z d ∧ ¬ C.Adj c d) : Fits C := by
  let f : Fin 7 → V := ![a,b,x,y,z,c,d]
  simp at hd
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  have forward (i j : Fin 7) (lt : i < j)
      (hm : (8757838336 : ℕ).testBit (i.val * 7 + j.val) = false) : ¬ C.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> first | exact (absurd lt (by decide)) | exact (absurd hm (by decide)) | simp [f]; grind
  refine ⟨⟨f,inj⟩, fun i j hij hm => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hm
    exact forward i j hlt hm
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hm
    exact fun e => forward j i hlt hm e.symm

lemma add_free {v : V} (hi : Good C I) (h : ∀ z ∈ I, ¬ C.Adj v z) : Good C (insert v I) := by
  unfold Good at *
  grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

lemma edge_out (hmax : ∀ J, Good C J → J.card ≤ I.card) (hc : I.card ≤ 6) :
    ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, C.Adj x y := by
  by_contra! h
  have hh := hmax Iᶜ h
  rw [card_compl, Fintype.card_fin] at hh
  omega

lemma six (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 6)
    (hmax : ∀ J, Good C J → J.card ≤ 6) : Fits C := by
  obtain ⟨x,hx,y,hy,hxy⟩ := edge_out (I := I) (by rw [hc]; exact hmax) hc.le
  have hex : ∃ v ∉ I, 3 ≤ (I.filter fun z => ¬ C.Adj v z).card := by
    have sub : I.filter (C.Adj x) ⊆ I.filter (fun z => ¬ C.Adj y z) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, not_adj_of_cliqueFree_three ht hxy (mem_filter.mp hz).2⟩
    by_cases h : 3 ≤ (I.filter (C.Adj x)).card
    · exact ⟨y, mem_compl.mp hy, h.trans (card_le_card sub)⟩
    · refine ⟨x, mem_compl.mp hx, ?_⟩
      have := card_filter_add_card_filter_not (s := I) (C.Adj x)
      omega
  obtain ⟨v,hv,hv3⟩ := hex
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq hv3
  have hB : (I \ A).card = 3 := by rw [card_sdiff_of_subset (ha.trans (filter_subset _ _)), hc, hA]
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp hA
  obtain ⟨x,y,z,_,_,_,hf⟩ := card_eq_three.mp hB
  subst A
  simp only [insert_subset_iff, singleton_subset_iff, mem_filter] at ha
  have hsub := (show {x,y,z} ⊆ I \ {a,b,c} by rw [hf])
  simp only [insert_subset_iff, singleton_subset_iff, mem_sdiff, mem_insert, mem_singleton] at hsub
  unfold Good at hi
  apply slots a b x v y c z
  · simp; grind
  · grind [SimpleGraph.adj_comm]

noncomputable def nb (C : SimpleGraph V) (I : Finset V) (x : V) := I.filter (C.Adj x)

lemma meet {x y : V} (ht : C.CliqueFree 3) (he : C.Adj x y) :
    Disjoint (nb C I x) (nb C I y) := by
  apply disjoint_left.mpr
  intro v hv hw
  exact not_adj_of_cliqueFree_three ht he (mem_filter.mp hv).2 (mem_filter.mp hw).2

lemma touches {x : V} (hi : Good C I) (hm : ∀ J, Good C J → J.card ≤ I.card) (hx : x ∉ I) :
    1 ≤ (nb C I x).card := by
  by_contra! h
  have he : ∀ z ∈ I, ¬ C.Adj x z := by
    intro z hz e
    exact (not_lt.mpr (one_le_card.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩⟩ : 1 ≤ (nb C I x).card)) h
  have := hm _ (add_free hi he)
  rw [card_insert_of_notMem hx] at this
  omega

lemma two_left {a b c : V} (hc : I.card = 5) (ha : a ∈ I) (hb : b ∈ I) (hc' : c ∈ I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d ∈ I, ∃ e ∈ I, d ≠ e ∧ d ∉ ({a,b,c} : Finset V) ∧ e ∉ ({a,b,c} : Finset V) := by
  have hs : ({a,b,c} : Finset V) ⊆ I := by grind
  have ht : (I \ {a,b,c}).card = 2 := by
    rw [card_sdiff_of_subset hs, hc]; simp [hab,hac,hbc]
  obtain ⟨d,e,hde,h⟩ := card_eq_two.mp ht
  have hd : d ∈ I \ {a,b,c} := by rw [h]; simp
  have he : e ∈ I \ {a,b,c} := by rw [h]; simp
  exact ⟨d,(mem_sdiff.mp hd).1,e,(mem_sdiff.mp he).1,hde,(mem_sdiff.mp hd).2,(mem_sdiff.mp he).2⟩

lemma pad {A B : Finset V} {t : V} (hc : I.card = 5) (hA : A ⊆ I) (ht : t ∈ A)
    (ha : A.card ≤ 2) (hb : B.card ≤ 2) (h : ∀ z ∈ A, z ∈ B → z = t) :
    ∃ b ∈ I, b ≠ t ∧ b ∉ B ∧ A ⊆ {t,b} := by
  by_cases he : ∃ b ∈ A, b ≠ t
  · obtain ⟨b,hb',hne⟩ := he
    have hs : ({t,b} : Finset V) ⊆ A := by grind
    have eq := eq_of_subset_of_card_le hs (by simpa [hne.symm] using ha)
    exact ⟨b,hA hb',hne,fun he => hne (h _ hb' he),eq.ge⟩
  · obtain ⟨b,bi,bn⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert t B).card < I.card from lt_of_le_of_lt (card_insert_le _ _) (by omega))
    exact ⟨b,bi,by grind,by grind,by grind⟩

-- Two small traces sharing just one vertex fit on opposite arms of the path.
lemma overlap {x z t : V} (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hx : x ∉ I) (hz : z ∉ I) (hne : x ≠ z)
    (hx2 : (nb C I x).card ≤ 2) (hz2 : (nb C I z).card ≤ 2)
    (tx : t ∈ nb C I x) (tz : t ∈ nb C I z)
    (uniq : ∀ w ∈ nb C I x, w ∈ nb C I z → w = t) : Fits C := by
  have xz : ¬ C.Adj x z := fun e => disjoint_left.mp (meet ht e) tx tz
  obtain ⟨b,bi,bt,bn,bs⟩ := pad hc (filter_subset _ _) tx hx2 hz2 uniq
  have hbt : ({t,b} : Finset V).card ≤ 2 := by simp [bt.symm]
  obtain ⟨c,ci,ct,cn,cs⟩ := pad (A := nb C I z) hc (filter_subset _ _) tz hz2 hbt (by grind)
  obtain ⟨a,ai,d,di,ad,an,dn⟩ := two_left hc (mem_filter.mp tx).1 bi ci bt.symm ct.symm (by grind)
  have ti := (mem_filter.mp tx).1
  have bx (w) (hw : w ∈ I) (e : C.Adj x w) := bs (mem_filter.mpr ⟨hw,e⟩)
  have cz (w) (hw : w ∈ I) (e : C.Adj z w) := cs (mem_filter.mpr ⟨hw,e⟩)
  unfold Good at hi
  apply slots a b x t z c d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

lemma single {x y : V} (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (hx1 : (nb C I x).card = 1) (hy2 : (nb C I y).card ≤ 2) : Fits C := by
  obtain ⟨b,hb⟩ := card_eq_one.mp hx1
  have bx : b ∈ nb C I x := by simp [hb]
  by_cases hby : b ∈ nb C I y
  · exact overlap ht hi hc hx hy hne (by omega) hy2 bx hby (by simp [hb])
  have bi := (mem_filter.mp bx).1
  have sub : nb C I y ⊆ I.erase b := by
    intro w hw
    exact mem_erase.mpr ⟨by grind, (mem_filter.mp hw).1⟩
  obtain ⟨B,hB,hs,hcB⟩ := exists_subsuperset_card_eq sub hy2 (by rw [card_erase_of_mem bi]; omega)
  obtain ⟨z,d,zd,he⟩ := card_eq_two.mp hcB
  subst B
  simp only [insert_subset_iff, singleton_subset_iff, mem_erase] at hs
  obtain ⟨a,ai,c,ci,ac,an,cn⟩ := two_left hc bi hs.1.2 hs.2.2 hs.1.1.symm hs.2.1.symm zd
  have ex (w) (hw : w ∈ I) (e : C.Adj x w) : w = b := by
    have : w ∈ nb C I x := mem_filter.mpr ⟨hw,e⟩
    simpa [hb] using this
  have ey (w) (hw : w ∈ I) (e : C.Adj y w) := hB (mem_filter.mpr ⟨hw,e⟩)
  unfold Good at hi
  apply slots a b x y z c d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

lemma trace_sub (C : SimpleGraph V) (I : Finset V) (x : V) : nb C I x ⊆ I := filter_subset _ _

lemma joint {x y : V} (ht : C.CliqueFree 3) (he : C.Adj x y) :
    (nb C I x).card + (nb C I y).card ≤ I.card := by
  rw [← card_union_of_disjoint (meet ht he)]
  exact card_le_card (union_subset (trace_sub _ _ _) (trace_sub _ _ _))

-- At least three exterior vertices have traces of size at most two:
-- all vertices with larger traces are mutually nonadjacent.
lemma low_count (ht : C.CliqueFree 3) (hc : I.card = 5) (hm : ∀ J, Good C J → J.card ≤ 5) :
    3 ≤ (Iᶜ.filter fun x => (nb C I x).card ≤ 2).card := by
  have hg : Good C (Iᶜ.filter fun x => ¬ (nb C I x).card ≤ 2) := by
    intro x hx y hy e
    have := joint (I := I) ht e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have := hm _ hg
  have := card_filter_add_card_filter_not (s := Iᶜ) (fun x => (nb C I x).card ≤ 2)
  rw [card_compl, Fintype.card_fin, hc] at this
  omega

lemma lower (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) (bad : ¬ Fits C) {x : V} (hx : x ∉ I) :
    2 ≤ (nb C I x).card := by
  have h := touches hi (by rw [hc]; exact hm) hx
  by_contra! hlt
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (show ({x} : Finset V).card < 3 by simp) (low_count ht hc hm))
  exact bad (single ht hi hc hx (mem_compl.mp (mem_filter.mp hy).1) (by grind) (by omega) (mem_filter.mp hy).2)

lemma same_or_disjoint (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (bad : ¬ Fits C) {x y : V} (hx : x ∉ I) (hy : y ∉ I)
    (ax : (nb C I x).card = 2) (ay : (nb C I y).card = 2) (ne : nb C I x ≠ nb C I y) :
    Disjoint (nb C I x) (nb C I y) := by
  apply disjoint_left.mpr
  intro t tx ty
  apply bad (overlap ht hi hc hx hy (by grind) ax.le ay.le tx ty ?_)
  intro w wx wy
  by_contra hwt
  have c : ({w,t} : Finset V).card = 2 := by simp [hwt]
  exact ne ((eq_of_subset_of_card_le (show ({w,t} : Finset V) ⊆ nb C I x by grind) (by omega)).symm.trans
    (eq_of_subset_of_card_le (show ({w,t} : Finset V) ⊆ nb C I y by grind) (by omega)))

lemma twins (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) (bad : ¬ Fits C) :
    ∃ x ∉ I, ∃ y ∉ I, x ≠ y ∧ nb C I x = nb C I y ∧ (nb C I x).card = 2 := by
  let L := Iᶜ.filter fun x => (nb C I x).card ≤ 2
  have out (x) (hx : x ∈ L) : x ∉ I := mem_compl.mp (mem_filter.mp hx).1
  have size (x) (hx : x ∈ L) : (nb C I x).card = 2 :=
    le_antisymm (mem_filter.mp hx).2 (lower ht hi hc hm bad (out x hx))
  by_contra! hn
  have dis (x) (hx : x ∈ L) (y) (hy : y ∈ L) (h : x ≠ y) : Disjoint (nb C I x) (nb C I y) :=
    same_or_disjoint ht hi hc bad (out x hx) (out y hy) (size x hx) (size y hy)
      (fun eq => hn x (out x hx) y (out y hy) h eq (size x hx))
  have hsum := card_biUnion (s := L) (t := nb C I) dis
  have hs : L.biUnion (nb C I) ⊆ I := by
    intro t h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact trace_sub _ _ _ hx
  have hle := card_le_card hs
  rw [hsum, sum_congr rfl size, sum_const, smul_eq_mul] at hle
  have hl : 3 ≤ L.card := low_count ht hc hm
  omega

-- Swap the twins for their two shared neighbors. Every other vertex must
-- still see two members of the resulting independent set.
lemma five (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) : Fits C := by
  by_contra bad
  obtain ⟨x,hx,y,hy,ne,eq,sz⟩ := twins ht hi hc hm bad
  let A := nb C I x
  let B := I \ A
  have bs : B.card = 3 := by rw [show B = I \ A from rfl, card_sdiff_of_subset (trace_sub _ _ _), hc, sz]
  have free (v) (hv : nb C I v = A) (z) (hz : z ∈ B) : ¬ C.Adj v z := by
    intro e
    exact (mem_sdiff.mp hz).2 (hv ▸ (show z ∈ nb C I v from mem_filter.mpr ⟨(mem_sdiff.mp hz).1,e⟩))
  have apart {v w} (hv : nb C I v = A) (hw : nb C I w = A) : ¬ C.Adj v w := by
    intro e
    have h := meet (I := I) ht e
    rw [hv,hw,disjoint_self] at h
    have : A.card = 0 := card_eq_zero.mpr h
    exact absurd (this.symm.trans sz) (by decide)
  let J := insert x (insert y B)
  have hj : Good C J := by
    apply add_free (add_free (fun _ h _ k => hi _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1) (free y eq.symm))
    simpa [B] using And.intro (apart (v := x) rfl eq.symm) (free x rfl)
  have jc : J.card = 5 := by simp [J,card_insert_of_notMem, ne, show x ∉ B by simp [B,hx], show y ∉ B by simp [B,hy],bs]
  let K := insert x (insert y I)
  have kc : K.card = 7 := by simp [K,ne,hx,hy,hc]
  have out (v) (hv : v ∈ Kᶜ) : v ∉ I ∧ v ∉ J := by simp [K] at hv; simp [J,B,hv]
  have left (v) (hv : v ∈ Kᶜ) : 2 ≤ (nb C B v).card := by
    by_cases h : Disjoint (nb C I v) A
    · apply (lower ht hi hc hm bad (out v hv).1).trans
      apply card_le_card
      intro t ht'
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht').1,disjoint_left.mp h ht'⟩,(mem_filter.mp ht').2⟩
    · have no (w) (hw : nb C I w = A) : ¬ C.Adj v w := fun e => h (hw ▸ meet (I := I) ht e)
      apply (lower ht hj jc hm bad (out v hv).2).trans
      apply card_le_card
      simp [nb,J,filter_insert,no x rfl,no y eq.symm]
  have good : Good C Kᶜ := by
    intro v hv w hw e
    have := joint (I := B) ht e
    have := left v hv
    have := left w hw
    omega
  have := hm _ good
  rw [card_compl,Fintype.card_fin,kc] at this
  omega

-- Otherwise every pair at distance two has degrees four and a unique
-- common neighbor. Its second neighborhoods would need too many vertices.
lemma pair (ht : C.CliqueFree 3) (hm : ∀ J, Good C J → J.card ≤ 4) :
    ∃ a v : V, a ≠ v ∧ ¬ C.Adj a v ∧ (C.neighborFinset a ∪ C.neighborFinset v).card ≤ 6 := by
  let N := C.neighborFinset
  have bound (a) : (N a).card ≤ 4 := hm _ (neighbor_indep ht a)
  by_contra! no
  have big (a) : 3 ≤ (N a).card := by
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert a (N a)).card < (univ : Finset V).card by
        have := card_insert_le a (N a); have := bound a; simp [V]; omega)
    simp [N] at hv
    have h : 6 < (N a ∪ N v).card := no a v (Ne.symm hv.1) hv.2
    have := card_union_le (N a) (N v)
    have := bound v
    omega
  have shared (a v w) (hv : v ∈ N a) (hw : w ∈ N a) (ne : v ≠ w) :
      (N v).card = 4 ∧ N v ∩ N w = {a} := by
    have h : 6 < (N v ∪ N w).card := no v w ne (neighbor_indep ht a v hv w hw)
    have sub : ({a} : Finset V) ⊆ N v ∩ N w := by
      simp [N,SimpleGraph.adj_comm] at hv hw ⊢; grind
    have l := card_le_card sub
    rw [card_singleton] at l
    have := card_union_add_card_inter (N v) (N w)
    have := bound v
    have := bound w
    exact ⟨by omega,(eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm⟩
  have deg (v) : (N v).card = 4 := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (N v).card by have := big v; omega)
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v} : Finset V).card < (N a).card by rw [card_singleton]; have := big a; omega)
    exact (shared a v w ((C.mem_neighborFinset a v).mpr ((C.mem_neighborFinset v a).mp ha).symm) hw (by grind)).1
  let a : V := 0
  let T := fun v => (N v).erase a
  have dis (v) (hv : v ∈ N a) (w) (hw : w ∈ N a) (ne : v ≠ w) : Disjoint (T v) (T w) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h : z ∈ N v ∩ N w := mem_inter.mpr ⟨mem_of_mem_erase hz,mem_of_mem_erase hz'⟩
    rw [(shared a v w hv hw ne).2,mem_singleton] at h
    exact (mem_erase.mp hz).1 h
  have size (v) (hv : v ∈ N a) : (T v).card = 3 := by
    have ha : a ∈ N v := (C.mem_neighborFinset v a).mpr ((C.mem_neighborFinset a v).mp hv).symm
    simp [T,card_erase_of_mem ha,deg]
  have sub : (N a).biUnion T ⊆ (N a)ᶜ := by
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact mem_compl.mpr fun h => neighbor_indep ht a v hv z h ((C.mem_neighborFinset v z).mp (mem_of_mem_erase hz))
  have h := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,card_compl,deg,Fintype.card_fin] at h
  omega

-- Five common nonneighbors have neither a triangle nor an independent
-- triple. Delete a neighbor of x (if possible) to leave a four-vertex path.
set_option maxHeartbeats 1200000 in
lemma path (ht : C.CliqueFree 3) (hc : I.card = 5) (x : V)
    (small : ∀ J ⊆ I, Good C J → J.card ≤ 2) :
    ∃ b ∈ I, ∃ u ∈ I, ∃ t ∈ I, ∃ d ∈ I, [b,u,t,d].Nodup ∧
      ¬ C.Adj b t ∧ ¬ C.Adj b d ∧ ¬ C.Adj u d ∧ ¬ C.Adj x b ∧ ¬ C.Adj x u ∧ ¬ C.Adj x d := by
  have triple (r p q : V) (hr : r ∈ I) (hp : p ∈ I) (hq : q ∈ I) (rp : r ≠ p)
      (rq : r ≠ q) (pq : p ≠ q) (e : ¬ C.Adj r p) (f : ¬ C.Adj r q) : C.Adj p q := by
    by_contra g
    have h := small {r,p,q} (by grind) (by unfold Good; grind [SimpleGraph.adj_comm,SimpleGraph.irrefl])
    simp [rp,rq,pq] at h
  obtain ⟨r,hr,rx⟩ : ∃ r ∈ I, ∀ z ∈ I, C.Adj x z → C.Adj x r := by
    by_cases ex : ∃ z ∈ I, C.Adj x z
    · obtain ⟨r,hr,e⟩ := ex; exact ⟨r,hr,fun _ _ _ => e⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < I.card by omega)
    exact ⟨r,hr,by grind⟩
  have bound := small (nb C I r) (trace_sub _ _ _) (fun _ h _ k =>
    not_adj_of_cliqueFree_three ht (mem_filter.mp h).2 (mem_filter.mp k).2)
  have h2 : 1 < ((I.erase r) \ nb C I r).card := by
    have sub : nb C I r ⊆ I.erase r := fun _ h => mem_erase.mpr ⟨(mem_filter.mp h).2.ne', (mem_filter.mp h).1⟩
    rw [card_sdiff_of_subset sub,card_erase_of_mem hr]; omega
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp h2
  simp only [mem_sdiff,mem_erase,nb,mem_filter] at hp hq
  have ep := triple r p q hr hp.1.2 hq.1.2 hp.1.1.symm hq.1.1.symm pq (by grind) (by grind)
  obtain ⟨u,t,hu,ht',ut,xu,eu⟩ : ∃ u t, u ∈ I ∧ t ∈ I ∧ u ≠ t ∧ ¬ C.Adj x u ∧
      (r ≠ u ∧ r ≠ t ∧ ¬ C.Adj r u ∧ ¬ C.Adj r t ∧ C.Adj u t) := by
    by_cases xp : C.Adj x p
    · have := not_adj_of_cliqueFree_three ht xp.symm ep
      exact ⟨q,p,by grind [SimpleGraph.adj_comm]⟩
    exact ⟨p,q,by grind⟩
  obtain ⟨b,hb,d,hd,bd,bn,dn⟩ := two_left hc hr hu ht' eu.1 eu.2.1 ut
  simp at bn dn
  have forced (z) (hz : z ∈ I) (zr : z ≠ r) (zu : z ≠ u) (zt : z ≠ t) : C.Adj r z := by
    by_contra h
    exact not_adj_of_cliqueFree_three ht (triple r z u hr hz hu zr.symm eu.1 zu h eu.2.2.1)
      (triple r z t hr hz ht' zr.symm eu.2.1 zt h eu.2.2.2.1) eu.2.2.2.2
  have rb := forced b hb (by grind) (by grind) (by grind)
  have rd := forced d hd (by grind) (by grind) (by grind)
  have xb : ¬ C.Adj x b := fun e => not_adj_of_cliqueFree_three ht (rx b hb e) e rb
  have xd : ¬ C.Adj x d := fun e => not_adj_of_cliqueFree_three ht (rx d hd e) e rd
  have ebd := not_adj_of_cliqueFree_three ht rb rd
  by_cases bt : C.Adj b t
  · have bu := not_adj_of_cliqueFree_three ht bt.symm eu.2.2.2.2.symm
    have ud : C.Adj u d := by
      by_contra h
      exact ebd (triple u b d hu hb hd (by grind) (by grind) bd (fun e => bu e.symm) h)
    have dt := not_adj_of_cliqueFree_three ht ud eu.2.2.2.2
    exact ⟨d,hd,u,hu,t,ht',b,hb,by simp; grind [SimpleGraph.adj_comm]⟩
  have td : C.Adj t d := by
    by_contra h
    exact ebd (triple t b d ht' hb hd (by grind) (by grind) bd (by grind [SimpleGraph.adj_comm]) h)
  have ud := not_adj_of_cliqueFree_three ht eu.2.2.2.2.symm td
  exact ⟨b,hb,u,hu,t,ht',d,hd,by simp; grind⟩

lemma four (ht : C.CliqueFree 3) (hm : ∀ J, Good C J → J.card ≤ 4) : Fits C := by
  obtain ⟨a,v,av,e,h⟩ := pair ht hm
  let U := C.neighborFinset a ∪ C.neighborFinset v
  have many : 5 ≤ (insert a (insert v U))ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_insert_le a (insert v U)
    have := card_insert_le v U
    change U.card ≤ 6 at h
    omega
  obtain ⟨S,hs,sc⟩ := exists_subset_card_eq many
  have ok (z) (hz : z ∈ S) : z ≠ a ∧ z ≠ v ∧ ¬ C.Adj a z ∧ ¬ C.Adj v z := by
    simpa [U] using hs hz
  have small (J) (hj : J ⊆ S) (gj : Good C J) : J.card ≤ 2 := by
    have va : v ∉ J := fun h => (ok v (hj h)).2.1 rfl
    have aa : a ∉ insert v J := by simp [av,show a ∉ J from fun h => (ok a (hj h)).1 rfl]
    have g := add_free gj (v := v) (fun z hz => (ok z (hj hz)).2.2.2)
    have l := hm _ (add_free g (v := a) (by simp [e]; exact fun z hz => (ok z (hj hz)).2.2.1))
    rw [card_insert_of_notMem aa,card_insert_of_notMem va] at l
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (insert v (S ∪ C.neighborFinset a))).card < (univ : Finset V).card by
      have := card_insert_le a (insert v (S ∪ C.neighborFinset a))
      have := card_insert_le v (S ∪ C.neighborFinset a)
      have := card_union_le S (C.neighborFinset a)
      have := hm _ (neighbor_indep ht a)
      rw [card_univ,Fintype.card_fin]; omega)
  simp at hx
  obtain ⟨b,hb,u,hu,t,ht',d,hd,nd,edges⟩ := path ht sc x small
  simp at nd
  apply slots a b u t x v d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

end SevenTree

open SevenTree

theorem result : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro C ht
  change Fits C
  by_cases h7 : ∃ J, Good C J ∧ 7 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h7
    exact emb_of_finset (mask := 8757838336) C J s hj
  push Not at h7
  by_cases h6 : ∃ J, Good C J ∧ 6 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h6
    exact six ht hj (by have := h7 J hj; omega) (fun K hk => Nat.le_of_lt_succ (h7 K hk))
  push Not at h6
  by_cases h5 : ∃ J, Good C J ∧ 5 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h5
    exact five ht hj (by have := h6 J hj; omega) (fun K hk => Nat.le_of_lt_succ (h6 K hk))
  push Not at h5
  exact four ht (fun K hk => Nat.le_of_lt_succ (h5 K hk))

end Child0

namespace Child1

-- Credit: @GusEllerm

open SimpleGraph Finset
open scoped Classical

private theorem not_adj_common_nbr {C : SimpleGraph (Fin 13)} (ht : C.CliqueFree 3)
    {u v z : Fin 13} (huv : C.Adj u v) (huz : C.Adj u z) (hvz : C.Adj v z) : False :=
  ht {u, v, z} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, z, huv, huz, hvz, rfl⟩)

private theorem mask_bit_3 : (33688088 : ℕ).testBit 3 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_4 : (33688088 : ℕ).testBit 4 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_9 : (33688088 : ℕ).testBit 9 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_11 : (33688088 : ℕ).testBit 11 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_17 : (33688088 : ℕ).testBit 17 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private def vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α) : Fin 7 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6

private theorem vec7_inj {α : Type*} {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6)
    (h56 : v5 ≠ v6) :
    Function.Injective (vec7 v0 v1 v2 v3 v4 v5 v6) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

private theorem no_indep5 {C : SimpleGraph (Fin 13)}
    (hno5 : ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)))
    {S : Finset (Fin 13)} (hcard : 5 ≤ S.card) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ C.Adj x y) : False := by
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hcard
  let g : Fin 5 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
  exact hno5 ⟨g, fun i j _ =>
    hind (g i) (hTS (orderEmbOfFin_mem T hTcard i)) (g j) (hTS (orderEmbOfFin_mem T hTcard j))⟩

private theorem sum_deg_even (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) :
    Even (∑ u ∈ S, (S.filter (C.Adj u)).card) := by
  have h1 : (∑ u ∈ S, (S.filter (C.Adj u)).card) =
      ((S ×ˢ S).filter (fun p => C.Adj p.1 p.2)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  rw [h1]
  set A := (S ×ˢ S).filter (fun p => C.Adj p.1 p.2 ∧ p.1 < p.2)
  set B := (S ×ˢ S).filter (fun p => C.Adj p.1 p.2 ∧ p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact lt_asymm (mem_filter.mp hpA).2.2 (mem_filter.mp hpB).2.2
  have hunion : (S ×ˢ S).filter (fun p => C.Adj p.1 p.2) = A ∪ B := by
    ext p
    simp only [A, B, mem_union, mem_filter]
    constructor
    · intro ⟨hp, hadj⟩
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact Or.inl ⟨hp, hadj, hlt⟩
      · exact Or.inr ⟨hp, hadj, hgt⟩
    · rintro (⟨hp, hadj, _⟩ | ⟨hp, hadj, _⟩) <;> exact ⟨hp, hadj⟩
  have hcardAB : A.card = B.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hadj, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm, hlt⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hmem, hadj, hgt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj.symm, hgt⟩, rfl⟩
  rw [hunion, card_union_of_disjoint hdisj, hcardAB]
  exact ⟨B.card, rfl⟩

private theorem embed_c5_iso {C : SimpleGraph (Fin 13)} {v0 v1 v2 v3 v4 x y : Fin 13}
    (h01_ne : v0 ≠ v1) (h02_ne : v0 ≠ v2) (h03_ne : v0 ≠ v3) (h04_ne : v0 ≠ v4)
    (h12_ne : v1 ≠ v2) (h13_ne : v1 ≠ v3) (h14_ne : v1 ≠ v4)
    (h23_ne : v2 ≠ v3) (h24_ne : v2 ≠ v4) (h34_ne : v3 ≠ v4)
    (hx_ne : v0 ≠ x ∧ v1 ≠ x ∧ v2 ≠ x ∧ v3 ≠ x ∧ v4 ≠ x)
    (hy_ne : v0 ≠ y ∧ v1 ≠ y ∧ v2 ≠ y ∧ v3 ≠ y ∧ v4 ≠ y)
    (hxy_ne : x ≠ y)
    (h01_no : ¬ C.Adj v0 v1) (h02_no : ¬ C.Adj v0 v2) (h34_no : ¬ C.Adj v3 v4)
    (h13_no : ¬ C.Adj v1 v3) (h24_no : ¬ C.Adj v2 v4) (hxy_no : ¬ C.Adj x y)
    (hx_no : ¬ C.Adj x v0 ∧ ¬ C.Adj x v1 ∧ ¬ C.Adj x v2 ∧ ¬ C.Adj x v3 ∧ ¬ C.Adj x v4)
    (hy_no : ¬ C.Adj y v0 ∧ ¬ C.Adj y v1 ∧ ¬ C.Adj y v2 ∧ ¬ C.Adj y v3 ∧ ¬ C.Adj y v4) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  let eFun : Fin 7 → Fin 13 := vec7 v0 v1 v2 v3 v4 x y
  have heInj : Function.Injective eFun :=
    vec7_inj h01_ne h02_ne h03_ne h04_ne hx_ne.1 hy_ne.1
      h12_ne h13_ne h14_ne hx_ne.2.1 hy_ne.2.1
      h23_ne h24_ne hx_ne.2.2.1 hy_ne.2.2.1
      h34_ne hx_ne.2.2.2.1 hy_ne.2.2.2.1
      hx_ne.2.2.2.2 hy_ne.2.2.2.2 hxy_ne
  have h5no : ∀ j : Fin 7, j ≠ 5 → ¬ C.Adj x (eFun j) := by
    intro j hj
    fin_cases j
    · exact hx_no.1
    · exact hx_no.2.1
    · exact hx_no.2.2.1
    · exact hx_no.2.2.2.1
    · exact hx_no.2.2.2.2
    · exact absurd rfl hj
    · exact hxy_no
  have h6no : ∀ j : Fin 7, j ≠ 6 → ¬ C.Adj y (eFun j) := by
    intro j hj
    fin_cases j
    · exact hy_no.1
    · exact hy_no.2.1
    · exact hy_no.2.2.1
    · exact hy_no.2.2.2.1
    · exact hy_no.2.2.2.2
    · exact fun h => hxy_no h.symm
    · exact absurd rfl hj
  have hsmall : ∀ i j : Fin 7, i.val < j.val → j.val < 5 →
      (33688088 : ℕ).testBit (i.val * 7 + j.val) = false → ¬ C.Adj (eFun i) (eFun j) := by
    intro i j hij hj5 hbit
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; revert hij hj5; decide)
      | exact h01_no
      | exact h02_no
      | exact h13_no
      | exact h24_no
      | exact h34_no
      | exact absurd (by simpa using hbit) (by rw [mask_bit_3]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_4]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_9]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_11]; decide)
      | exact absurd (by simpa using hbit) (by rw [mask_bit_17]; decide)
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi5 : i = 5
  · subst hi5; exact h5no j hij.symm
  · by_cases hj5 : j = 5
    · subst hj5; exact fun h => h5no i hij h.symm
    · by_cases hi6 : i = 6
      · subst hi6; exact h6no j hij.symm
      · by_cases hj6 : j = 6
        · subst hj6; exact fun h => h6no i hij h.symm
        · have hi_lt : i.val < 5 := by omega
          have hj_lt : j.val < 5 := by omega
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hbit
            exact hsmall i j hlt hj_lt hbit
          · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hbit
            exact fun h => hsmall j i hgt hi_lt hbit h.symm

theorem result :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro C ht _l _hl hno5
  have hdeg_le : ∀ v : Fin 13, C.degree v ≤ 4 := by
    intro v
    by_contra hgt
    push Not at hgt
    exact no_indep5 hno5 (by rwa [C.card_neighborFinset_eq_degree])
      (OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.neighbor_indep ht v)
  have hdeg_ge : ∀ v : Fin 13, 4 ≤ C.degree v := by
    intro v
    by_contra hlt
    push Not at hlt
    set S : Finset (Fin 13) := univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hScard : 9 ≤ S.card := by
      have hi : (insert v (C.neighborFinset v)).card = C.degree v + 1 := by
        rw [card_insert_of_notMem hvN, C.card_neighborFinset_eq_degree]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hi]
      omega
    have hvS : ∀ z ∈ S, z ≠ v ∧ ¬ C.Adj v z := by
      intro z hz
      have h := (mem_sdiff.mp hz).2
      simp only [mem_insert, C.mem_neighborFinset, not_or] at h
      exact h
    by_cases h4 : ∃ u ∈ S, 4 ≤ (S.filter (C.Adj u)).card
    · obtain ⟨u, _, hdu⟩ := h4
      set J := S.filter (C.Adj u)
      have hvJ : v ∉ J := fun hv => (hvS v (filter_subset _ _ hv)).1 rfl
      refine no_indep5 hno5 (S := insert v J) (by rw [card_insert_of_notMem hvJ]; omega) ?_
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact C.loopless.irrefl _
      · exact (hvS b (filter_subset _ _ hb)).2
      · exact fun h => (hvS a (filter_subset _ _ ha)).2 h.symm
      · exact fun hab => not_adj_common_nbr ht hab (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm
    · push Not at h4
      have hex_u : ∃ u ∈ S, 6 ≤ (S \ insert u (S.filter (C.Adj u))).card := by
        by_cases h10 : 10 ≤ S.card
        · obtain ⟨u, huS⟩ := card_pos.mp (by omega : 0 < S.card)
          refine ⟨u, huS, ?_⟩
          have huN : u ∉ S.filter (C.Adj u) := by simp
          have hsub : insert u (S.filter (C.Adj u)) ⊆ S :=
            insert_subset_iff.mpr ⟨huS, filter_subset _ _⟩
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem huN]
          have := h4 u huS
          omega
        · have hS9 : S.card = 9 := by omega
          have hex2 : ∃ u ∈ S, (S.filter (C.Adj u)).card ≤ 2 := by
            by_contra hall3
            push Not at hall3
            have heq3 : ∀ u ∈ S, (S.filter (C.Adj u)).card = 3 := fun u hu => by
              have := h4 u hu; have := hall3 u hu; omega
            have hsum : (∑ u ∈ S, (S.filter (C.Adj u)).card) = 27 := by
              rw [sum_congr rfl heq3, sum_const, hS9]; rfl
            have hev := sum_deg_even C S
            rw [hsum] at hev
            obtain ⟨k, hk⟩ := hev
            omega
          obtain ⟨u, huS, hdu2⟩ := hex2
          refine ⟨u, huS, ?_⟩
          have huN : u ∉ S.filter (C.Adj u) := by simp
          have hsub : insert u (S.filter (C.Adj u)) ⊆ S :=
            insert_subset_iff.mpr ⟨huS, filter_subset _ _⟩
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem huN, hS9]
          omega
      obtain ⟨u, huS, hS'card⟩ := hex_u
      set S' := S \ insert u (S.filter (C.Adj u))
      obtain ⟨J, hJS', hJcard, hJind⟩ :=
        OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.exists_indep_three
          C ht S' hS'card
      have huS' : ∀ z ∈ S', z ∈ S ∧ z ≠ u ∧ ¬ C.Adj u z := by
        intro z hz
        obtain ⟨hzS, hznot⟩ := mem_sdiff.mp hz
        simp only [mem_insert, mem_filter, not_or, not_and] at hznot
        exact ⟨hzS, hznot.1, hznot.2 hzS⟩
      have huJ : u ∉ J := fun h => (huS' u (hJS' h)).2.1 rfl
      have hvJ : v ∉ J := fun h => (hvS v (huS' v (hJS' h)).1).1 rfl
      have hvu : v ≠ u := (hvS u huS).1.symm
      have hv_not_uJ : v ∉ insert u J := by simp [hvu, hvJ]
      refine no_indep5 hno5 (S := insert v (insert u J)) ?_ ?_
      · rw [card_insert_of_notMem hv_not_uJ, card_insert_of_notMem huJ, hJcard]
      · intro a ha b hb
        simp only [mem_insert] at ha hb
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
        · exact C.loopless.irrefl _
        · exact (hvS _ huS).2
        · exact (hvS b (huS' b (hJS' hb)).1).2
        · exact fun h => (hvS _ huS).2 h.symm
        · exact C.loopless.irrefl _
        · exact (huS' b (hJS' hb)).2.2
        · exact fun h => (hvS a (huS' a (hJS' ha)).1).2 h.symm
        · exact fun h => (huS' a (hJS' ha)).2.2 h.symm
        · exact hJind a ha b hb
  have hdeg : ∀ v : Fin 13, C.degree v = 4 := fun v => le_antisymm (hdeg_le v) (hdeg_ge v)
  set x : Fin 13 := 0
  set Nx : Finset (Fin 13) := C.neighborFinset x
  have hNxcard : Nx.card = 4 := by rw [C.card_neighborFinset_eq_degree, hdeg x]
  have hxNx : x ∉ Nx := by simp [Nx]
  set U : Finset (Fin 13) := univ \ insert x Nx
  have hUcard : U.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxNx, hNxcard]
  have hdouble : ∑ y ∈ U, (Nx.filter (C.Adj y)).card = 12 := by
    have hswap : (∑ y ∈ U, (Nx.filter (C.Adj y)).card) =
        ∑ z ∈ Nx, (U.filter (C.Adj z)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
      simp [C.adj_comm]
    rw [hswap]
    have hrow : ∀ z ∈ Nx, (U.filter (C.Adj z)).card = 3 := by
      intro z hz
      have hxz : C.Adj x z := (C.mem_neighborFinset x z).mp hz
      have hsub : U.filter (C.Adj z) = (C.neighborFinset z).erase x := by
        ext w
        simp only [U, Nx, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert,
          C.mem_neighborFinset, not_or, mem_erase]
        constructor
        · rintro ⟨⟨hwx, _⟩, hzw⟩
          exact ⟨hwx, hzw⟩
        · rintro ⟨hwx, hzw⟩
          refine ⟨⟨hwx, fun hxw => not_adj_common_nbr ht hxz hxw hzw⟩, hzw⟩
      rw [hsub, card_erase_of_mem ((C.mem_neighborFinset z x).mpr hxz.symm),
        C.card_neighborFinset_eq_degree, hdeg z]
    rw [sum_congr rfl hrow, sum_const, hNxcard]
    rfl
  have hex_y : ∃ y ∈ U, 2 ≤ (Nx.filter (C.Adj y)).card := by
    by_contra hall1
    push Not at hall1
    have hle : (∑ y ∈ U, (Nx.filter (C.Adj y)).card) ≤ ∑ _y ∈ U, 1 :=
      sum_le_sum fun y hy => Nat.le_of_lt_succ (hall1 y hy)
    rw [sum_const, hUcard, smul_eq_mul] at hle
    omega
  obtain ⟨y, hyU, hxy_cap⟩ := hex_y
  have hyx : y ≠ x := by
    have := (mem_sdiff.mp hyU).2
    simp only [mem_insert, not_or] at this
    exact this.1
  have hxy_no : ¬ C.Adj x y := by
    have := (mem_sdiff.mp hyU).2
    simp only [Nx, mem_insert, C.mem_neighborFinset, not_or] at this
    exact this.2
  set Ny : Finset (Fin 13) := C.neighborFinset y
  have hNycard : Ny.card = 4 := by rw [C.card_neighborFinset_eq_degree, hdeg y]
  have hcap_eq : Nx ∩ Ny = Nx.filter (C.Adj y) := by
    ext z
    simp [Ny, C.mem_neighborFinset]
  have hunion_le : (Nx ∪ Ny).card ≤ 6 := by
    have hci := card_union_add_card_inter Nx Ny
    rw [hNxcard, hNycard, hcap_eq] at hci
    omega
  set Forb : Finset (Fin 13) := insert x (insert y (Nx ∪ Ny))
  have hForb_le : Forb.card ≤ 8 := by
    calc Forb.card ≤ (insert y (Nx ∪ Ny)).card + 1 := card_insert_le _ _
      _ ≤ (Nx ∪ Ny).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ 8 := by omega
  set W : Finset (Fin 13) := univ \ Forb
  have hWcard : 5 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨W5, hW5W, hW5card⟩ := exists_subset_card_eq hWcard
  have hW5_prop : ∀ w ∈ W5, w ≠ x ∧ w ≠ y ∧ ¬ C.Adj x w ∧ ¬ C.Adj y w := by
    intro w hw
    have hnot := (mem_sdiff.mp (hW5W hw)).2
    simp only [Forb, Nx, Ny, mem_insert, mem_union, C.mem_neighborFinset, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  have hno_ind3 : ∀ S ⊆ W5, 3 ≤ S.card → (∀ a ∈ S, ∀ b ∈ S, ¬ C.Adj a b) → False := by
    intro S hSW hScard hSind
    have hxS : x ∉ S := fun h => (hW5_prop x (hSW h)).1 rfl
    have hyS : y ∉ S := fun h => (hW5_prop y (hSW h)).2.1 rfl
    have hx_not_yS : x ∉ insert y S := by simp [hyx.symm, hxS]
    refine no_indep5 hno5 (S := insert x (insert y S))
      (by rw [card_insert_of_notMem hx_not_yS, card_insert_of_notMem hyS]; omega) ?_
    intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact C.loopless.irrefl _
    · exact hxy_no
    · exact (hW5_prop b (hSW hb)).2.2.1
    · exact fun h => hxy_no h.symm
    · exact C.loopless.irrefl _
    · exact (hW5_prop b (hSW hb)).2.2.2
    · exact fun h => (hW5_prop a (hSW ha)).2.2.1 h.symm
    · exact fun h => (hW5_prop a (hSW ha)).2.2.2 h.symm
    · exact hSind a ha b hb
  have hW5_deg : ∀ a ∈ W5, (W5.filter (C.Adj a)).card = 2 := by
    intro a ha
    have hle2 : (W5.filter (C.Adj a)).card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      exact hno_ind3 (W5.filter (C.Adj a)) (filter_subset _ _) hgt
        (fun b hb c hc hbc => not_adj_common_nbr ht hbc (mem_filter.mp hb).2.symm (mem_filter.mp hc).2.symm)
    have hge2 : 2 ≤ (W5.filter (C.Adj a)).card := by
      by_contra hlt
      push Not at hlt
      set R := W5 \ insert a (W5.filter (C.Adj a))
      have haN : a ∉ W5.filter (C.Adj a) := by simp
      have hsub : insert a (W5.filter (C.Adj a)) ⊆ W5 := insert_subset_iff.mpr ⟨ha, filter_subset _ _⟩
      have hRcard : 3 ≤ R.card := by
        rw [card_sdiff_of_subset hsub, card_insert_of_notMem haN, hW5card]
        omega
      obtain ⟨T, hTR, hTcard⟩ := exists_subset_card_eq hRcard
      let fT : Fin 3 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
      set b := fT 0; set c := fT 1; set d := fT 2
      have hbR : b ∈ R := hTR (orderEmbOfFin_mem T hTcard 0)
      have hcR : c ∈ R := hTR (orderEmbOfFin_mem T hTcard 1)
      have hdR : d ∈ R := hTR (orderEmbOfFin_mem T hTcard 2)
      have hbc_ne : b ≠ c := fT.injective.ne (by decide)
      have hbd_ne : b ≠ d := fT.injective.ne (by decide)
      have hcd_ne : c ≠ d := fT.injective.ne (by decide)
      have hRprop : ∀ z ∈ R, z ∈ W5 ∧ z ≠ a ∧ ¬ C.Adj a z := by
        intro z hz
        obtain ⟨hzW, hznot⟩ := mem_sdiff.mp hz
        simp only [mem_insert, mem_filter, not_or, not_and] at hznot
        exact ⟨hzW, hznot.1, hznot.2 hzW⟩
      have mk_ind3 : ∀ p q, p ∈ R → q ∈ R → p ≠ q → ¬ C.Adj p q → False := by
        intro p q hpR hqR hpq hno
        have hp := hRprop p hpR
        have hq := hRprop q hqR
        refine hno_ind3 {a, p, q} ?_ ?_ ?_
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact hp.1
          · exact hq.1
        · rw [card_insert_of_notMem (by simp [hp.2.1.symm, hq.2.1.symm]),
            card_insert_of_notMem (by simp [hpq]), card_singleton]
        · intro r hr s hs
          simp only [mem_insert, mem_singleton] at hr hs
          rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
          · exact C.loopless.irrefl _
          · exact hp.2.2
          · exact hq.2.2
          · exact fun h => hp.2.2 h.symm
          · exact C.loopless.irrefl _
          · exact hno
          · exact fun h => hq.2.2 h.symm
          · exact fun h => hno h.symm
          · exact C.loopless.irrefl _
      by_cases hbc : C.Adj b c
      · by_cases hbd : C.Adj b d
        · by_cases hcd : C.Adj c d
          · exact not_adj_common_nbr ht hbc hbd hcd
          · exact mk_ind3 c d hcR hdR hcd_ne hcd
        · exact mk_ind3 b d hbR hdR hbd_ne hbd
      · exact mk_ind3 b c hbR hcR hbc_ne hbc
    omega
  obtain ⟨v0, hv0W⟩ := card_pos.mp (by omega : 0 < W5.card)
  set N0 : Finset (Fin 13) := W5.filter (C.Adj v0)
  have hN0card : N0.card = 2 := hW5_deg v0 hv0W
  let f0 : Fin 2 ↪ Fin 13 := (N0.orderEmbOfFin hN0card).toEmbedding
  set v3 := f0 0; set v4 := f0 1
  have hv3N : v3 ∈ N0 := orderEmbOfFin_mem N0 hN0card 0
  have hv4N : v4 ∈ N0 := orderEmbOfFin_mem N0 hN0card 1
  have hv3W : v3 ∈ W5 := (mem_filter.mp hv3N).1
  have hv4W : v4 ∈ W5 := (mem_filter.mp hv4N).1
  have h03 : C.Adj v0 v3 := (mem_filter.mp hv3N).2
  have h04 : C.Adj v0 v4 := (mem_filter.mp hv4N).2
  have h34_ne : v3 ≠ v4 := f0.injective.ne (by decide)
  have h03_ne : v0 ≠ v3 := h03.ne
  have h04_ne : v0 ≠ v4 := h04.ne
  have h34_no : ¬ C.Adj v3 v4 := fun h => not_adj_common_nbr ht h03 h04 h
  set M : Finset (Fin 13) := W5 \ {v0, v3, v4}
  have hMsub : ({v0, v3, v4} : Finset (Fin 13)) ⊆ W5 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hMcard : M.card = 2 := by
    rw [card_sdiff_of_subset hMsub, hW5card,
      card_insert_of_notMem (by simp [h03_ne, h04_ne]),
      card_insert_of_notMem (by simp [h34_ne]), card_singleton]
  have hN4_M : 1 ≤ (M.filter (C.Adj v4)).card := by
    have hsubN4 : W5.filter (C.Adj v4) ⊆ insert v0 (M.filter (C.Adj v4)) := by
      intro z hz
      obtain ⟨hzW, h4z⟩ := mem_filter.mp hz
      by_cases hz0 : z = v0
      · exact mem_insert.mpr (Or.inl hz0)
      · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzW, ?_⟩, h4z⟩)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz0, fun h => h34_no (h ▸ h4z.symm), h4z.ne'⟩
    have hle := card_le_card hsubN4
    rw [hW5_deg v4 hv4W] at hle
    have hle2 := hle.trans (card_insert_le _ _)
    omega
  obtain ⟨v1, hv1M4⟩ := card_pos.mp hN4_M
  have hv1M : v1 ∈ M := (mem_filter.mp hv1M4).1
  have h41 : C.Adj v4 v1 := (mem_filter.mp hv1M4).2
  have hM2card : (M.erase v1).card = 1 := by rw [card_erase_of_mem hv1M, hMcard]
  obtain ⟨v2, hv2eq⟩ := card_eq_one.mp hM2card
  have hv2e : v2 ∈ M.erase v1 := hv2eq.symm ▸ mem_singleton_self v2
  have h21_ne : v2 ≠ v1 := (mem_erase.mp hv2e).1
  have hv2M : v2 ∈ M := mem_of_mem_erase hv2e
  have hv1W : v1 ∈ W5 := sdiff_subset hv1M
  have hv2W : v2 ∈ W5 := sdiff_subset hv2M
  have hM_ne : ∀ z ∈ M, z ≠ v0 ∧ z ≠ v3 ∧ z ≠ v4 := by
    intro z hz
    have := (mem_sdiff.mp hz).2
    simp only [mem_insert, mem_singleton, not_or] at this
    exact this
  have h10_ne : v1 ≠ v0 := (hM_ne v1 hv1M).1
  have h13_ne : v1 ≠ v3 := (hM_ne v1 hv1M).2.1
  have h14_ne : v1 ≠ v4 := (hM_ne v1 hv1M).2.2
  have h20_ne : v2 ≠ v0 := (hM_ne v2 hv2M).1
  have h23_ne : v2 ≠ v3 := (hM_ne v2 hv2M).2.1
  have h24_ne : v2 ≠ v4 := (hM_ne v2 hv2M).2.2
  have hN0_eq : N0 = {v3, v4} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      have hsurj : (univ.image f0) = N0 := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          obtain ⟨k, _, rfl⟩ := mem_image.mp hw
          exact orderEmbOfFin_mem N0 hN0card k
        · rw [card_image_of_injective _ f0.injective, card_univ, Fintype.card_fin, hN0card]
      rw [← hsurj] at hz
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      fin_cases k <;> simp [v3, v4]
    · rw [card_insert_of_notMem (by simp [h34_ne]), card_singleton, hN0card]
  have h01_no : ¬ C.Adj v0 v1 := by
    intro h
    have hv1N0 : v1 ∈ ({v3, v4} : Finset (Fin 13)) := hN0_eq ▸ mem_filter.mpr ⟨hv1W, h⟩
    simp only [mem_insert, mem_singleton] at hv1N0
    rcases hv1N0 with rfl | rfl <;> contradiction
  have h02_no : ¬ C.Adj v0 v2 := by
    intro h
    have hv2N0 : v2 ∈ ({v3, v4} : Finset (Fin 13)) := hN0_eq ▸ mem_filter.mpr ⟨hv2W, h⟩
    simp only [mem_insert, mem_singleton] at hv2N0
    rcases hv2N0 with rfl | rfl <;> contradiction
  have h24_no : ¬ C.Adj v2 v4 := by
    intro h
    have hsub : ({v0, v1, v2} : Finset (Fin 13)) ⊆ W5.filter (C.Adj v4) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hv0W, h04.symm⟩
      · exact mem_filter.mpr ⟨hv1W, h41⟩
      · exact mem_filter.mpr ⟨hv2W, h.symm⟩
    have hle := card_le_card hsub
    rw [hW5_deg v4 hv4W,
      card_insert_of_notMem (by simp [h10_ne.symm, h20_ne.symm]),
      card_insert_of_notMem (by simp [h21_ne.symm]), card_singleton] at hle
    omega
  have hW5_eq : W5 = {v0, v1, v2, v3, v4} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      by_cases h1 : z ∈ ({v0, v3, v4} : Finset (Fin 13))
      · simp only [mem_insert, mem_singleton] at h1 ⊢; tauto
      · have hzM : z ∈ M := mem_sdiff.mpr ⟨hz, h1⟩
        by_cases hz1 : z = v1
        · simp [hz1]
        · have hz2 : z = v2 := mem_singleton.mp (hv2eq ▸ mem_erase.mpr ⟨hz1, hzM⟩)
          simp [hz2]
    · rw [hW5card,
        card_insert_of_notMem (by simp [h10_ne.symm, h20_ne.symm, h03_ne, h04_ne]),
        card_insert_of_notMem (by simp [h21_ne.symm, h13_ne, h14_ne]),
        card_insert_of_notMem (by simp [h23_ne, h24_ne]),
        card_insert_of_notMem (by simp [h34_ne]), card_singleton]
  have hN2_eq : W5.filter (C.Adj v2) = {v1, v3} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨hzW, h2z⟩ := mem_filter.mp hz
      rw [hW5_eq] at hzW
      simp only [mem_insert, mem_singleton] at hzW ⊢
      rcases hzW with rfl | rfl | rfl | rfl | rfl
      · exact absurd h2z.symm h02_no
      · exact Or.inl rfl
      · exact absurd h2z (C.loopless.irrefl _)
      · exact Or.inr rfl
      · exact absurd h2z h24_no
    · rw [card_insert_of_notMem (by simp [h13_ne]), card_singleton, hW5_deg v2 hv2W]
  have h21 : C.Adj v2 v1 := (mem_filter.mp (hN2_eq.symm ▸ mem_insert_self v1 {v3})).2
  have h23 : C.Adj v2 v3 := (mem_filter.mp (hN2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v3))).2
  have h13_no : ¬ C.Adj v1 v3 := fun h => not_adj_common_nbr ht h21 h23 h
  exact embed_c5_iso h10_ne.symm h20_ne.symm h03_ne h04_ne h21_ne.symm h13_ne h14_ne h23_ne h24_ne h34_ne
    ⟨(hW5_prop _ hv0W).1, (hW5_prop _ hv1W).1, (hW5_prop _ hv2W).1, (hW5_prop _ hv3W).1, (hW5_prop _ hv4W).1⟩
    ⟨(hW5_prop _ hv0W).2.1, (hW5_prop _ hv1W).2.1, (hW5_prop _ hv2W).2.1, (hW5_prop _ hv3W).2.1, (hW5_prop _ hv4W).2.1⟩
    hyx.symm h01_no h02_no h34_no h13_no h24_no hxy_no
    ⟨(hW5_prop _ hv0W).2.2.1, (hW5_prop _ hv1W).2.2.1, (hW5_prop _ hv2W).2.2.1, (hW5_prop _ hv3W).2.2.1, (hW5_prop _ hv4W).2.2.1⟩
    ⟨(hW5_prop _ hv0W).2.2.2, (hW5_prop _ hv1W).2.2.2, (hW5_prop _ hv2W).2.2.2, (hW5_prop _ hv3W).2.2.2, (hW5_prop _ hv4W).2.2.2⟩

end Child1

namespace Child2

-- Credit: @GusEllerm

open SimpleGraph Finset
open scoped Classical

private theorem not_adj_common_nbr {C : SimpleGraph (Fin 13)} (ht : C.CliqueFree 3)
    {u v z : Fin 13} (huv : C.Adj u v) (huz : C.Adj u z) (hvz : C.Adj v z) : False :=
  ht {u, v, z} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, z, huv, huz, hvz, rfl⟩)

private theorem mask_bit_3 : (33688088 : ℕ).testBit 3 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_4 : (33688088 : ℕ).testBit 4 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_9 : (33688088 : ℕ).testBit 9 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_11 : (33688088 : ℕ).testBit 11 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_17 : (33688088 : ℕ).testBit 17 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num
private theorem mask_bit_25 : (33688088 : ℕ).testBit 25 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private def vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α) : Fin 7 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6

private theorem vec7_inj {α : Type*} {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6)
    (h56 : v5 ≠ v6) :
    Function.Injective (vec7 v0 v1 v2 v3 v4 v5 v6) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

private theorem extend_subset {α : Type*} [DecidableEq α] {A S : Finset α} {k : ℕ}
    (hAS : A ⊆ S) (hAk : A.card ≤ k) (hkS : k ≤ S.card) :
    ∃ B, A ⊆ B ∧ B ⊆ S ∧ B.card = k := by
  have hdiff : k - A.card ≤ (S \ A).card := by
    rw [card_sdiff_of_subset hAS]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hdiff
  refine ⟨A ∪ D, subset_union_left, union_subset hAS (hDsub.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right hDsub), hDcard]
  omega

private theorem embed_B2 {C : SimpleGraph (Fin 13)} {I U2 U3 : Finset (Fin 13)} {u v : Fin 13}
    (hIcard : I.card = 5) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (huv_ne : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I) (huv_no : ¬ C.Adj u v)
    (hU2sub : U2 ⊆ U3) (hU3sub : U3 ⊆ I) (hU2card : U2.card = 2) (hU3card : U3.card = 3)
    (huN : I.filter (C.Adj u) ⊆ U2) (hvN : I.filter (C.Adj v) ⊆ U3) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  set U1 : Finset (Fin 13) := U3 \ U2
  have hU1card : U1.card = 1 := by rw [card_sdiff_of_subset hU2sub, hU3card, hU2card]
  set UR : Finset (Fin 13) := I \ U3
  have hURcard : UR.card = 2 := by rw [card_sdiff_of_subset hU3sub, hIcard, hU3card]
  let f1 : Fin 1 ↪ Fin 13 := (U1.orderEmbOfFin hU1card).toEmbedding
  let f2 : Fin 2 ↪ Fin 13 := (U2.orderEmbOfFin hU2card).toEmbedding
  let fR : Fin 2 ↪ Fin 13 := (UR.orderEmbOfFin hURcard).toEmbedding
  have hf1_mem : ∀ k, f1 k ∈ U1 := fun k => orderEmbOfFin_mem U1 hU1card k
  have hf2_mem : ∀ k, f2 k ∈ U2 := fun k => orderEmbOfFin_mem U2 hU2card k
  have hfR_mem : ∀ k, fR k ∈ UR := fun k => orderEmbOfFin_mem UR hURcard k
  have hf1_I : ∀ k, f1 k ∈ I := fun k => hU3sub (sdiff_subset (hf1_mem k))
  have hf2_I : ∀ k, f2 k ∈ I := fun k => hU3sub (hU2sub (hf2_mem k))
  have hfR_I : ∀ k, fR k ∈ I := fun k => sdiff_subset (hfR_mem k)
  have h12 : ∀ a b, f1 a ≠ f2 b := fun a b h =>
    (mem_sdiff.mp (hf1_mem a)).2 (h ▸ hf2_mem b)
  have h1R : ∀ a b, f1 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (h ▸ sdiff_subset (hf1_mem a))
  have h2R : ∀ a b, f2 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (h ▸ hU2sub (hf2_mem a))
  have hu_not_U1 : ∀ k, ¬ C.Adj u (f1 k) := fun k hadj =>
    (mem_sdiff.mp (hf1_mem k)).2 (huN (mem_filter.mpr ⟨hf1_I k, hadj⟩))
  have hu_not_UR : ∀ k, ¬ C.Adj u (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (hU2sub (huN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  have hv_not_UR : ∀ k, ¬ C.Adj v (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (hvN (mem_filter.mpr ⟨hfR_I k, hadj⟩))
  let eFun : Fin 7 → Fin 13 := vec7 (f1 0) u (f2 0) v (f2 1) (fR 0) (fR 1)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (fun h => huI (h ▸ hf1_I 0)) (h12 0 0) (fun h => hvI (h ▸ hf1_I 0))
      (h12 0 1) (h1R 0 0) (h1R 0 1)
      (fun h => huI (h.symm ▸ hf2_I 0)) huv_ne (fun h => huI (h.symm ▸ hf2_I 1))
      (fun h => huI (h.symm ▸ hfR_I 0)) (fun h => huI (h.symm ▸ hfR_I 1))
      (fun h => hvI (h ▸ hf2_I 0)) (f2.injective.ne (by decide)) (h2R 0 0) (h2R 0 1)
      (fun h => hvI (h.symm ▸ hf2_I 1)) (fun h => hvI (h.symm ▸ hfR_I 0))
      (fun h => hvI (h.symm ▸ hfR_I 1))
      (h2R 1 0) (h2R 1 1)
      (fR.injective.ne (by decide))
  have hmemI : ∀ i : Fin 7, i ≠ 1 → i ≠ 3 → eFun i ∈ I := by
    intro i h1 h3
    fin_cases i
    · exact hf1_I 0
    · exact absurd rfl h1
    · exact hf2_I 0
    · exact absurd rfl h3
    · exact hf2_I 1
    · exact hfR_I 0
    · exact hfR_I 1
  have h1not : ∀ j : Fin 7, j ≠ 1 →
      (33688088 : ℕ).testBit ((min (1 : Fin 7) j).val * 7 + (max (1 : Fin 7) j).val) = false →
      ¬ C.Adj u (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact hu_not_U1 0
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_9]; decide)
    · exact huv_no
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_11]; decide)
    · exact hu_not_UR 0
    · exact hu_not_UR 1
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj v (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact fun h => huv_no h.symm
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hv_not_UR 0
    · exact hv_not_UR 1
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi1 : i = 1
  · subst hi1; exact h1not j hij.symm hbit
  · by_cases hj1 : j = 1
    · subst hj1; rw [min_comm, max_comm] at hbit; exact fun h => h1not i hij hbit h.symm
    · by_cases hi3 : i = 3
      · subst hi3; exact h3not j hij.symm hbit
      · by_cases hj3 : j = 3
        · subst hj3; rw [min_comm, max_comm] at hbit; exact fun h => h3not i hij hbit h.symm
        · exact hIind _ (hmemI i hi1 hi3) _ (hmemI j hj1 hj3)

private theorem embed_B1 {C : SimpleGraph (Fin 13)} {I A1 A2 : Finset (Fin 13)} {u v : Fin 13}
    (hIcard : I.card = 5) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (huv_ne : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I)
    (hA1sub : A1 ⊆ I) (hA2sub : A2 ⊆ I) (hdisj : Disjoint A1 A2)
    (hA1card : A1.card = 1) (hA2card : A2.card = 2)
    (huN : I.filter (C.Adj u) ⊆ A1) (hvN : I.filter (C.Adj v) ⊆ A2) :
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  set AR : Finset (Fin 13) := I \ (A1 ∪ A2)
  have hARcard : AR.card = 2 := by
    rw [card_sdiff_of_subset (union_subset hA1sub hA2sub), card_union_of_disjoint hdisj,
      hIcard, hA1card, hA2card]
  let f1 : Fin 1 ↪ Fin 13 := (A1.orderEmbOfFin hA1card).toEmbedding
  let f2 : Fin 2 ↪ Fin 13 := (A2.orderEmbOfFin hA2card).toEmbedding
  let fR : Fin 2 ↪ Fin 13 := (AR.orderEmbOfFin hARcard).toEmbedding
  have hf1_mem : ∀ k, f1 k ∈ A1 := fun k => orderEmbOfFin_mem A1 hA1card k
  have hf2_mem : ∀ k, f2 k ∈ A2 := fun k => orderEmbOfFin_mem A2 hA2card k
  have hfR_mem : ∀ k, fR k ∈ AR := fun k => orderEmbOfFin_mem AR hARcard k
  have hf1_I : ∀ k, f1 k ∈ I := fun k => hA1sub (hf1_mem k)
  have hf2_I : ∀ k, f2 k ∈ I := fun k => hA2sub (hf2_mem k)
  have hfR_I : ∀ k, fR k ∈ I := fun k => sdiff_subset (hfR_mem k)
  have h12 : ∀ a b, f1 a ≠ f2 b := fun a b h =>
    Finset.disjoint_left.mp hdisj (hf1_mem a) (h ▸ hf2_mem b)
  have h1R : ∀ a b, f1 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (mem_union_left _ (h ▸ hf1_mem a))
  have h2R : ∀ a b, f2 a ≠ fR b := fun a b h =>
    (mem_sdiff.mp (hfR_mem b)).2 (mem_union_right _ (h ▸ hf2_mem a))
  have hu_not_A2 : ∀ k, ¬ C.Adj u (f2 k) := fun k hadj =>
    Finset.disjoint_left.mp hdisj (huN (mem_filter.mpr ⟨hf2_I k, hadj⟩)) (hf2_mem k)
  have hu_not_AR : ∀ k, ¬ C.Adj u (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (mem_union_left _ (huN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  have hv_not_A1 : ∀ k, ¬ C.Adj v (f1 k) := fun k hadj =>
    Finset.disjoint_left.mp hdisj (hf1_mem k) (hvN (mem_filter.mpr ⟨hf1_I k, hadj⟩))
  have hv_not_AR : ∀ k, ¬ C.Adj v (fR k) := fun k hadj =>
    (mem_sdiff.mp (hfR_mem k)).2 (mem_union_right _ (hvN (mem_filter.mpr ⟨hfR_I k, hadj⟩)))
  let eFun : Fin 7 → Fin 13 := vec7 (f2 0) (f2 1) (f1 0) u v (fR 0) (fR 1)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (f2.injective.ne (by decide)) (h12 0 0).symm (fun h => huI (h ▸ hf2_I 0))
      (fun h => hvI (h ▸ hf2_I 0)) (h2R 0 0) (h2R 0 1)
      (h12 0 1).symm (fun h => huI (h ▸ hf2_I 1)) (fun h => hvI (h ▸ hf2_I 1))
      (h2R 1 0) (h2R 1 1)
      (fun h => huI (h ▸ hf1_I 0)) (fun h => hvI (h ▸ hf1_I 0)) (h1R 0 0) (h1R 0 1)
      huv_ne (fun h => huI (h.symm ▸ hfR_I 0)) (fun h => huI (h.symm ▸ hfR_I 1))
      (fun h => hvI (h.symm ▸ hfR_I 0)) (fun h => hvI (h.symm ▸ hfR_I 1))
      (fR.injective.ne (by decide))
  have hmemI : ∀ i : Fin 7, i ≠ 3 → i ≠ 4 → eFun i ∈ I := by
    intro i h3 h4
    fin_cases i
    · exact hf2_I 0
    · exact hf2_I 1
    · exact hf1_I 0
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact hfR_I 0
    · exact hfR_I 1
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj u (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact hu_not_A2 1
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hu_not_AR 0
    · exact hu_not_AR 1
  have h4not : ∀ j : Fin 7, j ≠ 4 →
      (33688088 : ℕ).testBit ((min (4 : Fin 7) j).val * 7 + (max (4 : Fin 7) j).val) = false →
      ¬ C.Adj v (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_4]; decide)
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_11]; decide)
    · exact hv_not_A1 0
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_25]; decide)
    · exact absurd rfl hj
    · exact hv_not_AR 0
    · exact hv_not_AR 1
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi3 : i = 3
  · subst hi3; exact h3not j hij.symm hbit
  · by_cases hj3 : j = 3
    · subst hj3; rw [min_comm, max_comm] at hbit; exact fun h => h3not i hij hbit h.symm
    · by_cases hi4 : i = 4
      · subst hi4; exact h4not j hij.symm hbit
      · by_cases hj4 : j = 4
        · subst hj4; rw [min_comm, max_comm] at hbit; exact fun h => h4not i hij hbit h.symm
        · exact hIind _ (hmemI i hi3 hi4) _ (hmemI j hj3 hj4)

theorem result :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro C ht l hl hno6
  set I : Finset (Fin 13) := univ.image l
  have hIcard : I.card = 5 := by
    rw [card_image_of_injective _ l.injective, card_univ, Fintype.card_fin]
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij
  set R : Finset (Fin 13) := univ \ I
  have hRcard : R.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  set H : Finset (Fin 13) := R.filter (fun u => 3 ≤ (I.filter (C.Adj u)).card)
  have hHind : ∀ u ∈ H, ∀ v ∈ H, ¬ C.Adj u v := by
    intro u hu v hv huv
    have hdu := (mem_filter.mp hu).2
    have hdv := (mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      exact not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
    have hle : (I.filter (C.Adj u)).card + (I.filter (C.Adj v)).card ≤ I.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega
  have hHle : H.card ≤ 5 := by
    by_contra hbig
    push Not at hbig
    obtain ⟨S, hSH, hScard⟩ := exists_subset_card_eq (show 6 ≤ H.card by omega)
    let g : Fin 6 ↪ Fin 13 := (S.orderEmbOfFin hScard).toEmbedding
    exact hno6 ⟨g, fun i j _ =>
      hHind (g i) (hSH (orderEmbOfFin_mem S hScard i)) (g j) (hSH (orderEmbOfFin_mem S hScard j))⟩
  have hHR : H ⊆ R := filter_subset _ _
  set L : Finset (Fin 13) := R \ H
  have hLcard : 3 ≤ L.card := by
    rw [card_sdiff_of_subset hHR, hRcard]
    omega
  have hLdeg : ∀ u ∈ L, (I.filter (C.Adj u)).card ≤ 2 := by
    intro u hu
    have huR : u ∈ R := sdiff_subset hu
    have huH : u ∉ H := (mem_sdiff.mp hu).2
    by_contra hgt
    push Not at hgt
    exact huH (mem_filter.mpr ⟨huR, hgt⟩)
  by_cases h1 : ∃ u ∈ L, (I.filter (C.Adj u)).card ≤ 1
  · obtain ⟨u, huL, hdu⟩ := h1
    have hLe : 1 ≤ (L.erase u).card := by
      rw [card_erase_of_mem huL]
      omega
    obtain ⟨v, hvLe⟩ := card_pos.mp hLe
    have hvu : v ≠ u := (mem_erase.mp hvLe).1
    have hvL : v ∈ L := mem_of_mem_erase hvLe
    have hdv : (I.filter (C.Adj v)).card ≤ 2 := hLdeg v hvL
    have huI : u ∉ I := (mem_sdiff.mp (sdiff_subset huL)).2
    have hvI : v ∉ I := (mem_sdiff.mp (sdiff_subset hvL)).2
    set Nu := I.filter (C.Adj u)
    set Nv := I.filter (C.Adj v)
    by_cases hdisj : Disjoint Nu Nv
    · have hNu_sub : Nu ⊆ I \ Nv := by
        intro z hz
        exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1, Finset.disjoint_left.mp hdisj hz⟩
      have hNvI : Nv ⊆ I := filter_subset _ _
      have hIv_card : 1 ≤ (I \ Nv).card := by
        rw [card_sdiff_of_subset hNvI, hIcard]
        omega
      obtain ⟨A1, hNuA1, hA1sub, hA1card⟩ := extend_subset hNu_sub hdu hIv_card
      have hdisj_A1Nv : Disjoint A1 Nv := disjoint_sdiff_self_left.mono_left hA1sub
      have hNv_sub : Nv ⊆ I \ A1 := by
        intro z hz
        exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1, Finset.disjoint_right.mp hdisj_A1Nv hz⟩
      have hIA1_card : 2 ≤ (I \ A1).card := by
        rw [card_sdiff_of_subset (hA1sub.trans sdiff_subset), hIcard, hA1card]
        omega
      obtain ⟨A2, hNvA2, hA2sub, hA2card⟩ := extend_subset hNv_sub hdv hIA1_card
      exact embed_B1 hIcard hIind hvu.symm huI hvI (hA1sub.trans sdiff_subset)
        (hA2sub.trans sdiff_subset) (disjoint_sdiff.mono_right hA2sub) hA1card hA2card hNuA1 hNvA2
    · obtain ⟨z, hzu, hzv⟩ := not_disjoint_iff.mp hdisj
      have huv_no : ¬ C.Adj u v := fun huv =>
        not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
      have hU_card : (Nu ∪ Nv).card ≤ 2 := by
        have hcap : 1 ≤ (Nu ∩ Nv).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzv⟩⟩
        have hci := card_union_add_card_inter Nu Nv
        omega
      obtain ⟨U2, hsubU2, hU2I, hU2card⟩ := extend_subset (k := 2)
        (union_subset (filter_subset _ _) (filter_subset _ _)) hU_card (by omega)
      obtain ⟨U3, hU2U3, hU3I, hU3card⟩ := extend_subset (k := 3) hU2I (by omega) (by omega)
      exact embed_B2 hIcard hIind hvu.symm huI hvI huv_no hU2U3 hU3I hU2card hU3card
        (subset_union_left.trans hsubU2) (subset_union_right.trans (hsubU2.trans hU2U3))
  · push Not at h1
    have hL2 : ∀ u ∈ L, (I.filter (C.Adj u)).card = 2 := fun u hu => by
      have := hLdeg u hu
      have := h1 u hu
      omega
    obtain ⟨T, hTL, hTcard⟩ := exists_subset_card_eq hLcard
    let fT : Fin 3 ↪ Fin 13 := (T.orderEmbOfFin hTcard).toEmbedding
    set u0 := fT 0; set u1 := fT 1; set u2 := fT 2
    have hu0L : u0 ∈ L := hTL (orderEmbOfFin_mem T hTcard 0)
    have hu1L : u1 ∈ L := hTL (orderEmbOfFin_mem T hTcard 1)
    have hu2L : u2 ∈ L := hTL (orderEmbOfFin_mem T hTcard 2)
    have h01 : u0 ≠ u1 := fT.injective.ne (by decide)
    have h02 : u0 ≠ u2 := fT.injective.ne (by decide)
    have h12 : u1 ≠ u2 := fT.injective.ne (by decide)
    have hex_pair : ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧
        ¬ Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
      by_contra hall
      push Not at hall
      have hd01 := hall u0 hu0L u1 hu1L h01
      have hd02 := hall u0 hu0L u2 hu2L h02
      have hd12 := hall u1 hu1L u2 hu2L h12
      set N0 := I.filter (C.Adj u0)
      set N1 := I.filter (C.Adj u1)
      set N2 := I.filter (C.Adj u2)
      have hcard6 : (N0 ∪ N1 ∪ N2).card = 6 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
          card_union_of_disjoint hd01, hL2 u0 hu0L, hL2 u1 hu1L, hL2 u2 hu2L]
      have hle5 : (N0 ∪ N1 ∪ N2).card ≤ 5 := by
        rw [← hIcard]
        exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
          (filter_subset _ _))
      omega
    obtain ⟨u, huL, v, hvL, huv_ne, hnd⟩ := hex_pair
    obtain ⟨z, hzu, hzv⟩ := not_disjoint_iff.mp hnd
    have huv_no : ¬ C.Adj u v := fun huv =>
      not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
    set Nu := I.filter (C.Adj u)
    set Nv := I.filter (C.Adj v)
    have hNu2 : Nu.card = 2 := hL2 u huL
    have hNv2 : Nv.card = 2 := hL2 v hvL
    have hU_card : (Nu ∪ Nv).card ≤ 3 := by
      have hcap : 1 ≤ (Nu ∩ Nv).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzv⟩⟩
      have hci := card_union_add_card_inter Nu Nv
      omega
    obtain ⟨U3, hsubU3, hU3I, hU3card⟩ := extend_subset (k := 3)
      (union_subset (filter_subset _ _) (filter_subset _ _)) hU_card (by omega)
    have huI : u ∉ I := (mem_sdiff.mp (sdiff_subset huL)).2
    have hvI : v ∉ I := (mem_sdiff.mp (sdiff_subset hvL)).2
    exact embed_B2 hIcard hIind huv_ne huI hvI huv_no (subset_union_left.trans hsubU3)
      hU3I (hL2 u huL) hU3card subset_rfl (subset_union_right.trans hsubU3)

end Child2

namespace Child3

-- Credit: @GusEllerm

open SimpleGraph Finset
open scoped Classical

private theorem not_adj_common_nbr {C : SimpleGraph (Fin 13)} (ht : C.CliqueFree 3)
    {u v z : Fin 13} (huv : C.Adj u v) (huz : C.Adj u z) (hvz : C.Adj v z) : False :=
  ht {u, v, z} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, z, huv, huz, hvz, rfl⟩)

private theorem mask_bit_3 : (33688088 : ℕ).testBit 3 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private theorem mask_bit_17 : (33688088 : ℕ).testBit 17 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private theorem mask_bit_25 : (33688088 : ℕ).testBit 25 = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; norm_num

private def vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α) : Fin 7 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6

private theorem vec7_inj {α : Type*} {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6)
    (h56 : v5 ≠ v6) :
    Function.Injective (vec7 v0 v1 v2 v3 v4 v5 v6) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

theorem result :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H4 := by
  intro C ht l hl hno7
  set I : Finset (Fin 13) := univ.image l
  have hIcard : I.card = 6 := by
    rw [card_image_of_injective _ l.injective, card_univ, Fintype.card_fin]
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij
  set R : Finset (Fin 13) := univ \ I
  have hRcard : R.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  have hRedge : ∃ u ∈ R, ∃ v ∈ R, C.Adj u v := by
    by_contra hno
    push Not at hno
    let g : Fin 7 ↪ Fin 13 := (R.orderEmbOfFin hRcard).toEmbedding
    apply hno7
    refine ⟨g, fun i j _ => hno (g i) (orderEmbOfFin_mem R hRcard i) (g j)
      (orderEmbOfFin_mem R hRcard j)⟩
  obtain ⟨u, huR, v, hvR, huv⟩ := hRedge
  have hdisjN : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact not_adj_common_nbr ht huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
  have hsumN : (I.filter (C.Adj u)).card + (I.filter (C.Adj v)).card ≤ 6 := by
    rw [← card_union_of_disjoint hdisjN, ← hIcard]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hexw : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 3 := by
    by_cases hle : (I.filter (C.Adj u)).card ≤ 3
    · exact ⟨u, huR, hle⟩
    · exact ⟨v, hvR, by omega⟩
  obtain ⟨w, hwR, hdw⟩ := hexw
  have hwI : w ∉ I := (mem_sdiff.mp hwR).2
  set A : Finset (Fin 13) := I.filter (C.Adj w)
  have hAI : A ⊆ I := filter_subset _ _
  have hBcard : 3 - A.card ≤ (I \ A).card := by
    rw [card_sdiff_of_subset hAI, hIcard]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hBcard
  set A3 : Finset (Fin 13) := A ∪ D
  have hdisjAD : Disjoint A D := disjoint_sdiff.mono_right hDsub
  have hA3sub : A3 ⊆ I := union_subset hAI (hDsub.trans sdiff_subset)
  have hA3card : A3.card = 3 := by
    rw [card_union_of_disjoint hdisjAD, hDcard]
    omega
  set B3 : Finset (Fin 13) := I \ A3
  have hB3sub : B3 ⊆ I := sdiff_subset
  have hB3card : B3.card = 3 := by
    rw [card_sdiff_of_subset hA3sub, hIcard, hA3card]
  have hdisjAB : Disjoint A3 B3 := disjoint_sdiff
  have hB3no : ∀ z ∈ B3, ¬ C.Adj w z := by
    intro z hz hadj
    have hzI : z ∈ I := hB3sub hz
    have hzA : z ∈ A := mem_filter.mpr ⟨hzI, hadj⟩
    exact (mem_sdiff.mp hz).2 (mem_union_left D hzA)
  let fA : Fin 3 ↪ Fin 13 := (A3.orderEmbOfFin hA3card).toEmbedding
  let fB : Fin 3 ↪ Fin 13 := (B3.orderEmbOfFin hB3card).toEmbedding
  have hfA_mem : ∀ k : Fin 3, fA k ∈ A3 := fun k => orderEmbOfFin_mem A3 hA3card k
  have hfB_mem : ∀ k : Fin 3, fB k ∈ B3 := fun k => orderEmbOfFin_mem B3 hB3card k
  have hfA_I : ∀ k : Fin 3, fA k ∈ I := fun k => hA3sub (hfA_mem k)
  have hfB_I : ∀ k : Fin 3, fB k ∈ I := fun k => hB3sub (hfB_mem k)
  have hABne : ∀ a b : Fin 3, fA a ≠ fB b := fun a b h =>
    Finset.disjoint_left.mp hdisjAB (hfA_mem a) (h ▸ hfB_mem b)
  have hAwne : ∀ a : Fin 3, fA a ≠ w := fun a h => hwI (h ▸ hfA_I a)
  have hBwne : ∀ b : Fin 3, fB b ≠ w := fun b h => hwI (h ▸ hfB_I b)
  let eFun : Fin 7 → Fin 13 := vec7 (fA 0) (fB 0) (fA 1) w (fA 2) (fB 1) (fB 2)
  have heInj : Function.Injective eFun :=
    vec7_inj
      (hABne 0 0) (fA.injective.ne (by decide)) (hAwne 0) (fA.injective.ne (by decide))
      (hABne 0 1) (hABne 0 2)
      (hABne 1 0).symm (hBwne 0) (hABne 2 0).symm (fB.injective.ne (by decide))
      (fB.injective.ne (by decide))
      (hAwne 1) (fA.injective.ne (by decide)) (hABne 1 1) (hABne 1 2)
      (hAwne 2).symm (hBwne 1).symm (hBwne 2).symm
      (hABne 2 1) (hABne 2 2)
      (fB.injective.ne (by decide))
  have hnot3 : ∀ i : Fin 7, i ≠ 3 → eFun i ∈ I := by
    intro i hi
    fin_cases i
    · exact hfA_I 0
    · exact hfB_I 0
    · exact hfA_I 1
    · exact absurd rfl hi
    · exact hfA_I 2
    · exact hfB_I 1
    · exact hfB_I 2
  have h3not : ∀ j : Fin 7, j ≠ 3 →
      (33688088 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = false →
      ¬ C.Adj w (eFun j) := by
    intro j hj hbit
    fin_cases j
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_3]; decide)
    · exact hB3no _ (hfB_mem 0)
    · exact absurd (by simpa [min_eq_right, max_eq_left] using hbit) (by rw [mask_bit_17]; decide)
    · exact absurd rfl hj
    · exact absurd (by simpa [min_eq_left, max_eq_right] using hbit) (by rw [mask_bit_25]; decide)
    · exact hB3no _ (hfB_mem 1)
    · exact hB3no _ (hfB_mem 2)
  refine ⟨⟨eFun, heInj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi : i = 3
  · subst hi
    exact h3not j hij.symm hbit
  · by_cases hj : j = 3
    · subst hj
      rw [min_comm, max_comm] at hbit
      exact fun hadj => h3not i hij hbit hadj.symm
    · exact hIind _ (hnot3 i hi) _ (hnot3 j hj)

end Child3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H2 :=
  OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.main Child0.result Child1.result Child2.result Child3.result
