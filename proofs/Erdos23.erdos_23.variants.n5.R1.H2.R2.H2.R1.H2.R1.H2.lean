import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Write C for the sixteen vertices off the independent set A, S x for
the support of x in A, and D x for its neighbors in C. The residual
questions involve only lists of sets. The vertices are still labelled
in Fin 25, but only rows indexed by C are used.

In H1 all supports have size four or five. The lists D are determined
entirely by disjointness. In H2 at most five exceptional rows have
support size two or three. Only pairs touching those rows can require
any additional adjacency information. The key budget is obtained by
charging every profitable independent move against the unused degrees
in C. In particular three exceptional rows cannot be independent.

The cut objective counts internal edges left in C plus the smaller
of the two incidence counts at each point of A. The parent cut_score
lemma recovers exactly the required score from such a cut.
-/

open SimpleGraph Finset

open scoped Classical in
def H1 : Prop :=
  ∀ (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ),
    A.card = 9 → C.card = 16 → Disjoint A C →
    97 ≤ m → m ≤ 99 → w + 26 ≤ m → 2 * m ≤ w + 128 →
    (∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8) →
    (∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8) →
    w = (∑ a ∈ A, (C.filter fun x => a ∈ S x).card) →
    w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m →
    (∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5) →
    (∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y)) →
    ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card)

open scoped Classical in
def H2 : Prop :=
  ∀ (A C L : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ),
    A.card = 9 → C.card = 16 → Disjoint A C →
    97 ≤ m → m ≤ 99 → w + 26 ≤ m → 2 * m ≤ w + 128 →
    (∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8) →
    (∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8) →
    w = (∑ a ∈ A, (C.filter fun x => a ∈ S x).card) →
    w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m →
    L = C.filter (fun x => (S x).card ≤ 3) → L.Nonempty → L.card ≤ 5 →
    (∀ x ∈ C, 2 ≤ (S x).card ∧ (S x).card ≤ 7) →
    (∀ x ∈ C, ∀ y ∈ C, 8 ≤ (S x).card + (S y).card →
      (y ∈ D x ↔ Disjoint (S x) (S y))) →
    (∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧ Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)) →
    (∀ I : Finset (Fin 25), I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card)) →
    ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card)

lemma small_set (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (L : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (ind : ∀ I : Finset (Fin 25), I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 2) : L.card ≤ 5 := by
  by_contra h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have hN : (G.neighborFinset x ∩ L).card ≤ 2 := by
    by_contra hn
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (G.neighborFinset x ∩ L).card by omega)
    have hsmall : I.card ≤ 2 := by
      refine ind I (fun _ hy => (Finset.mem_inter.mp (hI hy)).2) hc.le ?_
      intro y hy z hz hyz
      exact tf {x, y, z} (is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset x y).mp (Finset.mem_inter.mp (hI hy)).1,
         (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp (hI hz)).1, hyz⟩)
    omega
  have hxD : x ∈ L \ G.neighborFinset x :=
    Finset.mem_sdiff.mpr ⟨hx, G.notMem_neighborFinset_self x⟩
  have hD : 3 ≤ ((L \ G.neighborFinset x).erase x).card := by
    rw [Finset.card_erase_of_mem hxD, Finset.card_sdiff]
    omega
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq hD
  apply tf J
  refine ⟨?_, hc⟩
  intro y hy z hz hyz
  by_contra hn
  obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp (hJ hy)
  obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp (hJ hz)
  obtain ⟨hyL, hyN⟩ := Finset.mem_sdiff.mp hyD
  obtain ⟨hzL, hzN⟩ := Finset.mem_sdiff.mp hzD
  have hxy : ¬ G.Adj x y := fun e => hyN ((G.mem_neighborFinset x y).mpr e)
  have hxz : ¬ G.Adj x z := fun e => hzN ((G.mem_neighborFinset x z).mpr e)
  have hyx' : ¬ G.Adj y x := fun e => hxy e.symm
  have hzx' : ¬ G.Adj z x := fun e => hxz e.symm
  have hzy : ¬ G.Adj z y := fun e => hn e.symm
  have hcard : ({x, y, z} : Finset (Fin 25)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hyx.symm, hzx.symm, hyz, rfl⟩
  have hsub : ({x, y, z} : Finset (Fin 25)) ⊆ L :=
    Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr
      ⟨hyL, Finset.singleton_subset_iff.mpr hzL⟩⟩
  have hsmall : ({x, y, z} : Finset (Fin 25)).card ≤ 2 := by
    refine ind _ hsub hcard.le ?_
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact G.irrefl | assumption
  omega

lemma separate (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25))
    (tf : G.CliqueFree 3) {x y : Fin 25} (xy : G.Adj x y) :
    Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  rw [mem_inter, mem_neighborFinset] at hx hy
  exact tf {x, y, z} (is3Clique_triple_iff.mpr ⟨xy, hx.1, hy.1⟩)

lemma force_pair (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : A.card = 9) (lo : ∀ z ∈ Aᶜ, 2 ≤ (G.neighborFinset z ∩ A).card)
    (x y : Fin 25)
    (big : 8 ≤ (G.neighborFinset x ∩ A).card + (G.neighborFinset y ∩ A).card) :
    G.Adj x y ↔ Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) := by
  refine ⟨separate G A tf, ?_⟩
  intro dis
  have ne : x ≠ y := by
    intro eq
    subst y
    have empty := (Finset.disjoint_self_iff_empty _).mp dis
    rw [empty, card_empty] at big
    omega
  by_contra nonedge
  obtain ⟨z, xz, yz⟩ := sat x y ne nonedge
  have outside : z ∈ Aᶜ := by
    apply mem_compl.mpr
    intro za
    exact Finset.disjoint_left.mp dis
      (mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr xz, za⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr yz, za⟩)
  have lower := lo z outside
  have dz := Finset.disjoint_union_left.mpr ⟨separate G A tf xz, separate G A tf yz⟩
  have sub : (G.neighborFinset x ∩ A) ∪ (G.neighborFinset y ∩ A) ∪
      (G.neighborFinset z ∩ A) ⊆ A :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have upper := card_le_card sub
  rw [card_union_of_disjoint dz, card_union_of_disjoint dis] at upper
  omega

lemma budget (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A I : Finset (Fin 25)) (ha : A.card = 9)
    (deg : ∀ v, G.degree v ≤ 8) (sub : I ⊆ Aᶜ)
    (move : (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
       (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) :
    8 * I.card + G.edgeFinset.card ≤
      102 + 2 * (∑ x ∈ I, (G.neighborFinset x ∩ A).card) := by
  have rest : (∑ x ∈ Aᶜ \ I, G.degree x) ≤ (Aᶜ \ I).card * 8 := by
    simpa only [sum_const, smul_eq_mul] using
      (show (∑ x ∈ Aᶜ \ I, G.degree x) ≤ ∑ _x ∈ Aᶜ \ I, 8 from
        sum_le_sum fun x _ => deg x)
  rw [card_sdiff_of_subset sub, card_compl, Fintype.card_fin, ha] at rest
  have eq := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges, ← sum_sdiff sub] at eq
  have pay : (∑ x ∈ I, G.degree x) ≤
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        2 * (∑ x ∈ I, (G.neighborFinset x ∩ A).card) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by omega
  have size := card_le_card sub
  rw [card_compl, Fintype.card_fin, ha] at size
  omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro regular exceptional G _ A tf sat lo hi _sparse ind _best deg ha cap _lower move
  let C := Aᶜ
  let S := fun x => G.neighborFinset x ∩ A
  let D := fun x => G.neighborFinset x ∩ C
  let L := C.filter fun x => (S x).card ≤ 3
  let w := ∑ a ∈ A, G.degree a
  let m := G.edgeFinset.card
  have hc : C.card = 16 := by
    dsimp [C]
    rw [card_compl, Fintype.card_fin, ha]
  have ac : Disjoint A C := disjoint_compl_right
  have data (x : Fin 25) : (S x).card + (D x).card = G.degree x := by
    have split : (S x) ∪ (D x) = G.neighborFinset x := by
      ext z
      simp only [S,D,C,mem_union,mem_inter,mem_compl]
      tauto
    have sep : Disjoint (S x) (D x) :=
      ac.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint sep, split, card_neighborFinset_eq_degree]
  have rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8 :=
    fun x _ => ⟨inter_subset_right, inter_subset_right, (data x).le.trans (deg x)⟩
  have cols (a : Fin 25) (aA : a ∈ A) :
      (C.filter fun x => a ∈ S x) = G.neighborFinset a := by
    ext x
    simp only [C,S,mem_filter,mem_compl,mem_inter,mem_neighborFinset]
    exact ⟨fun h => h.2.1.symm, fun h => ⟨fun hx => ind a aA x hx h, h.symm, aA⟩⟩
  have coldeg (a : Fin 25) (aA : a ∈ A) :
      (C.filter fun x => a ∈ S x).card = G.degree a := by
    rw [cols a aA, card_neighborFinset_eq_degree]
  have colcap : ∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8 :=
    fun a h => (coldeg a h).le.trans (deg a)
  have weight : w = ∑ a ∈ A, (C.filter fun x => a ∈ S x).card :=
    sum_congr rfl fun a h => (coldeg a h).symm
  have total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m := by
    simp_rw [data]
    exact (sum_add_sum_compl A (fun x => G.degree x)).trans G.sum_degrees_eq_twice_card_edges
  have cost (I : Finset (Fin 25)) (sub : I ⊆ C) (size : I.card ≤ 8)
      (free : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card) :=
    budget G A I ha deg sub (move I (ac.mono_right sub) size free)
  have lb (x : Fin 25) (hx : x ∈ C) : 2 ≤ (S x).card := by
    have h := cost {x} (singleton_subset_iff.mpr hx) (by simp) (by
      simp only [mem_singleton]
      rintro y rfl z rfl
      exact G.irrefl)
    rw [card_singleton, sum_singleton] at h
    change 97 ≤ m at lo
    omega
  have extnbr (x : Fin 25) (hx : x ∈ C) : ∃ y ∈ C, G.Adj x y := by
    by_contra fail
    have sub : A ⊆ G.neighborFinset x := by
      intro a h
      rw [mem_neighborFinset]
      by_contra bad
      have ne : x ≠ a := fun e => (mem_compl.mp hx) (e.symm ▸ h)
      obtain ⟨z,xz,az⟩ := sat x a ne bad
      exact fail ⟨z,mem_compl.mpr (fun hz => ind a h z hz az),xz⟩
    have e := card_le_card sub
    rw [card_neighborFinset_eq_degree] at e
    have := deg x
    omega
  have bound (x : Fin 25) (hx : x ∈ C) (k : ℕ)
      (lower : ∀ y ∈ C, k ≤ (S y).card) : (S x).card + k ≤ 9 := by
    obtain ⟨y,hy,xy⟩ := extnbr x hx
    have h := card_le_card (show S x ∪ S y ⊆ A from
      union_subset inter_subset_right inter_subset_right)
    have dis : Disjoint (S x) (S y) := separate G A tf xy
    rw [card_union_of_disjoint dis, ha] at h
    exact (Nat.add_le_add_left (lower y hy) _).trans h
  have adj (x : Fin 25) (y : Fin 25) (hy : y ∈ C) : y ∈ D x ↔ G.Adj x y := by
    simp only [D,mem_inter,mem_neighborFinset,hy,and_true]
  have force (x : Fin 25) (_hx : x ∈ C) (y : Fin 25) (hy : y ∈ C)
      (big : 8 ≤ (S x).card + (S y).card) :
      y ∈ D x ↔ Disjoint (S x) (S y) :=
    (adj x y hy).trans (force_pair G A tf sat ha lb x y big)
  suffices score : ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card) by
    obtain ⟨T,sub,sz,h⟩ := score
    have dis := ac.mono_right sub
    refine ⟨T,dis,sz,(OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.cut_score
      G A T dis).mp ?_⟩
    have right (x : Fin 25) : D x \ T = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [D,C,mem_sdiff,mem_inter,mem_compl,mem_union]
      tauto
    simp_rw [right] at h
    have left : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) =
        ∑ a ∈ A, min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card := by
      refine sum_congr rfl fun a hA => ?_
      rw [cols a hA]
    rw [left] at h
    exact h
  by_cases some : L.Nonempty
  · have sub : L ⊆ C := filter_subset _ _
    have size : L.card ≤ 5 := by
      refine small_set G L tf fun I hI sz free => ?_
      have c := cost I (hI.trans sub) (by omega) free
      have s : (∑ x ∈ I, (S x).card) ≤ I.card * 3 := by
        simpa only [sum_const, smul_eq_mul] using
          (show (∑ x ∈ I, (S x).card) ≤ ∑ _x ∈ I, 3 from
            sum_le_sum fun x hx => (mem_filter.mp (hI hx)).2)
      change 97 ≤ m at lo
      omega
    refine exceptional A C L S D m w ha hc ac lo hi cap _lower rows colcap weight total
      rfl some size (fun x hx => ⟨lb x hx, by have := bound x hx 2 lb; omega⟩)
      force ?_ ?_
    · intro x hx y hy
      have xy : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
      exact ⟨(adj y x hx).mpr xy.symm, separate G A tf xy, separate G C tf xy⟩
    · intro I hI sz free
      exact cost I (hI.trans sub) (by omega) fun x hx y hy h =>
        free x hx y hy ((adj x y (sub (hI hy))).mpr h)
  · have high (x : Fin 25) (hx : x ∈ C) : 4 ≤ (S x).card :=
      Nat.le_of_not_gt fun h => some ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    refine regular A C S D m w ha hc ac lo hi cap _lower rows colcap weight total
      (fun x hx => ⟨high x hx, by have := bound x hx 4 high; omega⟩) ?_
    exact fun x hx y hy => force x hx y hy (Nat.add_le_add (high x hx) (high y hy))

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1

namespace Child0

-- Credit: @AvPrince26

open Finset

namespace NineColumns

lemma count_inc (U X : Finset (Fin 25)) (S : Fin 25 → Finset (Fin 25)) :
    (∑ a ∈ U, (X.filter fun x => a ∈ S x).card) = ∑ x ∈ X, (S x ∩ U).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_filter]

lemma score_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (sumS : (∑ x ∈ C, (S x).card) = w)
    (U T : Finset (Fin 25)) (ua : U ⊆ A) (sub : T ⊆ C)
    (ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ D x)
    (ok : m ≤ 25 + ∑ x ∈ C, (if x ∈ T then (S x ∩ U).card + (D x).card
      else (S x \ U).card)) :
    m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card) := by
  have left : (∑ a ∈ A \ U, ((C.filter fun x => a ∈ S x) ∩ T).card) =
      ∑ x ∈ T, (S x \ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) ∩ T =
        T.filter fun x => a ∈ S x := by
      ext x
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    simp_rw [eq]
    rw [count_inc]
    refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext a
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (rows x (sub hx)).1 h.1, h.2⟩⟩
  have right : (∑ a ∈ U, ((C.filter fun x => a ∈ S x) \ T).card) =
      ∑ x ∈ C \ T, (S x ∩ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) \ T =
        (C \ T).filter fun x => a ∈ S x := by
      ext x
      simp only [mem_sdiff, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    simp_rw [eq]
    exact count_inc U (C \ T) S
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
      (∑ x ∈ T, (S x \ U).card) + ∑ x ∈ C \ T, (S x ∩ U).card := by
    rw [← sum_sdiff ua, ← left, ← right]
    exact Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _)
      (sum_le_sum fun _ _ => min_le_right _ _)
  let score (x : Fin 25) := if x ∈ T then (S x ∩ U).card + (D x).card else (S x \ U).card
  change m ≤ 25 + ∑ x ∈ C, score x at ok
  have inside : (∑ x ∈ T, score x) + (∑ x ∈ T, (S x \ U).card) =
      (∑ x ∈ T, (S x).card) + ∑ x ∈ T, (D x \ T).card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have dis : Disjoint (D x) T := disjoint_left.mpr fun y hy ht => ind x hx y ht hy
    simp only [score, if_pos hx, sdiff_eq_self_of_disjoint dis]
    have := card_inter_add_card_sdiff (S x) U
    omega
  have outside : (∑ x ∈ C \ T, score x) + (∑ x ∈ C \ T, (S x ∩ U).card) =
      ∑ x ∈ C \ T, (S x).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    simpa only [score, if_neg (mem_sdiff.mp hx).2] using card_sdiff_add_card_inter (S x) U
  rw [← sum_sdiff sub] at ok sumS
  omega

lemma reverse_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (nc : C.card = 16)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (T : Finset (Fin 25)) (sub : T ⊆ C)
    (ok : m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card)) :
    ∃ U : Finset (Fin 25), U ⊆ C ∧ U.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
        ((C.filter fun x => a ∈ S x) \ U).card) ≤
        25 + w + (∑ x ∈ U, (D x \ U).card) := by
  by_cases small : T.card ≤ 8
  · exact ⟨T, sub, small, ok⟩
  let U := C \ T
  have usub : U ⊆ C := sdiff_subset
  have size : U.card ≤ 8 := by
    change (C \ T).card ≤ 8
    rw [card_sdiff_of_subset sub, nc]
    omega
  have swap (X : Finset (Fin 25)) (hx : X ⊆ C) :
      X ∩ U = X \ T ∧ X \ U = X ∩ T := by
    constructor <;> ext x <;> by_cases h : x ∈ X
    · simp [U, h, hx h]
    · simp [h]
    · simp [U, h, hx h]
    · simp [h]
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
      ((C.filter fun x => a ∈ S x) \ U).card) =
      ∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card := by
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨left, right⟩ := swap (C.filter fun x => a ∈ S x) (filter_subset _ _)
    rw [left, right, min_comm]
  have edges : (∑ x ∈ U, (D x \ U).card) = ∑ y ∈ T, (D y \ T).card := by
    calc
      _ = ∑ x ∈ U, (T ∩ D x).card := by
        refine sum_congr rfl fun x hx => ?_
        rw [(swap (D x) (rows x (usub hx)).2.1).2, inter_comm]
      _ = ∑ y ∈ T, (U ∩ D y).card := by
        simp_rw [← filter_mem_eq_inter, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
        have xy : y ∈ D x ↔ x ∈ D y :=
          (adj x (usub hx) y (sub hy)).trans
            (disjoint_comm.trans (adj y (sub hy) x (usub hx)).symm)
        simp only [xy]
      _ = _ := by
        refine sum_congr rfl fun y hy => ?_
        rw [inter_comm, (swap (D y) (rows y (sub hy)).2.1).1]
  refine ⟨U, usub, size, ?_⟩
  rw [loss, edges]
  exact ok

lemma many_full (C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (nc : C.card = 16) (lo : 97 ≤ m) (gap : w + 26 ≤ m)
    (deg : ∀ x ∈ C, (S x).card + (D x).card ≤ 8)
    (upper : ∀ x ∈ C, (S x).card ≤ 5)
    (sumS : (∑ x ∈ C, (S x).card) = w)
    (total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m) :
    (∑ x ∈ C, (8 - ((S x).card + (D x).card))) ≤ 5 ∧
    2 ≤ (C.filter (fun x => (S x).card = 5 ∧ (D x).card = 3)).card := by
  have bal : (∑ x ∈ C, (8 - ((S x).card + (D x).card))) +
      (∑ x ∈ C, ((S x).card + (D x).card)) = 16 * 8 := by
    rw [← sum_add_distrib, ← nc, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (deg x hx)
  have pay : (∑ x ∈ C, (S x).card) ≤ ∑ x ∈ C,
      (4 + (8 - ((S x).card + (D x).card)) +
       (if (S x).card = 5 ∧ (D x).card = 3 then 1 else 0)) := by
    refine sum_le_sum fun x hx => ?_
    have h := deg x hx
    have u := upper x hx
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, nc] at pay
  rw [card_filter]
  constructor <;> omega

lemma choose_full (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25))
    (na : A.card = 9)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (deficit : (∑ x ∈ C, (8 - ((S x).card + (D x).card))) ≤ 5)
    (many : 2 ≤ (C.filter (fun x => (S x).card = 5 ∧ (D x).card = 3)).card) :
    ∃ x ∈ C, (S x).card = 5 ∧ (D x).card = 3 ∧
      ∃ y ∈ D x, 8 ≤ 2 * (D y).card + (C.filter (fun z => S z = S x)).card := by
  let H := C.filter fun x => (S x).card = 5 ∧ (D x).card = 3
  change 2 ≤ H.card at many
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have pos : 0 < (H.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := card_pos.mp pos
  obtain ⟨hzx, hz⟩ := mem_erase.mp hz
  obtain ⟨xc, _, dx⟩ := mem_filter.mp hx
  obtain ⟨zc, _, dz⟩ := mem_filter.mp hz
  have comp (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
      (S v).card = 4 ∧ S u = A \ S v := by
    obtain ⟨uc, su, _⟩ := mem_filter.mp hu
    have vc := (rows u uc).2.1 hv
    have dis := (adj u uc v vc).mp hv
    have sub : S u ∪ S v ⊆ A := union_subset (rows u uc).1 (rows v vc).1
    have lim := card_le_card sub
    rw [card_union_of_disjoint dis] at lim
    have lo := (rangeS v vc).1
    have eq : S u ∪ S v = A := eq_of_subset_of_card_le sub (by
      rw [card_union_of_disjoint dis]
      omega)
    refine ⟨by omega, ?_⟩
    ext a
    refine ⟨fun h => mem_sdiff.mpr ⟨(rows u uc).1 h, disjoint_left.mp dis h⟩, ?_⟩
    intro h
    have ha : a ∈ S u ∪ S v := by rw [eq]; exact (mem_sdiff.mp h).1
    exact (mem_union.mp ha).resolve_right (mem_sdiff.mp h).2
  have cap (T : Finset (Fin 25)) (sub : T ⊆ C) (k : ℕ)
      (low : ∀ v ∈ T, k ≤ 8 - ((S v).card + (D v).card)) : T.card * k ≤ 5 := by
    calc
      T.card * k = ∑ _v ∈ T, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ T, (8 - ((S v).card + (D v).card)) := sum_le_sum low
      _ ≤ ∑ v ∈ C, (8 - ((S v).card + (D v).card)) := sum_le_sum_of_subset sub
      _ ≤ 5 := deficit
  by_contra fail
  have small (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
      2 * (D v).card + (C.filter (fun t => S t = S u)).card < 8 := by
    obtain ⟨uc, su, du⟩ := mem_filter.mp hu
    exact lt_of_not_ge fun h => fail ⟨u, uc, su, du, v, hv, h⟩
  by_cases same : S z = S x
  · have pair : ({z, x} : Finset (Fin 25)) ⊆ C.filter (fun t => S t = S x) := by
      intro t ht
      rcases mem_insert.mp ht with h | h
      · subst t
        exact mem_filter.mpr ⟨zc, same⟩
      · have htx := mem_singleton.mp h
        subst t
        exact mem_filter.mpr ⟨xc, rfl⟩
    have copies := card_le_card pair
    rw [card_pair hzx] at copies
    have lim := cap (D x) (rows x xc).2.1 2 (by
      intro v hv
      have s := (comp x hx v hv).1
      have d := small x hx v hv
      omega)
    omega
  · have dis : Disjoint (D x) (D z) := disjoint_left.mpr fun v hv hv' =>
      same ((comp z hz v hv').2.trans (comp x hx v hv).2.symm)
    have low (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
        1 ≤ 8 - ((S v).card + (D v).card) := by
      have s := (comp u hu v hv).1
      have d := small u hu v hv
      omega
    have lim := cap (D x ∪ D z) (union_subset (rows x xc).2.1 (rows z zc).2.1) 1 (by
      intro v hv
      exact (mem_union.mp hv).elim (low x hx v) (low z hz v))
    rw [card_union_of_disjoint dis] at lim
    omega

/- For each a in U the tie among two points of U is decided by
   membership of a. Two selected supports must intersect. -/
abbrev pick (X U : Finset (Fin 25)) (a : Fin 25) :=
  3 ≤ (X ∩ U).card ∨ ((X ∩ U).card = 2 ∧ a ∈ X)

def value (X U : Finset (Fin 25)) (d : ℕ) (a : Fin 25) : ℕ :=
  if pick X U a then (X ∩ U).card + d else X.card - (X ∩ U).card

lemma meet (X Y U : Finset (Fin 25)) (a : Fin 25) (hu : U.card = 4)
    (hx : pick X U a) (hy : pick Y U a) : ¬ Disjoint X Y := by
  intro dis
  have sub : X ∩ U ∪ Y ∩ U ⊆ U := union_subset inter_subset_right inter_subset_right
  have lim := card_le_card sub
  have d : Disjoint (X ∩ U) (Y ∩ U) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp dis (mem_inter.mp h).1 (mem_inter.mp h').1
  rw [card_union_of_disjoint d, hu] at lim
  rcases hx with hx | ⟨hx, ax⟩ <;> rcases hy with hy | ⟨hy, ay⟩
  · omega
  · omega
  · omega
  · exact disjoint_left.mp dis ax ay

-- Extra contributions for copies of U and for sets disjoint from U.
def extra (X U : Finset (Fin 25)) : ℕ :=
  if (X ∩ U).card = 0 then X.card - 2 else if (X ∩ U).card = 4 ∧ X.card = 4 then 2 else 0

lemma row_value (X U : Finset (Fin 25)) (d : ℕ)
    (hu : U.card = 4) (lo : 4 ≤ X.card) (hi : X.card ≤ 5) (deg : X.card + d ≤ 8) :
    4 * ((X ∩ U).card + (X.card + d) + extra X U) ≤
      (∑ a ∈ U, value X U d a) + 24 := by
  have split := card_inter_add_card_sdiff X U
  have lim := card_le_card (show X ∩ U ⊆ U from inter_subset_right)
  by_cases high : 3 ≤ (X ∩ U).card
  · simp only [value, pick, high, true_or, if_true, sum_const, smul_eq_mul, hu]
    unfold extra
    split_ifs <;> omega
  by_cases tie : (X ∩ U).card = 2
  · have eq : (∑ a ∈ U, value X U d a) =
        (U ∩ X).card * (2+d) + (U \ X).card * (X \ U).card := by
      have decomp : U \ (U ∩ X) = U \ X := by
        ext a
        by_cases ha : a ∈ U <;> simp [ha]
      rw [← sum_sdiff (show U ∩ X ⊆ U from inter_subset_left), decomp, add_comm]
      rw [← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const]
      refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
      · simp [value, pick, tie, (mem_inter.mp ha).2]
      · simp only [value, pick, (mem_sdiff.mp ha).2, and_false, or_false, if_neg high]
        omega
    have h := card_inter_add_card_sdiff U X
    rw [inter_comm, tie] at h eq
    rw [eq, show (U \ X).card = 2 by omega]
    unfold extra
    split_ifs <;> omega
  · have none (a : Fin 25) : ¬pick X U a :=
      fun h => h.elim high (fun h => tie h.1)
    simp only [value, none, if_false, sum_const, smul_eq_mul, hu]
    unfold extra
    split_ifs <;> omega

lemma gain (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25))
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (x y : Fin 25) (xc : x ∈ C) (sx : (S x).card = 5) (dx : (D x).card = 3)
    (yx : y ∈ D x) (many : 8 ≤ 2 * (D y).card + (C.filter (fun z => S z = S x)).card)
    (U : Finset (Fin 25)) (eq : U = A \ S x) (hu : U.card = 4) :
    14 ≤ ∑ z ∈ C, extra (S z) U := by
  have yC := (rows x xc).2.1 yx
  have left (z) (hz : z ∈ D x) : S z = U := by
    have zC := (rows x xc).2.1 hz
    have dis := (adj x xc z zC).mp hz
    refine eq_of_subset_of_card_le ?_ (by rw [hu]; exact (rangeS z zC).1)
    rw [eq]
    exact fun a ha => mem_sdiff.mpr ⟨(rows z zC).1 ha, disjoint_left.mp dis.symm ha⟩
  have right (z) (hz : z ∈ D y) : (S z ∩ U).card = 0 := by
    have dis := (adj y yC z ((rows y yC).2.1 hz)).mp hz
    rw [← left y yx, disjoint_iff_inter_eq_empty.mp dis.symm, card_empty]
  have copies (z) (hz : S z = S x) : (S z ∩ U).card = 0 := by
    rw [hz, eq]
    have dis : Disjoint (S x) (A \ S x) :=
      disjoint_left.mpr fun a ha ha' => (mem_sdiff.mp ha').2 ha
    rw [disjoint_iff_inter_eq_empty.mp dis, card_empty]
  have total : (∑ z ∈ C, (2 * (if z ∈ D x then 1 else 0) +
      2 * (if z ∈ D y then 1 else 0) + (if S z = S x then 1 else 0))) ≤
      ∑ z ∈ C, extra (S z) U := by
    refine sum_le_sum fun z hz => ?_
    have lo := (rangeS z hz).1
    unfold extra
    by_cases h : z ∈ D x
    · have h₁ : (S z ∩ U).card = 4 := by rw [left z h, inter_self, hu]
      have h₂ : (S z).card = 4 := by rw [left z h, hu]
      have h₃ : z ∉ D y := fun hz => by have := right z hz; omega
      have h₄ : S z ≠ S x := fun hz => by have := copies z hz; omega
      simp [h, h₁, h₂, h₃, h₄]
    · by_cases c : S z = S x
      · have sc : (S z).card = 5 := by rw [c, sx]
        rw [if_neg h, if_pos c, if_pos (copies z c)]
        split_ifs <;> omega
      · rw [if_neg h, if_neg c]
        by_cases f : z ∈ D y
        · rw [if_pos f, if_pos (right z f)]
          omega
        · simp [f]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter,
    ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr (rows x xc).2.1, inter_eq_right.mpr (rows y yC).2.1] at total
  omega

lemma average (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (na : A.card = 9) (nc : C.card = 16) (lo : 97 ≤ m)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (cols : ∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8)
    (wt : w = ∑ a ∈ A, (C.filter fun x => a ∈ S x).card)
    (total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (U : Finset (Fin 25)) (ua : U ⊆ A) (hu : U.card = 4)
    (bonus : 14 ≤ ∑ z ∈ C, extra (S z) U) :
    ∃ a ∈ U, m ≤ 25 + ∑ x ∈ C, value (S x) U (D x).card a := by
  have rest : (∑ a ∈ A \ U, (C.filter fun x => a ∈ S x).card) ≤
      ∑ _a ∈ A \ U, 8 := sum_le_sum fun a ha => cols a (mem_sdiff.mp ha).1
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset ua, na, hu] at rest
  rw [← sum_sdiff ua, count_inc U C S] at wt
  have agg : (∑ x ∈ C, 4 * ((S x ∩ U).card + ((S x).card + (D x).card) +
        extra (S x) U)) ≤ ∑ x ∈ C, ((∑ a ∈ U, value (S x) U (D x).card a) + 24) :=
    sum_le_sum fun x hx => row_value _ _ _ hu (rangeS x hx).1 (rangeS x hx).2 (rows x hx).2.2
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at agg
  conv_rhs at agg => rw [sum_add_distrib, sum_const, smul_eq_mul, nc, sum_comm]
  by_contra fail
  have low : (∑ a ∈ U, (26 + ∑ x ∈ C, value (S x) U (D x).card a)) ≤ ∑ _a ∈ U, m := by
    refine sum_le_sum fun a ha => ?_
    have h : ¬ m ≤ 25 + ∑ x ∈ C, value (S x) U (D x).card a := fun h => fail ⟨a, ha, h⟩
    omega
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hu] at low
  omega

end NineColumns

open NineColumns

theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A C S D m w na nc _ac lo _hi gap _lower rows cols wt total rangeS adj
  have sumS : (∑ z ∈ C, (S z).card) = w := by
    rw [wt, count_inc]
    refine sum_congr rfl fun z hz => ?_
    rw [inter_eq_left.mpr (rows z hz).1]
  obtain ⟨deficit, many⟩ := many_full C S D m w nc lo gap (fun x hx => (rows x hx).2.2)
    (fun x hx => (rangeS x hx).2) sumS total
  obtain ⟨x,xc,sx,dx,y,yx,good⟩ := choose_full A C S D na rows rangeS adj deficit many
  let U := A \ S x
  have ua : U ⊆ A := sdiff_subset
  have hu : U.card = 4 := by
    unfold U
    rw [card_sdiff_of_subset (rows x xc).1, na, sx]
  have bonus := gain A C S D rows rangeS adj x y xc sx dx yx good U rfl hu
  obtain ⟨a,_ha,high⟩ := average A C S D m w na nc lo rows cols wt total rangeS U ua hu bonus
  let T := C.filter fun z => pick (S z) U a
  have sub : T ⊆ C := filter_subset _ _
  refine reverse_cut A C S D m w nc rows adj T sub
    (score_cut A C S D m w rows sumS U T ua sub ?_ ?_)
  · intro z hz t ht edge
    exact meet (S z) (S t) U a hu (mem_filter.mp hz).2 (mem_filter.mp ht).2
      ((adj z (sub hz) t (sub ht)).mp edge)
  · refine high.trans (Nat.add_le_add_left ?_ 25)
    refine sum_le_sum fun z hz => ?_
    have split := card_inter_add_card_sdiff (S z) U
    simp only [value, T, mem_filter, hz, true_and]
    split_ifs <;> omega

end Child0

namespace Child1

-- Credit: @AvPrince26

open Finset

namespace SparseRows

/- A row x of the incidence problem has support S x and internal
   neighborhood D x. The families of test cuts below are independent
   because their selected supports intersect.

   The first case uses a partition into four and five points, obtained
   from a row with five points and three neighbors. The other case uses
   two disjoint two-point supports and the remaining five points. The
   numerical tests are inequalities on individual degree types. -/
abbrev Set25 := Finset (Fin 25)
abbrev Rows25 := Fin 25 → Set25

def gain (s d t : ℕ) := 2*t + d - s

structure Board where
  A : Set25
  C : Set25
  L : Set25
  S : Rows25
  D : Rows25
  m : ℕ
  w : ℕ
  na : A.card = 9
  nc : C.card = 16
  lo : 97 ≤ m
  hi : m ≤ 99
  gap : w + 26 ≤ m
  rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8
  sumS : (∑ x ∈ C, (S x).card) = w
  total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m
  low : L = C.filter (fun x => (S x).card ≤ 3)
  nl : L.card ≤ 5
  sz : ∀ x ∈ C, 2 ≤ (S x).card ∧ (S x).card ≤ 7
  edge : ∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧ Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)
  small : ∀ I : Set25, I ⊆ L → I.card ≤ 3 →
    (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
    8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card)
  bad : ∀ T : Set25, T ⊆ C → T.card ≤ 8 →
    25 + w + (∑ x ∈ T, (D x \ T).card) <
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card)

abbrev Board.s (b : Board) (x : Fin 25) := (b.S x).card
abbrev Board.d (b : Board) (x : Fin 25) := (b.D x).card
abbrev Board.i (b : Board) (X : Set25) (x : Fin 25) := (b.S x ∩ X).card
abbrev Board.M (b : Board) := b.m - 26

lemma count_inc (U X : Finset (Fin 25)) (S : Fin 25 → Finset (Fin 25)) :
    (∑ a ∈ U, (X.filter fun x => a ∈ S x).card) = ∑ x ∈ X, (S x ∩ U).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_filter]

lemma score_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (sumS : (∑ x ∈ C, (S x).card) = w)
    (U T : Finset (Fin 25)) (ua : U ⊆ A) (sub : T ⊆ C)
    (ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ D x)
    (ok : m ≤ 25 + ∑ x ∈ C, (if x ∈ T then (S x ∩ U).card + (D x).card
      else (S x \ U).card)) :
    m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card) := by
  have left : (∑ a ∈ A \ U, ((C.filter fun x => a ∈ S x) ∩ T).card) =
      ∑ x ∈ T, (S x \ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) ∩ T =
        T.filter fun x => a ∈ S x := by
      ext x
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    simp_rw [eq]
    rw [count_inc]
    refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext a
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (rows x (sub hx)).1 h.1, h.2⟩⟩
  have right : (∑ a ∈ U, ((C.filter fun x => a ∈ S x) \ T).card) =
      ∑ x ∈ C \ T, (S x ∩ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) \ T =
        (C \ T).filter fun x => a ∈ S x := by
      ext x
      simp only [mem_sdiff, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    simp_rw [eq]
    exact count_inc U (C \ T) S
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
      (∑ x ∈ T, (S x \ U).card) + ∑ x ∈ C \ T, (S x ∩ U).card := by
    rw [← sum_sdiff ua, ← left, ← right]
    exact Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _)
      (sum_le_sum fun _ _ => min_le_right _ _)
  let score (x : Fin 25) := if x ∈ T then (S x ∩ U).card + (D x).card else (S x \ U).card
  change m ≤ 25 + ∑ x ∈ C, score x at ok
  have inside : (∑ x ∈ T, score x) + (∑ x ∈ T, (S x \ U).card) =
      (∑ x ∈ T, (S x).card) + ∑ x ∈ T, (D x \ T).card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have dis : Disjoint (D x) T := disjoint_left.mpr fun y hy ht => ind x hx y ht hy
    simp only [score, if_pos hx, sdiff_eq_self_of_disjoint dis]
    have := card_inter_add_card_sdiff (S x) U
    omega
  have outside : (∑ x ∈ C \ T, score x) + (∑ x ∈ C \ T, (S x ∩ U).card) =
      ∑ x ∈ C \ T, (S x).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    simpa only [score, if_neg (mem_sdiff.mp hx).2] using card_sdiff_add_card_inter (S x) U
  rw [← sum_sdiff sub] at ok sumS
  omega

lemma reverse_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (nc : C.card = 16)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ x ∈ D y)
    (T : Finset (Fin 25)) (sub : T ⊆ C)
    (ok : m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card)) :
    ∃ U : Finset (Fin 25), U ⊆ C ∧ U.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
        ((C.filter fun x => a ∈ S x) \ U).card) ≤
        25 + w + (∑ x ∈ U, (D x \ U).card) := by
  by_cases small : T.card ≤ 8
  · exact ⟨T, sub, small, ok⟩
  let U := C \ T
  have usub : U ⊆ C := sdiff_subset
  have size : U.card ≤ 8 := by
    change (C \ T).card ≤ 8
    rw [card_sdiff_of_subset sub, nc]
    omega
  have swap (X : Finset (Fin 25)) (hx : X ⊆ C) :
      X ∩ U = X \ T ∧ X \ U = X ∩ T := by
    constructor <;> ext x <;> by_cases h : x ∈ X
    · simp [U, h, hx h]
    · simp [h]
    · simp [U, h, hx h]
    · simp [h]
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
      ((C.filter fun x => a ∈ S x) \ U).card) =
      ∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card := by
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨left, right⟩ := swap (C.filter fun x => a ∈ S x) (filter_subset _ _)
    rw [left, right, min_comm]
  have edges : (∑ x ∈ U, (D x \ U).card) = ∑ y ∈ T, (D y \ T).card := by
    calc
      _ = ∑ x ∈ U, (T ∩ D x).card := by
        refine sum_congr rfl fun x hx => ?_
        rw [(swap (D x) (rows x (usub hx)).2.1).2, inter_comm]
      _ = ∑ y ∈ T, (U ∩ D y).card := by
        simp_rw [← filter_mem_eq_inter, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
        have xy : y ∈ D x ↔ x ∈ D y :=
          adj x (usub hx) y (sub hy)

        simp only [xy]
      _ = _ := by
        refine sum_congr rfl fun y hy => ?_
        rw [inter_comm, (swap (D y) (rows y (sub hy)).2.1).1]
  refine ⟨U, usub, size, ?_⟩
  rw [loss, edges]
  exact ok

lemma small_pair (L : Set25) (S D : Rows25) (m : ℕ) (lo : 97 ≤ m)
    (small : ∀ I : Set25, I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card))
    (bound : ∀ x ∈ L, 2 ≤ (S x).card ∧ (S x).card ≤ 3)
    (simple : ∀ x ∈ L, x ∉ D x ∧ ∀ y ∈ L, y ∈ D x → x ∈ D y)
    (x z : Fin 25) (hx : x ∈ L) (hz : z ∈ L) (ne : x ≠ z) (nt : z ∉ D x) :
    (S x).card = 3 ∧ (S z).card = 3 ∧ m ≤ 98 := by
  have sub : ({x, z} : Set25) ⊆ L :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hz⟩
  have free : ∀ a ∈ ({x, z} : Set25), ∀ b ∈ ({x, z} : Set25), b ∉ D a := by
    have xx := (simple x hx).1
    have zz := (simple z hz).1
    have zx : x ∉ D z := fun e => nt ((simple z hz).2 x hx e)
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  have diff : x ∉ ({z} : Set25) := by simpa using ne
  have card : ({x, z} : Set25).card = 2 := by
    rw [card_insert_of_notMem diff, card_singleton]
  have h := small {x, z} sub (by omega) free
  rw [card, sum_insert diff, sum_singleton] at h
  have bx := (bound x hx).2
  have bz := (bound z hz).2
  omega

lemma small_edge (L : Set25) (S D : Rows25) (m : ℕ) (lo : 97 ≤ m)
    (small : ∀ I : Set25, I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card))
    (bound : ∀ x ∈ L, 2 ≤ (S x).card ∧ (S x).card ≤ 3)
    (simple : ∀ x ∈ L, x ∉ D x ∧ ∀ y ∈ L, y ∈ D x → x ∈ D y)
    (x y : Fin 25) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) (two : (S x).card = 2) :
    y ∈ D x := by
  by_contra nt
  have three := (small_pair L S D m lo small bound simple x y hx hy ne nt).1
  omega

lemma small_triple (L : Set25) (S D : Rows25) (m : ℕ) (lo : 97 ≤ m)
    (small : ∀ I : Set25, I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card))
    (bound : ∀ x ∈ L, 2 ≤ (S x).card ∧ (S x).card ≤ 3)
    (I : Set25) (sub : I ⊆ L) (ind : ∀ x ∈ I, ∀ y ∈ I, y ∉ D x) :
    I.card ≤ 2 := by
  by_contra hn
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
  have jl : J ⊆ L := fun _ hx => sub (hJ hx)
  have h := small J jl hc.le (fun x hx y hy => ind x (hJ hx) y (hJ hy))
  have hs : (∑ x ∈ J, (S x).card) ≤ ∑ _x ∈ J, 3 :=
    sum_le_sum fun x hx => (bound x (jl hx)).2
  rw [sum_const, smul_eq_mul, hc] at hs
  omega

lemma two_balance (H Q : Set25) (S D : Rows25) (nq : Q.card = 5)
    (sym : ∀ x ∈ H, ∀ y ∈ H, y ∈ D x → x ∈ D y ∧ Disjoint (S x) (S y)) :
    (∑ x ∈ H, (D x ∩ H).card * (if 4 ≤ (S x ∩ Q).card then 1 else 0)) ≤
      ∑ x ∈ H, (D x ∩ H).card * (if (S x ∩ Q).card ≤ 1 then 1 else 0) := by
  let high (x : Fin 25) : ℕ := if 4 ≤ (S x ∩ Q).card then 1 else 0
  let low (x : Fin 25) : ℕ := if (S x ∩ Q).card ≤ 1 then 1 else 0
  have expand (f : Fin 25 → ℕ) :
      (∑ x ∈ H, (D x ∩ H).card * f x) =
        ∑ x ∈ H, ∑ y ∈ H, if y ∈ D x then f x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, smul_eq_mul]
  change (∑ x ∈ H, (D x ∩ H).card * high x) ≤ ∑ x ∈ H, (D x ∩ H).card * low x
  rw [expand high, expand low, sum_comm]
  refine sum_le_sum fun y hy => sum_le_sum fun x hx => ?_
  by_cases h : y ∈ D x
  · obtain ⟨rev, dis⟩ := sym x hx y hy h
    have sep : Disjoint (S x ∩ Q) (S y ∩ Q) :=
      dis.mono inter_subset_left inter_subset_left
    have lim := card_le_card (show (S x ∩ Q) ∪ (S y ∩ Q) ⊆ Q from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint sep, nq] at lim
    rw [if_pos h, if_pos rev]
    dsimp [high, low]
    split_ifs <;> omega
  · rw [if_neg h]
    exact Nat.zero_le _

lemma admissible (b : Board) (U : Set25) (ua : U ⊆ b.A)
    (P : Fin 25 → Prop) [DecidablePred P]
    (free : ∀ x ∈ b.C, P x → ∀ y ∈ b.C, P y → y ∉ b.D x) :
    (∑ x ∈ b.C, (b.s x - b.i U x + if P x then gain (b.s x) (b.d x) (b.i U x) else 0)) ≤
      b.M := by
  let T := b.C.filter fun x => P x ∧ b.s x ≤ 2*b.i U x + b.d x
  have sub : T ⊆ b.C := filter_subset _ _
  have ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ b.D x := fun x hx y hy =>
    free x (sub hx) (mem_filter.mp hx).2.1 y (sub hy) (mem_filter.mp hy).2.1
  have sym : ∀ x ∈ b.C, ∀ y ∈ b.C, y ∈ b.D x ↔ x ∈ b.D y :=
    fun x hx y hy => ⟨fun h => (b.edge x hx y h).1, fun h => (b.edge y hy x h).1⟩
  apply Nat.le_sub_of_add_le
  by_contra ht
  have high : b.m ≤ 25 + ∑ x ∈ b.C, (if x ∈ T then b.i U x + b.d x else (b.S x \ U).card) := by
    refine le_trans (b := 25 + ∑ x ∈ b.C, (b.s x - b.i U x +
      if P x then gain (b.s x) (b.d x) (b.i U x) else 0)) (by omega) ?_
    apply Nat.add_le_add_left
    refine sum_le_sum fun x _hx => ?_
    have split : b.i U x + (b.S x \ U).card = b.s x := card_inter_add_card_sdiff _ _
    simp only [T, mem_filter, _hx, true_and, gain]
    by_cases px : P x
    · rw [if_pos px]
      by_cases good : b.s x ≤ 2*b.i U x + b.d x
      · rw [if_pos ⟨px,good⟩]
        exact (show ∀ s i d e : ℕ, i + e = s → s ≤ 2*i+d →
            s - i + (2*i + d - s) ≤ i + d by intros; omega) _ _ _ _ split good
      · rw [if_neg (fun h => good h.2)]
        have z : 2*b.i U x + b.d x - b.s x = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge good)
        rw [z, add_zero, ← split, Nat.add_sub_cancel_left]
    · rw [if_neg px, if_neg (fun h => px h.1), add_zero, ← split, Nat.add_sub_cancel_left]
  obtain ⟨V,hv,nv,ok⟩ := reverse_cut b.A b.C b.S b.D b.m b.w b.nc b.rows sym T sub
    (score_cut b.A b.C b.S b.D b.m b.w b.rows b.sumS U T ua sub ind high)
  exact (b.bad V hv nv).not_ge ok

lemma integrate (X Y : Set25) (u v : ℕ) :
    (∑ a ∈ X, if a ∈ Y then u else v) =
      (Y ∩ X).card*u + (X.card - (Y ∩ X).card)*v := by
  have sub : Y ∩ X ⊆ X := inter_subset_right
  rw [← sum_sdiff sub, add_comm, ← card_sdiff_of_subset sub, ← smul_eq_mul, ← smul_eq_mul,
    ← sum_const, ← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
  · exact if_pos (mem_inter.mp ha).1
  · exact if_neg fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp ha).1⟩)

def arm (n s d i t : ℕ) := n * (s-t) + i * gain s d t
def column (n s d i : ℕ) := i * (s-1 + gain s d 1) + (n-i)*s

lemma star_bound (b : Board) (X U : Set25) (ua : U ⊆ b.A) :
    (∑ x ∈ b.C, arm X.card (b.s x) (b.d x) (b.i X x) (b.i U x)) ≤ X.card*b.M := by
  have h : (∑ a ∈ X, ∑ x ∈ b.C, (b.s x - b.i U x +
      if a ∈ b.S x then gain (b.s x) (b.d x) (b.i U x) else 0)) ≤ ∑ _a ∈ X, b.M :=
    sum_le_sum fun a _ => admissible b U ua (fun x => a ∈ b.S x)
      (fun x hx ax y _ ay e => disjoint_left.mp (b.edge x hx y e).2.1 ax ay)
  rw [sum_comm, sum_const, smul_eq_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  rw [sum_add_distrib, sum_const, smul_eq_mul, integrate, mul_zero, add_zero]
  rfl

lemma column_bound (b : Board) (X : Set25) (xa : X ⊆ b.A) :
    (∑ x ∈ b.C, column X.card (b.s x) (b.d x) (b.i X x)) ≤ X.card*b.M := by
  have h : (∑ a ∈ X, ∑ x ∈ b.C, (b.s x - b.i {a} x +
      if a ∈ b.S x then gain (b.s x) (b.d x) (b.i {a} x) else 0)) ≤ ∑ _a ∈ X, b.M :=
    sum_le_sum fun a ha => admissible b {a} (singleton_subset_iff.mpr (xa ha)) (fun x => a ∈ b.S x)
      (fun x hx ax y _ ay e => disjoint_left.mp (b.edge x hx y e).2.1 ax ay)
  rw [sum_comm, sum_const, smul_eq_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  unfold column
  rw [← integrate X (b.S x)]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ b.S x
  · have eq : b.S x ∩ {a} = {a} := inter_eq_right.mpr (singleton_subset_iff.mpr ha)
    simp [Board.i, eq, ha]
  · have eq : b.S x ∩ {a} = ∅ := by ext z; by_cases hz : z = a <;> simp [hz, ha]
    simp [Board.i, eq, ha]

/- Take strict majorities on U. For a tie put in just those
   supports through a distinguished point a of U, then average over a. -/
def majority (n s d i : ℕ) :=
  2*(s-i) + (if n < 2*i then 2 else if n = 2*i then 1 else 0)*gain s d i

abbrev chosen (U X : Set25) (a : Fin 25) :=
  U.card < 2*(X ∩ U).card ∨ (U.card = 2*(X ∩ U).card ∧ a ∈ X)

lemma majority_bound (b : Board) (U : Set25) (ua : U ⊆ b.A) (un : 0 < U.card) :
    (∑ x ∈ b.C, majority U.card (b.s x) (b.d x) (b.i U x)) ≤ 2*b.M := by
  have h : (∑ a ∈ U, ∑ x ∈ b.C, (b.s x - b.i U x +
      if chosen U (b.S x) a then gain (b.s x) (b.d x) (b.i U x) else 0)) ≤
      ∑ _a ∈ U, b.M := by
    refine sum_le_sum fun a _ => admissible b U ua (fun x => chosen U (b.S x) a) ?_
    intro x hx ax y _ ay e
    have sep := disjoint_left.mp (b.edge x hx y e).2.1
    have dis : Disjoint (b.S x ∩ U) (b.S y ∩ U) :=
      disjoint_left.mpr fun _ h h' => sep (mem_inter.mp h).1 (mem_inter.mp h').1
    have lim := card_le_card (show (b.S x ∩ U) ∪ (b.S y ∩ U) ⊆ U from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis] at lim
    rcases ax with ax | ⟨ox, ax⟩ <;> rcases ay with ay | ⟨oy, ay⟩
    · omega
    · omega
    · omega
    · exact sep ax ay
  rw [sum_comm, sum_const, smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ un
  rw [mul_left_comm U.card 2 b.M]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  unfold majority Board.i chosen
  split_ifs with h₁ h₂
  · simp only [h₁, true_or, if_true, sum_const, smul_eq_mul]
    rw [mul_add, mul_left_comm U.card 2, mul_left_comm U.card 2, mul_add]
  · simp only [h₂, lt_self_iff_false, false_or, true_and, integrate, mul_zero, add_zero,
      one_mul, Nat.mul_add, Nat.mul_assoc]
    rw [mul_left_comm (b.S x ∩ U).card 2]
  · simp only [h₁, h₂, false_and, or_self, if_false, sum_const_zero, zero_mul, add_zero]
    rw [mul_left_comm]

def dropRow (n s d i : ℕ) :=
  i * majority (n-1) s d (i-1) + (n-i) * majority (n-1) s d i

lemma drop_bound (b : Board) (X : Set25) (xa : X ⊆ b.A) (nx : 2 ≤ X.card) :
    (∑ x ∈ b.C, dropRow X.card (b.s x) (b.d x) (b.i X x)) ≤ X.card * (2*b.M) := by
  have h : (∑ a ∈ X, ∑ x ∈ b.C, majority (X.erase a).card (b.s x) (b.d x)
      (b.i (X.erase a) x)) ≤ ∑ _a ∈ X, 2*b.M := by
    refine sum_le_sum fun a ha => majority_bound b (X.erase a)
      (fun _ hz => xa (mem_erase.mp hz).2) ?_
    rw [card_erase_of_mem ha]
    omega
  rw [sum_comm, sum_const, smul_eq_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  unfold dropRow Board.i
  rw [← integrate X (b.S x)]
  refine sum_congr rfl fun a ha => ?_
  have eq : b.S x ∩ X.erase a = (b.S x ∩ X).erase a := by
    ext z
    simp only [mem_erase, mem_inter]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [card_erase_of_mem ha, eq]
  by_cases hz : a ∈ b.S x
  · rw [if_pos hz, card_erase_of_mem (mem_inter.mpr ⟨hz,ha⟩)]
  · rw [if_neg hz, erase_eq_of_notMem (fun h => hz (mem_inter.mp h).1)]

def addRow (n r s d i k : ℕ) :=
  k * majority (n+1) s d (i+1) + (r-k) * majority (n+1) s d i

lemma add_bound (b : Board) (X Q : Set25) (xa : X ⊆ b.A) (qa : Q ⊆ b.A)
    (sep : Disjoint X Q) :
    (∑ x ∈ b.C, addRow X.card Q.card (b.s x) (b.d x) (b.i X x) (b.i Q x)) ≤
      Q.card * (2*b.M) := by
  have h : (∑ a ∈ Q, ∑ x ∈ b.C, majority (insert a X).card (b.s x) (b.d x)
      (b.i (insert a X) x)) ≤ ∑ _a ∈ Q, 2*b.M :=
    sum_le_sum fun a ha => majority_bound b (insert a X)
      (insert_subset_iff.mpr ⟨qa ha,xa⟩) (card_pos.mpr ⟨a, mem_insert_self _ _⟩)
  rw [sum_comm, sum_const, smul_eq_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  unfold addRow Board.i
  rw [← integrate Q (b.S x)]
  refine sum_congr rfl fun a ha => ?_
  have ne : a ∉ X := disjoint_left.mp sep.symm ha
  rw [card_insert_of_notMem ne]
  by_cases hz : a ∈ b.S x
  · have eq : b.S x ∩ insert a X = insert a (b.S x ∩ X) := by
      ext z
      by_cases h : z = a <;> simp [h, hz]
    rw [if_pos hz, eq, card_insert_of_notMem (fun h => ne (mem_inter.mp h).2)]
  · have eq : b.S x ∩ insert a X = b.S x ∩ X := by
      ext z
      by_cases h : z = a <;> simp [h, hz]
    rw [if_neg hz, eq]

lemma summary (b : Board) :
    (∑ x ∈ b.C, (2*b.s x + b.d x)) = 2*b.m ∧
    b.w + (∑ x ∈ b.C, b.d x) = 2*b.m - b.w := by
  have t := b.total
  rw [sum_add_distrib, b.sumS] at t
  rw [sum_add_distrib, ← mul_sum]
  have w : (∑ x ∈ b.C, b.s x) = b.w := b.sumS
  rw [w]
  unfold Board.d
  constructor <;> omega

lemma no_loop (b : Board) (x : Fin 25) (hx : x ∈ b.C) : x ∉ b.D x := by
  intro h
  have e : b.S x = ∅ := disjoint_self.mp (b.edge x hx x h).2.1
  have lo := (b.sz x hx).1
  rw [e, card_empty] at lo
  omega

lemma low_facts (b : Board) :
    b.L ⊆ b.C ∧ (∀ x ∈ b.L, 2 ≤ b.s x ∧ b.s x ≤ 3) ∧
      (∀ x ∈ b.L, x ∉ b.D x ∧ ∀ y ∈ b.L, y ∈ b.D x → x ∈ b.D y) := by
  have sub : b.L ⊆ b.C := by rw [b.low]; exact filter_subset _ _
  refine ⟨sub, fun x hx => ⟨(b.sz x (sub hx)).1, ?_⟩,
    fun x hx => ⟨no_loop b x (sub hx), fun y _ hy => (b.edge x (sub hx) y hy).1⟩⟩
  rw [b.low] at hx
  exact (mem_filter.mp hx).2

def short (s d : ℕ) := 8 - (s+d)
def loss (k s d : ℕ) := if k ≤ s then short s d else 0

lemma loss_bound (b : Board) (I : Set25) (sub : I ⊆ b.C)
    (ind : ∀ x ∈ I, ∀ y ∈ I, y ∉ b.D x)
    (k : ℕ) (low : ∀ x ∈ I, b.s x < k) :
    (∑ x ∈ b.C, loss k (b.s x) (b.d x)) + 8*I.card + b.m ≤
      102 + 2*(∑ x ∈ I, b.s x) := by
  have h := admissible b ∅ (empty_subset _) (fun x => x ∈ I)
    (fun x _ hx y _ hy => ind x hx y hy)
  simp only [Board.i, inter_empty, card_empty, Nat.sub_zero, sum_add_distrib,
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, Board.M] at h
  have w : (∑ x ∈ b.C, b.s x) = b.w := b.sumS
  rw [w] at h
  have lo := b.lo
  have row : (∑ x ∈ b.C, loss k (b.s x) (b.d x)) +
      (∑ x ∈ b.C, (b.s x + b.d x)) + 8*I.card ≤
      16*8 + 2*(∑ x ∈ I, b.s x) + (∑ x ∈ I, gain (b.s x) (b.d x) 0) := by
    have q : ∀ f : Fin 25 → ℕ, (∑ x ∈ I, f x) = ∑ x ∈ b.C, if x ∈ I then f x else 0 := by
      intro f
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
    rw [show 8*I.card = ∑ _x ∈ I, 8 by rw [sum_const, smul_eq_mul, mul_comm],
      show 16*8 = ∑ _x ∈ b.C, 8 by rw [sum_const, smul_eq_mul, b.nc], q, q, q, mul_sum]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have d : b.s x + b.d x ≤ 8 := (b.rows x hx).2.2
    by_cases xi : x ∈ I
    · simp only [xi, if_true, loss, if_neg (not_le.mpr (low x xi)), gain]
      omega
    · simp only [xi, if_false, loss, short]
      split_ifs <;> omega
  have m : b.w + (∑ x ∈ b.C, (b.s x + b.d x)) = 2*b.m := b.total
  omega

/- Coefficients of five families of cuts. The points indexing a
   column or a tie are counted with multiplicity, so all arithmetic
   stays in the natural numbers. -/
structure Blend where
  col : ℕ
  star : ℕ
  zero : ℕ
  maj : ℕ
  drop : ℕ

def Blend.val (p : Blend) (n s d i : ℕ) :=
  p.col * column n s d i +
  p.star * arm n s d i i +
  p.zero * arm n s d i 0 +
  p.maj * majority n s d i +
  p.drop * dropRow n s d i

def Blend.mass (p : Blend) (n : ℕ) :=
  p.col*n + p.star*n + p.zero*n + p.maj*2 + p.drop*(n*2)

lemma blend (b : Board) (p : Blend) (X : Set25) (xa : X ⊆ b.A) (nx : 2 ≤ X.card) :
    (∑ x ∈ b.C, p.val X.card (b.s x) (b.d x) (b.i X x)) ≤ p.mass X.card * b.M := by
  have one := Nat.mul_le_mul_left p.col (column_bound b X xa)
  have two := Nat.mul_le_mul_left p.star (star_bound b X X xa)
  have three := Nat.mul_le_mul_left p.zero (star_bound b X ∅ (empty_subset _))
  simp only [Board.i, inter_empty, card_empty] at three
  have four := Nat.mul_le_mul_left p.maj (majority_bound b X xa (by omega))
  have five := Nat.mul_le_mul_left p.drop (drop_bound b X xa nx)
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one two) three) four) five
  unfold Blend.val Blend.mass
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [← mul_sum, add_mul, Nat.mul_assoc]
  exact h

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

structure Prices where
  blue : Blend
  red : Blend
  left : ℕ
  right : ℕ
  copy : ℕ
  low : ℕ
  high : ℕ
  pair : ℕ
  out : ℕ
  minM : ℕ
  maxM : ℕ
  base : ℕ

def Prices.N (p : Prices) := p.blue.mass 4 + p.red.mass 5

def Prices.val (p : Prices) (s d i : ℕ) :=
  p.blue.val 4 s d i + p.red.val 5 s d (s-i)

abbrev RowCheck (p : Prices) (s d i : ℕ) :=
  (4*p.N+p.minM)*(2*s+d) + p.left*bit (i=s) + p.right*bit (i=0) +
    p.copy*bit (s=5 ∧ d=3 ∧ i=0) + 12*(p.out+p.maxM) ≤
  8*p.val s d i + (13*p.N + 12*p.minM + p.base) + p.low*bit (s≤3) +
    p.high*loss 4 s d + p.pair*bit (s=2) + p.out*(2*loss 3 s d + (2*s+d)) +
    p.maxM*(2*s+d)

abbrev RowTable (p : Prices) (r j : ℕ) :=
  ∀ S : Fin 8, ∀ D : Fin 7, ∀ I : Fin 5,
    let s := S.val
    let d := D.val
    let i := I.val
    r ≤ s → s+d ≤ 8 → i ≤ s → s ≤ i+5 → (s=4 → i=4 → d≤j) → RowCheck p s d i

abbrev Strict (p : Prices) (right lows high twos outs : ℕ) :=
  ∀ M : Fin 3, let m := 97 + M.val
  8*(p.N*(m-26)) + 16*(13*p.N+12*p.minM+p.base) + p.low*lows + p.high*high +
      p.pair*twos + p.out*outs + p.maxM*(2*m) <
    (4*p.N+p.minM)*(2*m) + p.left*3 + p.right*right + p.copy*1 + 16*(12*(p.out+p.maxM))

/- The column inequalities force a row of type (5,3), except
   for the case of two two-point supports, handled separately. -/
lemma full (b : Board) (few : (∑ x ∈ b.C, bit (b.s x = 2)) ≤ 1) :
    ∃ x ∈ b.C, b.s x = 5 ∧ b.d x = 3 := by
  by_contra no
  have table : ∀ S : Fin 8, ∀ D : Fin 7, let s := S.val; let d := D.val
      2 ≤ s → s+d ≤ 8 → ¬(s=5 ∧ d=3) →
      66*(2*s+d)+77 ≤ 16*column 9 s d s + 234 + 55*bit (s=2) := by decide
  have h : (∑ x ∈ b.C, (66*(2*b.s x+b.d x)+77)) ≤
      ∑ x ∈ b.C, (16*column 9 (b.s x) (b.d x) (b.i b.A x) + 234 + 55*bit (b.s x=2)) := by
    refine sum_le_sum fun x hx => ?_
    have lim : b.s x + b.d x ≤ 8 := (b.rows x hx).2.2
    have sz : 2 ≤ b.s x ∧ b.s x ≤ 7 := b.sz x hx
    rw [show b.i b.A x = b.s x by unfold Board.i; rw [inter_eq_left.mpr (b.rows x hx).1]]
    exact table ⟨b.s x, by omega⟩ ⟨b.d x, by omega⟩ sz.1 lim (fun t => no ⟨x,hx,t⟩)
  have col := column_bound b b.A Subset.rfl
  rw [b.na] at col
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul, b.nc, (summary b).1] at h
  have hi := b.hi
  have lo := b.lo
  unfold Board.M at col
  by_cases two : ∃ x ∈ b.C, b.s x = 2
  · obtain ⟨x,hx,sx⟩ := two
    have low : x ∈ b.L := by rw [b.low]; exact mem_filter.mpr ⟨hx,by change b.s x ≤ 3; omega⟩
    have sm := b.small {x} (singleton_subset_iff.mpr low) (by simp) (by
      intro u hu v hv
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact no_loop b x hx)
    rw [sum_singleton, card_singleton] at sm
    unfold Board.s at sx
    omega
  · have eq : (∑ x ∈ b.C, bit (b.s x=2)) = 0 := by
      exact sum_eq_zero fun x hx => if_neg (fun s => two ⟨x,hx,s⟩)
    omega

lemma reference_value (b : Board) (p : Prices) (U : Set25) (ua : U ⊆ b.A) (hu : U.card = 4) :
    (∑ x ∈ b.C, p.val (b.s x) (b.d x) (b.i U x)) ≤ p.N*b.M := by
  let R := b.A \ U
  have ra : R ⊆ b.A := sdiff_subset
  have hr : R.card = 5 := by unfold R; rw [card_sdiff_of_subset ua, b.na, hu]
  have blue := blend b p.blue U ua (by omega)
  have red := blend b p.red R ra (by omega)
  rw [hu] at blue
  rw [hr] at red
  unfold Prices.val Prices.N
  rw [sum_add_distrib, add_mul]
  refine Nat.add_le_add blue (le_trans (le_of_eq ?_) red)
  refine sum_congr rfl fun x hx => ?_
  have eq : b.S x ∩ R = b.S x \ U := by
    ext z
    by_cases hz : z ∈ b.S x
    · simp [R,hz,(b.rows x hx).1 hz]
    · simp [hz]
  have d : b.s x - b.i U x = b.i R x := by
    unfold Board.s Board.i
    rw [eq]
    have := card_inter_add_card_sdiff (b.S x) U
    omega
  rw [d]

set_option maxHeartbeats 1800000 in
lemma collect (b : Board) (U : Set25) (ua : U ⊆ b.A) (hu : U.card = 4)
    (p : Prices) (r j right lows high twos outs : ℕ)
    (shape : ∀ x ∈ b.C, r ≤ b.s x)
    (degree : ∀ x ∈ b.C, b.s x = 4 → b.i U x = 4 → b.d x ≤ j)
    (left : 3 ≤ ∑ x ∈ b.C, bit (b.i U x = b.s x))
    (other : right ≤ ∑ x ∈ b.C, bit (b.i U x = 0))
    (copy : 1 ≤ ∑ x ∈ b.C, bit (b.s x=5 ∧ b.d x=3 ∧ b.i U x=0))
    (small : (∑ x ∈ b.C, bit (b.s x ≤ 3)) ≤ lows)
    (deficit : (∑ x ∈ b.C, loss 4 (b.s x) (b.d x)) ≤ high)
    (two : (∑ x ∈ b.C, bit (b.s x=2)) ≤ twos)
    (out : (∑ x ∈ b.C, (2*loss 3 (b.s x) (b.d x) + (2*b.s x+b.d x))) ≤ outs)
    (cert : RowTable p r j ∧ Strict p right lows high twos outs) : False := by
  have rows : (∑ x ∈ b.C,
      ((4*p.N+p.minM)*(2*b.s x+b.d x) + p.left*bit (b.i U x=b.s x) +
        p.right*bit (b.i U x=0) + p.copy*bit (b.s x=5 ∧ b.d x=3 ∧ b.i U x=0) +
        12*(p.out+p.maxM))) ≤
      ∑ x ∈ b.C, (8*p.val (b.s x) (b.d x) (b.i U x) + (13*p.N + 12*p.minM + p.base) +
        p.low*bit (b.s x≤3) + p.high*loss 4 (b.s x) (b.d x) + p.pair*bit (b.s x=2) +
        p.out*(2*loss 3 (b.s x) (b.d x) + (2*b.s x+b.d x)) + p.maxM*(2*b.s x+b.d x)) := by
    refine sum_le_sum fun x hx => ?_
    have s : 2 ≤ b.s x ∧ b.s x ≤ 7 := b.sz x hx
    have d : b.s x + b.d x ≤ 8 := (b.rows x hx).2.2
    have i : b.i U x ≤ U.card := card_le_card inter_subset_right
    have a : b.i U x ≤ b.s x := card_le_card inter_subset_left
    have sub : b.S x ∪ U ⊆ b.A := union_subset (b.rows x hx).1 ua
    have len := (card_le_card sub).trans_eq b.na
    have un : (b.S x ∪ U).card + b.i U x = b.s x + U.card := card_union_add_card_inter _ _
    exact cert.1 ⟨b.s x,by omega⟩ ⟨b.d x,by omega⟩ ⟨b.i U x,by omega⟩ (shape x hx)
      d a (by change b.s x ≤ b.i U x+5; omega) (degree x hx)
  have totals := (summary b).1
  have muls := Nat.mul_le_mul_left 8 (reference_value b p U ua hu)
  have hL := Nat.mul_le_mul_left p.left left
  have hR := Nat.mul_le_mul_left p.right other
  have hC := Nat.mul_le_mul_left p.copy copy
  have hS := Nat.mul_le_mul_left p.low small
  have hD := Nat.mul_le_mul_left p.high deficit
  have hT := Nat.mul_le_mul_left p.pair two
  have hO := Nat.mul_le_mul_left p.out out
  have lo := b.lo
  have hi := b.hi
  have gap := cert.2 ⟨b.m-97, by omega⟩
  dsimp only at gap
  rw [show 97 + (b.m-97) = b.m by omega] at gap
  simp only [sum_add_distrib, sum_const, smul_eq_mul, b.nc, ← mul_sum] at totals rows hO
  rw [totals] at rows hO
  unfold Board.M at muls
  omega

def price12 : Prices :=
  ⟨⟨2, 0, 8, 2, 0⟩, ⟨0, 0, 0, 1, 0⟩, 618, 0, 105, 0, 0, 0, 0, 125, 0, 138⟩

set_option maxHeartbeats 1500000 in
lemma table12 : RowTable price12 3 2 ∧ Strict price12 0 5 128 0 512 := by
  unfold RowTable Strict RowCheck
  decide

def price03 : Prices :=
  ⟨⟨6, 0, 10, 4, 1⟩, ⟨2, 0, 0, 3, 0⟩, 1281, 192, 63, 128, 513, 0, 0, 128, 0, 224⟩

set_option maxHeartbeats 1500000 in
lemma table03 : RowTable price03 3 3 ∧ Strict price03 3 5 1 0 512 := by
  unfold RowTable Strict RowCheck
  decide

def price13 : Prices :=
  ⟨⟨2, 2, 2, 0, 2⟩, ⟨2, 0, 4, 0, 2⟩, 731, 512, 0, 192, 0, 0, 0, 0, 8, 206⟩

set_option maxHeartbeats 1500000 in
lemma table13 : RowTable price13 3 3 ∧ Strict price13 3 2 128 0 512 := by
  unfold RowTable Strict RowCheck
  decide

def price04 : Prices :=
  ⟨⟨8, 4, 0, 2, 1⟩, ⟨2, 0, 6, 1, 2⟩, 992, 528, 139, 182, 0, 0, 0, 2, 0, 270⟩

set_option maxHeartbeats 1500000 in
lemma table04 : RowTable price04 3 4 ∧ Strict price04 4 5 128 0 512 := by
  unfold RowTable Strict RowCheck
  decide

def price22 : Prices :=
  ⟨⟨4, 0, 2, 0, 1⟩, ⟨0, 0, 0, 1, 0⟩, 608, 0, 145, 128, 0, 224, 112, 104, 0, 70⟩

set_option maxHeartbeats 1500000 in
lemma table22 : RowTable price22 2 2 ∧ Strict price22 0 3 128 1 196 := by
  unfold RowTable Strict RowCheck
  decide

def price23 : Prices :=
  ⟨⟨4, 0, 2, 2, 2⟩, ⟨0, 0, 0, 0, 2⟩, 1094, 422, 175, 412, 0, 630, 318, 232, 0, 128⟩

set_option maxHeartbeats 1500000 in
lemma table23 : RowTable price23 2 3 ∧ Strict price23 3 3 128 1 196 := by
  unfold RowTable Strict RowCheck
  decide

def price24 : Prices :=
  ⟨⟨8, 12, 0, 0, 7⟩, ⟨12, 0, 0, 0, 6⟩, 2781, 1568, 39, 1304, 0, 2261, 456, 0, 0, 416⟩

set_option maxHeartbeats 1500000 in
lemma table24 : RowTable price24 2 4 ∧ Strict price24 4 3 128 1 196 := by
  unfold RowTable Strict RowCheck
  decide

lemma neighborhood (b : Board) (x : Fin 25) (hx : x ∈ b.C) :
    ∀ y ∈ b.D x, ∀ z ∈ b.D x, z ∉ b.D y :=
  fun y hy _ hz => disjoint_left.mp (b.edge x hx y hy).2.2 hz

lemma few_large_deficits (b : Board) (many : 3 ≤ b.L.card) :
    (∑ x ∈ b.C, loss 4 (b.s x) (b.d x)) ≤ 1 := by
  obtain ⟨sub,bd,_⟩ := low_facts b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < b.L.card by omega)
  have ex : ∃ I : Set25, I ⊆ b.L ∧ I.card = 2 ∧ ∀ u ∈ I, ∀ v ∈ I, v ∉ b.D u := by
    by_cases h : b.L.erase x ⊆ b.D x
    · obtain ⟨I,hi,ci⟩ := exists_subset_card_eq
        (show 2 ≤ (b.L.erase x).card by rw [card_erase_of_mem hx]; omega)
      exact ⟨I, fun _ hz => (mem_erase.mp (hi hz)).2, ci,
        fun u hu v hv => neighborhood b x (sub hx) u (h (hi hu)) v (h (hi hv))⟩
    · obtain ⟨y,hy,ne⟩ := not_subset.mp h
      obtain ⟨hne,yl⟩ := mem_erase.mp hy
      have ny : x ∉ b.D y := fun e => ne (b.edge y (sub yl) x e).1
      refine ⟨{y,x},insert_subset_iff.mpr ⟨yl,singleton_subset_iff.mpr hx⟩,card_pair hne,?_⟩
      intro a ha z hz
      have xx := no_loop b x (sub hx)
      have yy := no_loop b y (sub yl)
      simp only [mem_insert, mem_singleton] at ha hz
      rcases ha with rfl | rfl <;> rcases hz with rfl | rfl <;> assumption
  obtain ⟨I,hi,ci,ind⟩ := ex
  have bound := loss_bound b I (fun _ hz => sub (hi hz)) ind 4
    (fun z hz => Nat.lt_succ_of_le (bd z (hi hz)).2)
  have s : (∑ x ∈ I, b.s x) ≤ ∑ _x ∈ I, 3 :=
    sum_le_sum fun x hx => (bd x (hi hx)).2
  rw [sum_const, smul_eq_mul, ci] at s
  have := b.lo
  omega

lemma two_row (b : Board) (x : Fin 25) (xc : x ∈ b.C) (sx : b.s x = 2) :
    b.L.card ≤ 3 ∧ (∑ z ∈ b.C, (2*loss 3 (b.s z) (b.d z) + (2*b.s z+b.d z))) ≤ 196 := by
  obtain ⟨sub,bd,simple⟩ := low_facts b
  have xl : x ∈ b.L := by rw [b.low]; exact mem_filter.mpr ⟨xc,by change b.s x ≤ 3; omega⟩
  have ext : b.L.erase x ⊆ b.D x := fun y hy =>
    small_edge b.L b.S b.D b.m b.lo b.small bd simple x y xl
      (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm sx
  have few := small_triple b.L b.S b.D b.m b.lo b.small bd _ (erase_subset x b.L)
    (fun u hu v hv => neighborhood b x xc u (ext hu) v (ext hv))
  rw [card_erase_of_mem xl] at few
  have cost := loss_bound b {x} (singleton_subset_iff.mpr xc) (by
    intro u hu v hv
    rw [mem_singleton.mp hu, mem_singleton.mp hv]
    exact no_loop b x xc) 3 (by
      intro z hz
      rw [mem_singleton.mp hz, sx]
      decide)
  rw [card_singleton, sum_singleton, sx] at cost
  rw [sum_add_distrib, ← mul_sum, (summary b).1]
  constructor <;> omega

lemma loss_cap (b : Board) (k : ℕ) :
    (∑ x ∈ b.C, loss k (b.s x) (b.d x)) ≤ 128 := by
  have h : (∑ x ∈ b.C, loss k (b.s x) (b.d x)) ≤ ∑ _x ∈ b.C, 8 := by
    refine sum_le_sum fun x _ => ?_
    unfold loss short
    split_ifs <;> omega
  rw [sum_const, smul_eq_mul, b.nc] at h
  exact h

lemma zeros (b : Board) (U : Set25) (x : Fin 25) (hx : x ∈ b.C)
    (sx : b.s x = 4) (ix : b.i U x = 4) (hu : U.card = 4) :
    b.d x ≤ ∑ z ∈ b.C, bit (b.i U z = 0) := by
  have su : b.S x = U := by
    have e : b.S x ∩ U = b.S x := eq_of_subset_of_card_le inter_subset_left
      (by change b.s x ≤ b.i U x; omega)
    rw [← e]
    exact eq_of_subset_of_card_le inter_subset_right (by change U.card ≤ b.i U x; omega)
  unfold bit
  rw [← card_filter]
  refine card_le_card fun z hz => mem_filter.mpr ⟨(b.rows x hx).2.1 hz, ?_⟩
  unfold Board.i
  rw [← su, disjoint_iff_inter_eq_empty.mp (b.edge x hx z hz).2.1.symm, card_empty]

/- Anchor the partition at a full five-point row. At least
   three rows are contained in its complement. Split according
   to how many rows are disjoint from that complement. -/
set_option maxHeartbeats 1300000 in
lemma few_twos (b : Board) (few : (∑ x ∈ b.C, bit (b.s x = 2)) ≤ 1) : False := by
  obtain ⟨x,xc,sx,dx⟩ := full b few
  let U := b.A \ b.S x
  have ua : U ⊆ b.A := sdiff_subset
  have hu : U.card = 4 := by
    unfold U
    rw [card_sdiff_of_subset (b.rows x xc).1, b.na, show (b.S x).card = 5 from sx]
  have ix : b.i U x = 0 := by
    have d : Disjoint (b.S x) U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    unfold Board.i
    rw [disjoint_iff_inter_eq_empty.mp d, card_empty]
  have copy : 1 ≤ ∑ z ∈ b.C, bit (b.s z=5 ∧ b.d z=3 ∧ b.i U z=0) := by
    unfold bit
    rw [← card_filter]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨xc,sx,dx,ix⟩⟩
  have left : 3 ≤ ∑ z ∈ b.C, bit (b.i U z = b.s z) := by
    unfold bit
    rw [← card_filter, ← dx]
    refine card_le_card fun z hz => ?_
    have zc := (b.rows x xc).2.1 hz
    have sub : b.S z ⊆ U := fun _ h => mem_sdiff.mpr ⟨(b.rows z zc).1 h,
      disjoint_left.mp (b.edge x xc z hz).2.1.symm h⟩
    exact mem_filter.mpr ⟨zc,congrArg Finset.card (inter_eq_left.mpr sub)⟩
  let Z := ∑ z ∈ b.C, bit (b.i U z = 0)
  have deg (j : ℕ) (bound : Z ≤ j ∨ j = 4) (z) (hz : z ∈ b.C)
      (sz : b.s z = 4) (iz : b.i U z = 4) : b.d z ≤ j := by
    rcases bound with h | h
    · exact (zeros b U z hz sz iz hu).trans h
    · have h' : b.s z + b.d z ≤ 8 := (b.rows z hz).2.2
      omega
  have eq : (∑ z ∈ b.C, bit (b.s z ≤ 3)) = b.L.card := by
    unfold bit Board.s
    rw [← card_filter, b.low]
  have card := b.nl
  have cap := loss_cap b 4
  by_cases two : ∃ t ∈ b.C, b.s t = 2
  · obtain ⟨t,tc,st⟩ := two
    obtain ⟨cl,out⟩ := two_row b t tc st
    have lower : ∀ t ∈ b.C, 2 ≤ b.s t := fun z hz => (b.sz z hz).1
    rcases (show Z ≤ 2 ∨ Z = 3 ∨ 4 ≤ Z by omega) with hz | hz | hz
    · exact collect b U ua hu price22 2 2 0 3 128 1 196 lower (deg 2 (Or.inl hz))
        left (Nat.zero_le _) copy (eq.le.trans cl) cap few out table22
    · exact collect b U ua hu price23 2 3 3 3 128 1 196 lower (deg 3 (Or.inl hz.le))
        left hz.ge copy (eq.le.trans cl) cap few out table23
    · exact collect b U ua hu price24 2 4 4 3 128 1 196 lower (deg 4 (Or.inr rfl))
        left hz copy (eq.le.trans cl) cap few out table24
  · have lower (z) (hz : z ∈ b.C) : 3 ≤ b.s z := by
      have ne : b.s z ≠ 2 := fun e => two ⟨z,hz,e⟩
      have le : 2 ≤ b.s z := (b.sz z hz).1
      omega
    have no : (∑ z ∈ b.C, bit (b.s z=2)) ≤ 0 := by
      have e : (∑ z ∈ b.C, bit (b.s z=2)) = 0 :=
        sum_eq_zero fun z hz => if_neg (fun s => two ⟨z,hz,s⟩)
      exact e.le
    have out : (∑ z ∈ b.C, (2*loss 3 (b.s z) (b.d z) + (2*b.s z+b.d z))) ≤ 512 := by
      rw [sum_add_distrib, ← mul_sum, (summary b).1]
      have := loss_cap b 3
      have := b.hi
      omega
    rcases (show Z ≤ 2 ∨ Z = 3 ∨ 4 ≤ Z by omega) with hz | hz | hz
    · exact collect b U ua hu price12 3 2 0 5 128 0 512 lower (deg 2 (Or.inl hz))
        left (Nat.zero_le _) copy (eq.le.trans card) cap no out table12
    · by_cases cl : b.L.card ≤ 2
      · exact collect b U ua hu price13 3 3 3 2 128 0 512 lower (deg 3 (Or.inl hz.le))
          left hz.ge copy (eq.le.trans cl) cap no out table13
      · exact collect b U ua hu price03 3 3 3 5 1 0 512 lower (deg 3 (Or.inl hz.le))
          left hz.ge copy (eq.le.trans card) (few_large_deficits b (by omega)) no out table03
    · exact collect b U ua hu price04 3 4 4 5 128 0 512 lower (deg 4 (Or.inr rfl))
        left hz copy (eq.le.trans card) cap no out table04

/- With two supports of size two, both of them can be used
   at once. Here i,j,k count the points of a row in the two
   supports and the remaining five points. -/
def joint (s d i j k : ℕ) :=
  6 * (majority 2 s d i + majority 2 s d j) +
  2 * (addRow 2 5 s d i k + addRow 2 5 s d j k) +
  7 * majority 5 s d k + 8 * (column 2 s d i + column 2 s d j)

lemma joint_bound (b : Board) (X Y Q : Set25)
    (xa : X ⊆ b.A) (ya : Y ⊆ b.A) (qa : Q ⊆ b.A)
    (qx : Disjoint X Q) (qy : Disjoint Y Q)
    (nx : X.card = 2) (ny : Y.card = 2) (nq : Q.card = 5) :
    (∑ z ∈ b.C, joint (b.s z) (b.d z) (b.i X z) (b.i Y z) (b.i Q z)) ≤ 110 * b.M := by
  have x := majority_bound b X xa (by omega)
  have y := majority_bound b Y ya (by omega)
  have q := majority_bound b Q qa (by omega)
  have xq := add_bound b X Q xa qa qx
  have yq := add_bound b Y Q ya qa qy
  have cx := column_bound b X xa
  have cy := column_bound b Y ya
  rw [nx] at x xq cx
  rw [ny] at y yq cy
  rw [nq] at q xq yq
  unfold joint
  simp only [sum_add_distrib, ← mul_sum]
  omega

set_option maxHeartbeats 2400000 in
lemma joint_table (s d i j k r : ℕ) (lo : 4 ≤ s) (hi : s ≤ 7) (deg : s+d ≤ 8)
    (pi : i ≤ 2) (pj : j ≤ 2) (pk : k ≤ 5) (eq : s = i+j+k)
    (rb : r ≤ 1) (rd : r ≤ d) (edge : 0 < r → i=0 ∨ j=0) (big : 6 ≤ s → d=r) :
    54*d + 58*r + 102*s + 10*((d-r)*bit (k≤1)) ≤
      joint s d i j k + 10*((d-r)*bit (4≤k)) + 190 := by
  have tab : ∀ I J : Fin 3, ∀ K : Fin 6, ∀ D : Fin 5, ∀ R : Fin 2,
      let a := I.val + J.val + K.val
      4 ≤ a → a ≤ 7 → a + D.val ≤ 8 → R.val ≤ D.val →
      (0 < R.val → I.val=0 ∨ J.val=0) → (6 ≤ a → D.val=R.val) →
      54*D.val + 58*R.val + 102*a + 10*((D.val-R.val)*bit (K.val≤1)) ≤
        joint a D.val I.val J.val K.val + 10*((D.val-R.val)*bit (4≤K.val)) + 190 := by decide
  subst s
  exact tab ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ ⟨d, by omega⟩ ⟨r, by omega⟩
    lo hi deg rd edge big

lemma pair_count (b : Board) (P : Set25) (sub : P ⊆ b.C) :
    (∑ z ∈ b.C, (b.D z ∩ P).card) = ∑ z ∈ P, b.d z := by
  calc
    _ = ∑ z ∈ P, (b.D z ∩ b.C).card := by
      simp_rw [inter_comm (b.D _), ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have e : x ∈ b.D y ↔ y ∈ b.D x :=
        ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x (sub hx) y h).1⟩
      simp only [e]
    _ = _ := sum_congr rfl fun z hz => congrArg Finset.card (inter_eq_left.mpr (b.rows z (sub hz)).2.1)

lemma singleton_bound (b : Board) (x : Fin 25) (hx : x ∈ b.C) (sx : b.s x = 2) :
    b.d x + b.w + 24 ≤ b.m := by
  have h := admissible b ∅ (empty_subset _) (fun z => z = x) (by
    intro a _ ha z _ hz
    rw [ha,hz]
    exact no_loop b x hx)
  simp only [Board.i, inter_empty, card_empty, Nat.sub_zero, sum_add_distrib, sum_ite_eq',
    if_pos hx, Board.M] at h
  have q : (∑ z ∈ b.C, b.s z) = b.w := b.sumS
  rw [q, sx] at h
  unfold gain at h
  have := b.lo
  omega

lemma interior (b : Board) (x y : Fin 25) (xc : x ∈ b.C) (yc : y ∈ b.C)
    (sx : b.s x = 2) (sy : b.s y = 2) (xy : x ≠ y) :
    y ∈ b.D x ∧ ∀ z ∈ b.C \ {x,y}, 4 ≤ b.s z := by
  obtain ⟨_,bd,simple⟩ := low_facts b
  have xl : x ∈ b.L := by rw [b.low]; exact mem_filter.mpr ⟨xc,by change b.s x ≤ 3; omega⟩
  have yl : y ∈ b.L := by rw [b.low]; exact mem_filter.mpr ⟨yc,by change b.s y ≤ 3; omega⟩
  have e := small_edge b.L b.S b.D b.m b.lo b.small bd simple x y xl yl xy sx
  refine ⟨e, fun z hz => ?_⟩
  obtain ⟨zc,out⟩ := mem_sdiff.mp hz
  simp only [mem_insert, mem_singleton, not_or] at out
  by_contra ht
  have zl : z ∈ b.L := by rw [b.low]; exact mem_filter.mpr ⟨zc,by change b.s z ≤ 3; omega⟩
  exact disjoint_left.mp (b.edge x xc y e).2.2
    (small_edge b.L b.S b.D b.m b.lo b.small bd simple x z xl zl (Ne.symm out.1) sx)
    (small_edge b.L b.S b.D b.m b.lo b.small bd simple y z yl zl (Ne.symm out.2) sy)

lemma pay_row (b : Board) (x y : Fin 25) (xc : x ∈ b.C)
    (e : y ∈ b.D x) (large : ∀ z ∈ b.C \ {x,y}, 4 ≤ b.s z)
    (X Y Q : Set25) (sx : X = b.S x) (sy : Y = b.S y)
    (nx : X.card = 2) (ny : Y.card = 2) (nq : Q.card = 5)
    (part : X ∪ Y ∪ Q = b.A) (dis : Disjoint (X ∪ Y) Q)
    (z : Fin 25) (hz : z ∈ b.C \ {x,y}) :
    54*b.d z + 58*(b.D z ∩ {x,y}).card + 102*b.s z +
        10*((b.D z ∩ (b.C \ {x,y})).card * bit (b.i Q z≤1)) ≤
      joint (b.s z) (b.d z) (b.i X z) (b.i Y z) (b.i Q z) +
        10*((b.D z ∩ (b.C \ {x,y})).card * bit (4≤b.i Q z)) + 190 := by
  have zc := (mem_sdiff.mp hz).1
  obtain ⟨za,dc,deg⟩ := b.rows z zc
  have ne : Disjoint X Y := by rw [sx,sy]; exact (b.edge x xc y e).2.1
  have split (U V : Set25) (d : Disjoint U V) : b.i (U ∪ V) z = b.i U z + b.i V z := by
    have eq : b.S z ∩ (U ∪ V) = (b.S z ∩ U) ∪ (b.S z ∩ V) := inter_union_distrib_left _ _ _
    unfold Board.i
    rw [eq, card_union_of_disjoint (disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp d (mem_inter.mp h).2 (mem_inter.mp h').2)]
  have sum : b.s z = b.i X z + b.i Y z + b.i Q z := by
    rw [← split _ _ ne, ← split _ _ dis, part]
    exact congrArg Finset.card (inter_eq_left.mpr za).symm
  have i : b.i X z ≤ 2 := (card_le_card inter_subset_right).trans_eq nx
  have j : b.i Y z ≤ 2 := (card_le_card inter_subset_right).trans_eq ny
  have k : b.i Q z ≤ 5 := (card_le_card inter_subset_right).trans_eq nq
  let R : Set25 := b.D z ∩ {x,y}
  have rd : R.card ≤ b.d z := card_le_card inter_subset_left
  have rb : R.card ≤ 1 := by
    by_cases h : x ∈ b.D z
    · have h' : y ∉ b.D z := fun a => disjoint_left.mp (b.edge x xc y e).2.2
        (b.edge z zc x h).1 (b.edge z zc y a).1
      have sub : R ⊆ {x} := by
        intro u hu
        obtain ⟨ud,up⟩ := mem_inter.mp hu
        simp only [mem_insert, mem_singleton] at up
        exact mem_singleton.mpr (up.resolve_right (fun uy => h' (uy ▸ ud)))
      exact (card_le_card sub).trans_eq (card_singleton _)
    · have sub : R ⊆ {y} := by
        intro u hu
        obtain ⟨ud,up⟩ := mem_inter.mp hu
        exact (mem_insert.mp up).resolve_left (fun ux => h (ux ▸ ud))
      exact (card_le_card sub).trans_eq (card_singleton _)
  have link : 0 < R.card → b.i X z = 0 ∨ b.i Y z = 0 := by
    intro hh
    obtain ⟨a,ha⟩ := card_pos.mp hh
    obtain ⟨ad,ap⟩ := mem_inter.mp ha
    have t : b.i (b.S a) z = 0 := by
      unfold Board.i
      rw [disjoint_iff_inter_eq_empty.mp (b.edge z zc a ad).2.1, card_empty]
    simp only [mem_insert, mem_singleton] at ap
    rw [sx,sy]
    rcases ap with rfl | rfl
    · exact Or.inl t
    · exact Or.inr t
  have big (high : 6 ≤ b.s z) : b.d z = R.card := by
    have sub : b.D z ⊆ ({x,y} : Set25) := by
      intro u hu
      by_contra no
      have uc := dc hu
      have low := large u (mem_sdiff.mpr ⟨uc,no⟩)
      have cap := card_le_card (union_subset za (b.rows u uc).1)
      rw [card_union_of_disjoint (b.edge z zc u hu).2.1, b.na] at cap
      unfold Board.s at high low
      omega
    exact congrArg Finset.card (inter_eq_left.mpr sub).symm
  have rest : (b.D z ∩ (b.C \ {x,y})).card = b.d z - R.card := by
    have eq : b.D z ∩ (b.C \ {x,y}) = b.D z \ {x,y} := by
      ext a
      by_cases ha : a ∈ b.D z
      · simp [ha,dc ha]
      · simp [ha]
    rw [eq]
    have h : R.card + (b.D z \ {x,y}).card = b.d z := card_inter_add_card_sdiff _ _
    omega
  rw [rest]
  exact joint_table _ _ _ _ _ _ (large z hz) (b.sz z zc).2 deg i j k sum rb rd link big

set_option maxHeartbeats 1400000 in
lemma two_twos (b : Board) (x y : Fin 25) (xc : x ∈ b.C) (yc : y ∈ b.C)
    (sx : b.s x = 2) (sy : b.s y = 2) (xy : x ≠ y) : False := by
  let X := b.S x
  let Y := b.S y
  let Q := b.A \ (X ∪ Y)
  let P : Set25 := {x,y}
  let H := b.C \ P
  let W := fun z => joint (b.s z) (b.d z) (b.i X z) (b.i Y z) (b.i Q z)
  have nx : X.card = 2 := sx
  have ny : Y.card = 2 := sy
  obtain ⟨e,large⟩ := interior b x y xc yc sx sy xy
  have dis : Disjoint X Y := (b.edge x xc y e).2.1
  have ax : X ⊆ b.A := (b.rows x xc).1
  have ay : Y ⊆ b.A := (b.rows y yc).1
  have aq : Q ⊆ b.A := sdiff_subset
  have part : X ∪ Y ∪ Q = b.A := by
    rw [union_comm]
    exact sdiff_union_of_subset (union_subset ax ay)
  have de : Disjoint (X ∪ Y) Q :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have qx : Disjoint X Q := disjoint_left.mpr fun _ h =>
    disjoint_left.mp de (mem_union.mpr (Or.inl h))
  have qy : Disjoint Y Q := disjoint_left.mpr fun _ h =>
    disjoint_left.mp de (mem_union.mpr (Or.inr h))
  have nq : Q.card = 5 := by
    unfold Q
    rw [card_sdiff_of_subset (union_subset ax ay), card_union_of_disjoint dis, nx, ny, b.na]
  have pc : P ⊆ b.C := insert_subset_iff.mpr ⟨xc,singleton_subset_iff.mpr yc⟩
  have hc : H ⊆ b.C := sdiff_subset
  have nh : H.card = 14 := by
    unfold H
    rw [card_sdiff_of_subset pc, b.nc, show P.card = 2 from card_pair xy]
  have split (f : Fin 25 → ℕ) : (∑ z ∈ H, f z) + (f x + f y) = ∑ z ∈ b.C, f z := by
    have h := sum_sdiff pc (f := f)
    unfold P at h
    rw [sum_pair xy] at h
    exact h
  have sx' : b.i X x = 2 := by change (X ∩ X).card = 2; rw [inter_self,nx]
  have sy' : b.i Y y = 2 := by change (Y ∩ Y).card = 2; rw [inter_self,ny]
  have iy : b.i Y x = 0 := by
    change (X ∩ Y).card = 0
    rw [disjoint_iff_inter_eq_empty.mp dis, card_empty]
  have ix : b.i X y = 0 := by
    change (Y ∩ X).card = 0
    rw [disjoint_iff_inter_eq_empty.mp dis.symm, card_empty]
  have xq : b.i Q x = 0 := by
    change (X ∩ Q).card = 0
    rw [disjoint_iff_inter_eq_empty.mp qx, card_empty]
  have yq : b.i Q y = 0 := by
    change (Y ∩ Q).card = 0
    rw [disjoint_iff_inter_eq_empty.mp qy, card_empty]
  have root : ∀ D : Fin 7, joint 2 D.val 2 0 0 = 48*D.val+204 ∧
      joint 2 D.val 0 2 0 = 48*D.val+204 := by decide
  have dx : b.s x + b.d x ≤ 8 := (b.rows x xc).2.2
  have dy : b.s y + b.d y ≤ 8 := (b.rows y yc).2.2
  have paid : (∑ z ∈ H, W z) + (48*b.d x+204 + (48*b.d y+204)) ≤ 110*b.M := by
    have h := (split W).le.trans (joint_bound b X Y Q ax ay aq qx qy nx ny nq)
    have h₁ : W x = 48*b.d x+204 := by
      unfold W
      rw [sx,sx',iy,xq]
      exact (root ⟨b.d x, by omega⟩).1
    have h₂ : W y = 48*b.d y+204 := by
      unfold W
      rw [sy,ix,sy',yq]
      exact (root ⟨b.d y, by omega⟩).2
    rwa [h₁,h₂] at h
  have charge : (∑ z ∈ H, (54*b.d z + 58*(b.D z ∩ P).card + 102*b.s z +
        10*((b.D z ∩ H).card * bit (b.i Q z≤1)))) ≤
      ∑ z ∈ H, (W z + 10*((b.D z ∩ H).card * bit (4≤b.i Q z)) + 190) :=
    sum_le_sum (pay_row b x y xc e large X Y Q rfl rfl nx ny nq part de)
  have bal := two_balance H Q b.S b.D nq (fun z hz t _ ht =>
    ⟨(b.edge z (hc hz) t ht).1,(b.edge z (hc hz) t ht).2.1⟩)
  have link := split (fun z => (b.D z ∩ P).card)
  have rx : b.D x ∩ P = {y} := by
    ext z
    by_cases h : z = x
    · simp [h,no_loop b x xc,xy]
    · by_cases h' : z = y
      · simp [P,h',e]
      · simp [P,h,h']
  have ry : b.D y ∩ P = {x} := by
    ext z
    by_cases h : z = y
    · simp [h,no_loop b y yc,xy.symm]
    · by_cases h' : z = x
      · simp [P,h',(b.edge x xc y e).1]
      · simp [P,h,h']
  rw [rx,ry,card_singleton,card_singleton,pair_count b P pc] at link
  have pp : (∑ z ∈ P, b.d z) = b.d x + b.d y := sum_pair xy
  rw [pp] at link
  have ds := split b.d
  have ss := split b.s
  have total : (∑ z ∈ b.C, b.s z) = b.w := b.sumS
  rw [total, sx, sy] at ss
  have bound : (∑ z ∈ H, (b.s z + b.d z)) ≤ ∑ _z ∈ H, 8 :=
    sum_le_sum fun z hz => (b.rows z (hc hz)).2.2
  rw [sum_add_distrib, sum_const, smul_eq_mul, nh] at bound
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nh] at charge
  unfold Board.i bit at charge
  have a := singleton_bound b x xc sx
  have c := singleton_bound b y yc sy
  have lo := b.lo
  have t := (summary b).2
  have gap := b.gap
  unfold Board.M at paid
  omega

lemma finish (b : Board) : False := by
  by_cases few : (∑ x ∈ b.C, bit (b.s x = 2)) ≤ 1
  · exact few_twos b few
  unfold bit at few
  rw [← card_filter] at few
  let P := b.C.filter (fun x => b.s x = 2)
  change ¬ P.card ≤ 1 at few
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (P.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne,yp⟩ := mem_erase.mp hy
  exact two_twos b x y (mem_filter.mp hx).1 (mem_filter.mp yp).1
    (mem_filter.mp hx).2 (mem_filter.mp yp).2 (Ne.symm ne)

end SparseRows

open SparseRows

theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro A C L S D m w na nc _ac lo hi gap _lower rows _cols wt total low _ne nl sz _forced edge small
  by_contra fail
  have sumS : (∑ x ∈ C, (S x).card) = w := by
    rw [wt, count_inc]
    exact sum_congr rfl fun x hx => congrArg Finset.card (inter_eq_left.mpr (rows x hx).1).symm
  exact finish ⟨A,C,L,S,D,m,w,na,nc,lo,hi,gap,rows,sumS,total,low,nl,sz,edge,small,
    fun T sub card => lt_of_not_ge fun h => fail ⟨T,sub,card,h⟩⟩

end Child1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1.main Child0.result Child1.result
