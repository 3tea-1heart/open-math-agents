import OMAReductions.R_LatinSquare_molsOrder12_R1
import Mathlib

namespace OMA.P_LatinSquare_molsOrder12_R1_H3

open Finset

private abbrev Pt := Fin 12 × Fin 12

private def cls (L9 : Fin 9 → LatinSquare 12) (i : Fin 11) (p : Pt) : Fin 12 :=
  if h0 : i.val = 0 then p.1
  else if h1 : i.val = 1 then p.2
  else (L9 ⟨i.val - 2, by omega⟩).mat p.1 p.2

private lemma cls_zero (L9 : Fin 9 → LatinSquare 12) (p : Pt) :
    cls L9 ⟨0, by decide⟩ p = p.1 := by
  simp [cls]

private lemma cls_one (L9 : Fin 9 → LatinSquare 12) (p : Pt) :
    cls L9 ⟨1, by decide⟩ p = p.2 := by
  simp [cls]

private lemma cls_succ2 (L9 : Fin 9 → LatinSquare 12) (a : Fin 9) (p : Pt) :
    cls L9 ⟨a.val + 2, by omega⟩ p = (L9 a).mat p.1 p.2 := by
  have h1 : a.val + 2 ≠ 1 := by omega
  simp [cls, h1]

private lemma cls_pair_inj (L9 : Fin 9 → LatinSquare 12)
    (hL9 : LatinSquare.MutuallyOrthogonal L9)
    {i j : Fin 11} (hij : i ≠ j) :
    Function.Injective (fun p : Pt => (cls L9 i p, cls L9 j p)) := by
  intro p q hpq
  have hi : cls L9 i p = cls L9 i q := congrArg Prod.fst hpq
  have hj : cls L9 j p = cls L9 j q := congrArg Prod.snd hpq
  by_cases hi0 : i.val = 0
  · have hp1 : p.1 = q.1 := by simpa [cls, hi0] using hi
    by_cases hj0 : j.val = 0
    · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · by_cases hj1 : j.val = 1
      · have hp2 : p.2 = q.2 := by simpa [cls, hj0, hj1] using hj
        exact Prod.ext hp1 hp2
      · have hmat : (L9 ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
            (L9 ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
          simpa [cls, hj0, hj1] using hj
        rw [hp1] at hmat
        exact Prod.ext hp1 ((L9 ⟨j.val - 2, by omega⟩).row_injective q.1 hmat)
  · by_cases hi1 : i.val = 1
    · have hp2 : p.2 = q.2 := by simpa [cls, hi0, hi1] using hi
      by_cases hj0 : j.val = 0
      · have hp1 : p.1 = q.1 := by simpa [cls, hj0] using hj
        exact Prod.ext hp1 hp2
      · by_cases hj1 : j.val = 1
        · exact absurd (Fin.ext (hi1.trans hj1.symm)) hij
        · have hmat : (L9 ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
              (L9 ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [cls, hj0, hj1] using hj
          rw [hp2] at hmat
          have hp1 : p.1 = q.1 := (L9 ⟨j.val - 2, by omega⟩).col_injective q.2 hmat
          exact Prod.ext hp1 hp2
    · by_cases hj0 : j.val = 0
      · have hp1 : p.1 = q.1 := by simpa [cls, hj0] using hj
        have hmat : (L9 ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
            (L9 ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
          simpa [cls, hi0, hi1] using hi
        rw [hp1] at hmat
        exact Prod.ext hp1 ((L9 ⟨i.val - 2, by omega⟩).row_injective q.1 hmat)
      · by_cases hj1 : j.val = 1
        · have hp2 : p.2 = q.2 := by simpa [cls, hj0, hj1] using hj
          have hmat : (L9 ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
              (L9 ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [cls, hi0, hi1] using hi
          rw [hp2] at hmat
          have hp1 : p.1 = q.1 := (L9 ⟨i.val - 2, by omega⟩).col_injective q.2 hmat
          exact Prod.ext hp1 hp2
        · have hne : (⟨i.val - 2, by omega⟩ : Fin 9) ≠ ⟨j.val - 2, by omega⟩ := by
            intro h
            apply hij
            have hval : i.val - 2 = j.val - 2 := congrArg Fin.val h
            exact Fin.ext (by omega)
          have him : (L9 ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
              (L9 ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [cls, hi0, hi1] using hi
          have hjm : (L9 ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
              (L9 ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [cls, hj0, hj1] using hj
          exact hL9 hne (Prod.ext him hjm)

private lemma cls_pair_bij (L9 : Fin 9 → LatinSquare 12)
    (hL9 : LatinSquare.MutuallyOrthogonal L9)
    {i j : Fin 11} (hij : i ≠ j) :
    Function.Bijective (fun p : Pt => (cls L9 i p, cls L9 j p)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨cls_pair_inj L9 hL9 hij, rfl⟩

section SRG

variable (f : Fin 11 → Pt → Fin 12)
variable (hbij : ∀ ⦃i j : Fin 11⦄, i ≠ j → Function.Bijective (fun p : Pt => (f i p, f j p)))

private def adj (x y : Pt) : Prop :=
  x ≠ y ∧ ∀ i : Fin 11, f i x ≠ f i y

private instance decAdj (x y : Pt) : Decidable (adj f x y) := by
  unfold adj; infer_instance

private lemma adj_irrefl (x : Pt) : ¬ adj f x x := fun h => h.1 rfl

private lemma adj_symm {x y : Pt} (h : adj f x y) : adj f y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

private def N (x : Pt) : Finset Pt :=
  Finset.univ.filter (fun y => adj f x y)

private lemma mem_N {x y : Pt} : y ∈ N f x ↔ adj f x y := by
  simp [N]

private def C (i : Fin 11) (x : Pt) : Finset Pt :=
  Finset.univ.filter (fun y => y ≠ x ∧ f i y = f i x)

private lemma mem_C {i : Fin 11} {x y : Pt} :
    y ∈ C f i x ↔ y ≠ x ∧ f i y = f i x := by
  simp [C]

private def K (x y : Pt) : Finset Pt :=
  insert x (insert y (N f x ∩ N f y))

private def Kother (x y : Pt) : Finset Pt :=
  insert x (N f x \ insert y (N f x ∩ N f y))

private def IsClique (S : Finset Pt) : Prop :=
  ∀ ⦃a b : Pt⦄, a ∈ S → b ∈ S → a ≠ b → adj f a b

include hbij

private lemma card_C (i : Fin 11) (x : Pt) : (C f i x).card = 11 := by
  let j : Fin 11 := if i = ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hij : i ≠ j := by
    dsimp [j]
    split_ifs with h
    · rw [h]; decide
    · exact h
  let L : Finset Pt := Finset.univ.filter (fun y => f i y = f i x)
  have hLcard : L.card = 12 := by
    have hcard := Finset.card_nbij (fun y => f j y) (s := L) (t := (Finset.univ : Finset (Fin 12)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact (hbij hij).1 (Prod.ext (ha.trans hb.symm) hab))
      (fun v _ => by
        obtain ⟨y, hy⟩ := (hbij hij).2 (f i x, v)
        exact ⟨y, by simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and]; exact congrArg Prod.fst hy,
          congrArg Prod.snd hy⟩)
    simpa using hcard
  have hCeq : C f i x = L.erase x := by
    ext y
    simp [C, L]
  have hxL : x ∈ L := by simp [L]
  rw [hCeq, Finset.card_erase_of_mem hxL, hLcard]

private lemma disjoint_C {i j : Fin 11} (hij : i ≠ j) (x : Pt) :
    Disjoint (C f i x) (C f j x) := by
  rw [Finset.disjoint_left]
  intro y hyi hyj
  rw [mem_C] at hyi hyj
  exact hyi.1 ((hbij hij).1 (Prod.ext hyi.2 hyj.2))

private lemma card_N (x : Pt) : (N f x).card = 22 := by
  have hsub : N f x ⊆ Finset.univ.erase x := by
    intro y hy
    rw [mem_N] at hy
    exact Finset.mem_erase.mpr ⟨hy.1.symm, Finset.mem_univ _⟩
  have hsdiff : (Finset.univ.erase x) \ N f x = Finset.univ.biUnion (fun i : Fin 11 => C f i x) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_N, adj,
      not_and, not_forall, Decidable.not_not, Finset.mem_biUnion, mem_C, true_and]
    constructor
    · rintro ⟨hyx, h⟩
      obtain ⟨i, hi⟩ := h hyx.symm
      exact ⟨i, hyx, hi.symm⟩
    · rintro ⟨i, hyx, hi⟩
      exact ⟨hyx, fun _ => ⟨i, hi.symm⟩⟩
  have hbi : (Finset.univ.biUnion (fun i : Fin 11 => C f i x)).card = 121 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => disjoint_C f hbij hij x)]
    simp [card_C f hbij]
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, hbi] at hcard_sdiff
  have herase : (Finset.univ.erase x : Finset Pt).card = 143 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [herase] at hcard_sdiff
  omega

private lemma card_C_sdiff_N {x y : Pt} {i : Fin 11} (hfi : f i x ≠ f i y) :
    (C f i y \ N f x).card = (Finset.univ.filter (fun j : Fin 11 => j ≠ i ∧ f j x ≠ f j y)).card := by
  let S : Finset (Fin 11) := Finset.univ.filter (fun j : Fin 11 => j ≠ i ∧ f j x ≠ f j y)
  have hbij_map : ∀ j ∈ S, ∃! z : Pt, f i z = f i y ∧ f j z = f j x := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨z, hz⟩ := (hbij hj.1.symm).2 (f i y, f j x)
    refine ⟨z, ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩, ?_⟩
    intro w hw
    exact (hbij hj.1.symm).1 (Prod.ext (hw.1.trans (congrArg Prod.fst hz).symm)
      (hw.2.trans (congrArg Prod.snd hz).symm))
  symm
  refine Finset.card_bij (fun j hj => Classical.choose (hbij_map j hj)) ?_ ?_ ?_
  · intro j hj
    have hz := (Classical.choose_spec (hbij_map j hj)).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_sdiff, mem_C, mem_N]
    refine ⟨⟨?_, hz.1⟩, ?_⟩
    · intro hzy
      rw [hzy] at hz
      exact hj.2 hz.2.symm
    · intro hadj
      exact hadj.2 j hz.2.symm
  · intro j₁ hj₁ j₂ hj₂ heq
    have hz₁ := (Classical.choose_spec (hbij_map j₁ hj₁)).1
    have hz₂ := (Classical.choose_spec (hbij_map j₂ hj₂)).1
    by_contra hne
    have hzx : Classical.choose (hbij_map j₁ hj₁) = x := by
      rw [← heq] at hz₂
      exact (hbij hne).1 (Prod.ext hz₁.2 hz₂.2)
    rw [hzx] at hz₁
    exact hfi hz₁.1
  · intro z hz
    rw [Finset.mem_sdiff, mem_C, mem_N] at hz
    have hzx : z ≠ x := by
      intro h
      rw [h] at hz
      exact hfi hz.1.2
    have hnotall : ¬ ∀ j : Fin 11, f j x ≠ f j z := fun hall => hz.2 ⟨hzx.symm, hall⟩
    push Not at hnotall
    obtain ⟨j, hj⟩ := hnotall
    have hji : j ≠ i := by
      intro h
      rw [h] at hj
      exact hfi (hj.trans hz.1.2)
    have hfj : f j x ≠ f j y := by
      intro h
      apply hz.1.1
      exact (hbij hji.symm).1 (Prod.ext hz.1.2 (hj.symm.trans h))
    have hjS : j ∈ S := by
      simp [S, hji, hfj]
    refine ⟨j, hjS, ?_⟩
    exact ((Classical.choose_spec (hbij_map j hjS)).2 z ⟨hz.1.2, hj.symm⟩).symm

private lemma card_C_inter_N {x y : Pt} {i : Fin 11} (hfi : f i x ≠ f i y) :
    (C f i y ∩ N f x).card +
      (Finset.univ.filter (fun j : Fin 11 => j ≠ i ∧ f j x ≠ f j y)).card = 11 := by
  have hpart := Finset.card_sdiff_add_card_inter (C f i y) (N f x)
  rw [card_C f hbij i y, card_C_sdiff_N f hbij hfi] at hpart
  omega

private lemma card_inter_adj {x y : Pt} (hxy : adj f x y) :
    (N f x ∩ N f y).card = 10 := by
  have hsub : N f x ∩ N f y ⊆ N f x := Finset.inter_subset_left
  have hsdiff : N f x \ (N f x ∩ N f y) =
      insert y (Finset.univ.biUnion (fun i : Fin 11 => C f i y ∩ N f x)) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_N, mem_C]
    constructor
    · rintro ⟨hzx, hnot⟩
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        have hnoty : ¬ adj f y z := fun hyz => hnot ⟨hzx, hyz⟩
        have hnotall : ¬ ∀ i : Fin 11, f i y ≠ f i z := fun hall => hnoty ⟨Ne.symm hzy, hall⟩
        push Not at hnotall
        obtain ⟨i, hi⟩ := hnotall
        exact ⟨i, ⟨hzy, hi.symm⟩, hzx⟩
    · rintro (rfl | ⟨i, ⟨hzy, hi⟩, hzx⟩)
      · exact ⟨hxy, fun h => adj_irrefl f z h.2⟩
      · exact ⟨hzx, fun h => h.2.2 i hi.symm⟩
  have hy_not_bi : y ∉ Finset.univ.biUnion (fun i : Fin 11 => C f i y ∩ N f x) := by
    simp [mem_C]
  have hbi_card : (Finset.univ.biUnion (fun i : Fin 11 => C f i y ∩ N f x)).card = 11 := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ i : Fin 11, (C f i y ∩ N f x).card = 1 := by
        intro i
        have hc := card_C_inter_N f hbij (hxy.2 i)
        have hflt : (Finset.univ.filter (fun j : Fin 11 => j ≠ i ∧ f j x ≠ f j y)) =
            Finset.univ.erase i := by
          ext j
          simp [hxy.2 j]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
        have h11 : (Finset.univ : Finset (Fin 11)).card = 11 := by decide
        omega
      simp [h1]
    · intro i _ j _ hij
      exact (disjoint_C f hbij hij y).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsdiff_card : (N f x \ (N f x ∩ N f y)).card = 12 := by
    rw [hsdiff, Finset.card_insert_of_notMem hy_not_bi, hbi_card]
  have htot := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff_card, card_N f hbij x] at htot
  omega

private lemma card_inter_nonadj {x y : Pt} (hne : x ≠ y) (hnadj : ¬ adj f x y) :
    (N f x ∩ N f y).card = 2 := by
  have hex : ∃ i₀ : Fin 11, f i₀ x = f i₀ y := by
    by_contra hall
    push Not at hall
    exact hnadj ⟨hne, hall⟩
  obtain ⟨i₀, hi₀⟩ := hex
  have huniq : ∀ j : Fin 11, j ≠ i₀ → f j x ≠ f j y := by
    intro j hj hfj
    exact hne ((hbij hj).1 (Prod.ext hfj hi₀))
  have hsub : N f x ∩ N f y ⊆ N f x := Finset.inter_subset_left
  have hsdiff : N f x \ (N f x ∩ N f y) =
      (Finset.univ.erase i₀).biUnion (fun i : Fin 11 => C f i y ∩ N f x) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_univ, and_true, mem_N, mem_C]
    constructor
    · rintro ⟨hzx, hnot⟩
      have hzy : z ≠ y := by
        intro h
        rw [h] at hzx
        exact hnadj hzx
      have hnoty : ¬ adj f y z := fun hyz => hnot ⟨hzx, hyz⟩
      have hnotall : ¬ ∀ i : Fin 11, f i y ≠ f i z := fun hall => hnoty ⟨Ne.symm hzy, hall⟩
      push Not at hnotall
      obtain ⟨i, hi⟩ := hnotall
      have hii₀ : i ≠ i₀ := by
        intro h
        rw [h] at hi
        exact hzx.2 i₀ (hi₀.trans hi)
      exact ⟨i, hii₀, ⟨hzy, hi.symm⟩, hzx⟩
    · rintro ⟨i, _, ⟨hzy, hi⟩, hzx⟩
      exact ⟨hzx, fun h => h.2.2 i hi.symm⟩
  have hsdiff_card : (N f x \ (N f x ∩ N f y)).card = 20 := by
    rw [hsdiff, Finset.card_biUnion]
    · have h2 : ∀ i ∈ Finset.univ.erase i₀, (C f i y ∩ N f x).card = 2 := by
        intro i hi
        have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hc := card_C_inter_N f hbij (huniq i hii₀)
        have hflt : (Finset.univ.filter (fun j : Fin 11 => j ≠ i ∧ f j x ≠ f j y)) =
            (Finset.univ.erase i₀).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨hji, hfj⟩
            refine ⟨hji, ?_⟩
            intro h
            rw [h] at hfj
            exact hfj hi₀
          · rintro ⟨hji, hji₀⟩
            exact ⟨hji, huniq j hji₀⟩
        rw [hflt, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ i₀)] at hc
        have h11 : (Finset.univ : Finset (Fin 11)).card = 11 := by decide
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      have h11 : (Finset.univ : Finset (Fin 11)).card = 11 := by decide
      simp [h11]
    · intro i _ j _ hij
      exact (disjoint_C f hbij hij y).mono Finset.inter_subset_left Finset.inter_subset_left
  have htot := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff_card, card_N f hbij x] at htot
  omega

private lemma local_decomp {x u : Pt} (hxu : adj f x u) :
    let C1 := insert u (N f x ∩ N f u)
    let C2 := N f x \ C1
    C1.card = 11 ∧ C2.card = 11 ∧
    IsClique f C1 ∧ IsClique f C2 ∧
    (∀ a ∈ C1, ∀ b ∈ C2, ¬ adj f a b) := by
  intro C1 C2
  have huN : u ∈ N f x := (mem_N f).mpr hxu
  have huNotA : u ∉ N f x ∩ N f u := by
    simp [mem_N, adj_irrefl]
  have hC1_sub : C1 ⊆ N f x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hza
    · exact huN
    · exact (Finset.mem_inter.mp hza).1
  have hC1_card : C1.card = 11 := by
    rw [Finset.card_insert_of_notMem huNotA, card_inter_adj f hbij hxu]
  have hC2_card : C2.card = 11 := by
    have hsd := Finset.card_sdiff_add_card_eq_card hC1_sub
    change C2.card + C1.card = (N f x).card at hsd
    rw [hC1_card, card_N f hbij x] at hsd
    omega
  have hb_deg_C2 : ∀ b ∈ C2, 9 ≤ (N f b ∩ C2).card := by
    intro b hb
    have hbNx : b ∈ N f x := (Finset.mem_sdiff.mp hb).1
    have hbNotC1 : b ∉ C1 := (Finset.mem_sdiff.mp hb).2
    have hbu : b ≠ u := fun h => hbNotC1 (Finset.mem_insert.mpr (Or.inl h))
    have hbnadj : ¬ adj f u b := fun hab =>
      hbNotC1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hbNx, (mem_N f).mpr hab⟩)))
    have hx_mem : x ∈ N f b ∩ N f u :=
      Finset.mem_inter.mpr ⟨(mem_N f).mpr (adj_symm f ((mem_N f).mp hbNx)),
        (mem_N f).mpr (adj_symm f hxu)⟩
    have hsubA : N f b ∩ (N f x ∩ N f u) ⊆ (N f b ∩ N f u).erase x := by
      intro z hz
      simp only [Finset.mem_inter, mem_N] at hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr ⟨(mem_N f).mpr hz.1, (mem_N f).mpr hz.2.2⟩⟩
      intro hzx
      rw [hzx] at hz
      exact adj_irrefl f x hz.2.1
    have hA_le : (N f b ∩ (N f x ∩ N f u)).card ≤ 1 := by
      have h1 := Finset.card_le_card hsubA
      rw [Finset.card_erase_of_mem hx_mem, card_inter_nonadj f hbij hbu (fun h => hbnadj (adj_symm f h))] at h1
      exact h1
    have hpart : N f b ∩ N f x ⊆ (N f b ∩ C2) ∪ (N f b ∩ (N f x ∩ N f u)) := by
      intro z hz
      rw [Finset.mem_inter] at hz
      by_cases hzC1 : z ∈ C1
      · rcases Finset.mem_insert.mp hzC1 with rfl | hza
        · exact absurd (adj_symm f ((mem_N f).mp hz.1)) hbnadj
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hz.1, hza⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hz.1, Finset.mem_sdiff.mpr ⟨hz.2, hzC1⟩⟩))
    have hle := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
    have hbx : (N f b ∩ N f x).card = 10 := by
      rw [Finset.inter_comm]
      exact card_inter_adj f hbij ((mem_N f).mp hbNx)
    omega
  have hC2_clique : IsClique f C2 := by
    intro b₁ b₂ hb₁ hb₂ hne
    by_contra hnadj
    let T := (C2.erase b₁).erase b₂
    have hb₂_er : b₂ ∈ C2.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, hb₂⟩
    have hT_card : T.card = 9 := by
      rw [Finset.card_erase_of_mem hb₂_er, Finset.card_erase_of_mem hb₁, hC2_card]
    have h1_sub : N f b₁ ∩ C2 ⊆ T := by
      intro z hz
      rw [Finset.mem_inter, mem_N] at hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hz.2⟩⟩
      · intro h
        rw [h] at hz
        exact hnadj hz.1
      · exact hz.1.1.symm
    have h2_sub : N f b₂ ∩ C2 ⊆ T := by
      intro z hz
      rw [Finset.mem_inter, mem_N] at hz
      refine Finset.mem_erase.mpr ⟨hz.1.1.symm, Finset.mem_erase.mpr ⟨?_, hz.2⟩⟩
      intro h
      rw [h] at hz
      exact hnadj (adj_symm f hz.1)
    have h1_eq : N f b₁ ∩ C2 = T :=
      Finset.eq_of_subset_of_card_le h1_sub (by rw [hT_card]; exact hb_deg_C2 b₁ hb₁)
    have h2_eq : N f b₂ ∩ C2 = T :=
      Finset.eq_of_subset_of_card_le h2_sub (by rw [hT_card]; exact hb_deg_C2 b₂ hb₂)
    have hT_inter : T ⊆ N f b₁ ∩ N f b₂ := by
      intro z hz
      have hz1 : z ∈ N f b₁ ∩ C2 := h1_eq.symm ▸ hz
      have hz2 : z ∈ N f b₂ ∩ C2 := h2_eq.symm ▸ hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (Finset.mem_inter.mp hz2).1⟩
    have hle := Finset.card_le_card hT_inter
    rw [hT_card, card_inter_nonadj f hbij hne hnadj] at hle
    omega
  have hno_cross : ∀ a ∈ C1, ∀ b ∈ C2, ¬ adj f a b := by
    intro a ha b hb hab
    have hbNx : b ∈ N f x := (Finset.mem_sdiff.mp hb).1
    have hsub : C2.erase b ⊆ N f b ∩ N f x := by
      intro z hz
      rw [Finset.mem_erase] at hz
      exact Finset.mem_inter.mpr ⟨(mem_N f).mpr (hC2_clique hb hz.2 hz.1.symm),
        (Finset.mem_sdiff.mp hz.2).1⟩
    have hbx : (N f b ∩ N f x).card = 10 := by
      rw [Finset.inter_comm]
      exact card_inter_adj f hbij ((mem_N f).mp hbNx)
    have heq : C2.erase b = N f b ∩ N f x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hb, hC2_card, hbx])
    have ha_in : a ∈ N f b ∩ N f x :=
      Finset.mem_inter.mpr ⟨(mem_N f).mpr (adj_symm f hab), hC1_sub ha⟩
    rw [← heq] at ha_in
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha_in).2).2 ha
  have hC1_clique : IsClique f C1 := by
    intro a₁ a₂ ha₁ ha₂ hne
    have hsub : N f a₁ ∩ N f x ⊆ C1.erase a₁ := by
      intro z hz
      rw [Finset.mem_inter, mem_N] at hz
      refine Finset.mem_erase.mpr ⟨hz.1.1.symm, ?_⟩
      by_contra hzNotC1
      exact hno_cross a₁ ha₁ z (Finset.mem_sdiff.mpr ⟨hz.2, hzNotC1⟩) hz.1
    have ha₁x : (N f a₁ ∩ N f x).card = 10 := by
      rw [Finset.inter_comm]
      exact card_inter_adj f hbij ((mem_N f).mp (hC1_sub ha₁))
    have heq : N f a₁ ∩ N f x = C1.erase a₁ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem ha₁, hC1_card, ha₁x])
    have ha₂_in : a₂ ∈ N f a₁ ∩ N f x := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩
    exact (mem_N f).mp (Finset.mem_inter.mp ha₂_in).1
  exact ⟨hC1_card, hC2_card, hC1_clique, hC2_clique, hno_cross⟩

private lemma K_props {x y : Pt} (hxy : adj f x y) :
    (K f x y).card = 12 ∧ IsClique f (K f x y) ∧
    (Kother f x y).card = 12 ∧ IsClique f (Kother f x y) ∧
    K f x y ∩ Kother f x y = {x} ∧
    (∀ a ∈ (K f x y).erase x, ∀ b ∈ (Kother f x y).erase x, ¬ adj f a b) := by
  have hd := local_decomp f hbij hxy
  set C1 := insert y (N f x ∩ N f y) with hC1
  set C2 := N f x \ C1 with hC2
  have hxNotC1 : x ∉ C1 := by
    intro hx
    rcases Finset.mem_insert.mp hx with rfl | hxa
    · exact adj_irrefl f x hxy
    · exact adj_irrefl f x ((mem_N f).mp (Finset.mem_inter.mp hxa).1)
  have hxNotC2 : x ∉ C2 := fun hx =>
    adj_irrefl f x ((mem_N f).mp (Finset.mem_sdiff.mp hx).1)
  have hK_card : (K f x y).card = 12 := by
    show (insert x C1).card = 12
    rw [Finset.card_insert_of_notMem hxNotC1, hd.1]
  have hKo_card : (Kother f x y).card = 12 := by
    show (insert x C2).card = 12
    rw [Finset.card_insert_of_notMem hxNotC2, hd.2.1]
  have hK_cl : IsClique f (K f x y) := by
    intro a b ha hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · rcases Finset.mem_insert.mp hb' with rfl | hb''
      · exact hxy
      · exact (mem_N f).mp (Finset.mem_inter.mp hb'').1
    · rcases Finset.mem_insert.mp ha' with rfl | ha''
      · exact adj_symm f hxy
      · exact adj_symm f ((mem_N f).mp (Finset.mem_inter.mp ha'').1)
    · exact hd.2.2.1 ha' hb' hab
  have hKo_cl : IsClique f (Kother f x y) := by
    intro a b ha hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact (mem_N f).mp (Finset.mem_sdiff.mp hb').1
    · exact adj_symm f ((mem_N f).mp (Finset.mem_sdiff.mp ha').1)
    · exact hd.2.2.2.1 ha' hb' hab
  have hinter : K f x y ∩ Kother f x y = {x} := by
    ext z
    simp only [K, Kother, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2 | ⟨_, h2⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hno : ∀ a ∈ (K f x y).erase x, ∀ b ∈ (Kother f x y).erase x, ¬ adj f a b := by
    intro a ha b hb
    have ha1 : a ∈ C1 := by
      rw [Finset.mem_erase] at ha
      rcases Finset.mem_insert.mp ha.2 with rfl | h'
      · exact absurd rfl ha.1
      · exact h'
    have hb2 : b ∈ C2 := by
      rw [Finset.mem_erase] at hb
      rcases Finset.mem_insert.mp hb.2 with rfl | h'
      · exact absurd rfl hb.1
      · exact h'
    exact hd.2.2.2.2 a ha1 b hb2
  exact ⟨hK_card, hK_cl, hKo_card, hKo_cl, hinter, hno⟩

private lemma clique12_eq_K {S : Finset Pt} (hS_card : S.card = 12) (hS_cl : IsClique f S)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : S = K f a b := by
  have hadj : adj f a b := hS_cl ha hb hab
  have hsub : S ⊆ K f a b := by
    intro z hz
    by_cases hza : z = a
    · subst hza; exact Finset.mem_insert_self _ _
    · by_cases hzb : z = b
      · subst hzb; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_inter.mpr ⟨(mem_N f).mpr (hS_cl ha hz (Ne.symm hza)),
            (mem_N f).mpr (hS_cl hb hz (Ne.symm hzb))⟩))))
  exact Finset.eq_of_subset_of_card_le hsub (by rw [(K_props f hbij hadj).1, hS_card])

private lemma three_cliques_through_point {z : Pt} {S₁ S₂ S₃ : Finset Pt}
    (h1c : S₁.card = 12) (h1 : IsClique f S₁) (hz1 : z ∈ S₁)
    (h2c : S₂.card = 12) (h2 : IsClique f S₂) (hz2 : z ∈ S₂)
    (h3c : S₃.card = 12) (h3 : IsClique f S₃) (hz3 : z ∈ S₃)
    (h12 : S₁ ≠ S₂) : S₃ = S₁ ∨ S₃ = S₂ := by
  have hex1 : (S₁.erase z).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hz1, h1c]; decide
  obtain ⟨u, hu⟩ := hex1
  rw [Finset.mem_erase] at hu
  have hzu : adj f z u := h1 hz1 hu.2 hu.1.symm
  have hS1_eq : S₁ = K f z u := clique12_eq_K f hbij h1c h1 hz1 hu.2 hu.1.symm
  have hex2 : (S₂.erase z).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hz2, h2c]; decide
  obtain ⟨v, hv⟩ := hex2
  rw [Finset.mem_erase] at hv
  have hzv : adj f z v := h2 hz2 hv.2 hv.1.symm
  have hv_not1 : v ∉ S₁ := by
    intro hv1
    exact h12 ((clique12_eq_K f hbij h1c h1 hz1 hv1 hv.1.symm).trans
      (clique12_eq_K f hbij h2c h2 hz2 hv.2 hv.1.symm).symm)
  have hKp := K_props f hbij hzu
  have hv_in_Ko : v ∈ Kother f z u := by
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨(mem_N f).mpr hzv, ?_⟩))
    intro hvC1
    exact hv_not1 (hS1_eq ▸ Finset.mem_insert.mpr (Or.inr hvC1))
  have hS2_eq : S₂ = Kother f z u :=
    (clique12_eq_K f hbij h2c h2 hz2 hv.2 hv.1.symm).trans
      (clique12_eq_K f hbij hKp.2.2.1 hKp.2.2.2.1 (Finset.mem_insert_self _ _) hv_in_Ko hv.1.symm).symm
  have hex3 : (S₃.erase z).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hz3, h3c]; decide
  obtain ⟨w, hw⟩ := hex3
  rw [Finset.mem_erase] at hw
  have hzw : adj f z w := h3 hz3 hw.2 hw.1.symm
  by_cases hwC1 : w ∈ insert u (N f z ∩ N f u)
  · left
    have hw1 : w ∈ S₁ := hS1_eq ▸ Finset.mem_insert.mpr (Or.inr hwC1)
    exact (clique12_eq_K f hbij h3c h3 hz3 hw.2 hw.1.symm).trans
      (clique12_eq_K f hbij h1c h1 hz1 hw1 hw.1.symm).symm
  · right
    have hw2 : w ∈ S₂ := hS2_eq ▸ Finset.mem_insert.mpr
      (Or.inr (Finset.mem_sdiff.mpr ⟨(mem_N f).mpr hzw, hwC1⟩))
    exact (clique12_eq_K f hbij h3c h3 hz3 hw.2 hw.1.symm).trans
      (clique12_eq_K f hbij h2c h2 hz2 hw2 hw.1.symm).symm

private lemma exists_grid_equiv :
    ∃ Φ : Pt ≃ Fin 12 × Fin 12,
      ∀ x y : Pt, x ≠ y → ((Φ x).1 = (Φ y).1 ∨ (Φ x).2 = (Φ y).2) → adj f x y := by
  let x₀ : Pt := (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hN0_ne : (N f x₀).Nonempty := by
    rw [← Finset.card_pos, card_N f hbij x₀]; decide
  obtain ⟨y₀, hy₀⟩ := hN0_ne
  have hx₀y₀ : adj f x₀ y₀ := (mem_N f).mp hy₀
  let R₀ : Finset Pt := K f x₀ y₀
  let D₀ : Finset Pt := Kother f x₀ y₀
  have hKp0 := K_props f hbij hx₀y₀
  have hx₀R : x₀ ∈ R₀ := Finset.mem_insert_self _ _
  have hx₀D : x₀ ∈ D₀ := Finset.mem_insert_self _ _
  have hR_card : R₀.card = 12 := hKp0.1
  have hR_cl : IsClique f R₀ := hKp0.2.1
  have hD_card : D₀.card = 12 := hKp0.2.2.1
  have hD_cl : IsClique f D₀ := hKp0.2.2.2.1
  have hRD_inter : R₀ ∩ D₀ = {x₀} := hKp0.2.2.2.2.1
  have hRD_no : ∀ r ∈ R₀.erase x₀, ∀ d ∈ D₀.erase x₀, ¬ adj f r d := hKp0.2.2.2.2.2
  have hRD_ne : R₀ ≠ D₀ := by
    intro h
    have hy₀_in : y₀ ∈ R₀ ∩ D₀ := Finset.mem_inter.mpr
      ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)),
       h ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))⟩
    rw [hRD_inter, Finset.mem_singleton] at hy₀_in
    exact hx₀y₀.1 hy₀_in.symm
  let Q : Pt → Finset Pt := fun r =>
    if r = x₀ then D₀ else Kother f r x₀
  let P : Pt → Finset Pt := fun d =>
    if d = x₀ then R₀ else Kother f d x₀
  have hQ_props : ∀ r ∈ R₀, (Q r).card = 12 ∧ IsClique f (Q r) ∧ r ∈ Q r ∧ Q r ≠ R₀ := by
    intro r hr
    by_cases hrx : r = x₀
    · subst hrx
      exact ⟨hD_card, hD_cl, hx₀D, by simp [Q, hRD_ne.symm]⟩
    · have hrx_adj : adj f r x₀ := hR_cl hr hx₀R hrx
      have hKpr := K_props f hbij hrx_adj
      have hx₀_not : x₀ ∉ Kother f r x₀ := by
        intro hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact hrx h.symm
        · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      refine ⟨by simp [Q, hrx, hKpr.2.2.1], by simp [Q, hrx, hKpr.2.2.2.1],
        by simp [Q, hrx, Kother], ?_⟩
      intro heq
      simp only [Q, hrx, ↓reduceIte] at heq
      exact hx₀_not (heq ▸ hx₀R)
  have hP_props : ∀ d ∈ D₀, (P d).card = 12 ∧ IsClique f (P d) ∧ d ∈ P d ∧ P d ≠ D₀ := by
    intro d hd
    by_cases hdx : d = x₀
    · subst hdx
      exact ⟨hR_card, hR_cl, hx₀R, by simp [P, hRD_ne]⟩
    · have hdx_adj : adj f d x₀ := hD_cl hd hx₀D hdx
      have hKpd := K_props f hbij hdx_adj
      have hx₀_not : x₀ ∉ Kother f d x₀ := by
        intro hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact hdx h.symm
        · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      refine ⟨by simp [P, hdx, hKpd.2.2.1], by simp [P, hdx, hKpd.2.2.2.1],
        by simp [P, hdx, Kother], ?_⟩
      intro heq
      simp only [P, hdx, ↓reduceIte] at heq
      exact hx₀_not (heq ▸ hx₀D)
  have hQ_ne_P : ∀ r ∈ R₀, ∀ d ∈ D₀, Q r ≠ P d := by
    intro r hr d hd heq
    by_cases hrx : r = x₀
    · subst hrx
      have hPD : P d = D₀ := heq.symm.trans (by simp [Q])
      exact (hP_props d hd).2.2.2 hPD
    · by_cases hdx : d = x₀
      · subst hdx
        have hQR : Q r = R₀ := heq.trans (by simp [P])
        exact (hQ_props r hr).2.2.2 hQR
      · have hr_in : r ∈ Q r := (hQ_props r hr).2.2.1
        have hd_in : d ∈ Q r := heq ▸ (hP_props d hd).2.2.1
        have hrd_ne : r ≠ d := by
          intro h
          have : r ∈ R₀ ∩ D₀ := Finset.mem_inter.mpr ⟨hr, h ▸ hd⟩
          rw [hRD_inter, Finset.mem_singleton] at this
          exact hrx this
        have hadj : adj f r d := (hQ_props r hr).2.1 hr_in hd_in hrd_ne
        exact hRD_no r (Finset.mem_erase.mpr ⟨hrx, hr⟩) d (Finset.mem_erase.mpr ⟨hdx, hd⟩) hadj
  have hQ_inj : ∀ r₁ ∈ R₀, ∀ r₂ ∈ R₀, Q r₁ = Q r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have h1 := (hQ_props r₁ hr₁)
    have hr₂_in : r₂ ∈ Q r₁ := heq ▸ (hQ_props r₂ hr₂).2.2.1
    have hQR : Q r₁ = R₀ :=
      (clique12_eq_K f hbij h1.1 h1.2.1 h1.2.2.1 hr₂_in hne).trans
        (clique12_eq_K f hbij hR_card hR_cl hr₁ hr₂ hne).symm
    exact h1.2.2.2 hQR
  have hP_inj : ∀ d₁ ∈ D₀, ∀ d₂ ∈ D₀, P d₁ = P d₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    have h1 := (hP_props d₁ hd₁)
    have hd₂_in : d₂ ∈ P d₁ := heq ▸ (hP_props d₂ hd₂).2.2.1
    have hPD : P d₁ = D₀ :=
      (clique12_eq_K f hbij h1.1 h1.2.1 h1.2.2.1 hd₂_in hne).trans
        (clique12_eq_K f hbij hD_card hD_cl hd₁ hd₂ hne).symm
    exact h1.2.2.2 hPD
  have hex_common : ∀ r ∈ R₀, ∀ d ∈ D₀, r ≠ x₀ → d ≠ x₀ →
      ((N f r ∩ N f d).erase x₀).Nonempty := by
    intro r hr d hd hrx hdx
    have hrd_ne : r ≠ d := by
      intro h
      have : r ∈ R₀ ∩ D₀ := Finset.mem_inter.mpr ⟨hr, h ▸ hd⟩
      rw [hRD_inter, Finset.mem_singleton] at this
      exact hrx this
    have hnadj : ¬ adj f r d :=
      hRD_no r (Finset.mem_erase.mpr ⟨hrx, hr⟩) d (Finset.mem_erase.mpr ⟨hdx, hd⟩)
    have hx_in : x₀ ∈ N f r ∩ N f d :=
      Finset.mem_inter.mpr ⟨(mem_N f).mpr (hR_cl hr hx₀R hrx),
        (mem_N f).mpr (hD_cl hd hx₀D hdx)⟩
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx_in,
      card_inter_nonadj f hbij hrd_ne hnadj]
    decide
  let ψ : {r // r ∈ R₀} × {d // d ∈ D₀} → Pt := fun ⟨⟨r, hr⟩, ⟨d, hd⟩⟩ =>
    if hrx : r = x₀ then d
    else if hdx : d = x₀ then r
    else Classical.choose (hex_common r hr d hd hrx hdx)
  have hψ_mem_Q : ∀ (r : {r // r ∈ R₀}) (d : {d // d ∈ D₀}), ψ (r, d) ∈ Q r.1 := by
    rintro ⟨r, hr⟩ ⟨d, hd⟩
    dsimp [ψ]
    split_ifs with hrx hdx
    · subst hrx; simpa [Q] using hd
    · exact (hQ_props r hr).2.2.1
    · set z := Classical.choose (hex_common r hr d hd hrx hdx)
      have hz : z ∈ (N f r ∩ N f d).erase x₀ :=
        Classical.choose_spec (hex_common r hr d hd hrx hdx)
      rw [Finset.mem_erase, Finset.mem_inter, mem_N, mem_N] at hz
      have hKr : K f r x₀ = R₀ :=
        (clique12_eq_K f hbij hR_card hR_cl hr hx₀R hrx).symm
      have hz_not_R : z ∉ R₀ := by
        intro hzR
        exact hRD_no z (Finset.mem_erase.mpr ⟨hz.1, hzR⟩) d
          (Finset.mem_erase.mpr ⟨hdx, hd⟩) (adj_symm f hz.2.2)
      simp only [Q, hrx, ↓reduceIte, Kother]
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨(mem_N f).mpr hz.2.1, ?_⟩))
      intro hzC1
      exact hz_not_R (hKr ▸ Finset.mem_insert.mpr (Or.inr hzC1))
  have hψ_mem_P : ∀ (r : {r // r ∈ R₀}) (d : {d // d ∈ D₀}), ψ (r, d) ∈ P d.1 := by
    rintro ⟨r, hr⟩ ⟨d, hd⟩
    dsimp [ψ]
    split_ifs with hrx hdx
    · exact (hP_props d hd).2.2.1
    · subst hdx; simpa [P] using hr
    · set z := Classical.choose (hex_common r hr d hd hrx hdx)
      have hz : z ∈ (N f r ∩ N f d).erase x₀ :=
        Classical.choose_spec (hex_common r hr d hd hrx hdx)
      rw [Finset.mem_erase, Finset.mem_inter, mem_N, mem_N] at hz
      have hKd : K f d x₀ = D₀ :=
        (clique12_eq_K f hbij hD_card hD_cl hd hx₀D hdx).symm
      have hz_not_D : z ∉ D₀ := by
        intro hzD
        exact hRD_no r (Finset.mem_erase.mpr ⟨hrx, hr⟩) z
          (Finset.mem_erase.mpr ⟨hz.1, hzD⟩) hz.2.1
      simp only [P, hdx, ↓reduceIte, Kother]
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨(mem_N f).mpr hz.2.2, ?_⟩))
      intro hzC1
      exact hz_not_D (hKd ▸ Finset.mem_insert.mpr (Or.inr hzC1))
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨d₁, hd₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨d₂, hd₂⟩⟩ heq
    set z := ψ (⟨r₁, hr₁⟩, ⟨d₁, hd₁⟩) with hz_def
    have hzQ1 : z ∈ Q r₁ := hψ_mem_Q ⟨r₁, hr₁⟩ ⟨d₁, hd₁⟩
    have hzP1 : z ∈ P d₁ := hψ_mem_P ⟨r₁, hr₁⟩ ⟨d₁, hd₁⟩
    have hzQ2 : z ∈ Q r₂ := heq ▸ hψ_mem_Q ⟨r₂, hr₂⟩ ⟨d₂, hd₂⟩
    have hzP2 : z ∈ P d₂ := heq ▸ hψ_mem_P ⟨r₂, hr₂⟩ ⟨d₂, hd₂⟩
    have hQr1 := hQ_props r₁ hr₁
    have hQr2 := hQ_props r₂ hr₂
    have hPd1 := hP_props d₁ hd₁
    have hPd2 := hP_props d₂ hd₂
    have hQeq : Q r₂ = Q r₁ := by
      rcases three_cliques_through_point f hbij hQr1.1 hQr1.2.1 hzQ1
          hPd1.1 hPd1.2.1 hzP1 hQr2.1 hQr2.2.1 hzQ2 (hQ_ne_P r₁ hr₁ d₁ hd₁) with h | h
      · exact h
      · exact absurd h (hQ_ne_P r₂ hr₂ d₁ hd₁)
    have hPeq : P d₂ = P d₁ := by
      rcases three_cliques_through_point f hbij hQr1.1 hQr1.2.1 hzQ1
          hPd1.1 hPd1.2.1 hzP1 hPd2.1 hPd2.2.1 hzP2 (hQ_ne_P r₁ hr₁ d₁ hd₁) with h | h
      · exact absurd h.symm (hQ_ne_P r₁ hr₁ d₂ hd₂)
      · exact h
    have hr_eq : r₁ = r₂ := hQ_inj r₁ hr₁ r₂ hr₂ hQeq.symm
    have hd_eq : d₁ = d₂ := hP_inj d₁ hd₁ d₂ hd₂ hPeq.symm
    exact Prod.ext (Subtype.ext hr_eq) (Subtype.ext hd_eq)
  have eR : Fin 12 ≃ {r // r ∈ R₀} :=
    Fintype.equivOfCardEq (by simp [hR_card])
  have eD : Fin 12 ≃ {d // d ∈ D₀} :=
    Fintype.equivOfCardEq (by simp [hD_card])
  let Ψ : Fin 12 × Fin 12 → Pt := fun ij => ψ (eR ij.1, eD ij.2)
  have hΨ_inj : Function.Injective Ψ :=
    hψ_inj.comp (Equiv.prodCongr eR eD).injective
  have hΨ_bij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, rfl⟩
  let Φ : Pt ≃ Fin 12 × Fin 12 := (Equiv.ofBijective Ψ hΨ_bij).symm
  refine ⟨Φ, ?_⟩
  intro x y hxy hsame
  have hx : Ψ (Φ x) = x := (Equiv.ofBijective Ψ hΨ_bij).apply_symm_apply x
  have hy : Ψ (Φ y) = y := (Equiv.ofBijective Ψ hΨ_bij).apply_symm_apply y
  rcases hsame with h1 | h2
  · have hQ := hQ_props (eR (Φ x).1).1 (eR (Φ x).1).2
    have hxQ : x ∈ Q (eR (Φ x).1).1 := by
      have h := hψ_mem_Q (eR (Φ x).1) (eD (Φ x).2)
      change Ψ (Φ x) ∈ Q (eR (Φ x).1).1 at h
      rwa [hx] at h
    have hyQ : y ∈ Q (eR (Φ x).1).1 := by
      have h := hψ_mem_Q (eR (Φ y).1) (eD (Φ y).2)
      change Ψ (Φ y) ∈ Q (eR (Φ y).1).1 at h
      rw [hy, ← h1] at h
      exact h
    exact hQ.2.1 hxQ hyQ hxy
  · have hP := hP_props (eD (Φ x).2).1 (eD (Φ x).2).2
    have hxP : x ∈ P (eD (Φ x).2).1 := by
      have h := hψ_mem_P (eR (Φ x).1) (eD (Φ x).2)
      change Ψ (Φ x) ∈ P (eD (Φ x).2).1 at h
      rwa [hx] at h
    have hyP : y ∈ P (eD (Φ x).2).1 := by
      have h := hψ_mem_P (eR (Φ y).1) (eD (Φ y).2)
      change Ψ (Φ y) ∈ P (eD (Φ y).2).1 at h
      rw [hy, ← h2] at h
      exact h
    exact hP.2.1 hxP hyP hxy

end SRG

private lemma orthogonal_symm {n : ℕ} {L M : LatinSquare n}
    (h : LatinSquare.Orthogonal L M) : LatinSquare.Orthogonal M L := by
  intro p q hpq
  exact h (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))

end OMA.P_LatinSquare_molsOrder12_R1_H3

theorem OMA.solution : OMA.R_LatinSquare_molsOrder12_R1.H3 := by
  intro L9 hL9
  open OMA.P_LatinSquare_molsOrder12_R1_H3 in
  have hbij := fun ⦃i j : Fin 11⦄ (hij : i ≠ j) => cls_pair_bij L9 hL9 hij
  obtain ⟨Φ, hΦ⟩ := exists_grid_equiv (cls L9) hbij
  let L10 : LatinSquare 12 := {
    mat := Matrix.of fun r c => (Φ (r, c)).1
    row_injective := fun r c₁ c₂ heq => by
      by_contra hne
      have hadj := hΦ (r, c₁) (r, c₂) (fun h => hne (congrArg Prod.snd h)) (Or.inl heq)
      have h0 := hadj.2 ⟨0, by decide⟩
      rw [cls_zero, cls_zero] at h0
      exact h0 rfl
    col_injective := fun c r₁ r₂ heq => by
      by_contra hne
      have hadj := hΦ (r₁, c) (r₂, c) (fun h => hne (congrArg Prod.fst h)) (Or.inl heq)
      have h1 := hadj.2 ⟨1, by decide⟩
      rw [cls_one, cls_one] at h1
      exact h1 rfl
  }
  let L11 : LatinSquare 12 := {
    mat := Matrix.of fun r c => (Φ (r, c)).2
    row_injective := fun r c₁ c₂ heq => by
      by_contra hne
      have hadj := hΦ (r, c₁) (r, c₂) (fun h => hne (congrArg Prod.snd h)) (Or.inr heq)
      have h0 := hadj.2 ⟨0, by decide⟩
      rw [cls_zero, cls_zero] at h0
      exact h0 rfl
    col_injective := fun c r₁ r₂ heq => by
      by_contra hne
      have hadj := hΦ (r₁, c) (r₂, c) (fun h => hne (congrArg Prod.fst h)) (Or.inr heq)
      have h1 := hadj.2 ⟨1, by decide⟩
      rw [cls_one, cls_one] at h1
      exact h1 rfl
  }
  have h10_orth : ∀ a : Fin 9, LatinSquare.Orthogonal (L9 a) L10 := by
    intro a p q hpq
    by_contra hne
    have ha : (L9 a).mat p.1 p.2 = (L9 a).mat q.1 q.2 := congrArg Prod.fst hpq
    have h10 : (Φ p).1 = (Φ q).1 := by
      simpa [L10] using congrArg Prod.snd hpq
    have hadj := hΦ p q hne (Or.inl h10)
    have hca := hadj.2 ⟨a.val + 2, by omega⟩
    rw [cls_succ2, cls_succ2] at hca
    exact hca ha
  have h11_orth : ∀ a : Fin 9, LatinSquare.Orthogonal (L9 a) L11 := by
    intro a p q hpq
    by_contra hne
    have ha : (L9 a).mat p.1 p.2 = (L9 a).mat q.1 q.2 := congrArg Prod.fst hpq
    have h11 : (Φ p).2 = (Φ q).2 := by
      simpa [L11] using congrArg Prod.snd hpq
    have hadj := hΦ p q hne (Or.inr h11)
    have hca := hadj.2 ⟨a.val + 2, by omega⟩
    rw [cls_succ2, cls_succ2] at hca
    exact hca ha
  have h1011 : LatinSquare.Orthogonal L10 L11 := by
    intro p q hpq
    have h1 : (Φ p).1 = (Φ q).1 := by simpa [L10] using congrArg Prod.fst hpq
    have h2 : (Φ p).2 = (Φ q).2 := by simpa [L11] using congrArg Prod.snd hpq
    exact Φ.injective (Prod.ext h1 h2)
  let fam : Fin 11 → LatinSquare 12 := fun i =>
    if h9 : i.val < 9 then L9 ⟨i.val, h9⟩
    else if i.val = 9 then L10
    else L11
  refine ⟨fam, ?_⟩
  intro i j hij
  dsimp only [fam]
  by_cases hi9 : i.val < 9 <;> by_cases hj9 : j.val < 9
  · simp only [hi9, hj9, ↓reduceDIte]
    exact hL9 (fun h => hij (Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) h)))
  · simp only [hi9, hj9, ↓reduceDIte]
    by_cases hj : j.val = 9
    · simp only [hj, ↓reduceIte]; exact h10_orth ⟨i.val, hi9⟩
    · simp only [hj, ↓reduceIte]; exact h11_orth ⟨i.val, hi9⟩
  · simp only [hi9, hj9, ↓reduceDIte]
    by_cases hi : i.val = 9
    · simp only [hi, ↓reduceIte]; exact orthogonal_symm (h10_orth ⟨j.val, hj9⟩)
    · simp only [hi, ↓reduceIte]; exact orthogonal_symm (h11_orth ⟨j.val, hj9⟩)
  · simp only [hi9, hj9, ↓reduceDIte]
    by_cases hi : i.val = 9 <;> by_cases hj : j.val = 9
    · exact absurd (Fin.ext (by omega)) hij
    · simp only [hi, hj, ↓reduceIte]; exact h1011
    · simp only [hi, hj, ↓reduceIte]; exact orthogonal_symm h1011
    · exact absurd (Fin.ext (by omega)) hij
