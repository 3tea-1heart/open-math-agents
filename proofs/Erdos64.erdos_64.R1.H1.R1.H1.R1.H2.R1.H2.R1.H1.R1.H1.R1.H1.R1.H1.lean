import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X), Fintype.card X ≤ 10 → (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →     Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →     ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →     (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →     (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →       Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →     ∀ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),       N.Normal → IsMulCommutative N → N ≠ ⊥ → Even (Nat.card N) →       4 ≤ N.index → N.index ≠ 11 →       (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ∈ N ∧ t ≠ 1 ∧ t ^ 2 = 1) →       (∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm X)),         g ∈ N → (g : Equiv.Perm X) ≠ p ∧ (g : Equiv.Perm X) ≠ q ∧ (g : Equiv.Perm X) ≠ p⁻¹ * q) →       ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>         u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4409203e7c1fbded27f467cda943cb8c8a5bafac/proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou (smallMatchingCycles and its auxiliary lemmas)
namespace Erdos64.SmallMatching
open SimpleGraph
variable {X : Type*}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b851ce096a904f6508d2352aac9416fde525d448/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean
-- Credit: @bmander (collision4 and collision8)
private theorem collision4 {G : SimpleGraph (Bool × X)} (no : ¬ cycleGraph 4 ⊑ G)
    (x0 x1 x2 x3 : X)
    (e0 : G.Adj (false,x0) (true,x1))
    (e1 : G.Adj (false,x2) (true,x1))
    (e2 : G.Adj (false,x2) (true,x3))
    (e3 : G.Adj (false,x0) (true,x3))
    : x0=x2 ∨ x1=x3 := by
  classical
  by_contra! h
  apply no
  let l : List (Bool × X) := [(false,x0),(true,x1),(false,x2),(true,x3)]
  let f : Fin 4 → Bool × X := l.get
  have nd : l.Nodup := by
    obtain ⟨d0_2,d1_3⟩ := h
    simp [l, *]
  have step (i : Fin 4) : G.Adj (f i) (f (i+1)) := by
    fin_cases i
    · exact e0
    · exact e1.symm
    · exact e2
    · exact e3.symm
  refine ⟨⟨⟨f,?_⟩,List.nodup_iff_injective_get.mp nd⟩⟩
  intro i j adj
  rcases cycleGraph_adj.mp adj with h|h
  · exact (sub_eq_iff_eq_add'.mp h) ▸ (step j).symm
  · exact (sub_eq_iff_eq_add'.mp h) ▸ step i

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem collision8 {G : SimpleGraph (Bool × X)} (no : ¬ cycleGraph 8 ⊑ G)
    (x0 x1 x2 x3 x4 x5 x6 x7 : X)
    (e0 : G.Adj (false,x0) (true,x1))
    (e1 : G.Adj (false,x2) (true,x1))
    (e2 : G.Adj (false,x2) (true,x3))
    (e3 : G.Adj (false,x4) (true,x3))
    (e4 : G.Adj (false,x4) (true,x5))
    (e5 : G.Adj (false,x6) (true,x5))
    (e6 : G.Adj (false,x6) (true,x7))
    (e7 : G.Adj (false,x0) (true,x7))
    : x0=x2 ∨ x0=x4 ∨ x0=x6 ∨ x1=x3 ∨ x1=x5 ∨ x1=x7 ∨ x2=x4 ∨ x2=x6 ∨ x3=x5 ∨ x3=x7 ∨ x4=x6 ∨ x5=x7 := by
  classical
  by_contra! h
  apply no
  let l : List (Bool × X) := [(false,x0),(true,x1),(false,x2),(true,x3),(false,x4),(true,x5),(false,x6),(true,x7)]
  let f : Fin 8 → Bool × X := l.get
  have nd : l.Nodup := by
    obtain ⟨d0_2,d0_4,d0_6,d1_3,d1_5,d1_7,d2_4,d2_6,d3_5,d3_7,d4_6,d5_7⟩ := h
    simp [l, *]
  have step (i : Fin 8) : G.Adj (f i) (f (i+1)) := by
    fin_cases i
    · exact e0
    · exact e1.symm
    · exact e2
    · exact e3.symm
    · exact e4
    · exact e5.symm
    · exact e6
    · exact e7.symm
  refine ⟨⟨⟨f,?_⟩,List.nodup_iff_injective_get.mp nd⟩⟩
  intro i j adj
  rcases cycleGraph_adj.mp adj with h|h
  · exact (sub_eq_iff_eq_add'.mp h) ▸ (step j).symm
  · exact (sub_eq_iff_eq_add'.mp h) ▸ step i


private theorem smallMatchingCycles {X : Type} [Fintype X] [Nonempty X]
    (p q : Equiv.Perm X) (small : Fintype.card X ≤ 10)
    (distinct : ∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
  classical
  let G : SimpleGraph (Bool × X) := SimpleGraph.fromRel fun u v =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)
  change ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G
  by_cases four : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, four⟩
  refine ⟨3, by decide, ?_⟩
  change cycleGraph 8 ⊑ G
  by_contra eight

  -- 各点を通る三直線と、各直線に属する三点を列挙する。
  let L (x : X) : Finset X := {x, p x, q x}
  let P (a : X) : Finset X := {a, p.symm a, q.symm a}
  have adj {x a : X} : a ∈ L x ↔ G.Adj (false, x) (true, a) := by
    simp [G, L]
  have incidence {x a : X} : x ∈ P a ↔ a ∈ L x := by
    have eq_inv (e : Equiv.Perm X) : x = e.symm a ↔ a = e x := by
      constructor
      · intro h
        rw [h, e.apply_symm_apply]
      · intro h
        rw [h, e.symm_apply_apply]
    simp only [P, L, Finset.mem_insert, Finset.mem_singleton, eq_inv]
    exact or_congr eq_comm Iff.rfl
  have cardL (x : X) : (L x).card = 3 := by
    obtain ⟨hpx, hqx, hpq⟩ := distinct x
    simp [L, Finset.card_insert_of_notMem, hpx.symm, hqx.symm, hpq]
  have cardP (a : X) : (P a).card = 3 := by
    have hp : a ≠ p.symm a := by
      intro h
      exact (distinct a).1 ((congrArg p h).trans (p.apply_symm_apply a))
    have hq : a ≠ q.symm a := by
      intro h
      exact (distinct a).2.1 ((congrArg q h).trans (q.apply_symm_apply a))
    have hpq : p.symm a ≠ q.symm a := by
      intro h
      exact (distinct (p.symm a)).2.2
        ((p.apply_symm_apply a).trans ((q.apply_symm_apply a).symm.trans (congrArg q h.symm)))
    simp [P, Finset.card_insert_of_notMem, hp, hq, hpq]
  have uniqueLine {x z a b : X} (hxz : x ≠ z)
      (hxa : a ∈ L x) (hza : a ∈ L z) (hxb : b ∈ L x) (hzb : b ∈ L z) : a = b :=
    (collision4 four x a z b (adj.mp hxa) (adj.mp hza) (adj.mp hzb) (adj.mp hxb)).resolve_left hxz

  -- 四閉路がなければ、別々の直線を経由して同じ点に達することはない。
  let S (x z : X) : Finset X := (L x \ L z).biUnion fun a => (P a).erase x
  have memS {x z y : X} : y ∈ S x z ↔
      ∃ a, a ∈ L x ∧ a ∉ L z ∧ a ∈ L y ∧ y ≠ x := by
    simp only [S, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_erase, incidence]
    constructor
    · rintro ⟨a, ⟨hxa, hza⟩, hyx, hya⟩
      exact ⟨a, hxa, hza, hya, hyx⟩
    · rintro ⟨a, hxa, hza, hya, hyx⟩
      exact ⟨a, ⟨hxa, hza⟩, hyx, hya⟩
  have avoid {x z y : X} (h : y ∈ S x z) : y ≠ x ∧ y ≠ z := by
    obtain ⟨a, _, hza, hya, hyx⟩ := memS.mp h
    exact ⟨hyx, fun eyz => hza (eyz ▸ hya)⟩
  have cardS (x z : X) : (S x z).card = (L x \ L z).card * 2 := by
    have disjointLines : (↑(L x \ L z) : Set X).PairwiseDisjoint
        (fun a => (P a).erase x) := by
      intro a ha b hb hab
      have hxa := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1
      have hxb := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1
      change Disjoint ((P a).erase x) ((P b).erase x)
      rw [Finset.disjoint_left]
      intro y hya hyb
      obtain ⟨hyx, hya⟩ := Finset.mem_erase.mp hya
      have hyb := (Finset.mem_erase.mp hyb).2
      exact hab (uniqueLine hyx.symm hxa (incidence.mp hya) hxb (incidence.mp hyb))
    change ((L x \ L z).biUnion fun a => (P a).erase x).card = _
    rw [Finset.card_biUnion disjointLines]
    apply Finset.sum_const_nat
    intro a ha
    rw [Finset.card_erase_of_mem (incidence.mpr (Finset.mem_sdiff.mp ha).1), cardP]

  -- 二点が共有する、二点を一度に通る直線を経由しない距離2の点を数える。
  obtain ⟨x, z, hxz, many⟩ : ∃ x z, x ≠ z ∧ 4 ≤ (S x z ∩ S z x).card := by
    by_cases separate : ∃ x z, x ≠ z ∧ (L x ∩ L z) = ∅
    · obtain ⟨x, z, hxz, empty⟩ := separate
      have sx : (S x z).card = 6 := by
        rw [cardS, Finset.card_sdiff, Finset.inter_comm, empty, Finset.card_empty, cardL]
      have sz : (S z x).card = 6 := by
        rw [cardS, Finset.card_sdiff, empty, Finset.card_empty, cardL]
      have hu : (S x z ∪ S z x).card ≤ ((Finset.univ.erase x).erase z).card := by
        apply Finset.card_le_card
        intro y hy
        obtain h | h := Finset.mem_union.mp hy
        · simp [(avoid h).1, (avoid h).2]
        · simp [(avoid h).1, (avoid h).2]
      rw [Finset.card_erase_of_mem (by simp [hxz.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hu
      have count := Finset.card_union_add_card_inter (S x z) (S z x)
      exact ⟨x, z, hxz, by omega⟩
    · have common {x z : X} (hxz : x ≠ z) : (L x ∩ L z).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        exact fun h => separate ⟨x, z, hxz, h⟩
      obtain ⟨x⟩ := ‹Nonempty X›
      let z := p x
      have hxz : x ≠ z := (distinct x).1.symm
      have interCard : (L x ∩ L z).card = 1 := by
        have hpos := Finset.card_pos.mpr (common hxz)
        have hle : (L x ∩ L z).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          exact uniqueLine hxz (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
            (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2
        omega
      have hsub : S x z ⊆ S z x := by
        intro y hy
        obtain ⟨hyx, hyz⟩ := avoid hy
        obtain ⟨a, hxa, hza, hya, _⟩ := memS.mp hy
        obtain ⟨b, hb⟩ := common hyz
        obtain ⟨hyb, hzb⟩ := Finset.mem_inter.mp hb
        refine memS.mpr ⟨b, hzb, ?_, hyb, hyz⟩
        intro hxb
        have hab := uniqueLine hyx.symm hxa hya hxb hyb
        exact hza (hab.symm ▸ hzb)
      refine ⟨x, z, hxz, ?_⟩
      rw [Finset.inter_eq_left.mpr hsub, cardS, Finset.card_sdiff, Finset.inter_comm, interCard, cardL]
  let T := S x z ∩ S z x
  have hT : 4 ≤ T.card := many
  obtain ⟨y, hy⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hyx, hyz⟩ := avoid (Finset.mem_inter.mp hy).1
  obtain ⟨a, hxa, hza, hya, _⟩ := memS.mp (Finset.mem_inter.mp hy).1
  obtain ⟨b, hzb, hxb, hyb, _⟩ := memS.mp (Finset.mem_inter.mp hy).2

  -- 既に使った二直線は、端点を除くと合わせて三点しか覆わない。
  let A := (P a).erase x
  let B := (P b).erase z
  have cardA : A.card = 2 := by
    change ((P a).erase x).card = 2
    rw [Finset.card_erase_of_mem (incidence.mpr hxa), cardP]
  have cardB : B.card = 2 := by
    change ((P b).erase z).card = 2
    rw [Finset.card_erase_of_mem (incidence.mpr hzb), cardP]
  have interPos : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
    ⟨Finset.mem_erase.mpr ⟨hyx, incidence.mpr hya⟩,
      Finset.mem_erase.mpr ⟨hyz, incidence.mpr hyb⟩⟩⟩
  have unionSmall : (A ∪ B).card < T.card := by
    have count := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨w, hw⟩ := Finset.sdiff_nonempty_of_card_lt_card unionSmall
  obtain ⟨hwT, hwAB⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hwx, hwz⟩ := avoid (Finset.mem_inter.mp hwT).1
  have hwa : a ∉ L w := fun h => hwAB (Finset.mem_union_left B
    (Finset.mem_erase.mpr ⟨hwx, incidence.mpr h⟩))
  have hwb : b ∉ L w := fun h => hwAB (Finset.mem_union_right A
    (Finset.mem_erase.mpr ⟨hwz, incidence.mpr h⟩))
  obtain ⟨d, hxd, hzd, hwd, _⟩ := memS.mp (Finset.mem_inter.mp hwT).1
  obtain ⟨c, hzc, hxc, hwc, _⟩ := memS.mp (Finset.mem_inter.mp hwT).2
  have hyw : y ≠ w := fun h => hwa (h ▸ hya)
  have hab : a ≠ b := fun h => hxb (h ▸ hxa)
  have hac : a ≠ c := fun h => hxc (h ▸ hxa)
  have had : a ≠ d := fun h => hwa (h.symm ▸ hwd)
  have hbc : b ≠ c := fun h => hwb (h.symm ▸ hwc)
  have hbd : b ≠ d := fun h => hwb (h.symm ▸ hwd)
  have hcd : c ≠ d := fun h => hzd (h ▸ hzc)
  simpa [hxz, hyx.symm, hwx.symm, hab, hac, had, hyz, hyw, hbc, hbd, hwz.symm, hcd] using
    collision8 eight x a y b z c w d (adj.mp hxa) (adj.mp hya) (adj.mp hyb) (adj.mp hzb)
      (adj.mp hzc) (adj.mp hwc) (adj.mp hwd) (adj.mp hxd)

end Erdos64.SmallMatching

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro X _ _ p q small distinct
  intros
  exact Erdos64.SmallMatching.smallMatchingCycles p q small distinct
