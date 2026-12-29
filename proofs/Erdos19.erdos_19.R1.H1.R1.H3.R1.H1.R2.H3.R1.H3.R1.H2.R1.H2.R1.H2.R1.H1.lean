import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1` (`D_b = 5`):
Closes Shared-Color `B_{≥3}`-Peeling V4 (Mode 1 `|C₀| = |B₀| + |B₁| + 1` and Mode 2 arbitrary `|C₀| ≤ |B_low|`)! -/


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2


private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f

private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a ∈ S, f a ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ b ∈ T, ∃ a ∈ S, f a = b) := by
  classical
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmap a ha
  have hc := Finset.card_image_of_injOn hinj
  refine ⟨hc ▸ Finset.card_le_card hsub, ?_⟩
  intro he b hb
  have heq : S.image f = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Finset.mem_image.mp (heq.symm ▸ hb)

private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card = Y.card → ∀ y ∈ Y, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).2)
  refine ⟨hle, fun hc y hy => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hw⟩ := hall hc y hy
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card = X.card → ∀ x ∈ X, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (col E y) X Prod.fst
    (fun a ha b hb h => Prod.ext h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).1)
  refine ⟨hle, fun hc x hx => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hv⟩ := hall hc x hx
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp


/-- Hall matching from `S` into `T` where every `s ∈ S` has neighborhood `N s ⊆ T`. -/
private theorem hall_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β)
    (hhall : ∀ A ⊆ S, A.card ≤ (A.biUnion N).card) :
    ∃ f : S → β, (∀ x : S, f x ∈ N x.1) ∧ Function.Injective f := by
  classical
  have hcond : ∀ A : Finset S, A.card ≤ (A.biUnion fun x : S => N x.1).card := by
    intro A
    have himg : A.image Subtype.val ⊆ S := fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective A Subtype.val_injective
    have hbi : (A.image Subtype.val).biUnion N = A.biUnion (fun x : S => N x.1) := by
      ext b; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨x, hxA, rfl⟩, hb⟩; exact ⟨x, hxA, hb⟩
      · rintro ⟨x, hxA, hb⟩; exact ⟨x.1, ⟨x, hxA, rfl⟩, hb⟩
    rw [← hcard, ← hbi]
    exact hhall (A.image Subtype.val) himg
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : S => N x.1)).mp hcond
  exact ⟨f, hfmem, hfinj⟩

end E19PairwiseBCollision


/- Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e => 2 ≤ (e ∩ U_of B).card)

private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e => pairOf e ∈ L)

private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a => a.card = 2)

private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a => v ∈ a)

private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a => (a ∩ B).Nonempty)

private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card

private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 0)

private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 1)

private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 2)

private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0)

private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0 ∧ (T_of F y).card = (U_of B).card - 1)

private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y ∈ U_of B ↔ y ∉ B := by
  simp [U_of]

private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a ∈ L) (hc : c ∈ L)
    {x y : Fin n} (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxc : x ∈ c) (hyc : y ∈ c) :
    a = c := by
  by_contra hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ c := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr (by constructor <;> assumption)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := hlin a ha c hc hne
  omega

private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a ∈ H2_of L B) : Disjoint a B := by
  obtain ⟨haLU, hacard⟩ := Finset.mem_filter.mp ha
  have h2 := (Finset.mem_filter.mp haLU).2
  have hsub : a ∩ U_of B ⊆ a := Finset.inter_subset_left
  have heq : a ∩ U_of B = a := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine Finset.disjoint_left.mpr fun x hxa hxB => ?_
  have := Finset.mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB

private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a ∩ B).card + (a ∩ U_of B).card = a.card := by
  have hun : (a ∩ B) ∪ (a ∩ U_of B) = a := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_U_iff]; tauto
  have hdisj : Disjoint (a ∩ B) (a ∩ U_of B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (ha : a ∈ LU_of L B) : (a ∩ B).card ≤ 1 := by
  have haE := (Finset.mem_filter.mp ha).1
  exact hlin a (Finset.mem_erase.mp haE).2 B hB (Finset.mem_erase.mp haE).1

private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z) :
    ({y, z} : Finset (Fin n)) ∈ H2_of L B ↔ ({y, z} : Finset (Fin n)) ∈ L := by
  constructor
  · intro h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y, z} : Finset (Fin n)) ≠ B := fun h => mem_U_iff.mp hy (h ▸ Finset.mem_insert_self y {z})
    have hinter : ({y, z} : Finset (Fin n)) ∩ U_of B = {y, z} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy⟩; exact ⟨Or.inr rfl, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hL⟩, ?_⟩, Finset.card_pair hyz⟩
    rw [hinter, Finset.card_pair hyz]

private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a ∈ L) {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z)
    (hya : y ∈ a) (hza : z ∈ a) : a ∈ LU_of L B := by
  have hne : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U_of B := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hya, hy⟩
    · exact Finset.mem_inter.mpr ⟨hza, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haL⟩, hc⟩

/-- Partition identity: for every `y ∈ U`, `∑_{a ∈ T(y)} (|a ∩ U| - 1) = |U| - 1`. -/
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := by
  let F := LU_of L B
  let T := T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U_of B).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a => (a ∩ U_of B).erase y) = (U_of B).erase y := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨a, _, hwy, _, hwU⟩; exact ⟨hwy, hwU⟩
    · rintro ⟨hwy, hwU⟩
      obtain ⟨a, haL, hwa, hya⟩ := hcov w y hwy
      have haF : a ∈ F := mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩, hwy, hwa, hwU⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiu, Finset.card_erase_of_mem hy] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hya : y ∈ a ∩ U_of B := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hy⟩
  exact (Finset.card_erase_of_mem hya).symm

private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _ => 1) ≤ (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) :=
    Finset.sum_le_sum fun a ha => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at hle
  exact hle

private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card = (U_of B).card - 1 ↔
      ∀ a ∈ T_of (LU_of L B) y, (a ∩ U_of B).card = 2 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c ∈ T_of (LU_of L B) y, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
    have hlt : ¬ (2 ≤ (a ∩ U_of B).card - 1) := by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card := (Finset.card_erase_of_mem ha).symm
          _ = ((T_of (LU_of L B) y).erase a).sum (fun _ => 1) := by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
              Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
      have hadd := Finset.add_sum_erase (T_of (LU_of L B) y) (fun c => (c ∩ U_of B).card - 1) ha
      omega
    have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (T_of (LU_of L B) y).card := by
      calc (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by rw [hall a ha]
        _ = (T_of (LU_of L B) y).card := by simp
    omega

/-- When `|T(y)| = u - 2`, there is a unique `a₀ ∈ T(y)` with `|a₀ ∩ U| = 3` and all other `a ∈ T(y)` have `|a ∩ U| = 2`. -/
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 2) :
    ∃ a₀ ∈ T_of (LU_of L B) y, (a₀ ∩ U_of B).card = 3 ∧
      ∀ a ∈ T_of (LU_of L B) y, a ≠ a₀ → (a ∩ U_of B).card = 2 := by
  let T := T_of (LU_of L B) y
  have hsum : T.sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := sum_T_card_sub_one hlin hcov hy
  have hT' : T.card = (U_of B).card - 2 := hT
  have hge : ∀ c ∈ T, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
  have hex : ∃ a₀ ∈ T, 3 ≤ (a₀ ∩ U_of B).card := by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a => (a ∩ U_of B).card - 1) = T.card := by
      calc T.sum (fun a => (a ∩ U_of B).card - 1)
          = T.sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by
            have := hall a ha; have := hge a ha; omega
        _ = T.card := by simp
    omega
  obtain ⟨a₀, ha₀, h3⟩ := hex
  have hadd := Finset.add_sum_erase T (fun c => (c ∩ U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc T.card - 1 = (T.erase a₀).card := (Finset.card_erase_of_mem ha₀).symm
      _ = (T.erase a₀).sum (fun _ => 1) := by simp
      _ ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have h3eq : (a₀ ∩ U_of B).card = 3 := by omega
  refine ⟨a₀, ha₀, h3eq, fun a ha hne => ?_⟩
  have ha_er : a ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hne, ha⟩
  have hadd2 := Finset.add_sum_erase (T.erase a₀) (fun c => (c ∩ U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc (T.erase a₀).card - 1 = ((T.erase a₀).erase a).card := (Finset.card_erase_of_mem ha_er).symm
      _ = ((T.erase a₀).erase a).sum (fun _ => 1) := by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have hce : (T.erase a₀).card = T.card - 1 := Finset.card_erase_of_mem ha₀
  have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card := Finset.card_pos.mpr ⟨a, ha_er⟩
  omega

/-- Exact column degree in `G`: `|col G y| + hitB y = |B|`. -/
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y = B.card := by
  let F := LU_of L B
  let G := crossG L B
  let B_miss := B.filter (fun x => (x, y) ∉ G)
  let B_hit := B.filter (fun x => (x, y) ∈ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun x => (x, y) ∈ G)
  have hcol_eq : (col G y).card = B_hit.card := by
    have himg : B_hit.image (fun x => (x, y)) = col G y := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, B_hit, col]
      constructor
      · rintro ⟨x, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hey⟩
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
        exact ⟨e.1, ⟨hxB, hey ▸ hG⟩, Prod.ext rfl hey.symm⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card = hitB_of F B y := by
    let Fhit_y := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
    refine Finset.card_bij (fun x hx => (hcov x y (fun h => mem_U_iff.mp hy (h ▸ (Finset.mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB, hnG⟩ := Finset.mem_filter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have ha := (hcov x y hxy).choose_spec
      set a := (hcov x y hxy).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a ha.1 B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨ha.2.2, hy⟩⟩
        by_contra hlt
        have hcB : (a ∩ B).card = 1 := by omega
        have hcU : (a ∩ U_of B).card = 1 := by omega
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ha.2.1; exact ha.2.2
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hy⟩, hpair ▸ ha.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, ha.1⟩, h2U⟩,
        ha.2.2, ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have h1 := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2 := (hcov x₂ y (fun h => mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1 := hlin a h1.1 B hB haB
      have h1m : x₁ ∈ a ∩ B := Finset.mem_inter.mpr ⟨h1.2.1, hx₁B⟩
      have h2m : x₂ ∈ a ∩ B := Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hx₂B⟩
      exact Finset.card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF, hya, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      have hnG : (x, y) ∉ G := by
        intro hG
        have hpL := (Finset.mem_filter.mp hG).2
        have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
        have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hnG⟩, ?_⟩
      have hsp := (hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq, ← hmiss_eq]
  exact hpart

/-- Exact row degree in `G`: `|row G x| + ∑_{a ∈ T(x)} |a ∩ U| = |U|`. -/
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) = (U_of B).card := by
  let F := LU_of L B
  let G := crossG L B
  let U_hit := (U_of B).filter (fun y => (x, y) ∈ G)
  let U_miss := (U_of B).filter (fun y => (x, y) ∉ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := U_of B) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = U_hit.card := by
    have himg : U_hit.image (fun y => (x, y)) = row G x := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, U_hit, row]
      constructor
      · rintro ⟨y, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hex⟩
        have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).2
        exact ⟨e.2, ⟨hyU, hex ▸ hG⟩, Prod.ext hex.symm rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U_of B) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun y hya hyc => ?_
    have hyU := (Finset.mem_inter.mp hya).2
    have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hya).1
      (Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a => a ∩ U_of B) = U_miss := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, U_miss]
    constructor
    · rintro ⟨a, haT, hya, hyU⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      have haF := (Finset.mem_filter.mp haT).1
      have hxa := (Finset.mem_filter.mp haT).2
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      refine ⟨hyU, fun hG => ?_⟩
      have hpL := (Finset.mem_filter.mp hG).2
      have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
        (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hadd := block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
      have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
      omega
    · rintro ⟨hyU, hnG⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
      have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a haL B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
        by_contra hlt
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hxa; exact hya
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩, hpair ▸ haL⟩)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, hxa⟩, hya, hyU⟩
  have hsum_eq : (T_of F x).sum (fun a => (a ∩ U_of B).card) = U_miss.card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  rw [hrow_eq, hsum_eq]
  exact hpart

private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card := by
  have h := row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) := by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  omega

private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B0_of (LU_of L B) B) {y : Fin n} (hy : y ∈ U_of B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp hx
  have h := row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x = ∅ := Finset.card_eq_zero.mp hx0
  rw [hTempty, Finset.sum_empty, add_zero] at h
  exact (row_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) x).2 h y hy

private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ D0_of (LU_of L B) B) {x : Fin n} (hx : x ∈ B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hyU, hy0⟩ := Finset.mem_filter.mp hy
  have h := col_crossG_card hB hsize hlin hcov hyU
  rw [hy0, add_zero] at h
  exact (col_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) y).2 h x hx

/-- Partition of `B` into `B0 ⊔ B1 ⊔ B2` when `deg_F(x) ≤ 2` for all `x ∈ B`. -/
private lemma card_B_partition {n : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hdb : ∀ x ∈ B, (T_of F x).card ≤ 2) :
    (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := by
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hun]

/-- Double counting `F_hit` by `B`: `|F_hit| = ∑_{x ∈ B} |T(x)| = |B1| + 2 * |B2|`. -/
private lemma card_Fhit_eq_sum_B {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) :
    (Fhit_of (LU_of L B) B).card = B.sum (fun x => (T_of (LU_of L B) x).card) := by
  let F := LU_of L B
  have hdisj : (B : Set (Fin n)).PairwiseDisjoint (fun x => T_of F x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
    have haF := (Finset.mem_filter.mp ha₁).1
    have hle1 := LU_inter_B_le_one hB hlin haF
    exact hne (Finset.card_le_one.mp hle1 _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, hx₁⟩) _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂).2, hx₂⟩))
  have hbiu : B.biUnion (fun x => T_of F x) = Fhit_of F B := by
    ext a
    simp only [Finset.mem_biUnion, T_of, Fhit_of, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxB, haF, hxa⟩; exact ⟨haF, x, hxa, hxB⟩
    · rintro ⟨haF, x, hxa, hxB⟩; exact ⟨x, hxB, haF, hxa⟩
  rw [← hbiu, Finset.card_biUnion hdisj]

private lemma card_Fhit_eq_B1_add_two_B2 {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) :
    (Fhit_of (LU_of L B) B).card = (B1_of (LU_of L B) B).card + 2 * (B2_of (LU_of L B) B).card := by
  let F := LU_of L B
  rw [card_Fhit_eq_sum_B hB hlin]
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h : (T_of F x).card ≤ 2 := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  have s0 : (B0_of F B).sum (fun x => (T_of F x).card) = 0 :=
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
  have s1 : (B1_of F B).sum (fun x => (T_of F x).card) = (B1_of F B).card := by
    calc (B1_of F B).sum (fun x => (T_of F x).card)
        = (B1_of F B).sum (fun _ => 1) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = (B1_of F B).card := by simp
  have s2 : (B2_of F B).sum (fun x => (T_of F x).card) = 2 * (B2_of F B).card := by
    calc (B2_of F B).sum (fun x => (T_of F x).card)
        = (B2_of F B).sum (fun _ => 2) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = 2 * (B2_of F B).card := by simp [mul_comm]
  calc B.sum (fun x => (T_of F x).card)
      = ((B0_of F B ∪ B1_of F B) ∪ B2_of F B).sum (fun x => (T_of F x).card) := by rw [hun]
    _ = (B0_of F B).sum (fun x => (T_of F x).card) + (B1_of F B).sum (fun x => (T_of F x).card) +
          (B2_of F B).sum (fun x => (T_of F x).card) := by rw [Finset.sum_union h012, Finset.sum_union h01]
    _ = (B1_of F B).card + 2 * (B2_of F B).card := by rw [s0, s1, s2, zero_add]

/-- Double counting `hitB` on `U \ D0`: `2 * |F_hit| ≤ ∑_{y ∈ U \ D0} hitB y`. -/
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B) := by
  let F := LU_of L B
  let Fh := Fhit_of F B
  let U1 := U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a => (a ∩ U1).card) := by
    calc 2 * Fh.card = Fh.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fh.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum fun a ha => by
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          omega
        exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
  have h2 : Fh.sum (fun a => (a ∩ U1).card) = U1.sum (hitB_of F B) := by
    have lhs : Fh.sum (fun a => (a ∩ U1).card) = ((Fh ×ˢ U1).filter (fun p => p.2 ∈ p.1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    have rhs : U1.sum (hitB_of F B) = ((U1 ×ˢ Fh).filter (fun p => p.1 ∈ p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold hitB_of; congr 1; ext a; simp only [Fh, Fhit_of, Finset.mem_filter]; tauto
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        obtain ⟨hpP, hmem⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => by
        obtain ⟨hqP, hmem⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩, rfl⟩)
  exact h1.trans (le_of_eq h2)

/-- Pair-counting bound: any family `S ⊆ F_hit` disjoint from `Y_skip ⊆ U` satisfies
`2 * |S| ≤ m * (m - 1)` where `m = |(U \ D0) \ Y_skip|`. -/
private lemma two_mul_card_Fhit_disj_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) := by
  intro F Urem
  let S := (Fhit_of F B).filter (fun a => Disjoint a Y_skip)
  -- Each block a ∈ S has at least 2 distinct elements in Urem, hence at least 2 ordered pairs in Urem × Urem off-diagonal,
  -- and by hlin these ordered pairs are pairwise disjoint across a ∈ S!
  let pairs (a : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    ((a ∩ Urem) ×ˢ (a ∩ Urem)).filter (fun p => p.1 ≠ p.2)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun p hpa hpc => ?_
    obtain ⟨hpaP, hpne⟩ := Finset.mem_filter.mp hpa
    obtain ⟨hpcP, _⟩ := Finset.mem_filter.mp hpc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hpne
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).2).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).2).1)
  have hsub : S.biUnion pairs ⊆ (Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpP, hpne⟩ := Finset.mem_filter.mp hpa
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hpP).1).2,
       (Finset.mem_inter.mp (Finset.mem_product.mp hpP).2).2⟩, hpne⟩
  have hcard_off : ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card = Urem.card * (Urem.card - 1) := by
    have hdiag : ((Urem ×ˢ Urem).filter (fun p => p.1 = p.2)).card = Urem.card := by
      have himg : Urem.image (fun x => (x, x)) = (Urem ×ˢ Urem).filter (fun p => p.1 = p.2) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hpart := Finset.card_filter_add_card_filter_not (s := Urem ×ˢ Urem) (fun p => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hpart
    cases h : Urem.card with
    | zero => rw [h] at hpart; simp at hpart ⊢; omega
    | succ k => rw [h] at hpart; simp [Nat.mul_succ, Nat.succ_mul] at hpart ⊢; omega
  have hge2 : ∀ a ∈ S, 2 ≤ (pairs a).card := by
    intro a ha
    obtain ⟨haFh, hadisj⟩ := Finset.mem_filter.mp ha
    obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
    have hsubU : a ∩ U_of B ⊆ a ∩ Urem := by
      intro y hy
      obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩,
        fun hyS => Finset.disjoint_left.mp hadisj hya hyS⟩⟩
      have h0 := (Finset.mem_filter.mp hyD).2
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ Urem).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsubU)
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ Urem).card)
    have hp2 : ({(y₁, y₂), (y₂, y₁)} : Finset (Fin n × Fin n)) ⊆ pairs a := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₂, hy₁⟩, hne.symm⟩
    have hc := Finset.card_le_card hp2
    rw [Finset.card_pair (fun h => hne (Prod.mk.inj h).1)] at hc
    exact hc
  calc 2 * S.card = S.sum (fun _ => 2) := by simp [mul_comm]
    _ ≤ S.sum (fun a => (pairs a).card) := Finset.sum_le_sum hge2
    _ = (S.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card := Finset.card_le_card hsub
    _ = Urem.card * (Urem.card - 1) := hcard_off

/-- Corollary: `|F_hit| ≤ |Urem| * (|Urem| - 1) / 2 + ∑_{y ∈ Y_skip} hitB y`. -/
private lemma card_Fhit_le_rem_pairs_add_skip {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    (Fhit_of F B).card ≤ Urem.card * (Urem.card - 1) / 2 + Y_skip.sum (hitB_of F B) := by
  intro F Urem
  have h1 : 2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) :=
    two_mul_card_Fhit_disj_le (B := B) hlin Y_skip
  have hpart := Finset.card_filter_add_card_filter_not (s := Fhit_of F B) (fun a => Disjoint a Y_skip)
  have hhit : ((Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip)).card ≤ Y_skip.sum (hitB_of F B) := by
    have hsub : (Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip) ⊆
        Y_skip.biUnion (fun y => F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) := by
      intro a ha
      obtain ⟨haFh, hnd⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
      obtain ⟨y, hya, hyS⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

/-- Every `y ∈ U \ D0` satisfies `hitB y ≤ |U \ D0| - 1`. -/
private lemma hitB_le_U_sdiff_D0_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B \ D0_of (LU_of L B) B) :
    hitB_of (LU_of L B) B y ≤ (U_of B \ D0_of (LU_of L B) B).card - 1 := by
  let F := LU_of L B
  let U1 := U_of B \ D0_of F B
  let S := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U1).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2.1
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2.1)
  have hge1 : ∀ a ∈ S, 1 ≤ ((a ∩ U1).erase y).card := by
    intro a ha
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
      intro w hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨hwU, fun hwD => ?_⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2
      have hpos : 0 < hitB_of F B w := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hwa, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ U1).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
    have her : ((a ∩ U1).erase y).card = (a ∩ U1).card - 1 := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hy⟩)
    omega
  have hsubU : S.biUnion (fun a => (a ∩ U1).erase y) ⊆ U1.erase y := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwy, hwi⟩ := Finset.mem_erase.mp hwa
    exact Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwi).2⟩
  calc hitB_of F B y = S.sum (fun _ => 1) := by simp [hitB_of, S]
    _ ≤ S.sum (fun a => ((a ∩ U1).erase y).card) := Finset.sum_le_sum hge1
    _ = (S.biUnion (fun a => (a ∩ U1).erase y)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U1.erase y).card := Finset.card_le_card hsubU
    _ = U1.card - 1 := Finset.card_erase_of_mem hy

/-- Assembly bridge: given pairwise-disjoint `M ⊆ LU` disjoint from `B`, proper `d` on `LU \ M`,
and proper `cG` on `crossG` avoiding `d(R(x)) ∪ d(R(y))`, produces a proper `n`-coloring of `L`. -/
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hMM : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B \ M, ∀ c ∈ LU_of L B \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e ∈ crossG L B,
      cG e ∉ ((LU_of L B \ M).filter (fun a => e.1 ∈ a)).image d ∪
             ((LU_of L B \ M).filter (fun a => e.2 ∈ a)).image d)
    (hcG : ∀ e ∈ crossG L B, ∀ f ∈ crossG L B, e ≠ f → adjacent e f → cG e ≠ cG f) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  let U := U_of B
  let F := LU_of L B
  let G := crossG L B
  have hxy : ∀ {x y : Fin n}, x ∈ B → y ∈ U → x ≠ y := fun hx hy h => mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pairOf (x, y) ∉ F := by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x, y) ∩ U).card := (Finset.mem_filter.mp h).2
    have hsub : pairOf (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hwp, hwU⟩ := Finset.mem_inter.mp hw
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hpairB : ∀ e ∈ G, pairOf e ≠ B := by
    intro e he h
    have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2))
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pairOf e = pairOf f → e = f := by
    intro e he f hf h
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hf' := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have h₁ : e.1 ∈ pairOf f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pairOf f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pairOf e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by change 2 ≤ (a ∩ U).card; omega⟩)
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hxa := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hya := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hPair : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := by
        intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [pairOf, Finset.card_pair (hxy hxB hyU)]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, hPair ▸ ha⟩, hPair⟩
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; change a.val + 1 = b.val + 1 at hv; omega)
  have hLiftZero : ∀ a, lift a ≠ zero := fun a h => by
    have hv := congrArg Fin.val h; change a.val + 1 = 0 at hv; omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero := fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    have haB : a ≠ B := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    simp [color, haB, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pairOf e) = lift (cG e) := by
    intro e he
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hnF := hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e = B ∨ pairOf e ∈ M) := fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pairOf e = pairOf f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pairOf e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pairOf e).Nonempty → color a ≠ color (pairOf e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hwa, hwe⟩ := Finset.mem_inter.mp hw
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwe
    have hu' : d a ∈ ((F \ M).filter (fun c => e.1 ∈ c)).image d ∪
        ((F \ M).filter (fun c => e.2 ∈ c)).image d := by
      rcases hwe with hwe | hwe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a c hac hmeet hcol
  have hne : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  change color a.1 = color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f, hf, hcf⟩
  · have hdisj : Disjoint a.1 c.1 := by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hc] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hcf, hcolorG _ hf] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hc] at hcol; exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [Finset.inter_comm, ← hae]; exact hmeet) (by rw [← hae]; exact hcol.symm)
  · rw [hae, hcf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁; rw [hcf] at hw₂
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

/-- Helper: vertex set covered by a matching `M ⊆ H₂`. -/
private def Vcov {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) := M.biUnion id

private lemma mem_Vcov_iff {n : ℕ} {M : Finset (Finset (Fin n))} {v : Fin n} :
    v ∈ Vcov M ↔ ∃ a ∈ M, v ∈ a := by
  simp [Vcov]

private lemma card_Vcov_two {n : ℕ} {M : Finset (Finset (Fin n))}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h2 : ∀ e ∈ M, e.card = 2) :
    (Vcov M).card = 2 * M.card := by
  rw [Vcov, Finset.card_biUnion hpd]
  calc M.sum (fun e => e.card) = M.sum (fun _ => 2) := Finset.sum_congr rfl h2
    _ = 2 * M.card := by simp [mul_comm]

private lemma matching_insert_pair {n : ℕ} {M : Finset (Finset (Fin n))} {u v : Fin n}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hu : u ∉ Vcov M) (hv : v ∉ Vcov M) :
    ((insert ({u, v} : Finset (Fin n)) M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro a ha b hb hne
  have hdisj_new : ∀ c ∈ M, Disjoint ({u, v} : Finset (Fin n)) c := fun c hc =>
    Finset.disjoint_left.mpr fun w hw hwc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
      · exact hv (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact hdisj_new b hb'
  · exact (hdisj_new a ha').symm
  · exact hpd ha' hb' hne

/-- Given a pair `e ∈ M` with `e.card = 2`, extract its two distinct endpoints. -/
private lemma pair_eq_of_card_two {n : ℕ} {e : Finset (Fin n)} (h2 : e.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ e = {a, b} := Finset.card_eq_two.mp h2

/-- Short 25-line Dirac perfect matching lemma: if `V` has even cardinality and every `v ∈ V`
has `≥ |V| / 2` neighbors in `H` inside `V`, then `H` has a perfect matching on `V`. -/
private theorem dirac_perfect_matching {n : ℕ} (V : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (heven : Even V.card)
    (hdeg : ∀ v ∈ V, V.card ≤ 2 * (V.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ V ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands Finset.card hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ V := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv
    exact (hH2 e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2 e (hMH he)).1)
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  have hrem_add : (V \ Vcov M).card + (Vcov M).card = V.card := Finset.card_sdiff_add_card_eq_card hVcov_sub
  have hrem_pos : 0 < (V \ Vcov M).card := by
    have hlt : (Vcov M).card < V.card := by
      by_contra hge
      exact hnot (Finset.eq_of_subset_of_card_le hVcov_sub (by omega)).symm.subset
    omega
  have hrem_ge2 : 2 ≤ (V \ Vcov M).card := by
    obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (V \ Vcov M).card)
  obtain ⟨haV, haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbV, hbM⟩ := Finset.mem_sdiff.mp hb
  -- Every H-neighbor of a or b in V lies in Vcov M!
  have hna : ∀ w ∈ V, w ≠ a → ({a, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwa haw
    by_contra hwM
    let M' := insert ({a, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset haw hMH), matching_insert_pair hMpd haM hwM⟩
    have hnot_in : ({a, w} : Finset (Fin n)) ∉ M := fun hm => haM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  have hnb : ∀ w ∈ V, w ≠ b → ({b, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwb hbw
    by_contra hwM
    let M' := insert ({b, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbw hMH), matching_insert_pair hMpd hbM hwM⟩
    have hnot_in : ({b, w} : Finset (Fin n)) ∉ M := fun hm => hbM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  -- For every edge e ∈ M, |N(a) ∩ e| + |N(b) ∩ e| ≤ 2!
  let Na := V.filter (fun w => w ≠ a ∧ ({a, w} : Finset (Fin n)) ∈ H)
  let Nb := V.filter (fun w => w ≠ b ∧ ({b, w} : Finset (Fin n)) ∈ H)
  have hNa_sub : Na ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hna w hwV hne hmem
  have hNb_sub : Nb ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hnb w hwV hne hmem
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card ≤ 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    by_contra hgt
    have hno_aug : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Na → y ∈ Nb → False := by
      intro x y hxy hxNa hyNb
      have hax : ({a, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNa).2.2
      have hby : ({b, y} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hyNb).2.2
      have hxne : x ≠ y := by
        intro h; subst h; rw [Finset.pair_eq_singleton] at hxy
        have := congrArg Finset.card hxy; rw [Finset.card_singleton, Finset.card_pair huv] at this; omega
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hnotV : ∀ z : Fin n, z = a ∨ z = b ∨ z = x ∨ z = y → z ∉ Vcov (M.erase {u, v}) := by
        intro z hz hzin
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp hzin
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        rcases hz with hza | hzb | hzx | hzy
        · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hza ▸ hzf⟩)
        · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hzb ▸ hzf⟩)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) (hzx ▸ hzf)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hzy ▸ hzf)
      let M1 := insert ({a, x} : Finset (Fin n)) (M.erase {u, v})
      have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
        matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV x (Or.inr (Or.inr (Or.inl rfl))))
      have hxb : x ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_self x {y}⟩)
      have hya : y ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
      have hb_not1 : b ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
          rcases hbf with rfl | rfl; exact hab rfl; exact hxb rfl
        · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
      have hy_not1 : y ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hyf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
          rcases hyf with rfl | rfl; exact hya rfl; exact hxne rfl
        · exact hnotV y (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hyf⟩)
      let M2 := insert ({b, y} : Finset (Fin n)) M1
      have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hby (Finset.insert_subset hax ((Finset.erase_subset _ _).trans hMH))),
         matching_insert_pair hM1pd hb_not1 hy_not1⟩
      have h1not : ({a, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have h2not : ({b, y} : Finset (Fin n)) ∉ M1 := fun h =>
        hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax M2 hM2c
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem he] at hle
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      omega
    have hcard_pair_le : ∀ P : Fin n → Prop, [DecidablePred P] →
        (∀ w ∈ ({u, v} : Finset (Fin n)), ¬ P w) → (({u, v} : Finset (Fin n)).filter P).card = 0 :=
      fun P _ h => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)
    have hcard_pair_le1 : ∀ P : Fin n → Prop, [DecidablePred P] → ∀ w₀ ∈ ({u, v} : Finset (Fin n)),
        ¬ P w₀ → (({u, v} : Finset (Fin n)).filter P).card ≤ 1 := by
      intro P _ w₀ hw₀ hnot
      have hsub : ({u, v} : Finset (Fin n)).filter P ⊆ ({u, v} : Finset (Fin n)).erase w₀ := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw₀, Finset.card_pair huv])
    have hcard_le2 : ∀ P : Fin n → Prop, [DecidablePred P] → (({u, v} : Finset (Fin n)).filter P).card ≤ 2 :=
      fun P _ => (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair huv])
    by_cases hua : u ∈ Na <;> by_cases hva : v ∈ Na
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Nb)).card = 0 := hcard_pair_le _ (fun w hw hwb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · exact hno_aug v u (Finset.pair_comm v u) hva (hwu ▸ hwb)
        · exact hno_aug u v rfl hua (hwv ▸ hwb))
      have := hcard_le2 (· ∈ Na); omega
    · have h1 := hcard_pair_le1 (· ∈ Na) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hva
      have h2 := hcard_pair_le1 (· ∈ Nb) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (fun hvb => hno_aug u v rfl hua hvb)
      omega
    · have h1 := hcard_pair_le1 (· ∈ Na) u (Finset.mem_insert_self u {v}) hua
      have h2 := hcard_pair_le1 (· ∈ Nb) u (Finset.mem_insert_self u {v}) (fun hub => hno_aug v u (Finset.pair_comm v u) hva hub)
      omega
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Na)).card = 0 := hcard_pair_le _ (fun w hw hwa => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv; exact hua (hwu ▸ hwa); exact hva (hwv ▸ hwa))
      have := hcard_le2 (· ∈ Nb); omega
  have hsum_Na : Na.card = M.sum (fun e => (e.filter (· ∈ Na)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Na)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Na)) = Na := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNa_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Na.card = (M.biUnion (fun e => e.filter (· ∈ Na))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Na)).card) := Finset.card_biUnion hdisj
  have hsum_Nb : Nb.card = M.sum (fun e => (e.filter (· ∈ Nb)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nb)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nb)) = Nb := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNb_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nb.card = (M.biUnion (fun e => e.filter (· ∈ Nb))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nb)).card) := Finset.card_biUnion hdisj
  have hsum_le : Na.card + Nb.card ≤ 2 * M.card := by
    rw [hsum_Na, hsum_Nb, ← Finset.sum_add_distrib]
    calc M.sum (fun e => (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card)
        ≤ M.sum (fun _ => 2) := Finset.sum_le_sum hedge
      _ = 2 * M.card := by simp [mul_comm]
  have hda : V.card ≤ 2 * Na.card := hdeg a haV
  have hdb : V.card ≤ 2 * Nb.card := hdeg b hbV
  omega

/-- Clean 5-line-idea lemma: if `S ⊆ V` and every `z ∈ S` has at least `|S|` neighbors in `H` inside `V`,
then `H` has a matching covering ALL of `S`! -/
private theorem exists_matching_covering_small_S {n : ℕ} (V S : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hSV : S ⊆ V) (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (hdeg : ∀ z ∈ S, S.card ≤ (V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ S ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hnot hall
  let Nz := V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)
  have hNz_sub : Nz ⊆ Vcov M := by
    intro w hw
    obtain ⟨_, hwz, hzw⟩ := Finset.mem_filter.mp hw
    by_contra hwM
    let M' := insert ({z, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzw hMH), matching_insert_pair hMpd hzM hwM⟩
    have hnot_in : ({z, w} : Finset (Fin n)) ∉ M := fun h => hzM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- For every e ∈ M, |e ∩ Nz| ≤ |e ∩ S|!
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Nz)).card ≤ (e.filter (· ∈ S)).card := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    have hswap : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Nz → y ∈ S := by
      intro x y hxy hxNz
      by_contra hyS
      have hzx : ({z, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNz).2.2
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hz_not : z ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
        exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
      have hx_not : x ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hxf⟩ := mem_Vcov_iff.mp h
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) hxf
      let M' := insert ({z, x} : Finset (Fin n)) (M.erase {u, v})
      have hM'c : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzx ((Finset.erase_subset _ _).trans hMH)),
         matching_insert_pair hMe_pd hz_not hx_not⟩
      have hnot_in : ({z, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      have hc1 : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem he]; omega
      have hsubS : insert z (Vcov M ∩ S) ⊆ Vcov M' ∩ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwz | hw'
        · rw [hwz]
          exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
        · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
          obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
          by_cases hfe : f = {u, v}
          · rw [hfe, ← hxy] at hwf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with hwx | hwy
            · rw [hwx]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩, hwx ▸ hwS⟩
            · exact (hyS (hwy ▸ hwS)).elim
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
      have hz_not_in : z ∉ Vcov M ∩ S := fun h => hzM (Finset.mem_inter.mp h).1
      have hsc := Finset.card_le_card hsubS
      rw [Finset.card_insert_of_notMem hz_not_in] at hsc
      have hle := hMmax M' hM'c
      dsimp only [score] at hle; rw [hc1] at hle; omega
    -- Map u ↦ v, v ↦ u on {u, v} injects {u, v} ∩ Nz into {u, v} ∩ S!
    refine Finset.card_le_card_of_injOn (fun w => if w = u then v else u) ?_ ?_
    · intro w hw
      obtain ⟨hwp, hwNz⟩ := Finset.mem_filter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with hwu | hwv
      · dsimp only; rw [hwu, if_pos rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hswap u v rfl (hwu ▸ hwNz)⟩
      · dsimp only; rw [hwv, if_neg huv.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hswap v u (Finset.pair_comm v u) (hwv ▸ hwNz)⟩
    · intro w₁ h₁ w₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).1
      have h₂' := (Finset.mem_filter.mp h₂).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      dsimp only at heq
      rcases h₁' with h1u | h1v <;> rcases h₂' with h2u | h2v
      · exact h1u.trans h2u.symm
      · rw [h1u, h2v, if_pos rfl, if_neg huv.symm] at heq; exact (huv heq.symm).elim
      · rw [h1v, h2u, if_neg huv.symm, if_pos rfl] at heq; exact (huv heq).elim
      · exact h1v.trans h2v.symm
  have hsum_Nz : Nz.card = M.sum (fun e => (e.filter (· ∈ Nz)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nz)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nz)) = Nz := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNz_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nz.card = (M.biUnion (fun e => e.filter (· ∈ Nz))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nz)).card) := Finset.card_biUnion hdisj
  have hsum_S : (Vcov M ∩ S).card = M.sum (fun e => (e.filter (· ∈ S)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ S)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ S)) = Vcov M ∩ S := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter, mem_Vcov_iff]
      exact ⟨fun ⟨e, he, hwe, hwS⟩ => ⟨⟨e, he, hwe⟩, hwS⟩, fun ⟨⟨e, he, hwe⟩, hwS⟩ => ⟨e, he, hwe, hwS⟩⟩
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hle1 : Nz.card ≤ (Vcov M ∩ S).card := by
    rw [hsum_Nz, hsum_S]; exact Finset.sum_le_sum hedge
  have hle2 : (Vcov M ∩ S).card ≤ S.card - 1 := by
    have hsub : Vcov M ∩ S ⊆ S.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => hzM (heq ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hzS])
  have hd : S.card ≤ Nz.card := hdeg z hzS
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
  omega


end E19PairwiseBCollision


/- Generalized `exists_reserved_matching_gen` without the `D_b ≤ 2` hypothesis. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

set_option maxHeartbeats 1600000 in
/-- Unified reserved-matching theorem for `R2.H2` (`7 ≤ u`, `∃ x ∈ B, 2 ≤ deg_F(x)`):
Let `S_all = {y ∈ U : (hitB y = 0 ∧ |T(y)| ≥ u - 2) ∨ (hitB y = 1 ∧ |T(y)| = u - 1)}`.
Then EITHER:
(1) `∃ M ⊆ LU(B)` pairwise disjoint, disjoint from `B`, covering ALL of `S_all`, OR
(2) `U = C0 ∪ D1`, `|D1| ≥ 4`, `|B0| ≥ |D0| + 2`, and `∃ z* ∈ D1, ∃ M ⊆ H2` pairwise disjoint covering `U \ {z*}`! -/
private theorem exists_reserved_matching_gen {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card) :
    let U := U_of B
    let F := LU_of L B
    let S_all := U.filter (fun y =>
      (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
      (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1))
    (∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧ S_all ⊆ Vcov M) ∨
    (∃ z_star ∈ U, hitB_of F B z_star = 1 ∧ (D0_of F B).card + 2 ≤ (B0_of F B).card ∧
      ∃ M ⊆ H2_of L B, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ a ∈ M, Disjoint a B) ∧ U.erase z_star ⊆ Vcov M) := by
  intro U F S_all
  let H2 := H2_of L B
  have hH2_sub_F : H2 ⊆ F := Finset.filter_subset _ _
  have hH2_props : ∀ e ∈ H2, e.card = 2 ∧ e ⊆ U := by
    intro e he
    have hc2 := (Finset.mem_filter.mp he).2
    have hdisj := pair_mem_H2_disjoint he
    exact ⟨hc2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp hdisj hw)⟩
  -- Helper: non-neighbors of y ∈ S_all in H2 inside U \ {y}
  have hH2_nonnb_D1 : ∀ y ∈ U, hitB_of F B y = 1 → (T_of F y).card = U.card - 1 →
      ∃ a ∈ Fhit_of F B, y ∈ a ∧ (a ∩ U).card = 2 ∧
        ∀ w ∈ U, w ≠ y → w ∉ a → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < hitB_of F B y by omega)
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have ha2 : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    refine ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩, hya, ha2, fun w hwU hwy hwa => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c hcT
    have hca : c ≠ a := fun h => hwa (h ▸ hwc)
    have hc_disjB : Disjoint c B := by
      refine Finset.disjoint_left.mpr fun x hxc hxB => ?_
      have hc_in : c ∈ F.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty) :=
        Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩
      exact hca (Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _ hc_in _ ha)
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_C0 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 1 →
      ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT w hwU hwy
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_D0_3 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 2 →
      ∃ t ∈ F, y ∈ t ∧ t.card = 3 ∧ Disjoint t B ∧
        ∀ w ∈ U, w ≠ y → w ∉ t → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨t, htT, ht3U, htrest⟩ := T_card_eq_u_sub_two_structure hlin hcov hyU (by omega) hyT
    obtain ⟨htF, hyt⟩ := Finset.mem_filter.mp htT
    have ht_disjB : Disjoint t B := Finset.disjoint_left.mpr fun x hxt hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hyt, ⟨x, Finset.mem_inter.mpr ⟨hxt, hxB⟩⟩⟩⟩
      omega
    have htcard : t.card = 3 := by
      have hadd : (t ∩ B).card + (t ∩ U).card = t.card := block_inter_B_add_inter_U B t
      have ht3U' : (t ∩ U).card = 3 := ht3U
      have h0 : (t ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht_disjB)
      omega
    refine ⟨t, htF, hyt, htcard, ht_disjB, fun w hwU hwy hwt => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hct : c ≠ t := fun h => hwt (h ▸ hwc)
    have hc2U : (c ∩ U).card = 2 := htrest c hcT hct
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Every y ∈ S_all has at most 2 non-neighbors in U \ {y}!
  have hnonnb_le2 : ∀ y ∈ S_all, ((U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 := by
    intro y hyS
    obtain ⟨hyU, hcase⟩ := Finset.mem_filter.mp hyS
    have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
    · by_cases hTeq : (T_of F y).card = U.card - 1
      · have h0 : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw => by
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            exact not_not.mpr (hH2_nonnb_C0 y hyU hy0 hTeq w hwU hwy)
        rw [h0, Finset.card_empty]; omega
      · have hT2 : (T_of F y).card = U.card - 2 := by omega
        obtain ⟨t, _, hyt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 y hyU hy0 hT2
        have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ t.erase y := by
          intro w hw
          obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
          refine Finset.mem_erase.mpr ⟨hwy, ?_⟩
          by_contra hwt; exact hnotH (htmiss w hwU hwy hwt)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hyt, ht3])
    · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
      have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase y := by
        intro w hw
        obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
        refine Finset.mem_erase.mpr ⟨hwy, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
        by_contra hwa; exact hnotH (hamiss w hwU hwy hwa)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU⟩), ha2U]; omega)
  have hdegH2_ge : ∀ y ∈ S_all, U.card - 3 ≤ (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2)).card := by
    intro y hyS
    have hyU := (Finset.mem_filter.mp hyS).1
    have hpart := Finset.card_filter_add_card_filter_not (s := U.erase y) (fun w => ({y, w} : Finset (Fin n)) ∈ H2)
    have h1 := hnonnb_le2 y hyS
    have heq : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∈ H2) =
        U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem hyU] at hpart
    omega
  -- Take M ⊆ H2 maximizing (n + 1) * |M| + |Vcov M ∩ S_all|
  let cands : Finset (Finset (Finset (Fin n))) :=
    H2.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S_all).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H2 := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ U := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv; exact (hH2_props e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2_props e (hMH he)).1)
  by_cases hcov_all : S_all ⊆ Vcov M
  · exact Or.inl ⟨M, hMH.trans hH2_sub_F, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), hcov_all⟩
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S_all, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hcov_all hall
  have hzU : z ∈ U := (Finset.mem_filter.mp hzS).1
  -- Helper: any H2-edge between two vertices outside Vcov M contradicts maximality!
  have hno_unc_edge : ∀ a b : Fin n, a ∉ Vcov M → b ∉ Vcov M → ({a, b} : Finset (Fin n)) ∉ H2 := by
    intro a b haM hbM hab
    let M' := insert ({a, b} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hab hMH), matching_insert_pair hMpd haM hbM⟩
    have hnot_in : ({a, b} : Finset (Fin n)) ∉ M := fun h => haM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no augmenting 3-edge path a — u — v — b with a ≠ b outside Vcov M and {u, v} ∈ M!
  have hno_aug : ∀ a b u v : Fin n, a ≠ b → a ∉ Vcov M → b ∉ Vcov M →
      ({u, v} : Finset (Fin n)) ∈ M → ({a, u} : Finset (Fin n)) ∈ H2 → ({b, v} : Finset (Fin n)) ∈ H2 → False := by
    intro a b u v hab haM hbM huv hau hbv
    have huv_ne : u ≠ v := by
      have hc := (hH2_props {u, v} (hMH huv)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hnotV : ∀ w : Fin n, w = a ∨ w = b ∨ w = u ∨ w = v → w ∉ Vcov (M.erase {u, v}) := by
      intro w hw hwin
      obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      rcases hw with hwa | hwb | hwu | hwv
      · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hwa ▸ hwf⟩)
      · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hwb ▸ hwf⟩)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_self u {v}) (hwu ▸ hwf)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (hwv ▸ hwf)
    let M1 := insert ({a, u} : Finset (Fin n)) (M.erase {u, v})
    have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV u (Or.inr (Or.inr (Or.inl rfl))))
    have hub : u ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_self u {v}⟩)
    have hva : v ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    have hb_not1 : b ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
        rcases hbf with rfl | rfl; exact hab rfl; exact hub rfl
      · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
    have hv_not1 : v ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | rfl; exact hva rfl; exact huv_ne rfl
      · exact hnotV v (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hvf⟩)
    let M2 := insert ({b, v} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbv (Finset.insert_subset hau ((Finset.erase_subset _ _).trans hMH))),
       matching_insert_pair hM1pd hb_not1 hv_not1⟩
    have h1not : ({a, u} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
      hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({b, v} : Finset (Fin n)) ∉ M1 := fun h =>
      hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M2 hM2c
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, huv⟩
    have hc2 : M2.card = M.card + 1 := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem huv]; omega
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc2, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no 1-edge swap replacing {v, v'} ∈ M (with v ∉ S_all) by {z, v'}!
  have hno_swap1 : ∀ v v' : Fin n, ({v, v'} : Finset (Fin n)) ∈ M → v ∉ S_all → ({z, v'} : Finset (Fin n)) ∉ H2 := by
    intro v v' hvv' hvS hzv'
    have hMe_pd : ((M.erase {v, v'} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hz_not : z ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
      exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
    have hv'_not : v' ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      exact Finset.disjoint_left.mp (hMpd hvv' hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) hvf
    let M' := insert ({z, v'} : Finset (Fin n)) (M.erase {v, v'})
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzv' ((Finset.erase_subset _ _).trans hMH)),
       matching_insert_pair hMe_pd hz_not hv'_not⟩
    have hnot_in : ({z, v'} : Finset (Fin n)) ∉ M.erase {v, v'} := fun h =>
      hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{v, v'}, hvv'⟩
    have hc1 : M'.card = M.card := by
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem hvv']; omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M' ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
        by_cases hfe : f = {v, v'}
        · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩, hwv' ▸ hwS⟩
        · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M' hM'c
    dsimp only [score] at hle; rw [hc1] at hle; omega
  -- Helper: no 2-edge swap replacing {v, v'} ∈ M (v ∉ S_all) and {a₁, a₂} ∈ M by {v', a₁} and {z, a₂}!
  have hno_swap2 : ∀ v v' a₁ a₂ : Fin n,
      ({v, v'} : Finset (Fin n)) ∈ M → ({a₁, a₂} : Finset (Fin n)) ∈ M →
      ({v, v'} : Finset (Fin n)) ≠ {a₁, a₂} → v ∉ S_all →
      ({v', a₁} : Finset (Fin n)) ∈ H2 → ({z, a₂} : Finset (Fin n)) ∈ H2 → False := by
    intro v v' a₁ a₂ he hf hef hvS hv'a1 hza2
    have hdisj_ef : Disjoint ({v, v'} : Finset (Fin n)) {a₁, a₂} := hMpd he hf hef
    have ha12 : a₁ ≠ a₂ := by
      have hc := (hH2_props {a₁, a₂} (hMH hf)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    let M0 := (M.erase {v, v'}).erase {a₁, a₂}
    have hM0_sub : M0 ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hM0_pd : (M0 : Set (Finset (Fin n))).PairwiseDisjoint id := hMpd.subset hM0_sub
    have hnot0 : ∀ w : Fin n, w = z ∨ w = v' ∨ w = a₁ ∨ w = a₂ → w ∉ Vcov M0 := by
      intro w hw hwin
      obtain ⟨g, hg, hwg⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hgf, hg1⟩ := Finset.mem_erase.mp hg
      obtain ⟨hge, hgM⟩ := Finset.mem_erase.mp hg1
      rcases hw with hwz | hwv' | hwa1 | hwa2
      · exact hzM (mem_Vcov_iff.mpr ⟨g, hgM, hwz ▸ hwg⟩)
      · exact Finset.disjoint_left.mp (hMpd he hgM hge.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_self a₁ {a₂}) (hwa1 ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)) (hwa2 ▸ hwg)
    let M1 := insert ({v', a₁} : Finset (Fin n)) M0
    have hM1_pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hM0_pd (hnot0 v' (Or.inr (Or.inl rfl))) (hnot0 a₁ (Or.inr (Or.inr (Or.inl rfl))))
    have hzv' : z ≠ v' := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, he, h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
    have hza1 : z ≠ a₁ := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hf, h.symm ▸ Finset.mem_insert_self a₁ {a₂}⟩)
    have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp hdisj_ef (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hz_not1 : z ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, hzg⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
        rcases hzg with h1 | h2; exact hzv' h1; exact hza1 h2
      · exact hnot0 z (Or.inl rfl) (mem_Vcov_iff.mpr ⟨g, hg0, hzg⟩)
    have ha2_not1 : a₂ ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, ha2g⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha2g
        rcases ha2g with h1 | h2; exact ha2v' h1; exact ha12 h2.symm
      · exact hnot0 a₂ (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨g, hg0, ha2g⟩)
    let M2 := insert ({z, a₂} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hza2 (Finset.insert_subset hv'a1 (hM0_sub.trans hMH))),
       matching_insert_pair hM1_pd hz_not1 ha2_not1⟩
    have h1not : ({v', a₁} : Finset (Fin n)) ∉ M0 := fun h =>
      hnot0 v' (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({z, a₂} : Finset (Fin n)) ∉ M1 := fun h =>
      hz_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hf_in_er : ({a₁, a₂} : Finset (Fin n)) ∈ M.erase {v, v'} := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
    have hc2 : M2.card = M.card := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not,
        Finset.card_erase_of_mem hf_in_er, Finset.card_erase_of_mem he]
      have hMge2 : 2 ≤ M.card := by
        have hsub : ({({v, v'} : Finset (Fin n)), {a₁, a₂}} : Finset (Finset (Fin n))) ⊆ M := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl; exact he; exact hf
        exact (by rw [Finset.card_pair hef] : 2 = _).trans_le (Finset.card_le_card hsub)
      omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M2 ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨g, hgM, hwg⟩ := mem_Vcov_iff.mp hwM
        by_cases hge : g = {v, v'}
        · rw [hge] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_self _ _⟩, hwv' ▸ hwS⟩
        · by_cases hgf : g = {a₁, a₂}
          · rw [hgf] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
            rcases hwg with hwa1 | hwa2
            · rw [hwa1]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)⟩, hwa1 ▸ hwS⟩
            · rw [hwa2]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩, hwa2 ▸ hwS⟩
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨g,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge, hgM⟩⟩)), hwg⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M2 hM2c
    dsimp only [score] at hle; rw [hc2] at hle; omega
  -- Size lower bound: every H2-neighbor of z lies in Vcov M, so |Vcov M| ≥ u - 3 ≥ 4, |M| ≥ 2!
  have hNz_sub_Vcov : U.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H2) ⊆ Vcov M := by
    intro w hw
    by_contra hwM
    exact hno_unc_edge z w hzM hwM (Finset.mem_filter.mp hw).2.2
  have hVcov_ge : U.card - 3 ≤ (Vcov M).card := (hdegH2_ge z hzS).trans (Finset.card_le_card hNz_sub_Vcov)
  have hu7' : 7 ≤ U.card := hu7
  have hM_ge2 : 2 ≤ M.card := by omega
  -- CLAIM 1: z is the UNIQUE vertex of S_all outside Vcov M!
  have hS_unique : ∀ w ∈ S_all, w ≠ z → w ∈ Vcov M := by
    intro w hwS hwz
    by_contra hwM
    have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
    have hzw_not : ({z, w} : Finset (Fin n)) ∉ H2 := hno_unc_edge z w hzM hwM
    have hwz_not : ({w, z} : Finset (Fin n)) ∉ H2 := by rwa [Finset.pair_comm]
    -- Count misses of z and w on Vcov M: each edge e ∈ M has ≥ 2 misses combined!
    have hmiss_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert w ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hzw_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hwM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 z hzS; omega
    have hmiss_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert z ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase w).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz.symm, hzU⟩, hwz_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hwM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 w hwS; omega
    have hedge_m : ∀ e ∈ M, 2 ≤ (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH he)).1
      have hcard_eq2 : ∀ P : Fin n → Prop, [DecidablePred P] →
          (∀ x ∈ ({u, v} : Finset (Fin n)), P x) → (({u, v} : Finset (Fin n)).filter P).card = 2 := by
        intro P _ hall
        have heq : ({u, v} : Finset (Fin n)).filter P = {u, v} := Finset.filter_true_of_mem hall
        rw [heq, Finset.card_pair huv]
      by_cases hzu : ({z, u} : Finset (Fin n)) ∈ H2 <;> by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · have h2 : (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hwx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxv
            · exact hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv (hxu ▸ hwx)
            · exact hno_aug z w u v hwz.symm hzM hwM he hzu (hxv ▸ hwx))
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hzv⟩⟩
        have hwv : ({w, v} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w u v hwz.symm hzM hwM he hzu h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hwv⟩⟩
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hzu⟩⟩
        have hwu : ({w, u} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hwu⟩⟩
        omega
      · have h1 : (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hzx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hzu hzx; exact hzv hzx)
        omega
    have hsum_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hsum_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hge : 2 * M.card ≤ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      rw [hsum_z, hsum_w, ← Finset.sum_add_distrib]
      calc 2 * M.card = M.sum (fun _ => 2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hedge_m
    omega
  -- CLAIM 2: Either we cover S_all immediately with a 3-block t*, OR Vcov M ⊆ S_all!
  by_cases hV_sub_S : Vcov M ⊆ S_all
  · -- Now S_all = Vcov M ∪ {z} (since z is the unique vertex of S_all outside Vcov M)!
    let W_unc := U \ insert z (Vcov M)
    by_cases hW_ne : W_unc.Nonempty
    · -- Subcase 3A: W_unc ≠ ∅! Derive a contradiction!
      exfalso
      -- Every w ∈ W_unc is NOT adjacent to z in H2!
      have hW_miss : W_unc ⊆ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
        intro w hw
        obtain ⟨hwU, hwnot⟩ := Finset.mem_sdiff.mp hw
        have hwz : w ≠ z := fun h => hwnot (h ▸ Finset.mem_insert_self _ _)
        have hwM : w ∉ Vcov M := fun h => hwnot (Finset.mem_insert_of_mem h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hno_unc_edge z w hzM hwM⟩
      have hW_le2 : W_unc.card ≤ 2 := (Finset.card_le_card hW_miss).trans (hnonnb_le2 z hzS)
      by_cases hW2 : W_unc.card = 2
      · -- |W_unc| = 2: z misses BOTH w1, w2 ∈ W_unc, so z is H2-adjacent to EVERY v ∈ Vcov M!
        -- Therefore NO v ∈ Vcov M is H2-adjacent to w1 or w2!
        -- Pick ANY y ∈ Vcov M ⊆ S_all: y misses BOTH w1, w2, so y ∈ D0 \ C0 and {y, w1, w2} ∈ F,
        -- while z ∈ D0 \ C0 also has {z, w1, w2} ∈ F, violating hlin!
        obtain ⟨w₁, w₂, hw12, hWeq⟩ := Finset.card_eq_two.mp hW2
        have hw1W : w₁ ∈ W_unc := hWeq ▸ Finset.mem_insert_self _ _
        have hw2W : w₂ ∈ W_unc := hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmiss_eq : (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) = W_unc :=
          (Finset.eq_of_subset_of_card_le hW_miss (by have := hnonnb_le2 z hzS; omega)).symm
        have hz_all_V : ∀ v ∈ Vcov M, ({z, v} : Finset (Fin n)) ∈ H2 := by
          intro v hvM
          by_contra hnot
          have hv_in : v ∈ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          rw [hmiss_eq] at hv_in
          exact (Finset.mem_sdiff.mp hv_in).2 (Finset.mem_insert_of_mem hvM)
        have hno_V_W : ∀ v ∈ Vcov M, ∀ w ∈ W_unc, ({v, w} : Finset (Fin n)) ∉ H2 := by
          intro v hvM w hwW hvw
          obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
          obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ Finset.mem_insert_self _ _)
          have hwM : w ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_insert_of_mem h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with hva | hvb
          · exact hno_aug w z a b hwz hwM hzM heM (by rw [Finset.pair_comm, ← hva]; exact hvw)
              (hz_all_V b (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩))
          · exact hno_aug w z b a hwz hwM hzM (by rwa [Finset.pair_comm]) (by rw [Finset.pair_comm, ← hvb]; exact hvw)
              (hz_all_V a (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_self a {b}⟩))
        -- Now z has 2 non-neighbors w1, w2, so z ∈ D0 \ C0 and {z, w1, w2} ∈ F!
        have hz_t : ∃ t ∈ F, z ∈ t ∧ t.card = 3 ∧ w₁ ∈ t ∧ w₂ ∈ t := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact ((Finset.mem_filter.mp (hW_miss hw1W)).2 (hH2_nonnb_C0 z hzU hz0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1)).elim
            · obtain ⟨t, htF, hzt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hw1t : w₁ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (htmiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
              have hw2t : w₂ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (htmiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
              exact ⟨t, htF, hzt, ht3, hw1t, hw2t⟩
          · obtain ⟨a, _, hza, ha2U, hamiss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hw1a : w₁ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
            have hsub3 : ({z, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza, hzU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
            have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
            rw [Finset.card_insert_of_notMem (by simp [hzw1, hzw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨tz, htzF, hztz, htz3, hw1tz, hw2tz⟩ := hz_t
        -- Pick ANY y ∈ Vcov M: y ∈ S_all, y misses BOTH w1 and w2, so y also has a 3-block ty containing {y, w1, w2}!
        obtain ⟨y, hyM⟩ := Finset.card_pos.mp (show 0 < (Vcov M).card by omega)
        have hyS : y ∈ S_all := hV_sub_S hyM
        have hyU : y ∈ U := hVcov_sub hyM
        have hyw1 : y ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hyw2 : y ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hy_t : ∃ ty ∈ F, y ∈ ty ∧ ty.card = 3 ∧ w₁ ∈ ty ∧ w₂ ∈ ty := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact (hno_V_W y hyM w₁ hw1W (hH2_nonnb_C0 y hyU hy0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm)).elim
            · obtain ⟨ty, htyF, hyty, hty3, _, htymiss⟩ := hH2_nonnb_D0_3 y hyU hy0 (by omega)
              have hw1t : w₁ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (htymiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
              have hw2t : w₂ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (htymiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
              exact ⟨ty, htyF, hyty, hty3, hw1t, hw2t⟩
          · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have hw1a : w₁ ∈ a := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
            have hsub3 : ({y, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hya, hyU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨ty, htyF, hyty, hty3, hw1ty, hw2ty⟩ := hy_t
        have htzL := (Finset.mem_erase.mp (Finset.mem_filter.mp htzF).1).2
        have htyL := (Finset.mem_erase.mp (Finset.mem_filter.mp htyF).1).2
        have heq_t : tz = ty := unique_block_of_two hlin htzL htyL hw12 hw1tz hw2tz hw1ty hw2ty
        have hy_in_tz : y ∈ tz := heq_t ▸ hyty
        have hsub4 : ({z, y, w₁, w₂} : Finset (Fin n)) ⊆ tz := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hzy : z ≠ y := fun h => hzM (h ▸ hyM)
        have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
        have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
        have hc4 := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hzy, hzw1, hzw2]),
            Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc4
        omega
      · -- |W_unc| = 1, say W_unc = {w0}!
        have hW1 : W_unc.card = 1 := by have := Finset.card_pos.mpr hW_ne; omega
        obtain ⟨w₀, hWeq⟩ := Finset.card_eq_one.mp hW1
        have hw₀W : w₀ ∈ W_unc := hWeq ▸ Finset.mem_singleton_self w₀
        have hw₀U : w₀ ∈ U := (Finset.mem_sdiff.mp hw₀W).1
        have hw₀z : w₀ ≠ z := fun h => (Finset.mem_sdiff.mp hw₀W).2 (h ▸ Finset.mem_insert_self _ _)
        have hw₀M : w₀ ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_insert_of_mem h)
        -- Use x ∈ B₂: two distinct blocks a₁, a₂ ∈ T(x) are disjoint on U, so at least one avoids w₀!
        obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
        have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
        obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
        have hdisj_U : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
          have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
          exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
            (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
            (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
        obtain ⟨a, haT, hw₀_not_a⟩ : ∃ a ∈ T_of F x₀, w₀ ∉ a := by
          by_cases h1 : w₀ ∈ a₁
          · exact ⟨a₂, ha₂T, fun h2 => Finset.disjoint_left.mp hdisj_U (Finset.mem_inter.mpr ⟨h1, hw₀U⟩) (Finset.mem_inter.mpr ⟨h2, hw₀U⟩)⟩
          · exact ⟨a₁, ha₁T, h1⟩
        have haF := (Finset.mem_filter.mp haT).1
        have hx₀a := (Finset.mem_filter.mp haT).2
        have haB : (a ∩ B).Nonempty := ⟨x₀, Finset.mem_inter.mpr ⟨hx₀a, hx₀B⟩⟩
        have ha2U : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
        -- First: z ∉ a! (If z ∈ a, then hitB(z) ≥ 1 ⇒ z ∈ D₁ ⇒ a is unique Fhit at z ⇒ {z, w₀} ∈ H2, contradiction!)
        have hz_not_a : z ∉ a := by
          intro hza
          have hz_hit_pos : 0 < hitB_of F B z := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hza, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          rcases hcase with ⟨hz0, _⟩ | ⟨hz1, hzT⟩
          · omega
          · obtain ⟨a', ha'Fh, hza', _, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B z ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hza', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hza, haB⟩)
            exact hno_unc_edge z w₀ hzM hw₀M (ha'miss w₀ hw₀U hw₀z (ha'_eq ▸ hw₀_not_a))
        -- Therefore a ∩ U ⊆ Vcov M (size ≥ 2), and EVERY y ∈ a ∩ U is in D₁ and H2-adjacent to w₀!
        have haU_sub_M : a ∩ U ⊆ Vcov M := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyz : y ≠ z := fun h => hz_not_a (h ▸ hya)
          have hyw : y ≠ w₀ := fun h => hw₀_not_a (h ▸ hya)
          by_contra hyM
          have hyW : y ∈ W_unc := Finset.mem_sdiff.mpr ⟨hyU, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'; exact hyz rfl; exact hyM h'⟩
          rw [hWeq] at hyW; exact hyw (Finset.mem_singleton.mp hyW)
        have haU_adj_w0 : ∀ y ∈ a ∩ U, ({w₀, y} : Finset (Fin n)) ∈ H2 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyS : y ∈ S_all := hV_sub_S (haU_sub_M hy)
          have hy_hit_pos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨hy1, hyT⟩
          · omega
          · obtain ⟨a', ha'Fh, hya', _, ha'miss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hya', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hya, haB⟩)
            rw [Finset.pair_comm]
            exact ha'miss w₀ hw₀U (fun h => hw₀_not_a (h ▸ hya)) (ha'_eq ▸ hw₀_not_a)
        -- Every y ∈ a ∩ U has its M-partner NOT H2-adjacent to z (else aug path w₀ — y — y' — z)!
        -- But z has AT MOST ONE non-neighbor in Vcov M (since w₀ is already a non-neighbor of z)!
        -- Contradiction since |a ∩ U| ≥ 2 ⇒ ≥ 2 distinct M-partners!
        have hz_miss_le1 : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert w₀ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvw | hv'
            · rw [hvw]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀z, hw₀U⟩, hno_unc_edge z w₀ hzM hw₀M⟩
            · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hw₀M (Finset.mem_filter.mp h).1)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ U).card)
        have hpartner : ∀ y ∈ a ∩ U, ∃ p ∈ Vcov M, ({y, p} : Finset (Fin n)) ∈ M ∧ ({z, p} : Finset (Fin n)) ∉ H2 := by
          intro y hy
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp (haU_sub_M hy)
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · refine ⟨v, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, hyu.symm ▸ heM, fun hzv => ?_⟩
            exact hno_aug w₀ z u v hw₀z hw₀M hzM heM (haU_adj_w0 u (hyu ▸ hy)) hzv
          · refine ⟨u, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_self u {v}⟩, by rw [hyv, Finset.pair_comm]; exact heM, fun hzu => ?_⟩
            exact hno_aug w₀ z v u hw₀z hw₀M hzM (by rwa [Finset.pair_comm]) (haU_adj_w0 v (hyv ▸ hy)) hzu
        obtain ⟨p₁, hp₁M, he₁M, hp₁not⟩ := hpartner y₁ hy₁
        obtain ⟨p₂, hp₂M, he₂M, hp₂not⟩ := hpartner y₂ hy₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_le1 _
          (Finset.mem_filter.mpr ⟨hp₁M, hp₁not⟩) _ (Finset.mem_filter.mpr ⟨hp₂M, hp₂not⟩)
        subst hp12
        -- Since p₁ ∈ {y₁, p₁} ∈ M and p₁ ∈ {y₂, p₁} ∈ M, by pairwise-disjointness of M, {y₁, p₁} = {y₂, p₁} ⇒ y₁ = y₂!
        have heqM : ({y₁, p₁} : Finset (Fin n)) = {y₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd he₁M he₂M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hy₁_in : y₁ ∈ ({y₂, p₁} : Finset (Fin n)) := heqM ▸ Finset.mem_insert_self _ _
        have hy₁_ne_p₁ : y₁ ≠ p₁ := by
          have hc := (hH2_props {y₁, p₁} (hMH he₁M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
        exact hy12 (hy₁_in.resolve_right hy₁_ne_p₁)
    · -- Subcase 3B: W_unc = ∅, so U = insert z (Vcov M), u = 2|M| + 1 (odd), S_all = U!
      have hU_eq : U = insert z (Vcov M) := by
        ext w; constructor
        · intro hwU; by_contra hn; exact hW_ne ⟨w, Finset.mem_sdiff.mpr ⟨hwU, hn⟩⟩
        · intro hw; rcases Finset.mem_insert.mp hw with rfl | hwM; exact hzU; exact hVcov_sub hwM
      have hS_eq_U : S_all = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [hU_eq, Finset.card_insert_of_notMem hzM]
        have hsub : insert z (Vcov M) ⊆ S_all := Finset.insert_subset hzS hV_sub_S
        have hc := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hzM] at hc)
      -- Count D₁ = U \ D₀: from x₀ ∈ B₂, |D₁| ≥ 4!
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
      obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
      have hdisj_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
        have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
        exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
          (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
          (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
      have hU1_ge4 : 4 ≤ (U \ D0_of F B).card := by
        have hsub : (a₁ ∩ U) ∪ (a₂ ∩ U) ⊆ U \ D0_of F B := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy1
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₁T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁T).2, hx₀B⟩⟩⟩⟩
            omega
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy2
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₂T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂T).2, hx₀B⟩⟩⟩⟩
            omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_a12] at hc
        have h1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).2
        have h2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).2
        omega
      by_cases hD03 : ∃ y₀ ∈ D0_of F B, (T_of F y₀).card = U.card - 2
      · -- Case 3B-i: Some y₀ ∈ D0 \ C0 has a 3-block t₀ ∈ F disjoint from B!
        -- Take U' = U \ t₀ (even size u - 3 ≥ 4), apply dirac_perfect_matching to H2[U'], and add t₀!
        obtain ⟨y₀, hy₀D, hy₀T⟩ := hD03
        obtain ⟨hy₀U, hy₀0⟩ := Finset.mem_filter.mp hy₀D
        obtain ⟨t₀, ht₀F, hy₀t₀, ht₀3, ht₀_disjB, _⟩ := hH2_nonnb_D0_3 y₀ hy₀U hy₀0 hy₀T
        have ht₀_sub_U : t₀ ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp ht₀_disjB hw)
        let U' := U \ t₀
        have hU'_card : U'.card = U.card - 3 := by
          have h := Finset.card_sdiff_add_card_eq_card ht₀_sub_U
          change U'.card + t₀.card = U.card at h; omega
        have hU'_even : Even U'.card := by
          have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
          refine ⟨M.card - 1, ?_⟩; omega
        -- Every y ∈ t₀ has |T(y)| ≤ u - 2 (since t₀ has 3 points in U), so y ∈ D0 (since S_all = U)!
        -- Therefore U \ D0 ⊆ U'!
        have hU1_sub_U' : U \ D0_of F B ⊆ U' := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyU, fun hyt₀ => ?_⟩
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          have hyT_le : (T_of F y).card ≤ U.card - 2 := by
            by_contra hgt
            have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
            have hTeq : (T_of F y).card = U.card - 1 := by omega
            have h2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hTeq t₀ (Finset.mem_filter.mpr ⟨ht₀F, hyt₀⟩)
            have ht₀inter : t₀ ∩ U = t₀ := Finset.inter_eq_left.mpr ht₀_sub_U
            rw [ht₀inter, ht₀3] at h2; omega
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨_, hyT1⟩
          · exact hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)
          · omega
        let H2' := H2.filter (fun e => e ⊆ U')
        have hdirac : ∀ v ∈ U', U'.card ≤ 2 * (U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2')).card := by
          intro v hvU'
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvU').1
          have hvS : v ∈ S_all := hS_eq_U ▸ hvU
          have heq_f : U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2') =
              (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∈ H2) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, H2']
            constructor
            · rintro ⟨hwU', hwv, hwH, _⟩; exact ⟨⟨hwv, hwU'⟩, hwH⟩
            · rintro ⟨⟨hwv, hwU'⟩, hwH⟩
              refine ⟨hwU', hwv, hwH, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvU'; exact hwU'
          rw [heq_f]
          have hpart := Finset.card_filter_add_card_filter_not (s := U'.erase v) (fun w => ({v, w} : Finset (Fin n)) ∈ H2)
          rw [Finset.card_erase_of_mem hvU'] at hpart
          by_cases hu9 : 9 ≤ U.card
          · have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase v Finset.sdiff_subset))).trans (hnonnb_le2 v hvS)
            omega
          · -- U.card = 7 (since odd and ≥ 7 and < 9), so U'.card = 4!
            -- Since |U \ D0| ≥ 4 and U \ D0 ⊆ U', U' = U \ D0, so v ∈ U \ D0 ⇒ hitB v = 1 ⇒ misses ≤ 1 vertex!
            have hU7 : U.card = 7 := by
              have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
              have hu7' : 7 ≤ U.card := hu7
              omega
            have hU'4 : U'.card = 4 := by omega
            have hU'_eq : U \ D0_of F B = U' := Finset.eq_of_subset_of_card_le hU1_sub_U' (by omega)
            have hvU1 : v ∈ U \ D0_of F B := hU'_eq.symm ▸ hvU'
            have hv_hit : hitB_of F B v ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hvU1).2 (Finset.mem_filter.mpr ⟨hvU, h0⟩)
            obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hvS
            rcases hcase with ⟨hv0, _⟩ | ⟨hv1, hvT⟩
            · exact (hv_hit hv0).elim
            · obtain ⟨a, _, hva, ha2U, hamiss⟩ := hH2_nonnb_D1 v hvU hv1 hvT
              have hsub : (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase v := by
                intro w hw
                obtain ⟨hwer, hnotH⟩ := Finset.mem_filter.mp hw
                obtain ⟨hwv, hwU'⟩ := Finset.mem_erase.mp hwer
                have hwU := (Finset.mem_sdiff.mp hwU').1
                refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
                by_contra hwa; exact hnotH (hamiss w hwU hwv hwa)
              have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 :=
                (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hva, hvU⟩), ha2U])
              omega
        obtain ⟨M', hM'H, hM'pd, hM'cov⟩ := dirac_perfect_matching U' H2'
          (fun e he => ⟨(hH2_props e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) hU'_even hdirac
        have hM'H2 : M' ⊆ H2 := hM'H.trans (Finset.filter_subset _ _)
        refine Or.inl ⟨insert t₀ M', Finset.insert_subset ht₀F (hM'H2.trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro a ha b hb hne
          have hdisj_t0 : ∀ c ∈ M', Disjoint t₀ c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hM'H hc)).2 hwc)).2 hwt
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hne rfl).elim
          · exact hdisj_t0 b hb'
          · exact (hdisj_t0 a ha').symm
          · exact hM'pd ha' hb' hne
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ht₀_disjB
          · exact pair_mem_H2_disjoint (hM'H2 ha')
        · intro w hwS
          have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
          by_cases hwt : w ∈ t₀
          · exact mem_Vcov_iff.mpr ⟨t₀, Finset.mem_insert_self _ _, hwt⟩
          · obtain ⟨e, heM', hwe⟩ := mem_Vcov_iff.mp (hM'cov (Finset.mem_sdiff.mpr ⟨hwU, hwt⟩))
            exact mem_Vcov_iff.mpr ⟨e, Finset.mem_insert_of_mem heM', hwe⟩
      · -- Case 3B-ii: NO y₀ ∈ D0 has |T(y₀)| = u - 2! So U = C0 ⊔ D1!
        -- Every y ∈ U \ D0 has hitB(y) = 1 and |T(y)| = u - 1, so every a ∈ F_hit has |a ∩ U| = 2 and a ∩ U ⊆ U \ D0!
        -- Therefore 2 * |F_hit| = |U \ D0| = u - |D0| ≥ 4, so |B0| ≥ b - |F_hit| ≥ |D0| + 2!
        have hU_C0_D1 : ∀ y ∈ U, (hitB_of F B y = 0 ∧ (T_of F y).card = U.card - 1) ∨
            (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1) := by
          intro y hyU
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact Or.inl ⟨hy0, hTeq⟩
            · exact (hD03 ⟨y, Finset.mem_filter.mpr ⟨hyU, hy0⟩, by omega⟩).elim
          · exact Or.inr ⟨hy1, hyT⟩
        -- Sum of hitB on U \ D0 is EXACTLY |U \ D0| (since every y ∈ U \ D0 has hitB = 1)!
        have hhit_D1 : ∀ y ∈ U \ D0_of F B, hitB_of F B y = 1 := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          rcases hU_C0_D1 y hyU with ⟨hy0, _⟩ | ⟨hy1, _⟩
          · exact (hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)).elim
          · exact hy1
        have hFhit_le : 2 * (Fhit_of F B).card ≤ (U \ D0_of F B).card := by
          have h2 := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
          have hsum : (U \ D0_of F B).sum (hitB_of F B) = (U \ D0_of F B).card := by
            calc (U \ D0_of F B).sum (hitB_of F B)
                = (U \ D0_of F B).sum (fun _ => 1) := Finset.sum_congr rfl hhit_D1
              _ = (U \ D0_of F B).card := by simp
          exact h2.trans (le_of_eq hsum)
        have hB0_ge : (D0_of F B).card + 2 ≤ (B0_of F B).card := by
          have hFh_sum : (Fhit_of F B).card = B.sum (fun x => (T_of F x).card) := card_Fhit_eq_sum_B hB hlin
          have hx₀_notB0 : x₀ ∉ B0_of F B := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hx₀_sdiff : x₀ ∈ B \ B0_of F B := Finset.mem_sdiff.mpr ⟨hx₀B, hx₀_notB0⟩
          have hB_sdiff_le : (B \ B0_of F B).card + 1 ≤ (Fhit_of F B).card := by
            rw [hFh_sum]
            have hsub : B \ B0_of F B ⊆ B := Finset.sdiff_subset
            have hle1 : (B \ B0_of F B).sum (fun x => (T_of F x).card) ≤ B.sum (fun x => (T_of F x).card) :=
              Finset.sum_le_sum_of_subset hsub
            rw [← Finset.add_sum_erase _ _ hx₀_sdiff] at hle1
            have hrest : ((B \ B0_of F B).erase x₀).card ≤ ((B \ B0_of F B).erase x₀).sum (fun x => (T_of F x).card) := by
              calc ((B \ B0_of F B).erase x₀).card = ((B \ B0_of F B).erase x₀).sum (fun _ => 1) := by simp
                _ ≤ ((B \ B0_of F B).erase x₀).sum (fun x => (T_of F x).card) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have hxs := Finset.mem_of_mem_erase hx
                  obtain ⟨hxB, hxnot⟩ := Finset.mem_sdiff.mp hxs
                  by_contra h0; exact hxnot (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
            have her := Finset.card_erase_add_one hx₀_sdiff
            omega
          have hBpart : (B \ B0_of F B).card + (B0_of F B).card = B.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hUpart : (U \ D0_of F B).card + (D0_of F B).card = U.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hub' : U.card ≤ B.card := hub
          omega
        -- Ensure the uncovered vertex z_star is in D1 (if z ∈ C0, swap with any y ∈ U \ D0)!
        by_cases hz1 : hitB_of F B z = 1
        · refine Or.inr ⟨z, hzU, hz1, hB0_ge, M, hMH, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), ?_⟩
          intro w hw
          obtain ⟨hwz, hwU⟩ := Finset.mem_erase.mp hw
          rw [hU_eq] at hwU
          exact (Finset.mem_insert.mp hwU).resolve_left hwz
        · -- z ∈ C0! Pick any y ∈ U \ D0 (nonempty since |U \ D0| ≥ 4); y ∈ Vcov M, say {y, y'} ∈ M.
          -- Since z ∈ C0, {z, y'} ∈ H2, so M' = insert {z, y'} (M.erase {y, y'}) leaves y ∈ D1 uncovered!
          have hz0 : hitB_of F B z = 0 := by rcases hU_C0_D1 z hzU with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact (hz1 h).elim
          have hzT : (T_of F z).card = U.card - 1 := by rcases hU_C0_D1 z hzU with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          obtain ⟨y, hyU1⟩ := Finset.card_pos.mp (show 0 < (U \ D0_of F B).card by omega)
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyU1).1
          have hy1 : hitB_of F B y = 1 := hhit_D1 y hyU1
          have hyz : y ≠ z := fun h => by rw [h] at hy1; omega
          have hyM : y ∈ Vcov M := by rw [hU_eq] at hyU; exact (Finset.mem_insert.mp hyU).resolve_left hyz
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp hyM
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hswap_C0 : ∀ p : Fin n, ({y, p} : Finset (Fin n)) ∈ M →
              ∃ M' ⊆ H2, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                (∀ a ∈ M', Disjoint a B) ∧ U.erase y ⊆ Vcov M' := by
            intro p hypM
            have hpU : p ∈ U := (hH2_props {y, p} (hMH hypM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
            have hpz : p ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{y, p}, hypM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩)
            have hzpH2 : ({z, p} : Finset (Fin n)) ∈ H2 := hH2_nonnb_C0 z hzU hz0 hzT p hpU hpz
            have hMe_pd : ((M.erase {y, p} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
              hMpd.subset (Finset.erase_subset _ _)
            have hz_not : z ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
              exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
            have hp_not : p ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hpf⟩ := mem_Vcov_iff.mp h
              obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
              exact Finset.disjoint_left.mp (hMpd hypM hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self p)) hpf
            let M' := insert ({z, p} : Finset (Fin n)) (M.erase {y, p})
            refine ⟨M', Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH),
              matching_insert_pair hMe_pd hz_not hp_not, fun a ha => pair_mem_H2_disjoint (Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH) ha), ?_⟩
            intro w hw
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            by_cases hwz : w = z
            · exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, hwz ▸ Finset.mem_insert_self _ _⟩
            · have hwM : w ∈ Vcov M := by rw [hU_eq] at hwU; exact (Finset.mem_insert.mp hwU).resolve_left hwz
              obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
              by_cases hfe : f = {y, p}
              · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                rcases hwf with hwy' | hwp'
                · exact (hwy hwy').elim
                · rw [hwp']
                  exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩
              · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 v (hyu ▸ heM)
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 u (hyv ▸ (by rwa [Finset.pair_comm] : ({v, u} : Finset (Fin n)) ∈ M))
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
  · -- CLAIM 2 NEGATIVE: ∃ v ∈ Vcov M with v ∉ S_all!
    -- Show this forces z ∈ D0 \ C0 with 3-block t* = {z, v, v'} where {v, v'} ∈ M, giving Case 1 immediately!
    obtain ⟨v, hvM, hvS⟩ : ∃ v ∈ Vcov M, v ∉ S_all := by
      by_contra hall; push Not at hall; exact hV_sub_S hall
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
    obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
    have hkill : ∀ v' : Fin n, v ≠ v' → ({v, v'} : Finset (Fin n)) ∈ M →
        ∃ M' ⊆ F, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (∀ c ∈ M', Disjoint c B) ∧ S_all ⊆ Vcov M' := by
      intro v' hvv' hvv'M
      have hv'U : v' ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hvU : v ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_self v {v'})
      have hzv'_not : ({z, v'} : Finset (Fin n)) ∉ H2 := hno_swap1 v v' hvv'M hvS
      have hzv'_ne : v' ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
      have hzv_ne : v ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_self v {v'}⟩)
      -- If z is NOT H2-adjacent to v either, then z has 2 non-neighbors v, v', so z ∈ D0 \ C0 has 3-block t* = {z, v, v'}!
      by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · -- z IS H2-adjacent to v!
        exfalso
        -- First: v' ∈ S_all (else swap {v, v'} for {z, v}!)
        have hv'S : v' ∈ S_all := by
          by_contra hv'not
          exact hno_swap1 v' v (by rwa [Finset.pair_comm]) hv'not hzv
        -- Every H2-neighbor of v' in U \ {v'} must be:
        -- - NOT outside Vcov M (else aug path z — v — v' — w! Wait: for w = z, {v', z} ∉ H2 already!)
        -- - NOT in any edge f = {a₁, a₂} ∈ M \ {{v, v'}} where z is H2-adjacent to the partner of w in f (by hno_swap2)!
        -- How many vertices in Vcov M \ {v, v'} can z MISS? At most ONE (since v' is already a non-neighbor of z)!
        -- So at most ONE edge f_bad ∈ M \ {{v, v'}} contains a non-neighbor of z!
        -- Therefore every H2-neighbor of v' in U \ {v'} lies in {v} ∪ (at most 1 vertex from f_bad, namely the partner of z's non-neighbor, OR if z misses BOTH? No, z misses ≤ 1 vertex outside {v'}!)
        -- Wait: z misses at most 1 vertex p in U \ {z, v'}.
        -- So AT MOST 1 vertex in Vcov M \ {v, v'} has its M-partner NOT H2-adjacent to z (namely the M-partner of p)!
        -- Hence v' has AT MOST 2 H2-neighbors in U \ {v'} (v and the M-partner of p), contradicting deg_{H2}(v') ≥ u - 3 ≥ 4!
        have hz_miss_other : ((U.erase z).erase v' |>.filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert v' (((U.erase z).erase v').filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzv'_ne, hv'U⟩, hzv'_not⟩
            · obtain ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw'
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwer, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        let Nv' := U.filter (fun w => w ≠ v' ∧ ({v', w} : Finset (Fin n)) ∈ H2)
        have hNv'_ge4 : 4 ≤ Nv'.card := by
          have h1 : U.card - 3 ≤ Nv'.card := hdegH2_ge v' hv'S
          have hu7' : 7 ≤ U.card := hu7
          omega
        -- Every w ∈ Nv' \ {v} lies in Vcov (M.erase {v, v'}) AND its M-partner misses z!
        have hNv'_sub_Vcov : Nv'.erase v ⊆ Vcov (M.erase {v, v'}) := by
          intro w hw
          obtain ⟨hwv, hwNv'⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwU, hwv', hv'w⟩ := Finset.mem_filter.mp hwNv'
          have hwz : w ≠ z := fun h => hzv'_not (by rw [Finset.pair_comm]; exact h ▸ hv'w)
          by_contra hnot
          have hwM : w ∉ Vcov M := by
            intro h; obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp h
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl; exact hwv rfl; exact hwv' rfl
            · exact hnot (mem_Vcov_iff.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hfM⟩, hwf⟩)
          exact hno_aug z w v v' hwz.symm hzM hwM hvv'M hzv (by rwa [Finset.pair_comm])
        have hNv'_er_ge3 : 3 ≤ (Nv'.erase v).card := by
          have := Finset.card_erase_le (a := v) (s := Nv')
          by_cases h : v ∈ Nv'
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nv'.erase v).card)
        have hpartner_miss : ∀ w ∈ Nv'.erase v, ∃ p ∈ ((U.erase z).erase v').filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2),
            ({w, p} : Finset (Fin n)) ∈ M.erase {v, v'} := by
          intro w hw
          obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp (hNv'_sub_Vcov hw)
          obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
          obtain ⟨a₁, a₂, ha12, rfl⟩ := pair_eq_of_card_two (hH2_props f (hMH hfM)).1
          have hv'w : ({v', w} : Finset (Fin n)) ∈ H2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwa1 | hwa2
          · have ha2U : a₂ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            have ha2z : a₂ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩)
            have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            refine ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha2v', Finset.mem_erase.mpr ⟨ha2z, ha2U⟩⟩,
              fun hza2 => hno_swap2 v v' a₁ a₂ hvv'M hfM hfne.symm hvS (hwa1 ▸ hv'w) hza2⟩, hwa1.symm ▸ hf⟩
          · have ha1U : a₁ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_self a₁ {a₂})
            have ha1z : a₁ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_self a₁ {a₂}⟩)
            have ha1v' : a₁ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_self a₁ {a₂})
            have hfne' : ({v, v'} : Finset (Fin n)) ≠ {a₂, a₁} := by rw [Finset.pair_comm a₂ a₁]; exact hfne.symm
            have hf' : ({w, a₁} : Finset (Fin n)) ∈ M.erase {v, v'} := by rw [hwa2, Finset.pair_comm a₂ a₁]; exact hf
            refine ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha1v', Finset.mem_erase.mpr ⟨ha1z, ha1U⟩⟩,
              fun hza1 => hno_swap2 v v' a₂ a₁ hvv'M (by rwa [Finset.pair_comm]) hfne' hvS (hwa2 ▸ hv'w) hza1⟩, hf'⟩
        obtain ⟨p₁, hp₁, hf₁⟩ := hpartner_miss w₁ hw₁
        obtain ⟨p₂, hp₂, hf₂⟩ := hpartner_miss w₂ hw₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_other _ hp₁ _ hp₂
        subst hp12
        have hf1M := Finset.mem_of_mem_erase hf₁
        have hf2M := Finset.mem_of_mem_erase hf₂
        have heqf : ({w₁, p₁} : Finset (Fin n)) = {w₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd hf1M hf2M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hw1_in : w₁ ∈ ({w₂, p₁} : Finset (Fin n)) := heqf ▸ Finset.mem_insert_self _ _
        have hw1_ne_p1 : w₁ ≠ p₁ := by
          have hc := (hH2_props {w₁, p₁} (hMH hf1M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        exact hw12 (hw1_in.resolve_right hw1_ne_p1)
      · -- z misses BOTH v and v'! So z ∈ D0 \ C0 and t* = {z, v, v'} ∈ F disjoint from B!
        have ht_ex : ∃ t ∈ F, t = {z, v, v'} ∧ Disjoint t B := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact (hzv (hH2_nonnb_C0 z hzU hz0 hTeq v hvU hzv_ne)).elim
            · obtain ⟨t, htF, hzt, ht3, ht_disjB, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hvt : v ∈ t := by by_contra hn; exact hzv (htmiss v hvU hzv_ne hn)
              have hv't : v' ∈ t := by by_contra hn; exact hzv'_not (htmiss v' hv'U hzv'_ne hn)
              have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ t := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              have hteq : t = {z, v, v'} := (Finset.eq_of_subset_of_card_le hsub3 (by
                rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv']; omega)).symm
              exact ⟨t, htF, hteq, ht_disjB⟩
          · obtain ⟨a', _, hza', ha'2U, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hva' : v ∈ a' := by by_contra hn; exact hzv (ha'miss v hvU hzv_ne hn)
            have hv'a' : v' ∈ a' := by by_contra hn; exact hzv'_not (ha'miss v' hv'U hzv'_ne hn)
            have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ a' ∩ U := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza', hzU⟩
              · exact Finset.mem_inter.mpr ⟨hva', hvU⟩
              · exact Finset.mem_inter.mpr ⟨hv'a', hv'U⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv'] at hc3
            omega
        obtain ⟨t, htF, hteq, ht_disjB⟩ := ht_ex
        let M' := insert t (M.erase {v, v'})
        refine ⟨M', Finset.insert_subset htF (((Finset.erase_subset _ _).trans hMH).trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro c₁ hc₁ c₂ hc₂ hne
          have hdisj_t : ∀ c ∈ M.erase {v, v'}, Disjoint t c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => by
              rw [hteq] at hwt; simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
              obtain ⟨hcne, hcM⟩ := Finset.mem_erase.mp hc
              rcases hwt with hwz | hwv | hwv'
              · exact hzM (mem_Vcov_iff.mpr ⟨c, hcM, hwz ▸ hwc⟩)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_self v {v'}) (hwv ▸ hwc)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwc)
          rcases Finset.mem_insert.mp hc₁ with rfl | h1' <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact hdisj_t c₂ h2'
          · exact (hdisj_t c₁ h1').symm
          · exact hMpd (Finset.mem_of_mem_erase h1') (Finset.mem_of_mem_erase h2') hne
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ht_disjB
          · exact pair_mem_H2_disjoint (hMH (Finset.mem_of_mem_erase hc'))
        · intro w hwS
          by_cases hwz : w = z
          · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ hwz ▸ Finset.mem_insert_self _ _⟩
          · obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp (hS_unique w hwS hwz)
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with hva | hvb
    · exact Or.inl (hkill b (hva.trans_ne hab) (hva ▸ heM))
    · exact Or.inl (hkill a (hvb.trans_ne hab.symm) (hvb ▸ (by rwa [Finset.pair_comm] : ({b, a} : Finset (Fin n)) ∈ M)))

end E19PairwiseBCollision



/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/

open Finset
open scoped Classical

namespace E19H2R1H1

open E19PairwiseBCollision

/-- Orientation of `L(E)` from independent row preference `r₁` and column preference `r₂`
(smaller rank = more preferred). -/
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ r₁ f < r₁ e) ∨ (e.2 = f.2 ∧ r₂ f < r₂ e)

/-- Gale-Shapley kernel existence for arbitrary independent row/column ranks `r₁, r₂`. -/
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → r₁ e ≤ r₁ f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ r₂ e < r₂ f
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, h'.trans hlt⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          rcases hadj with h | h
          · have hdiff := hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
            have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · have hdiff := hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
            rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S r₁ ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

/-- Bondy-Boppana-Siegel / Galvin list edge-coloring from two independent row/column ranks `r₁, r₂`. -/
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel₂ E r₁ r₂ hr₁ hr₂ W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        let ls' : α × β → Finset γ := fun f => (ls f).erase a
        have hRls : ∀ f ∈ R, (R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card := by
          intro f hfR
          have hfT : f ∈ T := hR hfR
          have hfK : f ∉ K := (Finset.mem_sdiff.mp hfR).2
          have hfbound := hs f hfT
          by_cases ha_in : a ∈ ls f
          · have hfW : f ∈ W := Finset.mem_filter.mpr ⟨hfT, ha_in⟩
            obtain ⟨g, hgK, hdir⟩ := hkd f hfW hfK
            have hgT : g ∈ T := hKT hgK
            have hg_in_Tfilt : g ∈ T.filter (directs₂ r₁ r₂ f) := Finset.mem_filter.mpr ⟨hgT, hdir⟩
            have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ (T.filter (directs₂ r₁ r₂ f)).erase g := by
              intro u hu
              obtain ⟨huR, hud⟩ := Finset.mem_filter.mp hu
              refine Finset.mem_erase.mpr ⟨fun hug => (Finset.mem_sdiff.mp huR).2 (hug ▸ hgK),
                Finset.mem_filter.mpr ⟨hR huR, hud⟩⟩
            have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
              Finset.card_le_card hsub
            have hc2 := Finset.card_erase_add_one hg_in_Tfilt
            have hc3 := Finset.card_erase_add_one ha_in
            dsimp only [ls']; omega
          · have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ T.filter (directs₂ r₁ r₂ f) :=
              Finset.filter_subset_filter _ hR
            have hc1 := Finset.card_le_card hsub
            have hc2 : (ls' f).card = (ls f).card := by
              dsimp only [ls']; rw [Finset.erase_eq_of_notMem ha_in]
            omega
        obtain ⟨cR, hcR_mem, hcR_prop⟩ := ih R (hR.trans hTE) hRc ls' hRls
        let c : α × β → γ := fun f => if f ∈ K then a else cR f
        refine ⟨c, ?_, ?_⟩
        · intro f hfT
          by_cases hfK : f ∈ K
          · dsimp only [c]; rw [if_pos hfK]; exact (Finset.mem_filter.mp (hKW hfK)).2
          · dsimp only [c]; rw [if_neg hfK]
            exact Finset.mem_of_mem_erase (hcR_mem f (Finset.mem_sdiff.mpr ⟨hfT, hfK⟩))
        · intro f₁ hf₁ f₂ hf₂ hne hadj
          by_cases h1 : f₁ ∈ K <;> by_cases h2 : f₂ ∈ K
          · exact (hki f₁ h1 f₂ h2 hne hadj).elim
          · dsimp only [c]; rw [if_pos h1, if_neg h2]
            have hmem := hcR_mem f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩)
            exact (Finset.mem_erase.mp hmem).1.symm
          · dsimp only [c]; rw [if_neg h1, if_pos h2]
            have hmem := hcR_mem f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩)
            exact (Finset.mem_erase.mp hmem).1
          · dsimp only [c]; rw [if_neg h1, if_neg h2]
            exact hcR_prop f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩) f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩) hne hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
  exact aux E.card E Subset.rfl le_rfl lists hl

/-- Universal greedy bipartite matching: if every `p ∈ P` has `≥ P.card` neighbors in `Q`,
there is an injective map `f : P → Q` picking a neighbor for each `p ∈ P`. -/
private lemma greedy_match_into {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (P : Finset α) (Q : Finset β) (adj : α → β → Prop)
    (hdeg : ∀ p ∈ P, P.card ≤ (Q.filter (fun q => adj p q)).card) :
    ∃ f : α → β, (∀ p ∈ P, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f P := by
  classical
  have aux : ∀ (S : Finset α), S ⊆ P →
      ∃ f : α → β, (∀ p ∈ S, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      by_cases hQ : Q.Nonempty
      · obtain ⟨q0, _⟩ := hQ
        exact ⟨fun _ => q0, by simp, by simp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hQ
        by_cases hP : P.Nonempty
        · obtain ⟨p0, hp0⟩ := hP
          have h := hdeg p0 hp0
          rw [hQ, Finset.filter_empty, Finset.card_empty] at h
          have : 0 < P.card := Finset.card_pos.mpr ⟨p0, hp0⟩
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hP
          exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
    | @insert x s hx ih =>
      intro hsub
      have hsP : s ⊆ P := (Finset.subset_insert x s).trans hsub
      obtain ⟨f, hf_mem, hf_inj⟩ := ih hsP
      have hxP : x ∈ P := hsub (Finset.mem_insert_self x s)
      let used := s.image f
      have hused_lt : used.card < (Q.filter (fun q => adj x q)).card := by
        have h1 : used.card ≤ s.card := Finset.card_image_le
        have h2 : s.card + 1 = (insert x s).card := (Finset.card_insert_of_notMem hx).symm
        have h3 : (insert x s).card ≤ P.card := Finset.card_le_card hsub
        have h4 := hdeg x hxP
        omega
      have hpos : 0 < ((Q.filter (fun q => adj x q)) \ used).card := by
        have h := Finset.card_sdiff_add_card_inter (Q.filter (fun q => adj x q)) used
        have hi : ((Q.filter (fun q => adj x q)) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      obtain ⟨hqF, hq_not⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqQ, hq_adj⟩ := Finset.mem_filter.mp hqF
      refine ⟨fun p => if p = x then q else f p, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · simp [hqQ, hq_adj]
        · have hne : p ≠ x := fun h => hx (h ▸ hps)
          simp [hne, hf_mem p hps]
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp1 : p₁ ∈ insert x s := Finset.mem_coe.mp hp₁
        have hp2 : p₂ ∈ insert x s := Finset.mem_coe.mp hp₂
        rcases Finset.mem_insert.mp hp1 with h1eq | h1 <;>
        rcases Finset.mem_insert.mp hp2 with h2eq | h2
        · exact h1eq.trans h2eq.symm
        · have hne : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_pos h1eq, if_neg hne] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₂, h2, heq.symm⟩)).elim
        · have hne : p₁ ≠ x := fun h => hx (h ▸ h1)
          rw [if_neg hne, if_pos h2eq] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₁, h1, heq⟩)).elim
        · have hne1 : p₁ ≠ x := fun h => hx (h ▸ h1)
          have hne2 : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_neg hne1, if_neg hne2] at heq
          exact hf_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) heq
  exact aux P Subset.rfl


/-- Greedy coloring of a list of extra blocks `es` extending a proper coloring `d₀` of `F₀`,
provided each `e ∈ es` intersects strictly fewer than `n - 1` other blocks in `F₀ ∪ es.toFinset`. -/
private lemma greedy_color_extra_blocks {n : ℕ}
    (F₀ : Finset (Finset (Fin n))) (d₀ : Finset (Fin n) → Fin (n - 1))
    (hd₀ : ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c)
    (es : List (Finset (Fin n))) (hnd : es.Nodup) (hdisj : ∀ e ∈ es, e ∉ F₀)
    (hdeg : ∀ e ∈ es, (((F₀ ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F₀, d a = d₀ a) ∧
      (∀ a ∈ F₀ ∪ es.toFinset, ∀ c ∈ F₀ ∪ es.toFinset, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) := by
  classical
  induction es with
  | nil =>
    exact ⟨d₀, fun _ _ => rfl, by simpa using hd₀⟩
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_r : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_r : ∀ a ∈ rest, a ∉ F₀ := fun a ha => hdisj a (List.mem_cons_of_mem e ha)
    have hsub_tot : F₀ ∪ rest.toFinset ⊆ F₀ ∪ (e :: rest).toFinset :=
      Finset.union_subset_union_right (fun a ha => List.mem_toFinset.mpr
        (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hdeg_r : ∀ a ∈ rest,
        (((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty)).card < n - 1 := by
      intro a ha
      have h1 := hdeg a (List.mem_cons_of_mem e ha)
      have hsub : ((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) ⊆
          ((F₀ ∪ (e :: rest).toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) :=
        Finset.filter_subset_filter _ (Finset.erase_subset_erase a hsub_tot)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
    obtain ⟨d, hd_F0, hd_prop⟩ := ih hnd_r hdisj_r hdeg_r
    let neigh := (F₀ ∪ rest.toFinset).filter (fun a => (a ∩ e).Nonempty)
    have hneigh_sub : neigh ⊆ ((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty) := by
      intro a ha
      obtain ⟨haU, hmeet⟩ := Finset.mem_filter.mp ha
      have hae : a ≠ e := fun h => by
        rw [h] at haU
        rcases Finset.mem_union.mp haU with h1 | h2
        · exact hdisj e List.mem_cons_self h1
        · exact he_not_r (List.mem_toFinset.mp h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae, hsub_tot haU⟩, hmeet⟩
    have hforb_lt : (neigh.image d).card < (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc (neigh.image d).card ≤ neigh.card := Finset.card_image_le
        _ ≤ (((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card :=
            Finset.card_le_card hneigh_sub
        _ < n - 1 := hdeg e List.mem_cons_self
    obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp (by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image d))
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ neigh.image d).card)
    have hcol_not : col ∉ neigh.image d := (Finset.mem_sdiff.mp hcol_mem).2
    let d' (a : Finset (Fin n)) : Fin (n - 1) := if a = e then col else d a
    have he_not_F0 : e ∉ F₀ := hdisj e List.mem_cons_self
    refine ⟨d', ?_, ?_⟩
    · intro a ha
      have hae : a ≠ e := fun h => he_not_F0 (h ▸ ha)
      dsimp only [d']; rw [if_neg hae]; exact hd_F0 a ha
    · intro a ha c hc hne hmeet
      have hunion_eq : F₀ ∪ (e :: rest).toFinset = insert e (F₀ ∪ rest.toFinset) := by
        ext z; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        tauto
      rw [hunion_eq] at ha hc
      rcases Finset.mem_insert.mp ha with rfl | har <;>
      rcases Finset.mem_insert.mp hc with rfl | hcr
      · exact (hne rfl).elim
      · have hce : c ≠ a := hne.symm
        dsimp only [d']; rw [if_pos rfl, if_neg hce]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨hcr, by rwa [Finset.inter_comm]⟩, h.symm⟩)
      · have hae : a ≠ c := hne
        dsimp only [d']; rw [if_neg hae, if_pos rfl]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨har, hmeet⟩, h⟩)
      · have hae : a ≠ e := fun h => by
          rw [h] at har
          rcases Finset.mem_union.mp har with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        have hce : c ≠ e := fun h => by
          rw [h] at hcr
          rcases Finset.mem_union.mp hcr with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        dsimp only [d']; rw [if_neg hae, if_neg hce]
        exact hd_prop a har c hcr hne hmeet


end E19H2R1H1


/- Upgraded Universal `B_{≥3}`-Peeling Engine V2 (**Theorem E** + **König-Delta**):
Closes ALL THREE regimes uniformly for ANY `D_b ≥ 3` whenever `LU(b)` is `(n - 1)`-colorable:
1. `|C₀| ≤ |B₀| + |B₁| ∧ |B_{≥3}| ≤ b - u` (works for BOTH `C₀ = ∅` and `C₀ ≠ ∅`!),
2. `B₀ = ∅ ∧ |C₀| ≤ |B₁| ∧ |B_{≥3}| ≤ b - u + 1` (works for BOTH `C₀ = ∅` and `C₀ ≠ ∅`!),
3. `C₀ = ∅ ∧ B₀ = ∅ ∧ B₁ = ∅ ∧ |B_{≥3}| ≤ b - u + 2`,
plus `close_by_konig_delta_le` for arbitrary `D_b < |b|`. -/

open Finset
open scoped Classical

namespace E19H3PeelV2

open E19PairwiseBCollision E19H2R1H1


/-- Injection from `A` into `B` (with default value `d`) whenever `A.card ≤ B.card`. -/
private lemma exists_inj_fin {n : ℕ} (A B : Finset (Fin n)) (d : Fin n) (hle : A.card ≤ B.card) :
    ∃ f : Fin n → Fin n, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A := by
  classical
  let eA := A.equivFin
  let eB := B.equivFin
  refine ⟨fun a => if h : a ∈ A then (eB.symm ⟨(eA ⟨a, h⟩).val, lt_of_lt_of_le (eA ⟨a, h⟩).isLt hle⟩).1 else d,
    fun a ha => by dsimp only; rw [dif_pos ha]; exact (eB.symm _).2,
    fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
  have h1 : a₁ ∈ A := Finset.mem_coe.mp ha₁
  have h2 : a₂ ∈ A := Finset.mem_coe.mp ha₂
  dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
  have hsub : eB.symm ⟨(eA ⟨a₁, h1⟩).val, lt_of_lt_of_le (eA ⟨a₁, h1⟩).isLt hle⟩ =
      eB.symm ⟨(eA ⟨a₂, h2⟩).val, lt_of_lt_of_le (eA ⟨a₂, h2⟩).isLt hle⟩ := Subtype.ext heq
  have hfin := eB.symm.injective hsub
  have heqA : (⟨a₁, h1⟩ : ↥A) = ⟨a₂, h2⟩ := eA.injective (Fin.ext (Fin.mk.inj hfin))
  exact congrArg Subtype.val heqA


end E19H3PeelV2


/- Upgraded Universal Target B Engine V3 (`close_two_stage_konig_split` + `close_peel_exact_row_v3`):
1. `close_two_stage_konig_split`: Arbitrary-subset two-stage König-Galvin coloring on `B = B_H ∪ B_L`
   (subsumes Sharp Per-Edge König-Delta via `B_H = ∅`, plus arbitrary heavy-row peeling).
2. `close_peel_exact_row_v3`: Exact-Row `B_{≥3}`-Peeling with König-Galvin Stage 1 on `G_high`
   (lifting the greedy `|B_{≥3}| ≤ b - u + 4` barrier!) + 6-tier Stage 2 on `G_low` using exact
   per-vertex row bounds (`B₀ ≤ b'`, `B₁ ≤ b' - 1`, `B₂ ≤ b' - 2`). -/

open Finset
open scoped Classical

namespace E19H3PeelV3

open E19PairwiseBCollision E19H2R1H1 E19H3PeelV2

/-- Helper: König `K`-coloring + Galvin `color_from_two_ranks` on any bipartite edge set `E ⊆ B ×ˢ U`
with `row(E, x) ≤ K`, `col(E, y) ≤ K`, and `K ≤ (lists e).card` for all `e ∈ E`. Works for `K = 0` when `E = ∅`! -/
private lemma konig_galvin_color_bipartite {n : ℕ} (E : Finset (Fin n × Fin n)) (K : ℕ)
    (defaultColor : Fin (n - 1)) (lists : Fin n × Fin n → Finset (Fin (n - 1)))
    (hrow : ∀ x : Fin n, (E.filter (fun e => e.1 = x)).card ≤ K)
    (hcol : ∀ y : Fin n, (E.filter (fun e => e.2 = y)).card ≤ K)
    (hlist : ∀ e ∈ E, K ≤ (lists e).card) :
    ∃ c : Fin n × Fin n → Fin (n - 1),
      (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  by_cases hEe : E = ∅
  · exact ⟨fun _ => defaultColor, by simp [hEe], by simp [hEe]⟩
  have hK_pos : 1 ≤ K := by
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
    have hpos : 1 ≤ (E.filter (fun f => f.1 = e.1)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have := hrow e.1; omega
  obtain ⟨cK, hcKL, hcKR⟩ := E19AsympBlock.bipartite_edge_coloring E K hrow hcol
  let r₁ (e : Fin n × Fin n) : ℕ := if h : e ∈ E then (cK ⟨e, h⟩).val else 0
  let r₂ (e : Fin n × Fin n) : ℕ := if h : e ∈ E then (K - 1) - (cK ⟨e, h⟩).val else 0
  have hdeg : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e heE
    have hL_ge : K ≤ (lists e).card := hlist e heE
    have hout1 : (E.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ r₁ e := by
      let S := (E.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).image r₁
      have hcard_eq : S.card = (E.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card := by
        refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
        by_contra hne
        have hc : cK ⟨f₁, h1.1⟩ = cK ⟨f₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₁] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq; exact heq
        exact hcKL ⟨f₁, h1.1⟩ ⟨f₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥E → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (Finset.card_le_card (fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2)).trans (by rw [Finset.card_range])
    have hout2 : (E.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ r₂ e := by
      let S := (E.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).image r₂
      have hcard_eq : S.card = (E.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
        refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
        by_contra hne
        have hc : cK ⟨f₁, h1.1⟩ = cK ⟨f₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₂] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq
          have hlt1 := (cK ⟨f₁, h1.1⟩).isLt; have hlt2 := (cK ⟨f₂, h2.1⟩).isLt; omega
        exact hcKR ⟨f₁, h1.1⟩ ⟨f₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥E → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (Finset.card_le_card (fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2)).trans (by rw [Finset.card_range])
    have hdir_sub : E.filter (directs₂ r₁ r₂ e) ⊆
        E.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪ E.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := by
      intro f hf
      obtain ⟨hfE, hdir⟩ := Finset.mem_filter.mp hf
      rcases hdir with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfE, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfE, h2.symm, hlt⟩)
    have hdir_le := (Finset.card_le_card hdir_sub).trans (Finset.card_union_le _ _)
    have hsum_r : r₁ e + r₂ e = K - 1 := by
      dsimp only [r₁, r₂]; rw [dif_pos heE, dif_pos heE]; have := (cK ⟨e, heE⟩).isLt; omega
    omega
  exact color_from_two_ranks E r₁ r₂ defaultColor
    (fun e he f hf hne h1 heq => by
      dsimp only [r₁] at heq; rw [dif_pos he, dif_pos hf] at heq
      exact hcKL ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥E → Fin n × Fin n) h)) h1 (Fin.ext heq))
    (fun e he f hf hne h2 heq => by
      dsimp only [r₂] at heq; rw [dif_pos he, dif_pos hf] at heq
      have hlt1 := (cK ⟨e, he⟩).isLt; have hlt2 := (cK ⟨f, hf⟩).isLt
      exact hcKR ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥E → Fin n × Fin n) h)) h2 (Fin.ext (by omega)))
    lists hdeg

/-- Helper: bijection between `{e ∈ crossG L B | e.1 = x}` and `{y ∈ U_of B | ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a}`. -/
private lemma crossG_row_eq_nonhit {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ u v : Fin n, u ≠ v → ∃ a ∈ L, u ∈ a ∧ v ∈ a)
    {x : Fin n} (hxB : x ∈ B) :
    ((crossG L B).filter (fun e => e.1 = x)).card =
      ((U_of B).filter (fun y => ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a)).card := by
  classical
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    obtain ⟨heG, hx1⟩ := Finset.mem_filter.mp he
    obtain ⟨heP, hpair⟩ := Finset.mem_filter.mp heG
    have hyU : e.2 ∈ U_of B := (Finset.mem_product.mp heP).2
    refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
    rintro ⟨a, haLU, hxa, hya⟩
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have haU2 : 2 ≤ (a ∩ U_of B).card := (Finset.mem_filter.mp haLU).2
    have hxy : e.1 ≠ e.2 := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hx1.symm ▸ hxB)
    have hne_pair : a ≠ pairOf e := by
      intro heq
      have hsub : a ∩ U_of B ⊆ {e.2} := fun z hz => by
        obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
        rw [heq] at hza
        rcases Finset.mem_insert.mp hza with rfl | h2
        · exact ((Finset.mem_sdiff.mp hzU).2 (hx1.symm ▸ hxB)).elim
        · exact h2
      have h1 : (a ∩ U_of B).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    have hsub2 : pairOf e ⊆ a ∩ pairOf e := fun z hz => by
      refine Finset.mem_inter.mpr ⟨?_, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | h2
      · exact hx1 ▸ hxa
      · rw [Finset.mem_singleton.mp h2]; exact hya
    have h2 : 2 ≤ (a ∩ pairOf e).card := (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card hsub2)
    have h1 := hlin a haL (pairOf e) hpair hne_pair; omega
  · intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
  · intro y hy
    obtain ⟨hyU, hno⟩ := Finset.mem_filter.mp hy
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxB)
    obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
    have hab : a ≠ B := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hya)
    have haU_lt : (a ∩ U_of B).card < 2 := by
      by_contra hge
      exact hno ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, by omega⟩, hxa, hya⟩
    have haB_le : (a ∩ B).card ≤ 1 := hlin a haL B hB hab
    have hadd := block_inter_B_add_inter_U B a
    have ha_eq : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | h2
        · exact hxa
        · rw [Finset.mem_singleton.mp h2]; exact hya
      have hcard : a.card ≤ (pairOf (x, y)).card := by dsimp only [pairOf]; rw [Finset.card_pair hxy]; omega
      exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, ha_eq ▸ haL⟩, rfl⟩, rfl⟩

/-- Helper: bijection between `{e ∈ crossG L B | e.1 ∈ S ∧ e.2 = y}` and `{x ∈ S | ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a}` for `S ⊆ B`. -/
private lemma crossG_col_subset_eq_nonhit {n : ℕ} {L : Finset (Finset (Fin n))} {B S : Finset (Fin n)}
    (hB : B ∈ L) (hSB : S ⊆ B)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ u v : Fin n, u ≠ v → ∃ a ∈ L, u ∈ a ∧ v ∈ a)
    {y : Fin n} (hyU : y ∈ U_of B) :
    (((crossG L B).filter (fun e => e.1 ∈ S)).filter (fun e => e.2 = y)).card =
      (S.filter (fun x => ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a)).card := by
  classical
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨heS, hy2⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, hxS⟩ := Finset.mem_filter.mp heS
    obtain ⟨_, hpair⟩ := Finset.mem_filter.mp heG
    have hxB : e.1 ∈ B := hSB hxS
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    rintro ⟨a, haLU, hxa, hya⟩
    have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
    have haU2 : 2 ≤ (a ∩ U_of B).card := (Finset.mem_filter.mp haLU).2
    have hxy : e.1 ≠ e.2 := fun h => (Finset.mem_sdiff.mp hyU).2 (hy2 ▸ h ▸ hxB)
    have hne_pair : a ≠ pairOf e := by
      intro heq
      have hsub : a ∩ U_of B ⊆ {e.2} := fun z hz => by
        obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
        rw [heq] at hza
        rcases Finset.mem_insert.mp hza with rfl | h2
        · exact ((Finset.mem_sdiff.mp hzU).2 hxB).elim
        · exact h2
      have h1 : (a ∩ U_of B).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    have hsub2 : pairOf e ⊆ a ∩ pairOf e := fun z hz => by
      refine Finset.mem_inter.mpr ⟨?_, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | h2
      · exact hxa
      · rw [Finset.mem_singleton.mp h2, hy2]; exact hya
    have h2 : 2 ≤ (a ∩ pairOf e).card := (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card hsub2)
    have h1 := hlin a haL (pairOf e) hpair hne_pair; omega
  · intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
  · intro x hx
    obtain ⟨hxS, hno⟩ := Finset.mem_filter.mp hx
    have hxB : x ∈ B := hSB hxS
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxB)
    obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
    have hab : a ≠ B := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hya)
    have haU_lt : (a ∩ U_of B).card < 2 := by
      by_contra hge
      exact hno ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, by omega⟩, hxa, hya⟩
    have haB_le : (a ∩ B).card ≤ 1 := hlin a haL B hB hab
    have hadd := block_inter_B_add_inter_U B a
    have ha_eq : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | h2
        · exact hxa
        · rw [Finset.mem_singleton.mp h2]; exact hya
      have hcard : a.card ≤ (pairOf (x, y)).card := by dsimp only [pairOf]; rw [Finset.card_pair hxy]; omega
      exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, ha_eq ▸ haL⟩, hxS⟩, rfl⟩, rfl⟩

/-- Helper: `(x, y) ∈ crossG L B → ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a`. -/
private lemma crossG_mem_not_hit {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {e : Fin n × Fin n} (heG : e ∈ crossG L B) :
    ¬ ∃ a ∈ LU_of L B, e.1 ∈ a ∧ e.2 ∈ a := by
  rintro ⟨a, haLU, hxa, hya⟩
  obtain ⟨heP, hpair⟩ := Finset.mem_filter.mp heG
  have hxB : e.1 ∈ B := (Finset.mem_product.mp heP).1
  have hyU : e.2 ∈ U_of B := (Finset.mem_product.mp heP).2
  have haL : a ∈ L := Finset.mem_of_mem_erase (Finset.mem_filter.mp haLU).1
  have haU2 : 2 ≤ (a ∩ U_of B).card := (Finset.mem_filter.mp haLU).2
  have hxy : e.1 ≠ e.2 := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxB)
  have hne_pair : a ≠ pairOf e := by
    intro heq
    have hsub : a ∩ U_of B ⊆ {e.2} := fun z hz => by
      obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
      rw [heq] at hza
      rcases Finset.mem_insert.mp hza with rfl | h2
      · exact ((Finset.mem_sdiff.mp hzU).2 hxB).elim
      · exact h2
    have h1 : (a ∩ U_of B).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hsub2 : pairOf e ⊆ a ∩ pairOf e := fun z hz => by
    refine Finset.mem_inter.mpr ⟨?_, hz⟩
    rcases Finset.mem_insert.mp hz with rfl | h2
    · exact hxa
    · rw [Finset.mem_singleton.mp h2]; exact hya
  have h2 : 2 ≤ (a ∩ pairOf e).card := (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card hsub2)
  have h1 := hlin a haL (pairOf e) hpair hne_pair; omega

end E19H3PeelV3


/- Upgraded Universal Target B Engine V4 (`k_shared_color_extension_gen`, `color_Glow_6tier_shared`,
`close_peel_shared_v4`, and `color_LU_of_degenerate`):
1. `k_shared_color_extension_gen`: Generalizes `k_shared_color_extension` to arbitrary `D_b ≥ 2`
   whenever `4 ≤ |U \ C₀|` and `q_CL(u, D_b) ≤ n - 1` (requiring ZERO `5|C₀| ≤ 3u + 1` cap!).
2. `color_Glow_6tier_shared`: Upgrades 6-tier König-Galvin on `G_low` to allow `M_top` to match
   into `B₂` (`X_C := (M_top.image Prod.fst) \ (B₀ ∪ B₁)`), via:
   - Mode 1 (`|X_C| ≤ 1`): 1 color transposition on `G2` (zero extra slack required!),
   - Mode 2 (arbitrary `|X_C|`, `4 ≤ b'`): `greedy_match_into` avoiding `X_C` whenever
     `∀ x ∈ B_low, row(G0, x) ≤ b' - 3` and `|Y_full| + |X_C| ≤ b' - 2`.
3. `close_peel_shared_v4`: Unconditionally closes `|B₀| + |B₁| < |C₀|` for ALL `D_b ≥ 3`
   under Mode 1 (`|C₀| = |B₀| + |B₁| + 1`, `B₂ ≠ ∅`) and Mode 2 (arbitrary `|C₀| ≤ |B_low|`).
4. `color_LU_of_degenerate`: Direct greedy `(n - 1)`-coloring of `(n - 2)`-degenerate `LU(b)`
   for the ultra-tight `n ≤ q_CL(u, D_b)` corner (`R2.H3.R1.H4.R1.H2.R1.H3`). -/

open Finset
open scoped Classical

namespace E19H3PeelV4

open E19PairwiseBCollision E19H2R1H1 E19H3PeelV2 E19H3PeelV3

/-- Direct greedy `(n - 1)`-coloring of any `(n - 2)`-degenerate `LU(b)` (no Chang-Lawler needed!). -/
private theorem color_LU_of_degenerate {n : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter (fun c => (a ∩ c).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
  classical
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  have aux : ∀ m : ℕ, ∀ S ⊆ F, S.card ≤ m →
      ∃ d : Finset (Fin n) → Fin (n - 1),
        ∀ a ∈ S, ∀ c ∈ S, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    intro m
    induction m with
    | zero =>
      intro S _ hle
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => z0, by simp [hSe]⟩
    | succ m ih =>
      intro S hSF hle
      by_cases hSe : S = ∅
      · exact ⟨fun _ => z0, by simp [hSe]⟩
      obtain ⟨a, haS, hadeg⟩ := hdeg S hSF (Finset.nonempty_iff_ne_empty.mpr hSe)
      have her_card : (S.erase a).card ≤ m := by
        have := Finset.card_erase_add_one haS; omega
      obtain ⟨d, hd⟩ := ih (S.erase a) ((Finset.erase_subset a S).trans hSF) her_card
      let neigh := (S.erase a).filter (fun c => (a ∩ c).Nonempty)
      let used := neigh.image d
      have hused_lt : used.card < n - 1 := Finset.card_image_le.trans_lt hadeg
      have hpos : 0 < (Finset.univ \ used).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
      have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      let d' (x : Finset (Fin n)) : Fin (n - 1) := if x = a then col else d x
      refine ⟨d', fun x hx y hy hne hmeet heq => ?_⟩
      dsimp only [d'] at heq
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hne (hxa.trans hya.symm)
      · rw [if_pos hxa, if_neg hya] at heq
        exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hya, hy⟩, hxa ▸ hmeet⟩, heq.symm⟩)
      · rw [if_neg hxa, if_pos hya] at heq
        exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, by rw [Finset.inter_comm]; exact hya ▸ hmeet⟩, heq⟩)
      · rw [if_neg hxa, if_neg hya] at heq
        exact hd x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hne hmeet heq
  exact aux F.card F Subset.rfl le_rfl

set_option maxHeartbeats 1600000 in
/-- General-`D_b` `k`-shared-color extension for arbitrary `2 ≤ Db`, `4 ≤ |U \ C₀|`, `q_CL(u, Db) ≤ n - 1`,
`Y_C ⊆ C₀`, and injective `ψ : Y_C → B₂`! -/
private theorem k_shared_color_extension_gen {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (Db : ℕ) (hDb : 2 ≤ Db)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ Db)
    (hu0_ge4 : 4 ≤ (U_of B \ C0_of (LU_of L B) B).card)
    (hub : (U_of B).card ≤ B.card)
    (hq_le : (3 * (U_of B).card - 5 + 3 * min (Db - 1) (((U_of B).card - 2) / 2)) / 2 + 1 ≤ n - 1)
    (M : Finset (Finset (Fin n)))
    (hMF : M ⊆ LU_of L B) (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMd : ∀ a ∈ M, Disjoint a B) (hC0_cov : C0_of (LU_of L B) B ⊆ Vcov M)
    (Y_C : Finset (Fin n)) (hYC_sub : Y_C ⊆ C0_of (LU_of L B) B)
    (ψ : Fin n → Fin n) (hψ_B2 : ∀ y ∈ Y_C, ψ y ∈ B2_of (LU_of L B) B)
    (hψ_inj : Set.InjOn ψ Y_C) :
    let F := LU_of L B
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) ∧
      ∀ y ∈ Y_C, ∃ c : Fin (n - 1),
        c ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c ∈ ((F \ M).filter (fun a => y ∈ a)).image d := by
  classical
  intro F
  set U := U_of B
  set C0 := C0_of F B
  set U0 := U \ C0
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
  have hU0_card : U0.card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
  have hU0_ge4 : 4 ≤ U0.card := hu0_ge4
  have hYC_le_C0 : Y_C.card ≤ C0.card := Finset.card_le_card hYC_sub
  have hC0_pair_in_H2 : ∀ y ∈ C0, ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2_of L B := by
    intro y hyC w hwU hwy
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 :=
      (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
    have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Step 1: General-D_b Chang-Lawler coloring of F0 = {a ∈ F : Disjoint a C0} with q0 colors!
  let F0 := F.filter (fun a => Disjoint a C0)
  let q0 := (3 * U0.card - 5 + 3 * min (Db - 1) ((U0.card - 2) / 2)) / 2 + 1
  have hq0_add_YC : q0 + Y_C.card ≤ n - 1 := by
    have hmin_le : min (Db - 1) ((U0.card - 2) / 2) ≤ min (Db - 1) ((U.card - 2) / 2) := by omega
    dsimp only [q0]
    change (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1 ≤ n - 1 at hq_le
    omega
  have hd0_ex : ∃ d0 : Finset (Fin n) → Fin q0,
      ∀ a ∈ F0, ∀ c ∈ F0, a ≠ c → (a ∩ c).Nonempty → d0 a ≠ d0 c := by
    let V0 : Finset (Fin n) := Finset.univ \ C0
    let n0 := V0.card
    let eV : {v : Fin n // v ∈ V0} ≃ Fin n0 := Fintype.equivFinOfCardEq (by simp [n0])
    let proj (a : Finset (Fin n)) : Finset (Fin n0) := Finset.univ.filter (fun i => (eV.symm i).1 ∈ a)
    have hproj_mem : ∀ a i, i ∈ proj a ↔ (eV.symm i).1 ∈ a := fun a i => by simp [proj]
    have hproj_inter : ∀ a c, proj (a ∩ c) = proj a ∩ proj c := fun a c => by ext i; simp [hproj_mem]
    have hproj_card : ∀ a : Finset (Fin n), Disjoint a C0 → (proj a).card = a.card := by
      intro a ha
      refine Finset.card_bij (fun i _ => (eV.symm i).1)
        (fun i hi => (hproj_mem a i).mp hi)
        (fun _ _ _ _ heq => eV.symm.injective (Subtype.ext heq))
        (fun x hx => ?_)
      have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hx⟩
      exact ⟨eV ⟨x, hxV⟩, (hproj_mem a _).mpr (by simpa using hx), by simp⟩
    have hproj_inj : ∀ a c : Finset (Fin n), Disjoint a C0 → Disjoint c C0 → proj a = proj c → a = c := by
      intro a c ha hc heq
      ext x; constructor
      · intro hxa
        have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hxa⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj a := (hproj_mem a _).mpr (by simpa using hxa)
        rw [heq] at h1; simpa using (hproj_mem c _).mp h1
      · intro hxc
        have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hc hxc⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj c := (hproj_mem c _).mpr (by simpa using hxc)
        rw [← heq] at h1; simpa using (hproj_mem a _).mp h1
    have hB_disjC0 : Disjoint B C0 := Finset.disjoint_left.mpr fun x hxB hxC =>
      (mem_U_iff.mp (hC0_sub_U hxC)) hxB
    let L0 := (L.filter (fun a => Disjoint a C0)).image proj
    let B' := proj B
    have hB'L0 : B' ∈ L0 := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB_disjC0⟩, rfl⟩
    have hU'_eq : Finset.univ \ B' = proj U0 := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', U0, U, mem_U_iff]
      have hiV := (eV.symm i).2
      have hiC : (eV.symm i).1 ∉ C0 := (Finset.mem_sdiff.mp hiV).2
      tauto
    have hU'_card : (Finset.univ \ B').card = U0.card := by
      rw [hU'_eq, hproj_card U0 Finset.sdiff_disjoint]
    have hlin0 : ∀ a' ∈ L0, ∀ c' ∈ L0, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
      intro a' ha' c' hc' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcL, hcC⟩ := Finset.mem_filter.mp hc
      have hac : a ≠ c := fun h => hne (congrArg proj h)
      rw [← hproj_inter, hproj_card (a ∩ c) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)]
      exact hlin a haL c hcL hac
    have hLU0_eq : ∀ a ∈ F0, proj a ∈ (L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card) := by
      intro a ha
      obtain ⟨haF, haC⟩ := Finset.mem_filter.mp ha
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have haB := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hne' : proj a ≠ B' := fun h => haB (hproj_inj a B haC hB_disjC0 h)
      have haU_eq : a ∩ U0 = a ∩ U := by
        ext w; simp only [Finset.mem_inter, U0, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC h1⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hne', Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, haC⟩, rfl⟩⟩, ?_⟩
      rw [hU'_eq, ← hproj_inter,
        hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC), haU_eq]
      exact (Finset.mem_filter.mp haF).2
    have hdb0 : ∀ i ∈ B', (((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter
        (fun e => i ∈ e)).card ≤ (Db - 1) + 1 := by
      intro i hiB'
      have hxB : (eV.symm i).1 ∈ B := (hproj_mem B i).mp hiB'
      have hsub : ((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter (fun e => i ∈ e) ⊆
          (T_of F (eV.symm i).1).image proj := by
        intro a' ha'
        obtain ⟨ha'LU, hia'⟩ := Finset.mem_filter.mp ha'
        obtain ⟨ha'er, ha'2⟩ := Finset.mem_filter.mp ha'LU
        obtain ⟨hne', ha'L0⟩ := Finset.mem_erase.mp ha'er
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'L0
        obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
        have haB : a ≠ B := fun h => hne' (congrArg proj h)
        have h2U : 2 ≤ (a ∩ U).card := by
          rw [hU'_eq, ← hproj_inter,
            hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)] at ha'2
          exact ha'2.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩,
           (hproj_mem a i).mp hia'⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdb _ hxB))
      omega
    obtain ⟨c0_col, hc0_col⟩ := E19ChangLawler.color_LU_chang_lawler (db := Db - 1) (q := q0) L0 B' hB'L0 hlin0 hdb0
      (by rw [hU'_card]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
      (by rw [hU'_card]; dsimp only [q0]; omega)
    let zq : Fin q0 := ⟨0, by dsimp only [q0]; omega⟩
    refine ⟨fun a => if h : a ∈ F0 then c0_col ⟨proj a, hLU0_eq a h⟩ else zq, ?_⟩
    intro a ha c hc hne hmeet heq
    simp only [dif_pos ha, dif_pos hc] at heq
    have haC := (Finset.mem_filter.mp ha).2
    have hcC := (Finset.mem_filter.mp hc).2
    have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c haC hcC h)
    have hmeet' : (proj a ∩ proj c).Nonempty := by
      obtain ⟨w, hw⟩ := hmeet
      have hwa := (Finset.mem_inter.mp hw).1
      have hwc := (Finset.mem_inter.mp hw).2
      have hwV : w ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp haC hwa⟩
      exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa),
        (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
    exact hc0_col ⟨proj a, hLU0_eq a ha⟩ ⟨proj c, hLU0_eq c hc⟩
      (fun h => hne' (congrArg Subtype.val h)) hmeet' heq
  obtain ⟨d0, hd0⟩ := hd0_ex
  -- Step 2: For each y ∈ Y_C, choose a_y ∈ T(ψ y) with |U0 \ a_y| ≥ 2 and w_y ∈ U0 \ a_y with {y, w_y} ∉ M!
  have hchoice : ∀ y ∈ Y_C, ∃ a ∈ T_of F (ψ y), ∃ w ∈ U0,
      w ∉ a ∧ ({y, w} : Finset (Fin n)) ∉ M := by
    intro y hyY
    have hxB2 := hψ_B2 y hyY
    have hxB : ψ y ∈ B := (Finset.mem_filter.mp hxB2).1
    have hxT2 : (T_of F (ψ y)).card = 2 := (Finset.mem_filter.mp hxB2).2
    obtain ⟨a₁, a₂, ha12, hTeq⟩ := Finset.card_eq_two.mp hxT2
    have ha1T : a₁ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_self a₁ {a₂}
    have ha2T : a₂ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have ha1L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1T).1).1).2
    have ha2L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2T).1).1).2
    have ha1_disj_a2_U0 : Disjoint (a₁ ∩ U0) (a₂ ∩ U0) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have hwx : w ≠ ψ y := fun h => (mem_U_iff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).1) (h ▸ hxB)
      have hsub : ({ψ y, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1T).2, (Finset.mem_filter.mp ha2T).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := by
        calc 2 = ({ψ y, w} : Finset (Fin n)).card := (Finset.card_pair hwx.symm).symm
          _ ≤ (a₁ ∩ a₂).card := Finset.card_le_card hsub
      have h1 := hlin a₁ ha1L a₂ ha2L ha12; omega
    have hsum_le : (a₁ ∩ U0).card + (a₂ ∩ U0).card ≤ U0.card := by
      rw [← Finset.card_union_of_disjoint ha1_disj_a2_U0]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hex_small : ∃ a ∈ T_of F (ψ y), 2 ≤ (U0 \ (a ∩ U0)).card := by
      by_cases hle : (a₁ ∩ U0).card ≤ (a₂ ∩ U0).card
      · refine ⟨a₁, ha1T, ?_⟩
        have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := a₁) (s₂ := U0))
        omega
      · refine ⟨a₂, ha2T, ?_⟩
        have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := a₂) (s₂ := U0))
        omega
    obtain ⟨a, haT, hcand_ge2⟩ := hex_small
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (U0 \ (a ∩ U0)).card)
    have hw1U0 : w₁ ∈ U0 := (Finset.mem_sdiff.mp hw₁).1
    have hw2U0 : w₂ ∈ U0 := (Finset.mem_sdiff.mp hw₂).1
    have hw1_not : w₁ ∉ a := fun h => (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_inter.mpr ⟨h, hw1U0⟩)
    have hw2_not : w₂ ∉ a := fun h => (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_inter.mpr ⟨h, hw2U0⟩)
    by_cases hm1 : ({y, w₁} : Finset (Fin n)) ∉ M
    · exact ⟨a, haT, w₁, hw1U0, hw1_not, hm1⟩
    · push Not at hm1
      refine ⟨a, haT, w₂, hw2U0, hw2_not, fun hm2 => ?_⟩
      have hne : ({y, w₁} : Finset (Fin n)) ≠ {y, w₂} := fun heq => by
        have hmem : w₁ ∈ ({y, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | h
        · exact (Finset.mem_sdiff.mp hw1U0).2 (hYC_sub hyY)
        · exact hw12 h
      exact Finset.disjoint_left.mp (hMpd hm1 hm2 hne) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  let eYC : {y : Fin n // y ∈ Y_C} ≃ Fin Y_C.card := Fintype.equivFinOfCardEq (by simp)
  let a_of (y : Fin n) : Finset (Fin n) := if h : y ∈ Y_C then (hchoice y h).choose else ∅
  let w_of (y : Fin n) : Fin n := if h : y ∈ Y_C then (hchoice y h).choose_spec.2.choose else y
  let e_of (y : Fin n) : Finset (Fin n) := {y, w_of y}
  let c_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + (eYC ⟨y, hy⟩).val, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  have ha_of_T : ∀ y ∈ Y_C, a_of y ∈ T_of F (ψ y) := fun y hy => by
    dsimp only [a_of]; rw [dif_pos hy]; exact (hchoice y hy).choose_spec.1
  have hw_of_U0 : ∀ y ∈ Y_C, w_of y ∈ U0 := fun y hy => by
    dsimp only [w_of]; rw [dif_pos hy]; exact (hchoice y hy).choose_spec.2.choose_spec.1
  have hw_of_not_a : ∀ y ∈ Y_C, w_of y ∉ a_of y := fun y hy => by
    dsimp only [w_of, a_of]; rw [dif_pos hy, dif_pos hy]
    exact (hchoice y hy).choose_spec.2.choose_spec.2.1
  have he_of_notM : ∀ y ∈ Y_C, e_of y ∉ M := fun y hy => by
    dsimp only [e_of, w_of]; rw [dif_pos hy]
    exact (hchoice y hy).choose_spec.2.choose_spec.2.2
  have ha_of_F0 : ∀ y ∈ Y_C, a_of y ∈ F0 := by
    intro y hy
    have haT := ha_of_T y hy
    have haF := (Finset.mem_filter.mp haT).1
    have hxa := (Finset.mem_filter.mp haT).2
    have hxB := (Finset.mem_filter.mp (hψ_B2 y hy)).1
    refine Finset.mem_filter.mpr ⟨haF, Finset.disjoint_left.mpr fun z hza hzC => ?_⟩
    have h0 := (Finset.mem_filter.mp hzC).2.1
    have hpos : 0 < hitB_of F B z := Finset.card_pos.mpr
      ⟨a_of y, Finset.mem_filter.mpr ⟨haF, hza, ⟨ψ y, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
    omega
  have ha_of_notM : ∀ y ∈ Y_C, a_of y ∉ M := fun y hy hM =>
    Finset.disjoint_left.mp (hMd (a_of y) hM) (Finset.mem_filter.mp (ha_of_T y hy)).2
      (Finset.mem_filter.mp (hψ_B2 y hy)).1
  have he_of_F : ∀ y ∈ Y_C, e_of y ∈ F := by
    intro y hy
    have hwU : w_of y ∈ U := (Finset.mem_sdiff.mp (hw_of_U0 y hy)).1
    have hwy : w_of y ≠ y := fun h => (Finset.mem_sdiff.mp (hw_of_U0 y hy)).2 (h.symm ▸ hYC_sub hy)
    exact (Finset.mem_filter.mp (hC0_pair_in_H2 y (hYC_sub hy) (w_of y) hwU hwy)).1
  have he_of_notF0 : ∀ y ∈ Y_C, e_of y ∉ F0 := fun y hy h0 =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (Finset.mem_insert_self y _) (hYC_sub hy)
  have ha_of_inj : Set.InjOn a_of Y_C := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hψne : ψ y₁ ≠ ψ y₂ := fun h => hne (hψ_inj hy₁ hy₂ h)
    have h1 := ha_of_T y₁ hy₁
    have h2 := ha_of_T y₂ hy₂
    have haF := (Finset.mem_filter.mp h1).1
    have hsub : ({ψ y₁, ψ y₂} : Finset (Fin n)) ⊆ a_of y₁ ∩ B := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1⟩
      · exact Finset.mem_inter.mpr ⟨heq ▸ (Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1⟩
    have h2c : 2 ≤ (a_of y₁ ∩ B).card := by
      calc 2 = ({ψ y₁, ψ y₂} : Finset (Fin n)).card := (Finset.card_pair hψne).symm
        _ ≤ (a_of y₁ ∩ B).card := Finset.card_le_card hsub
    have h1c := LU_inter_B_le_one hB hlin haF; omega
  have he_of_inj : Set.InjOn e_of Y_C := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hmem : y₁ ∈ e_of y₂ := heq ▸ Finset.mem_insert_self y₁ _
    simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | h
    · rfl
    · exact ((Finset.mem_sdiff.mp (hw_of_U0 y₂ hy₂)).2 (h ▸ hYC_sub hy₁)).elim
  have hc_of_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), c_of y₁ h1 = c_of y₂ h2 → y₁ = y₂ := by
    intro y₁ h1 y₂ h2 heq
    have hv := congrArg Fin.val heq; dsimp only [c_of] at hv
    have hveq : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
    exact congrArg Subtype.val (eYC.injective (Fin.ext hveq))
  -- Step 3: Build proper coloring d1 on F_init = (F0 \ M) ∪ E_shared!
  let E_shared := Y_C.image e_of
  let F_init := (F0 \ M) ∪ E_shared
  have hFinit_sub : F_init ⊆ F \ M := by
    refine Finset.union_subset (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl) ?_
    intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr ⟨he_of_F y hy, he_of_notM y hy⟩
  let d1 (a : Finset (Fin n)) : Fin (n - 1) :=
    if h1 : ∃ y ∈ Y_C, a = a_of y then c_of h1.choose h1.choose_spec.1
    else if h2 : ∃ y ∈ Y_C, a = e_of y then c_of h2.choose h2.choose_spec.1
    else ⟨(d0 a).val, by have := (d0 a).isLt; omega⟩
  have hd1_a : ∀ y (hy : y ∈ Y_C), d1 (a_of y) = c_of y hy := by
    intro y hy
    have h1 : ∃ z ∈ Y_C, a_of y = a_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_pos h1]
    have heq : h1.choose = y := ha_of_inj h1.choose_spec.1 hy h1.choose_spec.2.symm
    apply Fin.ext; dsimp only [c_of]
    exact congrArg (fun t => q0 + (eYC t).val) (Subtype.ext heq)
  have hd1_e : ∀ y (hy : y ∈ Y_C), d1 (e_of y) = c_of y hy := by
    intro y hy
    have h1 : ¬ ∃ z ∈ Y_C, e_of y = a_of z := by
      rintro ⟨z, hz, heq⟩; exact he_of_notF0 y hy (heq ▸ ha_of_F0 z hz)
    have h2 : ∃ z ∈ Y_C, e_of y = e_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_pos h2]
    have heq : h2.choose = y := he_of_inj h2.choose_spec.1 hy h2.choose_spec.2.symm
    apply Fin.ext; dsimp only [c_of]
    exact congrArg (fun t => q0 + (eYC t).val) (Subtype.ext heq)
  have hd1_other : ∀ a, (¬ ∃ y ∈ Y_C, a = a_of y) → (¬ ∃ y ∈ Y_C, a = e_of y) →
      (d1 a).val = (d0 a).val := by
    intro a h1 h2; dsimp only [d1]; rw [dif_neg h1, dif_neg h2]
  have hd1_prop : ∀ a ∈ F_init, ∀ c ∈ F_init, a ≠ c → (a ∩ c).Nonempty → d1 a ≠ d1 c := by
    intro a ha c hc hne hmeet heq
    have hc_ge : ∀ y (hy : y ∈ Y_C), q0 ≤ (c_of y hy).val := fun y hy => by dsimp only [c_of]; omega
    by_cases ha_a : ∃ y ∈ Y_C, a = a_of y
    · obtain ⟨y₁, hy₁, rfl⟩ := ha_a
      rw [hd1_a y₁ hy₁] at heq
      by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
      · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
        rw [hd1_a y₂ hy₂] at heq
        exact hne (congrArg a_of (hc_of_inj y₁ hy₁ y₂ hy₂ heq))
      · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
          rw [hd1_e y₂ hy₂] at heq
          have hy12 : y₁ = y₂ := hc_of_inj y₁ hy₁ y₂ hy₂ heq
          subst hy12
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
          simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with hzy | hzw
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (ha_of_F0 y₁ hy₁)).2 hza (hzy ▸ hYC_sub hy₁)
          · exact hw_of_not_a y₁ hy₁ (hzw ▸ hza)
        · have hv := congrArg Fin.val heq
          rw [hd1_other c hc_a hc_e] at hv
          have := hc_ge y₁ hy₁; have := (d0 c).isLt; omega
    · by_cases ha_e : ∃ y ∈ Y_C, a = e_of y
      · obtain ⟨y₁, hy₁, rfl⟩ := ha_e
        rw [hd1_e y₁ hy₁] at heq
        by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
          rw [hd1_a y₂ hy₂] at heq
          have hy12 : y₁ = y₂ := hc_of_inj y₁ hy₁ y₂ hy₂ heq
          subst hy12
          obtain ⟨z, hz⟩ := hmeet
          obtain ⟨hze, hza⟩ := Finset.mem_inter.mp hz
          simp only [e_of, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with hzy | hzw
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (ha_of_F0 y₁ hy₁)).2 hza (hzy ▸ hYC_sub hy₁)
          · exact hw_of_not_a y₁ hy₁ (hzw ▸ hza)
        · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
          · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
            rw [hd1_e y₂ hy₂] at heq
            exact hne (congrArg e_of (hc_of_inj y₁ hy₁ y₂ hy₂ heq))
          · have hv := congrArg Fin.val heq
            rw [hd1_other c hc_a hc_e] at hv
            have := hc_ge y₁ hy₁; have := (d0 c).isLt; omega
      · by_cases hc_a : ∃ y ∈ Y_C, c = a_of y
        · obtain ⟨y₂, hy₂, rfl⟩ := hc_a
          rw [hd1_a y₂ hy₂] at heq
          have hv := congrArg Fin.val heq
          rw [hd1_other a ha_a ha_e] at hv
          have := hc_ge y₂ hy₂; have := (d0 a).isLt; omega
        · by_cases hc_e : ∃ y ∈ Y_C, c = e_of y
          · obtain ⟨y₂, hy₂, rfl⟩ := hc_e
            rw [hd1_e y₂ hy₂] at heq
            have hv := congrArg Fin.val heq
            rw [hd1_other a ha_a ha_e] at hv
            have := hc_ge y₂ hy₂; have := (d0 a).isLt; omega
          · have ha0 : a ∈ F0 := by
              rcases Finset.mem_union.mp ha with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).1
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact (ha_e ⟨y, hy, rfl⟩).elim
            have hc0 : c ∈ F0 := by
              rcases Finset.mem_union.mp hc with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).1
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact (hc_e ⟨y, hy, rfl⟩).elim
            have hv := congrArg Fin.val heq
            rw [hd1_other a ha_a ha_e, hd1_other c hc_a hc_e] at hv
            exact hd0 a ha0 c hc0 hne hmeet (Fin.ext hv)
  -- Step 4: Greedily color all remaining blocks in (F \ M) \ F_init!
  let rem := (F \ M) \ F_init
  let es := rem.toList
  have hes_nd : es.Nodup := Finset.nodup_toList rem
  have hes_toFinset : es.toFinset = rem := by ext a; simp [es]
  have hunion_FM : F_init ∪ es.toFinset = F \ M := by
    rw [hes_toFinset]; exact Finset.union_sdiff_of_subset hFinit_sub
  have hdeg_rem : ∀ e ∈ es,
      (((F_init ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1 := by
    intro e he
    rw [hunion_FM]
    have he_rem : e ∈ rem := Finset.mem_toList.mp he
    have heFM : e ∈ F \ M := (Finset.mem_sdiff.mp he_rem).1
    have heF : e ∈ F := (Finset.mem_sdiff.mp heFM).1
    have he_notM : e ∉ M := (Finset.mem_sdiff.mp heFM).2
    have he_notF0 : e ∉ F0 := fun h0 =>
      (Finset.mem_sdiff.mp he_rem).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, he_notM⟩))
    have hmeetC0 : ¬ Disjoint e C0 := fun hd => he_notF0 (Finset.mem_filter.mpr ⟨heF, hd⟩)
    rw [Finset.not_disjoint_iff] at hmeetC0
    obtain ⟨y, hye, hyC⟩ := hmeetC0
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    have he2U : (e ∩ U).card = 2 :=
      (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT e (Finset.mem_filter.mpr ⟨heF, hye⟩)
    have he_disjB : Disjoint e B := Finset.disjoint_left.mpr fun x hxe hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨heF, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxB⟩⟩⟩⟩
      omega
    have hadd : (e ∩ B).card + (e ∩ U).card = e.card := block_inter_B_add_inter_U B e
    have h0B : (e ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp he_disjB)
    have he2 : e.card = 2 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (e.erase y).card = 1 by rw [Finset.card_erase_of_mem hye, he2])
    have hwm := Finset.mem_erase.mp (hw.symm ▸ Finset.mem_singleton_self w)
    have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp he_disjB hwm.2)
    have heeq : e = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hye; exact hwm.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwm.1.symm, he2])).symm
    have hsub_u : ((F \ M).erase e).filter (fun a => (a ∩ e).Nonempty) ⊆
        ((F \ M).erase e).filter (fun a => y ∈ a) ∪ ((F \ M).erase e).filter (fun a => w ∈ a) := by
      intro a ha
      obtain ⟨ha1, z, hz⟩ := Finset.mem_filter.mp ha
      obtain ⟨hza, hze⟩ := Finset.mem_inter.mp hz
      rw [heeq] at hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha1, hza⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha1, hza⟩)
    obtain ⟨m, hmM, hym⟩ := mem_Vcov_iff.mp (hC0_cov hyC)
    have hmy_sub : ((F \ M).erase e).filter (fun a => y ∈ a) ⊆ ((T_of F y).erase m).erase e := by
      intro a ha
      obtain ⟨haer, hya⟩ := Finset.mem_filter.mp ha
      obtain ⟨hae, haFM⟩ := Finset.mem_erase.mp haer
      obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
      exact Finset.mem_erase.mpr ⟨hae, Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩⟩
    have hmTy : m ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
    have heTy : e ∈ (T_of F y).erase m :=
      Finset.mem_erase.mpr ⟨fun h => he_notM (h ▸ hmM), Finset.mem_filter.mpr ⟨heF, hye⟩⟩
    have hcy : (((F \ M).erase e).filter (fun a => y ∈ a)).card ≤ U.card - 3 := by
      have h1 := Finset.card_le_card hmy_sub
      have h2 := Finset.card_erase_add_one heTy
      have h3 := Finset.card_erase_add_one hmTy
      change (T_of F y).card = U.card - 1 at hyT
      omega
    have hmw_sub : ((F \ M).erase e).filter (fun a => w ∈ a) ⊆ (T_of F w).erase e := by
      intro a ha
      obtain ⟨haer, hwa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hae, haFM⟩ := Finset.mem_erase.mp haer
      exact Finset.mem_erase.mpr ⟨hae, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haFM).1, hwa⟩⟩
    have heTw : e ∈ T_of F w := Finset.mem_filter.mpr ⟨heF, hwm.2⟩
    have hTw_le : (T_of F w).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hwU
    have hcw : (((F \ M).erase e).filter (fun a => w ∈ a)).card ≤ U.card - 2 := by
      have h1 := Finset.card_le_card hmw_sub
      have h2 := Finset.card_erase_add_one heTw
      omega
    have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨d, hd_init, hd_prop⟩ := greedy_color_extra_blocks F_init d1 hd1_prop es hes_nd
    (fun e he => (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2) hdeg_rem
  rw [hunion_FM] at hd_prop
  refine ⟨d, hd_prop, ?_⟩
  intro y hy
  refine ⟨c_of y hy, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨a_of y, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (ha_of_T y hy)).1, ha_of_notM y hy⟩,
       (Finset.mem_filter.mp (ha_of_T y hy)).2⟩, ?_⟩
    rw [hd_init (a_of y) (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha_of_F0 y hy, ha_of_notM y hy⟩)),
        hd1_a y hy]
  · refine Finset.mem_image.mpr ⟨e_of y, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨he_of_F y hy, he_of_notM y hy⟩, Finset.mem_insert_self y _⟩, ?_⟩
    rw [hd_init (e_of y) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)),
        hd1_e y hy]

set_option maxHeartbeats 1800000 in
/-- Upgraded 6-tier König-Galvin theorem on `G_low` allowing `M_top` to match into `B₂` (`X_C := (M_top.image Prod.fst) \ (B₀ ∪ B₁)`):
- Mode 1 (`X_C.card ≤ 1`): 1 color transposition avoids color `b' - 3` on `X_C`, zero extra slack!
- Mode 2 (`4 ≤ b'`, `row(G0, x) ≤ b' - 3` everywhere, `|Y_full| + |X_C| ≤ b' - 2`): `greedy_match_into`
  extracts a color-`(b' - 3)` matching avoiding `X_C`, closing arbitrary `|X_C| ≥ 2`! -/
private theorem color_Glow_6tier_shared {n : ℕ} (B_low U B₀ B₁ D0_eff W1_eff : Finset (Fin n))
    (G_low M_top : Finset (Fin n × Fin n)) (b' : ℕ) (hb' : 3 ≤ b')
    (defaultColor : Fin (n - 1)) (lists : Fin n × Fin n → Finset (Fin (n - 1)))
    (hGlow_sub : G_low ⊆ B_low ×ˢ U)
    (_hMtop_sub : M_top ⊆ G_low)
    (hMtop_match : isMatching M_top)
    (hMtop_props : ∀ e ∈ M_top, e.1 ∈ B_low ∧ b' ≤ (lists e).card)
    (hB01_disj : Disjoint B₀ B₁)
    (hrow_all : ∀ x ∈ B_low, ((G_low \ M_top).filter (fun e => e.1 = x)).card ≤ b')
    (hrow_B0_top : ∀ e ∈ M_top, e.1 ∈ B₀ → ((G_low \ M_top).filter (fun f => f.1 = e.1)).card ≤ b' - 1)
    (hrow_B1 : ∀ x ∈ B₁, ((G_low \ M_top).filter (fun e => e.1 = x)).card ≤ b' - 1)
    (hrow_B1_top : ∀ e ∈ M_top, e.1 ∈ B₁ → ((G_low \ M_top).filter (fun f => f.1 = e.1)).card ≤ b' - 2)
    (hrow_B2 : ∀ x ∈ B_low \ (B₀ ∪ B₁), ((G_low \ M_top).filter (fun e => e.1 = x)).card ≤ b' - 2)
    (hrow_B2_top : ∀ e ∈ M_top, e.1 ∉ B₀ ∪ B₁ → ((G_low \ M_top).filter (fun f => f.1 = e.1)).card ≤ b' - 3)
    (hcol_all : ∀ y ∈ U, ((G_low \ M_top).filter (fun e => e.2 = y)).card ≤ b')
    (hcol_nonD0 : ∀ y ∈ U \ D0_eff, ((G_low \ M_top).filter (fun e => e.2 = y)).card ≤ b' - 1)
    (hcol_rest : ∀ y ∈ U \ (D0_eff ∪ W1_eff), ((G_low \ M_top).filter (fun e => e.2 = y)).card ≤ b' - 2)
    (hcol_G_top : ∀ e ∈ M_top, (G_low.filter (fun f => f.2 = e.2)).card ≤ b')
    (hlists_B0 : ∀ e ∈ G_low \ M_top, e.1 ∈ B₀ →
      b' + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card)
    (hlists_B1 : ∀ e ∈ G_low \ M_top, e.1 ∈ B₁ →
      (b' - 1) + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card)
    (hlists_B2 : ∀ e ∈ G_low \ M_top, e.1 ∉ B₀ ∪ B₁ →
      (b' - 2) + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card)
    (hXC_mode : ((M_top.image Prod.fst) \ (B₀ ∪ B₁)).card ≤ 1 ∨
      (4 ≤ b' ∧
       (∀ x ∈ B_low, ((G_low \ M_top).filter (fun e => e.1 = x)).card ≤ b' - 3) ∧
       (U.filter (fun y => b' - 2 ≤ ((G_low \ M_top).filter (fun e => e.2 = y)).card)).card +
         ((M_top.image Prod.fst) \ (B₀ ∪ B₁)).card ≤ b' - 2)) :
    ∃ c : Fin n × Fin n → Fin (n - 1),
      (∀ e ∈ G_low, c e ∈ lists e) ∧
      ∀ e ∈ G_low, ∀ f ∈ G_low, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let G0 := G_low \ M_top
  let X_C := (M_top.image Prod.fst) \ (B₀ ∪ B₁)
  change ∀ x ∈ B_low, (G0.filter (fun e => e.1 = x)).card ≤ b' at hrow_all
  change ∀ e ∈ M_top, e.1 ∈ B₀ → (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 1 at hrow_B0_top
  change ∀ x ∈ B₁, (G0.filter (fun e => e.1 = x)).card ≤ b' - 1 at hrow_B1
  change ∀ e ∈ M_top, e.1 ∈ B₁ → (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 2 at hrow_B1_top
  change ∀ x ∈ B_low \ (B₀ ∪ B₁), (G0.filter (fun e => e.1 = x)).card ≤ b' - 2 at hrow_B2
  change ∀ e ∈ M_top, e.1 ∉ B₀ ∪ B₁ → (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 3 at hrow_B2_top
  change ∀ y ∈ U, (G0.filter (fun e => e.2 = y)).card ≤ b' at hcol_all
  change ∀ y ∈ U \ D0_eff, (G0.filter (fun e => e.2 = y)).card ≤ b' - 1 at hcol_nonD0
  change ∀ y ∈ U \ (D0_eff ∪ W1_eff), (G0.filter (fun e => e.2 = y)).card ≤ b' - 2 at hcol_rest
  change ∀ e ∈ G0, e.1 ∈ B₀ →
      b' + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card at hlists_B0
  change ∀ e ∈ G0, e.1 ∈ B₁ →
      (b' - 1) + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card at hlists_B1
  change ∀ e ∈ G0, e.1 ∉ B₀ ∪ B₁ →
      (b' - 2) + (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0) ≤ (lists e).card at hlists_B2
  have hG0_sub : G0 ⊆ B_low ×ˢ U := Finset.sdiff_subset.trans hGlow_sub
  -- Step 1: König b'-color G0, extract M0
  obtain ⟨c0, hc0L, hc0R⟩ := E19AsympBlock.bipartite_edge_coloring G0 b'
    (fun x => by
      by_cases hx : x ∈ B_low
      · exact hrow_all x hx
      · have : G0.filter (fun e => e.1 = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hx (h ▸ (Finset.mem_product.mp (hG0_sub he)).1)
        rw [this, Finset.card_empty]; omega)
    (fun y => by
      by_cases hy : y ∈ U
      · exact hcol_all y hy
      · have : G0.filter (fun e => e.2 = y) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hy (h ▸ (Finset.mem_product.mp (hG0_sub he)).2)
        rw [this, Finset.card_empty]; omega)
  let zero_b' : Fin b' := ⟨0, by omega⟩
  let M0 := G0.filter (fun e => ∃ h : e ∈ G0, c0 ⟨e, h⟩ = zero_b')
  have hM0_sub : M0 ⊆ G0 := Finset.filter_subset _ _
  have hM0_match : isMatching M0 := by
    intro e he f hf hne hadj
    obtain ⟨heG, _, he0⟩ := Finset.mem_filter.mp he
    obtain ⟨hfG, _, hf0⟩ := Finset.mem_filter.mp hf
    rcases hadj with h1 | h2
    · exact hc0L ⟨e, heG⟩ ⟨f, hfG⟩ (fun h => hne (congrArg (Subtype.val : ↥G0 → Fin n × Fin n) h)) h1 (he0.trans hf0.symm)
    · exact hc0R ⟨e, heG⟩ ⟨f, hfG⟩ (fun h => hne (congrArg (Subtype.val : ↥G0 → Fin n × Fin n) h)) h2 (he0.trans hf0.symm)
  have hM0_cov_row : ∀ x, (G0.filter (fun e => e.1 = x)).card = b' → ∃ e ∈ M0, e.1 = x := by
    intro x hdeg
    let S := (G0.filter (fun e => e.1 = x)).attach.image (fun p => c0 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
    have hinj : Function.Injective (fun p : ↥(G0.filter (fun e => e.1 = x)) => c0 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩) := by
      intro p₁ p₂ heq
      by_contra hne
      have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      exact hc0L ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hne' (congrArg (Subtype.val : ↥G0 → Fin n × Fin n) h))
        ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm) heq
    have hScard : S.card = b' := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hdeg]
    have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_univ zero_b')
    exact ⟨p.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p.2).1, (Finset.mem_filter.mp p.2).1, hp0⟩,
      (Finset.mem_filter.mp p.2).2⟩
  have hM0_cov_col : ∀ y, (G0.filter (fun e => e.2 = y)).card = b' → ∃ e ∈ M0, e.2 = y := by
    intro y hdeg
    let S := (G0.filter (fun e => e.2 = y)).attach.image (fun p => c0 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
    have hinj : Function.Injective (fun p : ↥(G0.filter (fun e => e.2 = y)) => c0 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩) := by
      intro p₁ p₂ heq
      by_contra hne
      have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      exact hc0R ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hne' (congrArg (Subtype.val : ↥G0 → Fin n × Fin n) h))
        ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm) heq
    have hScard : S.card = b' := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hdeg]
    have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_univ zero_b')
    exact ⟨p.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p.2).1, (Finset.mem_filter.mp p.2).1, hp0⟩,
      (Finset.mem_filter.mp p.2).2⟩
  let M0U := M0.filter (fun e => e.2 ∈ D0_eff)
  let M0B' := M0.filter (fun e => e.2 ∉ D0_eff ∧ e.1 ∈ B₀ ∧ ∀ f ∈ M_top, f.1 ≠ e.1)
  let G1 := G0 \ (M0U ∪ M0B')
  have hG1_sub_G0 : G1 ⊆ G0 := Finset.sdiff_subset
  have hG1_row_le : ∀ x, (G1.filter (fun e => e.1 = x)).card ≤ b' - 1 := by
    intro x
    by_cases hxB : x ∈ B_low
    · by_cases hdeg : (G0.filter (fun e => e.1 = x)).card = b'
      · have hxB0 : x ∈ B₀ := by
          by_contra hnot0
          by_cases hx1 : x ∈ B₁
          · have := hrow_B1 x hx1; omega
          · have := hrow_B2 x (Finset.mem_sdiff.mpr ⟨hxB, fun h => by
              rcases Finset.mem_union.mp h with h0 | h1; exact hnot0 h0; exact hx1 h1⟩); omega
        have hx_not_top : ∀ f ∈ M_top, f.1 ≠ x := fun f hf hfx => by
          have := hrow_B0_top f hf (hfx ▸ hxB0); rw [hfx] at this; omega
        obtain ⟨e₀, he₀M0, he₀1⟩ := hM0_cov_row x hdeg
        have he₀_in : e₀ ∈ M0U ∪ M0B' := by
          by_cases hy : e₀.2 ∈ D0_eff
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₀M0, hy⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₀M0, hy, he₀1 ▸ hxB0,
              fun f hf => he₀1 ▸ hx_not_top f hf⟩)
        have hsub : G1.filter (fun e => e.1 = x) ⊆ (G0.filter (fun e => e.1 = x)).erase e₀ := fun e he => by
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨heG, he_not⟩ := Finset.mem_sdiff.mp he1
          exact Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ he₀_in), Finset.mem_filter.mpr ⟨heG, he2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM0_sub he₀M0, he₀1⟩ : e₀ ∈ G0.filter (fun e => e.1 = x))
        omega
      · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG1_sub_G0)
        have h2 := hrow_all x hxB; omega
    · have : G1.filter (fun e => e.1 = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (Finset.mem_product.mp (hG0_sub (hG1_sub_G0 he))).1)
      rw [this, Finset.card_empty]; omega
  have hG1_col_le : ∀ y, (G1.filter (fun e => e.2 = y)).card ≤ b' - 1 := by
    intro y
    by_cases hyU : y ∈ U
    · by_cases hdeg : (G0.filter (fun e => e.2 = y)).card = b'
      · have hyD0 : y ∈ D0_eff := by
          by_contra hnot; have := hcol_nonD0 y (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩); omega
        obtain ⟨e₀, he₀M0, he₀2⟩ := hM0_cov_col y hdeg
        have he₀_in : e₀ ∈ M0U ∪ M0B' := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₀M0, he₀2 ▸ hyD0⟩)
        have hsub : G1.filter (fun e => e.2 = y) ⊆ (G0.filter (fun e => e.2 = y)).erase e₀ := fun e he => by
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨heG, he_not⟩ := Finset.mem_sdiff.mp he1
          exact Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ he₀_in), Finset.mem_filter.mpr ⟨heG, he2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM0_sub he₀M0, he₀2⟩ : e₀ ∈ G0.filter (fun e => e.2 = y))
        omega
      · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.2 = y) hG1_sub_G0)
        have h2 := hcol_all y hyU; omega
    · have : G1.filter (fun e => e.2 = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hyU (h ▸ (Finset.mem_product.mp (hG0_sub (hG1_sub_G0 he))).2)
      rw [this, Finset.card_empty]; omega
  -- Step 2: König (b' - 1)-color G1, extract M1
  obtain ⟨c1, hc1L, hc1R⟩ := E19AsympBlock.bipartite_edge_coloring G1 (b' - 1) hG1_row_le hG1_col_le
  let zero_b1 : Fin (b' - 1) := ⟨0, by omega⟩
  let M1 := G1.filter (fun e => ∃ h : e ∈ G1, c1 ⟨e, h⟩ = zero_b1)
  have hM1_sub : M1 ⊆ G1 := Finset.filter_subset _ _
  have hM1_match : isMatching M1 := by
    intro e he f hf hne hadj
    obtain ⟨heG, _, he0⟩ := Finset.mem_filter.mp he
    obtain ⟨hfG, _, hf0⟩ := Finset.mem_filter.mp hf
    rcases hadj with h1 | h2
    · exact hc1L ⟨e, heG⟩ ⟨f, hfG⟩ (fun h => hne (congrArg (Subtype.val : ↥G1 → Fin n × Fin n) h)) h1 (he0.trans hf0.symm)
    · exact hc1R ⟨e, heG⟩ ⟨f, hfG⟩ (fun h => hne (congrArg (Subtype.val : ↥G1 → Fin n × Fin n) h)) h2 (he0.trans hf0.symm)
  have hM1_cov_row : ∀ x, (G1.filter (fun e => e.1 = x)).card = b' - 1 → ∃ e ∈ M1, e.1 = x := by
    intro x hdeg
    let S := (G1.filter (fun e => e.1 = x)).attach.image (fun p => c1 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
    have hinj : Function.Injective (fun p : ↥(G1.filter (fun e => e.1 = x)) => c1 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩) := by
      intro p₁ p₂ heq
      by_contra hne
      have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      exact hc1L ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hne' (congrArg (Subtype.val : ↥G1 → Fin n × Fin n) h))
        ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm) heq
    have hScard : S.card = b' - 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hdeg]
    have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_univ zero_b1)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p.2).1, (Finset.mem_filter.mp p.2).1, hp0⟩,
      (Finset.mem_filter.mp p.2).2⟩
  have hM1_cov_col : ∀ y, (G1.filter (fun e => e.2 = y)).card = b' - 1 → ∃ e ∈ M1, e.2 = y := by
    intro y hdeg
    let S := (G1.filter (fun e => e.2 = y)).attach.image (fun p => c1 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
    have hinj : Function.Injective (fun p : ↥(G1.filter (fun e => e.2 = y)) => c1 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩) := by
      intro p₁ p₂ heq
      by_contra hne
      have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      exact hc1R ⟨p₁.1, (Finset.mem_filter.mp p₁.2).1⟩ ⟨p₂.1, (Finset.mem_filter.mp p₂.2).1⟩
        (fun h => hne' (congrArg (Subtype.val : ↥G1 → Fin n × Fin n) h))
        ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm) heq
    have hScard : S.card = b' - 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hdeg]
    have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp (hSeq ▸ Finset.mem_univ zero_b1)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p.2).1, (Finset.mem_filter.mp p.2).1, hp0⟩,
      (Finset.mem_filter.mp p.2).2⟩
  let M1U := M1.filter (fun e => e.2 ∈ D0_eff ∪ W1_eff)
  let M1B := M1.filter (fun e => e.2 ∉ D0_eff ∪ W1_eff ∧ (e.1 ∈ B₀ ∨ (e.1 ∈ B₁ ∧ ∀ f ∈ M_top, f.1 ≠ e.1)))
  let G2 := G1 \ (M1U ∪ M1B)
  have hG2_sub_G1 : G2 ⊆ G1 := Finset.sdiff_subset
  have hG2_sub_G0 : G2 ⊆ G0 := hG2_sub_G1.trans hG1_sub_G0
  have hG2_row_le : ∀ x, (G2.filter (fun e => e.1 = x)).card ≤ b' - 2 := by
    intro x
    by_cases hxB : x ∈ B_low
    · by_cases hdeg : (G1.filter (fun e => e.1 = x)).card = b' - 1
      · have hxG0 : b' - 1 ≤ (G0.filter (fun e => e.1 = x)).card :=
          hdeg ▸ Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG1_sub_G0)
        have hx01 : x ∈ B₀ ∨ (x ∈ B₁ ∧ ∀ f ∈ M_top, f.1 ≠ x) := by
          by_cases hx0 : x ∈ B₀
          · exact Or.inl hx0
          · by_cases hx1 : x ∈ B₁
            · refine Or.inr ⟨hx1, fun f hf hfx => ?_⟩
              have := hrow_B1_top f hf (hfx ▸ hx1); rw [hfx] at this; omega
            · have := hrow_B2 x (Finset.mem_sdiff.mpr ⟨hxB, fun h => by
                rcases Finset.mem_union.mp h with h0 | h1; exact hx0 h0; exact hx1 h1⟩); omega
        obtain ⟨e₀, he₀M1, he₀1⟩ := hM1_cov_row x hdeg
        have he₀_in : e₀ ∈ M1U ∪ M1B := by
          by_cases hy : e₀.2 ∈ D0_eff ∪ W1_eff
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₀M1, hy⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₀M1, hy, he₀1.symm ▸ hx01⟩)
        have hsub : G2.filter (fun e => e.1 = x) ⊆ (G1.filter (fun e => e.1 = x)).erase e₀ := fun e he => by
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨heG, he_not⟩ := Finset.mem_sdiff.mp he1
          exact Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ he₀_in), Finset.mem_filter.mpr ⟨heG, he2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM1_sub he₀M1, he₀1⟩ : e₀ ∈ G1.filter (fun e => e.1 = x))
        omega
      · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG2_sub_G1)
        have h2 := hG1_row_le x; omega
    · have : G2.filter (fun e => e.1 = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (Finset.mem_product.mp (hG0_sub (hG2_sub_G0 he))).1)
      rw [this, Finset.card_empty]; omega
  have hG2_col_le : ∀ y, (G2.filter (fun e => e.2 = y)).card ≤ b' - 2 := by
    intro y
    by_cases hyU : y ∈ U
    · by_cases hdeg : (G1.filter (fun e => e.2 = y)).card = b' - 1
      · have hyDW : y ∈ D0_eff ∪ W1_eff := by
          by_contra hnot
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.2 = y) hG1_sub_G0)
          have h2 := hcol_rest y (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩); omega
        obtain ⟨e₀, he₀M1, he₀2⟩ := hM1_cov_col y hdeg
        have he₀_in : e₀ ∈ M1U ∪ M1B := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₀M1, he₀2 ▸ hyDW⟩)
        have hsub : G2.filter (fun e => e.2 = y) ⊆ (G1.filter (fun e => e.2 = y)).erase e₀ := fun e he => by
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨heG, he_not⟩ := Finset.mem_sdiff.mp he1
          exact Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ he₀_in), Finset.mem_filter.mpr ⟨heG, he2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM1_sub he₀M1, he₀2⟩ : e₀ ∈ G1.filter (fun e => e.2 = y))
        omega
      · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.2 = y) hG2_sub_G1)
        have h2 := hG1_col_le y; omega
    · have : G2.filter (fun e => e.2 = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hyU (h ▸ (Finset.mem_product.mp (hG0_sub (hG2_sub_G0 he))).2)
      rw [this, Finset.card_empty]; omega
  -- Step 3: Build a proper (b' - 2)-coloring c2_val of G2 that AVOIDS color (b' - 3) on all rows x ∈ X_C!
  have hc2_ex : ∃ c2_val : Fin n × Fin n → ℕ,
      (∀ e ∈ G2, c2_val e < b' - 2) ∧
      (∀ e ∈ G2, e.1 ∈ X_C → c2_val e < b' - 3) ∧
      (∀ e ∈ G2, ∀ f ∈ G2, e ≠ f → adjacent e f → c2_val e ≠ c2_val f) := by
    rcases hXC_mode with hXC_le1 | ⟨hb'4, hG0_row_le3, hYfull_le⟩
    · -- Mode 1: |X_C| ≤ 1 -> König (b' - 2)-color G2, then swap one missed color on x₀ with (b' - 3)!
      obtain ⟨c2, hc2L, hc2R⟩ := E19AsympBlock.bipartite_edge_coloring G2 (b' - 2) hG2_row_le hG2_col_le
      by_cases hXCe : X_C = ∅
      · refine ⟨fun e => if h : e ∈ G2 then (c2 ⟨e, h⟩).val else 0,
          fun e he => by dsimp only; rw [dif_pos he]; exact (c2 ⟨e, he⟩).isLt,
          fun e _ hx => by rw [hXCe] at hx; exact (Finset.notMem_empty _ hx).elim,
          fun e he f hf hne hadj heq => ?_⟩
        dsimp only at heq; rw [dif_pos he, dif_pos hf] at heq
        rcases hadj with h1 | h2
        · exact hc2L ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥G2 → Fin n × Fin n) h)) h1 (Fin.ext heq)
        · exact hc2R ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥G2 → Fin n × Fin n) h)) h2 (Fin.ext heq)
      · have hXC1 : X_C.card = 1 := by
          change X_C.card ≤ 1 at hXC_le1
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXCe); omega
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hXC1
        have hx₀_mem : x₀ ∈ X_C := hx₀_eq ▸ Finset.mem_singleton_self x₀
        obtain ⟨hx₀_img, hx₀_not01⟩ := Finset.mem_sdiff.mp hx₀_mem
        obtain ⟨e_top, he_top_M, he_top_1⟩ := Finset.mem_image.mp hx₀_img
        have hrow_x0 : (G2.filter (fun e => e.1 = x₀)).card ≤ b' - 3 := by
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x₀) hG2_sub_G0)
          have h2 := hrow_B2_top e_top he_top_M (he_top_1.symm ▸ hx₀_not01)
          rw [he_top_1] at h2; omega
        let used_x0 : Finset (Fin (b' - 2)) :=
          (G2.filter (fun e => e.1 = x₀)).attach.image (fun p => c2 ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
        have hused_lt : used_x0.card < b' - 2 := by
          have h1 : used_x0.card ≤ (G2.filter (fun e => e.1 = x₀)).card :=
            Finset.card_image_le.trans (by rw [Finset.card_attach])
          omega
        have hpos_miss : 0 < (Finset.univ \ used_x0).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used_x0)
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨c_miss, hc_miss⟩ := Finset.card_pos.mp hpos_miss
        have hc_miss_not : c_miss ∉ used_x0 := (Finset.mem_sdiff.mp hc_miss).2
        let top_c : Fin (b' - 2) := ⟨b' - 3, by omega⟩
        let swap (k : Fin (b' - 2)) : Fin (b' - 2) :=
          if k = c_miss then top_c else if k = top_c then c_miss else k
        have hswap_inv : ∀ k, swap (swap k) = k := fun k => by
          dsimp only [swap]
          by_cases h1 : k = c_miss
          · rw [if_pos h1]; by_cases h2 : top_c = c_miss
            · rw [if_pos h2, h2, ← h1]
            · rw [if_neg h2, if_pos rfl, ← h1]
          · by_cases h2 : k = top_c
            · rw [if_neg h1, if_pos h2, if_pos rfl, ← h2]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        have hswap_inj : Function.Injective swap := Function.Involutive.injective hswap_inv
        refine ⟨fun e => if h : e ∈ G2 then (swap (c2 ⟨e, h⟩)).val else 0,
          fun e he => by dsimp only; rw [dif_pos he]; exact (swap (c2 ⟨e, he⟩)).isLt,
          fun e he hxC => ?_,
          fun e he f hf hne hadj heq => ?_⟩
        · have hx_eq : e.1 = x₀ := Finset.mem_singleton.mp (hx₀_eq ▸ hxC)
          dsimp only; rw [dif_pos he]
          have hne_miss : c2 ⟨e, he⟩ ≠ c_miss := fun h =>
            hc_miss_not (Finset.mem_image.mpr ⟨⟨e, Finset.mem_filter.mpr ⟨he, hx_eq⟩⟩, Finset.mem_attach _ _, h⟩)
          have hne_top : swap (c2 ⟨e, he⟩) ≠ top_c := by
            intro h
            have h1 : swap (c2 ⟨e, he⟩) = swap c_miss := by dsimp only [swap]; rw [if_pos rfl]; exact h
            exact hne_miss (hswap_inj h1)
          have hlt := (swap (c2 ⟨e, he⟩)).isLt
          have hne_val : (swap (c2 ⟨e, he⟩)).val ≠ b' - 3 := fun hv => hne_top (Fin.ext hv)
          omega
        · dsimp only at heq; rw [dif_pos he, dif_pos hf] at heq
          have hce : c2 ⟨e, he⟩ = c2 ⟨f, hf⟩ := hswap_inj (Fin.ext heq)
          rcases hadj with h1 | h2
          · exact hc2L ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥G2 → Fin n × Fin n) h)) h1 hce
          · exact hc2R ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg (Subtype.val : ↥G2 → Fin n × Fin n) h)) h2 hce
    · -- Mode 2: Arbitrary |X_C|, 4 ≤ b', row(G0) ≤ b' - 3 everywhere, |Y_full| + |X_C| ≤ b' - 2!
      change ∀ x ∈ B_low, (G0.filter (fun e => e.1 = x)).card ≤ b' - 3 at hG0_row_le3
      change (U.filter (fun y => b' - 2 ≤ (G0.filter (fun e => e.2 = y)).card)).card + X_C.card ≤ b' - 2 at hYfull_le
      let Y_full := U.filter (fun y => (G2.filter (fun e => e.2 = y)).card = b' - 2)
      have hYfull_sub : Y_full ⊆ U.filter (fun y => b' - 2 ≤ (G0.filter (fun e => e.2 = y)).card) := by
        intro y hy
        obtain ⟨hyU, hdeg⟩ := Finset.mem_filter.mp hy
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.2 = y) hG2_sub_G0)
        exact Finset.mem_filter.mpr ⟨hyU, by omega⟩
      have hYfull_card : Y_full.card + X_C.card ≤ b' - 2 := by
        have := Finset.card_le_card hYfull_sub; omega
      have hdeg_avoid : ∀ y ∈ Y_full, Y_full.card ≤ ((B_low \ X_C).filter (fun x => (x, y) ∈ G2)).card := by
        intro y hy
        have hdeg2 : (G2.filter (fun e => e.2 = y)).card = b' - 2 := (Finset.mem_filter.mp hy).2
        have himg_eq : (G2.filter (fun e => e.2 = y)).image Prod.fst = B_low.filter (fun x => (x, y) ∈ G2) := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x', y'⟩, ⟨hG2, hy'⟩, hx'⟩
            dsimp only at hx' hy'; subst hx'; subst hy'
            exact ⟨(Finset.mem_product.mp (hG0_sub (hG2_sub_G0 hG2))).1, hG2⟩
          · rintro ⟨_, hG2⟩; exact ⟨(x, y), ⟨hG2, rfl⟩, rfl⟩
        have hinj : Set.InjOn Prod.fst (↑(G2.filter (fun e => e.2 = y)) : Set (Fin n × Fin n)) :=
          fun e₁ he₁ e₂ he₂ heq => Prod.ext heq
            ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm)
        have hB_card : (B_low.filter (fun x => (x, y) ∈ G2)).card = b' - 2 := by
          rw [← himg_eq, Finset.card_image_of_injOn hinj, hdeg2]
        have hsdiff_eq : (B_low \ X_C).filter (fun x => (x, y) ∈ G2) = (B_low.filter (fun x => (x, y) ∈ G2)) \ X_C := by
          ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hsdiff_eq]
        have h1 := Finset.card_sdiff_add_card_inter (B_low.filter (fun x => (x, y) ∈ G2)) X_C
        have h2 : ((B_low.filter (fun x => (x, y) ∈ G2)) ∩ X_C).card ≤ X_C.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨f_m, hf_mem, hf_inj⟩ := @greedy_match_into (Fin n) (Fin n) _ _
        ⟨⟨0, by have := defaultColor.isLt; omega⟩⟩ Y_full (B_low \ X_C) (fun y x => (x, y) ∈ G2) (by convert hdeg_avoid)
      let M_last := Y_full.image (fun y => (f_m y, y))
      have hMlast_sub : M_last ⊆ G2 := fun e he => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hf_mem y hy).2
      have hMlast_avoid : ∀ e ∈ M_last, e.1 ∉ X_C := fun e he => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_sdiff.mp (hf_mem y hy).1).2
      have hMlast_match : isMatching M_last := by
        intro e he f hf hne hadj
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
        rcases hadj with h1 | h2
        · exact hne (by have hy := hf_inj hy₁ hy₂ h1; rw [hy])
        · exact hne (by dsimp only at h2; rw [h2])
      let G2' := G2 \ M_last
      have hG2'_row : ∀ x, (G2'.filter (fun e => e.1 = x)).card ≤ b' - 3 := fun x => by
        by_cases hxB : x ∈ B_low
        · exact (Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x)
            (Finset.sdiff_subset.trans hG2_sub_G0))).trans (hG0_row_le3 x hxB)
        · have : G2'.filter (fun e => e.1 = x) = ∅ := Finset.filter_eq_empty_iff.mpr fun e he h =>
            hxB (h ▸ (Finset.mem_product.mp (hG0_sub (hG2_sub_G0 (Finset.mem_sdiff.mp he).1))).1)
          rw [this, Finset.card_empty]; omega
      have hG2'_col : ∀ y, (G2'.filter (fun e => e.2 = y)).card ≤ b' - 3 := fun y => by
        by_cases hyU : y ∈ U
        · by_cases hdeg : (G2.filter (fun e => e.2 = y)).card = b' - 2
          · have hyF : y ∈ Y_full := Finset.mem_filter.mpr ⟨hyU, hdeg⟩
            have heM : (f_m y, y) ∈ M_last := Finset.mem_image.mpr ⟨y, hyF, rfl⟩
            have hsub : G2'.filter (fun e => e.2 = y) ⊆ (G2.filter (fun e => e.2 = y)).erase (f_m y, y) := fun e he => by
              obtain ⟨he', h2⟩ := Finset.mem_filter.mp he
              obtain ⟨he2, henot⟩ := Finset.mem_sdiff.mp he'
              exact Finset.mem_erase.mpr ⟨fun h => henot (h ▸ heM), Finset.mem_filter.mpr ⟨he2, h2⟩⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hMlast_sub heM, rfl⟩ :
              (f_m y, y) ∈ G2.filter (fun e => e.2 = y))
            omega
          · have h1 : (G2'.filter (fun e => e.2 = y)).card ≤ (G2.filter (fun e => e.2 = y)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
            have h2 := hG2_col_le y; omega
        · have : G2'.filter (fun e => e.2 = y) = ∅ := Finset.filter_eq_empty_iff.mpr fun e he h =>
            hyU (h ▸ (Finset.mem_product.mp (hG0_sub (hG2_sub_G0 (Finset.mem_sdiff.mp he).1))).2)
          rw [this, Finset.card_empty]; omega
      obtain ⟨c2', hc2'L, hc2'R⟩ := E19AsympBlock.bipartite_edge_coloring G2' (b' - 3) hG2'_row hG2'_col
      refine ⟨fun e => if h : e ∈ G2' then (c2' ⟨e, h⟩).val else b' - 3,
        fun e _ => by
          dsimp only
          by_cases h : e ∈ G2'
          · rw [dif_pos h]; exact lt_trans (c2' ⟨e, h⟩).isLt (by omega)
          · rw [dif_neg h]; omega,
        fun e he hxC => ?_,
        fun e he f hf hne hadj heq => ?_⟩
      · have he' : e ∈ G2' := Finset.mem_sdiff.mpr ⟨he, fun hM => hMlast_avoid e hM hxC⟩
        dsimp only; rw [dif_pos he']; exact (c2' ⟨e, he'⟩).isLt
      · dsimp only at heq
        by_cases he' : e ∈ G2' <;> by_cases hf' : f ∈ G2'
        · rw [dif_pos he', dif_pos hf'] at heq
          rcases hadj with h1 | h2
          · exact hc2'L ⟨e, he'⟩ ⟨f, hf'⟩ (fun h => hne (congrArg (Subtype.val : ↥G2' → Fin n × Fin n) h)) h1 (Fin.ext heq)
          · exact hc2'R ⟨e, he'⟩ ⟨f, hf'⟩ (fun h => hne (congrArg (Subtype.val : ↥G2' → Fin n × Fin n) h)) h2 (Fin.ext heq)
        · rw [dif_pos he', dif_neg hf'] at heq; have := (c2' ⟨e, he'⟩).isLt; omega
        · rw [dif_neg he', dif_pos hf'] at heq; have := (c2' ⟨f, hf'⟩).isLt; omega
        · have heM : e ∈ M_last := by by_contra h; exact he' (Finset.mem_sdiff.mpr ⟨he, h⟩)
          have hfM : f ∈ M_last := by by_contra h; exact hf' (Finset.mem_sdiff.mpr ⟨hf, h⟩)
          exact hMlast_match e heM f hfM hne hadj
  obtain ⟨c2_val, hc2_lt, hc2_avoid, hc2_prop⟩ := hc2_ex
  -- Partition G_low into 6 pairwise disjoint tiers: M_top, M0B', M1B, G2, M0U, M1U
  have hM0U_sub_G0 : M0U ⊆ G0 := (Finset.filter_subset _ _).trans hM0_sub
  have hM0B'_sub_G0 : M0B' ⊆ G0 := (Finset.filter_subset _ _).trans hM0_sub
  have hM1U_sub_G1 : M1U ⊆ G1 := (Finset.filter_subset _ _).trans hM1_sub
  have hM1B_sub_G1 : M1B ⊆ G1 := (Finset.filter_subset _ _).trans hM1_sub
  have hpart : ∀ e ∈ G_low,
      e ∈ M_top ∨ e ∈ M0B' ∨ e ∈ M1B ∨ e ∈ G2 ∨ e ∈ M0U ∨ e ∈ M1U := by
    intro e he
    by_cases hS : e ∈ M_top
    · exact Or.inl hS
    · have he0 : e ∈ G0 := Finset.mem_sdiff.mpr ⟨he, hS⟩
      by_cases h0U : e ∈ M0U
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0U))))
      · by_cases h0B : e ∈ M0B'
        · exact Or.inr (Or.inl h0B)
        · have he1 : e ∈ G1 := Finset.mem_sdiff.mpr ⟨he0, fun h => by
            rcases Finset.mem_union.mp h with a | b; exact h0U a; exact h0B b⟩
          by_cases h1U : e ∈ M1U
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1U))))
          · by_cases h1B : e ∈ M1B
            · exact Or.inr (Or.inr (Or.inl h1B))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨he1, fun h => by
                rcases Finset.mem_union.mp h with a | b; exact h1U a; exact h1B b⟩))))
  have hnot_G0_of_S : ∀ e ∈ M_top, e ∉ G0 := fun e he h0 => (Finset.mem_sdiff.mp h0).2 he
  have hnot_0U_of_0B : ∀ e ∈ M0B', e ∉ M0U := fun e hB hU =>
    (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hU).2
  have hnot_G1_of_0U : ∀ e ∈ M0U, e ∉ G1 := fun e hU h1 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)
  have hnot_G1_of_0B : ∀ e ∈ M0B', e ∉ G1 := fun e hB h1 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ hB)
  have hnot_1U_of_1B : ∀ e ∈ M1B, e ∉ M1U := fun e hB hU =>
    (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hU).2
  have hnot_G2_of_1U : ∀ e ∈ M1U, e ∉ G2 := fun e hU h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ hU)
  have hnot_G2_of_1B : ∀ e ∈ M1B, e ∉ G2 := fun e hB h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ hB)
  let r₁ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_top then 0
    else if e ∈ M0B' then 0
    else if e ∈ M1B then 1
    else if e ∈ G2 then b' - c2_val e
    else if e ∈ M0U then b' + 1
    else b' + 2
  let r₂ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M0U then 0
    else if e ∈ M1U then 1
    else if e ∈ G2 then 2 + c2_val e
    else if e ∈ M0B' then b'
    else if e ∈ M1B then b' + 1
    else b' + 2
  have hr₁_S : ∀ e ∈ M_top, r₁ e = 0 := fun e h => by dsimp only [r₁]; rw [if_pos h]
  have hr₁_0B : ∀ e ∈ M0B', r₁ e = 0 := fun e h => by
    dsimp only [r₁]; rw [if_neg (fun hS => hnot_G0_of_S e hS (hM0B'_sub_G0 h)), if_pos h]
  have hr₁_1B : ∀ e ∈ M1B, r₁ e = 1 := fun e h => by
    dsimp only [r₁]
    rw [if_neg (fun hS => hnot_G0_of_S e hS (hG1_sub_G0 (hM1B_sub_G1 h))),
        if_neg (fun h0B => hnot_G1_of_0B e h0B (hM1B_sub_G1 h)), if_pos h]
  have hr₁_G2 : ∀ e ∈ G2, r₁ e = b' - c2_val e := fun e h => by
    dsimp only [r₁]
    rw [if_neg (fun hS => hnot_G0_of_S e hS (hG2_sub_G0 h)),
        if_neg (fun h0B => hnot_G1_of_0B e h0B (hG2_sub_G1 h)),
        if_neg (fun h1B => hnot_G2_of_1B e h1B h), if_pos h]
  have hr₁_0U : ∀ e ∈ M0U, r₁ e = b' + 1 := fun e h => by
    dsimp only [r₁]
    rw [if_neg (fun hS => hnot_G0_of_S e hS (hM0U_sub_G0 h)),
        if_neg (fun h0B => hnot_0U_of_0B e h0B h),
        if_neg (fun h1B => hnot_G1_of_0U e h (hM1B_sub_G1 h1B)),
        if_neg (fun hG2 => hnot_G1_of_0U e h (hG2_sub_G1 hG2)), if_pos h]
  have hr₁_1U : ∀ e ∈ M1U, r₁ e = b' + 2 := fun e h => by
    dsimp only [r₁]
    rw [if_neg (fun hS => hnot_G0_of_S e hS (hG1_sub_G0 (hM1U_sub_G1 h))),
        if_neg (fun h0B => hnot_G1_of_0B e h0B (hM1U_sub_G1 h)),
        if_neg (fun h1B => hnot_1U_of_1B e h1B h),
        if_neg (fun hG2 => hnot_G2_of_1U e h hG2),
        if_neg (fun h0U => hnot_G1_of_0U e h0U (hM1U_sub_G1 h))]
  have hr₂_0U : ∀ e ∈ M0U, r₂ e = 0 := fun e h => by dsimp only [r₂]; rw [if_pos h]
  have hr₂_1U : ∀ e ∈ M1U, r₂ e = 1 := fun e h => by
    dsimp only [r₂]; rw [if_neg (fun h0U => hnot_G1_of_0U e h0U (hM1U_sub_G1 h)), if_pos h]
  have hr₂_G2 : ∀ e ∈ G2, r₂ e = 2 + c2_val e := fun e h => by
    dsimp only [r₂]
    rw [if_neg (fun h0U => hnot_G1_of_0U e h0U (hG2_sub_G1 h)),
        if_neg (fun h1U => hnot_G2_of_1U e h1U h), if_pos h]
  have hr₂_0B : ∀ e ∈ M0B', r₂ e = b' := fun e h => by
    dsimp only [r₂]
    rw [if_neg (fun h0U => hnot_0U_of_0B e h h0U),
        if_neg (fun h1U => hnot_G1_of_0B e h (hM1U_sub_G1 h1U)),
        if_neg (fun hG2 => hnot_G1_of_0B e h (hG2_sub_G1 hG2)), if_pos h]
  have hr₂_1B : ∀ e ∈ M1B, r₂ e = b' + 1 := fun e h => by
    dsimp only [r₂]
    rw [if_neg (fun h0U => hnot_G1_of_0U e h0U (hM1B_sub_G1 h)),
        if_neg (fun h1U => hnot_1U_of_1B e h h1U),
        if_neg (fun hG2 => hnot_G2_of_1B e h hG2),
        if_neg (fun h0B => hnot_G1_of_0B e h0B (hM1B_sub_G1 h)), if_pos h]
  have hr₂_S : ∀ e ∈ M_top, r₂ e = b' + 2 := fun e h => by
    dsimp only [r₂]
    rw [if_neg (fun h0U => hnot_G0_of_S e h (hM0U_sub_G0 h0U)),
        if_neg (fun h1U => hnot_G0_of_S e h (hG1_sub_G0 (hM1U_sub_G1 h1U))),
        if_neg (fun hG2 => hnot_G0_of_S e h (hG2_sub_G0 hG2)),
        if_neg (fun h0B => hnot_G0_of_S e h (hM0B'_sub_G0 h0B)),
        if_neg (fun h1B => hnot_G0_of_S e h (hG1_sub_G0 (hM1B_sub_G1 h1B)))]
  let T0B := M_top ∪ M0B'
  have hT0B_row_le1 : ∀ e ∈ T0B, ∀ f ∈ T0B, e.1 = f.1 → e = f := by
    intro e he f hf h1
    rcases Finset.mem_union.mp he with heS | heB <;> rcases Finset.mem_union.mp hf with hfS | hfB
    · by_contra hne; exact hMtop_match e heS f hfS hne (Or.inl h1)
    · exact ((Finset.mem_filter.mp hfB).2.2.2 e heS h1).elim
    · exact ((Finset.mem_filter.mp heB).2.2.2 f hfS h1.symm).elim
    · by_contra hne
      exact hM0_match e (Finset.mem_filter.mp heB).1 f (Finset.mem_filter.mp hfB).1 hne (Or.inl h1)
  have hr₁_inj : ∀ e ∈ G_low, ∀ f ∈ G_low, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f := by
    intro e he f hf hne h1
    rcases hpart e he with heS | he0B | he1B | heG2 | he0U | he1U <;>
    rcases hpart f hf with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
    · exact (hne (hT0B_row_le1 e (Finset.mem_union_left _ heS) f (Finset.mem_union_left _ hfS) h1)).elim
    · exact (hne (hT0B_row_le1 e (Finset.mem_union_left _ heS) f (Finset.mem_union_right _ hf0B) h1)).elim
    · rw [hr₁_S e heS, hr₁_1B f hf1B]; omega
    · rw [hr₁_S e heS, hr₁_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₁_S e heS, hr₁_0U f hf0U]; omega
    · rw [hr₁_S e heS, hr₁_1U f hf1U]; omega
    · exact (hne (hT0B_row_le1 e (Finset.mem_union_right _ he0B) f (Finset.mem_union_left _ hfS) h1)).elim
    · exact (hne (hT0B_row_le1 e (Finset.mem_union_right _ he0B) f (Finset.mem_union_right _ hf0B) h1)).elim
    · rw [hr₁_0B e he0B, hr₁_1B f hf1B]; omega
    · rw [hr₁_0B e he0B, hr₁_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₁_0B e he0B, hr₁_0U f hf0U]; omega
    · rw [hr₁_0B e he0B, hr₁_1U f hf1U]; omega
    · rw [hr₁_1B e he1B, hr₁_S f hfS]; omega
    · rw [hr₁_1B e he1B, hr₁_0B f hf0B]; omega
    · exact (hM1_match e (Finset.mem_filter.mp he1B).1 f (Finset.mem_filter.mp hf1B).1 hne (Or.inl h1)).elim
    · rw [hr₁_1B e he1B, hr₁_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₁_1B e he1B, hr₁_0U f hf0U]; omega
    · rw [hr₁_1B e he1B, hr₁_1U f hf1U]; omega
    · rw [hr₁_G2 e heG2, hr₁_S f hfS]; have := hc2_lt e heG2; omega
    · rw [hr₁_G2 e heG2, hr₁_0B f hf0B]; have := hc2_lt e heG2; omega
    · rw [hr₁_G2 e heG2, hr₁_1B f hf1B]; have := hc2_lt e heG2; omega
    · rw [hr₁_G2 e heG2, hr₁_G2 f hfG2]
      have hne_c := hc2_prop e heG2 f hfG2 hne (Or.inl h1)
      have h1lt := hc2_lt e heG2; have h2lt := hc2_lt f hfG2; omega
    · rw [hr₁_G2 e heG2, hr₁_0U f hf0U]; have := hc2_lt e heG2; omega
    · rw [hr₁_G2 e heG2, hr₁_1U f hf1U]; have := hc2_lt e heG2; omega
    · rw [hr₁_0U e he0U, hr₁_S f hfS]; omega
    · rw [hr₁_0U e he0U, hr₁_0B f hf0B]; omega
    · rw [hr₁_0U e he0U, hr₁_1B f hf1B]; omega
    · rw [hr₁_0U e he0U, hr₁_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · exact (hM0_match e (Finset.mem_filter.mp he0U).1 f (Finset.mem_filter.mp hf0U).1 hne (Or.inl h1)).elim
    · rw [hr₁_0U e he0U, hr₁_1U f hf1U]; omega
    · rw [hr₁_1U e he1U, hr₁_S f hfS]; omega
    · rw [hr₁_1U e he1U, hr₁_0B f hf0B]; omega
    · rw [hr₁_1U e he1U, hr₁_1B f hf1B]; omega
    · rw [hr₁_1U e he1U, hr₁_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₁_1U e he1U, hr₁_0U f hf0U]; omega
    · exact (hM1_match e (Finset.mem_filter.mp he1U).1 f (Finset.mem_filter.mp hf1U).1 hne (Or.inl h1)).elim
  have hr₂_inj : ∀ e ∈ G_low, ∀ f ∈ G_low, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f := by
    intro e he f hf hne h2
    rcases hpart e he with heS | he0B | he1B | heG2 | he0U | he1U <;>
    rcases hpart f hf with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
    · exact (hMtop_match e heS f hfS hne (Or.inr h2)).elim
    · rw [hr₂_S e heS, hr₂_0B f hf0B]; omega
    · rw [hr₂_S e heS, hr₂_1B f hf1B]; omega
    · rw [hr₂_S e heS, hr₂_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₂_S e heS, hr₂_0U f hf0U]; omega
    · rw [hr₂_S e heS, hr₂_1U f hf1U]; omega
    · rw [hr₂_0B e he0B, hr₂_S f hfS]; omega
    · exact (hM0_match e (Finset.mem_filter.mp he0B).1 f (Finset.mem_filter.mp hf0B).1 hne (Or.inr h2)).elim
    · rw [hr₂_0B e he0B, hr₂_1B f hf1B]; omega
    · rw [hr₂_0B e he0B, hr₂_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₂_0B e he0B, hr₂_0U f hf0U]; omega
    · rw [hr₂_0B e he0B, hr₂_1U f hf1U]; omega
    · rw [hr₂_1B e he1B, hr₂_S f hfS]; omega
    · rw [hr₂_1B e he1B, hr₂_0B f hf0B]; omega
    · exact (hM1_match e (Finset.mem_filter.mp he1B).1 f (Finset.mem_filter.mp hf1B).1 hne (Or.inr h2)).elim
    · rw [hr₂_1B e he1B, hr₂_G2 f hfG2]; have := hc2_lt f hfG2; omega
    · rw [hr₂_1B e he1B, hr₂_0U f hf0U]; omega
    · rw [hr₂_1B e he1B, hr₂_1U f hf1U]; omega
    · rw [hr₂_G2 e heG2, hr₂_S f hfS]; have := hc2_lt e heG2; omega
    · rw [hr₂_G2 e heG2, hr₂_0B f hf0B]; have := hc2_lt e heG2; omega
    · rw [hr₂_G2 e heG2, hr₂_1B f hf1B]; have := hc2_lt e heG2; omega
    · rw [hr₂_G2 e heG2, hr₂_G2 f hfG2]
      have hne_c := hc2_prop e heG2 f hfG2 hne (Or.inr h2); omega
    · rw [hr₂_G2 e heG2, hr₂_0U f hf0U]; omega
    · rw [hr₂_G2 e heG2, hr₂_1U f hf1U]; omega
    · rw [hr₂_0U e he0U, hr₂_S f hfS]; omega
    · rw [hr₂_0U e he0U, hr₂_0B f hf0B]; omega
    · rw [hr₂_0U e he0U, hr₂_1B f hf1B]; omega
    · rw [hr₂_0U e he0U, hr₂_G2 f hfG2]; omega
    · exact (hM0_match e (Finset.mem_filter.mp he0U).1 f (Finset.mem_filter.mp hf0U).1 hne (Or.inr h2)).elim
    · rw [hr₂_0U e he0U, hr₂_1U f hf1U]; omega
    · rw [hr₂_1U e he1U, hr₂_S f hfS]; omega
    · rw [hr₂_1U e he1U, hr₂_0B f hf0B]; omega
    · rw [hr₂_1U e he1U, hr₂_1B f hf1B]; omega
    · rw [hr₂_1U e he1U, hr₂_G2 f hfG2]; omega
    · rw [hr₂_1U e he1U, hr₂_0U f hf0U]; omega
    · exact (hM1_match e (Finset.mem_filter.mp he1U).1 f (Finset.mem_filter.mp hf1U).1 hne (Or.inr h2)).elim
  have hrow_Glow_le : ∀ x ∈ B_low, (G_low.filter (fun f => f.1 = x)).card ≤
      if x ∈ B₀ then b' else if x ∈ B₁ then b' - 1 else b' - 2 := by
    intro x hxB
    by_cases hx0 : x ∈ B₀
    · rw [if_pos hx0]
      by_cases hexS : ∃ f ∈ M_top, f.1 = x
      · obtain ⟨f₀, hf₀S, hf₀1⟩ := hexS
        have hsub' : G_low.filter (fun f => f.1 = x) ⊆ insert f₀ (G0.filter (fun f => f.1 = x)) := fun f hf => by
          obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
          by_cases hfe : f ∈ M_top
          · exact Finset.mem_insert.mpr (Or.inl (by
              by_contra hne; exact hMtop_match f hfe f₀ hf₀S hne (Or.inl (hf1.trans hf₀1.symm))))
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, hfe⟩, hf1⟩)
        have h1' := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
        have h2' := hrow_B0_top f₀ hf₀S (hf₀1.symm ▸ hx0); rw [hf₀1] at h2'; omega
      · have hsub' : G_low.filter (fun f => f.1 = x) ⊆ G0.filter (fun f => f.1 = x) := fun f hf => by
          obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, fun hS => hexS ⟨f, hS, hf1⟩⟩, hf1⟩
        exact (Finset.card_le_card hsub').trans (hrow_all x hxB)
    · rw [if_neg hx0]
      by_cases hx1 : x ∈ B₁
      · rw [if_pos hx1]
        by_cases hexS : ∃ f ∈ M_top, f.1 = x
        · obtain ⟨f₀, hf₀S, hf₀1⟩ := hexS
          have hsub' : G_low.filter (fun f => f.1 = x) ⊆ insert f₀ (G0.filter (fun f => f.1 = x)) := fun f hf => by
            obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
            by_cases hfe : f ∈ M_top
            · exact Finset.mem_insert.mpr (Or.inl (by
                by_contra hne; exact hMtop_match f hfe f₀ hf₀S hne (Or.inl (hf1.trans hf₀1.symm))))
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, hfe⟩, hf1⟩)
          have h1' := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
          have h2' := hrow_B1_top f₀ hf₀S (hf₀1.symm ▸ hx1); rw [hf₀1] at h2'; omega
        · have hsub' : G_low.filter (fun f => f.1 = x) ⊆ G0.filter (fun f => f.1 = x) := fun f hf => by
            obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, fun hS => hexS ⟨f, hS, hf1⟩⟩, hf1⟩
          exact (Finset.card_le_card hsub').trans (hrow_B1 x hx1)
      · rw [if_neg hx1]
        have hnot01 : x ∉ B₀ ∪ B₁ := fun h => by rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b
        by_cases hexS : ∃ f ∈ M_top, f.1 = x
        · obtain ⟨f₀, hf₀S, hf₀1⟩ := hexS
          have hsub' : G_low.filter (fun f => f.1 = x) ⊆ insert f₀ (G0.filter (fun f => f.1 = x)) := fun f hf => by
            obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
            by_cases hfe : f ∈ M_top
            · exact Finset.mem_insert.mpr (Or.inl (by
                by_contra hne; exact hMtop_match f hfe f₀ hf₀S hne (Or.inl (hf1.trans hf₀1.symm))))
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, hfe⟩, hf1⟩)
          have h1' := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
          have h2' := hrow_B2_top f₀ hf₀S (hf₀1.symm ▸ hnot01); rw [hf₀1] at h2'; omega
        · have hsub' : G_low.filter (fun f => f.1 = x) ⊆ G0.filter (fun f => f.1 = x) := fun f hf => by
            obtain ⟨hfG, hf1⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, fun hS => hexS ⟨f, hS, hf1⟩⟩, hf1⟩
          exact (Finset.card_le_card hsub').trans (hrow_B2 x (Finset.mem_sdiff.mpr ⟨hxB, hnot01⟩))
  -- Out-degree < |lists e| for every e ∈ G_low
  have hout_lt : ∀ e ∈ G_low, (G_low.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e heG
    have hxB : e.1 ∈ B_low := (Finset.mem_product.mp (hGlow_sub heG)).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (hGlow_sub heG)).2
    have hsplit : (G_low.filter (directs₂ r₁ r₂ e)).card ≤
        (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card +
        (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
      have hsub : G_low.filter (directs₂ r₁ r₂ e) ⊆
          G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪
          G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := fun f hf => by
        obtain ⟨hfG, hdir⟩ := Finset.mem_filter.mp hf
        rcases hdir with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rcases hpart e heG with heS | he0B | he1B | heG2 | he0U | he1U
    · -- Tier 1: M_top
      have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
        rw [hr₁_S e heS]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout2 : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ b' - 1 := by
        have hsub : G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G_low.filter (fun f => f.2 = e.2)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G_low.filter (fun f => f.2 = e.2))
        have h3 := hcol_G_top e heS; omega
      have hL := (hMtop_props e heS).2; omega
    · -- Tier 2: M0B'
      have heG0 : e ∈ G0 := hM0B'_sub_G0 he0B
      have hxB0 : e.1 ∈ B₀ := (Finset.mem_filter.mp he0B).2.2.1
      have hy_notD0 : e.2 ∉ D0_eff := (Finset.mem_filter.mp he0B).2.1
      have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
        rw [hr₁_0B e he0B]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout2 : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ b' - 2 := by
        rw [hr₂_0B e he0B]
        have hsub : G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < b') ⊆ (G0.filter (fun f => f.2 = e.2)).erase e := by
          intro f hf
          obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
          have hfe : f ≠ e := fun h => by rw [h, hr₂_0B e he0B] at hlt; omega
          have hf0 : f ∈ G0 := Finset.mem_sdiff.mpr ⟨hfG, fun hfS => by rw [hr₂_S f hfS] at hlt; omega⟩
          exact Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨hf0, h2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG0, rfl⟩ : e ∈ G0.filter (fun f => f.2 = e.2))
        have h3 := hcol_nonD0 e.2 (Finset.mem_sdiff.mpr ⟨hyU, hy_notD0⟩); omega
      have hL := hlists_B0 e heG0 hxB0; omega
    · -- Tier 3: M1B
      have heG0 : e ∈ G0 := hG1_sub_G0 (hM1B_sub_G1 he1B)
      have hy_notDW : e.2 ∉ D0_eff ∪ W1_eff := (Finset.mem_filter.mp he1B).2.1
      have hout2 : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ b' - 3 := by
        rw [hr₂_1B e he1B]
        have hsub : G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < b' + 1) ⊆ (G0.filter (fun f => f.2 = e.2)).erase e := by
          intro f hf
          obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
          have hfe : f ≠ e := fun h => by rw [h, hr₂_1B e he1B] at hlt; omega
          have hf0 : f ∈ G0 := Finset.mem_sdiff.mpr ⟨hfG, fun hfS => by rw [hr₂_S f hfS] at hlt; omega⟩
          exact Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨hf0, h2⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG0, rfl⟩ : e ∈ G0.filter (fun f => f.2 = e.2))
        have h3 := hcol_rest e.2 (Finset.mem_sdiff.mpr ⟨hyU, hy_notDW⟩); omega
      rcases (Finset.mem_filter.mp he1B).2.2 with hx0 | ⟨hx1, hx_notTop⟩
      · have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ 1 := by
          rw [hr₁_1B e he1B]
          have hsub : G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < 1) ⊆ T0B.filter (fun f => f.1 = e.1) := by
            intro f hf
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            rcases hpart f hfG with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
            · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hfS, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf0B, h1⟩
            · rw [hr₁_1B f hf1B] at hlt; omega
            · rw [hr₁_G2 f hfG2] at hlt; have := hc2_lt f hfG2; omega
            · rw [hr₁_0U f hf0U] at hlt; omega
            · rw [hr₁_1U f hf1U] at hlt; omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hT0B_row_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        have hL := hlists_B0 e heG0 hx0; omega
      · have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
          rw [hr₁_1B e he1B]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfG ⟨h1, hlt⟩ => ?_)
          rcases hpart f hfG with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
          · exact hx_notTop f hfS h1
          · exact Finset.disjoint_left.mp hB01_disj (h1 ▸ (Finset.mem_filter.mp hf0B).2.2.1) hx1
          · rw [hr₁_1B f hf1B] at hlt; omega
          · rw [hr₁_G2 f hfG2] at hlt; have := hc2_lt f hfG2; omega
          · rw [hr₁_0U f hf0U] at hlt; omega
          · rw [hr₁_1U f hf1U] at hlt; omega
        have hL := hlists_B1 e heG0 hx1; omega
    · -- Tier 4: G2 (with color-(b' - 3) avoidance on X_C!)
      have heG0 : e ∈ G0 := hG2_sub_G0 heG2
      set t := c2_val e
      have ht_lt : t < b' - 2 := hc2_lt e heG2
      have hout1_G2_gen : (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).card ≤ (b' - 3) - t := by
        let S := (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).image c2_val
        have hcard_eq : S.card = (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          by_contra hne
          exact hc2_prop f₁ h1.1 f₂ h2.1 hne (Or.inl (h1.2.1.trans h2.2.1.symm)) heq
        rw [← hcard_eq]
        have hsub : S ⊆ Finset.Ico (t + 1) (b' - 2) := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hfG, _, hflt⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_Ico.mpr ⟨by omega, hc2_lt f hfG⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hout1_G2_XC : e.1 ∈ X_C → (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).card ≤ (b' - 4) - t := by
        intro hxXC
        let S := (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).image c2_val
        have hcard_eq : S.card = (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          by_contra hne
          exact hc2_prop f₁ h1.1 f₂ h2.1 hne (Or.inl (h1.2.1.trans h2.2.1.symm)) heq
        rw [← hcard_eq]
        have hsub : S ⊆ Finset.Ico (t + 1) (b' - 3) := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hfG, hf1, hflt⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_Ico.mpr ⟨by omega, hc2_avoid f hfG (hf1.symm ▸ hxXC)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hout1_small : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          (G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f)).card +
          ((T0B ∪ M1B).filter (fun f => f.1 = e.1)).card := by
        have hsub : G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆
            G2.filter (fun f => f.1 = e.1 ∧ t < c2_val f) ∪ (T0B ∪ M1B).filter (fun f => f.1 = e.1) := by
          intro f hf
          obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₁_G2 e heG2] at hlt
          rcases hpart f hfG with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hfS), h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hf0B), h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf1B, h1⟩)
          · rw [hr₁_G2 f hfG2] at hlt; have := hc2_lt f hfG2
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG2, h1, by omega⟩)
          · rw [hr₁_0U f hf0U] at hlt; omega
          · rw [hr₁_1U f hf1U] at hlt; omega
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hT0B_M1B_card : ((T0B ∪ M1B).filter (fun f => f.1 = e.1)).card ≤
          if e.1 ∈ B₀ then 2 else if e.1 ∈ B₁ then 1 else if e.1 ∈ X_C then 1 else 0 := by
        by_cases hx0 : e.1 ∈ B₀
        · rw [if_pos hx0]
          have hsub : (T0B ∪ M1B).filter (fun f => f.1 = e.1) ⊆
              T0B.filter (fun f => f.1 = e.1) ∪ M1B.filter (fun f => f.1 = e.1) := fun f hf => by
            obtain ⟨hfU, h1⟩ := Finset.mem_filter.mp hf
            rcases Finset.mem_union.mp hfU with a | b
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨b, h1⟩)
          have h1 : (T0B.filter (fun f => f.1 = e.1)).card ≤ 1 :=
            Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
              hT0B_row_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
                ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          have h2 : (M1B.filter (fun f => f.1 = e.1)).card ≤ 1 :=
            Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
              by_contra hne
              exact hM1_match f₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1
                f₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1 hne
                (Or.inl ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
          have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
        · rw [if_neg hx0]
          by_cases hx1 : e.1 ∈ B₁
          · rw [if_pos hx1]
            refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_
            obtain ⟨h1U, h1r⟩ := Finset.mem_filter.mp hf₁
            obtain ⟨h2U, h2r⟩ := Finset.mem_filter.mp hf₂
            rcases Finset.mem_union.mp h1U with h1T | h1M <;> rcases Finset.mem_union.mp h2U with h2T | h2M
            · exact hT0B_row_le1 f₁ h1T f₂ h2T (h1r.trans h2r.symm)
            · rcases Finset.mem_union.mp h1T with h1S | h10B
              · rcases (Finset.mem_filter.mp h2M).2.2 with h20 | ⟨_, h2notS⟩
                · exact (hx0 (h2r ▸ h20)).elim
                · exact (h2notS f₁ h1S (h1r.trans h2r.symm)).elim
              · exact (hx0 (h1r ▸ (Finset.mem_filter.mp h10B).2.2.1)).elim
            · rcases Finset.mem_union.mp h2T with h2S | h20B
              · rcases (Finset.mem_filter.mp h1M).2.2 with h10 | ⟨_, h1notS⟩
                · exact (hx0 (h1r ▸ h10)).elim
                · exact (h1notS f₂ h2S (h2r.trans h1r.symm)).elim
              · exact (hx0 (h2r ▸ (Finset.mem_filter.mp h20B).2.2.1)).elim
            · by_contra hne
              exact hM1_match f₁ (Finset.mem_filter.mp h1M).1 f₂ (Finset.mem_filter.mp h2M).1 hne
                (Or.inl (h1r.trans h2r.symm))
          · rw [if_neg hx1]
            by_cases hxXC : e.1 ∈ X_C
            · rw [if_pos hxXC]
              refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_
              obtain ⟨h1U, h1r⟩ := Finset.mem_filter.mp hf₁
              obtain ⟨h2U, h2r⟩ := Finset.mem_filter.mp hf₂
              have hf_in_S : ∀ f, f ∈ T0B ∪ M1B → f.1 = e.1 → f ∈ M_top := fun f hfU hfr => by
                rcases Finset.mem_union.mp hfU with hfT | hfM
                · rcases Finset.mem_union.mp hfT with hfS | hf0B
                  · exact hfS
                  · exact (hx0 (hfr ▸ (Finset.mem_filter.mp hf0B).2.2.1)).elim
                · rcases (Finset.mem_filter.mp hfM).2.2 with h0 | ⟨h1', _⟩
                  · exact (hx0 (hfr ▸ h0)).elim
                  · exact (hx1 (hfr ▸ h1')).elim
              by_contra hne
              exact hMtop_match f₁ (hf_in_S f₁ h1U h1r) f₂ (hf_in_S f₂ h2U h2r) hne (Or.inl (h1r.trans h2r.symm))
            · rw [if_neg hxXC]
              refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfU h1 => ?_))
              rcases Finset.mem_union.mp hfU with hfT | hfM
              · rcases Finset.mem_union.mp hfT with hfS | hf0B
                · exact hxXC (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨f, hfS, h1⟩, fun h => by
                    rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b⟩)
                · exact hx0 (h1 ▸ (Finset.mem_filter.mp hf0B).2.2.1)
              · rcases (Finset.mem_filter.mp hfM).2.2 with h0 | ⟨h1', _⟩
                · exact hx0 (h1 ▸ h0)
                · exact hx1 (h1 ▸ h1')
      have hout2_G2 : (G2.filter (fun f => f.2 = e.2 ∧ c2_val f < t)).card ≤ t := by
        let S := (G2.filter (fun f => f.2 = e.2 ∧ c2_val f < t)).image c2_val
        have hcard_eq : S.card = (G2.filter (fun f => f.2 = e.2 ∧ c2_val f < t)).card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          by_contra hne
          exact hc2_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) heq
        rw [← hcard_eq]
        exact (Finset.card_le_card fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2).trans (by rw [Finset.card_range])
      have hout2_small : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤
          (G2.filter (fun f => f.2 = e.2 ∧ c2_val f < t)).card +
          (M0U.filter (fun f => f.2 = e.2)).card + (M1U.filter (fun f => f.2 = e.2)).card := by
        have hsub : G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
            G2.filter (fun f => f.2 = e.2 ∧ c2_val f < t) ∪
            (M0U.filter (fun f => f.2 = e.2) ∪ M1U.filter (fun f => f.2 = e.2)) := by
          intro f hf
          obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₂_G2 e heG2] at hlt
          rcases hpart f hfG with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
          · rw [hr₂_S f hfS] at hlt; omega
          · rw [hr₂_0B f hf0B] at hlt; omega
          · rw [hr₂_1B f hf1B] at hlt; omega
          · rw [hr₂_G2 f hfG2] at hlt
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG2, h2, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf0U, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1U, h2⟩))
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (M0U.filter (fun f => f.2 = e.2)) (M1U.filter (fun f => f.2 = e.2))
        omega
      have hM0U_col : (M0U.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0_eff then 1 else 0 := by
        by_cases hy : e.2 ∈ D0_eff
        · rw [if_pos hy]
          exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
            by_contra hne
            exact hM0_match f₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1
              f₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1 hne
              (Or.inr ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        · rw [if_neg hy]
          exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf0 hf2 =>
            hy (hf2 ▸ (Finset.mem_filter.mp hf0).2)))
      have hM1U_col : (M1U.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0_eff ∪ W1_eff then 1 else 0 := by
        by_cases hy : e.2 ∈ D0_eff ∪ W1_eff
        · rw [if_pos hy]
          exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
            by_contra hne
            exact hM1_match f₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1
              f₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1 hne
              (Or.inr ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        · rw [if_neg hy]
          exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf1 hf2 =>
            hy (hf2 ▸ (Finset.mem_filter.mp hf1).2)))
      have hbonus_eq : (if e.2 ∈ D0_eff then 1 else 0) + (if e.2 ∈ D0_eff ∪ W1_eff then 1 else 0) =
          if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0 := by
        by_cases hD : e.2 ∈ D0_eff
        · simp [hD]
        · by_cases hW : e.2 ∈ W1_eff <;> simp [hD, hW]
      by_cases hx0 : e.1 ∈ B₀
      · have hL := hlists_B0 e heG0 hx0; rw [if_pos hx0] at hT0B_M1B_card; omega
      · by_cases hx1 : e.1 ∈ B₁
        · have hL := hlists_B1 e heG0 hx1; rw [if_neg hx0, if_pos hx1] at hT0B_M1B_card; omega
        · have hnot01 : e.1 ∉ B₀ ∪ B₁ := fun h => by rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b
          have hL := hlists_B2 e heG0 hnot01
          by_cases hxXC : e.1 ∈ X_C
          · have ht_lt3 : t < b' - 3 := hc2_avoid e heG2 hxXC
            have hout_xc := hout1_G2_XC hxXC
            rw [if_neg hx0, if_neg hx1, if_pos hxXC] at hT0B_M1B_card; omega
          · rw [if_neg hx0, if_neg hx1, if_neg hxXC] at hT0B_M1B_card; omega
    · -- Tier 5: M0U
      have heG0 : e ∈ G0 := hM0U_sub_G0 he0U
      have hyD : e.2 ∈ D0_eff := (Finset.mem_filter.mp he0U).2
      have hout2 : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
        rw [hr₂_0U e he0U]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          (if e.1 ∈ B₀ then b' else if e.1 ∈ B₁ then b' - 1 else b' - 2) - 1 := by
        have hsub : G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G_low.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G_low.filter (fun f => f.1 = e.1))
        have h3 := hrow_Glow_le e.1 hxB; omega
      by_cases hx0 : e.1 ∈ B₀
      · have hL := hlists_B0 e heG0 hx0; rw [if_pos hx0] at hout1; rw [if_pos hyD] at hL; omega
      · by_cases hx1 : e.1 ∈ B₁
        · have hL := hlists_B1 e heG0 hx1; rw [if_neg hx0, if_pos hx1] at hout1; rw [if_pos hyD] at hL; omega
        · have hnot01 : e.1 ∉ B₀ ∪ B₁ := fun h => by rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b
          have hL := hlists_B2 e heG0 hnot01; rw [if_neg hx0, if_neg hx1] at hout1; rw [if_pos hyD] at hL; omega
    · -- Tier 6: M1U
      have heG0 : e ∈ G0 := hG1_sub_G0 (hM1U_sub_G1 he1U)
      have hyDW : e.2 ∈ D0_eff ∪ W1_eff := (Finset.mem_filter.mp he1U).2
      have hout1 : (G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          (if e.1 ∈ B₀ then b' else if e.1 ∈ B₁ then b' - 1 else b' - 2) - 1 := by
        have hsub : G_low.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G_low.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G_low.filter (fun f => f.1 = e.1))
        have h3 := hrow_Glow_le e.1 hxB; omega
      have hout2 : (G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ if e.2 ∈ D0_eff then 1 else 0 := by
        rw [hr₂_1U e he1U]
        have hsub : G_low.filter (fun f => f.2 = e.2 ∧ r₂ f < 1) ⊆ M0U.filter (fun f => f.2 = e.2) := by
          intro f hf
          obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
          rcases hpart f hfG with hfS | hf0B | hf1B | hfG2 | hf0U | hf1U
          · rw [hr₂_S f hfS] at hlt; omega
          · rw [hr₂_0B f hf0B] at hlt; omega
          · rw [hr₂_1B f hf1B] at hlt; omega
          · rw [hr₂_G2 f hfG2] at hlt; omega
          · exact Finset.mem_filter.mpr ⟨hf0U, hf2⟩
          · rw [hr₂_1U f hf1U] at hlt; omega
        by_cases hyD : e.2 ∈ D0_eff
        · rw [if_pos hyD]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
            by_contra hne
            exact hM0_match f₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1
              f₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1 hne
              (Or.inr ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)))
        · rw [if_neg hyD]
          refine (Finset.card_le_card hsub).trans (Nat.le_of_eq (Finset.card_eq_zero.mpr
            (Finset.filter_eq_empty_iff.mpr fun f hf0 hf2 => hyD (hf2 ▸ (Finset.mem_filter.mp hf0).2))))
      by_cases hx0 : e.1 ∈ B₀
      · have hL := hlists_B0 e heG0 hx0; rw [if_pos hx0] at hout1
        by_cases hyD : e.2 ∈ D0_eff
        · rw [if_pos hyD] at hout2 hL; omega
        · have hyW : e.2 ∈ W1_eff := (Finset.mem_union.mp hyDW).resolve_left hyD
          rw [if_neg hyD] at hout2 hL; rw [if_pos hyW] at hL; omega
      · by_cases hx1 : e.1 ∈ B₁
        · have hL := hlists_B1 e heG0 hx1; rw [if_neg hx0, if_pos hx1] at hout1
          by_cases hyD : e.2 ∈ D0_eff
          · rw [if_pos hyD] at hout2 hL; omega
          · have hyW : e.2 ∈ W1_eff := (Finset.mem_union.mp hyDW).resolve_left hyD
            rw [if_neg hyD] at hout2 hL; rw [if_pos hyW] at hL; omega
        · have hnot01 : e.1 ∉ B₀ ∪ B₁ := fun h => by rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b
          have hL := hlists_B2 e heG0 hnot01; rw [if_neg hx0, if_neg hx1] at hout1
          by_cases hyD : e.2 ∈ D0_eff
          · rw [if_pos hyD] at hout2 hL; omega
          · have hyW : e.2 ∈ W1_eff := (Finset.mem_union.mp hyDW).resolve_left hyD
            rw [if_neg hyD] at hout2 hL; rw [if_pos hyW] at hL; omega
  exact color_from_two_ranks G_low r₁ r₂ defaultColor hr₁_inj hr₂_inj lists hout_lt

set_option maxHeartbeats 2000000 in
/-- **Universal Shared-Color `B_{≥3}`-Peeling Theorem V4** (`|B₀| + |B₁| < |C₀|` for ALL `D_b ≥ 3`):
Combines `k_shared_color_extension_gen` + `konig_galvin_color_bipartite` (Stage 1 on `B_high`) +
`color_Glow_6tier_shared` (Stage 2 on `B_low`) to unconditionally close BOTH:
- **Regime S1**: `|C₀| = |B₀| + |B₁| + 1` (`B₂ ≠ ∅`, `3 ≤ b'`, exact row bounds `B₀ ≤ b'`, `B₁ ≤ b' - 1`, `B₂ ≤ b' - 2`)
- **Regime S2**: Arbitrary `|B₀| + |B₁| < |C₀| ≤ b'` (`4 ≤ b'`, `B₀/B₁ ≤ b' - 2`, `B₂ ≤ b' - 3`,
  `|{y ∈ U : b' - 2 + (if y ∈ C₀ then 1 else 0) ≤ col(G_low, y)}| + (|C₀| - |B₀| - |B₁|) ≤ b' - 2`). -/
private theorem close_peel_shared_v4 {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (Db : ℕ) (hDb : 3 ≤ Db)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ Db)
    (hx3_ex : ∃ x ∈ B, 3 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hu0_ge4 : 4 ≤ (U_of B \ C0_of (LU_of L B) B).card)
    (hq_le : (3 * (U_of B).card - 5 + 3 * min (Db - 1) (((U_of B).card - 2) / 2)) / 2 + 1 ≤ n - 1)
    (hC0_gt : (B0_of (LU_of L B) B).card + (B1_of (LU_of L B) B).card < (C0_of (LU_of L B) B).card)
    (hC0_le_blow : (C0_of (LU_of L B) B).card ≤ (B \ B.filter (fun x => 3 ≤ (T_of (LU_of L B) x).card)).card)
    (KH : ℕ)
    (hrowH : ∀ x ∈ B.filter (fun x => 3 ≤ (T_of (LU_of L B) x).card),
      ((U_of B).filter (fun y => ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a)).card ≤ KH)
    (hcolH : ∀ y ∈ U_of B,
      ((B.filter (fun x => 3 ≤ (T_of (LU_of L B) x).card)).filter (fun x => ¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a)).card ≤ KH)
    (hlistH : ∀ x ∈ B.filter (fun x => 3 ≤ (T_of (LU_of L B) x).card), ∀ y ∈ U_of B,
      (¬ ∃ a ∈ LU_of L B, x ∈ a ∧ y ∈ a) →
      KH + (T_of (LU_of L B) x).card + (T_of (LU_of L B) y).card ≤ n - 1)
    (hmode :
      let F := LU_of L B
      let U := U_of B
      let B_high := B.filter (fun x => 3 ≤ (T_of F x).card)
      let B_low := B \ B_high
      let B₀ := B0_of F B
      let B₁ := B1_of F B
      let C₀ := C0_of F B
      let b' := B_low.card
      (3 ≤ b' ∧ C₀.card ≤ B₀.card + B₁.card + 1 ∧
        (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b') ∧
        (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 1) ∧
        (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2)) ∨
      (4 ≤ b' ∧
        (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
        (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
        (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 3) ∧
        (U.filter (fun y => b' - 2 + (if y ∈ C₀ then 1 else 0) ≤
          (B_low.filter (fun x => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card)).card +
          (C₀.card - B₀.card - B₁.card) ≤ b' - 2)) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  classical
  set F := LU_of L B
  set U := U_of B
  set G := crossG L B
  set B_high := B.filter (fun x => 3 ≤ (T_of F x).card)
  set B_low := B \ B_high
  set B₀ := B0_of F B
  set B₁ := B1_of F B
  set B₂ := B2_of F B
  set C₀ := C0_of F B
  set b' := B_low.card
  change B₀.card + B₁.card < C₀.card at hC0_gt
  change C₀.card ≤ b' at hC0_le_blow
  change (3 ≤ b' ∧ C₀.card ≤ B₀.card + B₁.card + 1 ∧
      (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b') ∧
      (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 1) ∧
      (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2)) ∨
    (4 ≤ b' ∧
      (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
      (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
      (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 3) ∧
      (U.filter (fun y => b' - 2 + (if y ∈ C₀ then 1 else 0) ≤
        (B_low.filter (fun x => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card)).card +
        (C₀.card - B₀.card - B₁.card) ≤ b' - 2) at hmode
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hBhigh_sub : B_high ⊆ B := Finset.filter_subset _ _
  have hBlow_sub : B_low ⊆ B := Finset.sdiff_subset
  have hB_split : b' + B_high.card = B.card := Finset.card_sdiff_add_card_eq_card hBhigh_sub
  have hBlow_deg2 : ∀ x ∈ B_low, (T_of F x).card ≤ 2 := fun x hx => by
    have hnot : x ∉ B_high := (Finset.mem_sdiff.mp hx).2
    by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, by omega⟩)
  have hB0_sub_Blow : B₀ ⊆ B_low := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, fun hH => by
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hH).2; omega⟩
  have hB1_sub_Blow : B₁ ⊆ B_low := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, fun hH => by
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hH).2; omega⟩
  have hB01_disj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hB2_eq : B_low \ (B₀ ∪ B₁) = B₂ := by
    ext x; simp only [B_low, B_high, B₀, B₁, B₂, B0_of, B1_of, B2_of, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxB, hnot3⟩, hnot01⟩
      refine ⟨hxB, ?_⟩
      have hle2 : (T_of F x).card ≤ 2 := by by_contra hgt; exact hnot3 ⟨hxB, by omega⟩
      have hne0 : (T_of F x).card ≠ 0 := fun h0 => hnot01 (Or.inl ⟨hxB, h0⟩)
      have hne1 : (T_of F x).card ≠ 1 := fun h1 => hnot01 (Or.inr ⟨hxB, h1⟩)
      omega
    · rintro ⟨hxB, h2⟩
      refine ⟨⟨hxB, fun ⟨_, h3⟩ => by omega⟩, fun h => ?_⟩
      rcases h with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  have hB01_sub_Blow : B₀ ∪ B₁ ⊆ B_low := Finset.union_subset hB0_sub_Blow hB1_sub_Blow
  have hB2_card : B₂.card + (B₀.card + B₁.card) = b' := by
    rw [← hB2_eq, ← Finset.card_union_of_disjoint hB01_disj]
    exact Finset.card_sdiff_add_card_eq_card hB01_sub_Blow
  have hC0_sub_U : C₀ ⊆ U := Finset.filter_subset _ _
  have hC0_sub_D0 : C₀ ⊆ D0_of F B := fun y hy =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
  have hb'_ge3 : 3 ≤ b' := by rcases hmode with ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
  -- Step 1: Reserved matching M (since B₀.card < C₀.card ≤ D0.card, Branch 2 of exists_reserved_matching_gen is IMPOSSIBLE!)
  have hx2_ex : ∃ x ∈ B, 2 ≤ (T_of F x).card := by
    obtain ⟨x, hxB, hx3⟩ := hx3_ex; exact ⟨x, hxB, by omega⟩
  have hM_ex := exists_reserved_matching_gen L B hB hlin hcov hx2_ex hu7 hub
  have hM_branch1 : ∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧ C₀ ⊆ Vcov M ∧
      (∀ y ∈ U,
        (hitB_of F B y = 0 → y ∉ C₀ → ((F \ M).filter (fun a => y ∈ a)).card ≤ U.card - 3) ∧
        (hitB_of F B y = 0 → y ∈ C₀ → ((F \ M).filter (fun a => y ∈ a)).card ≤ U.card - 2) ∧
        (hitB_of F B y = 1 → ((F \ M).filter (fun a => y ∈ a)).card ≤ U.card - 2)) := by
    rcases hM_ex with ⟨M, hMF, hMpd, hMd, hScov⟩ | ⟨_, _, _, hB0_ge, _⟩
    · refine ⟨M, hMF, hMpd, hMd, ?_, fun y hyU => ?_⟩
      · intro y hyC
        have hyU := (Finset.mem_filter.mp hyC).1
        have hy0 := (Finset.mem_filter.mp hyC).2.1
        have hyT := (Finset.mem_filter.mp hyC).2.2
        exact hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, by change (U_of B).card - 2 ≤ (T_of F y).card; omega⟩⟩)
      · have hTy_le : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
        have hR_sub : (F \ M).filter (fun a => y ∈ a) ⊆ T_of F y := Finset.filter_subset_filter _ Finset.sdiff_subset
        have hR_cov : y ∈ Vcov M → ((F \ M).filter (fun a => y ∈ a)).card + 1 ≤ (T_of F y).card := by
          intro hc
          obtain ⟨m, hmM, hym⟩ := mem_Vcov_iff.mp hc
          have hmT : m ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
          have hsub : (F \ M).filter (fun a => y ∈ a) ⊆ (T_of F y).erase m := fun a ha => by
            obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp haFM).2 (h ▸ hmM),
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haFM).1, hya⟩⟩
          have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one hmT; omega
        refine ⟨fun h0 hnotC => ?_, fun h0 hC => ?_, fun h1 => ?_⟩
        · have hne : (T_of F y).card ≠ U.card - 1 := fun hT => hnotC (Finset.mem_filter.mpr ⟨hyU, h0, hT⟩)
          by_cases hge : U.card - 2 ≤ (T_of F y).card
          · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨h0, hge⟩⟩)); omega
          · have := Finset.card_le_card hR_sub; omega
        · have hT : (T_of F y).card = U.card - 1 := (Finset.mem_filter.mp hC).2.2
          have hge : (U_of B).card - 2 ≤ (T_of (LU_of L B) y).card := by change U.card - 2 ≤ (T_of F y).card; omega
          have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨h0, hge⟩⟩)); omega
        · by_cases heq : (T_of F y).card = U.card - 1
          · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨h1, heq⟩⟩)); omega
          · have := Finset.card_le_card hR_sub; omega
    · change (D0_of F B).card + 2 ≤ B₀.card at hB0_ge
      have hle := Finset.card_le_card hC0_sub_D0; omega
  obtain ⟨M, hMF, hMpd, hMd, hC0_cov, hR_good⟩ := hM_branch1
  -- Step 2: Partition C₀ = C0_01 ∪ Y_C with |C0_01| = |B₀| + |B₁|, |Y_C| = |C₀| - |B₀| - |B₁| ≤ |B₂|!
  have hB01_le_C0 : (B₀ ∪ B₁).card ≤ C₀.card := by
    rw [Finset.card_union_of_disjoint hB01_disj]; omega
  obtain ⟨C0_01, hC001_sub, hC001_card⟩ := Finset.exists_subset_card_eq hB01_le_C0
  let Y_C := C₀ \ C0_01
  have hYC_sub : Y_C ⊆ C₀ := Finset.sdiff_subset
  have hYC_card : Y_C.card = C₀.card - B₀.card - B₁.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC001_sub
    change Y_C.card + C0_01.card = C₀.card at h1
    rw [Finset.card_union_of_disjoint hB01_disj] at hC001_card; omega
  have hYC_le_B2 : Y_C.card ≤ B₂.card := by omega
  let d0 : Fin n := ⟨0, by omega⟩
  obtain ⟨φ01, hφ01_mem, hφ01_inj⟩ := exists_inj_fin C0_01 (B₀ ∪ B₁) d0 (by omega)
  obtain ⟨ψ, hψ_B2, hψ_inj⟩ := exists_inj_fin Y_C B₂ d0 hYC_le_B2
  -- Step 3: Shared-color extension d of F \ M on (Y_C, ψ)!
  obtain ⟨d, hd_prop, hd_shared⟩ := k_shared_color_extension_gen L B hB hlin hcov Db (by omega) hdb
    hu0_ge4 hub hq_le M hMF hMpd hMd hC0_cov Y_C hYC_sub ψ hψ_B2 hψ_inj
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  let lists₀ (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hlists₀_ge : ∀ e ∈ G, (n - 1) - (R e.1).card - (R e.2).card ≤ (lists₀ e).card := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le ((R e.1).image d) ((R e.2).image d)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists₀]; omega
  -- Shared-color bonus: for y ∈ Y_C, |lists₀ (ψ y, y)| ≥ (n - 1) - (R (ψ y)).card - (R y).card + 1!
  have hlists₀_shared : ∀ y ∈ Y_C, (n - 1) - (R (ψ y)).card - (R y).card + 1 ≤ (lists₀ (ψ y, y)).card := by
    intro y hyY
    obtain ⟨c_sh, hc1, hc2⟩ := hd_shared y hyY
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R (ψ y)).image d ∪ (R y).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R (ψ y)).image d) ((R y).image d)
    have hinter_pos : 1 ≤ (((R (ψ y)).image d) ∩ ((R y).image d)).card :=
      Finset.card_pos.mpr ⟨c_sh, Finset.mem_inter.mpr ⟨hc1, hc2⟩⟩
    have h3 : ((R (ψ y)).image d).card ≤ (R (ψ y)).card := Finset.card_image_le
    have h4 : ((R y).image d).card ≤ (R y).card := Finset.card_image_le
    have hRx : (R (ψ y)).card ≤ 2 := by
      have hle : (R (ψ y)).card ≤ (T_of F (ψ y)).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have := (Finset.mem_filter.mp (hψ_B2 y hyY)).2; omega
    have hRy : (R y).card ≤ U.card - 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (deg_LU_u_le hlin hcov (hC0_sub_U (hYC_sub hyY)))
    dsimp only [lists₀]; omega
  -- Step 4: Stage 1 — Color G_high via König-Galvin!
  let G_high := G.filter (fun e => e.1 ∈ B_high)
  let G_low := G.filter (fun e => e.1 ∈ B_low)
  have hG_part : ∀ e ∈ G, e ∈ G_high ∨ e ∈ G_low := fun e he => by
    have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    by_cases h : e.1 ∈ B_high
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hxB, h⟩⟩)
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  have hGH_row : ∀ x : Fin n, (G_high.filter (fun e => e.1 = x)).card ≤ KH := fun x => by
    by_cases hx : x ∈ B_high
    · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x) (Finset.filter_subset _ _) :
        G_high.filter (fun e => e.1 = x) ⊆ G.filter (fun e => e.1 = x))
      rw [crossG_row_eq_nonhit hB hlin hcov (hBhigh_sub hx)] at h1
      exact h1.trans (hrowH x hx)
    · have : G_high.filter (fun e => e.1 = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h => hx (h ▸ (Finset.mem_filter.mp he).2)
      rw [this, Finset.card_empty]; omega
  have hGH_col : ∀ y : Fin n, (G_high.filter (fun e => e.2 = y)).card ≤ KH := fun y => by
    by_cases hy : y ∈ U
    · rw [crossG_col_subset_eq_nonhit hB hBhigh_sub hlin hcov hy]; exact hcolH y hy
    · have : G_high.filter (fun e => e.2 = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he h =>
          hy (h ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2)
      rw [this, Finset.card_empty]; omega
  have hGH_list : ∀ e ∈ G_high, KH ≤ (lists₀ e).card := fun e heH => by
    obtain ⟨heG, hxH⟩ := Finset.mem_filter.mp heH
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2
    have hRx : (R e.1).card ≤ (T_of F e.1).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hRy : (R e.2).card ≤ (T_of F e.2).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have h1 := hlists₀_ge e heG
    have h2 := hlistH e.1 hxH e.2 hyU (crossG_mem_not_hit hlin heG)
    omega
  obtain ⟨cH, hcH_mem, hcH_prop⟩ := konig_galvin_color_bipartite G_high KH z0 lists₀ hGH_row hGH_col hGH_list
  -- Step 5: Build M_top covering ALL of C₀ (C0_01 ↦ B₀ ∪ B₁ bijectively, Y_C ↦ B₂ injectively)!
  let usedH (y : Fin n) : Finset (Fin (n - 1)) := (G_high.filter (fun f => f.2 = y)).image cH
  let lists₁ (e : Fin n × Fin n) : Finset (Fin (n - 1)) := lists₀ e \ usedH e.2
  have hcol_split : ∀ y ∈ U,
      (G_low.filter (fun e => e.2 = y)).card + (G_high.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card := by
    intro y hyU
    have hdisj : Disjoint (G_low.filter (fun e => e.2 = y)) (G_high.filter (fun e => e.2 = y)) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    have hunion : G_low.filter (fun e => e.2 = y) ∪ G_high.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨heL, h2⟩ | ⟨heH, h2⟩)
        · exact ⟨(Finset.mem_filter.mp heL).1, h2⟩
        · exact ⟨(Finset.mem_filter.mp heH).1, h2⟩
      · rintro ⟨heG, h2⟩
        rcases hG_part e heG with hH | hL
        · exact Or.inr ⟨hH, h2⟩
        · exact Or.inl ⟨hL, h2⟩
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h1
    have h2 := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at h2
    omega
  -- Every (x, y) with x ∈ B and y ∈ C₀ is in G (because hitB(y) = 0)!
  have hC0_pair_in_G : ∀ x ∈ B, ∀ y ∈ C₀, (x, y) ∈ G := by
    intro x hxB y hyC
    have hyU : y ∈ U := hC0_sub_U hyC
    have hyhit : hitB_of F B y = 0 := (Finset.mem_filter.mp hyC).2.1
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxB)
    obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
    have hab : a ≠ B := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hya)
    have haU_lt : (a ∩ U).card < 2 := by
      by_contra hge
      have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, haL⟩, by change 2 ≤ (a ∩ U).card; omega⟩
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨a, Finset.mem_filter.mpr ⟨haF, hya, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
      omega
    have haB_le : (a ∩ B).card ≤ 1 := hlin a haL B hB hab
    have hadd := block_inter_B_add_inter_U B a
    have ha_eq : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exact hxa
        · rw [Finset.mem_singleton.mp h2]; exact hya
      have hcard : a.card ≤ (pairOf (x, y)).card := by
        dsimp only [pairOf]; rw [Finset.card_pair hxy]
        change (a ∩ U_of B).card < 2 at haU_lt; omega
      exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, ha_eq ▸ haL⟩
  let φ_all (y : Fin n) : Fin n := if y ∈ C0_01 then φ01 y else ψ y
  let M_top := C₀.image (fun y => (φ_all y, y))
  have hB01_disj_B2 : Disjoint (B₀ ∪ B₁) B₂ := by
    rw [← hB2_eq]; exact Finset.disjoint_sdiff
  have hφall_Blow : ∀ y ∈ C₀, φ_all y ∈ B_low := fun y hy => by
    dsimp only [φ_all]
    by_cases h1 : y ∈ C0_01
    · rw [if_pos h1]; exact hB01_sub_Blow (hφ01_mem y h1)
    · rw [if_neg h1]
      have hyY : y ∈ Y_C := Finset.mem_sdiff.mpr ⟨hy, h1⟩
      have hx2 : ψ y ∈ B₂ := hψ_B2 y hyY
      rw [← hB2_eq] at hx2; exact (Finset.mem_sdiff.mp hx2).1
  have hφall_inj : Set.InjOn φ_all C₀ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1C : y₁ ∈ C₀ := Finset.mem_coe.mp hy₁
    have h2C : y₂ ∈ C₀ := Finset.mem_coe.mp hy₂
    dsimp only [φ_all] at heq
    by_cases h1 : y₁ ∈ C0_01 <;> by_cases h2 : y₂ ∈ C0_01
    · rw [if_pos h1, if_pos h2] at heq; exact hφ01_inj h1 h2 heq
    · rw [if_pos h1, if_neg h2] at heq
      exact (Finset.disjoint_left.mp hB01_disj_B2 (hφ01_mem y₁ h1) (heq ▸ hψ_B2 y₂ (Finset.mem_sdiff.mpr ⟨h2C, h2⟩))).elim
    · rw [if_neg h1, if_pos h2] at heq
      exact (Finset.disjoint_left.mp hB01_disj_B2 (hφ01_mem y₂ h2) (heq.symm ▸ hψ_B2 y₁ (Finset.mem_sdiff.mpr ⟨h1C, h1⟩))).elim
    · rw [if_neg h1, if_neg h2] at heq
      exact hψ_inj (Finset.mem_sdiff.mpr ⟨h1C, h1⟩) (Finset.mem_sdiff.mpr ⟨h2C, h2⟩) heq
  have hMtop_sub : M_top ⊆ G_low := fun e he => by
    obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp he
    have hxL := hφall_Blow y hyC
    exact Finset.mem_filter.mpr ⟨hC0_pair_in_G (φ_all y) (hBlow_sub hxL) y hyC, hxL⟩
  have hMtop_match : isMatching M_top := by
    intro e he f hf hne hadj
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
    rcases hadj with h1 | h2
    · exact hne (by have hy := hφall_inj hy₁ hy₂ h1; rw [hy])
    · exact hne (by dsimp only at h2; rw [h2])
  -- X_C = ψ(Y_C), so X_C.card = Y_C.card = C₀.card - B₀.card - B₁.card!
  have hXC_eq : (M_top.image Prod.fst) \ (B₀ ∪ B₁) = Y_C.image ψ := by
    ext x; simp only [M_top, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x', y⟩, ⟨y', hyC, heq⟩, rfl⟩, hxnot01⟩
      have hx' : x' = φ_all y' := (congrArg Prod.fst heq).symm
      rw [hx'] at hxnot01 ⊢
      have hy_not01 : y' ∉ C0_01 := fun h1 => hxnot01 (by dsimp only [φ_all]; rw [if_pos h1]; exact hφ01_mem y' h1)
      refine ⟨y', Finset.mem_sdiff.mpr ⟨hyC, hy_not01⟩, ?_⟩
      dsimp only [φ_all]; rw [if_neg hy_not01]
    · rintro ⟨y, hyY, rfl⟩
      obtain ⟨hyC, hy_not01⟩ := Finset.mem_sdiff.mp hyY
      refine ⟨⟨(ψ y, y), ⟨y, hyC, by dsimp only [φ_all]; rw [if_neg hy_not01]⟩, rfl⟩,
        fun h01 => Finset.disjoint_left.mp hB01_disj_B2 h01 (hψ_B2 y hyY)⟩
  have hXC_card : ((M_top.image Prod.fst) \ (B₀ ∪ B₁)).card = C₀.card - B₀.card - B₁.card := by
    rw [hXC_eq, Finset.card_image_of_injOn hψ_inj, hYC_card]
  -- Every x ∈ B₀ ∪ B₁ is matched by M_top (because φ01 : C0_01 → B₀ ∪ B₁ is injective between equal-size sets)!
  have hB01_matched : ∀ x ∈ B₀ ∪ B₁, ∃ e ∈ M_top, e.1 = x := by
    have hsurj : C0_01.image φ01 = B₀ ∪ B₁ := Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ01_mem y hy)
      (by rw [Finset.card_image_of_injOn hφ01_inj, hC001_card])
    intro x hx
    obtain ⟨y, hy01, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ hx)
    exact ⟨(φ_all y, y), Finset.mem_image.mpr ⟨y, hC001_sub hy01, rfl⟩, by dsimp only [φ_all]; rw [if_pos hy01]⟩
  let G0 := G_low \ M_top
  have hcol_Ghigh_le : ∀ y ∈ U, (G_high.filter (fun e => e.2 = y)).card ≤ B_high.card := fun y _ => by
    have himg : (G_high.filter (fun e => e.2 = y)).image Prod.fst ⊆ B_high := fun x hx => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hinj : Set.InjOn Prod.fst (↑(G_high.filter (fun e => e.2 = y)) : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ heq =>
      Prod.ext heq ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm)
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  have hcol_Glow_le : ∀ y ∈ U, (G_low.filter (fun e => e.2 = y)).card ≤ b' := fun y _ => by
    have himg : (G_low.filter (fun e => e.2 = y)).image Prod.fst ⊆ B_low := fun x hx => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hinj : Set.InjOn Prod.fst (↑(G_low.filter (fun e => e.2 = y)) : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ heq =>
      Prod.ext heq ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm)
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  have hcol_G0_le : ∀ y ∈ U, (G0.filter (fun e => e.2 = y)).card ≤ b' := fun y hyU =>
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hcol_Glow_le y hyU)
  let D0_eff := U.filter (fun y => (G0.filter (fun e => e.2 = y)).card = b')
  let W1_eff := U.filter (fun y => (G0.filter (fun e => e.2 = y)).card = b' - 1)
  have hcol_G0_top : ∀ y ∈ C₀,
      (G0.filter (fun e => e.2 = y)).card + 1 = (G_low.filter (fun e => e.2 = y)).card := by
    intro y hyC
    have he₀M : (φ_all y, y) ∈ M_top := Finset.mem_image.mpr ⟨y, hyC, rfl⟩
    have hfilt : G0.filter (fun e => e.2 = y) = (G_low.filter (fun e => e.2 = y)).erase (φ_all y, y) := by
      ext e; simp only [G0, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨heG, he_not⟩, h2⟩; exact ⟨fun h => he_not (h ▸ he₀M), heG, h2⟩
      · rintro ⟨hne, heG, h2⟩
        exact ⟨⟨heG, fun hM => hMtop_match e hM (φ_all y, y) he₀M hne (Or.inr h2)⟩, h2⟩
    rw [hfilt]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hMtop_sub he₀M, rfl⟩)
  have hcol_G0_nottop : ∀ y ∈ U, y ∉ C₀ →
      (G0.filter (fun e => e.2 = y)).card = (G_low.filter (fun e => e.2 = y)).card := by
    intro y _ hy_not
    congr 1; ext e; simp only [G0, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heG, _⟩, h2⟩; exact ⟨heG, h2⟩
    · rintro ⟨heG, h2⟩
      refine ⟨⟨heG, fun hM => ?_⟩, h2⟩
      obtain ⟨y', hy'C, rfl⟩ := Finset.mem_image.mp hM
      exact hy_not (h2 ▸ hy'C)
  have hlists₁_ge : ∀ e ∈ G_low,
      (n - 1) - (R e.1).card - (R e.2).card - (G_high.filter (fun f => f.2 = e.2)).card ≤ (lists₁ e).card := by
    intro e heL
    have h1 := Finset.card_sdiff_add_card_inter (lists₀ e) (usedH e.2)
    have h2 : (lists₀ e ∩ usedH e.2).card ≤ (usedH e.2).card := Finset.card_le_card Finset.inter_subset_right
    have h3 : (usedH e.2).card ≤ (G_high.filter (fun f => f.2 = e.2)).card := Finset.card_image_le
    have h4 := hlists₀_ge e (Finset.mem_filter.mp heL).1
    dsimp only [lists₁]; omega
  have hlists₁_main : ∀ e ∈ G0,
      ((if e.1 ∈ B₀ then b' else if e.1 ∈ B₁ then b' - 1 else b' - 2) +
       (if e.2 ∈ D0_eff then 2 else if e.2 ∈ W1_eff then 1 else 0)) ≤ (lists₁ e).card := by
    intro e he0
    have heL : e ∈ G_low := (Finset.mem_sdiff.mp he0).1
    have heG : e ∈ G := (Finset.mem_filter.mp heL).1
    have hyU : e.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2
    have hL1 := hlists₁_ge e heL
    have hcs := hcol_split e.2 hyU
    have hcolH_le := hcol_Ghigh_le e.2 hyU
    have hRx : (R e.1).card ≤ if e.1 ∈ B₀ then 0 else if e.1 ∈ B₁ then 1 else 2 := by
      have hle : (R e.1).card ≤ (T_of F e.1).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      by_cases hx0 : e.1 ∈ B₀
      · rw [if_pos hx0]; have := (Finset.mem_filter.mp hx0).2; omega
      · rw [if_neg hx0]
        by_cases hx1 : e.1 ∈ B₁
        · rw [if_pos hx1]; have := (Finset.mem_filter.mp hx1).2; omega
        · rw [if_neg hx1]; have := hBlow_deg2 e.1 (Finset.mem_filter.mp heL).2; omega
    have hRy_all : (R e.2).card ≤ U.card - 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (deg_LU_u_le hlin hcov hyU)
    have ⟨hR0, hR0C, hR1⟩ := hR_good e.2 hyU
    change hitB_of F B e.2 = 0 → e.2 ∉ C₀ → (R e.2).card ≤ U.card - 3 at hR0
    change hitB_of F B e.2 = 0 → e.2 ∈ C₀ → (R e.2).card ≤ U.card - 2 at hR0C
    change hitB_of F B e.2 = 1 → (R e.2).card ≤ U.card - 2 at hR1
    by_cases hyC : e.2 ∈ C₀
    · have hh0 : hitB_of F B e.2 = 0 := (Finset.mem_filter.mp hyC).2.1
      have hR := hR0C hh0 hyC
      have hct := hcol_G0_top e.2 hyC
      have hcol_le := hcol_Glow_le e.2 hyU
      have hy_notD0 : e.2 ∉ D0_eff := fun h => by have := (Finset.mem_filter.mp h).2; omega
      rw [if_neg hy_notD0]
      by_cases hyW1 : e.2 ∈ W1_eff
      · rw [if_pos hyW1]
        by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
      · rw [if_neg hyW1]
        by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
    · have hc0 := hcol_G0_nottop e.2 hyU hyC
      by_cases hyD0 : e.2 ∈ D0_eff
      · rw [if_pos hyD0]
        have hcD : (G0.filter (fun f => f.2 = e.2)).card = b' := (Finset.mem_filter.mp hyD0).2
        by_cases hh0 : hitB_of F B e.2 = 0
        · have hR := hR0 hh0 hyC
          by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
        · by_cases hh1 : hitB_of F B e.2 = 1
          · have hR := hR1 hh1
            by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
          · by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
      · rw [if_neg hyD0]
        by_cases hyW1 : e.2 ∈ W1_eff
        · rw [if_pos hyW1]
          have hcW : (G0.filter (fun f => f.2 = e.2)).card = b' - 1 := (Finset.mem_filter.mp hyW1).2
          by_cases hh0 : hitB_of F B e.2 = 0
          · have hR := hR0 hh0 hyC
            by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
          · by_cases hh1 : hitB_of F B e.2 = 1
            · have hR := hR1 hh1
              by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
            · by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
        · rw [if_neg hyW1]
          by_cases hx0 : e.1 ∈ B₀ <;> by_cases hx1 : e.1 ∈ B₁ <;> simp only [hx0, hx1, ↓reduceIte] at hRx ⊢ <;> omega
  -- Every e ∈ M_top has b' ≤ (lists₁ e).card (using shared-color +1 when y ∈ Y_C)!
  have hMtop_lists : ∀ e ∈ M_top, e.1 ∈ B_low ∧ b' ≤ (lists₁ e).card := by
    intro e heM
    obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp heM
    have hyU : y ∈ U := hC0_sub_U hyC
    have hxL : φ_all y ∈ B_low := hφall_Blow y hyC
    have hcolH_le := hcol_Ghigh_le y hyU
    have hRy : (R y).card ≤ U.card - 2 := (hR_good y hyU).2.1 (Finset.mem_filter.mp hyC).2.1 hyC
    refine ⟨hxL, ?_⟩
    by_cases hy01 : y ∈ C0_01
    · have hL1 := hlists₁_ge (φ_all y, y) (hMtop_sub heM)
      have hx01 : φ_all y ∈ B₀ ∪ B₁ := by dsimp only [φ_all]; rw [if_pos hy01]; exact hφ01_mem y hy01
      have hRx : (R (φ_all y)).card ≤ 1 := by
        have hle : (R (φ_all y)).card ≤ (T_of F (φ_all y)).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        rcases Finset.mem_union.mp hx01 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      dsimp only at hL1; omega
    · have hyY : y ∈ Y_C := Finset.mem_sdiff.mpr ⟨hyC, hy01⟩
      have hφeq : φ_all y = ψ y := by dsimp only [φ_all]; rw [if_neg hy01]
      rw [hφeq]
      have hL0 := hlists₀_shared y hyY
      have h1 := Finset.card_sdiff_add_card_inter (lists₀ (ψ y, y)) (usedH y)
      have h2 : (lists₀ (ψ y, y) ∩ usedH y).card ≤ (usedH y).card := Finset.card_le_card Finset.inter_subset_right
      have h3 : (usedH y).card ≤ (G_high.filter (fun f => f.2 = y)).card := Finset.card_image_le
      have hRx : (R (ψ y)).card ≤ 2 := by
        have hle : (R (ψ y)).card ≤ (T_of F (ψ y)).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have := (Finset.mem_filter.mp (hψ_B2 y hyY)).2; omega
      dsimp only [lists₁]; omega
  -- Row bounds & XC mode check
  have hGlow_sub_prod : G_low ⊆ B_low ×ˢ U := fun e he => by
    obtain ⟨heG, hxL⟩ := Finset.mem_filter.mp he
    exact Finset.mem_product.mpr ⟨hxL, (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).2⟩
  have hrow0 : ∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' := by
    rcases hmode with ⟨_, _, h, _, _⟩ | ⟨_, h, _, _, _⟩
    · exact h
    · intro x hx; have := h x hx; omega
  have hrow1 : ∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 1 := by
    rcases hmode with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩
    · exact h
    · intro x hx; have := h x hx; omega
  have hrow2 : ∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2 := by
    rcases hmode with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩
    · exact h
    · intro x hx; have := h x hx; omega
  have hrow_B0_G : ∀ x ∈ B₀, (G.filter (fun e => e.1 = x)).card ≤ b' := fun x hx => by
    rw [crossG_row_eq_nonhit hB hlin hcov (Finset.mem_filter.mp hx).1]; exact hrow0 x hx
  have hrow_B1_G : ∀ x ∈ B₁, (G.filter (fun e => e.1 = x)).card ≤ b' - 1 := fun x hx => by
    rw [crossG_row_eq_nonhit hB hlin hcov (Finset.mem_filter.mp hx).1]; exact hrow1 x hx
  have hrow_B2_G : ∀ x ∈ B_low \ (B₀ ∪ B₁), (G.filter (fun e => e.1 = x)).card ≤ b' - 2 := fun x hx => by
    rw [crossG_row_eq_nonhit hB hlin hcov (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1]; exact hrow2 x hx
  have hrow_all_G0 : ∀ x ∈ B_low, (G0.filter (fun e => e.1 = x)).card ≤ b' := fun x hxL => by
    have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x)
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) : G0.filter (fun e => e.1 = x) ⊆ G.filter (fun e => e.1 = x))
    by_cases hx0 : x ∈ B₀
    · exact h1.trans (hrow_B0_G x hx0)
    · by_cases hx1 : x ∈ B₁
      · have := hrow_B1_G x hx1; omega
      · have := hrow_B2_G x (Finset.mem_sdiff.mpr ⟨hxL, fun h => by
          rcases Finset.mem_union.mp h with a | b; exact hx0 a; exact hx1 b⟩); omega
  have hrow_top_sub : ∀ e ∈ M_top, (G0.filter (fun f => f.1 = e.1)).card + 1 ≤ (G.filter (fun f => f.1 = e.1)).card := by
    intro e heM
    have hsub : G0.filter (fun f => f.1 = e.1) ⊆ (G.filter (fun f => f.1 = e.1)).erase e := fun f hf => by
      obtain ⟨hf0, hf1⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfL, hf_notM⟩ := Finset.mem_sdiff.mp hf0
      exact Finset.mem_erase.mpr ⟨fun h => hf_notM (h ▸ heM), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfL).1, hf1⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hMtop_sub heM)).1, rfl⟩ :
      e ∈ G.filter (fun f => f.1 = e.1))
    omega
  have hXC_mode : ((M_top.image Prod.fst) \ (B₀ ∪ B₁)).card ≤ 1 ∨
      (4 ≤ b' ∧
       (∀ x ∈ B_low, (G0.filter (fun e => e.1 = x)).card ≤ b' - 3) ∧
       (U.filter (fun y => b' - 2 ≤ (G0.filter (fun e => e.2 = y)).card)).card +
         ((M_top.image Prod.fst) \ (B₀ ∪ B₁)).card ≤ b' - 2) := by
    rcases hmode with ⟨_, hC1, _, _, _⟩ | ⟨hb'4, hr0', hr1', hr2', hYf⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨hb'4, fun x hxL => ?_, ?_⟩
      · by_cases hx01 : x ∈ B₀ ∪ B₁
        · obtain ⟨e₀, he₀M, he₀1⟩ := hB01_matched x hx01
          have hsub := hrow_top_sub e₀ he₀M
          rw [he₀1] at hsub
          rcases Finset.mem_union.mp hx01 with h0 | h1
          · have hG := hr0' x h0
            rw [← crossG_row_eq_nonhit hB hlin hcov (Finset.mem_filter.mp h0).1] at hG
            change (G.filter (fun e => e.1 = x)).card ≤ b' - 2 at hG; omega
          · have hG := hr1' x h1
            rw [← crossG_row_eq_nonhit hB hlin hcov (Finset.mem_filter.mp h1).1] at hG
            change (G.filter (fun e => e.1 = x)).card ≤ b' - 2 at hG; omega
        · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x)
            (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) : G0.filter (fun e => e.1 = x) ⊆ G.filter (fun e => e.1 = x))
          have hG := hr2' x (Finset.mem_sdiff.mpr ⟨hxL, hx01⟩)
          rw [← crossG_row_eq_nonhit hB hlin hcov (hBlow_sub hxL)] at hG
          change (G.filter (fun e => e.1 = x)).card ≤ b' - 3 at hG; omega
      · have hsubY : U.filter (fun y => b' - 2 ≤ (G0.filter (fun e => e.2 = y)).card) ⊆
            U.filter (fun y => b' - 2 + (if y ∈ C₀ then 1 else 0) ≤
              (B_low.filter (fun x => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card) := by
          intro y hy
          obtain ⟨hyU, hdeg⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
          have hcol_eq : (G_low.filter (fun e => e.2 = y)).card =
              (B_low.filter (fun x => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card :=
            crossG_col_subset_eq_nonhit hB hBlow_sub hlin hcov hyU
          by_cases hyC : y ∈ C₀
          · rw [if_pos hyC, ← hcol_eq, ← hcol_G0_top y hyC]; omega
          · rw [if_neg hyC, ← hcol_eq, ← hcol_G0_nottop y hyU hyC]; omega
        have h1 := Finset.card_le_card hsubY; omega
  obtain ⟨cL, hcL_mem, hcL_prop⟩ := color_Glow_6tier_shared B_low U B₀ B₁ D0_eff W1_eff G_low M_top b' hb'_ge3
    z0 lists₁ hGlow_sub_prod hMtop_sub hMtop_match hMtop_lists hB01_disj
    hrow_all_G0
    (fun e heM hx0 => by change (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 1; have := hrow_top_sub e heM; have := hrow_B0_G e.1 hx0; omega)
    (fun x hx1 => (Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x)
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))).trans (hrow_B1_G x hx1))
    (fun e heM hx1 => by change (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 2; have := hrow_top_sub e heM; have := hrow_B1_G e.1 hx1; omega)
    (fun x hx2 => (Finset.card_le_card (Finset.filter_subset_filter (fun (e : Fin n × Fin n) => e.1 = x)
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))).trans (hrow_B2_G x hx2))
    (fun e heM hnot01 => by
      change (G0.filter (fun f => f.1 = e.1)).card ≤ b' - 3
      have := hrow_top_sub e heM
      have hxL := (hMtop_lists e heM).1
      have := hrow_B2_G e.1 (Finset.mem_sdiff.mpr ⟨hxL, hnot01⟩); omega)
    hcol_G0_le
    (fun y hy => by
      obtain ⟨hyU, hnot⟩ := Finset.mem_sdiff.mp hy
      have h1 := hcol_G0_le y hyU
      have hne : (G0.filter (fun e => e.2 = y)).card ≠ b' := fun h => hnot (Finset.mem_filter.mpr ⟨hyU, h⟩)
      change (G0.filter (fun e => e.2 = y)).card ≤ b' - 1; omega)
    (fun y hy => by
      obtain ⟨hyU, hnot⟩ := Finset.mem_sdiff.mp hy
      have h1 := hcol_G0_le y hyU
      have hne1 : (G0.filter (fun e => e.2 = y)).card ≠ b' := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyU, h⟩))
      have hne2 : (G0.filter (fun e => e.2 = y)).card ≠ b' - 1 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyU, h⟩))
      change (G0.filter (fun e => e.2 = y)).card ≤ b' - 2; omega)
    (fun e heM => by
      obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp heM
      exact hcol_Glow_le y (hC0_sub_U hyC))
    (fun e he0 hx0 => by have h := hlists₁_main e he0; rw [if_pos hx0] at h; exact h)
    (fun e he0 hx1 => by
      have h := hlists₁_main e he0
      have hnot0 : e.1 ∉ B₀ := Finset.disjoint_right.mp hB01_disj hx1
      rw [if_neg hnot0, if_pos hx1] at h; exact h)
    (fun e he0 hnot01 => by
      have h := hlists₁_main e he0
      have hnot0 : e.1 ∉ B₀ := fun h0 => hnot01 (Finset.mem_union_left _ h0)
      have hnot1 : e.1 ∉ B₁ := fun h1 => hnot01 (Finset.mem_union_right _ h1)
      rw [if_neg hnot0, if_neg hnot1] at h; exact h)
    hXC_mode
  -- Step 6: Merge cH and cL and call extend_from_coloring!
  let cG (e : Fin n × Fin n) : Fin (n - 1) := if e ∈ G_high then cH e else cL e
  have hcG_list : ∀ e ∈ G, cG e ∉ (R e.1).image d ∪ (R e.2).image d := by
    intro e heG
    rcases hG_part e heG with heH | heL
    · dsimp only [cG]; rw [if_pos heH]; exact (Finset.mem_sdiff.mp (hcH_mem e heH)).2
    · have hnotH : e ∉ G_high := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp heL).2).2 (Finset.mem_filter.mp h).2
      dsimp only [cG]; rw [if_neg hnotH]
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hcL_mem e heL)).1).2
  have hcG_prop : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → cG e ≠ cG f := by
    intro e heG f hfG hne hadj
    rcases hG_part e heG with heH | heL <;> rcases hG_part f hfG with hfH | hfL
    · dsimp only [cG]; rw [if_pos heH, if_pos hfH]; exact hcH_prop e heH f hfH hne hadj
    · have hnotH : f ∉ G_high := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hfL).2).2 (Finset.mem_filter.mp h).2
      dsimp only [cG]; rw [if_pos heH, if_neg hnotH]
      rcases hadj with h1 | h2
      · exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hfL).2).2 (h1 ▸ (Finset.mem_filter.mp heH).2)).elim
      · intro heq
        exact (Finset.mem_sdiff.mp (hcL_mem f hfL)).2
          (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, h2⟩, heq⟩)
    · have hnotH : e ∉ G_high := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp heL).2).2 (Finset.mem_filter.mp h).2
      dsimp only [cG]; rw [if_neg hnotH, if_pos hfH]
      rcases hadj with h1 | h2
      · exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp heL).2).2 (h1.symm ▸ (Finset.mem_filter.mp hfH).2)).elim
      · intro heq
        exact (Finset.mem_sdiff.mp (hcL_mem e heL)).2
          (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfH, h2.symm⟩, heq.symm⟩)
    · have hnotHe : e ∉ G_high := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp heL).2).2 (Finset.mem_filter.mp h).2
      have hnotHf : f ∉ G_high := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hfL).2).2 (Finset.mem_filter.mp h).2
      dsimp only [cG]; rw [if_neg hnotHe, if_neg hnotHf]
      exact hcL_prop e heL f hfL hne hadj
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d hd_prop cG hcG_list hcG_prop

end E19H3PeelV4


open Finset E19PairwiseBCollision E19H2R1H1 E19H3PeelV2 E19H3PeelV3 E19H3PeelV4 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn hsize hlin hcov
  rintro ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hC0_gt, hC0_le, ⟨KH, hrowH, hcolH, hlistH⟩, hmode⟩
  have hBU : (U_of b).card + b.card = n := card_U_add_card_B b
  have huU : 10 ≤ (U_of b).card := hu
  have hub : (U_of b).card ≤ b.card := by omega
  have hC0_eq : C0_of (LU_of L b) b =
      ((Finset.univ \ b).filter fun y =>
        (((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).filter fun e =>
          y ∈ e ∧ (e ∩ b).Nonempty).card = 0).filter fun y =>
        (((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).filter fun e => y ∈ e).card =
          (Finset.univ \ b).card - 1 := by
    ext y; constructor <;> intro hy
    · obtain ⟨hyU, h0, hT⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyU, h0⟩, hT⟩
    · obtain ⟨hyD, hT⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyU, h0⟩ := Finset.mem_filter.mp hyD
      exact Finset.mem_filter.mpr ⟨hyU, h0, hT⟩
  have hu0_ge4 : 4 ≤ (U_of b \ C0_of (LU_of L b) b).card := by
    have hC0_sub_U : C0_of (LU_of L b) b ⊆ U_of b := Finset.filter_subset _ _
    have hC0_sub_D0 : C0_of (LU_of L b) b ⊆ D0_of (LU_of L b) b := fun y hy =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hC0_sub_U
    have h2 := Finset.card_le_card hC0_sub_D0
    change (D0_of (LU_of L b) b).card + 10 ≤ (U_of b).card at hD0
    omega
  have hq_le : (3 * (U_of b).card - 5 + 3 * min (5 - 1) (((U_of b).card - 2) / 2)) / 2 + 1 ≤ n - 1 := by
    omega
  have hC0_gt' : (B0_of (LU_of L b) b).card + (B1_of (LU_of L b) b).card < (C0_of (LU_of L b) b).card := by
    rw [hC0_eq]; exact hC0_gt
  have hC0_le' : (C0_of (LU_of L b) b).card ≤ (b \ b.filter (fun x => 3 ≤ (T_of (LU_of L b) x).card)).card := by
    rw [hC0_eq]; exact hC0_le
  have hmode' :
      let F := LU_of L b
      let U := U_of b
      let B_high := b.filter (fun x => 3 ≤ (T_of F x).card)
      let B_low := b \ B_high
      let B₀ := B0_of F b
      let B₁ := B1_of F b
      let C₀ := C0_of F b
      let b' := B_low.card
      (3 ≤ b' ∧ C₀.card ≤ B₀.card + B₁.card + 1 ∧
        (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b') ∧
        (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 1) ∧
        (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2)) ∨
      (4 ≤ b' ∧
        (∀ x ∈ B₀, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
        (∀ x ∈ B₁, (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 2) ∧
        (∀ x ∈ B_low \ (B₀ ∪ B₁), (U.filter (fun y => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card ≤ b' - 3) ∧
        (U.filter (fun y => b' - 2 + (if y ∈ C₀ then 1 else 0) ≤
          (B_low.filter (fun x => ¬ ∃ a ∈ F, x ∈ a ∧ y ∈ a)).card)).card +
          (C₀.card - B₀.card - B₁.card) ≤ b' - 2) := by
    dsimp only; rw [hC0_eq]; exact hmode
  exact close_peel_shared_v4 (by omega) L b hb hsize hlin hcov 5 (by omega) hdeg
    ⟨xD, hxDb, by change (T_of (LU_of L b) xD).card = 5 at hxDeq; omega⟩
    (by omega) hub hu0_ge4 hq_le hC0_gt' hC0_le' KH hrowH hcolH hlistH hmode'
