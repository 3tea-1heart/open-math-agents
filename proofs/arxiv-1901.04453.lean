import OMAStatements.S_arxiv_1901_04453
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_arxiv_1901_04453 FirstOrder
namespace RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G]
abbrev S1 (S : Set G) : Set (Fin 1 → G) := {x | x 0 ∈ S}
theorem def_congr {α : Type*} {A B : Set (α → G)} (h : (Set.univ : Set G).Definable L A)
    (e : ∀ x, x ∈ B ↔ x ∈ A) : (Set.univ : Set G).Definable L B := by
  rw [Set.ext e]; exact h
theorem def_coord_const {α : Type*} (i : α) (a : G) :
    (Set.univ : Set G).Definable L {x : α → G | x i = a} := by
  have h : (Set.univ : Set G).Definable L {x : Fin 1 → G | x 0 ∈ ({a} : Set G)} :=
    Set.Definable.singleton_of_mem L (Set.mem_univ a)
  exact def_congr (h.preimage_comp (fun _ : Fin 1 => i)) fun x => Iff.rfl
theorem def_coord_eq {α : Type*} (i j : α) :
    (Set.univ : Set G).Definable L {x : α → G | x i = x j} :=
  ⟨(Language.Term.var i).equal (Language.Term.var j), by ext; simp⟩
theorem def_singleton {n : ℕ} (a : Fin n → G) : IsDefinable L ({a} : Set (Fin n → G)) :=
  def_congr (Set.definable_iInter_of_finite fun i => def_coord_const i (a i)) fun x => by
    simp [funext_iff]
theorem def_finite {n : ℕ} {A : Set (Fin n → G)} (hA : A.Finite) : IsDefinable L A := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | insert _ _ ih => exact (def_singleton _).union ih
theorem def_exists {α : Type*} {S : Set ((α ⊕ Fin 1) → G)}
    (hS : (Set.univ : Set G).Definable L S) :
    (Set.univ : Set G).Definable L {v : α → G | ∃ y : G, Sum.elim v (fun _ => y) ∈ S} :=
  def_congr hS.exists_of_finite fun v =>
    ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y 0, by
      have : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [← this]; exact hy⟩⟩
def DefFun (L : Language.{u, v}) [L.Structure G] {m n : ℕ}
    (F : (Fin m → G) → (Fin n → G)) : Prop :=
  (Set.univ : Set G).Definable L
    {z : Fin m ⊕ Fin n → G | ∀ j, F (z ∘ Sum.inl) j = z (Sum.inr j)}
theorem def_image {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {A : Set (Fin m → G)} (hA : IsDefinable L A) : IsDefinable L (F '' A) := by
  have h1 := hA.preimage_comp (Sum.inr : Fin m → Fin n ⊕ Fin m)
  have h2 := Set.Definable.preimage_comp (Sum.swap : Fin m ⊕ Fin n → Fin n ⊕ Fin m) hF
  refine def_congr (h1.inter h2).exists_of_finite fun v => ?_
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, fun j => rfl⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, funext h⟩
theorem defMap_restrict {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {A : Set (Fin m → G)} (hA : IsDefinable L A) :
    IsDefinableMap L (A := A) (B := F '' A) (fun a => ⟨F a, a, a.2, rfl⟩) := by
  refine def_congr ((hA.preimage_comp Sum.inl).inter hF) fun z => ?_
  constructor
  · rintro ⟨a, h1, h2⟩
    have h : z ∘ Sum.inl = a := funext fun i => (h1 i).symm
    refine ⟨?_, fun j => ?_⟩
    · change z ∘ Sum.inl ∈ A
      rw [h]; exact a.2
    · rw [h]; exact h2 j
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z ∘ Sum.inl, h1⟩, fun _ => rfl, h2⟩
theorem fiberSet_restrict {m n : ℕ} (F : (Fin m → G) → (Fin n → G))
    (A : Set (Fin m → G)) (b : (F '' A : Set (Fin n → G))) :
    fiberSet (A := A) (B := F '' A) (fun a => ⟨F a, a, a.2, rfl⟩) b =
      {x | x ∈ A ∧ F x = b.1} := by
  ext x
  constructor
  · rintro ⟨a, rfl, h⟩
    exact ⟨a.2, congrArg Subtype.val h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1⟩, rfl, Subtype.ext h2⟩
theorem wb_le {a b : WithBot ℕ}
    (h : ∀ k : ℕ, (k : WithBot ℕ) ≤ a → (k : WithBot ℕ) ≤ b) : a ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a => exact h a le_rfl
theorem wb_eq_iff {a : WithBot ℕ} {k : ℕ} :
    a = (k : WithBot ℕ) ↔ (k : WithBot ℕ) ≤ a ∧ ¬ ((k + 1 : ℕ) : WithBot ℕ) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot =>
    exact ⟨fun h => absurd h.symm WithBot.coe_ne_bot,
      fun h => absurd (le_bot_iff.1 h.1) WithBot.coe_ne_bot⟩
  | coe a =>
    constructor
    · intro h
      have h' : a = k := WithBot.coe_injective h
      subst h'
      exact ⟨le_rfl, fun h => by
        have h2 : a + 1 ≤ a := WithBot.coe_le_coe.1 h
        omega⟩
    · rintro ⟨h1, h2⟩
      have h1' : k ≤ a := WithBot.coe_le_coe.1 h1
      have h2' : ¬ k + 1 ≤ a := fun h => h2 (WithBot.coe_le_coe.2 h)
      have : a = k := by omega
      rw [this]; rfl
variable (R : MorleyRanking (G := G) L)
theorem zero_le_rank_iff {n : ℕ} {A : Set (Fin n → G)} (hA : IsDefinable L A) :
    ((0 : ℕ) : WithBot ℕ) ≤ R.rank A ↔ A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ← R.empty_rank hA]
  generalize R.rank A = a
  induction a using WithBot.recBotCoe with
  | bot => exact ⟨fun h => absurd (le_bot_iff.1 h) WithBot.coe_ne_bot, fun h => absurd rfl h⟩
  | coe a => exact ⟨fun _ => WithBot.coe_ne_bot, fun _ => WithBot.coe_le_coe.2 (Nat.zero_le _)⟩
theorem exists_rank_eq {n : ℕ} {A : Set (Fin n → G)} (hA : IsDefinable L A)
    (hne : A.Nonempty) : ∃ r : ℕ, R.rank A = (r : WithBot ℕ) := by
  have h := (zero_le_rank_iff R hA).2 hne
  generalize R.rank A = a at h
  induction a using WithBot.recBotCoe with
  | bot => exact absurd (le_bot_iff.1 h) WithBot.coe_ne_bot
  | coe a => exact ⟨a, rfl⟩
theorem rank_mono {n : ℕ} {A B : Set (Fin n → G)} (hA : IsDefinable L A)
    (hB : IsDefinable L B) (h : A ⊆ B) : R.rank A ≤ R.rank B := by
  refine wb_le fun k hk => ?_
  cases k with
  | zero => exact (zero_le_rank_iff R hB).2 (((zero_le_rank_iff R hA).1 hk).mono h)
  | succ k =>
    obtain ⟨P, hP, hP2⟩ := (R.disjoint_family hA k).1 hk
    exact (R.disjoint_family hB k).2
      ⟨P, hP, fun i => ⟨(hP2 i).1, (hP2 i).2.1.trans h, (hP2 i).2.2⟩⟩
theorem succ_le_rank_of_family {n : ℕ} {A : Set (Fin n → G)} (hA : IsDefinable L A) {k : ℕ}
    {ι : Type*} [Infinite ι] (P : ι → Set (Fin n → G))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (h : ∀ i, IsDefinable L (P i) ∧ P i ⊆ A ∧ (k : WithBot ℕ) ≤ R.rank (P i)) :
    ((k + 1 : ℕ) : WithBot ℕ) ≤ R.rank A :=
  (R.disjoint_family hA k).2 ⟨fun i => P (Infinite.natEmbedding ι i),
    fun _ _ hij => hd _ _ ((Infinite.natEmbedding ι).injective.ne hij), fun _ => h _⟩
theorem one_le_rank_iff {n : ℕ} {A : Set (Fin n → G)} (hA : IsDefinable L A) :
    ((0 + 1 : ℕ) : WithBot ℕ) ≤ R.rank A ↔ A.Infinite := by
  constructor
  · intro h
    obtain ⟨P, hP, h⟩ := (R.disjoint_family hA 0).1 h
    choose x hx using fun i => (zero_le_rank_iff R (h i).1).1 (h i).2.2
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.1 (hP hne) (hx i) (hij ▸ hx j)
    exact Set.infinite_of_injective_forall_mem hinj (fun i => (h i).2.1 (hx i))
  · intro h
    have := h.to_subtype
    refine succ_le_rank_of_family R hA (fun a : A => {a.1}) ?_ fun a =>
      ⟨def_singleton _, Set.singleton_subset_iff.2 a.2,
        (zero_le_rank_iff R (def_singleton _)).2 ⟨_, rfl⟩⟩
    intro i j hij
    rw [Set.disjoint_singleton]
    exact fun h => hij (Subtype.ext h)
theorem rank_eq_zero_iff {n : ℕ} {A : Set (Fin n → G)} (hA : IsDefinable L A) :
    R.rank A = ((0 : ℕ) : WithBot ℕ) ↔ A.Finite ∧ A.Nonempty := by
  rw [wb_eq_iff, zero_le_rank_iff R hA, one_le_rank_iff R hA, Set.not_infinite, and_comm]
theorem rank_eq_image_add {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {A : Set (Fin m → G)} (hA : IsDefinable L A) (k : ℕ)
    (hk : ∀ b ∈ F '' A, R.rank {x | x ∈ A ∧ F x = b} = (k : WithBot ℕ)) :
    R.rank A = R.rank (F '' A) + (k : WithBot ℕ) := by
  refine R.additivity (A := A) (B := F '' A) (fun a => ⟨F a, a, a.2, rfl⟩) hA
    (def_image hF hA) (defMap_restrict hF hA) ?_ k fun b => ?_
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rw [fiberSet_restrict]; exact hk b.1 b.2
theorem def_fiber_rank {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {A : Set (Fin m → G)} (hA : IsDefinable L A) (k : ℕ) :
    IsDefinable L {b | b ∈ F '' A ∧ R.rank {x | x ∈ A ∧ F x = b} = (k : WithBot ℕ)} := by
  refine def_congr (R.definability (A := A) (B := F '' A) (fun a => ⟨F a, a, a.2, rfl⟩) hA
    (def_image hF hA) (defMap_restrict hF hA) k) fun b => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨b, h1⟩, rfl, by rw [fiberSet_restrict]; exact h2⟩
  · rintro ⟨y, rfl, h2⟩
    rw [fiberSet_restrict] at h2
    exact ⟨y.2, h2⟩
theorem def_fiber {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {A : Set (Fin m → G)} (hA : IsDefinable L A) (b : Fin n → G) :
    IsDefinable L {x | x ∈ A ∧ F x = b} := by
  have h1 := (Set.definable_iInter_of_finite fun j : Fin n =>
    def_coord_const (L := L) (Sum.inr j : Fin m ⊕ Fin n) (b j))
  refine hA.inter (def_congr (Set.Definable.exists_of_finite (hF.inter h1)) fun x => ?_)
  constructor
  · intro h
    exact ⟨b, fun j => congrFun h j, by simp⟩
  · rintro ⟨y, h3, h2⟩
    have h2' : y = b := by simpa [funext_iff] using h2
    rw [h2'] at h3
    exact funext h3
theorem rank_image_of_finite_fibers {m n : ℕ} {F : (Fin m → G) → (Fin n → G)}
    (hF : DefFun L F) {A : Set (Fin m → G)} (hA : IsDefinable L A)
    (hfin : ∀ b, {x | x ∈ A ∧ F x = b}.Finite) : R.rank (F '' A) = R.rank A := by
  rw [rank_eq_image_add R hF hA 0 fun b hb => (rank_eq_zero_iff R (def_fiber hF hA b)).2
    ⟨hfin b, by obtain ⟨a, ha, h⟩ := hb; exact ⟨a, ha, h⟩⟩]
  exact (add_zero _).symm
theorem rank_image_of_injOn {m n : ℕ} {F : (Fin m → G) → (Fin n → G)}
    (hF : DefFun L F) {A : Set (Fin m → G)} (hA : IsDefinable L A)
    (hinj : Set.InjOn F A) : R.rank (F '' A) = R.rank A :=
  rank_image_of_finite_fibers R hF hA fun _ =>
    Set.Subsingleton.finite fun _ hx _ hy => hinj hx.1 hy.1 (hx.2.trans hy.2.symm)
theorem rank_eq_of_bijective {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)}
    (f : A → B) (hA : IsDefinable L A) (hB : IsDefinable L B) (hf : IsDefinableMap L f)
    (hbij : Function.Bijective f) : R.rank A = R.rank B := by
  rw [R.additivity f hA hB hf hbij.2 0 fun b => ?_]
  · exact add_zero _
  · obtain ⟨a, ha⟩ := hbij.2 b
    have : fiberSet f b = {a.1} := by
      ext x
      constructor
      · rintro ⟨y, rfl, hy⟩
        exact congrArg Subtype.val (hbij.1 (hy.trans ha.symm))
      · rintro rfl
        exact ⟨a, rfl, ha⟩
    rw [this]
    exact (rank_eq_zero_iff R (def_singleton _)).2 ⟨Set.finite_singleton _, ⟨_, rfl⟩⟩
theorem le_rank_union (k : ℕ) : ∀ {n : ℕ} {A B : Set (Fin n → G)}, IsDefinable L A →
    IsDefinable L B → (k : WithBot ℕ) ≤ R.rank (A ∪ B) →
    (k : WithBot ℕ) ≤ R.rank A ∨ (k : WithBot ℕ) ≤ R.rank B := by
  induction k with
  | zero =>
    intro n A B hA hB h
    have h := (zero_le_rank_iff R (hA.union hB)).1 h
    rw [Set.union_nonempty] at h
    exact h.imp (zero_le_rank_iff R hA).2 (zero_le_rank_iff R hB).2
  | succ k ih =>
    intro n A B hA hB h
    obtain ⟨P, hP, h2⟩ := (R.disjoint_family (hA.union hB) k).1 h
    have key : ∀ i, (k : WithBot ℕ) ≤ R.rank (P i ∩ A) ∨ (k : WithBot ℕ) ≤ R.rank (P i ∩ B) :=
      fun i => ih ((h2 i).1.inter hA) ((h2 i).1.inter hB) (by
        rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 (h2 i).2.1]; exact (h2 i).2.2)
    have aux : ∀ C : Set (Fin n → G), IsDefinable L C →
        {i | (k : WithBot ℕ) ≤ R.rank (P i ∩ C)}.Infinite →
        ((k + 1 : ℕ) : WithBot ℕ) ≤ R.rank C := by
      intro C hC hinf
      have := hinf.to_subtype
      exact succ_le_rank_of_family R hC
        (fun i : {i | (k : WithBot ℕ) ≤ R.rank (P i ∩ C)} => P i.1 ∩ C)
        (fun i j hij => (hP fun h => hij (Subtype.ext h)).mono
          Set.inter_subset_left Set.inter_subset_left)
        fun i => ⟨(h2 i.1).1.inter hC, Set.inter_subset_right, i.2⟩
    by_cases hinf : {i | (k : WithBot ℕ) ≤ R.rank (P i ∩ A)}.Infinite
    · exact Or.inl (aux A hA hinf)
    · refine Or.inr (aux B hB fun hfin => ?_)
      exact Set.infinite_univ (((Set.not_infinite.1 hinf).union hfin).subset fun i _ => key i)
theorem rank_union {n : ℕ} {A B : Set (Fin n → G)} (hA : IsDefinable L A)
    (hB : IsDefinable L B) : R.rank (A ∪ B) = max (R.rank A) (R.rank B) := by
  apply le_antisymm
  · exact wb_le fun k hk => le_max_iff.2 (le_rank_union R k hA hB hk)
  · exact max_le (rank_mono R hA (hA.union hB) Set.subset_union_left)
      (rank_mono R hB (hA.union hB) Set.subset_union_right)
theorem exists_le_rank_of_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Set (Fin n → G)) (hf : ∀ i, IsDefinable L (f i)) (k : ℕ)
    (h : (k : WithBot ℕ) ≤ R.rank (⋃ i ∈ s, f i)) :
    ∃ i ∈ s, (k : WithBot ℕ) ≤ R.rank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⋃ i ∈ (∅ : Finset ι), f i) = ∅ := by simp
    rw [h0, (R.empty_rank Set.definable_empty).2 rfl] at h
    exact absurd (le_bot_iff.1 h) WithBot.coe_ne_bot
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases le_rank_union R k (hf a) (Set.definable_biUnion_finset hf s) h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
theorem S1_image (f : G → G) (S : Set G) :
    (fun (x : Fin 1 → G) (_ : Fin 1) => f (x 0)) '' S1 S = S1 (f '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, hx, rfl⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨fun _ => a, ha, funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
theorem defFun_one {f : G → G} (hf : IsDefinable L {x : Fin 2 → G | f (x 0) = x 1}) :
    DefFun L (fun (x : Fin 1 → G) (_ : Fin 1) => f (x 0)) :=
  def_congr (hf.preimage_comp ![Sum.inl 0, Sum.inr 0]) fun z =>
    ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
theorem def_image1 {f : G → G} (hf : IsDefinable L {x : Fin 2 → G | f (x 0) = x 1})
    {S : Set G} (hS : IsDefinable L (S1 S)) : IsDefinable L (S1 (f '' S)) := by
  rw [← S1_image]; exact def_image (defFun_one hf) hS
theorem rank_image1 {f : G → G} (hf : IsDefinable L {x : Fin 2 → G | f (x 0) = x 1})
    {S : Set G} (hS : IsDefinable L (S1 S)) (hinj : Set.InjOn f S) :
    R.rank (S1 (f '' S)) = R.rank (S1 S) := by
  rw [← S1_image]
  refine rank_image_of_injOn R (defFun_one hf) hS fun x hx y hy h => ?_
  have h0 : x 0 = y 0 := hinj hx hy (congrFun h 0)
  exact funext fun i => by rw [Subsingleton.elim i 0]; exact h0
section Grp
variable [Group G]
theorem def_mul (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*}
    (i j k : α) : (Set.univ : Set G).Definable L {x : α → G | x i * x j = x k} :=
  def_congr (hmul.preimage_comp ![i, j, k]) fun _ => Iff.rfl
theorem def_lmul (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*}
    (g : G) (i j : α) : (Set.univ : Set G).Definable L {x : α → G | g * x i = x j} :=
  def_congr (def_exists ((def_coord_const (Sum.inr 0) g).inter
    (def_mul hmul (Sum.inr 0) (Sum.inl i) (Sum.inl j)))) fun x =>
    ⟨fun h => ⟨g, rfl, h⟩, fun ⟨y, h1, h2⟩ => by
      have h3 : y = g := h1
      subst h3; exact h2⟩
theorem def_rmul (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*}
    (g : G) (i j : α) : (Set.univ : Set G).Definable L {x : α → G | x i * g = x j} :=
  def_congr (def_exists ((def_coord_const (Sum.inr 0) g).inter
    (def_mul hmul (Sum.inl i) (Sum.inr 0) (Sum.inl j)))) fun x =>
    ⟨fun h => ⟨g, rfl, h⟩, fun ⟨y, h1, h2⟩ => by
      have h3 : y = g := h1
      subst h3; exact h2⟩
theorem def_inv (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*}
    (i j : α) : (Set.univ : Set G).Definable L {x : α → G | (x i)⁻¹ = x j} :=
  def_congr (def_exists ((def_coord_const (Sum.inr 0) (1 : G)).inter
    (def_mul hmul (Sum.inl i) (Sum.inl j) (Sum.inr 0)))) fun x =>
    ⟨fun h => ⟨1, rfl, inv_eq_iff_mul_eq_one.1 h⟩, fun ⟨y, h1, h2⟩ => by
      have h3 : y = 1 := h1
      subst h3; exact inv_eq_iff_mul_eq_one.2 h2⟩
theorem def_lcoset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) : IsDefinable L (S1 ((fun x => g * x) '' S)) :=
  def_image1 (def_lmul hmul g 0 1) hS
theorem rank_lcoset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) :
    R.rank (S1 ((fun x => g * x) '' S)) = R.rank (S1 S) :=
  rank_image1 R (def_lmul hmul g 0 1) hS (mul_right_injective g).injOn
theorem def_rcoset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) : IsDefinable L (S1 ((fun x => x * g) '' S)) :=
  def_image1 (def_rmul hmul g 0 1) hS
theorem rank_rcoset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) :
    R.rank (S1 ((fun x => x * g) '' S)) = R.rank (S1 S) :=
  rank_image1 R (def_rmul hmul g 0 1) hS (mul_left_injective g).injOn
theorem def_inv_image (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {S : Set G} (hS : IsDefinable L (S1 S)) : IsDefinable L (S1 ((fun x => x⁻¹) '' S)) :=
  def_image1 (def_inv hmul 0 1) hS
theorem rank_inv_image (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {S : Set G} (hS : IsDefinable L (S1 S)) :
    R.rank (S1 ((fun x => x⁻¹) '' S)) = R.rank (S1 S) :=
  rank_image1 R (def_inv hmul 0 1) hS inv_injective.injOn
theorem conj_image_eq (g : G) (S : Set G) : (fun x => g * x * g⁻¹) '' S =
    (fun x => x * g⁻¹) '' ((fun x => g * x) '' S) := by
  rw [Set.image_image]
theorem def_conj_image (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) :
    IsDefinable L (S1 ((fun x => g * x * g⁻¹) '' S)) := by
  rw [conj_image_eq]; exact def_rcoset hmul _ (def_lcoset hmul g hS)
theorem rank_conj_image (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {S : Set G} (hS : IsDefinable L (S1 S)) :
    R.rank (S1 ((fun x => g * x * g⁻¹) '' S)) = R.rank (S1 S) := by
  rw [conj_image_eq, rank_rcoset R hmul _ (def_lcoset hmul g hS), rank_lcoset R hmul g hS]
theorem def_conj_subgroup (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {H : Subgroup G} (hH : IsDefinableSubgroup L H) :
    IsDefinableSubgroup L (H.map (MulAut.conj g).toMonoidHom) :=
  def_conj_image hmul g (S := (H : Set G)) hH
theorem rank_conj_subgroup (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {H : Subgroup G} (hH : IsDefinableSubgroup L H) :
    R.rank (S1 ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) =
      R.rank (S1 (H : Set G)) :=
  rank_conj_image R hmul g (S := (H : Set G)) hH
theorem exists_rank_subgroup {H : Subgroup G} (hH : IsDefinableSubgroup L H) :
    ∃ r : ℕ, R.rank (S1 (H : Set G)) = (r : WithBot ℕ) :=
  exists_rank_eq R hH ⟨fun _ => 1, H.one_mem⟩
theorem finiteIndex_of_rank_le (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {H K : Subgroup G} (hH : IsDefinableSubgroup L H) (hK : IsDefinableSubgroup L K)
    (hle : H ≤ K) (h : R.rank (S1 (K : Set G)) ≤ R.rank (S1 (H : Set G))) :
    (H.subgroupOf K).FiniteIndex := by
  by_contra hn
  have hinf : Infinite (K ⧸ H.subgroupOf K) := by
    rw [← not_finite_iff_infinite]
    exact fun hf => hn Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hH
  have key : ((r + 1 : ℕ) : WithBot ℕ) ≤ R.rank (S1 (K : Set G)) := by
    refine succ_le_rank_of_family R hK
      (fun q : K ⧸ H.subgroupOf K => S1 ((fun x => (q.out : G) * x) '' (H : Set G))) ?_
      fun q => ⟨def_lcoset hmul _ hH, ?_, ?_⟩
    · intro q q' hq
      refine Set.disjoint_left.2 ?_
      rintro x ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩
      apply hq
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      refine QuotientGroup.eq.2 ?_
      rw [Subgroup.mem_subgroupOf]
      have hab : (q.out : G) * a = (q'.out : G) * b := hxa.trans hxb.symm
      have : ((q.out⁻¹ * q'.out : K) : G) = a * b⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hab,
          mul_inv_cancel_right]
      rw [this]
      exact H.mul_mem ha (H.inv_mem hb)
    · rintro x ⟨a, ha, hxa⟩
      change x 0 ∈ K
      rw [← hxa]
      exact K.mul_mem q.out.2 (hle ha)
    · rw [rank_lcoset R hmul _ hH, hr]
  exact (wb_eq_iff.1 hr).2 (key.trans h)
theorem rank_eq_of_finiteIndex (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {H K : Subgroup G} (hH : IsDefinableSubgroup L H) (hK : IsDefinableSubgroup L K)
    (hle : H ≤ K) [(H.subgroupOf K).FiniteIndex] :
    R.rank (S1 (H : Set G)) = R.rank (S1 (K : Set G)) := by
  refine le_antisymm (rank_mono R hH hK fun x hx => hle hx) (wb_le fun k hk => ?_)
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  have hcov : S1 (K : Set G) = ⋃ q ∈ (Finset.univ : Finset (K ⧸ H.subgroupOf K)),
      S1 ((fun x => (q.out : G) * x) '' (H : Set G)) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.iUnion_true]
    constructor
    · intro hx
      refine ⟨QuotientGroup.mk (⟨x 0, hx⟩ : K), _, ?_, mul_inv_cancel_left _ _⟩
      have h1 := QuotientGroup.eq.1
        (QuotientGroup.out_eq' (QuotientGroup.mk (⟨x 0, hx⟩ : K) : K ⧸ H.subgroupOf K))
      exact Subgroup.mem_subgroupOf.1 h1
    · rintro ⟨q, a, ha, hxa⟩
      change x 0 ∈ K
      rw [← hxa]
      exact K.mul_mem q.out.2 (hle ha)
  rw [hcov] at hk
  obtain ⟨q, _, hq⟩ := exists_le_rank_of_biUnion R _ _ (fun q => def_lcoset hmul _ hH) k hk
  rwa [rank_lcoset R hmul _ hH] at hq
theorem rank_lt_of_connected (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {H K : Subgroup G} (hH : IsDefinableSubgroup L H) (hK : IsDefinableSubgroup L K)
    (hconn : IsDefinablyConnected L K) (hlt : H < K) :
    R.rank (S1 (H : Set G)) < R.rank (S1 (K : Set G)) := by
  refine lt_of_not_ge fun h => ?_
  have hfin := finiteIndex_of_rank_le R hmul hH hK hlt.le h
  have h1 := hconn (H.subgroupOf K) (by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hlt.le]; exact hH) hfin
  exact hlt.not_ge (Subgroup.subgroupOf_eq_top.1 h1)
theorem not_strictAnti (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (H : ℕ → Subgroup G) (hdef : ∀ n, IsDefinableSubgroup L (H n)) : ¬ StrictAnti H := by
  intro hH
  choose r hr using fun n => exists_rank_subgroup R (hdef n)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, r N ≤ r n := by
    obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty r)
    exact ⟨N, fun n => hN ▸ Nat.sInf_le ⟨n, rfl⟩⟩
  have hex : ∀ n, ∃ g, g ∈ H n ∧ g ∉ H (n + 1) := fun n =>
    SetLike.exists_of_lt (hH (Nat.lt_succ_self n))
  choose g hg hg' using hex
  have hlt : ∀ i j, i < j → Disjoint
      (S1 ((fun x => g (N + i) * x) '' (H (N + i + 1) : Set G)))
      (S1 ((fun x => g (N + j) * x) '' (H (N + j + 1) : Set G))) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩
    have h1 : x 0 ∈ H (N + i + 1) := by
      rw [← hxb]
      exact hH.antitone (by omega : N + i + 1 ≤ N + j)
        ((H (N + j)).mul_mem (hg _) (hH.antitone (Nat.le_succ _) hb))
    rw [← hxa] at h1
    exact hg' _ (((H (N + i + 1)).mul_mem_cancel_right ha).1 h1)
  refine (wb_eq_iff.1 (hr N)).2 (succ_le_rank_of_family R (hdef N)
    (fun i : ℕ => S1 ((fun x => g (N + i) * x) '' (H (N + i + 1) : Set G))) ?_
    fun i => ⟨def_lcoset hmul _ (hdef _), ?_, ?_⟩)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · rintro x ⟨a, ha, hxa⟩
    change x 0 ∈ H N
    rw [← hxa]
    exact (H N).mul_mem (hH.antitone (by omega) (hg _)) (hH.antitone (by omega) ha)
  · rw [rank_lcoset R hmul _ (hdef _), hr]
    exact WithBot.coe_le_coe.2 (hN _)
theorem wellFoundedLT_definable (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) :
    WellFoundedLT {H : Subgroup G // IsDefinableSubgroup L H} := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩⟩
  exact not_strictAnti R hmul (fun n => (f n).1) (fun n => (f n).2)
    fun a b hab => f.map_rel_iff.2 hab
theorem def_inf {H K : Subgroup G} (hH : IsDefinableSubgroup L H)
    (hK : IsDefinableSubgroup L K) : IsDefinableSubgroup L (H ⊓ K) :=
  def_congr (Set.Definable.inter hH hK) fun _ => Iff.rfl
theorem def_top : IsDefinableSubgroup L (⊤ : Subgroup G) :=
  def_congr Set.definable_univ fun _ => ⟨fun _ => trivial, fun _ => Subgroup.mem_top _⟩
theorem def_bot : IsDefinableSubgroup L (⊥ : Subgroup G) :=
  def_congr (def_coord_const 0 (1 : G)) fun _ => Subgroup.mem_bot
theorem exists_finset_iInf (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {ι : Type*} (H : ι → Subgroup G) (hdef : ∀ i, IsDefinableSubgroup L (H i)) :
    ∃ s : Finset ι, ⨅ i, H i = s.inf H := by
  classical
  have hs : ∀ s : Finset ι, IsDefinableSubgroup L (s.inf H) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact def_top
    | insert a s _ ih => rw [Finset.inf_insert]; exact def_inf (hdef a) ih
  obtain ⟨m, ⟨s, rfl⟩, hm⟩ := (wellFoundedLT_definable R hmul).wf.has_min
    (Set.range fun s : Finset ι =>
      (⟨s.inf H, hs s⟩ : {H : Subgroup G // IsDefinableSubgroup L H})) (Set.range_nonempty _)
  refine ⟨s, le_antisymm (Finset.le_inf fun i _ => iInf_le H i) (le_iInf fun i => ?_)⟩
  have h1 : (insert i s).inf H ≤ s.inf H := Finset.inf_mono (Finset.subset_insert _ _)
  have h2 : ¬ (insert i s).inf H < s.inf H := hm _ ⟨insert i s, rfl⟩
  have h3 : (insert i s).inf H = s.inf H := eq_of_le_of_not_lt h1 h2
  rw [← h3]
  exact Finset.inf_le (Finset.mem_insert_self _ _)
theorem def_iInf (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {ι : Type*} (H : ι → Subgroup G) (hdef : ∀ i, IsDefinableSubgroup L (H i)) :
    IsDefinableSubgroup L (⨅ i, H i) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_iInf R hmul H hdef
  rw [hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => exact def_top
  | insert a s _ ih => rw [Finset.inf_insert]; exact def_inf (hdef a) ih
end Grp
theorem def_preimage {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {C : Set (Fin n → G)} (hC : IsDefinable L C) : IsDefinable L {x | F x ∈ C} := by
  refine def_congr (Set.Definable.exists_of_finite
    (hF.inter (hC.preimage_comp (Sum.inr : Fin n → Fin m ⊕ Fin n)))) fun x => ?_
  constructor
  · intro h
    exact ⟨F x, fun j => rfl, h⟩
  · rintro ⟨y, h1, h2⟩
    have h3 : F x = y := funext h1
    change F x ∈ C
    rw [h3]; exact h2
theorem not_add_le_rank {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (hF : DefFun L F)
    {E : Set (Fin m → G)} (hE : IsDefinable L E) (r s : ℕ)
    (hr : R.rank (F '' E) ≤ (r : WithBot ℕ))
    (hs : ∀ b ∈ F '' E, ¬ (s : WithBot ℕ) ≤ R.rank {x | x ∈ E ∧ F x = b}) :
    ¬ ((r + s : ℕ) : WithBot ℕ) ≤ R.rank E := by
  intro h
  let C : ℕ → Set (Fin n → G) := fun k =>
    {b | b ∈ F '' E ∧ R.rank {x | x ∈ E ∧ F x = b} = (k : WithBot ℕ)}
  have hC : ∀ k, IsDefinable L (C k) := fun k => def_fiber_rank R hF hE k
  have hEk : ∀ k, IsDefinable L (E ∩ {x | F x ∈ C k}) := fun k =>
    hE.inter (def_preimage hF (hC k))
  have hcov : E = ⋃ k ∈ Finset.range s, E ∩ {x | F x ∈ C k} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_rank_eq R (def_fiber hF hE (F x)) ⟨x, hx, rfl⟩
      refine ⟨k, ?_, hx, ⟨x, hx, rfl⟩, hk⟩
      by_contra hks
      refine hs _ ⟨x, hx, rfl⟩ ?_
      rw [hk]
      exact WithBot.coe_le_coe.2 (not_lt.1 hks)
    · rintro ⟨k, _, hx, _⟩
      exact hx
  rw [hcov] at h
  obtain ⟨k, hk, h⟩ := exists_le_rank_of_biUnion R _ _ hEk _ h
  have hk : k < s := Finset.mem_range.1 hk
  have h1 := rank_eq_image_add R hF (hEk k) k (by
    rintro _ ⟨x, hx, rfl⟩
    have : {y | y ∈ E ∩ {x | F x ∈ C k} ∧ F y = F x} = {y | y ∈ E ∧ F y = F x} := by
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        change F y ∈ C k
        rw [h2]; exact hx.2
    rw [this]; exact hx.2.2)
  have h2 : R.rank (F '' (E ∩ {x | F x ∈ C k})) ≤ (r : WithBot ℕ) :=
    (rank_mono R (def_image hF (hEk k)) (def_image hF hE)
      (Set.image_mono Set.inter_subset_left)).trans hr
  have h3 : ((r + s : ℕ) : WithBot ℕ) ≤ ((r + k : ℕ) : WithBot ℕ) := by
    refine h.trans (h1.le.trans ?_)
    have h5 : (r : WithBot ℕ) + (k : WithBot ℕ) = ((r + k : ℕ) : WithBot ℕ) := by
      rfl
    rw [← h5]
    exact add_le_add h2 le_rfl
  have h4 : r + s ≤ r + k := WithBot.coe_le_coe.1 h3
  omega
def Irred (r : ℕ) (A : Set G) : Prop :=
  IsDefinable L (S1 A) ∧ R.rank (S1 A) = (r : WithBot ℕ) ∧
    ∀ X Y : Set G, IsDefinable L (S1 X) → IsDefinable L (S1 Y) → X ⊆ A → Y ⊆ A →
      (r : WithBot ℕ) ≤ R.rank (S1 X) → (r : WithBot ℕ) ≤ R.rank (S1 Y) → (X ∩ Y).Nonempty
theorem exists_irred {r : ℕ} {A : Set G} (hA : IsDefinable L (S1 A))
    (hr : R.rank (S1 A) = (r : WithBot ℕ)) : ∃ B ⊆ A, Irred R r B := by
  by_contra hno
  let T := {B : Set G // IsDefinable L (S1 B) ∧ B ⊆ A ∧ (r : WithBot ℕ) ≤ R.rank (S1 B)}
  have split : ∀ B : T, ∃ X Y : T, X.1 ⊆ B.1 ∧ Y.1 ⊆ B.1 ∧ Disjoint X.1 Y.1 := by
    rintro ⟨B, hB, hBA, hrB⟩
    by_contra hs
    refine hno ⟨B, hBA, hB, le_antisymm ?_ hrB, fun X Y hX hY hXB hYB hrX hrY => ?_⟩
    · rw [← hr]; exact rank_mono R hB hA fun x hx => hBA hx
    · by_contra hXY
      exact hs ⟨⟨X, hX, hXB.trans hBA, hrX⟩, ⟨Y, hY, hYB.trans hBA, hrY⟩, hXB, hYB,
        Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hXY)⟩
  choose X Y hX hY hXY using split
  let s : ℕ → T := fun n => Nat.rec ⟨A, hA, subset_rfl, hr.ge⟩ (fun _ B => X B) n
  have hanti : Antitone fun n => (s n).1 := antitone_nat_of_succ_le fun n => hX (s n)
  have hlt : ∀ i j, i < j → Disjoint (S1 (Y (s i)).1) (S1 (Y (s j)).1) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : x 0 ∈ (s (i + 1)).1 := hanti (Nat.succ_le_of_lt hij) (hY _ hx')
    have h1 : x 0 ∈ (X (s i)).1 := h1
    exact Set.disjoint_left.1 (hXY (s i)) h1 hx
  refine (wb_eq_iff.1 hr).2 (succ_le_rank_of_family R hA (fun n : ℕ => S1 (Y (s n)).1) ?_
    fun n => ⟨(Y (s n)).2.1, fun x hx => (Y (s n)).2.2.1 hx, (Y (s n)).2.2.2⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm
theorem Irred.inter {r : ℕ} {A : Set G} (hA : Irred R r A) {X Y : Set G}
    (hX : IsDefinable L (S1 X)) (hY : IsDefinable L (S1 Y)) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hrX : (r : WithBot ℕ) ≤ R.rank (S1 X)) (hrY : (r : WithBot ℕ) ≤ R.rank (S1 Y)) :
    (r : WithBot ℕ) ≤ R.rank (S1 (X ∩ Y)) := by
  have h1 : S1 X = S1 (X ∩ Y) ∪ S1 (X \ Y) := by
    ext x
    change x 0 ∈ X ↔ (x 0 ∈ X ∧ x 0 ∈ Y) ∨ (x 0 ∈ X ∧ ¬ x 0 ∈ Y)
    tauto
  have hI : IsDefinable L (S1 (X ∩ Y)) := Set.Definable.inter hX hY
  have hD : IsDefinable L (S1 (X \ Y)) := Set.Definable.sdiff hX hY
  rw [h1] at hrX
  rcases le_rank_union R r hI hD hrX with h | h
  · exact h
  · obtain ⟨x, hx, hx'⟩ := hA.2.2 _ _ hD hY (Set.sdiff_subset.trans hXA) hYA h hrY
    exact absurd hx' hx.2
section Grp
variable [Group G]
theorem inv_lcoset (g : G) (X : Set G) :
    (fun x => g⁻¹ * x) '' ((fun x => g * x) '' X) = X := by
  rw [Set.image_image]; simp
theorem Irred.lcoset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {r : ℕ} {A : Set G} (hA : Irred R r A) : Irred R r ((fun x => g * x) '' A) := by
  refine ⟨def_lcoset hmul g hA.1, (rank_lcoset R hmul g hA.1).trans hA.2.1, ?_⟩
  intro X Y hX hY hXA hYA hrX hrY
  obtain ⟨x, ⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := hA.2.2 ((fun x => g⁻¹ * x) '' X)
    ((fun x => g⁻¹ * x) '' Y) (def_lcoset hmul _ hX) (def_lcoset hmul _ hY)
    ((Set.image_mono hXA).trans (inv_lcoset g A).subset)
    ((Set.image_mono hYA).trans (inv_lcoset g A).subset)
    (by rw [rank_lcoset R hmul _ hX]; exact hrX) (by rw [rank_lcoset R hmul _ hY]; exact hrY)
  have hab : a = b := mul_left_cancel (hax.trans hbx.symm)
  exact ⟨a, ha, hab ▸ hb⟩
def stab (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {r : ℕ} {A : Set G}
    (hA : Irred R r A) : Subgroup G where
  carrier := {g | (r : WithBot ℕ) ≤ R.rank (S1 ((fun x => g * x) '' A ∩ A))}
  one_mem' := by
    have h : (fun x => (1 : G) * x) '' A ∩ A = A := by simp
    change (r : WithBot ℕ) ≤ R.rank (S1 ((fun x => (1 : G) * x) '' A ∩ A))
    rw [h]; exact hA.2.1.ge
  mul_mem' := by
    intro g h hg hh
    have hdI : ∀ g : G, IsDefinable L (S1 ((fun x => g * x) '' A ∩ A)) := fun g =>
      Set.Definable.inter (def_lcoset hmul g hA.1) hA.1
    have h1 := (hA.lcoset R hmul g).inter R (def_lcoset hmul g (hdI h)) (hdI g)
      (Set.image_mono Set.inter_subset_right) Set.inter_subset_left
      (by rw [rank_lcoset R hmul g (hdI h)]; exact hh) hg
    refine h1.trans (rank_mono R (Set.Definable.inter (def_lcoset hmul g (hdI h)) (hdI g))
      (hdI _) ?_)
    rintro x ⟨⟨a, ⟨⟨b, hb, hba⟩, ha⟩, hax⟩, ⟨_, hx⟩⟩
    refine ⟨⟨b, hb, ?_⟩, hx⟩
    change g * h * b = x 0
    rw [mul_assoc, ← hax, ← hba]
  inv_mem' := by
    intro g hg
    have hdI : IsDefinable L (S1 ((fun x => g * x) '' A ∩ A)) :=
      Set.Definable.inter (def_lcoset hmul g hA.1) hA.1
    have h : (fun x => g⁻¹ * x) '' A ∩ A =
        (fun x => g⁻¹ * x) '' ((fun x => g * x) '' A ∩ A) := by
      rw [Set.image_inter (mul_right_injective g⁻¹), inv_lcoset]
      exact Set.inter_comm _ _
    change (r : WithBot ℕ) ≤ R.rank (S1 ((fun x => g⁻¹ * x) '' A ∩ A))
    rw [h, rank_lcoset R hmul _ hdI]
    exact hg
omit [Group G] in
theorem def_proj {n : ℕ} (i : Fin n) :
    DefFun L (fun (z : Fin n → G) (_ : Fin 1) => z i) :=
  def_congr (def_coord_eq (Sum.inl i) (Sum.inr 0)) fun z =>
    ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
def pairs (A B : Set G) : Set (Fin 2 → G) := {z | z 1 ∈ A ∧ z 0 * z 1 ∈ B}
theorem def_pairs (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {A B : Set G}
    (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B)) : IsDefinable L (pairs A B) := by
  suffices h : IsDefinable L {z : Fin 2 → G | z 0 * z 1 ∈ B} from
    def_congr ((hA.preimage_comp (fun _ : Fin 1 => (1 : Fin 2))).inter h) fun _ => Iff.rfl
  refine def_congr (def_exists ((def_mul hmul (Sum.inl 0) (Sum.inl 1) (Sum.inr 0)).inter
    (hB.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 2 ⊕ Fin 1))))) fun z => ?_
  constructor
  · intro h
    exact ⟨z 0 * z 1, rfl, h⟩
  · rintro ⟨y, h1, h2⟩
    have h3 : z 0 * z 1 = y := h1
    change z 0 * z 1 ∈ B
    rw [h3]; exact h2
theorem rank_pairs_fiber (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {A B : Set G} (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B)) (b : Fin 1 → G) :
    R.rank {z | z ∈ pairs A B ∧ (fun _ : Fin 1 => z 0) = b} =
      R.rank (S1 ((fun x => b 0 * x) '' A ∩ B)) := by
  have hF : DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * z 1) :=
    def_congr (def_mul hmul (Sum.inl 0) (Sum.inl 1) (Sum.inr 0)) fun z =>
      ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  rw [← rank_image_of_injOn R hF (def_fiber (def_proj 0) (def_pairs hmul hA hB) b) ?_]
  · congr 1
    ext y
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨z 1, h1, ?_⟩, h2⟩
      change b 0 * z 1 = z 0 * z 1
      rw [← h3]
    · rintro ⟨⟨a, ha, hay⟩, hy⟩
      have hay : b 0 * a = y 0 := hay
      refine ⟨![b 0, a], ⟨⟨ha, ?_⟩, ?_⟩, ?_⟩
      · change b 0 * a ∈ B
        rw [hay]; exact hy
      · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
      · exact funext fun j => by rw [Subsingleton.elim j 0]; exact hay
  · rintro z ⟨_, h1⟩ z' ⟨_, h2⟩ h
    have h0 : z 0 = z' 0 := (congrFun h1 0).trans (congrFun h2 0).symm
    have h3 : z 0 * z 1 = z' 0 * z' 1 := congrFun h 0
    rw [h0] at h3
    funext i
    fin_cases i
    · exact h0
    · exact mul_left_cancel h3
theorem rank_pairs (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {A B : Set G}
    (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B)) {k : ℕ}
    (hk : R.rank (S1 B) = (k : WithBot ℕ)) :
    R.rank (pairs A B) = R.rank (S1 A) + (k : WithBot ℕ) := by
  have hF : DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * z 1) :=
    def_congr (def_mul hmul (Sum.inl 0) (Sum.inl 1) (Sum.inr 0)) fun z =>
      ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  have hne : (S1 B).Nonempty := by
    rw [← zero_le_rank_iff R hB, hk]
    exact WithBot.coe_le_coe.2 (Nat.zero_le _)
  have himg : (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) '' pairs A B = S1 A := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hy
      obtain ⟨b, hb⟩ := hne
      refine ⟨![b 0 * (y 0)⁻¹, y 0], ⟨hy, ?_⟩, ?_⟩
      · change b 0 * (y 0)⁻¹ * y 0 ∈ B
        rw [inv_mul_cancel_right]; exact hb
      · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
  rw [rank_eq_image_add R (def_proj 1) (def_pairs hmul hA hB) k ?_, himg]
  rw [himg]
  intro b hb
  rw [← hk, ← rank_image_of_injOn R hF (def_fiber (def_proj 1) (def_pairs hmul hA hB) b) ?_]
  · congr 1
    ext y
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact h2
    · intro hy
      refine ⟨![y 0 * (b 0)⁻¹, b 0], ⟨⟨hb, ?_⟩, ?_⟩, ?_⟩
      · change y 0 * (b 0)⁻¹ * b 0 ∈ B
        rw [inv_mul_cancel_right]; exact hy
      · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
      · exact funext fun j => by
          rw [Subsingleton.elim j 0]; exact inv_mul_cancel_right _ _
  · rintro z ⟨_, h1⟩ z' ⟨_, h2⟩ h
    have h0 : z 1 = z' 1 := (congrFun h1 0).trans (congrFun h2 0).symm
    have h3 : z 0 * z 1 = z' 0 * z' 1 := congrFun h 0
    rw [h0] at h3
    funext i
    fin_cases i
    · exact mul_right_cancel h3
    · exact h0
theorem def_stab (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {r : ℕ} {A : Set G}
    (hA : Irred R r A) : IsDefinableSubgroup L (stab R hmul hA) := by
  refine def_congr (def_fiber_rank R (def_proj 0) (def_pairs hmul hA.1 hA.1) r) fun b => ?_
  have hd : IsDefinable L (S1 ((fun x => b 0 * x) '' A ∩ A)) :=
    Set.Definable.inter (def_lcoset hmul _ hA.1) hA.1
  change (r : WithBot ℕ) ≤ R.rank (S1 ((fun x => b 0 * x) '' A ∩ A)) ↔
    b ∈ (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) '' pairs A A ∧
      R.rank {z | z ∈ pairs A A ∧ (fun _ : Fin 1 => z 0) = b} = (r : WithBot ℕ)
  rw [rank_pairs_fiber R hmul hA.1 hA.1 b]
  constructor
  · intro h
    refine ⟨?_, le_antisymm ?_ h⟩
    · obtain ⟨y, ⟨a, ha, hay⟩, hy⟩ := (zero_le_rank_iff R hd).1
        ((WithBot.coe_le_coe.2 (Nat.zero_le r)).trans h)
      have hay : b 0 * a = y 0 := hay
      refine ⟨![b 0, a], ⟨ha, ?_⟩, ?_⟩
      · change b 0 * a ∈ A
        rw [hay]; exact hy
      · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
    · rw [← hA.2.1]
      exact rank_mono R hd hA.1 fun x hx => hx.2
  · rintro ⟨_, h⟩
    exact h.ge
theorem stab_le (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {r : ℕ} {A : Set G}
    (hA : Irred R r A) {K : Subgroup G} (hAK : A ⊆ K) : stab R hmul hA ≤ K := by
  intro g hg
  have hd : IsDefinable L (S1 ((fun x => g * x) '' A ∩ A)) :=
    Set.Definable.inter (def_lcoset hmul _ hA.1) hA.1
  obtain ⟨y, ⟨a, ha, hay⟩, hy⟩ := (zero_le_rank_iff R hd).1
    ((WithBot.coe_le_coe.2 (Nat.zero_le r)).trans hg)
  have hay : g * a = y 0 := hay
  have h1 : g * a ∈ K := by rw [hay]; exact hAK hy
  exact (K.mul_mem_cancel_right (hAK ha)).1 h1
theorem stab_finiteIndex (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {r : ℕ}
    {A : Set G} (hA : Irred R r A) {K : Subgroup G} (hK : IsDefinableSubgroup L K)
    (hAK : A ⊆ K) (hr : R.rank (S1 (K : Set G)) = (r : WithBot ℕ)) :
    ((stab R hmul hA).subgroupOf K).FiniteIndex := by
  by_contra hn
  have hinf : Infinite (K ⧸ (stab R hmul hA).subgroupOf K) := by
    rw [← not_finite_iff_infinite]
    exact fun hf => hn Subgroup.finiteIndex_of_finite_quotient
  let e := Infinite.natEmbedding (K ⧸ (stab R hmul hA).subgroupOf K)
  let g : ℕ → G := fun i => ((e i).out : G)
  let T : ℕ → Set G := fun i => (fun x => g i * x) '' A
  have hT : ∀ i, IsDefinable L (S1 (T i)) := fun i => def_lcoset hmul _ hA.1
  have hsmall : ∀ i j, i ≠ j → ¬ (r : WithBot ℕ) ≤ R.rank (S1 (T i) ∩ S1 (T j)) := by
    intro i j hij h
    apply hij
    apply e.injective
    rw [← QuotientGroup.out_eq' (e i), ← QuotientGroup.out_eq' (e j)]
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    have hTT : IsDefinable L (S1 (T i ∩ T j)) := Set.Definable.inter (hT i) (hT j)
    change (r : WithBot ℕ) ≤ R.rank (S1 ((fun x => (g i)⁻¹ * g j * x) '' A ∩ A))
    have h1 : (fun x => (g i)⁻¹ * g j * x) '' A ∩ A =
        (fun x => (g i)⁻¹ * x) '' (T i ∩ T j) := by
      rw [Set.image_inter (mul_right_injective (g i)⁻¹)]
      change _ = (fun x => (g i)⁻¹ * x) '' ((fun x => g i * x) '' A) ∩
        (fun x => (g i)⁻¹ * x) '' ((fun x => g j * x) '' A)
      rw [inv_lcoset, Set.inter_comm, Set.image_image]
      simp only [mul_assoc]
    rw [h1, rank_lcoset R hmul _ hTT]
    exact h
  have hU : ∀ i, IsDefinable L (⋃ j ∈ Finset.range i, S1 (T j)) := fun i =>
    Set.definable_biUnion_finset hT _
  refine (wb_eq_iff.1 hr).2 (succ_le_rank_of_family R hK
    (fun i => S1 (T i) \ ⋃ j ∈ Finset.range i, S1 (T j)) ?_
    fun i => ⟨(hT i).sdiff (hU i), ?_, ?_⟩)
  · have hlt : ∀ i j, i < j → Disjoint (S1 (T i) \ ⋃ k ∈ Finset.range i, S1 (T k))
        (S1 (T j) \ ⋃ k ∈ Finset.range j, S1 (T k)) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hx hx' => hx'.2 ?_
      exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hij, hx.1⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · rintro x ⟨⟨a, ha, hax⟩, _⟩
    have hax : g i * a = x 0 := hax
    change x 0 ∈ K
    rw [← hax]
    exact K.mul_mem (e i).out.2 (hAK ha)
  · have h1 : (r : WithBot ℕ) ≤ R.rank (S1 (T i)) := (hA.lcoset R hmul (g i)).2.1.ge
    have h2 : S1 (T i) = (S1 (T i) \ ⋃ j ∈ Finset.range i, S1 (T j)) ∪
        ⋃ j ∈ Finset.range i, S1 (T i) ∩ S1 (T j) :=
      (Set.sdiff_union_inter _ _).symm.trans (by rw [Set.inter_iUnion₂])
    rw [h2] at h1
    rcases le_rank_union R r ((hT i).sdiff (hU i))
      (Set.definable_biUnion_finset (fun j => (hT i).inter (hT j)) _) h1 with h | h
    · exact h
    · obtain ⟨j, hj, h⟩ := exists_le_rank_of_biUnion R _ _
        (fun j => (hT i).inter (hT j)) r h
      exact absurd h (hsmall i j (Finset.mem_range.1 hj).ne')
theorem inter_nonempty_of_connected
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {K : Subgroup G}
    (hK : IsDefinableSubgroup L K) (hconn : IsDefinablyConnected L K) {X Y : Set G}
    (hX : IsDefinable L (S1 X)) (hY : IsDefinable L (S1 Y)) (hXK : X ⊆ K) (hYK : Y ⊆ K)
    (hrX : R.rank (S1 X) = R.rank (S1 (K : Set G)))
    (hrY : R.rank (S1 Y) = R.rank (S1 (K : Set G))) : (X ∩ Y).Nonempty := by
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hK
  obtain ⟨A, hAX, hA⟩ := exists_irred R hX (hrX.trans hr)
  obtain ⟨B, hBY, hB⟩ := exists_irred R hY (hrY.trans hr)
  by_contra hXY
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => hXY ⟨x, hAX h1, hBY h2⟩
  have hAK : A ⊆ K := hAX.trans hXK
  have hle := stab_le R hmul hA hAK
  have htop : (stab R hmul hA).subgroupOf K = ⊤ := hconn _ (by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hle]; exact def_stab R hmul hA)
    (stab_finiteIndex R hmul hA hK hAK hr)
  have hst : K ≤ stab R hmul hA := Subgroup.subgroupOf_eq_top.1 htop
  have himg : (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) '' pairs A B ⊆ S1 (K : Set G) := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact (K.mul_mem_cancel_right (hAK h1)).1 (hYK (hBY h2))
  have hP := def_pairs hmul hA.1 hB.1
  refine not_add_le_rank R (def_proj 0) hP r r ?_ ?_ ?_
  · rw [← hr]
    exact rank_mono R (def_image (def_proj 0) hP) hK himg
  · intro b hb h
    rw [rank_pairs_fiber R hmul hA.1 hB.1 b] at h
    obtain ⟨x, hx1, hx2⟩ := (hA.lcoset R hmul (b 0)).2.2
      ((fun x => b 0 * x) '' A ∩ A) ((fun x => b 0 * x) '' A ∩ B)
      (Set.Definable.inter (def_lcoset hmul (b 0) hA.1) hA.1)
      (Set.Definable.inter (def_lcoset hmul (b 0) hA.1) hB.1)
      Set.inter_subset_left Set.inter_subset_left (hst (himg hb)) h
    exact hAB x hx1.2 hx2.2
  · rw [rank_pairs R hmul hA.1 hB.1 hB.2.1, hA.2.1]
    exact le_rfl
theorem exists_connected_component (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {K : Subgroup G}
    (hK : IsDefinableSubgroup L K) :
    ∃ H ≤ K, IsDefinableSubgroup L H ∧ H.relIndex K ≠ 0 ∧ IsDefinablyConnected L H := by
  obtain ⟨⟨H, hH⟩, ⟨hHK, hfin⟩, hmin⟩ := (wellFoundedLT_definable R hmul).wf.has_min
    {H : {H : Subgroup G // IsDefinableSubgroup L H} | H.1 ≤ K ∧ H.1.relIndex K ≠ 0}
    ⟨⟨K, hK⟩, le_rfl, by rw [Subgroup.relIndex_self]; exact one_ne_zero⟩
  have hHK : H ≤ K := hHK
  have hfin : H.relIndex K ≠ 0 := hfin
  refine ⟨H, hHK, hH, hfin, fun J hJ hJfin => ?_⟩
  have hle : J.map H.subtype ≤ H := Subgroup.map_subtype_le J
  have h1 : (J.map H.subtype).subgroupOf H = J :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective J
  have h2 : (J.map H.subtype).relIndex K ≠ 0 := by
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle hHK]
    refine mul_ne_zero ?_ hfin
    change ((J.map H.subtype).subgroupOf H).index ≠ 0
    rw [h1]; exact hJfin.index_ne_zero
  have h3 : ¬ J.map H.subtype < H := hmin ⟨J.map H.subtype, hJ⟩ ⟨hle.trans hHK, h2⟩
  have h4 : J.map H.subtype = H := eq_of_le_of_not_lt hle h3
  rw [← h1, h4]
  exact Subgroup.subgroupOf_self H
theorem def_centralizer_singleton (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (g : G) : IsDefinableSubgroup L (Subgroup.centralizer ({g} : Set G)) := by
  refine def_congr (def_exists ((def_lmul hmul g (Sum.inl 0) (Sum.inr 0)).inter
    (def_rmul hmul g (Sum.inl 0) (Sum.inr 0)))) fun x => ?_
  change x 0 ∈ Subgroup.centralizer ({g} : Set G) ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact ⟨g * x 0, rfl, h⟩
  · rintro ⟨y, h1, h2⟩
    have h1 : g * x 0 = y := h1
    have h2 : x 0 * g = y := h2
    exact h2.trans h1.symm
theorem def_centralizer (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (S : Set G) :
    IsDefinableSubgroup L (Subgroup.centralizer S) := by
  have h : Subgroup.centralizer S = ⨅ g : S, Subgroup.centralizer ({g.1} : Set G) := by
    ext x
    simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, Subtype.forall]
  rw [h]
  exact def_iInf R hmul _ fun g => def_centralizer_singleton hmul g.1
theorem def_conj_mem (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*}
    (i j : α) {S : Set G} (hS : IsDefinable L (S1 S)) :
    (Set.univ : Set G).Definable L {z : α → G | z i * z j * (z i)⁻¹ ∈ S} := by
  have h1 : (Set.univ : Set G).Definable L
      {z : α ⊕ Fin 1 → G | z (Sum.inl i) * z (Sum.inl j) = z (Sum.inr 0) * z (Sum.inl i)} := by
    refine def_congr (def_exists
      ((def_mul hmul (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) (Sum.inr 0)).inter
        (def_mul hmul (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl i)) (Sum.inr 0)))) fun z => ?_
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨y, h1, h2⟩
      exact Eq.trans (b := y) h1 (Eq.symm h2)
  refine def_congr (def_exists (h1.inter
    (hS.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : α ⊕ Fin 1))))) fun z => ?_
  constructor
  · intro h
    exact ⟨z i * z j * (z i)⁻¹, (inv_mul_cancel_right _ _).symm, h⟩
  · rintro ⟨y, h1, h2⟩
    have h1 : z i * z j = y * z i := h1
    change z i * z j * (z i)⁻¹ ∈ S
    rw [h1, mul_inv_cancel_right]; exact h2
theorem def_normalizer (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {S : Set G}
    (hS : IsDefinable L (S1 S)) : IsDefinableSubgroup L (Subgroup.normalizer S) := by
  have h1 : (Set.univ : Set G).Definable L {z : Fin 1 ⊕ Fin 1 → G | z (Sum.inr 0) ∈ S} :=
    hS.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))
  have h2 := def_conj_mem hmul (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) hS
  refine def_congr (def_exists ((h1.sdiff h2).union (h2.sdiff h1))).compl fun x => ?_
  change x 0 ∈ Subgroup.normalizer S ↔ ¬ ∃ y : G,
    (y ∈ S ∧ ¬ x 0 * y * (x 0)⁻¹ ∈ S) ∨ (x 0 * y * (x 0)⁻¹ ∈ S ∧ ¬ y ∈ S)
  rw [not_exists]
  change (∀ y : G, y ∈ S ↔ x 0 * y * (x 0)⁻¹ ∈ S) ↔ _
  refine forall_congr' fun y => ?_
  tauto
end Grp
end RankLib
namespace H3
variable {G : Type*} [Group G] {C : Subgroup G}
lemma mem_map_conj (C : Subgroup G) (g x : G) :
    x ∈ C.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : g⁻¹ * ((MulAut.conj g).toMonoidHom y) * g = y := by
      simp [mul_assoc]
    rw [h]
    exact hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩
lemma map_conj_eq_iff (C : Subgroup G) (g : G) :
    C.map (MulAut.conj g).toMonoidHom = C ↔ g ∈ Subgroup.normalizer (C : Set G) := by
  rw [Subgroup.mem_normalizer_iff'', SetLike.ext_iff]
  constructor
  · intro h x
    exact (h x).symm.trans (mem_map_conj C g x)
  · intro h x
    exact (mem_map_conj C g x).trans (h x).symm
lemma conj_ne_one (g : G) {x : G} (h1 : x ≠ 1) : g⁻¹ * x * g ≠ 1 := by
  intro h
  apply h1
  have h' : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [h', h]
  group
theorem mem_normalizer_of_conj_mem (hti : HasTrivialIntersections C) {g x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) (hg : g * x * g⁻¹ ∈ C) :
    g ∈ Subgroup.normalizer (C : Set G) := by
  by_contra hN
  have hne : C.map (MulAut.conj g).toMonoidHom ≠ C := fun h => hN ((map_conj_eq_iff C g).1 h)
  have hmem : g * x * g⁻¹ ∈ C ⊓ C.map (MulAut.conj g).toMonoidHom := by
    refine ⟨hg, (mem_map_conj C g _).2 ?_⟩
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [e]
    exact hx
  rw [hti g _ rfl hne, Subgroup.mem_bot] at hmem
  exact h1 (conj_eq_one_iff.1 hmem)
theorem map_conj_eq_of_mem (hti : HasTrivialIntersections C) {g h x : G} (h1 : x ≠ 1)
    (hg : x ∈ C.map (MulAut.conj g).toMonoidHom) (hh : x ∈ C.map (MulAut.conj h).toMonoidHom) :
    C.map (MulAut.conj g).toMonoidHom = C.map (MulAut.conj h).toMonoidHom := by
  rw [mem_map_conj] at hg hh
  have e : ∀ y : G, h⁻¹ * g * (g⁻¹ * y * g) * (h⁻¹ * g)⁻¹ = h⁻¹ * y * h := by
    intro y
    group
  have hn : h⁻¹ * g ∈ Subgroup.normalizer (C : Set G) :=
    mem_normalizer_of_conj_mem hti hg (conj_ne_one g h1) (by rw [e]; exact hh)
  ext y
  rw [mem_map_conj, mem_map_conj]
  have hy := Subgroup.mem_normalizer_iff.1 hn (g⁻¹ * y * g)
  rw [e] at hy
  exact hy
theorem centralizer_le_normalizer (hti : HasTrivialIntersections C) {x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) :
    Subgroup.centralizer {x} ≤ Subgroup.normalizer (C : Set G) := by
  intro g hg
  have hc : x * g = g * x := Subgroup.mem_centralizer_iff.1 hg x rfl
  refine mem_normalizer_of_conj_mem hti hx h1 ?_
  rw [← hc, mul_inv_cancel_right]
  exact hx
theorem mem_normalizer_of_inverts (hti : HasTrivialIntersections C) {g x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) (hg : g * x * g⁻¹ = x⁻¹) :
    g ∈ Subgroup.normalizer (C : Set G) :=
  mem_normalizer_of_conj_mem hti hx h1 (by rw [hg]; exact C.inv_mem hx)
theorem exists_sq_mem (C : Subgroup G)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (heven : Even (C.relIndex (Subgroup.normalizer (C : Set G)))) :
    ∃ a ∈ Subgroup.normalizer (C : Set G), a ∉ C ∧ a ^ 2 ∈ C := by
  have := hfin
  have : Finite (Subgroup.normalizer (C : Set G) ⧸
      C.subgroupOf (Subgroup.normalizer (C : Set G))) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hdvd : 2 ∣ Nat.card (Subgroup.normalizer (C : Set G) ⧸
      C.subgroupOf (Subgroup.normalizer (C : Set G))) := heven.two_dvd
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨a, a.2, fun ha => ?_, ?_⟩
  · rw [(QuotientGroup.eq_one_iff a).2 (Subgroup.mem_subgroupOf.2 ha), orderOf_one] at hq
    exact absurd hq (by norm_num)
  · have h2 := pow_orderOf_eq_one
      (QuotientGroup.mk a : Subgroup.normalizer (C : Set G) ⧸
        C.subgroupOf (Subgroup.normalizer (C : Set G)))
    rw [hq, ← QuotientGroup.mk_pow] at h2
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h2)
theorem finite_inf_centralizer (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {a g : G} (ha : a ∉ C)
    (hag : a ∈ C.map (MulAut.conj g).toMonoidHom) :
    Finite (C ⊓ Subgroup.centralizer {a} : Subgroup G) := by
  have := hfin
  have : Finite (Subgroup.normalizer (C : Set G) ⧸
      C.subgroupOf (Subgroup.normalizer (C : Set G))) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hne : C.map (MulAut.conj g).toMonoidHom ≠ C := fun h => ha (h ▸ hag)
  have ha1 : a ≠ 1 := fun h => ha (h ▸ C.one_mem)
  have hb := (mem_map_conj C g a).1 hag
  have key : ∀ h ∈ C ⊓ Subgroup.centralizer {a},
      g⁻¹ * h * g ∈ Subgroup.normalizer (C : Set G) := by
    intro h hh
    have hc : a * h = h * a := Subgroup.mem_centralizer_iff.1 hh.2 a rfl
    refine mem_normalizer_of_conj_mem hti hb (conj_ne_one g ha1) ?_
    have e : g⁻¹ * h * g * (g⁻¹ * a * g) * (g⁻¹ * h * g)⁻¹ = g⁻¹ * (h * a * h⁻¹) * g := by group
    rw [e, ← hc, mul_inv_cancel_right]
    exact hb
  let f : (C ⊓ Subgroup.centralizer {a} : Subgroup G) → (Subgroup.normalizer (C : Set G) ⧸
      C.subgroupOf (Subgroup.normalizer (C : Set G))) :=
    fun h => QuotientGroup.mk ⟨g⁻¹ * h * g, key h h.2⟩
  refine Finite.of_injective f ?_
  intro h k hhk
  have h3 : (g⁻¹ * (h : G) * g)⁻¹ * (g⁻¹ * k * g) ∈ C :=
    Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hhk)
  have e : (g⁻¹ * (h : G) * g)⁻¹ * (g⁻¹ * k * g) = g⁻¹ * ((h : G)⁻¹ * k) * g := by group
  rw [e] at h3
  have h4 : (h : G)⁻¹ * k ∈ C ⊓ C.map (MulAut.conj g).toMonoidHom :=
    ⟨C.mul_mem (C.inv_mem h.2.1) k.2.1, (mem_map_conj C g _).2 h3⟩
  rw [hti g _ rfl hne, Subgroup.mem_bot] at h4
  exact Subtype.ext (inv_mul_eq_one.1 h4)
theorem mem_of_centralizes (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) (hinf : Infinite C) {b g : G}
    (hbg : b ∈ C.map (MulAut.conj g).toMonoidHom) (hb : ∀ x ∈ C, b * x = x * b) : b ∈ C := by
  by_contra hbC
  have hF := finite_inf_centralizer hti hfin hbC hbg
  have e : C ⊓ Subgroup.centralizer {b} = C := by
    refine inf_eq_left.2 fun x hx => ?_
    rw [Subgroup.mem_centralizer_iff]
    rintro y rfl
    exact hb x hx
  rw [e] at hF
  exact not_finite C
theorem inv_eq_self_of_sq {a : G} (h2 : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, h2])
theorem comm_of_inverts {a : G} (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) :
    ∀ x ∈ C, ∀ y ∈ C, x * y = y * x := by
  intro x hx y hy
  have h1 := hinv (x * y) (C.mul_mem hx hy)
  have e : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
  rw [e, hinv x hx, hinv y hy, ← mul_inv_rev, inv_inj] at h1
  exact h1.symm
theorem coset_sq_eq_one {a c : G} (h2 : a ^ 2 = 1) (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹)
    (hc : c ∈ C) : (c * a) ^ 2 = 1 := by
  have e : (c * a) ^ 2 = c * (a * c * a⁻¹) * a ^ 2 := by
    rw [sq, sq]
    group
  rw [e, hinv c hc, h2, mul_one, mul_inv_cancel]
theorem inverter_mem_normalizer {a : G} (h2 : a ^ 2 = 1)
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) : a ∈ Subgroup.normalizer (C : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [hinv x hx]
    exact C.inv_mem hx
  · intro hx
    have h := hinv _ hx
    have e : a * (a * x * a⁻¹) * a⁻¹ = a ^ 2 * x * (a ^ 2)⁻¹ := by
      rw [sq]
      group
    rw [e, h2, inv_one, mul_one, one_mul] at h
    rw [h]
    exact C.inv_mem hx
theorem centralizer_eq_normalizer (hti : HasTrivialIntersections C) {i : G} (hi : i ∈ C)
    (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1) (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i) :
    Subgroup.centralizer {i} = Subgroup.normalizer (C : Set G) := by
  refine le_antisymm (centralizer_le_normalizer hti hi hi1) fun g hg => ?_
  have hm : g * i * g⁻¹ ∈ C := (Subgroup.mem_normalizer_iff.1 hg i).1 hi
  have hs : (g * i * g⁻¹) ^ 2 = 1 := by rw [conj_pow, hi2, mul_one, mul_inv_cancel]
  rw [Subgroup.mem_centralizer_iff]
  rintro y rfl
  rcases huniq _ hm hs with h | h
  · exact absurd (conj_eq_one_iff.1 h) hi1
  · exact (mul_inv_eq_iff_eq_mul.1 h).symm
theorem mul_mem_of_commute (hti : HasTrivialIntersections C) {a i : G} (h2 : a ^ 2 = 1)
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹)
    (hN : ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a)
    (hi : i ∈ C) (hi1 : i ≠ 1) (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i)
    {k l : G} (hk1 : k ≠ 1) (hk2 : k ^ 2 = 1) (hki : k ≠ i) (hkc : k * i = i * k)
    (hl1 : l ≠ 1) (hl2 : l ^ 2 = 1) (hli : l ≠ i) (hlc : l * i = i * l) : k * l ∈ C := by
  have aux : ∀ m : G, m ≠ 1 → m ^ 2 = 1 → m ≠ i → m * i = i * m → ∃ c ∈ C, m = c * a := by
    intro m hm1 hm2 hmi hmc
    have hmN : m ∈ Subgroup.normalizer (C : Set G) := by
      refine centralizer_le_normalizer hti hi hi1 ?_
      rw [Subgroup.mem_centralizer_iff]
      rintro y rfl
      exact hmc.symm
    rcases hN m hmN with h | h
    · rcases huniq m h hm2 with h' | h'
      · exact absurd h' hm1
      · exact absurd h' hmi
    · exact h
  obtain ⟨c, hc, rfl⟩ := aux k hk1 hk2 hki hkc
  obtain ⟨d, hd, rfl⟩ := aux l hl1 hl2 hli hlc
  have e : c * a * (d * a) = c * (a * d * a⁻¹) * a ^ 2 := by
    rw [sq]
    group
  rw [e, hinv d hd, h2, mul_one]
  exact C.mul_mem hc (C.inv_mem hd)
theorem mul_mem_conj_of_commute (hti : HasTrivialIntersections C) {a i : G} (h2 : a ^ 2 = 1)
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹)
    (hN : ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a)
    (hi : i ∈ C) (hi1 : i ≠ 1) (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i)
    {g j : G} (hj : j ∈ C.map (MulAut.conj g).toMonoidHom) (hj1 : j ≠ 1) (hj2 : j ^ 2 = 1)
    {k l : G} (hk1 : k ≠ 1) (hk2 : k ^ 2 = 1) (hkj : k ≠ j) (hkc : k * j = j * k)
    (hl1 : l ≠ 1) (hl2 : l ^ 2 = 1) (hlj : l ≠ j) (hlc : l * j = j * l) :
    k * l ∈ C.map (MulAut.conj g).toMonoidHom := by
  have hsq : ∀ m : G, m ^ 2 = 1 → (g⁻¹ * m * g) ^ 2 = 1 := by
    intro m hm
    have e : (g⁻¹ * m * g) ^ 2 = g⁻¹ * m ^ 2 * g := by
      rw [sq, sq]
      group
    rw [e, hm]
    group
  have hji : g⁻¹ * j * g = i :=
    (huniq _ ((mem_map_conj C g j).1 hj) (hsq j hj2)).resolve_left (conj_ne_one g hj1)
  have hne : ∀ m : G, m ≠ j → g⁻¹ * m * g ≠ i := by
    intro m hm h
    rw [← hji] at h
    exact hm (mul_left_cancel (mul_right_cancel h))
  have hcm : ∀ m : G, m * j = j * m → g⁻¹ * m * g * i = i * (g⁻¹ * m * g) := by
    intro m hm
    have e1 : g⁻¹ * m * g * (g⁻¹ * j * g) = g⁻¹ * (m * j) * g := by group
    have e2 : g⁻¹ * j * g * (g⁻¹ * m * g) = g⁻¹ * (j * m) * g := by group
    rw [← hji, e1, e2, hm]
  have h := mul_mem_of_commute hti h2 hinv hN hi hi1 huniq
    (conj_ne_one g hk1) (hsq k hk2) (hne k hkj) (hcm k hkc)
    (conj_ne_one g hl1) (hsq l hl2) (hne l hlj) (hcm l hlc)
  have e : g⁻¹ * k * g * (g⁻¹ * l * g) = g⁻¹ * (k * l) * g := by group
  rw [e] at h
  exact (mem_map_conj C g _).2 h
theorem third_involution_unique (hti : HasTrivialIntersections C) {a t : G} (h2 : a ^ 2 = 1)
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹)
    (hN : ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a)
    (ht : t ∈ C) (ht1 : t ≠ 1) (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = t)
    {g h i j k l : G} (hi : i ∈ C.map (MulAut.conj g).toMonoidHom) (hi1 : i ≠ 1)
    (hi2 : i ^ 2 = 1) (hj : j ∈ C.map (MulAut.conj h).toMonoidHom) (hj1 : j ≠ 1)
    (hj2 : j ^ 2 = 1) (hij : i ≠ j)
    (hk1 : k ≠ 1) (hk2 : k ^ 2 = 1) (hki : k ≠ i) (hkj : k ≠ j)
    (hkic : k * i = i * k) (hkjc : k * j = j * k)
    (hl1 : l ≠ 1) (hl2 : l ^ 2 = 1) (hli : l ≠ i) (hlj : l ≠ j)
    (hlic : l * i = i * l) (hljc : l * j = j * l) : k = l := by
  by_contra hkl
  have h3 := mul_mem_conj_of_commute hti h2 hinv hN ht ht1 huniq hi hi1 hi2
    hk1 hk2 hki hkic hl1 hl2 hli hlic
  have h4 := mul_mem_conj_of_commute hti h2 hinv hN ht ht1 huniq hj hj1 hj2
    hk1 hk2 hkj hkjc hl1 hl2 hlj hljc
  have hkl1 : k * l ≠ 1 := by
    intro h5
    apply hkl
    rw [eq_inv_of_mul_eq_one_left h5, inv_eq_self_of_sq hl2]
  rw [← map_conj_eq_of_mem hti hkl1 h3 h4] at hj
  have hsq : ∀ m : G, m ^ 2 = 1 → (g⁻¹ * m * g) ^ 2 = 1 := by
    intro m hm
    have e : (g⁻¹ * m * g) ^ 2 = g⁻¹ * m ^ 2 * g := by
      rw [sq, sq]
      group
    rw [e, hm]
    group
  have e1 := (huniq _ ((mem_map_conj C g i).1 hi) (hsq i hi2)).resolve_left (conj_ne_one g hi1)
  have e2 := (huniq _ ((mem_map_conj C g j).1 hj) (hsq j hj2)).resolve_left (conj_ne_one g hj1)
  rw [← e2] at e1
  exact hij (mul_left_cancel (mul_right_cancel e1))
theorem mul_injOn_coset_involutions (hti : HasTrivialIntersections C) {a : G} (h2 : a ^ 2 = 1)
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) {c d r s : G} (hc : c ∈ C) (hd : d ∈ C)
    (hr2 : r ^ 2 = 1) (hrN : r ∉ Subgroup.normalizer (C : Set G)) (hs2 : s ^ 2 = 1)
    (h : c * a * r = d * a * s) : c = d ∧ r = s := by
  have hcd : c = d := by
    by_contra hne
    have hx1 : d⁻¹ * c ≠ 1 := fun h' => hne (inv_mul_eq_one.1 h').symm
    have hxC : d⁻¹ * c ∈ C := C.mul_mem (C.inv_mem hd) hc
    have h5 : d⁻¹ * c = a * (s * r⁻¹) * a⁻¹ := by
      have e : c = d * a * s * r⁻¹ * a⁻¹ := by
        rw [← h]
        group
      rw [e]
      group
    have h6 := hinv _ hxC
    have h7 : s * r⁻¹ = (d⁻¹ * c)⁻¹ := by
      rw [← h6, h5]
      have e : a * (a * (s * r⁻¹) * a⁻¹) * a⁻¹ = a ^ 2 * (s * r⁻¹) * (a ^ 2)⁻¹ := by
        rw [sq]
        group
      rw [e, h2]
      group
    have h8 : r * (s * r⁻¹) * r⁻¹ = (s * r⁻¹)⁻¹ := by
      have e : (s * r⁻¹)⁻¹ = r * s⁻¹ := by group
      have e' : r * (s * r⁻¹) * r⁻¹ = r * s * (r ^ 2)⁻¹ := by
        rw [sq]
        group
      rw [e, e', hr2, inv_eq_self_of_sq hs2, inv_one, mul_one]
    rw [h7] at h8
    exact hrN (mem_normalizer_of_inverts hti (C.inv_mem hxC) (inv_ne_one.2 hx1) h8)
  subst hcd
  exact ⟨rfl, mul_left_cancel h⟩
theorem center_trivial (hti : HasTrivialIntersections C) {a : G}
    (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹)
    (hN : ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a)
    (hNtop : Subgroup.normalizer (C : Set G) ≠ ⊤) {y : G} (hy : y ∈ C) (hy2 : y ^ 2 ≠ 1)
    {z : G} (hz : ∀ g : G, z * g = g * z) : z = 1 := by
  by_contra hz1
  have hzN : z ∈ Subgroup.normalizer (C : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hz x, mul_inv_cancel_right]
  rcases hN z hzN with h | ⟨c, hc, rfl⟩
  · refine hNtop (eq_top_iff.2 fun g _ => mem_normalizer_of_conj_mem hti h hz1 ?_)
    rw [← hz g, mul_inv_cancel_right]
    exact h
  · apply hy2
    have h3 : c * a * y * (c * a)⁻¹ = y := by rw [hz y, mul_inv_cancel_right]
    have e : c * a * y * (c * a)⁻¹ = c * (a * y * a⁻¹) * c⁻¹ := by group
    rw [e, hinv y hy, comm_of_inverts hinv c hc _ (C.inv_mem hy), mul_inv_cancel_right] at h3
    rw [sq]
    nth_rewrite 1 [← h3]
    exact inv_mul_cancel y
theorem map_conj_map_conj (C : Subgroup G) (g h : G) :
    (C.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      C.map (MulAut.conj (h * g)).toMonoidHom := by
  ext x
  rw [mem_map_conj, mem_map_conj, mem_map_conj]
  have e : g⁻¹ * (h⁻¹ * x * h) * g = (h * g)⁻¹ * x * (h * g) := by group
  rw [e]
theorem hasTrivialIntersections_conj (hti : HasTrivialIntersections C) (g : G) :
    HasTrivialIntersections (C.map (MulAut.conj g).toMonoidHom) := by
  rintro h C' rfl hne
  rw [map_conj_map_conj] at hne ⊢
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hx1
  exact hne (map_conj_eq_of_mem hti hx1 hx.2 hx.1)
theorem mem_normalizer_of_mul_mem (hti : HasTrivialIntersections C) {k r : G}
    (hk2 : k ^ 2 = 1) (hr2 : r ^ 2 = 1) (hkr : k * r ∈ C) (h1 : k * r ≠ 1) :
    k ∈ Subgroup.normalizer (C : Set G) ∧ r ∈ Subgroup.normalizer (C : Set G) := by
  constructor
  · refine mem_normalizer_of_inverts hti hkr h1 ?_
    have e : k * (k * r) * k⁻¹ = k ^ 2 * r * k⁻¹ := by
      rw [sq]
      group
    rw [e, hk2, one_mul, mul_inv_rev, inv_eq_self_of_sq hr2]
  · refine mem_normalizer_of_inverts hti hkr h1 ?_
    rw [← mul_assoc, mul_inv_cancel_right, mul_inv_rev, inv_eq_self_of_sq hr2,
      inv_eq_self_of_sq hk2]
theorem commute_third_involution (hti : HasTrivialIntersections C) {t : G} (ht : t ∈ C)
    (ht1 : t ≠ 1) (ht2 : t ^ 2 = 1) (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = t) {k r : G}
    (hk2 : k ^ 2 = 1) (hr2 : r ^ 2 = 1) (hkr : k * r ∈ C) (h1 : k * r ≠ 1) :
    t * k = k * t ∧ t * r = r * t := by
  have h := mem_normalizer_of_mul_mem hti hk2 hr2 hkr h1
  rw [← centralizer_eq_normalizer hti ht ht1 ht2 huniq] at h
  exact ⟨Subgroup.mem_centralizer_iff.1 h.1 t rfl, Subgroup.mem_centralizer_iff.1 h.2 t rfl⟩
theorem eq_of_inverts (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) (hinf : Infinite C) {i j g : G}
    (hne : C.map (MulAut.conj g).toMonoidHom ≠ C)
    (hi : i ∈ C.map (MulAut.conj g).toMonoidHom) (hj : j ∈ C.map (MulAut.conj g).toMonoidHom)
    (hj2 : j ^ 2 = 1) (hii : ∀ y ∈ C, i * y * i⁻¹ = y⁻¹) (hji : ∀ y ∈ C, j * y * j⁻¹ = y⁻¹) :
    i = j := by
  have hm := mul_mem hi hj
  have hC : i * j ∈ C := by
    refine mem_of_centralizes hti hfin hinf hm fun y hy => ?_
    have e : i * j * y = i * (j * y * j⁻¹) * i⁻¹ * (i * j) := by group
    rw [e, hji y hy, hii _ (C.inv_mem hy), inv_inv]
  have hb : i * j ∈ C ⊓ C.map (MulAut.conj g).toMonoidHom := ⟨hC, hm⟩
  rw [hti g _ rfl hne, Subgroup.mem_bot] at hb
  rw [eq_inv_of_mul_eq_one_left hb, inv_eq_self_of_sq hj2]
end H3
namespace H5
open FirstOrder RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
def conjUnion (Y : Set G) : Set G := {x | ∃ g : G, ∃ y ∈ Y, g * y * g⁻¹ = x}
theorem def_pow (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (n : ℕ) :
    ∀ {α : Type} (i j : α),
      (Set.univ : Set G).Definable L {z : α → G | z i ^ n = z j} := by
  induction n with
  | zero =>
    intro α i j
    exact def_congr (def_coord_const j (1 : G)) fun z => by
      change z i ^ 0 = z j ↔ z j = 1
      rw [pow_zero, eq_comm]
  | succ n ih =>
    intro α i j
    refine def_congr (def_exists ((ih (Sum.inl i) (Sum.inr 0)).inter
      (def_mul hmul (Sum.inr 0) (Sum.inl i) (Sum.inl j)))) fun z => ?_
    change z i ^ (n + 1) = z j ↔ ∃ y : G, z i ^ n = y ∧ y * z i = z j
    rw [pow_succ]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, h1, h2⟩ => by rw [h1, h2]⟩
theorem def_pow_eq_one (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (n : ℕ) :
    IsDefinable L (S1 {x : G | x ^ n = 1}) := by
  refine def_congr (def_exists ((def_pow hmul n (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0)).inter
    (def_coord_const (Sum.inr 0) (1 : G)))) fun z => ?_
  change z 0 ^ n = 1 ↔ ∃ y : G, z 0 ^ n = y ∧ y = 1
  exact ⟨fun h => ⟨1, h, rfl⟩, fun ⟨y, h1, h2⟩ => h1.trans h2⟩
theorem defFun_conj (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) :
    DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * z 1 * (z 0)⁻¹) := by
  refine def_congr (def_exists
    ((def_mul hmul (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)) (Sum.inr 0)).inter
      (def_mul hmul (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)) (Sum.inr 0)))) fun z => ?_
  change (∀ _ : Fin 1, z (Sum.inl 0) * z (Sum.inl 1) * (z (Sum.inl 0))⁻¹ = z (Sum.inr _)) ↔
    ∃ y : G, z (Sum.inl 0) * z (Sum.inl 1) = y ∧ z (Sum.inr 0) * z (Sum.inl 0) = y
  constructor
  · intro h
    exact ⟨_, rfl, (mul_inv_eq_iff_eq_mul.1 (h 0)).symm⟩
  · rintro ⟨y, h1, h2⟩ j
    rw [Subsingleton.elim j 0, mul_inv_eq_iff_eq_mul, h1, h2]
theorem conjUnion_image (Y : Set G) :
    (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * z 1 * (z 0)⁻¹) '' pairs Y Set.univ =
      S1 (conjUnion Y) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, z 1, hz.1, rfl⟩
  · rintro ⟨g, y, hy, h⟩
    refine ⟨![g, y], ⟨hy, trivial⟩, funext fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact h
omit [Group G] in
theorem def_univ1 : IsDefinable L (S1 (Set.univ : Set G)) :=
  def_congr Set.definable_univ fun _ => Iff.rfl
theorem def_conjUnion (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {Y : Set G}
    (hY : IsDefinable L (S1 Y)) : IsDefinable L (S1 (conjUnion Y)) := by
  rw [← conjUnion_image]
  exact def_image (defFun_conj hmul) (def_pairs hmul hY def_univ1)
variable (R : MorleyRanking (G := G) L)
theorem rank_conjUnion (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {Y : Set G}
    (hY : IsDefinable L (S1 Y)) {N : Subgroup G} (hN : IsDefinableSubgroup L N)
    (hr : R.rank (S1 (N : Set G)) ≤ R.rank (S1 Y))
    (h : ∀ g : G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y → g ∈ N) :
    R.rank (S1 (conjUnion Y)) = R.rank (S1 (Set.univ : Set G)) := by
  have hU := def_conjUnion hmul hY
  have hE := def_pairs hmul hY (def_univ1 (L := L) (G := G))
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hN
  obtain ⟨g, hg⟩ := exists_rank_eq R (def_univ1 (L := L) (G := G)) ⟨fun _ => 1, trivial⟩
  have hYne : (S1 Y).Nonempty := by
    rw [← zero_le_rank_iff R hY]
    refine le_trans ?_ hr
    rw [hc]
    exact WithBot.coe_le_coe.2 (Nat.zero_le _)
  obtain ⟨d, hd⟩ := exists_rank_eq R hY hYne
  have hUne : (S1 (conjUnion Y)).Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    exact ⟨y, 1, y 0, hy, by group⟩
  obtain ⟨m, hm⟩ := exists_rank_eq R hU hUne
  have hcd : c ≤ d := by
    rw [hc, hd] at hr
    exact WithBot.coe_le_coe.1 hr
  refine le_antisymm (rank_mono R hU def_univ1 fun _ _ => trivial) ?_
  have key := not_add_le_rank R (defFun_conj hmul) hE m (c + 1)
    (by rw [conjUnion_image, hm]) ?_
  · rw [rank_pairs R hmul hY def_univ1 hg, hd] at key
    rw [hg, hm]
    refine WithBot.coe_le_coe.2 ?_
    by_contra hlt
    apply key
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_natCast,
      ← WithBot.coe_add]
    refine WithBot.coe_le_coe.2 ?_
    have hlt : ¬ g ≤ m := hlt
    change m + (c + 1) ≤ d + g
    omega
  · rintro _ ⟨z, hz, rfl⟩ hle
    have hF := def_fiber (defFun_conj hmul) hE (fun _ => z 0 * z 1 * (z 0)⁻¹)
    rw [← rank_image_of_injOn R (def_proj 0) hF ?_] at hle
    · refine (wb_eq_iff.1 hc).2 (hle.trans ?_)
      rw [← rank_lcoset R hmul (z 0) hN]
      refine rank_mono R (def_image (def_proj 0) hF) (def_lcoset hmul _ hN) ?_
      rintro _ ⟨t, ⟨ht, hte⟩, rfl⟩
      have hte : t 0 * t 1 * (t 0)⁻¹ = z 0 * z 1 * (z 0)⁻¹ := congrFun hte 0
      refine ⟨(z 0)⁻¹ * t 0, h _ (t 1) ht.1 ?_, mul_inv_cancel_left _ _⟩
      have e : (z 0)⁻¹ * t 0 * t 1 * ((z 0)⁻¹ * t 0)⁻¹ = z 1 := by
        calc _ = (z 0)⁻¹ * (t 0 * t 1 * (t 0)⁻¹) * z 0 := by group
          _ = z 1 := by rw [hte]; group
      rw [e]
      exact hz.1
    · rintro t ⟨_, h1⟩ t' ⟨_, h2⟩ h0
      have h0 : t 0 = t' 0 := congrFun h0 0
      have h3 : t 0 * t 1 * (t 0)⁻¹ = t' 0 * t' 1 * (t' 0)⁻¹ :=
        (congrFun h1 0).trans (congrFun h2 0).symm
      rw [h0] at h3
      funext i
      fin_cases i
      · exact h0
      · exact mul_left_cancel (mul_right_cancel h3)
theorem exists_translates (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {X : Set G} (hX : IsDefinable L (S1 X))
    (hs : ¬ R.rank (S1 (C : Set G)) ≤ R.rank (S1 ((C : Set G) \ X))) (s : Finset G)
    (hsC : ∀ c ∈ s, c ∈ C) : ∃ x ∈ C, ∀ c ∈ s, c * x ∈ X := by
  by_contra hno
  have hno : ∀ x ∈ C, ∃ c ∈ s, c * x ∉ X := by
    intro x hx
    by_contra h'
    exact hno ⟨x, hx, fun c hc => by
      by_contra h2
      exact h' ⟨c, hc, h2⟩⟩
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hC
  have hD : IsDefinable L (S1 ((C : Set G) \ X)) := Set.Definable.sdiff hC hX
  have hdef := fun c : G => def_lcoset hmul c⁻¹ hD
  have hU : IsDefinable L (⋃ c ∈ s, S1 ((fun x => c⁻¹ * x) '' ((C : Set G) \ X))) :=
    Set.definable_biUnion_finset hdef _
  have hle : (r : WithBot ℕ) ≤
      R.rank (⋃ c ∈ s, S1 ((fun x => c⁻¹ * x) '' ((C : Set G) \ X))) := by
    rw [← hr]
    refine rank_mono R hC hU fun x hx => ?_
    obtain ⟨c, hc, hcx⟩ := hno (x 0) hx
    exact Set.mem_iUnion₂.2 ⟨c, hc, c * x 0, ⟨C.mul_mem (hsC c hc) hx, hcx⟩,
      inv_mul_cancel_left _ _⟩
  obtain ⟨c, _, h⟩ := exists_le_rank_of_biUnion R s _ hdef r hle
  rw [rank_lcoset R hmul _ hD, ← hr] at h
  exact hs h
theorem def_sdiff_one {C : Subgroup G} (hC : IsDefinableSubgroup L C) :
    IsDefinable L (S1 ((C : Set G) \ {1})) :=
  Set.Definable.sdiff hC (def_congr (def_coord_const (0 : Fin 1) (1 : G)) fun _ => Iff.rfl)
theorem infinite_S1 {C : Subgroup G} (hinf : Infinite C) : (S1 (C : Set G)).Infinite := by
  intro hf
  have h := hf.image (fun x : Fin 1 → G => x 0)
  have h2 : (C : Set G).Finite := h.subset fun x hx => ⟨fun _ => x, hx, rfl⟩
  exact Set.infinite_coe_iff.1 hinf h2
theorem rank_sdiff_one {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C) :
    R.rank (S1 ((C : Set G) \ {1})) = R.rank (S1 (C : Set G)) := by
  have h1 : IsDefinable L (S1 ({1} : Set G)) :=
    def_congr (def_coord_const (0 : Fin 1) (1 : G)) fun _ => Iff.rfl
  have hD := def_sdiff_one hC
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hC
  have hr1 : ((0 + 1 : ℕ) : WithBot ℕ) ≤ (r : WithBot ℕ) := by
    rw [← hr]
    exact (one_le_rank_iff R hC).2 (infinite_S1 hinf)
  refine le_antisymm (rank_mono R hD hC fun _ hx => hx.1) ?_
  have hle : (r : WithBot ℕ) ≤ R.rank (S1 ((C : Set G) \ {1}) ∪ S1 ({1} : Set G)) := by
    rw [← hr]
    refine rank_mono R hC (hD.union h1) fun x hx => ?_
    by_cases hx1 : x 0 = 1
    · exact Or.inr hx1
    · exact Or.inl ⟨hx, hx1⟩
  rcases le_rank_union R r hD h1 hle with h | h
  · rw [hr]
    exact h
  · refine absurd (hr1.trans h) fun h' => (one_le_rank_iff R h1).1 h' ?_
    refine (Set.finite_singleton (fun _ : Fin 1 => (1 : G))).subset fun x hx => ?_
    exact funext fun j => by rw [Subsingleton.elim j 0]; exact hx
theorem rank_normalizer (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) :
    R.rank (S1 ((Subgroup.normalizer (C : Set G) : Subgroup G) : Set G)) =
      R.rank (S1 (C : Set G)) := by
  have := hfin
  have : (C.subgroupOf (Subgroup.normalizer (C : Set G))).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  exact (rank_eq_of_finiteIndex R hmul hC (def_normalizer hmul hC) Subgroup.le_normalizer).symm
theorem rank_conjUnion_C (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) :
    R.rank (S1 (conjUnion ((C : Set G) \ {1}))) = R.rank (S1 (Set.univ : Set G)) :=
  rank_conjUnion R hmul (def_sdiff_one hC) (def_normalizer hmul hC)
    (by rw [rank_normalizer R hmul hC hfin, rank_sdiff_one R hC hinf])
    fun _ _ hy hg => H3.mem_normalizer_of_conj_mem hti hy.1 hy.2 hg.1
theorem inter_nonempty_univ (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {X Y : Set G}
    (hX : IsDefinable L (S1 X)) (hY : IsDefinable L (S1 Y))
    (hrX : R.rank (S1 X) = R.rank (S1 (Set.univ : Set G)))
    (hrY : R.rank (S1 Y) = R.rank (S1 (Set.univ : Set G))) : (X ∩ Y).Nonempty :=
  inter_nonempty_of_connected R hmul (K := ⊤) def_top hG hX hY (fun _ _ => trivial)
    (fun _ _ => trivial) (by rw [hrX, Subgroup.coe_top]) (by rw [hrY, Subgroup.coe_top])
theorem def_coset_pow_ne (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (g : G) (n : ℕ) :
    IsDefinable L (S1 {x : G | x ∈ (fun c => g * c) '' (C : Set G) ∧ x ^ n ≠ 1}) :=
  def_congr (Set.Definable.sdiff (def_lcoset hmul g hC) (def_pow_eq_one hmul n))
    fun _ => Iff.rfl
theorem coset_pow_mem {C : Subgroup G} {g : G}
    (hgN : g ∈ Subgroup.normalizer (C : Set G)) {n : ℕ} (hgn : g ^ n ∈ C) {c : G}
    (hc : c ∈ C) : (g * c) ^ n ∈ C := by
  have h : ∀ m : ℕ, ∃ d ∈ C, (g * c) ^ m = g ^ m * d := by
    intro m
    induction m with
    | zero => exact ⟨1, C.one_mem, by simp⟩
    | succ m ih =>
      obtain ⟨d, hd, h⟩ := ih
      refine ⟨g⁻¹ * d * g * c, C.mul_mem ((Subgroup.mem_normalizer_iff''.1 hgN d).1 hd) hc, ?_⟩
      rw [pow_succ, h, pow_succ]
      group
  obtain ⟨d, hd, h⟩ := h n
  rw [h]
  exact C.mul_mem hgn hd
theorem rank_coset_pow_ne_lt (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {g : G}
    (hgN : g ∈ Subgroup.normalizer (C : Set G)) (hgC : g ∉ C) {n : ℕ} (hgn : g ^ n ∈ C) :
    ¬ R.rank (S1 (C : Set G)) ≤
      R.rank (S1 {x : G | x ∈ (fun c => g * c) '' (C : Set G) ∧ x ^ n ≠ 1}) := by
  intro hle
  have hY := def_coset_pow_ne hmul hC g n
  have hpow : ∀ x ∈ (fun c => g * c) '' (C : Set G), x ^ n ∈ C := by
    rintro _ ⟨c, hc, rfl⟩
    exact coset_pow_mem hgN hgn hc
  have h1 := rank_conjUnion R hmul hY (def_normalizer hmul hC)
    (by rw [rank_normalizer R hmul hC hfin]; exact hle) fun h y hy hhy =>
      H3.mem_normalizer_of_conj_mem hti (hpow y hy.1) hy.2
        (by rw [← conj_pow]; exact hpow _ hhy.1)
  obtain ⟨x, ⟨h, y, hy, hyx⟩, ⟨k, c, hc, hcx⟩⟩ := inter_nonempty_univ R hmul hG
    (def_conjUnion hmul hY) (def_conjUnion hmul (def_sdiff_one hC)) h1
    (rank_conjUnion_C R hmul hC hinf hti hfin)
  have hyc : (h⁻¹ * k) * c * (h⁻¹ * k)⁻¹ = y := by
    calc _ = h⁻¹ * (k * c * k⁻¹) * h := by group
      _ = y := by rw [hcx, ← hyx]; group
  have hcn : c ^ n ≠ 1 := by
    intro h0
    apply hy.2
    rw [← hyc, conj_pow, h0, mul_one, mul_inv_cancel]
  have hm : h⁻¹ * k ∈ Subgroup.normalizer (C : Set G) :=
    H3.mem_normalizer_of_conj_mem hti (C.pow_mem hc.1 n) hcn
      (by rw [← conj_pow, hyc]; exact hpow y hy.1)
  have hyC : y ∈ C := by
    rw [← hyc]
    exact (Subgroup.mem_normalizer_iff.1 hm c).1 hc.1
  obtain ⟨d, hd, hdy⟩ := hy.1
  have hdy : g * d = y := hdy
  apply hgC
  have e : g = y * d⁻¹ := by rw [← hdy, mul_inv_cancel_right]
  rw [e]
  exact C.mul_mem hyC (C.inv_mem hd)
theorem inverts_of_sq {a c : G} (h2 : a ^ 2 = 1) (h : (a * c) ^ 2 = 1) :
    a * c * a⁻¹ = c⁻¹ := by
  rw [H3.inv_eq_self_of_sq h2]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h, sq]
  group
theorem inverts_of_generic (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a : G} (h2 : a ^ 2 = 1)
    (hs : ¬ R.rank (S1 (C : Set G)) ≤
      R.rank (S1 {x : G | x ∈ (fun c => a * c) '' (C : Set G) ∧ x ^ 2 ≠ 1})) :
    ∀ y ∈ C, a * y * a⁻¹ = y⁻¹ := by
  classical
  have hX : IsDefinable L (S1 {x : G | (a * x) ^ 2 = 1}) := by
    refine def_congr (def_exists ((def_lmul hmul a (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0)).inter
      ((def_pow_eq_one hmul 2).preimage_comp
        (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))))) fun z => ?_
    change (a * z 0) ^ 2 = 1 ↔ ∃ y : G, a * z 0 = y ∧ y ^ 2 = 1
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, h1, h⟩ => by rw [h1, h]⟩
  have hD : IsDefinable L (S1 ((C : Set G) \ {x : G | (a * x) ^ 2 = 1})) :=
    Set.Definable.sdiff hC hX
  have hs' : ¬ R.rank (S1 (C : Set G)) ≤
      R.rank (S1 ((C : Set G) \ {x : G | (a * x) ^ 2 = 1})) := by
    intro hle
    apply hs
    rw [← rank_lcoset R hmul a hD] at hle
    convert hle using 3
    ext x
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      exact ⟨c, ⟨hc, h⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, h⟩
  have hcomm2 : ∀ u d : G, (a * u) ^ 2 = 1 → (a * d) ^ 2 = 1 → (a * (u * d)) ^ 2 = 1 →
      u * d = d * u := by
    intro u d hu hd hud
    have e1 := inverts_of_sq h2 hu
    have e2 := inverts_of_sq h2 hd
    have e3 := inverts_of_sq h2 hud
    have e : a * (u * d) * a⁻¹ = (a * u * a⁻¹) * (a * d * a⁻¹) := by group
    rw [e, e1, e2, ← mul_inv_rev, inv_inj] at e3
    exact e3.symm
  have hcomm : ∀ x ∈ C, ∀ y ∈ C, (a * x) ^ 2 = 1 → (a * y) ^ 2 = 1 → x * y = y * x := by
    intro x hx y hy hx2 hy2
    obtain ⟨d, _, hd⟩ := exists_translates R hmul hC hX hs' {1, x, y, x * y} (by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact C.one_mem
      · exact hx
      · exact hy
      · exact C.mul_mem hx hy)
    have d1 : (a * d) ^ 2 = 1 := by
      have := hd 1 (by simp)
      rwa [one_mul] at this
    have d2 : (a * (x * d)) ^ 2 = 1 := hd x (by simp)
    have d3 : (a * (y * d)) ^ 2 = 1 := hd y (by simp)
    have d4 : (a * (x * (y * d))) ^ 2 = 1 := by
      have : (a * (x * y * d)) ^ 2 = 1 := hd (x * y) (by simp)
      rwa [mul_assoc x y d] at this
    have c1 : Commute x d := hcomm2 x d hx2 d1 d2
    have c2 : Commute x (y * d) := hcomm2 x (y * d) hx2 d3 d4
    have c3 := c2.mul_right c1.inv_right
    rw [mul_inv_cancel_right] at c3
    exact c3
  intro y hy
  obtain ⟨d, hdC, hd⟩ := exists_translates R hmul hC hX hs' {1, y} (by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact C.one_mem
    · exact hy)
  have d1 : (a * d) ^ 2 = 1 := by
    have := hd 1 (by simp)
    rwa [one_mul] at this
  have d2 : (a * (y * d)) ^ 2 = 1 := hd y (by simp)
  have c1 := hcomm (y * d) (C.mul_mem hy hdC) d hdC d2 d1
  have e1 := inverts_of_sq h2 d1
  have e2 := inverts_of_sq h2 d2
  have c2 : y * d = d * y := mul_right_cancel (c1.trans (mul_assoc d y d).symm)
  have e : a * (y * d) * a⁻¹ = (a * y * a⁻¹) * (a * d * a⁻¹) := by group
  rw [e, e1, c2, mul_inv_rev] at e2
  exact mul_right_cancel e2
theorem exists_inverting (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {g : G}
    (hgN : g ∈ Subgroup.normalizer (C : Set G)) (hgC : g ∉ C) (hg2 : g ^ 2 ∈ C) :
    ∃ c ∈ C, (g * c) ^ 2 = 1 ∧ ∀ y ∈ C, (g * c) * y * (g * c)⁻¹ = y⁻¹ := by
  have hs := rank_coset_pow_ne_lt R hmul hG hC hinf hti hfin hgN hgC hg2
  have hex : ∃ c ∈ C, (g * c) ^ 2 = 1 := by
    by_contra hno
    apply hs
    rw [← rank_lcoset R hmul g hC]
    refine rank_mono R (def_lcoset hmul g hC) (def_coset_pow_ne hmul hC g 2) ?_
    rintro x ⟨c, hc, hcx⟩
    refine ⟨⟨c, hc, hcx⟩, fun h => hno ⟨c, hc, ?_⟩⟩
    have hcx : g * c = x 0 := hcx
    rw [hcx]
    exact h
  obtain ⟨c, hc, h2⟩ := hex
  refine ⟨c, hc, h2, inverts_of_generic R hmul hC h2 ?_⟩
  have e : (fun x => g * c * x) '' (C : Set G) = (fun x => g * x) '' (C : Set G) := by
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨c * d, C.mul_mem hc hd, (mul_assoc _ _ _).symm⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨c⁻¹ * d, C.mul_mem (C.inv_mem hc) hd, ?_⟩
      change g * c * (c⁻¹ * d) = g * d
      group
  rw [e]
  exact hs
theorem inverts_of_sq_mem (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {g : G}
    (hgN : g ∈ Subgroup.normalizer (C : Set G)) (hgC : g ∉ C) (hg2 : g ^ 2 ∈ C) :
    g ^ 2 = 1 ∧ ∀ y ∈ C, g * y * g⁻¹ = y⁻¹ := by
  obtain ⟨c, hc, h2, hinv⟩ := exists_inverting R hmul hG hC hinf hti hfin hgN hgC hg2
  have hcomm := H3.comm_of_inverts hinv
  have hg : ∀ y ∈ C, g * y * g⁻¹ = y⁻¹ := by
    intro y hy
    have h1 := hinv y hy
    have e : g * c * y * (g * c)⁻¹ = g * (c * y * c⁻¹) * g⁻¹ := by group
    rwa [e, hcomm c hc y hy, mul_inv_cancel_right] at h1
  refine ⟨?_, hg⟩
  have e : (g * c) ^ 2 = (g * c * g⁻¹) * g ^ 2 * c := by
    rw [sq, sq]
    group
  rw [e, hg c hc, hcomm c⁻¹ (C.inv_mem hc) _ hg2, inv_mul_cancel_right] at h2
  exact h2
theorem exists_inverting_involution (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (heven : Even (C.relIndex (Subgroup.normalizer (C : Set G)))) :
    ∃ a ∈ Subgroup.normalizer (C : Set G), a ∉ C ∧ a ^ 2 = 1 ∧
      ∀ y ∈ C, a * y * a⁻¹ = y⁻¹ := by
  obtain ⟨a, haN, haC, ha2⟩ := H3.exists_sq_mem C hfin heven
  exact ⟨a, haN, haC, inverts_of_sq_mem R hmul hG hC hinf hti hfin haN haC ha2⟩
theorem involution_unique (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {v k : G} (hvC : v ∉ C)
    (hinv : ∀ y ∈ C, v * y * v⁻¹ = y⁻¹) (hvk : k⁻¹ * v * k ∈ C) {i j : G}
    (hi : i ∈ C) (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1) (hj : j ∈ C) (hj1 : j ≠ 1)
    (hj2 : j ^ 2 = 1) : i = j := by
  have hv1 : k⁻¹ * v * k ≠ 1 := H3.conj_ne_one k fun h => hvC (h ▸ C.one_mem)
  have hkC : C.map (MulAut.conj k).toMonoidHom ≠ C := fun h =>
    hvC (h ▸ (H3.mem_map_conj C k v).2 hvk)
  have hkC' : C.map (MulAut.conj k⁻¹).toMonoidHom ≠ C := fun h => by
    have h1 := (H3.map_conj_eq_iff C _).1 h
    exact hkC ((H3.map_conj_eq_iff C _).2 ((Subgroup.inv_mem_iff _).1 h1))
  have key : ∀ t ∈ C, t ≠ 1 → t ^ 2 = 1 → (k⁻¹ * t * k) ^ 2 = 1 ∧
      k⁻¹ * t * k ∈ C.map (MulAut.conj k⁻¹).toMonoidHom ∧
      ∀ y ∈ C, (k⁻¹ * t * k) * y * (k⁻¹ * t * k)⁻¹ = y⁻¹ := by
    intro t ht ht1 ht2
    have hs : (k⁻¹ * t * k) ^ 2 = 1 := by
      have := conj_pow (i := 2) (a := k⁻¹) (b := t)
      rw [inv_inv] at this
      rw [this, ht2, mul_one, inv_mul_cancel]
    have hcomm : v * t = t * v := by
      have h := hinv t ht
      rw [H3.inv_eq_self_of_sq ht2, mul_inv_eq_iff_eq_mul] at h
      exact h
    have hN : k⁻¹ * t * k ∈ Subgroup.normalizer (C : Set G) := by
      refine H3.centralizer_le_normalizer hti hvk hv1 ?_
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc _ = k⁻¹ * (t * v) * k := by group
        _ = k⁻¹ * (v * t) * k := by rw [hcomm]
        _ = _ := by group
    have hnC : k⁻¹ * t * k ∉ C := by
      intro h
      have hm : t ∈ C ⊓ C.map (MulAut.conj k).toMonoidHom :=
        ⟨ht, (H3.mem_map_conj C k t).2 h⟩
      rw [hti k _ rfl hkC, Subgroup.mem_bot] at hm
      exact ht1 hm
    refine ⟨hs, (H3.mem_map_conj C _ _).2 ?_, (inverts_of_sq_mem R hmul hG hC hinf hti hfin hN
      hnC (by rw [hs]; exact C.one_mem)).2⟩
    have e : k⁻¹⁻¹ * (k⁻¹ * t * k) * k⁻¹ = t := by group
    rw [e]
    exact ht
  obtain ⟨_, m1, n1⟩ := key i hi hi1 hi2
  obtain ⟨s2, m2, n2⟩ := key j hj hj1 hj2
  exact mul_left_cancel (mul_right_cancel (H3.eq_of_inverts hti hfin hinf hkC' m1 m2 s2 n1 n2))
theorem exists_sqrt (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hconn : IsDefinablyConnected L C)
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y := by
  let U : Subgroup G :=
    { carrier := {x | x ∈ C ∧ x ^ 2 = 1}
      one_mem' := ⟨C.one_mem, one_pow 2⟩
      mul_mem' := fun {x y} hx hy => ⟨C.mul_mem hx.1 hy.1, by
        rw [Commute.mul_pow (hcomm x hx.1 y hy.1), hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨C.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hU : Finite U := hodd U fun u => Subtype.ext u.2.2
  let D : Subgroup G :=
    { carrier := (fun x => x ^ 2) '' (C : Set G)
      one_mem' := ⟨1, C.one_mem, one_pow 2⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, C.mul_mem hx hy, Commute.mul_pow (hcomm x hx y hy) 2⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, C.inv_mem hx, inv_pow x 2⟩ }
  have hf : IsDefinable L {x : Fin 2 → G | x 0 ^ 2 = x 1} := def_pow hmul 2 0 1
  have hD : IsDefinableSubgroup L D := def_image1 (f := fun x : G => x ^ 2) hf hC
  have hle : D ≤ C := by
    rintro _ ⟨x, hx, rfl⟩
    exact C.pow_mem hx 2
  have hrank : R.rank (S1 (D : Set G)) = R.rank (S1 (C : Set G)) := by
    change R.rank (S1 ((fun x => x ^ 2) '' (C : Set G))) = _
    rw [← S1_image]
    refine rank_image_of_finite_fibers R (defFun_one (f := fun x : G => x ^ 2) hf) hC fun b => ?_
    rcases Set.eq_empty_or_nonempty
      {x | x ∈ S1 (C : Set G) ∧ (fun _ : Fin 1 => x 0 ^ 2) = b} with h | ⟨x, hx, hxb⟩
    · rw [h]
      exact Set.finite_empty
    · refine (Set.finite_range fun u : U => (fun _ : Fin 1 => x 0 * (u : G))).subset ?_
      rintro y ⟨hy, hyb⟩
      have hx : x 0 ∈ C := hx
      have hy : y 0 ∈ C := hy
      have e : y 0 ^ 2 = x 0 ^ 2 := congrFun (hyb.trans hxb.symm) 0
      refine ⟨⟨(x 0)⁻¹ * y 0, C.mul_mem (C.inv_mem hx) hy, ?_⟩, funext fun j => ?_⟩
      · rw [Commute.mul_pow (hcomm _ (C.inv_mem hx) _ hy), e, inv_pow, inv_mul_cancel]
      · rw [Subsingleton.elim j 0]
        exact mul_inv_cancel_left _ _
  have hDC : D = C := by
    by_contra hne
    exact absurd hrank (rank_lt_of_connected R hmul hD hC hconn (lt_of_le_of_ne hle hne)).ne
  intro y hy
  rw [← hDC] at hy
  exact hy
def cls (i : G) : Set G := {x | ∃ g : G, g * i * g⁻¹ = x}
theorem def_conj_elt (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L {x : Fin 2 → G | x 0 * i * (x 0)⁻¹ = x 1} := by
  refine def_congr (def_exists ((def_rmul hmul i (Sum.inl 0) (Sum.inr 0)).inter
    (def_mul hmul (Sum.inl 1) (Sum.inl 0) (Sum.inr 0)))) fun x => ?_
  change x 0 * i * (x 0)⁻¹ = x 1 ↔ ∃ y : G, x 0 * i = y ∧ x 1 * x 0 = y
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨y, h1, h2⟩ => h1.trans h2.symm⟩
theorem def_cls (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L (S1 (cls i)) := by
  refine def_congr (def_image1 (f := fun g : G => g * i * g⁻¹) (def_conj_elt hmul i)
    def_univ1) fun x => ?_
  exact ⟨fun ⟨g, h⟩ => ⟨g, trivial, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩
theorem rank_centralizer (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {i : G} (hi : i ∈ C) (hi1 : i ≠ 1) :
    R.rank (S1 ((Subgroup.centralizer ({i} : Set G) : Subgroup G) : Set G)) =
      R.rank (S1 (C : Set G)) := by
  have hZ := def_centralizer_singleton hmul i
  refine le_antisymm ?_ (rank_mono R hC hZ fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.2 (hcomm _ hx _ hi))
  rw [← rank_normalizer R hmul hC hfin]
  exact rank_mono R hZ (def_normalizer hmul hC) fun x hx =>
    H3.centralizer_le_normalizer hti hi hi1 hx
theorem def_conj_preimage (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G)
    {A : Set G} (hA : IsDefinable L (S1 A)) :
    IsDefinable L (S1 {g : G | g * i * g⁻¹ ∈ A}) :=
  def_congr (def_preimage (defFun_one (f := fun g : G => g * i * g⁻¹) (def_conj_elt hmul i)) hA)
    fun _ => Iff.rfl
theorem rank_conj_preimage (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {i : G} (hi : i ∈ C) (hi1 : i ≠ 1)
    {A : Set G} (hA : IsDefinable L (S1 A)) (hAi : A ⊆ cls i) :
    R.rank (S1 {g : G | g * i * g⁻¹ ∈ A}) = R.rank (S1 A) + R.rank (S1 (C : Set G)) := by
  have hP := def_conj_preimage hmul i hA
  have hF := defFun_one (f := fun g : G => g * i * g⁻¹) (def_conj_elt hmul i)
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hC
  have himg : (fun (x : Fin 1 → G) (_ : Fin 1) => x 0 * i * (x 0)⁻¹) ''
      S1 {g : G | g * i * g⁻¹ ∈ A} = S1 A := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hx
      obtain ⟨g, hg⟩ := hAi hx
      refine ⟨fun _ => g, ?_, funext fun j => ?_⟩
      · change g * i * g⁻¹ ∈ A
        rw [hg]
        exact hx
      · rw [Subsingleton.elim j 0]
        exact hg
  rw [hc, rank_eq_image_add R hF hP c ?_, himg]
  rintro _ ⟨x, hx, rfl⟩
  have hZ := def_centralizer_singleton hmul i
  rw [← hc, ← rank_centralizer R hmul hC hti hfin hcomm hi hi1, ← rank_lcoset R hmul (x 0) hZ]
  congr 1
  ext y
  constructor
  · rintro ⟨_, h⟩
    have h : y 0 * i * (y 0)⁻¹ = x 0 * i * (x 0)⁻¹ := congrFun h 0
    refine ⟨(x 0)⁻¹ * y 0, Subgroup.mem_centralizer_singleton_iff.2 ?_, mul_inv_cancel_left _ _⟩
    rw [mul_inv_eq_iff_eq_mul] at h
    rw [mul_assoc, h]
    group
  · rintro ⟨d, hd, hdy⟩
    have hdy : x 0 * d = y 0 := hdy
    have hd : d * i = i * d := Subgroup.mem_centralizer_singleton_iff.1 hd
    have e : y 0 * i * (y 0)⁻¹ = x 0 * i * (x 0)⁻¹ := by
      rw [← hdy, mul_assoc (x 0) d i, hd]
      group
    refine ⟨?_, funext fun _ => e⟩
    change y 0 * i * (y 0)⁻¹ ∈ A
    rw [e]
    exact hx
theorem rank_cls (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {i : G} (hi : i ∈ C) (hi1 : i ≠ 1) :
    R.rank (S1 (Set.univ : Set G)) = R.rank (S1 (cls i)) + R.rank (S1 (C : Set G)) := by
  rw [← rank_conj_preimage R hmul hC hti hfin hcomm hi hi1 (def_cls hmul i) (fun _ h => h)]
  congr 1
  ext x
  exact ⟨fun _ => ⟨x 0, rfl⟩, fun _ => trivial⟩
theorem compl_small (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {X : Set G} (hX : IsDefinable L (S1 X))
    (hr : R.rank (S1 X) = R.rank (S1 (Set.univ : Set G))) :
    ¬ R.rank (S1 ((⊤ : Subgroup G) : Set G)) ≤
      R.rank (S1 (((⊤ : Subgroup G) : Set G) \ X)) := by
  intro hle
  have hD : IsDefinable L (S1 (((⊤ : Subgroup G) : Set G) \ X)) := Set.Definable.sdiff def_top hX
  rw [Subgroup.coe_top] at hle hD
  obtain ⟨x, hx, hx'⟩ := inter_nonempty_univ R hmul hG hX hD hr
    (le_antisymm (rank_mono R hD def_univ1 fun _ _ => trivial) hle)
  exact hx'.2 hx
theorem rank_cls_sdiff (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {i : G} (hi : i ∈ C) (hi1 : i ≠ 1)
    (hi2 : i ^ 2 = 1) :
    R.rank (S1 (cls i \ (Subgroup.normalizer (C : Set G) : Set G))) =
      R.rank (S1 (cls i)) := by
  classical
  have hNd := def_normalizer hmul hC
  have hI := def_cls hmul i
  have hD : IsDefinable L (S1 (cls i \ (Subgroup.normalizer (C : Set G) : Set G))) :=
    Set.Definable.sdiff hI hNd
  have hIN : IsDefinable L (S1 (cls i ∩ (Subgroup.normalizer (C : Set G) : Set G))) :=
    Set.Definable.inter hI hNd
  obtain ⟨m, hm⟩ := exists_rank_eq R hI ⟨fun _ => i, 1, by group⟩
  refine le_antisymm (rank_mono R hD hI fun _ h => h.1) ?_
  have hle : (m : WithBot ℕ) ≤
      R.rank (S1 (cls i ∩ (Subgroup.normalizer (C : Set G) : Set G)) ∪
        S1 (cls i \ (Subgroup.normalizer (C : Set G) : Set G))) := by
    rw [← hm]
    refine rank_mono R hI (hIN.union hD) fun x hx => ?_
    by_cases h : x 0 ∈ Subgroup.normalizer (C : Set G)
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  rcases le_rank_union R m hIN hD hle with h | h
  swap
  · rw [hm]
    exact h
  exfalso
  have hP := def_conj_preimage hmul i hIN
  have hPr : R.rank (S1 {g : G | g * i * g⁻¹ ∈
      cls i ∩ (Subgroup.normalizer (C : Set G) : Set G)}) =
      R.rank (S1 (Set.univ : Set G)) := by
    refine le_antisymm (rank_mono R hP def_univ1 fun _ _ => trivial) ?_
    rw [rank_conj_preimage R hmul hC hti hfin hcomm hi hi1 hIN Set.inter_subset_left,
      rank_cls R hmul hC hti hfin hcomm hi hi1, hm]
    exact add_le_add_left h _
  obtain ⟨s, hs⟩ := exists_finset_iInf R hmul
    (fun c : G => (Subgroup.normalizer (C : Set G)).map (MulAut.conj c).toMonoidHom)
    (fun c => def_conj_subgroup hmul c hNd)
  obtain ⟨x, _, hx⟩ := exists_translates R hmul (C := ⊤) def_top hP
    (compl_small R hmul hG hP hPr) (s.image fun c => c⁻¹) (fun _ _ => trivial)
  have hall : ∀ c : G, c⁻¹ * (x * i * x⁻¹) * c ∈ Subgroup.normalizer (C : Set G) := by
    have h1 : Subgroup.zpowers (x * i * x⁻¹) ≤ s.inf
        (fun c : G => (Subgroup.normalizer (C : Set G)).map (MulAut.conj c).toMonoidHom) := by
      refine Finset.le_inf fun c hc => Subgroup.zpowers_le.2 ((H3.mem_map_conj _ _ _).2 ?_)
      have h2 : (c⁻¹ * x) * i * (c⁻¹ * x)⁻¹ ∈ Subgroup.normalizer (C : Set G) :=
        (hx c⁻¹ (Finset.mem_image_of_mem _ hc)).2
      have e : c⁻¹ * (x * i * x⁻¹) * c = (c⁻¹ * x) * i * (c⁻¹ * x)⁻¹ := by group
      rw [e]
      exact h2
    intro c
    rw [← hs] at h1
    exact (H3.mem_map_conj _ _ _).1
      (Subgroup.mem_iInf.1 (h1 (Subgroup.mem_zpowers _)) c)
  have hj2 : (x * i * x⁻¹) ^ 2 = 1 := by rw [conj_pow, hi2, mul_one, mul_inv_cancel]
  have hj1 : x * i * x⁻¹ ≠ 1 := fun h' => hi1 (conj_eq_one_iff.1 h')
  have hjx : x * i * x⁻¹ ∈ C.map (MulAut.conj x).toMonoidHom := by
    refine (H3.mem_map_conj C x _).2 ?_
    have e : x⁻¹ * (x * i * x⁻¹) * x = i := by group
    rw [e]
    exact hi
  have hlt := rank_lt_of_connected R hmul hC def_top hG hproper
  have hΓ := def_conjUnion hmul (def_sdiff_one hC)
  have hGΓ : IsDefinable L
      (S1 (((⊤ : Subgroup G) : Set G) \ conjUnion ((C : Set G) \ {1}))) :=
    Set.Definable.sdiff def_top hΓ
  have hCx := def_conj_subgroup hmul x hC
  have hinvG : ∀ y ∈ (⊤ : Subgroup G), (x * i * x⁻¹) * y * (x * i * x⁻¹)⁻¹ = y⁻¹ := by
    refine inverts_of_generic R hmul def_top hj2 fun hle2 => ?_
    obtain ⟨r, hr⟩ := exists_rank_subgroup R (def_top (L := L) (G := G))
    have d1 := def_lcoset hmul (x * i * x⁻¹) hGΓ
    have d2 := def_lcoset hmul (x * i * x⁻¹) hCx
    have h3 := hle2.trans (rank_mono R (def_coset_pow_ne hmul def_top _ 2) (d1.union d2) ?_)
    · rw [hr] at h3
      rcases le_rank_union R r d1 d2 h3 with h4 | h4
      · rw [rank_lcoset R hmul _ hGΓ, ← hr] at h4
        exact compl_small R hmul hG hΓ (rank_conjUnion_C R hmul hC hinf hti hfin) h4
      · rw [rank_lcoset R hmul _ hCx, rank_conj_subgroup R hmul x hC, ← hr] at h4
        exact absurd hlt (not_lt.2 h4)
    · rintro y ⟨⟨z, _, hzy⟩, hy2⟩
      by_cases hz : z ∈ conjUnion ((C : Set G) \ {1})
      swap
      · exact Or.inl ⟨z, ⟨trivial, hz⟩, hzy⟩
      by_cases hzx : z ∈ C.map (MulAut.conj x).toMonoidHom
      · exact Or.inr ⟨z, hzx, hzy⟩
      exfalso
      obtain ⟨k, d, ⟨hd, hd1⟩, hkz⟩ := hz
      have hzk : z ∈ C.map (MulAut.conj k).toMonoidHom := by
        refine (H3.mem_map_conj C k z).2 ?_
        have e : k⁻¹ * z * k = d := by rw [← hkz]; group
        rw [e]
        exact hd
      have hnC : k⁻¹ * (x * i * x⁻¹) * k ∉ C := by
        intro h4
        apply hzx
        rw [← H3.map_conj_eq_of_mem hti hj1 ((H3.mem_map_conj C k _).2 h4) hjx]
        exact hzk
      have hs2 : (k⁻¹ * (x * i * x⁻¹) * k) ^ 2 = 1 := by
        have := conj_pow (i := 2) (a := k⁻¹) (b := x * i * x⁻¹)
        rw [inv_inv] at this
        rw [this, hj2, mul_one, inv_mul_cancel]
      have h5 := (inverts_of_sq_mem R hmul hG hC hinf hti hfin (hall k) hnC
        (by rw [hs2]; exact C.one_mem)).2
      have h6 := H3.coset_sq_eq_one hs2 h5 hd
      apply hy2
      have hzy : x * i * x⁻¹ * z = y 0 := hzy
      have e : y 0 = (k * d⁻¹) * (d * (k⁻¹ * (x * i * x⁻¹) * k)) * (k * d⁻¹)⁻¹ := by
        rw [← hzy, ← hkz]
        group
      rw [e, conj_pow, h6, mul_one, mul_inv_cancel]
  have hcG := H3.comm_of_inverts hinvG
  have hNtop : Subgroup.normalizer (C : Set G) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun g => Subgroup.mem_normalizer_iff.2 fun y => ?_
    rw [hcG g trivial y trivial, mul_inv_cancel_right]
  have h7 := rank_normalizer R hmul hC hfin
  rw [hNtop] at h7
  exact hlt.ne h7.symm
theorem conj_involution (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {a : G}
    (haC : a ∉ C) (ha2 : a ^ 2 = 1) (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) {i : G}
    (hi : i ∈ C) (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1) : ∃ g : G, g * i * g⁻¹ = a := by
  have hcomm := H3.comm_of_inverts hinv
  have hV := def_rcoset hmul a hC
  have hB : IsDefinable L (S1 (cls i \ (Subgroup.normalizer (C : Set G) : Set G))) :=
    Set.Definable.sdiff (def_cls hmul i) (def_normalizer hmul hC)
  obtain ⟨m, hm⟩ := exists_rank_eq R (def_cls hmul i) ⟨fun _ => i, 1, by group⟩
  have hBr := rank_cls_sdiff R hmul hG hproper hC hinf hti hfin hcomm hi hi1 hi2
  rw [hm] at hBr
  have hcls2 : ∀ r ∈ cls i, r ^ 2 = 1 := by
    rintro _ ⟨g, rfl⟩
    rw [conj_pow, hi2, mul_one, mul_inv_cancel]
  have hE := def_pairs hmul hV hB
  have hdW := def_image (def_proj (L := L) 0) hE
  have hrW := rank_image_of_injOn R (def_proj 0) hE (by
    rintro z ⟨⟨c, hc, h1⟩, h2⟩ z' ⟨⟨d, hd, h3⟩, h4⟩ h0
    have h0 : z 0 = z' 0 := congrFun h0 0
    have h1 : c * a = z 1 := h1
    have h3 : d * a = z' 1 := h3
    have s1 := H3.coset_sq_eq_one ha2 hinv hc
    have s2 := H3.coset_sq_eq_one ha2 hinv hd
    have e1 : c * a * (z 0 * z 1) = d * a * (z' 0 * z' 1) := by
      have f1 : c * a * (z 0 * z 1) = (z 0)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]
        have q := hcls2 _ h2.1
        rw [h1]
        calc z 1 * (z 0 * z 1) * z 0 = z 1 * (z 0 * z 1) ^ 2 * (z 1)⁻¹ := by rw [sq]; group
          _ = 1 := by rw [q, mul_one, mul_inv_cancel]
      have f2 : d * a * (z' 0 * z' 1) = (z' 0)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]
        have q := hcls2 _ h4.1
        rw [h3]
        calc z' 1 * (z' 0 * z' 1) * z' 0 = z' 1 * (z' 0 * z' 1) ^ 2 * (z' 1)⁻¹ := by
              rw [sq]; group
          _ = 1 := by rw [q, mul_one, mul_inv_cancel]
      rw [f1, f2, h0]
    have h5 := (H3.mul_injOn_coset_involutions hti ha2 hinv hc hd (hcls2 _ h2.1) h2.2
      (hcls2 _ h4.1) e1).1
    funext t
    fin_cases t
    · exact h0
    · change z 1 = z' 1
      rw [← h1, ← h3, h5])
  rw [rank_pairs R hmul hV hB hBr, rank_rcoset R hmul a hC, add_comm, ← hm,
    ← rank_cls R hmul hC hti hfin hcomm hi hi1] at hrW
  have hWe : (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) '' pairs ((fun x => x * a) '' (C : Set G))
      (cls i \ (Subgroup.normalizer (C : Set G) : Set G)) =
      S1 {w : G | ∃ v ∈ (fun x => x * a) '' (C : Set G), w * v ∈
        cls i \ (Subgroup.normalizer (C : Set G) : Set G)} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z 1, hz.1, hz.2⟩
    · rintro ⟨v, hv, hw⟩
      exact ⟨![w 0, v], ⟨hv, hw⟩, funext fun j => by rw [Subsingleton.elim j 0]; rfl⟩
  rw [hWe] at hrW hdW
  obtain ⟨w, ⟨_, ⟨c, hc, rfl⟩, hwr⟩, ⟨k, x, ⟨hx, hx1⟩, hkx⟩⟩ := inter_nonempty_univ R hmul hG hdW
    (def_conjUnion hmul (def_sdiff_one hC)) hrW (rank_conjUnion_C R hmul hC hinf hti hfin)
  have hwr : w * (c * a) ∈ cls i \ (Subgroup.normalizer (C : Set G) : Set G) := hwr
  have hv2 : (c * a) ^ 2 = 1 := H3.coset_sq_eq_one ha2 hinv hc
  have hvi := H3.inv_eq_self_of_sq hv2
  obtain ⟨g, hg⟩ := hwr.1
  have conj2 : ∀ t : G, t ^ 2 = 1 → (k⁻¹ * t * k) ^ 2 = 1 := by
    intro t ht
    have := conj_pow (i := 2) (a := k⁻¹) (b := t)
    rw [inv_inv] at this
    rw [this, ht, mul_one, inv_mul_cancel]
  have hr2 := conj2 _ (hcls2 _ hwr.1)
  have hvk2 := conj2 _ hv2
  have hprod : (k⁻¹ * (w * (c * a)) * k) * (k⁻¹ * (c * a) * k) = x := by
    calc _ = k⁻¹ * w * (c * a) ^ 2 * k := by rw [sq]; group
      _ = x := by rw [hv2, ← hkx]; group
  have hx1 : x ≠ 1 := hx1
  have hNN := H3.mem_normalizer_of_mul_mem hti hr2 hvk2 (by rw [hprod]; exact hx)
    (by rw [hprod]; exact hx1)
  have hvinv : ∀ y ∈ C, (c * a) * y * (c * a)⁻¹ = y⁻¹ := by
    intro y hy
    have e : (c * a) * y * (c * a)⁻¹ = c * (a * y * a⁻¹) * c⁻¹ := by group
    rw [e, hinv y hy, hcomm c hc _ (C.inv_mem hy), mul_inv_cancel_right]
  have hvC : c * a ∉ C := fun h => haC ((C.mul_mem_cancel_left hc).1 h)
  have hvkC : k⁻¹ * (c * a) * k ∉ C := by
    intro hvk
    have hrk : k⁻¹ * (w * (c * a)) * k ∈ C := by
      refine (C.mul_mem_cancel_right hvk).1 ?_
      rw [hprod]
      exact hx
    have hv1 : k⁻¹ * (c * a) * k ≠ 1 := H3.conj_ne_one k fun h => hvC (h ▸ C.one_mem)
    have hr1 : k⁻¹ * (w * (c * a)) * k ≠ 1 := H3.conj_ne_one k fun h => hwr.2 (by
      change w * (c * a) ∈ Subgroup.normalizer (C : Set G)
      rw [h]
      exact Subgroup.one_mem _)
    have h := involution_unique R hmul hG hC hinf hti hfin hvC hvinv hvk hrk hr1 hr2 hvk hv1 hvk2
    apply hx1
    rw [← hprod, h, ← sq, hvk2]
  have hvkinv := (inverts_of_sq_mem R hmul hG hC hinf hti hfin hNN.2 hvkC
    (by rw [hvk2]; exact C.one_mem)).2
  have hsqrt := exists_sqrt R hmul hodd hC hconn hcomm
  have move : ∀ t y : G, y ∈ C → t ^ 2 = 1 → (∀ u ∈ C, t * u * t⁻¹ = u⁻¹) →
      y * t * y⁻¹ = y ^ 2 * t := by
    intro t y hy ht htinv
    have h1 := htinv y⁻¹ (C.inv_mem hy)
    rw [inv_inv, mul_inv_eq_iff_eq_mul] at h1
    rw [mul_assoc, h1, sq, mul_assoc]
  obtain ⟨y, hy, hyx⟩ := hsqrt x hx
  obtain ⟨u, hu, huc⟩ := hsqrt c hc
  have m1 := move _ y hy hvk2 hvkinv
  have m2 := move a u hu ha2 hinv
  rw [huc] at m2
  have m3 : x * (k⁻¹ * (c * a) * k) = k⁻¹ * (w * (c * a)) * k := by
    rw [← hprod, mul_assoc, ← sq, hvk2, mul_one]
  rw [hyx, m3, ← hg, ← m2] at m1
  refine ⟨u⁻¹ * k * y⁻¹ * k⁻¹ * g, ?_⟩
  calc _ = u⁻¹ * k * y⁻¹ * (k⁻¹ * (g * i * g⁻¹) * k) * y * k⁻¹ * u := by group
    _ = a := by rw [← m1]; group
theorem conj_and_unique (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) {a : G}
    (haC : a ∉ C) (ha2 : a ^ 2 = 1) (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) {i : G}
    (hi : i ∈ C) (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1) :
    (∃ g : G, g * i * g⁻¹ = a) ∧ ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i := by
  obtain ⟨g, hg⟩ := conj_involution R hmul hG hodd hproper hC hconn hinf hti hfin haC ha2 hinv
    hi hi1 hi2
  refine ⟨⟨g, hg⟩, fun x hx hx2 => ?_⟩
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  · refine Or.inr (involution_unique R hmul hG hC hinf hti hfin haC hinv (k := g) ?_ hx hx1 hx2
      hi hi1 hi2)
    have e : g⁻¹ * a * g = i := by rw [← hg]; group
    rw [e]
    exact hi
theorem infinite_of_proper (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) : Infinite C := by
  by_contra hni
  have hf : Finite C := not_infinite_iff_finite.1 hni
  have h := hconn ⊥ (by rw [Subgroup.map_bot]; exact def_bot)
    Subgroup.finiteIndex_of_finite_quotient
  have hbot : ∀ x ∈ C, x = 1 := by
    intro x hx
    have h1 : (⟨x, hx⟩ : C) ∈ (⊥ : Subgroup C) := by
      rw [h]
      exact Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_bot.1 h1)
  have hNtop : Subgroup.normalizer (C : Set G) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun g => Subgroup.mem_normalizer_iff.2 fun y => ?_
    constructor
    · intro hy
      rw [hbot y hy, mul_one, mul_inv_cancel]
      exact C.one_mem
    · intro hy
      rw [conj_eq_one_iff.1 (hbot _ hy)]
      exact C.one_mem
  have h7 := rank_normalizer R hmul hC hfin
  rw [hNtop] at h7
  exact (rank_lt_of_connected R hmul hC def_top hG hproper).ne h7.symm
theorem dihedral_summary (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (C : Subgroup G) (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (heven : Even (C.relIndex (Subgroup.normalizer (C : Set G)))) :
    Infinite C ∧ (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) ∧ (∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y) ∧
      ∃ a ∈ Subgroup.normalizer (C : Set G), a ∉ C ∧ a ^ 2 = 1 ∧
        (∀ y ∈ C, a * y * a⁻¹ = y⁻¹) ∧ (∀ c ∈ C, (c * a) ^ 2 = 1) ∧
        ∀ i ∈ C, i ≠ 1 → i ^ 2 = 1 →
          (∃ g : G, g * i * g⁻¹ = a) ∧ ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i := by
  have hinf := infinite_of_proper R hmul hG hproper hC hconn hfin
  obtain ⟨a, haN, haC, ha2, hinv⟩ :=
    exists_inverting_involution R hmul hG hC hinf hti hfin heven
  have hcomm := H3.comm_of_inverts hinv
  exact ⟨hinf, hcomm, exists_sqrt R hmul hodd hC hconn hcomm, a, haN, haC, ha2, hinv,
    fun c hc => H3.coset_sq_eq_one ha2 hinv hc, fun i hi hi1 hi2 =>
      conj_and_unique R hmul hG hodd hproper hC hconn hinf hti hfin haC ha2 hinv hi hi1 hi2⟩
end H5
open OMA.S_arxiv_1901_04453
namespace H4
structure Geo (P : Type*) where
  Line : Set P → Prop
  Plane : Set P → Prop
  f1 : ∀ {l m : Set P} {p q : P}, Line l → Line m → p ≠ q → p ∈ l → q ∈ l → p ∈ m → q ∈ m → l = m
  f2 : ∀ {l A : Set P} {p q : P}, Line l → Plane A → p ≠ q → p ∈ l → q ∈ l → p ∈ A → q ∈ A → l ⊆ A
  f3 : ∀ {l A B : Set P} {p q : P}, Line l → Plane A → Plane B → A ≠ B → p ≠ q →
    p ∈ l → q ∈ l → p ∈ A → q ∈ A → p ∈ B → q ∈ B → A ∩ B = l
namespace Geo
variable {P : Type*} (S : Geo P)
def Col (x y z : P) : Prop := ∃ l, S.Line l ∧ x ∈ l ∧ y ∈ l ∧ z ∈ l
def Par (H : Set P) (p q x y : P) : Prop :=
  ∃ e ∈ H, ∃ f ∈ H, S.Col p q e ∧ S.Col x y e ∧ S.Col p x f ∧ S.Col q y f
def Dil (H : Set P) (p q r x y : P) : Prop :=
  ∃ f ∈ H, S.Col p x y ∧ S.Col q x f ∧ S.Col r y f
variable {S}
lemma Col.swap12 {x y z : P} (h : S.Col x y z) : S.Col y x z := by
  obtain ⟨l, hl, hx, hy, hz⟩ := h
  exact ⟨l, hl, hy, hx, hz⟩
lemma Col.swap23 {x y z : P} (h : S.Col x y z) : S.Col x z y := by
  obtain ⟨l, hl, hx, hy, hz⟩ := h
  exact ⟨l, hl, hx, hz, hy⟩
lemma Col.mem_plane {A : Set P} {x y z : P} (h : S.Col x y z) (hA : S.Plane A) (hxy : x ≠ y)
    (hx : x ∈ A) (hy : y ∈ A) : z ∈ A := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h
  exact S.f2 hl hA hxy h1 h2 hx hy h3
theorem plane_unique {A B l : Set P} {x y z : P} (hA : S.Plane A) (hB : S.Plane B)
    (hl : S.Line l) (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) (hz : z ∉ l)
    (hxA : x ∈ A) (hyA : y ∈ A) (hzA : z ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) (hzB : z ∈ B) :
    A = B := by
  by_contra hne
  apply hz
  rw [← S.f3 hl hA hB hne hxy hx hy hxA hyA hxB hyB]
  exact ⟨hzA, hzB⟩
theorem meet_unique {H : Set P} {p q e e' : P} (hH : S.Plane H) (hp : p ∉ H) (hpq : p ≠ q)
    (he : e ∈ H) (he' : e' ∈ H) (h : S.Col p q e) (h' : S.Col p q e') : e = e' := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h
  obtain ⟨m, hm, k1, k2, k3⟩ := h'
  by_contra hne
  have hlm : l = m := S.f1 hl hm hpq h1 h2 k1 k2
  subst hlm
  exact hp (S.f2 hl hH hne h3 k3 he he' h1)
theorem desargues {H P1 P2 P3 m : Set P} {p q e x x' y y' f f' g : P}
    (hH : S.Plane H) (h1 : S.Plane P1) (h2 : S.Plane P2) (h3 : S.Plane P3) (h23 : P2 ≠ P3)
    (hpH : p ∉ H) (hf : f ∈ H) (hf' : f' ∈ H) (hg : g ∈ H)
    (hm : S.Line m) (hfm : f ∈ m) (hfm' : f' ∈ m) (hff : f ≠ f')
    (hp1 : p ∈ P1) (hx1 : x ∈ P1) (hx1' : x' ∈ P1)
    (hq2 : q ∈ P2) (hy2 : y ∈ P2) (hy2' : y' ∈ P2)
    (he3 : e ∈ P3) (hx3 : x ∈ P3) (hx3' : x' ∈ P3)
    (hpx : p ≠ x) (hpx' : p ≠ x') (hqy : q ≠ y) (hqy' : q ≠ y') (hxx : x ≠ x') (hyy : y ≠ y')
    (hxe : x ≠ e) (hxe' : x' ≠ e)
    (c1 : S.Col p x f) (c2 : S.Col p x' f') (c3 : S.Col x x' g)
    (c4 : S.Col q y f) (c5 : S.Col q y' f') (c6 : S.Col x e y) (c7 : S.Col x' e y')
    (c8 : ∃ n, S.Line n ∧ y ∈ n ∧ y' ∈ n) : S.Col y y' g := by
  have hH1 : H ≠ P1 := by
    rintro rfl
    exact hpH hp1
  have a1 : f ∈ P1 := c1.mem_plane h1 hpx hp1 hx1
  have a2 : f' ∈ P1 := c2.mem_plane h1 hpx' hp1 hx1'
  have a3 : g ∈ P1 := c3.mem_plane h1 hxx hx1 hx1'
  have a4 : g ∈ m := by
    rw [← S.f3 hm hH h1 hH1 hff hfm hfm' hf hf' a1 a2]
    exact ⟨hg, a3⟩
  have b1 : f ∈ P2 := c4.mem_plane h2 hqy hq2 hy2
  have b2 : f' ∈ P2 := c5.mem_plane h2 hqy' hq2 hy2'
  have b3 : g ∈ P2 := S.f2 hm h2 hff hfm hfm' b1 b2 a4
  have d1 : y ∈ P3 := c6.mem_plane h3 hxe hx3 he3
  have d2 : y' ∈ P3 := c7.mem_plane h3 hxe' hx3' he3
  have d3 : g ∈ P3 := c3.mem_plane h3 hxx hx3 hx3'
  obtain ⟨n, hn, n1, n2⟩ := c8
  refine ⟨n, hn, n1, n2, ?_⟩
  rw [← S.f3 hn h2 h3 h23 hyy n1 n2 hy2 hy2' d1 d2]
  exact ⟨b3, d3⟩
theorem trace_ne {H : Set P} {p x x' f f' : P} (hpH : p ∉ H) (hf : f ∈ H)
    (c1 : S.Col p x f) (c2 : S.Col p x' f') (hn : ¬ S.Col p x x') : f ≠ f' := by
  rintro rfl
  obtain ⟨l, hl, h1, h2, h3⟩ := c1
  obtain ⟨k, hk, k1, k2, k3⟩ := c2
  have hpf : p ≠ f := by
    rintro rfl
    exact hpH hf
  have hlk : l = k := S.f1 hl hk hpf h1 h3 k1 k3
  subst hlk
  exact hn ⟨l, hl, h1, h2, k2⟩
theorem lemmaD {H P1 P2 P3 m : Set P} {p q x x' y y' g : P}
    (hH : S.Plane H) (h1 : S.Plane P1) (h2 : S.Plane P2) (h3 : S.Plane P3)
    (hm : S.Line m) (hm1 : P1 ∩ H = m)
    (hp1 : p ∈ P1) (hx1 : x ∈ P1) (hx1' : x' ∈ P1)
    (hq2 : q ∈ P2) (hy2 : y ∈ P2) (hy2' : y' ∈ P2)
    (hx3 : x ∈ P3) (hy3 : y ∈ P3) (hx3' : x' ∈ P3) (hq3 : q ∉ P3)
    (hpH : p ∉ H) (hxH : x ∉ H) (hxH' : x' ∉ H)
    (hpq : p ≠ q) (hxy : x ≠ y) (hqy : q ≠ y) (hqy' : q ≠ y') (hyy : y ≠ y')
    (hn : ¬ S.Col p x x') (hpx : p ≠ x) (hpx' : p ≠ x') (hxx : x ≠ x')
    (hg : g ∈ H) (c3 : S.Col x x' g) (c8 : ∃ n, S.Line n ∧ y ∈ n ∧ y' ∈ n)
    (r : S.Par H p q x y) (r' : S.Par H p q x' y') : S.Par H x y x' y' := by
  obtain ⟨e, he, f, hf, c0, c6, c1, c4⟩ := r
  obtain ⟨e', he', f', hf', c0', c7, c2, c5⟩ := r'
  have hee : e = e' := meet_unique hH hpH hpq he he' c0 c0'
  subst hee
  have hff : f ≠ f' := trace_ne hpH hf c1 c2 hn
  have h23 : P2 ≠ P3 := by
    rintro rfl
    exact hq3 hq2
  have m1 : f ∈ m := by
    rw [← hm1]
    exact ⟨c1.mem_plane h1 hpx hp1 hx1, hf⟩
  have m2 : f' ∈ m := by
    rw [← hm1]
    exact ⟨c2.mem_plane h1 hpx' hp1 hx1', hf'⟩
  have hxe : x ≠ e := by
    rintro rfl
    exact hxH he
  have hxe' : x' ≠ e := by
    rintro rfl
    exact hxH' he
  exact ⟨e, he, g, hg, c6, c7, c3, desargues hH h1 h2 h3 h23 hpH hf hf' hg hm m1 m2 hff
    hp1 hx1 hx1' hq2 hy2 hy2' (c6.mem_plane h3 hxy hx3 hy3) hx3 hx3' hpx hpx' hqy hqy' hxx hyy
    hxe hxe' c1 c2 c3 c4 c5 c6.swap23 c7.swap23 c8⟩
theorem lemmaD' {H P1 P2 P3 m : Set P} {p q r x x' y y' g : P}
    (hH : S.Plane H) (h1 : S.Plane P1) (h2 : S.Plane P2) (h3 : S.Plane P3)
    (hm : S.Line m) (hm1 : P1 ∩ H = m)
    (hq1 : q ∈ P1) (hx1 : x ∈ P1) (hx1' : x' ∈ P1)
    (hr2 : r ∈ P2) (hy2 : y ∈ P2) (hy2' : y' ∈ P2)
    (hp3 : p ∈ P3) (hx3 : x ∈ P3) (hx3' : x' ∈ P3) (hr3 : r ∉ P3)
    (hqH : q ∉ H) (hn : ¬ S.Col q x x') (hqx : q ≠ x) (hqx' : q ≠ x') (hxx : x ≠ x')
    (hpx : p ≠ x) (hpx' : p ≠ x') (hry : r ≠ y) (hry' : r ≠ y') (hyy : y ≠ y')
    (hg : g ∈ H) (c3 : S.Col x x' g) (c8 : ∃ n, S.Line n ∧ y ∈ n ∧ y' ∈ n)
    (d : S.Dil H p q r x y) (d' : S.Dil H p q r x' y') : S.Col y y' g := by
  obtain ⟨f, hf, c6, c1, c4⟩ := d
  obtain ⟨f', hf', c7, c2, c5⟩ := d'
  have hff : f ≠ f' := trace_ne hqH hf c1 c2 hn
  have h23 : P2 ≠ P3 := by
    rintro rfl
    exact hr3 hr2
  have m1 : f ∈ m := by
    rw [← hm1]
    exact ⟨c1.mem_plane h1 hqx hq1 hx1, hf⟩
  have m2 : f' ∈ m := by
    rw [← hm1]
    exact ⟨c2.mem_plane h1 hqx' hq1 hx1', hf'⟩
  exact desargues hH h1 h2 h3 h23 hqH hf hf' hg hm m1 m2 hff
    hq1 hx1 hx1' hr2 hy2 hy2' hp3 hx3 hx3' hqx hqx' hry hry' hxx hyy
    hpx.symm hpx'.symm c1 c2 c3 c4 c5 c6.swap12 c7.swap12 c8
theorem Dil.change_base {H : Set P} {p q r x x' y y' g : P} (hg : g ∈ H) (c3 : S.Col x x' g)
    (d' : S.Dil H p q r x' y') (h : S.Col y y' g) : S.Dil H p x y x' y' := by
  obtain ⟨f', _, c7, _, _⟩ := d'
  exact ⟨g, hg, c7, c3, h⟩
theorem Par.symm_pq {H : Set P} {p q x y : P} (h : S.Par H p q x y) : S.Par H q p y x := by
  obtain ⟨e, he, f, hf, a, b, c, d⟩ := h
  exact ⟨e, he, f, hf, a.swap12, b.swap12, d, c⟩
theorem Par.symm_px {H : Set P} {p q x y : P} (h : S.Par H p q x y) : S.Par H x y p q := by
  obtain ⟨e, he, f, hf, a, b, c, d⟩ := h
  exact ⟨e, he, f, hf, b, a, c.swap12, d.swap12⟩
theorem Par.symm_qx {H : Set P} {p q x y : P} (h : S.Par H p q x y) : S.Par H p x q y := by
  obtain ⟨e, he, f, hf, a, b, c, d⟩ := h
  exact ⟨f, hf, e, he, c, d, a, b⟩
theorem Par.unique {H : Set P} {p q x y y' : P} (hH : S.Plane H) (hpH : p ∉ H) (hqH : q ∉ H)
    (hxH : x ∉ H) (hpq : p ≠ q) (hpx : p ≠ x) (hn : ¬ S.Col p q x)
    (h : S.Par H p q x y) (h' : S.Par H p q x y') : y = y' := by
  obtain ⟨e, he, f, hf, a, b, c, d⟩ := h
  obtain ⟨e', he', f', hf', a', b', c', d'⟩ := h'
  have hee : e = e' := meet_unique hH hpH hpq he he' a a'
  have hff : f = f' := meet_unique hH hpH hpx hf hf' c c'
  subst hee
  subst hff
  have hxe : x ≠ e := by
    rintro rfl
    exact hxH he
  have hqf : q ≠ f := by
    rintro rfl
    exact hqH hf
  obtain ⟨l, hl, l1, l2, l3⟩ := b
  obtain ⟨l', hl', l1', l2', l3'⟩ := b'
  obtain ⟨k, hk, k1, k2, k3⟩ := d
  obtain ⟨k', hk', k1', k2', k3'⟩ := d'
  have e1 : l = l' := S.f1 hl hl' hxe l1 l3 l1' l3'
  have e2 : k = k' := S.f1 hk hk' hqf k1 k3 k1' k3'
  subst e1
  subst e2
  by_contra hyy
  have e3 : l = k := S.f1 hl hk hyy l2 l2' k2 k2'
  subst e3
  obtain ⟨s, hs, s1, s2, s3⟩ := a
  have hqe : q ≠ e := by
    rintro rfl
    exact hqH he
  have e4 : s = l := S.f1 hs hl hqe s2 s3 k1 l3
  subst e4
  exact hn ⟨s, hs, s1, s2, l1⟩
theorem Dil.unique {H : Set P} {p q r x y y' : P} (hH : S.Plane H) (hqH : q ∉ H) (hrH : r ∉ H)
    (hqx : q ≠ x) (hpx : p ≠ x) (hn : ¬ S.Col p x r)
    (h : S.Dil H p q r x y) (h' : S.Dil H p q r x y') : y = y' := by
  obtain ⟨f, hf, a, b, c⟩ := h
  obtain ⟨f', hf', a', b', c'⟩ := h'
  have hff : f = f' := meet_unique hH hqH hqx hf hf' b b'
  subst hff
  have hrf : r ≠ f := by
    rintro rfl
    exact hrH hf
  obtain ⟨l, hl, l1, l2, l3⟩ := a
  obtain ⟨l', hl', l1', l2', l3'⟩ := a'
  obtain ⟨k, hk, k1, k2, k3⟩ := c
  obtain ⟨k', hk', k1', k2', k3'⟩ := c'
  have e1 : l = l' := S.f1 hl hl' hpx l1 l2 l1' l2'
  have e2 : k = k' := S.f1 hk hk' hrf k1 k3 k1' k3'
  subst e1
  subst e2
  by_contra hyy
  have e3 : l = k := S.f1 hl hk hyy l3 l3' k2 k2'
  subst e3
  exact hn ⟨l, hl, l1, l2, k1⟩
end Geo
namespace Geo
variable {P : Type*}
structure DConf (S : Geo P) (H P1 P2 P3 : Set P) (p q x x' y y' : P) : Prop where
  h1 : S.Plane P1
  h2 : S.Plane P2
  h3 : S.Plane P3
  hm : S.Line (P1 ∩ H)
  p1 : p ∈ P1
  x1 : x ∈ P1
  x1' : x' ∈ P1
  q2 : q ∈ P2
  y2 : y ∈ P2
  y2' : y' ∈ P2
  x3 : x ∈ P3
  y3 : y ∈ P3
  x3' : x' ∈ P3
  q3 : q ∉ P3
  pH : p ∉ H
  xH : x ∉ H
  xH' : x' ∉ H
  pq : p ≠ q
  xy : x ≠ y
  qy : q ≠ y
  qy' : q ≠ y'
  yy : y ≠ y'
  ncol : ¬ S.Col p x x'
  px : p ≠ x
  px' : p ≠ x'
  xx : x ≠ x'
  trace : ∃ g ∈ H, S.Col x x' g
  join : ∃ n, S.Line n ∧ y ∈ n ∧ y' ∈ n
structure DConf' (S : Geo P) (H P1 P2 P3 : Set P) (p q r x x' y y' : P) : Prop where
  h1 : S.Plane P1
  h2 : S.Plane P2
  h3 : S.Plane P3
  hm : S.Line (P1 ∩ H)
  q1 : q ∈ P1
  x1 : x ∈ P1
  x1' : x' ∈ P1
  r2 : r ∈ P2
  y2 : y ∈ P2
  y2' : y' ∈ P2
  p3 : p ∈ P3
  x3 : x ∈ P3
  x3' : x' ∈ P3
  r3 : r ∉ P3
  qH : q ∉ H
  ncol : ¬ S.Col q x x'
  qx : q ≠ x
  qx' : q ≠ x'
  xx : x ≠ x'
  px : p ≠ x
  px' : p ≠ x'
  ry : r ≠ y
  ry' : r ≠ y'
  yy : y ≠ y'
  join : ∃ n, S.Line n ∧ y ∈ n ∧ y' ∈ n
variable {S : Geo P}
theorem DConf'.col {H P1 P2 P3 : Set P} {p q r x x' y y' g : P} (hH : S.Plane H)
    (c : S.DConf' H P1 P2 P3 p q r x x' y y') (hg : g ∈ H) (hg' : S.Col x x' g)
    (d : S.Dil H p q r x y) (d' : S.Dil H p q r x' y') : S.Col y y' g :=
  lemmaD' hH c.h1 c.h2 c.h3 c.hm rfl c.q1 c.x1 c.x1' c.r2 c.y2 c.y2' c.p3 c.x3 c.x3' c.r3
    c.qH c.ncol c.qx c.qx' c.xx c.px c.px' c.ry c.ry' c.yy hg hg' c.join d d'
theorem dil_add {H P1 P2 P3 Q1 Q2 Q3 : Set P} {p q r x x' s y y' w : P} (hH : S.Plane H)
    (c : S.DConf' H P1 P2 P3 p q r x' s y' w) (c' : S.DConf' H Q1 Q2 Q3 p q r x s y w)
    (h : S.Par H p x x' s) (d : S.Dil H p q r x y) (d' : S.Dil H p q r x' y')
    (d'' : S.Dil H p q r s w) : S.Par H p y y' w := by
  obtain ⟨e, he, f, hf, a1, a2, a3, a4⟩ := h
  have key : ∀ {x y e : P}, p ≠ x → S.Col p x e → S.Dil H p q r x y → S.Col p y e := by
    intro x y e hpx k1 k2
    obtain ⟨_, _, k3, _, _⟩ := k2
    obtain ⟨l, hl, l1, l2, l3⟩ := k1
    obtain ⟨m, hm, m1, m2, m3⟩ := k3
    have e1 : l = m := S.f1 hl hm hpx l1 l2 m1 m2
    subst e1
    exact ⟨l, hl, l1, m3, l3⟩
  exact ⟨e, he, f, hf, key c'.px a1 d, c.col hH he a2 d' d'', key c.px a3 d',
    c'.col hH hf a4 d d''⟩
end Geo
variable {G : Type*} [Group G] {C : Subgroup G}
lemma mem_map_conj (C : Subgroup G) (g x : G) :
    x ∈ C.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : g⁻¹ * ((MulAut.conj g).toMonoidHom y) * g = y := by
      simp [mul_assoc]
    rw [h]
    exact hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩
lemma map_conj_eq_iff (C : Subgroup G) (g : G) :
    C.map (MulAut.conj g).toMonoidHom = C ↔ g ∈ Subgroup.normalizer (C : Set G) := by
  rw [Subgroup.mem_normalizer_iff'', SetLike.ext_iff]
  constructor
  · intro h x
    exact (h x).symm.trans (mem_map_conj C g x)
  · intro h x
    exact (mem_map_conj C g x).trans (h x).symm
lemma conj_ne_one (g : G) {x : G} (h1 : x ≠ 1) : g⁻¹ * x * g ≠ 1 := by
  intro h
  apply h1
  have h' : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [h', h]
  group
theorem mem_normalizer_of_conj_mem (hti : HasTrivialIntersections C) {g x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) (hg : g * x * g⁻¹ ∈ C) :
    g ∈ Subgroup.normalizer (C : Set G) := by
  by_contra hN
  have hne : C.map (MulAut.conj g).toMonoidHom ≠ C := fun h => hN ((map_conj_eq_iff C g).1 h)
  have hmem : g * x * g⁻¹ ∈ C ⊓ C.map (MulAut.conj g).toMonoidHom := by
    refine ⟨hg, (mem_map_conj C g _).2 ?_⟩
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [e]
    exact hx
  rw [hti g _ rfl hne, Subgroup.mem_bot] at hmem
  exact h1 (conj_eq_one_iff.1 hmem)
theorem map_conj_eq_of_mem (hti : HasTrivialIntersections C) {g h x : G} (h1 : x ≠ 1)
    (hg : x ∈ C.map (MulAut.conj g).toMonoidHom) (hh : x ∈ C.map (MulAut.conj h).toMonoidHom) :
    C.map (MulAut.conj g).toMonoidHom = C.map (MulAut.conj h).toMonoidHom := by
  rw [mem_map_conj] at hg hh
  have e : ∀ y : G, h⁻¹ * g * (g⁻¹ * y * g) * (h⁻¹ * g)⁻¹ = h⁻¹ * y * h := by
    intro y
    group
  have hn : h⁻¹ * g ∈ Subgroup.normalizer (C : Set G) :=
    mem_normalizer_of_conj_mem hti hg (conj_ne_one g h1) (by rw [e]; exact hh)
  ext y
  rw [mem_map_conj, mem_map_conj]
  have hy := Subgroup.mem_normalizer_iff.1 hn (g⁻¹ * y * g)
  rw [e] at hy
  exact hy
theorem centralizer_le_normalizer (hti : HasTrivialIntersections C) {x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) :
    Subgroup.centralizer {x} ≤ Subgroup.normalizer (C : Set G) := by
  intro g hg
  have hc : x * g = g * x := Subgroup.mem_centralizer_iff.1 hg x rfl
  refine mem_normalizer_of_conj_mem hti hx h1 ?_
  rw [← hc, mul_inv_cancel_right]
  exact hx
theorem mem_normalizer_of_inverts (hti : HasTrivialIntersections C) {g x : G}
    (hx : x ∈ C) (h1 : x ≠ 1) (hg : g * x * g⁻¹ = x⁻¹) :
    g ∈ Subgroup.normalizer (C : Set G) :=
  mem_normalizer_of_conj_mem hti hx h1 (by rw [hg]; exact C.inv_mem hx)
structure Dih (C : Subgroup G) (a t : G) : Prop where
  ti : HasTrivialIntersections C
  a_sq : a ^ 2 = 1
  a_not_mem : a ∉ C
  inv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹
  cover : ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a
  t_mem : t ∈ C
  t_ne : t ≠ 1
  t_sq : t ^ 2 = 1
  t_uniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = t
  sq_ne : ∃ y ∈ C, y ^ 2 ≠ 1
  coset : ∀ c ∈ C, ∃ g, c * a = g * t * g⁻¹
def Inv (t : G) : Set G := {x | ∃ g, x = g * t * g⁻¹}
def line (C : Subgroup G) (x g : G) : Set G := {y | g⁻¹ * (x⁻¹ * y) * g ∈ C}
def plane (t g : G) : Set G := {y | g⁻¹ * y ∈ Inv t}
def IsLine (C : Subgroup G) (l : Set G) : Prop := ∃ x g, l = line C x g
def IsPlane (t : G) (A : Set G) : Prop := ∃ g, A = plane t g
lemma mem_line {x g y : G} : y ∈ line C x g ↔ g⁻¹ * (x⁻¹ * y) * g ∈ C := Iff.rfl
lemma mem_plane {t g y : G} : y ∈ plane t g ↔ g⁻¹ * y ∈ Inv t := Iff.rfl
lemma mem_line_iff_map {x g y : G} :
    y ∈ line C x g ↔ x⁻¹ * y ∈ C.map (MulAut.conj g).toMonoidHom :=
  (mem_map_conj C g _).symm
lemma plane_one (t : G) : plane t 1 = Inv t := by
  ext x
  rw [mem_plane, inv_one, one_mul]
theorem same_conj (hti : HasTrivialIntersections C) {g h x : G} (h1 : x ≠ 1)
    (hg : g⁻¹ * x * g ∈ C) (hh : h⁻¹ * x * h ∈ C) (z : G) :
    g⁻¹ * z * g ∈ C ↔ h⁻¹ * z * h ∈ C := by
  rw [← mem_map_conj, ← mem_map_conj, map_conj_eq_of_mem hti h1 ((mem_map_conj C g x).2 hg)
    ((mem_map_conj C h x).2 hh)]
lemma conj_mem_Inv {t x : G} (g : G) (h : x ∈ Inv t) : g * x * g⁻¹ ∈ Inv t := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨g * k, by group⟩
lemma conj_mem_Inv_iff {t x : G} (g : G) : g⁻¹ * x * g ∈ Inv t ↔ x ∈ Inv t := by
  constructor
  · intro h
    have h2 := conj_mem_Inv g h
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [e] at h2
  · intro h
    have h2 := conj_mem_Inv g⁻¹ h
    rwa [inv_inv] at h2
lemma line_self (C : Subgroup G) (x g : G) : x ∈ line C x g := by
  rw [mem_line]
  have e : g⁻¹ * (x⁻¹ * x) * g = 1 := by group
  rw [e]
  exact C.one_mem
lemma line_eq_of_mem {x g y : G} (h : y ∈ line C x g) : line C x g = line C y g := by
  ext z
  rw [mem_line, mem_line]
  have e : g⁻¹ * (x⁻¹ * z) * g = (g⁻¹ * (x⁻¹ * y) * g) * (g⁻¹ * (y⁻¹ * z) * g) := by group
  rw [e]
  exact C.mul_mem_cancel_left h
namespace Dih
variable {a t : G}
lemma mul_self (D : Dih C a t) {x : G} (h : x ∈ Inv t) : x * x = 1 := by
  obtain ⟨g, rfl⟩ := h
  have e : g * t * g⁻¹ * (g * t * g⁻¹) = g * t ^ 2 * g⁻¹ := by
    rw [pow_two]
    group
  rw [e, D.t_sq]
  group
lemma ne_one (D : Dih C a t) {x : G} (h : x ∈ Inv t) : x ≠ 1 := by
  obtain ⟨g, rfl⟩ := h
  intro h
  exact D.t_ne (conj_eq_one_iff.1 h)
lemma inv_eq (D : Dih C a t) {x : G} (h : x ∈ Inv t) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (D.mul_self h)
lemma a_mul (D : Dih C a t) {y : G} (h : y ∈ C) : a * y = y⁻¹ * a :=
  mul_inv_eq_iff_eq_mul.1 (D.inv y h)
lemma coset_mem (D : Dih C a t) {c : G} (h : c ∈ C) : c * a ∈ Inv t := D.coset c h
lemma a_inv (D : Dih C a t) : a⁻¹ = a := by
  have h := D.a_sq
  rw [pow_two] at h
  exact inv_eq_of_mul_eq_one_left h
theorem mem_coset (D : Dih C a t) {j y : G} (hj : j ∈ Inv t) (hy : y ∈ C) (h1 : y ≠ 1)
    (hjy : j * y ∈ Inv t) : ∃ c ∈ C, j = c * a := by
  have s1 := D.mul_self hj
  have s2 := D.mul_self hjy
  have s3 : j * y * j⁻¹ = y⁻¹ := by
    rw [D.inv_eq hj]
    apply eq_inv_of_mul_eq_one_left
    rw [← s2]
    group
  rcases D.cover j (mem_normalizer_of_inverts D.ti hy h1 s3) with h | h
  · exfalso
    rcases D.t_uniq j h (by rw [pow_two, s1]) with h2 | h2
    · exact D.ne_one hj h2
    · rcases D.t_uniq (j * y) (C.mul_mem h hy) (by rw [pow_two, s2]) with h3 | h3
      · exact D.ne_one hjy h3
      · rw [h2] at h3
        exact h1 (mul_eq_left.1 h3)
  · exact h
theorem coset_mul_mem (D : Dih C a t) {c z : G} (hc : c ∈ C) (hz : z ∈ C) :
    c * a * z ∈ Inv t := by
  rw [mul_assoc, D.a_mul hz, ← mul_assoc]
  exact D.coset_mem (C.mul_mem hc (C.inv_mem hz))
theorem inter_core (D : Dih C a t) {y w : G} (hy : y ∈ C) (h1 : y ≠ 1) :
    (w ∈ Inv t ∧ y⁻¹ * w ∈ Inv t) ↔ a⁻¹ * w ∈ C := by
  constructor
  · rintro ⟨h, h'⟩
    have h2 := conj_mem_Inv w h'
    have e : w * (y⁻¹ * w) * w⁻¹ = w * y⁻¹ := by group
    rw [e] at h2
    obtain ⟨c, hc, rfl⟩ := D.mem_coset h (C.inv_mem hy) (inv_ne_one.2 h1) h2
    have e2 : a⁻¹ * (c * a) = a * c * a⁻¹ := by
      rw [D.a_inv, mul_assoc]
    rw [e2, D.inv c hc]
    exact C.inv_mem hc
  · intro h
    have e : w = (a⁻¹ * w)⁻¹ * a := by
      rw [← D.a_mul h]
      group
    have h2 : y⁻¹ * w = y⁻¹ * (a⁻¹ * w)⁻¹ * a := by
      rw [mul_assoc, ← e]
    rw [h2]
    refine ⟨?_, D.coset_mem (C.mul_mem (C.inv_mem hy) (C.inv_mem h))⟩
    rw [e]
    exact D.coset_mem (C.inv_mem h)
theorem f1 (D : Dih C a t) {l m : Set G} {p q : G} (hl : IsLine C l) (hm : IsLine C m)
    (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ m) (h4 : q ∈ m) : l = m := by
  obtain ⟨x, g, rfl⟩ := hl
  obtain ⟨y, h, rfl⟩ := hm
  rw [line_eq_of_mem h1] at h2 ⊢
  rw [line_eq_of_mem h3] at h4 ⊢
  ext z
  exact same_conj D.ti (fun h => hpq (inv_mul_eq_one.1 h)) h2 h4 (p⁻¹ * z)
theorem f2 (D : Dih C a t) {l A : Set G} {p q : G} (hl : IsLine C l) (hA : IsPlane t A)
    (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ A) (h4 : q ∈ A) : l ⊆ A := by
  obtain ⟨x, k, rfl⟩ := hl
  obtain ⟨g, rfl⟩ := hA
  rw [line_eq_of_mem h1] at h2 ⊢
  intro z hz
  rw [mem_plane, ← conj_mem_Inv_iff k] at h3 h4 ⊢
  rw [mem_line] at h2 hz
  have e : ∀ u : G, k⁻¹ * (g⁻¹ * u) * k = k⁻¹ * (g⁻¹ * p) * k * (k⁻¹ * (p⁻¹ * u) * k) := by
    intro u
    group
  rw [e q] at h4
  obtain ⟨c, hc, h5⟩ := D.mem_coset h3 h2
    (conj_ne_one k (fun h => hpq (inv_mul_eq_one.1 h))) h4
  rw [e z, h5]
  exact D.coset_mul_mem hc hz
theorem inter_eq_line (D : Dih C a t) {g h k : G} (hgh : g ≠ h) (hk : k⁻¹ * (g⁻¹ * h) * k ∈ C) :
    plane t g ∩ plane t h = line C (g * (k * a * k⁻¹)) k := by
  ext z
  have e1 : k⁻¹ * (h⁻¹ * z) * k = (k⁻¹ * (g⁻¹ * h) * k)⁻¹ * (k⁻¹ * (g⁻¹ * z) * k) := by group
  have e2 : k⁻¹ * ((g * (k * a * k⁻¹))⁻¹ * z) * k = a⁻¹ * (k⁻¹ * (g⁻¹ * z) * k) := by group
  rw [Set.mem_inter_iff, mem_plane, mem_plane, ← conj_mem_Inv_iff k, ← conj_mem_Inv_iff k (x := h⁻¹ * z),
    mem_line, e1, e2]
  exact D.inter_core hk (conj_ne_one k (fun h => hgh (inv_mul_eq_one.1 h)))
theorem polar (D : Dih C a t) {g h : G} : h ∈ plane t g ↔ g ∈ plane t h := by
  have key : ∀ x y : G, x⁻¹ * y ∈ Inv t → y⁻¹ * x ∈ Inv t := by
    intro x y h
    have e : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
    rw [e, D.inv_eq h]
    exact h
  exact ⟨key g h, key h g⟩
theorem bright_of_share (D : Dih C a t) {l : Set G} {g h p q : G} (hl : IsLine C l)
    (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ plane t g) (h4 : q ∈ plane t g)
    (h5 : p ∈ plane t h) (h6 : q ∈ plane t h) : ∃ k, k⁻¹ * (g⁻¹ * h) * k ∈ C := by
  obtain ⟨x, k, rfl⟩ := hl
  rw [line_eq_of_mem h1] at h2
  have e := D.inter_eq_line hpq h2
  have hg : g ∈ plane t p ∩ plane t q := ⟨D.polar.1 h3, D.polar.1 h4⟩
  have hh : h ∈ plane t p ∩ plane t q := ⟨D.polar.1 h5, D.polar.1 h6⟩
  rw [e] at hg hh
  rw [line_eq_of_mem hg] at hh
  exact ⟨k, hh⟩
theorem f3 (D : Dih C a t) {l A B : Set G} {p q : G} (hl : IsLine C l) (hA : IsPlane t A)
    (hB : IsPlane t B) (hAB : A ≠ B) (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ A)
    (h4 : q ∈ A) (h5 : p ∈ B) (h6 : q ∈ B) : A ∩ B = l := by
  obtain ⟨g, rfl⟩ := hA
  obtain ⟨h, rfl⟩ := hB
  have hgh : g ≠ h := by
    rintro rfl
    exact hAB rfl
  obtain ⟨k, hk⟩ := D.bright_of_share hl hpq h1 h2 h3 h4 h5 h6
  have e := D.inter_eq_line hgh hk
  rw [e]
  refine D.f1 ⟨_, _, rfl⟩ hl hpq ?_ ?_ h1 h2
  · rw [← e]
    exact ⟨h3, h5⟩
  · rw [← e]
    exact ⟨h4, h6⟩
end Dih
namespace Dih
variable {a t : G}
theorem exists_line_iff (C : Subgroup G) (p q : G) :
    (∃ l, IsLine C l ∧ p ∈ l ∧ q ∈ l) ↔ ∃ g, p⁻¹ * q ∈ C.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨_, ⟨x, g, rfl⟩, h1, h2⟩
    rw [line_eq_of_mem h1] at h2
    exact ⟨g, mem_line_iff_map.1 h2⟩
  · rintro ⟨g, hg⟩
    exact ⟨line C p g, ⟨p, g, rfl⟩, line_self C p g, mem_line_iff_map.2 hg⟩
theorem existsUnique_line (D : Dih C a t) {p q g : G} (hpq : p ≠ q)
    (hg : p⁻¹ * q ∈ C.map (MulAut.conj g).toMonoidHom) :
    ∃! l, IsLine C l ∧ p ∈ l ∧ q ∈ l := by
  refine ⟨line C p g, ⟨⟨p, g, rfl⟩, line_self C p g, mem_line_iff_map.2 hg⟩, ?_⟩
  rintro l ⟨hl, h1, h2⟩
  exact D.f1 hl ⟨p, g, rfl⟩ hpq h1 h2 (line_self C p g) (mem_line_iff_map.2 hg)
theorem f3_of_bright (D : Dih C a t) {g h k : G} (hgh : g ≠ h)
    (hk : g⁻¹ * h ∈ C.map (MulAut.conj k).toMonoidHom) : IsLine C (plane t g ∩ plane t h) :=
  ⟨_, _, D.inter_eq_line hgh ((mem_map_conj C k _).1 hk)⟩
theorem plane_inj (D : Dih C a t) {g h : G} (e : plane t g = plane t h) : g = h := by
  by_contra hgh
  have hu : ∀ j ∈ Inv t, g⁻¹ * h * j ∈ Inv t := by
    intro j hj
    have h2 : h * j ∈ plane t h := by
      rw [mem_plane, inv_mul_cancel_left]
      exact hj
    rw [← e, mem_plane, ← mul_assoc] at h2
    exact h2
  obtain ⟨u, hu0⟩ : ∃ u, u = g⁻¹ * h := ⟨_, rfl⟩
  rw [← hu0] at hu
  have k1 : ∀ j ∈ Inv t, j * u * j⁻¹ = u⁻¹ := by
    intro j hj
    rw [D.inv_eq hj]
    apply eq_inv_of_mul_eq_one_left
    have e1 : j * u * j * u = u⁻¹ * (u * j * (u * j)) * u := by group
    rw [e1, D.mul_self (hu j hj)]
    group
  have ha : a ∈ Inv t := by
    have h1 := D.coset_mem C.one_mem
    rwa [one_mul] at h1
  have k2 : ∀ y ∈ C, y * u * y⁻¹ = u := by
    intro y hy
    have h1 := k1 a ha
    have h2 := k1 (y * a) (D.coset_mem hy)
    have e1 : y * u * y⁻¹ = y * a * (a⁻¹ * u * a) * (y * a)⁻¹ := by group
    have e2 : a⁻¹ * u * a = u⁻¹ := by
      rw [D.a_inv] at h1 ⊢
      exact h1
    have e3 : y * a * u⁻¹ * (y * a)⁻¹ = (y * a * u * (y * a)⁻¹)⁻¹ := by group
    rw [e1, e2, e3, h2, inv_inv]
  obtain ⟨y, hy, hy2⟩ := D.sq_ne
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact hy2 (one_pow 2)
  have hN : u ∈ Subgroup.normalizer (C : Set G) := by
    refine mem_normalizer_of_conj_mem D.ti hy hy1 ?_
    rw [← mul_inv_eq_iff_eq_mul.1 (k2 y hy), mul_inv_cancel_right]
    exact hy
  have hb : ∃ k, k⁻¹ * (g⁻¹ * h) * k ∈ C := by
    rw [← hu0]
    rcases D.cover u hN with h1 | ⟨c, hc, h1⟩
    · refine ⟨1, ?_⟩
      rwa [inv_one, one_mul, mul_one]
    · obtain ⟨k, hk⟩ := D.coset c hc
      refine ⟨k, ?_⟩
      have e1 : k⁻¹ * u * k = t := by
        rw [h1, hk]
        group
      rw [e1]
      exact D.t_mem
  obtain ⟨k, hk⟩ := hb
  have hz : g * (k * t * k⁻¹) ∈ plane t g := by
    rw [mem_plane, inv_mul_cancel_left]
    exact ⟨k, rfl⟩
  have hz2 : g * (k * t * k⁻¹) ∈ plane t g ∩ plane t h := ⟨hz, e ▸ hz⟩
  rw [D.inter_eq_line hgh hk, mem_line] at hz2
  have e1 : k⁻¹ * ((g * (k * a * k⁻¹))⁻¹ * (g * (k * t * k⁻¹))) * k = a⁻¹ * t := by group
  rw [e1, C.mul_mem_cancel_right D.t_mem] at hz2
  exact D.a_not_mem (C.inv_mem_iff.1 hz2)
def geo (D : Dih C a t) : Geo G where
  Line := IsLine C
  Plane := IsPlane t
  f1 := D.f1
  f2 := D.f2
  f3 := D.f3
theorem f4 (D : Dih C a t) {x y z g h : G} {A B : Set G} (hA : IsPlane t A) (hB : IsPlane t B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hy : x⁻¹ * y ∈ C.map (MulAut.conj g).toMonoidHom)
    (hz : x⁻¹ * z ∈ C.map (MulAut.conj h).toMonoidHom)
    (hne : C.map (MulAut.conj g).toMonoidHom ≠ C.map (MulAut.conj h).toMonoidHom)
    (hxA : x ∈ A) (hyA : y ∈ A) (hzA : z ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) (hzB : z ∈ B) :
    A = B := by
  refine Geo.plane_unique (S := D.geo) (l := line C x g) hA hB ⟨x, g, rfl⟩ hxy (line_self C x g)
    (mem_line_iff_map.2 hy) ?_ hxA hyA hzA hxB hyB hzB
  intro h1
  exact hne (map_conj_eq_of_mem D.ti (fun h2 => hxz (inv_mul_eq_one.1 h2))
    (mem_line_iff_map.1 h1) hz)
lemma isPlane_Inv (t : G) : IsPlane t (Inv t) := ⟨1, (plane_one t).symm⟩
theorem col_iff (D : Dih C a t) {x y z : G} :
    D.geo.Col x y z ↔ ∃ g, g⁻¹ * (x⁻¹ * y) * g ∈ C ∧ g⁻¹ * (x⁻¹ * z) * g ∈ C := by
  constructor
  · rintro ⟨_, ⟨w, g, rfl⟩, h1, h2, h3⟩
    rw [line_eq_of_mem h1] at h2 h3
    exact ⟨g, h2, h3⟩
  · rintro ⟨g, h2, h3⟩
    exact ⟨line C x g, ⟨x, g, rfl⟩, line_self C x g, h2, h3⟩
theorem col_conj (D : Dih C a t) {x y z : G} (u : G) (h : D.geo.Col x y z) :
    D.geo.Col (u * x * u⁻¹) (u * y * u⁻¹) (u * z * u⁻¹) := by
  rw [col_iff] at h ⊢
  obtain ⟨g, h1, h2⟩ := h
  have e : ∀ w : G, (u * g)⁻¹ * ((u * x * u⁻¹)⁻¹ * (u * w * u⁻¹)) * (u * g) =
      g⁻¹ * (x⁻¹ * w) * g := by
    intro w
    group
  refine ⟨u * g, ?_, ?_⟩
  · rw [e]
    exact h1
  · rw [e]
    exact h2
theorem par_conj (D : Dih C a t) {p q x y : G} (u : G) (h : D.geo.Par (Inv t) p q x y) :
    D.geo.Par (Inv t) (u * p * u⁻¹) (u * q * u⁻¹) (u * x * u⁻¹) (u * y * u⁻¹) := by
  obtain ⟨e, he, f, hf, h1, h2, h3, h4⟩ := h
  exact ⟨u * e * u⁻¹, conj_mem_Inv u he, u * f * u⁻¹, conj_mem_Inv u hf,
    D.col_conj u h1, D.col_conj u h2, D.col_conj u h3, D.col_conj u h4⟩
theorem dil_conj (D : Dih C a t) {p q r x y : G} (u : G) (h : D.geo.Dil (Inv t) p q r x y) :
    D.geo.Dil (Inv t) (u * p * u⁻¹) (u * q * u⁻¹) (u * r * u⁻¹) (u * x * u⁻¹) (u * y * u⁻¹) := by
  obtain ⟨f, hf, h1, h2, h3⟩ := h
  exact ⟨u * f * u⁻¹, conj_mem_Inv u hf, D.col_conj u h1, D.col_conj u h2, D.col_conj u h3⟩
theorem trace_line (D : Dih C a t) {g k : G} (hg : g ≠ 1)
    (hk : g ∈ C.map (MulAut.conj k).toMonoidHom) : IsLine C (plane t g ∩ Inv t) := by
  rw [← plane_one t]
  refine D.f3_of_bright (k := k) hg ?_
  rw [mul_one]
  exact Subgroup.inv_mem _ hk
theorem lemmaD (D : Dih C a t) {g1 g2 g3 k n p q x x' y y' g : G}
    (hg1 : g1 ≠ 1) (hk : g1 ∈ C.map (MulAut.conj k).toMonoidHom)
    (hp1 : p ∈ plane t g1) (hx1 : x ∈ plane t g1) (hx1' : x' ∈ plane t g1)
    (hq2 : q ∈ plane t g2) (hy2 : y ∈ plane t g2) (hy2' : y' ∈ plane t g2)
    (hx3 : x ∈ plane t g3) (hy3 : y ∈ plane t g3) (hx3' : x' ∈ plane t g3) (hq3 : q ∉ plane t g3)
    (hpH : p ∉ Inv t) (hxH : x ∉ Inv t) (hxH' : x' ∉ Inv t)
    (hpq : p ≠ q) (hxy : x ≠ y) (hqy : q ≠ y) (hqy' : q ≠ y') (hyy : y ≠ y')
    (hn : ¬ D.geo.Col p x x') (hpx : p ≠ x) (hpx' : p ≠ x') (hxx : x ≠ x')
    (hg : g ∈ Inv t) (c3 : D.geo.Col x x' g)
    (hb : y⁻¹ * y' ∈ C.map (MulAut.conj n).toMonoidHom)
    (r : D.geo.Par (Inv t) p q x y) (r' : D.geo.Par (Inv t) p q x' y') :
    D.geo.Par (Inv t) x y x' y' :=
  Geo.lemmaD (S := D.geo) (isPlane_Inv t) ⟨g1, rfl⟩ ⟨g2, rfl⟩ ⟨g3, rfl⟩ (D.trace_line hg1 hk) rfl
    hp1 hx1 hx1' hq2 hy2 hy2' hx3 hy3 hx3' hq3 hpH hxH hxH' hpq hxy hqy hqy' hyy hn hpx hpx' hxx
    hg c3 ((exists_line_iff C y y').2 ⟨n, hb⟩) r r'
theorem lemmaD' (D : Dih C a t) {g1 g2 g3 k n p q r x x' y y' g : G}
    (hg1 : g1 ≠ 1) (hk : g1 ∈ C.map (MulAut.conj k).toMonoidHom)
    (hq1 : q ∈ plane t g1) (hx1 : x ∈ plane t g1) (hx1' : x' ∈ plane t g1)
    (hr2 : r ∈ plane t g2) (hy2 : y ∈ plane t g2) (hy2' : y' ∈ plane t g2)
    (hp3 : p ∈ plane t g3) (hx3 : x ∈ plane t g3) (hx3' : x' ∈ plane t g3) (hr3 : r ∉ plane t g3)
    (hqH : q ∉ Inv t) (hn : ¬ D.geo.Col q x x') (hqx : q ≠ x) (hqx' : q ≠ x') (hxx : x ≠ x')
    (hpx : p ≠ x) (hpx' : p ≠ x') (hry : r ≠ y) (hry' : r ≠ y') (hyy : y ≠ y')
    (hg : g ∈ Inv t) (c3 : D.geo.Col x x' g)
    (hb : y⁻¹ * y' ∈ C.map (MulAut.conj n).toMonoidHom)
    (d : D.geo.Dil (Inv t) p q r x y) (d' : D.geo.Dil (Inv t) p q r x' y') :
    D.geo.Col y y' g ∧ D.geo.Dil (Inv t) p x y x' y' := by
  have h : D.geo.Col y y' g :=
    Geo.lemmaD' (S := D.geo) (isPlane_Inv t) ⟨g1, rfl⟩ ⟨g2, rfl⟩ ⟨g3, rfl⟩ (D.trace_line hg1 hk) rfl
      hq1 hx1 hx1' hr2 hy2 hy2' hp3 hx3 hx3' hr3 hqH hn hqx hqx' hxx hpx hpx' hry hry' hyy
      hg c3 ((exists_line_iff C y y').2 ⟨n, hb⟩) d d'
  exact ⟨h, Geo.Dil.change_base hg c3 d' h⟩
end Dih
namespace Dih
variable {a t : G}
theorem line_subset_plane_iff (D : Dih C a t) {x k g : G} :
    line C x k ⊆ plane t g ↔ x ∈ line C (g * (k * a * k⁻¹)) k := by
  have e2 : k⁻¹ * ((g * (k * a * k⁻¹))⁻¹ * x) * k = a⁻¹ * (k⁻¹ * (g⁻¹ * x) * k) := by group
  rw [mem_line, e2]
  constructor
  · intro h
    obtain ⟨y, hy, hy2⟩ := D.sq_ne
    have hy1 : y ≠ 1 := by
      rintro rfl
      exact hy2 (one_pow 2)
    have h1 : x ∈ plane t g := h (line_self C x k)
    have h3 : x * (k * y * k⁻¹) ∈ plane t g := by
      apply h
      rw [mem_line]
      have e : k⁻¹ * (x⁻¹ * (x * (k * y * k⁻¹))) * k = y := by group
      rw [e]
      exact hy
    rw [mem_plane, ← conj_mem_Inv_iff k] at h1 h3
    have e : k⁻¹ * (g⁻¹ * (x * (k * y * k⁻¹))) * k = k⁻¹ * (g⁻¹ * x) * k * y := by group
    rw [e] at h3
    obtain ⟨c, hc, h4⟩ := D.mem_coset h1 hy hy1 h3
    have e3 : a⁻¹ * (c * a) = a * c * a⁻¹ := by
      rw [D.a_inv, mul_assoc]
    rw [h4, e3, D.inv c hc]
    exact C.inv_mem hc
  · intro h z hz
    rw [mem_line] at hz
    rw [mem_plane, ← conj_mem_Inv_iff k]
    have e : k⁻¹ * (g⁻¹ * z) * k =
        1 * a * (a⁻¹ * (k⁻¹ * (g⁻¹ * x) * k) * (k⁻¹ * (x⁻¹ * z) * k)) := by group
    rw [e]
    exact D.coset_mul_mem C.one_mem (C.mul_mem h hz)
theorem line_subset_plane_iff_eq (D : Dih C a t) {x k g : G} :
    line C x k ⊆ plane t g ↔ line C x k = line C (g * (k * a * k⁻¹)) k := by
  rw [D.line_subset_plane_iff]
  constructor
  · intro h
    exact (line_eq_of_mem h).symm
  · intro h
    rw [← h]
    exact line_self C x k
theorem mem_perp_iff (D : Dih C a t) {x k : G} :
    x ∈ line C (k * a * k⁻¹) k ↔
      x ∈ Inv t ∧ x * (k * t * k⁻¹) = k * t * k⁻¹ * x ∧ x ≠ k * t * k⁻¹ := by
  obtain ⟨w, rfl⟩ : ∃ w, x = k * w * k⁻¹ := ⟨k⁻¹ * x * k, by group⟩
  have e1 : k⁻¹ * ((k * a * k⁻¹)⁻¹ * (k * w * k⁻¹)) * k = a⁻¹ * w := by group
  have e2 : k⁻¹ * (k * w * k⁻¹) * k = w := by group
  have e3 : k * w * k⁻¹ * (k * t * k⁻¹) = k * (w * t) * k⁻¹ := by group
  have e4 : k * t * k⁻¹ * (k * w * k⁻¹) = k * (t * w) * k⁻¹ := by group
  have e5 : k * w * k⁻¹ = k * t * k⁻¹ ↔ w = t := by
    rw [mul_left_inj, mul_right_inj]
  have e6 : k * (w * t) * k⁻¹ = k * (t * w) * k⁻¹ ↔ w * t = t * w := by
    rw [mul_left_inj, mul_right_inj]
  rw [mem_line, e1, ← conj_mem_Inv_iff k, e2, e3, e4, e6, Ne, e5]
  constructor
  · intro h
    have h1 : w = 1 * a * (a⁻¹ * w) := by group
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      exact D.coset_mul_mem C.one_mem h
    · have h2 : t⁻¹ = t := by
        have h3 := D.t_sq
        rw [pow_two] at h3
        exact inv_eq_of_mul_eq_one_left h3
      have h4 : w * t * w⁻¹ = t⁻¹ := by
        have h6 := D.inv _ h
        have h7 : a⁻¹ * w * t * (a⁻¹ * w)⁻¹ = t := by
          have h8 := D.inv _ (C.mul_mem h D.t_mem)
          have h9 := D.inv _ D.t_mem
          have h10 : (a⁻¹ * w * t)⁻¹ = (a⁻¹ * w)⁻¹ * t⁻¹ := by
            rw [← h8, ← h6, ← h9]
            group
          rw [mul_inv_rev] at h10
          have h11 : t * (a⁻¹ * w) = a⁻¹ * w * t := by
            have h12 := congrArg (fun z => z⁻¹) h10
            simpa only [mul_inv_rev, inv_inv] using h12.symm
          rw [← h11, mul_inv_cancel_right]
        have h13 : w * t * w⁻¹ = a * (a⁻¹ * w * t * (a⁻¹ * w)⁻¹) * a⁻¹ := by group
        rw [h13, h7, D.inv t D.t_mem]
      rw [h2] at h4
      exact mul_inv_eq_iff_eq_mul.1 h4
    · rintro rfl
      exact D.a_not_mem (C.inv_mem_iff.1 ((C.mul_mem_cancel_right D.t_mem).1 h))
  · rintro ⟨h1, h2, h3⟩
    have hN : w ∈ Subgroup.normalizer (C : Set G) := by
      refine mem_normalizer_of_conj_mem D.ti D.t_mem D.t_ne ?_
      rw [h2, mul_inv_cancel_right]
      exact D.t_mem
    rcases D.cover w hN with h4 | ⟨c, hc, rfl⟩
    · rcases D.t_uniq w h4 (by rw [pow_two, D.mul_self h1]) with h5 | h5
      · exact absurd h5 (D.ne_one h1)
      · exact absurd h5 h3
    · have e7 : a⁻¹ * (c * a) = a * c * a⁻¹ := by
        rw [D.a_inv, mul_assoc]
      rw [e7, D.inv c hc]
      exact C.inv_mem hc
theorem collinear_Inv_iff (D : Dih C a t) {e f : G} (he : e ∈ Inv t) (hf : f ∈ Inv t)
    (hef : e ≠ f) :
    (∃ k, e⁻¹ * f ∈ C.map (MulAut.conj k).toMonoidHom) ↔
      ∃ i ∈ Inv t, e * i = i * e ∧ e ≠ i ∧ f * i = i * f ∧ f ≠ i := by
  constructor
  · rintro ⟨k, hk⟩
    have h1 : line C e k ⊆ Inv t :=
      D.f2 ⟨e, k, rfl⟩ (isPlane_Inv t) hef (line_self C e k) (mem_line_iff_map.2 hk) he hf
    rw [← plane_one t, D.line_subset_plane_iff_eq, one_mul] at h1
    have h2 : e ∈ line C (k * a * k⁻¹) k := h1 ▸ line_self C e k
    have h3 : f ∈ line C (k * a * k⁻¹) k := h1 ▸ mem_line_iff_map.2 hk
    rw [D.mem_perp_iff] at h2 h3
    exact ⟨k * t * k⁻¹, ⟨k, rfl⟩, h2.2.1, h2.2.2, h3.2.1, h3.2.2⟩
  · rintro ⟨_, ⟨k, rfl⟩, h1, h2, h3, h4⟩
    have h5 : e ∈ line C (k * a * k⁻¹) k := D.mem_perp_iff.2 ⟨he, h1, h2⟩
    have h6 : f ∈ line C (k * a * k⁻¹) k := D.mem_perp_iff.2 ⟨hf, h3, h4⟩
    rw [line_eq_of_mem h5] at h6
    exact ⟨k, mem_line_iff_map.1 h6⟩
end Dih
end H4
namespace H7
open FirstOrder RankLib H5
universe u v w
section Grp
variable {G : Type w} [Group G]
structure Tor (T : Subgroup G) : Prop where
  comm : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x
  div : ∀ y ∈ T, ∃ x ∈ T, x ^ 2 = y
  tors : ∀ x ∈ T, ∃ n : ℕ, x ^ (2 ^ n) = 1
theorem Tor.div_pow {T : Subgroup G} (h : Tor T) (k : ℕ) :
    ∀ y ∈ T, ∃ x ∈ T, x ^ (2 ^ k) = y := by
  induction k with
  | zero => intro y hy; exact ⟨y, hy, by simp⟩
  | succ k ih =>
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ih y hy
    obtain ⟨z, hz, rfl⟩ := h.div x hx
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩
theorem mem_of_odd_pow {K : Subgroup G} {w : G} {b k : ℕ} (hb : Odd b)
    (h1 : w ^ (2 ^ k) = 1) (h2 : w ^ b ∈ K) : w ∈ K := by
  have hc : IsCoprime (b : ℤ) ((2 ^ k : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hb))
  obtain ⟨x, y, hxy⟩ := hc
  have h : (w ^ b) ^ x * (w ^ (2 ^ k)) ^ y = w := by
    rw [← zpow_natCast w b, ← zpow_natCast w (2 ^ k), ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm (b : ℤ), mul_comm ((2 ^ k : ℕ) : ℤ), hxy, zpow_one]
  rw [h1, one_zpow, mul_one] at h
  rw [← h]
  exact K.zpow_mem h2 x
theorem Tor.le_of_relIndex {T K : Subgroup G} (h : Tor T) (hK : K.relIndex T ≠ 0) : T ≤ K := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := h.div_pow (K.relIndex T) t ht
  obtain ⟨n, hn0, hn, hnK⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hK hu
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0.ne'
  obtain ⟨k, hk⟩ := h.tors u hu
  have h1 : u ^ (2 ^ a) ∈ K := by
    refine mem_of_odd_pow (k := k) hb ?_ ?_
    · rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]
    · rw [← pow_mul]; exact hnK.1
  have ha : a ≤ K.relIndex T := by
    have h3 : 2 ^ a ≤ K.relIndex T := le_trans (Nat.le_mul_of_pos_right _ hb.pos) hn
    exact (Nat.lt_two_pow_self.le).trans h3
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ha
  rw [hc, pow_add, pow_mul]
  exact K.pow_mem h1 _
def prodSub (T V : Subgroup G) (h : ∀ t ∈ T, ∀ v ∈ V, t * v = v * t) : Subgroup G where
  carrier := {x | ∃ t ∈ T, ∃ v ∈ V, t * v = x}
  one_mem' := ⟨1, T.one_mem, 1, V.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨t, ht, v, hv, rfl⟩ ⟨t', ht', v', hv', rfl⟩
    refine ⟨t * t', T.mul_mem ht ht', v * v', V.mul_mem hv hv', ?_⟩
    have h1 := h t' ht' v hv
    calc t * t' * (v * v') = t * (t' * v) * v' := by simp only [mul_assoc]
      _ = t * v * (t' * v') := by rw [h1]; simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨t, ht, v, hv, rfl⟩
    refine ⟨t⁻¹, T.inv_mem ht, v⁻¹, V.inv_mem hv, ?_⟩
    rw [h _ (T.inv_mem ht) _ (V.inv_mem hv), mul_inv_rev]
theorem Tor.prod {T V : Subgroup G} (hT : Tor T) (hV : Tor V)
    (h : ∀ t ∈ T, ∀ v ∈ V, t * v = v * t) :
    ∃ W : Subgroup G, Tor W ∧ T ≤ W ∧ V ≤ W := by
  refine ⟨prodSub T V h, ⟨?_, ?_, ?_⟩, fun t ht => ⟨t, ht, 1, V.one_mem, mul_one t⟩,
    fun v hv => ⟨1, T.one_mem, v, hv, one_mul v⟩⟩
  · rintro _ ⟨t, ht, v, hv, rfl⟩ _ ⟨t', ht', v', hv', rfl⟩
    have c1 : Commute t t' := hT.comm t ht t' ht'
    have c2 : Commute v v' := hV.comm v hv v' hv'
    have c3 : Commute t v' := h t ht v' hv'
    have c4 : Commute v t' := (h t' ht' v hv).symm
    exact ((c1.mul_right c3).mul_left (c4.mul_right c2)).eq
  · rintro _ ⟨t, ht, v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hT.div t ht
    obtain ⟨y, hy, rfl⟩ := hV.div v hv
    have c : Commute x y := h x hx y hy
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, c.mul_pow 2⟩
  · rintro _ ⟨t, ht, v, hv, rfl⟩
    obtain ⟨n, hn⟩ := hT.tors t ht
    obtain ⟨m, hm⟩ := hV.tors v hv
    have c : Commute t v := h t ht v hv
    refine ⟨n + m, ?_⟩
    rw [c.mul_pow, pow_add, pow_mul, hn, one_pow, one_mul, mul_comm, pow_mul, hm, one_pow]
theorem Tor.conj {T : Subgroup G} (hT : Tor T) (g : G) :
    Tor (T.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hT.comm x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hT.div x hx
    exact ⟨_, ⟨z, hz, rfl⟩, by rw [← map_pow]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hT.tors x hx
    exact ⟨n, by rw [← map_pow, hn, map_one]⟩
theorem finite_pow_torsion (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {A : Subgroup G} (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (r : ℕ) :
    {z : G | z ∈ A ∧ z ^ (2 ^ r) = 1}.Finite := by
  let U : Subgroup G :=
    { carrier := {z | z ∈ A ∧ z ^ 2 = 1}
      one_mem' := ⟨A.one_mem, one_pow 2⟩
      mul_mem' := by
        rintro x y ⟨hx, hx2⟩ ⟨hy, hy2⟩
        exact ⟨A.mul_mem hx hy, by rw [(show Commute x y from hA x hx y hy).mul_pow, hx2, hy2, one_mul]⟩
      inv_mem' := by
        rintro x ⟨hx, hx2⟩
        exact ⟨A.inv_mem hx, by rw [inv_pow, hx2, inv_one]⟩ }
  have hU : (U : Set G).Finite := by
    have h1 : Finite U := hodd U fun u => Subtype.ext u.2.2
    exact Set.toFinite _
  induction r with
  | zero => exact (Set.finite_singleton (1 : G)).subset fun z hz => by simpa using hz.2
  | succ r ih =>
    have h2 : {z : G | z ∈ A ∧ z ^ (2 ^ (r + 1)) = 1} ⊆
        ⋃ q ∈ {z : G | z ∈ A ∧ z ^ (2 ^ r) = 1}, {z : G | z ∈ A ∧ z ^ 2 = q} := by
      rintro z ⟨hz, hz2⟩
      refine Set.mem_iUnion₂.mpr ⟨z ^ 2, ⟨A.pow_mem hz 2, ?_⟩, hz, rfl⟩
      rw [← pow_mul, ← pow_succ']; exact hz2
    refine (ih.biUnion fun q _ => ?_).subset h2
    rcases Set.eq_empty_or_nonempty {z : G | z ∈ A ∧ z ^ 2 = q} with he | ⟨z0, hz0, hz0q⟩
    · rw [he]; exact Set.finite_empty
    · refine (hU.image fun e => e * z0).subset ?_
      rintro z ⟨hz, hzq⟩
      refine ⟨z * z0⁻¹, ⟨A.mul_mem hz (A.inv_mem hz0), ?_⟩, by simp⟩
      rw [(show Commute z z0⁻¹ from hA z hz _ (A.inv_mem hz0)).mul_pow, inv_pow, hzq, hz0q,
        mul_inv_cancel]
theorem relIndex_normalizer (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {T : Subgroup G} (hT : Tor T) (s : Finset G) (hs : ∀ f ∈ s, f ∈ T)
    (hsC : ∀ g : G, (∀ f ∈ s, f * g = g * f) → g ∈ Subgroup.centralizer (T : Set G)) (r : ℕ)
    (hr : ∀ f ∈ s, f ^ (2 ^ r) = 1) :
    (Subgroup.centralizer (T : Set G)).relIndex
      (Subgroup.normalizer ((Subgroup.centralizer (T : Set G) : Subgroup G) : Set G)) ≠ 0 := by
  set H := Subgroup.centralizer (T : Set G) with hH
  set N := Subgroup.normalizer (H : Set G) with hN
  have hTH : T ≤ H := fun t ht => Subgroup.mem_centralizer_iff.mpr fun x hx => hT.comm x hx t ht
  have hA : ∀ x ∈ H ⊓ Subgroup.centralizer (H : Set G),
      ∀ y ∈ H ⊓ Subgroup.centralizer (H : Set G), x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.mp hy.2 x hx.1
  have hQ := finite_pow_torsion hodd hA r
  have : Finite {z : G | z ∈ H ⊓ Subgroup.centralizer (H : Set G) ∧ z ^ (2 ^ r) = 1} := hQ
  let φ : N → (s → {z : G | z ∈ H ⊓ Subgroup.centralizer (H : Set G) ∧ z ^ (2 ^ r) = 1}) :=
    fun n f => ⟨n.1 * f.1 * n.1⁻¹, by
      have hf := hs f.1 f.2
      have hn := Subgroup.mem_normalizer_iff.mp n.2
      refine ⟨⟨(hn _).mp (hTH hf), Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩, ?_⟩
      · have h1 : n.1⁻¹ * h * n.1 ∈ H := by
          rw [hn]
          have : n.1 * (n.1⁻¹ * h * n.1) * n.1⁻¹ = h := by group
          rw [this]; exact hh
        have h2 := Subgroup.mem_centralizer_iff.mp h1 f.1 hf
        calc h * (n.1 * f.1 * n.1⁻¹) = n.1 * (n.1⁻¹ * h * n.1 * f.1) * n.1⁻¹ := by group
          _ = n.1 * (f.1 * (n.1⁻¹ * h * n.1)) * n.1⁻¹ := by rw [h2]
          _ = n.1 * f.1 * n.1⁻¹ * h := by group
      · rw [conj_pow, hr f.1 f.2]; group⟩
  have hφ : ∀ n n' : N, φ n = φ n' → n⁻¹ * n' ∈ H.subgroupOf N := by
    intro n n' h
    rw [Subgroup.mem_subgroupOf]
    refine hsC _ fun f hf => ?_
    have h1 : n.1 * f * n.1⁻¹ = n'.1 * f * n'.1⁻¹ := congrArg Subtype.val (congrFun h ⟨f, hf⟩)
    change f * (n.1⁻¹ * n'.1) = n.1⁻¹ * n'.1 * f
    calc f * (n.1⁻¹ * n'.1) = n.1⁻¹ * (n.1 * f * n.1⁻¹) * n'.1 := by group
      _ = n.1⁻¹ * n'.1 * f := by rw [h1]; group
  have hfin : Finite (N ⧸ H.subgroupOf N) :=
    Finite.of_injective (fun q : N ⧸ H.subgroupOf N => φ q.out) fun q q' h => by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      exact QuotientGroup.eq.mpr (hφ _ _ h)
  exact Subgroup.index_ne_zero_of_finite
theorem mem_cent_one {x g : G} : g ∈ Subgroup.centralizer ({x} : Set G) ↔ x * g = g * x := by
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h => h x rfl, fun h y hy => by rw [Set.mem_singleton_iff.mp hy]; exact h⟩
theorem cent_pow_le (y : G) (n : ℕ) :
    Subgroup.centralizer ({y} : Set G) ≤ Subgroup.centralizer ({y ^ n} : Set G) := fun g hg =>
  mem_cent_one.mpr ((show Commute y g from mem_cent_one.mp hg).pow_left n).eq
theorem window {y s f : G} {j N : ℕ} (hys : y * s = s * y) (hsN : s ^ (2 ^ N) = 1)
    (hsf : s ^ (2 ^ j) = f)
    (h1 : (Subgroup.centralizer ({y ^ (2 ^ j)} : Set G)).relIndex
      (Subgroup.centralizer ({y ^ (2 ^ N)} : Set G)) ≠ 0)
    (h2 : (Subgroup.centralizer ({(y * s) ^ (2 ^ j)} : Set G)).relIndex
      (Subgroup.centralizer ({(y * s) ^ (2 ^ N)} : Set G)) ≠ 0) :
    (Subgroup.centralizer ({f} : Set G)).relIndex (Subgroup.centralizer ({y} : Set G)) ≠ 0 := by
  have c : Commute y s := hys
  rw [c.mul_pow, c.mul_pow, hsN, mul_one, hsf] at h2
  have h3 := Subgroup.relIndex_inf_ne_zero h1 h2
  have h4 : Subgroup.centralizer ({y ^ (2 ^ j)} : Set G) ⊓
      Subgroup.centralizer ({y ^ (2 ^ j) * f} : Set G) ≤ Subgroup.centralizer ({f} : Set G) := by
    rintro g ⟨hg1, hg2⟩
    have e1 : Commute (y ^ (2 ^ j)) g := mem_cent_one.mp hg1
    have e2 : Commute (y ^ (2 ^ j) * f) g := mem_cent_one.mp hg2
    have e3 := e1.inv_left.mul_left e2
    rw [inv_mul_cancel_left] at e3
    exact mem_cent_one.mpr e3.eq
  have h5 : (Subgroup.centralizer ({f} : Set G)).relIndex
      (Subgroup.centralizer ({y ^ (2 ^ N)} : Set G)) ≠ 0 := fun h0 =>
    h3 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left _ h4))
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (cent_pow_le y _)) h5
theorem relIndex_finset {K : Subgroup G} (s : Finset G)
    (h : ∀ f ∈ s, (Subgroup.centralizer ({f} : Set G)).relIndex K ≠ 0) {H : Subgroup G}
    (hs : ∀ g : G, (∀ f ∈ s, f * g = g * f) → g ∈ H) : H.relIndex K ≠ 0 := by
  have h1 := Subgroup.relIndex_iInf_ne_zero (L := K)
    (f := fun f : s => Subgroup.centralizer ({f.1} : Set G)) fun f => h f.1 f.2
  have h2 : (⨅ f : s, Subgroup.centralizer ({f.1} : Set G)) ≤ H := fun g hg =>
    hs g fun f hf => mem_cent_one.mp (Subgroup.mem_iInf.mp hg ⟨f, hf⟩)
  exact fun h0 => h1 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left _ h2))
end Grp
section Rank
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem def_comm (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type*} (i j : α) :
    (Set.univ : Set G).Definable L {x : α → G | x i * x j = x j * x i} :=
  def_congr (def_exists ((def_mul hmul (Sum.inl i) (Sum.inl j) (Sum.inr 0)).inter
    (def_mul hmul (Sum.inl j) (Sum.inl i) (Sum.inr 0)))) fun x =>
    ⟨fun h => ⟨x i * x j, rfl, Eq.symm h⟩, fun ⟨_, h1, h2⟩ => Eq.trans h1 (Eq.symm h2)⟩
theorem def_commPow (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (n : ℕ) :
    IsDefinable L {x : Fin 2 → G | x 0 ^ n * x 1 = x 1 * x 0 ^ n} :=
  def_congr (def_exists ((def_pow hmul n (Sum.inl 0) (Sum.inr 0)).inter
    (def_comm hmul (Sum.inr 0) (Sum.inl 1)))) fun x =>
    ⟨fun h => ⟨x 0 ^ n, rfl, h⟩, by
      rintro ⟨w, h1, h2⟩
      have h1 : x 0 ^ n = w := h1
      subst h1
      exact h2⟩
variable (R : MorleyRanking (G := G) L)
theorem def_rankCent (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (n k : ℕ) :
    IsDefinable L (S1 {y : G | R.rank (S1 (Subgroup.centralizer ({y ^ n} : Set G) : Set G)) =
      (k : WithBot ℕ)}) := by
  have hA := def_commPow hmul n
  refine def_congr (def_fiber_rank R (def_proj 0) hA k) fun b => ?_
  have e : R.rank {x | x ∈ {x : Fin 2 → G | x 0 ^ n * x 1 = x 1 * x 0 ^ n} ∧
      (fun _ : Fin 1 => x 0) = b} =
      R.rank (S1 (Subgroup.centralizer ({b 0 ^ n} : Set G) : Set G)) := by
    rw [← rank_image_of_injOn R (def_proj 1) (def_fiber (def_proj 0) hA b) ?_]
    · congr 1
      ext y
      constructor
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        have h0 : z 0 = b 0 := congrFun h2 0
        exact mem_cent_one.mpr (by rw [← h0]; exact h1)
      · intro hy
        refine ⟨![b 0, y 0], ⟨mem_cent_one.mp hy, ?_⟩, ?_⟩
        · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
        · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
    · rintro z ⟨_, h1⟩ z' ⟨_, h2⟩ h
      have h0 : z 0 = z' 0 := (congrFun h1 0).trans (congrFun h2 0).symm
      have h3 : z 1 = z' 1 := congrFun h 0
      funext i
      fin_cases i
      · exact h0
      · exact h3
  constructor
  · intro hb
    refine ⟨⟨![b 0, 1], ?_, ?_⟩, e.trans hb⟩
    · change b 0 ^ n * 1 = 1 * b 0 ^ n
      rw [mul_one, one_mul]
    · exact funext fun j => by rw [Subsingleton.elim j 0]; rfl
  · rintro ⟨_, hb⟩
    exact e.symm.trans hb
theorem inter_full (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {K : Subgroup G}
    (hK : IsDefinableSubgroup L K) (hconn : IsDefinablyConnected L K) {X Y : Set G}
    (hX : IsDefinable L (S1 X)) (hY : IsDefinable L (S1 Y)) (hXK : X ⊆ K) (hYK : Y ⊆ K)
    (hrX : R.rank (S1 X) = R.rank (S1 (K : Set G)))
    (hrY : R.rank (S1 Y) = R.rank (S1 (K : Set G))) :
    R.rank (S1 (X ∩ Y)) = R.rank (S1 (K : Set G)) := by
  by_contra hne
  have h1 : IsDefinable L (S1 (X ∩ Y)) := Set.Definable.inter hX hY
  have h2 : IsDefinable L (S1 (X \ Y)) := Set.Definable.sdiff hX hY
  have h3 : S1 (X ∩ Y) ∪ S1 (X \ Y) = S1 X := by
    ext x
    by_cases h : x 0 ∈ Y <;> simp [S1, h]
  have h4 := rank_union R h1 h2
  rw [h3, hrX] at h4
  have h5 : R.rank (S1 (X \ Y)) = R.rank (S1 (K : Set G)) := by
    rcases max_choice (R.rank (S1 (X ∩ Y))) (R.rank (S1 (X \ Y))) with h | h
    · exact absurd (h.symm.trans h4.symm) hne
    · exact h.symm.trans h4.symm
  obtain ⟨x, hx1, hx2⟩ := inter_nonempty_of_connected R hmul hK hconn h2 hY
    (Set.sdiff_subset.trans hXK) hYK h5 hrY
  exact hx1.2 hx2
theorem inter_finset (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {K : Subgroup G}
    (hK : IsDefinableSubgroup L K) (hconn : IsDefinablyConnected L K) (Y : G → Set G)
    (s : Finset G) (h : ∀ f ∈ s, IsDefinable L (S1 (Y f)) ∧ Y f ⊆ K ∧
      R.rank (S1 (Y f)) = R.rank (S1 (K : Set G))) :
    ∃ Z ⊆ (K : Set G), IsDefinable L (S1 Z) ∧ R.rank (S1 Z) = R.rank (S1 (K : Set G)) ∧
      ∀ z ∈ Z, ∀ f ∈ s, z ∈ Y f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, subset_rfl, hK, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨Z, hZK, hZd, hZr, hZ⟩ := ih fun f hf => h f (Finset.mem_insert_of_mem hf)
    obtain ⟨h1, h2, h3⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨Y a ∩ Z, Set.inter_subset_right.trans hZK, Set.Definable.inter h1 hZd,
      inter_full R hmul hK hconn h1 hZd h2 hZK h3 hZr, fun z hz f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hz.1
    · exact hZ z hz.2 f hf
theorem relIndex_of_rank (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {H K : Subgroup G}
    (hH : IsDefinableSubgroup L H) (hK : IsDefinableSubgroup L K) (hle : H ≤ K)
    (h : R.rank (S1 (K : Set G)) ≤ R.rank (S1 (H : Set G))) : H.relIndex K ≠ 0 :=
  (finiteIndex_of_rank_le R hmul hH hK hle h).index_ne_zero
theorem exists_good (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {T K : Subgroup G}
    (hT : Tor T) (hK : IsDefinableSubgroup L K) (hconn : IsDefinablyConnected L K) (hTK : T ≤ K)
    (hKT : ∀ y ∈ K, ∀ t ∈ T, y * t = t * y) (s : Finset G) (hs : ∀ f ∈ s, f ∈ T) (r : ℕ)
    (hr : ∀ f ∈ s, f ^ (2 ^ r) = 1) :
    ∃ Y ⊆ (K : Set G), IsDefinable L (S1 Y) ∧ R.rank (S1 Y) = R.rank (S1 (K : Set G)) ∧
      ∀ y ∈ Y, ∀ f ∈ s, (Subgroup.centralizer ({f} : Set G)).relIndex
        (Subgroup.centralizer ({y} : Set G)) ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_rank_eq R (def_univ1 (G := G) (L := L)) ⟨fun _ => 1, trivial⟩
  have hrk : ∀ y : G, ∃ k ≤ d,
      R.rank (S1 (Subgroup.centralizer ({y} : Set G) : Set G)) = (k : WithBot ℕ) := by
    intro y
    obtain ⟨k, hk⟩ := exists_rank_subgroup R (def_centralizer_singleton hmul y)
    refine ⟨k, ?_, hk⟩
    have h1 := rank_mono R (def_centralizer_singleton hmul y) (def_univ1 (G := G) (L := L))
      (fun x _ => trivial)
    have h2 : (k : WithBot ℕ) ≤ (d : WithBot ℕ) := by rw [← hk, ← hd]; exact h1
    exact WithBot.coe_le_coe.mp h2
  let V : ℕ × ℕ → Set G := fun p => {y | y ∈ K ∧
    R.rank (S1 (Subgroup.centralizer ({y ^ (2 ^ (r * p.1))} : Set G) : Set G)) =
      (p.2 : WithBot ℕ) ∧
    R.rank (S1 (Subgroup.centralizer ({y ^ (2 ^ (r * (p.1 + 1)))} : Set G) : Set G)) =
      (p.2 : WithBot ℕ)}
  have hVd : ∀ p, IsDefinable L (S1 (V p)) := fun p =>
    Set.Definable.inter hK (Set.Definable.inter (def_rankCent R hmul _ _) (def_rankCent R hmul _ _))
  have hVK : ∀ p, V p ⊆ K := fun p y hy => hy.1
  have hcov : S1 (K : Set G) ⊆
      ⋃ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1), S1 (V p) := by
    intro x hx
    choose φ hφd hφ using fun i : ℕ => hrk ((x 0) ^ (2 ^ (r * i)))
    have hmono : ∀ i, φ i ≤ φ (i + 1) := by
      intro i
      have h1 := rank_mono R (def_centralizer_singleton hmul ((x 0) ^ (2 ^ (r * i))))
        (def_centralizer_singleton hmul ((x 0) ^ (2 ^ (r * (i + 1))))) (by
          intro g hg
          have h2 := cent_pow_le ((x 0) ^ (2 ^ (r * i))) (2 ^ r) hg
          rw [← pow_mul, ← pow_add, ← Nat.mul_succ] at h2
          exact h2)
      have h2 : (φ i : WithBot ℕ) ≤ (φ (i + 1) : WithBot ℕ) := by
        rw [← hφ i, ← hφ (i + 1)]; exact h1
      exact WithBot.coe_le_coe.mp h2
    have hex : ∃ i ≤ d, φ i = φ (i + 1) := by
      by_contra hno
      push Not at hno
      have h1 : ∀ i ≤ d + 1, i ≤ φ i := by
        intro i
        induction i with
        | zero => intro _; exact Nat.zero_le _
        | succ i ih =>
          intro hi
          have h2 := ih (by omega)
          have h3 := hno i (by omega)
          have h4 := hmono i
          omega
      have h5 := h1 (d + 1) le_rfl
      have h6 := hφd (d + 1)
      omega
    obtain ⟨i, hi, he⟩ := hex
    refine Set.mem_iUnion₂.mpr ⟨(i, φ i), ?_, hx, hφ i, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hφd i))⟩
    · change R.rank _ = ((φ i : ℕ) : WithBot ℕ)
      rw [he]; exact hφ (i + 1)
  obtain ⟨k0, hk0⟩ := exists_rank_subgroup R hK
  have hUd : IsDefinable L (⋃ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1), S1 (V p)) :=
    Set.definable_biUnion_finset hVd _
  obtain ⟨p, _, hp⟩ := exists_le_rank_of_biUnion R _ (fun p => S1 (V p)) hVd k0
    (hk0.symm.le.trans (rank_mono R hK hUd hcov))
  have hVr : R.rank (S1 (V p)) = R.rank (S1 (K : Set G)) :=
    le_antisymm (rank_mono R (hVd p) hK (fun x hx => hx.1)) (hk0.le.trans hp)
  have hσ : ∀ f : G, ∃ t : G, f ∈ s → t ∈ T ∧ t ^ (2 ^ (r * p.1)) = f := by
    intro f
    by_cases hf : f ∈ s
    · obtain ⟨t, ht, h1⟩ := hT.div_pow (r * p.1) f (hs f hf)
      exact ⟨t, fun _ => ⟨ht, h1⟩⟩
    · exact ⟨1, fun h => absurd h hf⟩
  choose σ hσ using hσ
  obtain ⟨Z, hZK, hZd, hZr, hZ⟩ := inter_finset R hmul hK hconn
    (fun f => V p ∩ (fun x => x * (σ f)⁻¹) '' V p) s (by
      intro f hf
      have h1 := def_rcoset hmul (σ f)⁻¹ (hVd p)
      have h2 := rank_rcoset R hmul (σ f)⁻¹ (hVd p)
      refine ⟨Set.Definable.inter (hVd p) h1, Set.inter_subset_left.trans (hVK p),
        inter_full R hmul hK hconn (hVd p) h1 (hVK p) ?_ hVr (h2.trans hVr)⟩
      rintro _ ⟨x, hx, rfl⟩
      exact K.mul_mem (hVK p hx) (K.inv_mem (hTK (hσ f hf).1)))
  refine ⟨Z, hZK, hZd, hZr, fun y hy f hf => ?_⟩
  obtain ⟨hy1, x, hx, hxy⟩ := hZ y hy f hf
  have hx' : y * σ f = x := by rw [← hxy]; simp
  have key : ∀ z ∈ V p, (Subgroup.centralizer ({z ^ (2 ^ (r * p.1))} : Set G)).relIndex
      (Subgroup.centralizer ({z ^ (2 ^ (r * (p.1 + 1)))} : Set G)) ≠ 0 := by
    intro z hz
    refine relIndex_of_rank R hmul (def_centralizer_singleton hmul _)
      (def_centralizer_singleton hmul _) ?_ (hz.2.2.trans hz.2.1.symm).le
    have h2 := cent_pow_le (z ^ (2 ^ (r * p.1))) (2 ^ r)
    rw [← pow_mul, ← pow_add, ← Nat.mul_succ] at h2
    exact h2
  refine window (s := σ f) (j := r * p.1) (N := r * (p.1 + 1)) (hKT y hy1.1 _ (hσ f hf).1) ?_
    (hσ f hf).2 (key y hy1) (by rw [hx']; exact key x hx)
  rw [Nat.mul_succ, pow_add, pow_mul, (hσ f hf).2, hr f hf]
theorem torus_meets (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    {T0 : Subgroup G} (hT0 : Tor T0) :
    ∃ g : G, ∃ x ∈ C, x ≠ 1 ∧ ∀ t ∈ T0, g * x * g⁻¹ * t = t * (g * x * g⁻¹) := by
  classical
  have wf := wellFoundedLT_definable R hmul
  obtain ⟨⟨H, hHd⟩, ⟨T, hT, hTH, hHle⟩, hmin⟩ := wf.wf.has_min
    {K : {H : Subgroup G // IsDefinableSubgroup L H} | ∃ T : Subgroup G, Tor T ∧
      Subgroup.centralizer (T : Set G) = K.1 ∧ K.1 ≤ Subgroup.centralizer (T0 : Set G)}
    ⟨⟨Subgroup.centralizer (T0 : Set G), def_centralizer R hmul _⟩, T0, hT0, rfl, le_rfl⟩
  have hTH : Subgroup.centralizer (T : Set G) = H := hTH
  have hHle : H ≤ Subgroup.centralizer (T0 : Set G) := hHle
  subst hTH
  set H := Subgroup.centralizer (T : Set G) with hHdef
  obtain ⟨s0, hs0⟩ := exists_finset_iInf R hmul
    (fun t : T => Subgroup.centralizer ({t.1} : Set G)) fun t => def_centralizer_singleton hmul _
  let s : Finset G := s0.image Subtype.val
  have hs : ∀ f ∈ s, f ∈ T := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
    exact t.2
  have hsC : ∀ g : G, (∀ f ∈ s, f * g = g * f) → g ∈ H := by
    intro g hg
    have h1 : g ∈ s0.inf fun t : T => Subgroup.centralizer ({t.1} : Set G) :=
      (Finset.le_inf (a := Subgroup.zpowers g) fun t ht =>
        (Subgroup.zpowers_le.mpr (mem_cent_one.mpr (hg t.1 (Finset.mem_image_of_mem _ ht)))))
        (Subgroup.mem_zpowers g)
    rw [← hs0] at h1
    exact Subgroup.mem_centralizer_iff.mpr fun t ht =>
      mem_cent_one.mp (Subgroup.mem_iInf.mp h1 ⟨t, ht⟩)
  have hn : ∀ f : G, ∃ n : ℕ, f ∈ s → f ^ (2 ^ n) = 1 := by
    intro f
    by_cases hf : f ∈ s
    · obtain ⟨n, h1⟩ := hT.tors f (hs f hf)
      exact ⟨n, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose n hn using hn
  have hr : ∀ f ∈ s, f ^ (2 ^ (s.sup n)) = 1 := by
    intro f hf
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hf)
    rw [hc, pow_add, pow_mul, hn f hf, one_pow]
  have hNr := relIndex_normalizer hodd hT s hs hsC _ hr
  obtain ⟨K, hKH, hKd, hKi, hKc⟩ := exists_connected_component R hmul hHd
  have hTH : T ≤ H := fun t ht => Subgroup.mem_centralizer_iff.mpr fun x hx => hT.comm x hx t ht
  have hTK : T ≤ K := hT.le_of_relIndex (mt (Subgroup.relIndex_eq_zero_of_le_right hTH) hKi)
  obtain ⟨Y, hYK, hYd, hYr, hY⟩ := exists_good R hmul hT hKd hKc hTK
    (fun y hy t ht => (Subgroup.mem_centralizer_iff.mp (hKH hy) t ht).symm) s hs _ hr
  have hkey : ∀ y ∈ Y, ∀ V : Subgroup G, Tor V → (∀ v ∈ V, y * v = v * y) → V ≤ H := by
    intro y hy V hV hVy
    exact hV.le_of_relIndex (mt (Subgroup.relIndex_eq_zero_of_le_right
      (fun v hv => mem_cent_one.mpr (hVy v hv))) (relIndex_finset s (hY y hy) hsC))
  have hconj : ∀ g : G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y → ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
    intro g y hy hgy h hh
    have hV := hT.conj g
    have h1 : T.map (MulAut.conj g).toMonoidHom ≤ H := by
      refine hkey _ hgy _ hV ?_
      rintro _ ⟨t, ht, rfl⟩
      have h2 : t * y = y * t := Subgroup.mem_centralizer_iff.mp (hKH (hYK hy)) t ht
      change g * y * g⁻¹ * (g * t * g⁻¹) = g * t * g⁻¹ * (g * y * g⁻¹)
      calc g * y * g⁻¹ * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
        _ = g * t * g⁻¹ * (g * y * g⁻¹) := by rw [← h2]; group
    obtain ⟨W, hW, hTW, hVW⟩ := hT.prod hV fun t ht v hv =>
      Subgroup.mem_centralizer_iff.mp (h1 hv) t ht
    have h3 : Subgroup.centralizer (W : Set G) ≤ H := Subgroup.centralizer_le hTW
    have h4 := hmin ⟨Subgroup.centralizer (W : Set G), def_centralizer R hmul _⟩
      ⟨W, hW, rfl, h3.trans hHle⟩
    have h5 : H ≤ Subgroup.centralizer (W : Set G) := by
      by_contra h6
      exact h4 (lt_of_le_not_ge h3 h6)
    refine Subgroup.mem_centralizer_iff.mpr fun t ht => ?_
    have h7 : g * t * g⁻¹ * h = h * (g * t * g⁻¹) :=
      Subgroup.mem_centralizer_iff.mp (h5 hh) _ (hVW ⟨t, ht, rfl⟩)
    calc t * (g⁻¹ * h * g) = g⁻¹ * (g * t * g⁻¹ * h) * g := by group
      _ = g⁻¹ * h * g * t := by rw [h7]; group
  have hfus : ∀ g : G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y →
      g ∈ Subgroup.normalizer (H : Set G) := by
    intro g y hy hgy
    refine Subgroup.mem_normalizer_iff''.mpr fun h => ⟨hconj g y hy hgy h, fun hh => ?_⟩
    have h1 := hconj g⁻¹ _ hgy (by
      have : g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y := by group
      rw [this]; exact hy) _ hh
    have h2 : g⁻¹⁻¹ * (g⁻¹ * h * g) * g⁻¹ = h := by group
    rwa [h2] at h1
  have hNd := def_normalizer hmul hHd
  have e1 : R.rank (S1 (K : Set G)) = R.rank (S1 (H : Set G)) := by
    have : (K.subgroupOf H).FiniteIndex := ⟨hKi⟩
    exact rank_eq_of_finiteIndex R hmul hKd hHd hKH
  have e2 : R.rank (S1 (H : Set G)) =
      R.rank (S1 ((Subgroup.normalizer (H : Set G) : Subgroup G) : Set G)) := by
    have : (H.subgroupOf (Subgroup.normalizer (H : Set G))).FiniteIndex := ⟨hNr⟩
    exact rank_eq_of_finiteIndex R hmul hHd hNd Subgroup.le_normalizer
  have hfull := rank_conjUnion R hmul hYd hNd ((hYr.trans (e1.trans e2)).symm.le) hfus
  obtain ⟨z, ⟨g, y, hy, h1⟩, ⟨k, c, hc, h2⟩⟩ := inter_nonempty_univ R hmul hG
    (def_conjUnion hmul hYd) (def_conjUnion hmul (def_sdiff_one hC)) hfull
    (rank_conjUnion_C R hmul hC hinf hti hfin)
  refine ⟨g⁻¹ * k, c, hc.1, hc.2, fun t ht => ?_⟩
  have h3 : g⁻¹ * k * c * (g⁻¹ * k)⁻¹ = y := by
    have h4 : g * y * g⁻¹ = k * c * k⁻¹ := h1.trans h2.symm
    calc g⁻¹ * k * c * (g⁻¹ * k)⁻¹ = g⁻¹ * (k * c * k⁻¹) * g := by group
      _ = y := by rw [← h4]; group
  rw [h3]
  exact (Subgroup.mem_centralizer_iff.mp (hHle (hKH (hYK hy))) t ht).symm
end Rank
section Tors
variable {G : Type w} [Group G]
theorem last_pow {Z : Subgroup G} {u : G} (hu : u ∉ Z) (h : ∃ n : ℕ, u ^ (2 ^ n) ∈ Z) :
    ∃ m : ℕ, u ^ (2 ^ m) ∉ Z ∧ (u ^ (2 ^ m)) ^ 2 ∈ Z := by
  classical
  have h0 : Nat.find h ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec h
    rw [h0, pow_zero, pow_one] at h1
    exact hu h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, Nat.find_min h (by omega), ?_⟩
  have h1 := Nat.find_spec h
  rw [hm, Nat.pow_succ, pow_mul] at h1
  exact h1
end Tors
section Final
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem exists_involution_of_tor (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    {T : Subgroup G} (hT : Tor T) (hT1 : ∃ x ∈ T, x ≠ 1) : ∃ i ∈ C, i ≠ 1 ∧ i ^ 2 = 1 := by
  have hinf := infinite_of_proper R hmul hG hproper hC hconn hfin
  obtain ⟨g, x, hx, hx1, hxT⟩ := torus_meets R hmul hG hodd hC hinf hti hfin hT
  have hT' := hT.conj g⁻¹
  have h1 : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ Subgroup.normalizer (C : Set G) := by
    refine le_trans ?_ (H3.centralizer_le_normalizer hti hx hx1)
    rintro _ ⟨t, ht, rfl⟩
    refine mem_cent_one.mpr ?_
    change x * (g⁻¹ * t * g⁻¹⁻¹) = g⁻¹ * t * g⁻¹⁻¹ * x
    have h2 := hxT t ht
    calc x * (g⁻¹ * t * g⁻¹⁻¹) = g⁻¹ * (g * x * g⁻¹ * t) * g := by group
      _ = g⁻¹ * t * g⁻¹⁻¹ * x := by rw [h2]; group
  have h3 : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ C :=
    hT'.le_of_relIndex (mt (Subgroup.relIndex_eq_zero_of_le_right h1) hfin.relIndex_ne_zero)
  obtain ⟨e, he, he1⟩ := hT1
  have h4 : g⁻¹ * e * g⁻¹⁻¹ ∈ C := h3 ⟨e, he, rfl⟩
  have h5 : g⁻¹ * e * g⁻¹⁻¹ ∉ (⊥ : Subgroup G) := fun h =>
    he1 (conj_eq_one_iff.mp (Subgroup.mem_bot.mp h))
  obtain ⟨n, hn⟩ := hT.tors e he
  obtain ⟨m, hm1, hm2⟩ := last_pow h5 ⟨n, by rw [conj_pow, hn]; simp⟩
  exact ⟨_, C.pow_mem h4 _, fun h => hm1 (Subgroup.mem_bot.mpr h), Subgroup.mem_bot.mp hm2⟩
end Final
section Decomp
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
def powSub (A : Subgroup G) (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (k : ℕ) : Subgroup G where
  carrier := (fun x => x ^ (2 ^ k)) '' (A : Set G)
  one_mem' := ⟨1, A.one_mem, one_pow _⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, A.mul_mem hx hy, (show Commute x y from hA x hx y hy).mul_pow _⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, A.inv_mem hx, inv_pow _ _⟩
theorem def_powSub (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {A : Subgroup G}
    (hAd : IsDefinableSubgroup L A) (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (k : ℕ) :
    IsDefinableSubgroup L (powSub A hA k) :=
  def_image1 (f := fun x : G => x ^ (2 ^ k)) (def_pow hmul (2 ^ k) (0 : Fin 2) 1)
    (S := (A : Set G)) hAd
theorem decomp (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {A : Subgroup G}
    (hAd : IsDefinableSubgroup L A) (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hdeg : ∀ T ≤ A, Tor T → ∀ x ∈ T, x = 1) :
    ∃ k : ℕ, ∃ B ≤ A, IsDefinableSubgroup L B ∧ (∀ b ∈ B, ∃ c ∈ B, c ^ 2 = b) ∧
      (∀ b ∈ B, ∀ n : ℕ, b ^ (2 ^ n) = 1 → b = 1) ∧
      (∀ y ∈ A, ∃ v ∈ A, ∃ b ∈ B, v ^ (2 ^ k) = 1 ∧ v * b = y) ∧
      ∀ v ∈ A, ∀ v' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ n m : ℕ, v ^ (2 ^ n) = 1 → v' ^ (2 ^ m) = 1 →
        v * b = v' * b' → v = v' ∧ b = b' := by
  have wf := wellFoundedLT_definable R hmul
  obtain ⟨⟨B, hBd⟩, ⟨k, hk⟩, hmin⟩ := wf.wf.has_min
    {K : {H : Subgroup G // IsDefinableSubgroup L H} | ∃ k : ℕ, K.1 = powSub A hA k}
    ⟨⟨_, def_powSub hmul hAd hA 0⟩, 0, rfl⟩
  have hk : B = powSub A hA k := hk
  subst hk
  have hBA : powSub A hA k ≤ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact A.pow_mem hx _
  have hstab : ∀ j, powSub A hA k ≤ powSub A hA (k + j) := by
    intro j
    have h1 : powSub A hA (k + j) ≤ powSub A hA k := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x ^ (2 ^ j), A.pow_mem hx _, by
        change (x ^ (2 ^ j)) ^ (2 ^ k) = x ^ (2 ^ (k + j))
        rw [← pow_mul, ← pow_add, add_comm]⟩
    by_contra h2
    exact hmin ⟨_, def_powSub hmul hAd hA (k + j)⟩ ⟨k + j, rfl⟩ (lt_of_le_not_ge h1 h2)
  have hroot : ∀ j, ∀ b ∈ powSub A hA k, ∃ c ∈ powSub A hA k, c ^ (2 ^ j) = b := by
    intro j b hb
    obtain ⟨x, hx, rfl⟩ := hstab j hb
    exact ⟨x ^ (2 ^ k), ⟨x, hx, rfl⟩, by
      change (x ^ (2 ^ k)) ^ (2 ^ j) = x ^ (2 ^ (k + j))
      rw [← pow_mul, ← pow_add]⟩
  have hdiv : ∀ b ∈ powSub A hA k, ∃ c ∈ powSub A hA k, c ^ 2 = b := by
    intro b hb
    obtain ⟨c, hc, h1⟩ := hroot 1 b hb
    exact ⟨c, hc, by rwa [pow_one] at h1⟩
  have htf : ∀ b ∈ powSub A hA k, ∀ n : ℕ, b ^ (2 ^ n) = 1 → b = 1 := by
    let T : Subgroup G :=
      { carrier := {b | b ∈ powSub A hA k ∧ ∃ n : ℕ, b ^ (2 ^ n) = 1}
        one_mem' := ⟨Subgroup.one_mem _, 0, one_pow _⟩
        mul_mem' := by
          rintro x y ⟨hx, n, hn⟩ ⟨hy, m, hm⟩
          refine ⟨Subgroup.mul_mem _ hx hy, n + m, ?_⟩
          rw [(show Commute x y from hA x (hBA hx) y (hBA hy)).mul_pow, pow_add, pow_mul, hn,
            one_pow, one_mul, mul_comm, pow_mul, hm, one_pow]
        inv_mem' := by
          rintro x ⟨hx, n, hn⟩
          exact ⟨Subgroup.inv_mem _ hx, n, by rw [inv_pow, hn, inv_one]⟩ }
    have hT : Tor T := by
      refine ⟨fun x hx y hy => hA x (hBA hx.1) y (hBA hy.1), ?_, fun x hx => hx.2⟩
      rintro y ⟨hy, n, hn⟩
      obtain ⟨c, hc, rfl⟩ := hdiv y hy
      exact ⟨c, ⟨hc, n + 1, by rw [pow_succ', pow_mul]; exact hn⟩, rfl⟩
    exact fun b hb n hn => hdeg T (fun x hx => hBA hx.1) hT b ⟨hb, n, hn⟩
  refine ⟨k, powSub A hA k, hBA, hBd, hdiv, htf, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb, h1⟩ := hroot k (y ^ (2 ^ k)) ⟨y, hy, rfl⟩
    refine ⟨y * b⁻¹, A.mul_mem hy (A.inv_mem (hBA hb)), b, hb, ?_, by simp⟩
    rw [(show Commute y b⁻¹ from hA y hy _ (A.inv_mem (hBA hb))).mul_pow, inv_pow, h1,
      mul_inv_cancel]
  · intro v hv v' hv' b hb b' hb' n m hn hm h
    have h1 : v'⁻¹ * v = b' * b⁻¹ := by
      calc v'⁻¹ * v = v'⁻¹ * (v * b) * b⁻¹ := by group
        _ = b' * b⁻¹ := by rw [h]; group
    have h2 : b' * b⁻¹ = 1 := by
      refine htf _ (Subgroup.mul_mem _ hb' (Subgroup.inv_mem _ hb)) (m + n) ?_
      rw [← h1, (show Commute v'⁻¹ v from hA _ (A.inv_mem hv') v hv).mul_pow, inv_pow, pow_add,
        pow_mul, hm, one_pow, inv_one, one_mul, mul_comm, pow_mul, hn, one_pow]
    rw [h2] at h1
    exact ⟨(inv_mul_eq_one.mp h1).symm, (mul_inv_eq_one.mp h2).symm⟩
end Decomp
section Good
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem two_elt_eq_one {E : Subgroup G} (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1) {v : G} (hv : v ∈ E)
    {n : ℕ} (hn : v ^ (2 ^ n) = 1) : v = 1 := by
  by_contra h
  obtain ⟨m, h1, h2⟩ := last_pow (Z := (⊥ : Subgroup G)) (u := v)
    (fun h3 => h (Subgroup.mem_bot.mp h3)) ⟨n, Subgroup.mem_bot.mpr hn⟩
  exact h1 (Subgroup.mem_bot.mpr (hE _ (E.pow_mem hv _) (Subgroup.mem_bot.mp h2)))
theorem mem_div_part (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {E D B : Subgroup G}
    (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1) {q y : G} (hy : y ∈ E)
    (hq : y ^ 2 = q) (hDd : IsDefinableSubgroup L D)
    (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) (hqD : q ∈ D)
    (hyD : ∀ d ∈ D, d * y = y * d) {k : ℕ}
    (hB : ∀ c ∈ D, ∃ v ∈ D, ∃ b ∈ B, v ^ (2 ^ k) = 1 ∧ v * b = c) (hBD : B ≤ D) : y ∈ B := by
  obtain ⟨k', B', hB'le, _, hdiv, _, hdec, _⟩ := decomp R hmul (def_inf hDd hEd)
    (fun x hx y hy => hD x hx.1 y hy.1) fun T _ hT => hdeg T hT
  obtain ⟨v, hv, b, hb, hv1, hvb⟩ := hdec q ⟨hqD, by rw [← hq]; exact E.pow_mem hy 2⟩
  rw [two_elt_eq_one hE hv.2 hv1, one_mul] at hvb
  obtain ⟨z, hz, hz2⟩ := hdiv b hb
  have c1 : Commute z y := hyD z (hB'le hz).1
  have h1 : z * y⁻¹ = 1 := by
    refine hE _ (E.mul_mem (hB'le hz).2 (E.inv_mem hy)) ?_
    rw [c1.inv_right.mul_pow, inv_pow, hz2, hvb, hq, mul_inv_cancel]
  have h2 : z = y := mul_inv_eq_one.mp h1
  have hroot : ∀ j : ℕ, ∃ c ∈ B', c ^ (2 ^ j) = y := by
    intro j
    induction j with
    | zero => exact ⟨y, h2 ▸ hz, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc, h3⟩ := ih
      obtain ⟨e, he, rfl⟩ := hdiv c hc
      exact ⟨e, he, by rw [pow_succ', pow_mul]; exact h3⟩
  obtain ⟨c, hc, h3⟩ := hroot k
  obtain ⟨v', hv', b', hb', h4, h5⟩ := hB c (hB'le hc).1
  rw [← h3, ← h5, (show Commute v' b' from hD v' hv' b' (hBD hb')).mul_pow, h4, one_mul]
  exact B.pow_mem hb' _
end Good
end H7
namespace H8
open FirstOrder RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G]
structure DF (L : Language.{u, v}) [L.Structure G] {α : Type} (f : (α → G) → G) : Prop where
  out : ∀ {β : Type} (e : α → β) (j : β),
    (Set.univ : Set G).Definable L {z : β → G | f (z ∘ e) = z j}
theorem DF.coord {α : Type} (i : α) : DF L (fun z : α → G => z i) := 
  ⟨fun e j => def_congr (def_coord_eq (e i) j) fun _ => Iff.rfl⟩
theorem DF.const {α : Type} (g : G) : DF L (fun _ : α → G => g) := 
  ⟨fun _ j => def_congr (def_coord_const j g) fun _ => ⟨fun h => h.symm, fun h => h.symm⟩⟩
theorem DF.mul [Group G] (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type}
    {f g : (α → G) → G} (hf : DF L f) (hg : DF L g) : DF L (fun z => f z * g z) := by
  refine ⟨fun {β} e j => ?_⟩
  refine def_congr (def_exists (def_exists
    (((hf.out (fun a => Sum.inl (Sum.inl (e a))) (Sum.inl (Sum.inr 0))).inter
      (hg.out (fun a => Sum.inl (Sum.inl (e a))) (Sum.inr 0))).inter
      (def_mul hmul (Sum.inl (Sum.inr 0)) (Sum.inr 0) (Sum.inl (Sum.inl j)))))) fun z => ?_
  constructor
  · intro h
    exact ⟨f (z ∘ e), g (z ∘ e), ⟨rfl, rfl⟩, h⟩
  · rintro ⟨y, y', ⟨h1, h2⟩, h3⟩
    have h1' : f (z ∘ e) = y := h1
    have h2' : g (z ∘ e) = y' := h2
    have h3' : y * y' = z j := h3
    change f (z ∘ e) * g (z ∘ e) = z j
    rw [h1', h2', h3']
theorem DF.inv [Group G] (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {α : Type}
    {f : (α → G) → G} (hf : DF L f) : DF L (fun z => (f z)⁻¹) := by
  refine ⟨fun {β} e j => ?_⟩
  refine def_congr (def_exists
    ((hf.out (fun a => Sum.inl (e a)) (Sum.inr 0)).inter
      (def_inv hmul (Sum.inr 0) (Sum.inl j)))) fun z => ?_
  constructor
  · intro h
    exact ⟨f (z ∘ e), rfl, h⟩
  · rintro ⟨y, h1, h2⟩
    have h1' : f (z ∘ e) = y := h1
    have h2' : y⁻¹ = z j := h2
    change (f (z ∘ e))⁻¹ = z j
    rw [h1', h2']
theorem DF.defFun {m n : ℕ} {F : (Fin m → G) → (Fin n → G)}
    (h : ∀ j, DF L (fun z => F z j)) : DefFun L F := by
  have : {z : Fin m ⊕ Fin n → G | ∀ j, F (z ∘ Sum.inl) j = z (Sum.inr j)} =
      ⋂ j ∈ (Finset.univ : Finset (Fin n)),
        {z : Fin m ⊕ Fin n → G | F (z ∘ Sum.inl) j = z (Sum.inr j)} := by
    ext z; simp
  unfold DefFun
  rw [this]
  exact Set.definable_biInter_finset (fun j => (h j).out Sum.inl (Sum.inr j)) _
theorem def_subst {m n : ℕ} {F : (Fin m → G) → (Fin n → G)} (h : ∀ j, DF L (fun z => F z j))
    {A : Set (Fin n → G)} (hA : IsDefinable L A) : IsDefinable L {z | F z ∈ A} :=
  def_preimage (DF.defFun h) hA
theorem DF.mem {m : ℕ} {f : (Fin m → G) → G} (h : DF L f) {A : Set G}
    (hA : IsDefinable L (S1 A)) : IsDefinable L {z | f z ∈ A} :=
  def_subst (F := fun z (_ : Fin 1) => f z) (fun _ => h) hA
theorem DF.eq {m : ℕ} {f g : (Fin m → G) → G} (hf : DF L f) (hg : DF L g) :
    IsDefinable L {z | f z = g z} := by
  refine def_congr (def_subst (F := fun z => ![f z, g z]) ?_ (def_coord_eq (0 : Fin 2) 1))
    fun z => Iff.rfl
  intro j
  fin_cases j
  · exact hf
  · exact hg
theorem def_ex {n : ℕ} {A : Set (Fin (n + 1) → G)} (hA : IsDefinable L A) :
    IsDefinable L {b : Fin n → G | ∃ y : G, (Fin.snoc b y : Fin (n + 1) → G) ∈ A} := by
  refine def_congr (def_image (F := fun (z : Fin (n + 1) → G) (i : Fin n) => z (Fin.castSucc i))
    (DF.defFun fun j => DF.coord _) hA) fun b => ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, by funext i; simp⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z (Fin.last n), ?_⟩
    have : (Fin.snoc (fun i => z (Fin.castSucc i)) (z (Fin.last n)) : Fin (n + 1) → G) = z :=
      Fin.snoc_init_self z
    rwa [this]
variable (R : MorleyRanking (G := G) L)
def Gen (A : Set G) : Prop :=
  IsDefinable L (S1 A) ∧ R.rank (S1 Aᶜ) < R.rank (S1 (Set.univ : Set G))
variable {R}
theorem def_compl1 {A : Set G} (hA : IsDefinable L (S1 A)) : IsDefinable L (S1 Aᶜ) :=
  def_congr hA.compl fun _ => Iff.rfl
theorem def_inter1 {A B : Set G} (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B)) :
    IsDefinable L (S1 (A ∩ B)) := def_congr (hA.inter hB) fun _ => Iff.rfl
theorem Gen.inter {A B : Set G} (hA : Gen R A) (hB : Gen R B) : Gen R (A ∩ B) := by
  refine ⟨def_inter1 hA.1 hB.1, ?_⟩
  have e : S1 (A ∩ B)ᶜ = S1 Aᶜ ∪ S1 Bᶜ := by
    ext x; simp only [S1, Set.compl_inter, Set.mem_union, Set.mem_ofPred_eq]
  rw [e, rank_union R (def_compl1 hA.1) (def_compl1 hB.1)]
  exact max_lt hA.2 hB.2
theorem Gen.mono {A B : Set G} (hA : Gen R A) (hB : IsDefinable L (S1 B)) (h : A ⊆ B) :
    Gen R B :=
  ⟨hB, (rank_mono R (def_compl1 hB) (def_compl1 hA.1)
    (fun _ hx hxA => hx (h hxA))).trans_lt hA.2⟩
theorem Gen.rank_eq {A : Set G} (hA : Gen R A) :
    R.rank (S1 A) = R.rank (S1 (Set.univ : Set G)) := by
  have e : S1 (Set.univ : Set G) = S1 A ∪ S1 Aᶜ := by
    ext x
    simp only [S1, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ, true_iff]
    exact em _
  have h := rank_union R hA.1 (def_compl1 hA.1)
  rw [← e] at h
  rcases max_choice (R.rank (S1 A)) (R.rank (S1 Aᶜ)) with h1 | h1
  · rw [h, h1]
  · rw [h1] at h
    exact absurd h (ne_of_gt hA.2)
theorem Gen.nonempty {A : Set G} (hA : Gen R A) : A.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h2 := hA.2
  rw [h, Set.compl_empty] at h2
  exact lt_irrefl _ h2
theorem Gen.univ [Nonempty G] : Gen R (Set.univ : Set G) := by
  refine ⟨H5.def_univ1, ?_⟩
  have e : S1 (Set.univ : Set G)ᶜ = (∅ : Set (Fin 1 → G)) := by
    ext x; simp [S1]
  have h0 : IsDefinable L (S1 (Set.univ : Set G)ᶜ) := def_compl1 H5.def_univ1
  rw [(R.empty_rank h0).2 e, bot_lt_iff_ne_bot]
  intro h
  have h1 := (R.empty_rank (H5.def_univ1 (G := G) (L := L))).1 h
  exact (Set.eq_empty_iff_forall_notMem.1 h1 (fun _ => Classical.arbitrary G)) trivial
section Grp
variable [Group G]
theorem gen_of_rank (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {A : Set G} (hA : IsDefinable L (S1 A))
    (h : R.rank (S1 A) = R.rank (S1 (Set.univ : Set G))) : Gen R A := by
  refine ⟨hA, ?_⟩
  have h1 := H5.compl_small R hmul hG hA h
  have e : ((⊤ : Subgroup G) : Set G) \ A = Aᶜ := by
    ext x; simp
  rw [e, Subgroup.coe_top] at h1
  exact not_le.1 h1
theorem gen_or_compl (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {A : Set G} (hA : IsDefinable L (S1 A)) :
    Gen R A ∨ Gen R Aᶜ := by
  by_cases h : R.rank (S1 A) = R.rank (S1 (Set.univ : Set G))
  · exact Or.inl (gen_of_rank hmul hG hA h)
  · refine Or.inr ⟨def_compl1 hA, ?_⟩
    rw [compl_compl]
    exact lt_of_le_of_ne (rank_mono R hA H5.def_univ1 (fun _ _ => trivial)) h
theorem not_gen_iff (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {A : Set G} (hA : IsDefinable L (S1 A)) :
    ¬ Gen R A ↔ Gen R Aᶜ := by
  constructor
  · exact (gen_or_compl hmul hG hA).resolve_left
  · intro h h2
    obtain ⟨x, h3, h4⟩ := (h.inter h2).nonempty
    exact h3 h4
omit [Group G] in
theorem Gen.image {f : G → G} (hf : IsDefinable L {x : Fin 2 → G | f (x 0) = x 1})
    (hb : Function.Bijective f) {A : Set G} (hA : Gen R A) : Gen R (f '' A) := by
  refine ⟨def_image1 hf hA.1, ?_⟩
  rw [← Set.image_compl_eq hb, rank_image1 R hf (def_compl1 hA.1) hb.1.injOn]
  exact hA.2
theorem Gen.lmul (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {A : Set G} (hA : Gen R A) : Gen R {x | g * x ∈ A} := by
  have h := hA.image (f := fun x => g⁻¹ * x) (def_lmul hmul g⁻¹ 0 1) (Group.mulLeft_bijective _)
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨g * x, hx, inv_mul_cancel_left g x⟩, by
    rintro ⟨y, hy, rfl⟩
    change g * (g⁻¹ * y) ∈ A
    rwa [mul_inv_cancel_left]⟩
theorem Gen.rmul (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {A : Set G} (hA : Gen R A) : Gen R {x | x * g ∈ A} := by
  have h := hA.image (f := fun x => x * g⁻¹) (def_rmul hmul g⁻¹ 0 1) (Group.mulRight_bijective _)
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨x * g, hx, mul_inv_cancel_right x g⟩, by
    rintro ⟨y, hy, rfl⟩
    change y * g⁻¹ * g ∈ A
    rwa [inv_mul_cancel_right]⟩
theorem Gen.inv (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {A : Set G} (hA : Gen R A) : Gen R {x | x⁻¹ ∈ A} := by
  have h := hA.image (f := fun x => x⁻¹) (def_inv hmul 0 1) (Equiv.inv G).bijective
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨x⁻¹, hx, inv_inv x⟩, by
    rintro ⟨y, hy, rfl⟩
    change y⁻¹⁻¹ ∈ A
    rwa [inv_inv]⟩
theorem Gen.conj (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : G)
    {A : Set G} (hA : Gen R A) : Gen R {x | g * x * g⁻¹ ∈ A} :=
  (hA.rmul hmul g⁻¹).lmul hmul g
end Grp
end H8
namespace H8
open FirstOrder RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G]
variable {R : MorleyRanking (G := G) L}
theorem rank_fiber_snoc {n : ℕ} {A : Set (Fin (n + 1) → G)} (hA : IsDefinable L A)
    (b : Fin n → G) :
    IsDefinable L (S1 {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ A}) ∧
    R.rank {z | z ∈ A ∧ (fun i => z (Fin.castSucc i)) = b} =
      R.rank (S1 {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ A}) := by
  have hF : DefFun L (fun (z : Fin (n + 1) → G) (i : Fin n) => z (Fin.castSucc i)) :=
    DF.defFun fun j => DF.coord _
  have hd := def_fiber hF hA b
  have hP : DefFun L (fun (z : Fin (n + 1) → G) (_ : Fin 1) => z (Fin.last n)) :=
    DF.defFun fun j => DF.coord _
  have e : (fun (z : Fin (n + 1) → G) (_ : Fin 1) => z (Fin.last n)) ''
      {z | z ∈ A ∧ (fun i => z (Fin.castSucc i)) = b} =
      S1 {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ A} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hb⟩, rfl⟩
      change (Fin.snoc b (z (Fin.last n)) : Fin (n + 1) → G) ∈ A
      subst hb
      have : (Fin.snoc (fun i => z (Fin.castSucc i)) (z (Fin.last n)) : Fin (n + 1) → G) = z :=
        Fin.snoc_init_self z
      rwa [this]
    · intro hx
      refine ⟨Fin.snoc b (x 0), ⟨hx, ?_⟩, ?_⟩
      · funext i; simp
      · funext i; simp [Subsingleton.elim i 0]
  constructor
  · rw [← e]; exact def_image hP hd
  · rw [← e]
    refine (rank_image_of_injOn R hP hd ?_).symm
    rintro z ⟨_, hz⟩ z' ⟨_, hz'⟩ h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrFun h 0
    · exact (congrFun hz j).trans (congrFun hz' j).symm
theorem def_gen {n : ℕ} {A : Set (Fin (n + 1) → G)} (hA : IsDefinable L A) :
    IsDefinable L {b : Fin n → G | Gen R {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ A}} := by
  rcases isEmpty_or_nonempty G with hE | hE
  · refine def_congr (A := ∅) Set.definable_empty fun b => ⟨fun h => ?_, fun h => h.elim⟩
    exact (hE.false h.nonempty.some).elim
  have hu : (S1 (Set.univ : Set G)).Nonempty := ⟨fun _ => Classical.arbitrary G, trivial⟩
  obtain ⟨N, hN⟩ := exists_rank_eq R (H5.def_univ1 (G := G) (L := L)) hu
  have hF : DefFun L (fun (z : Fin (n + 1) → G) (i : Fin n) => z (Fin.castSucc i)) :=
    DF.defFun fun j => DF.coord _
  have hc : IsDefinable L Aᶜ := hA.compl
  refine def_congr (def_fiber_rank R hF hc N).compl fun b => ?_
  obtain ⟨h1, h2⟩ := rank_fiber_snoc (R := R) hc b
  obtain ⟨h3, -⟩ := rank_fiber_snoc (R := R) hA b
  have h4 : R.rank (S1 {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ Aᶜ}) ≤ N := by
    rw [← hN]; exact rank_mono R h1 H5.def_univ1 (fun _ _ => trivial)
  constructor
  · rintro hg ⟨-, hr⟩
    have h5 := hg.2
    rw [hN] at h5
    rw [h2] at hr
    exact absurd hr (ne_of_lt h5)
  · intro hg
    refine ⟨h3, ?_⟩
    rw [hN]
    refine lt_of_le_of_ne h4 fun h5' => ?_
    have h5 : R.rank (S1 {y : G | (Fin.snoc b y : Fin (n + 1) → G) ∈ Aᶜ}) = N := h5'
    refine hg ⟨?_, by rw [h2]; exact h5⟩
    obtain ⟨y, hy⟩ := (zero_le_rank_iff R h1).1 (by rw [h5]; exact_mod_cast Nat.zero_le N)
    exact ⟨_, hy, by funext i; simp⟩
theorem def_gen2 {P : G → G → Prop} (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) :
    IsDefinable L (S1 {x : G | Gen R {y | P x y}}) :=
  def_congr (def_gen (R := R) hP) fun _ => Iff.rfl
theorem def_left {P : G → G → Prop} (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) (x : G) :
    IsDefinable L (S1 {y | P x y}) :=
  def_congr (def_subst (F := fun (z : Fin 1 → G) => ![x, z 0]) (Fin.forall_fin_two.2 ⟨DF.const x, DF.coord 0⟩) hP) fun _ => Iff.rfl
theorem def_swap {P : G → G → Prop} (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) :
    IsDefinable L {z : Fin 2 → G | P (z 1) (z 0)} :=
  def_congr (def_subst (F := fun (z : Fin 2 → G) => ![z 1, z 0]) (Fin.forall_fin_two.2 ⟨DF.coord 1, DF.coord 0⟩) hP) fun _ => Iff.rfl
theorem rank_fiber_two {A : Set (Fin 2 → G)} (hA : IsDefinable L A) (b : Fin 1 → G) :
    IsDefinable L (S1 {y : G | ![b 0, y] ∈ A}) ∧
    R.rank {z | z ∈ A ∧ (fun _ : Fin 1 => z 0) = b} = R.rank (S1 {y : G | ![b 0, y] ∈ A}) := by
  have h := rank_fiber_snoc (R := R) (n := 1) hA b
  have e1 : ∀ y : G, (Fin.snoc b y : Fin 2 → G) = ![b 0, y] := by
    intro y; funext i; fin_cases i
    · rfl
    · rfl
  have e2 : {z : Fin 2 → G | z ∈ A ∧ (fun i : Fin 1 => z (Fin.castSucc i)) = b} =
      {z | z ∈ A ∧ (fun _ : Fin 1 => z 0) = b} := by
    ext z
    have : (fun i : Fin 1 => z (Fin.castSucc i)) = fun _ => z 0 := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this]
  have e3 : {y : G | (Fin.snoc b y : Fin 2 → G) ∈ A} = {y : G | ![b 0, y] ∈ A} := by
    ext y; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e1]
  rw [← e2, ← e3]
  exact h
theorem rank_total {N : ℕ} {Q : G → G → Prop} (hQ : IsDefinable L {z : Fin 2 → G | Q (z 0) (z 1)}) {B : Set G}
    (hB : IsDefinable L (S1 B)) (h : ∀ x ∈ B, R.rank (S1 {y | Q x y}) = (N : WithBot ℕ)) :
    R.rank {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} = R.rank (S1 B) + (N : WithBot ℕ) := by
  have hF : DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) := def_proj 0
  have hd : IsDefinable L {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} :=
    (DF.mem (DF.coord 0) hB).inter hQ
  have hf : ∀ x ∈ B, R.rank {z | z ∈ {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} ∧
      (fun _ : Fin 1 => z 0) = fun _ => x} = (N : WithBot ℕ) := by
    intro x hx
    rw [← h x hx]
    refine ((rank_fiber_two (R := R) hd fun _ => x).2).trans ?_
    congr 1
    ext y
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have e : (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) ''
      {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} = S1 B := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.1
    · intro hb
      have h1 := h (b 0) hb
      obtain ⟨y, hy⟩ := (zero_le_rank_iff R (def_left hQ (b 0))).1
        (by rw [h1]; exact_mod_cast Nat.zero_le N)
      exact ⟨![b 0, y 0], ⟨hb, hy⟩, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
  rw [rank_eq_image_add R hF hd N ?_, e]
  intro b hb
  rw [e] at hb
  have := hf (b 0) hb
  rwa [show (fun _ : Fin 1 => b 0) = b from funext fun i => by rw [Subsingleton.elim i 0] ] at this
theorem rank_small {N : ℕ} (hN : R.rank (S1 (Set.univ : Set G)) = (N : WithBot ℕ))
    {Q : G → G → Prop} (hQ : IsDefinable L {z : Fin 2 → G | Q (z 0) (z 1)})
    (h : Gen R {x | Gen R {y | ¬ Q x y}}) :
    ¬ ((N + N : ℕ) : WithBot ℕ) ≤ R.rank {z : Fin 2 → G | Q (z 0) (z 1)} := by
  have hF : DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) := def_proj 0
  set B : Set G := {x | Gen R {y | ¬ Q x y}} with hB
  have hd1 : IsDefinable L {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} :=
    (DF.mem (DF.coord 0) h.1).inter hQ
  have hd2 : IsDefinable L {z : Fin 2 → G | z 0 ∈ Bᶜ ∧ Q (z 0) (z 1)} :=
    (DF.mem (DF.coord 0) (def_compl1 h.1)).inter hQ
  have hle : ∀ {A : Set G}, IsDefinable L (S1 A) → R.rank (S1 A) ≤ N := fun hA => by
    rw [← hN]; exact rank_mono R hA H5.def_univ1 (fun _ _ => trivial)
  have hfib : ∀ (A : Set G) (hd : IsDefinable L {z : Fin 2 → G | z 0 ∈ A ∧ Q (z 0) (z 1)})
      (b : Fin 1 → G), R.rank {z | z ∈ {z : Fin 2 → G | z 0 ∈ A ∧ Q (z 0) (z 1)} ∧
        (fun _ : Fin 1 => z 0) = b} ≤ R.rank (S1 {y | Q (b 0) y}) := by
    intro A hd b
    obtain ⟨h1, h2⟩ := rank_fiber_two (R := R) hd b
    refine (le_of_eq h2).trans (rank_mono R h1 (def_left hQ (b 0)) ?_)
    intro y hy
    exact hy.2
  have e : {z : Fin 2 → G | Q (z 0) (z 1)} = {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} ∪
      {z : Fin 2 → G | z 0 ∈ Bᶜ ∧ Q (z 0) (z 1)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  intro hcon
  rw [e] at hcon
  rcases le_rank_union R (N + N) hd1 hd2 hcon with h1 | h1
  · refine not_add_le_rank R hF hd1 N N ((rank_mono R (def_image hF hd1) H5.def_univ1
      (fun _ _ => trivial)).trans hN.le) ?_ h1
    rintro b ⟨z, hz, rfl⟩ h2
    have h3 := h2.trans (hfib B hd1 _)
    have h4 : Gen R {y | ¬ Q (z 0) y} := hz.1
    have h5 := h4.2
    have h6 : {y | ¬ Q (z 0) y}ᶜ = {y | Q (z 0) y} := by ext y; simp
    rw [h6, hN] at h5
    exact absurd (lt_of_le_of_lt h3 h5) (lt_irrefl _)
  · have hi : R.rank ((fun (z : Fin 2 → G) (_ : Fin 1) => z 0) ''
        {z : Fin 2 → G | z 0 ∈ Bᶜ ∧ Q (z 0) (z 1)}) < N := by
      refine lt_of_le_of_lt (rank_mono R (def_image hF hd2) (def_compl1 h.1) ?_) (h.2.trans_eq hN)
      rintro b ⟨z, hz, rfl⟩
      exact hz.1
    obtain ⟨z, hz⟩ := (zero_le_rank_iff R hd2).1 (le_trans (by exact_mod_cast Nat.zero_le _) h1)
    obtain ⟨m, hm⟩ := exists_rank_eq R (def_image hF hd2) ⟨_, z, hz, rfl⟩
    rw [hm] at hi
    have hi' : m < N := by exact_mod_cast hi
    refine not_add_le_rank R hF hd2 m (N + N - m) hm.le ?_ (by
      rwa [show m + (N + N - m) = N + N by omega])
    rintro b - h2
    have h3 := (h2.trans (hfib _ hd2 b)).trans (hle (def_left hQ (b 0)))
    have h4 : N + N - m ≤ N := by exact_mod_cast h3
    omega
section Grp
variable [Group G]
theorem gen_swap (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {P : G → G → Prop}
    (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) (h : Gen R {x | Gen R {y | P x y}}) :
    Gen R {y | Gen R {x | P x y}} := by
  have hP' := def_swap (P := P) hP
  set B : Set G := {y | Gen R {x | P x y}} with hBdef
  have hd : IsDefinable L (S1 B) := def_gen2 (R := R) (P := fun y x => P x y) hP'
  refine (gen_or_compl hmul hG hd).resolve_right fun hB => ?_
  have hu : (S1 (Set.univ : Set G)).Nonempty := ⟨fun _ => 1, trivial⟩
  obtain ⟨N, hN⟩ := exists_rank_eq R (H5.def_univ1 (G := G) (L := L)) hu
  have hnP : IsDefinable L {z : Fin 2 → G | ¬ P (z 0) (z 1)} := hP.compl
  have hnP' : IsDefinable L {z : Fin 2 → G | ¬ P (z 1) (z 0)} := hP'.compl
  have h1 := rank_small (R := R) hN (Q := fun x y => ¬ P x y) hnP (by
    simpa only [not_not] using h)
  have h2 := rank_total (R := R) (N := N) (Q := fun y x => ¬ P x y) hnP' (def_compl1 hd) (B := Bᶜ) (by
    intro y hy
    have h3 : Gen R {x | P x y}ᶜ :=
      (not_gen_iff hmul hG (def_left (P := fun y x => P x y) hP' y)).1 hy
    rw [← hN]
    exact h3.rank_eq)
  rw [hB.rank_eq, hN] at h2
  apply h1
  have hS : DefFun L (fun (z : Fin 2 → G) => ![z 1, z 0]) := DF.defFun (Fin.forall_fin_two.2 ⟨DF.coord 1, DF.coord 0⟩)
  have hd2 : IsDefinable L {z : Fin 2 → G | z 0 ∈ Bᶜ ∧ ¬ P (z 1) (z 0)} :=
    (DF.mem (DF.coord 0) hB.1).inter hnP'
  have h4 := rank_image_of_injOn R hS hd2 (by
    intro z _ z' _ hz
    have h5 : z 1 = z' 1 := congrFun hz 0
    have h6 : z 0 = z' 0 := congrFun hz 1
    funext i; fin_cases i
    · exact h6
    · exact h5)
  have h7 : ((N + N : ℕ) : WithBot ℕ) = (N : WithBot ℕ) + (N : WithBot ℕ) := by push_cast; rfl
  rw [h7, ← h2, ← h4]
  refine rank_mono R (def_image hS hd2) hnP ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2
theorem gen_swap_iff (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {P : G → G → Prop}
    (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) :
    Gen R {x | Gen R {y | P x y}} ↔ Gen R {y | Gen R {x | P x y}} :=
  ⟨gen_swap (P := P) hmul hG hP, gen_swap (P := fun y x => P x y) hmul hG (def_swap hP)⟩
end Grp
end H8
namespace H8
open FirstOrder RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem norm_conj {C : Subgroup G} {g c : G} (hg : g ∈ Subgroup.normalizer (C : Set G))
    (hc : c ∈ C) : g * c * g⁻¹ ∈ C := (Subgroup.mem_normalizer_iff.1 hg c).1 hc
theorem pow_twist {C : Subgroup G} (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {g i : G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) (hgi : g * i * g⁻¹ = i) (n : ℕ) :
    (∀ c ∈ C, (g * c) ^ n * (g ^ n)⁻¹ ∈ C) ∧
    (∀ c ∈ C, ∀ d ∈ C, (g * (c * d)) ^ n * (g ^ n)⁻¹ =
      ((g * c) ^ n * (g ^ n)⁻¹) * ((g * d) ^ n * (g ^ n)⁻¹)) ∧
    (g * i) ^ n * (g ^ n)⁻¹ = i ^ n := by
  have key : ∀ (n : ℕ) (c : G), (g * c) ^ (n + 1) * (g ^ (n + 1))⁻¹ =
      (g * c * g⁻¹) * (g * ((g * c) ^ n * (g ^ n)⁻¹) * g⁻¹) := by
    intro n c
    rw [pow_succ' (g * c), pow_succ' g]
    group
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun c hc => ?_, fun c hc d hd => ?_, ?_⟩
    · rw [key]
      exact C.mul_mem (norm_conj hg hc) (norm_conj hg (h1 c hc))
    · rw [key, key, key, h2 c hc d hd]
      have e1 := hcomm _ (norm_conj hg hd) _ (norm_conj hg (h1 c hc))
      revert e1
      generalize (g * c) ^ n * (g ^ n)⁻¹ = P
      generalize (g * d) ^ n * (g ^ n)⁻¹ = Q
      intro e1
      calc g * (c * d) * g⁻¹ * (g * (P * Q) * g⁻¹)
          = (g * c * g⁻¹) * ((g * d * g⁻¹) * (g * P * g⁻¹)) * (g * Q * g⁻¹) := by group
        _ = _ := by rw [e1]; group
    · rw [key, h3, hgi, pow_succ']
      congr 1
      have e : g * i ^ n * g⁻¹ = (g * i * g⁻¹) ^ n := (conj_pow).symm
      rw [e, hgi]
section Cover
variable (R : MorleyRanking (G := G) L)
  (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
  (hG : IsDefinablyConnected L (⊤ : Subgroup G))
  {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
  (hti : HasTrivialIntersections C)
  (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
  (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
  {i : G} (hi : i ∈ C) (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1)
  (huniq : ∀ x ∈ C, x ^ 2 = 1 → x = 1 ∨ x = i)
include hi hi1 hi2 huniq in
theorem norm_fix {g : G} (hg : g ∈ Subgroup.normalizer (C : Set G)) : g * i * g⁻¹ = i := by
  refine (huniq _ (norm_conj hg hi) ?_).resolve_left ?_
  · rw [conj_pow, hi2, mul_one, mul_inv_cancel]
  · intro h
    apply hi1
    have : i = g⁻¹ * (g * i * g⁻¹) * g := by group
    rw [this, h]; group
include R hmul hG hC hinf hti hfin hcomm hi hi1 hi2 huniq in
theorem mem_of_odd_pow {g : G} (hg : g ∈ Subgroup.normalizer (C : Set G)) {n : ℕ}
    (hn : Odd n) (hgn : g ^ n ∈ C) : g ∈ C := by
  by_contra hgC
  have h1 := H5.rank_coset_pow_ne_lt R hmul hG hC hinf hti hfin hg hgC hgn
  have hX : IsDefinable L (S1 {c : G | (g * c) ^ n = 1}) :=
    DF.mem (f := fun z : Fin 1 → G => g * z 0) (DF.mul hmul (DF.const g) (DF.coord 0))
      (H5.def_pow_eq_one hmul n)
  have hd : IsDefinable L (S1 ((C : Set G) \ {c : G | (g * c) ^ n = 1})) :=
    def_congr (hC.inter hX.compl) fun _ => Iff.rfl
  have h2 : ¬ R.rank (S1 (C : Set G)) ≤
      R.rank (S1 ((C : Set G) \ {c : G | (g * c) ^ n = 1})) := by
    rw [← rank_lcoset R hmul g hd]
    have e : (fun x => g * x) '' ((C : Set G) \ {c : G | (g * c) ^ n = 1}) =
        {x : G | x ∈ (fun c => g * c) '' (C : Set G) ∧ x ^ n ≠ 1} := by
      ext x
      constructor
      · rintro ⟨c, ⟨hc, hcn⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, hcn⟩
      · rintro ⟨⟨c, hc, rfl⟩, hcn⟩
        exact ⟨c, ⟨hc, hcn⟩, rfl⟩
    rw [e]; exact h1
  obtain ⟨-, h3, h4⟩ := pow_twist hcomm hg (norm_fix hi hi1 hi2 huniq hg) n
  classical
  obtain ⟨y, hy, h5⟩ := H5.exists_translates R hmul hC hX h2 {1, i} (by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact C.one_mem
    · rw [Finset.mem_singleton.1 hc]; exact hi)
  have h6 : (g * y) ^ n = 1 := by
    have := h5 1 (by simp)
    rwa [one_mul] at this
  have h7 : (g * (i * y)) ^ n = 1 := h5 i (by simp)
  have h8 := h3 i hi y hy
  rw [h6, h7, h4] at h8
  have h9 : i ^ n = 1 := by
    have := mul_right_cancel ((one_mul _).trans h8 : (1 : G) * (1 * (g ^ n)⁻¹) = _)
    exact this.symm
  obtain ⟨m, rfl⟩ := hn
  rw [pow_succ, pow_mul, hi2, one_pow, one_mul] at h9
  exact hi1 h9
include R hmul hG hC hinf hti hfin hi hi1 hi2 huniq in
theorem sq_mem_of_pow_four (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
    (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y) {g : G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) (hg4 : (g ^ 2) ^ 2 ∈ C) : g ^ 2 ∈ C := by
  by_contra hgC
  obtain ⟨-, h1⟩ := H5.inverts_of_sq_mem R hmul hG hC hinf hti hfin
    (Subgroup.pow_mem _ hg 2) hgC hg4
  obtain ⟨w, hw, hw2⟩ := hdiv i hi
  have h2 := norm_conj hg hw
  have h3 := norm_fix hi hi1 hi2 huniq hg
  have h4 : (g * w * g⁻¹) ^ 2 = i := by rw [conj_pow, hw2, h3]
  have h5 : (g * w * g⁻¹ * w⁻¹) ^ 2 = 1 := by
    have e := hcomm _ h2 _ (C.inv_mem hw)
    have : (g * w * g⁻¹ * w⁻¹) ^ 2 = (g * w * g⁻¹) ^ 2 * (w ^ 2)⁻¹ := by
      rw [pow_two, pow_two, pow_two, mul_inv_rev]
      calc g * w * g⁻¹ * w⁻¹ * (g * w * g⁻¹ * w⁻¹)
          = g * w * g⁻¹ * (w⁻¹ * (g * w * g⁻¹)) * w⁻¹ := by group
        _ = _ := by rw [← e]; group
    rw [this, h4, hw2, mul_inv_cancel]
  have h6 : g ^ 2 * w * (g ^ 2)⁻¹ = w := by
    have e0 : g ^ 2 * w * (g ^ 2)⁻¹ = g * (g * w * g⁻¹) * g⁻¹ := by rw [pow_two]; group
    rcases huniq _ (C.mul_mem h2 (C.inv_mem hw)) h5 with h | h
    · have h' : g * w * g⁻¹ = w := mul_inv_eq_one.1 h
      rw [e0, h', h']
    · have h' : g * w * g⁻¹ = i * w := mul_inv_eq_iff_eq_mul.1 h
      have e1 : g * (i * w) * g⁻¹ = (g * i * g⁻¹) * (g * w * g⁻¹) := by group
      rw [e0, h', e1, h3, h', ← mul_assoc, ← pow_two, hi2, one_mul]
  rw [h1 w hw] at h6
  apply hi1
  rw [← hw2, pow_two]
  nth_rewrite 1 [← h6]
  exact inv_mul_cancel w
include R hmul hG hC hinf hti hfin hi hi1 hi2 huniq in
theorem sq_mem_of_norm (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
    (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y) {g : G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) : g ^ 2 ∈ C := by
  have hN : ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ C := by
    obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := C.subgroupOf (Subgroup.normalizer (C : Set G))) hfin.relIndex_ne_zero ⟨g, hg⟩
    exact ⟨n, Nat.pos_iff_ne_zero.1 hn, h⟩
  obtain ⟨n, hn, hgn⟩ := hN
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have h1 : g ^ 2 ^ k ∈ C := mem_of_odd_pow R hmul hG hC hinf hti hfin hcomm hi hi1 hi2 huniq
    (Subgroup.pow_mem _ hg _) hm (by rwa [← pow_mul])
  have h2 : ∀ k : ℕ, g ^ 2 ^ (k + 1) ∈ C → g ^ 2 ∈ C := by
    intro k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h
      refine ih ?_
      have e : g ^ 2 ^ (k + 1) = (g ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
      rw [e]
      refine sq_mem_of_pow_four R hmul hG hC hinf hti hfin hi hi1 hi2 huniq hcomm hdiv
        (Subgroup.pow_mem _ hg _) ?_
      rw [← pow_mul, ← pow_mul]
      have e2 : 2 ^ k * (2 * 2) = 2 ^ (k + 1 + 1) := by ring
      rwa [e2]
  rcases k with _ | k
  · have h3 : g ∈ C := by simpa using h1
    exact C.pow_mem h3 2
  · exact h2 k h1
include R hmul hG hC hinf hti hfin hi hi1 hi2 huniq in
theorem cover (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
    (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y) {a : G} (haN : a ∈ Subgroup.normalizer (C : Set G))
    (ha2 : a ^ 2 = 1) (hinv : ∀ y ∈ C, a * y * a⁻¹ = y⁻¹) :
    ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ C ∨ ∃ c ∈ C, g = c * a := by
  intro g hg
  by_cases hgC : g ∈ C
  · exact Or.inl hgC
  refine Or.inr ⟨g * a, ?_, by rw [mul_assoc, ← pow_two, ha2, mul_one]⟩
  by_contra hga
  have h1 := (H5.inverts_of_sq_mem R hmul hG hC hinf hti hfin hg hgC
    (sq_mem_of_norm R hmul hG hC hinf hti hfin hi hi1 hi2 huniq hcomm hdiv hg)).2
  have hgaN := Subgroup.mul_mem _ hg haN
  have h2 := (H5.inverts_of_sq_mem R hmul hG hC hinf hti hfin hgaN hga
    (sq_mem_of_norm R hmul hG hC hinf hti hfin hi hi1 hi2 huniq hcomm hdiv hgaN)).2
  obtain ⟨w, hw, hw2⟩ := hdiv i hi
  have h3 := h2 w hw
  have e : g * a * w * (g * a)⁻¹ = g * (a * w * a⁻¹) * g⁻¹ := by group
  rw [e, hinv w hw, h1 _ (C.inv_mem hw), inv_inv] at h3
  apply hi1
  rw [← hw2, pow_two]
  nth_rewrite 1 [h3]
  exact inv_mul_cancel w
end Cover
theorem exists_dih (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (C : Subgroup G) (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (heven : Even (C.relIndex (Subgroup.normalizer (C : Set G)))) {i : G}
    (hi : i ∈ C) (hi1 : i ≠ 1) (hi2 : i ^ 2 = 1) : ∃ a : G, H4.Dih C a i := by
  obtain ⟨hinf, hcomm, hdiv, a, haN, haC, ha2, hinv, hca, hall⟩ :=
    H5.dihedral_summary R hmul hG hodd C hproper hC hconn hti hfin heven
  obtain ⟨-, huniq⟩ := hall i hi hi1 hi2
  refine ⟨a, hti, ha2, haC, hinv, cover R hmul hG hC hinf hti hfin hi hi1 hi2 huniq hcomm hdiv
    haN ha2 hinv, hi, hi1, hi2, huniq, ?_, ?_⟩
  · obtain ⟨w, hw, hw2⟩ := hdiv i hi
    exact ⟨w, hw, by rw [hw2]; exact hi1⟩
  · intro c hc
    have h1 : c * a ∉ C := fun h => haC ((C.mul_mem_cancel_left hc).1 h)
    have h2 : ∀ y ∈ C, c * a * y * (c * a)⁻¹ = y⁻¹ := by
      intro y hy
      have e : c * a * y * (c * a)⁻¹ = c * (a * y * a⁻¹) * c⁻¹ := by group
      rw [e, hinv y hy, hcomm c hc _ (C.inv_mem hy), mul_inv_cancel_right]
    obtain ⟨g, hg⟩ := H5.conj_involution R hmul hG hodd hproper hC hconn hinf hti hfin h1
      (hca c hc) h2 hi hi1 hi2
    exact ⟨g, hg.symm⟩
end H8
namespace H8
open FirstOrder RankLib
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
def Third (i k r z : G) : Prop :=
  z ∈ H4.Inv i ∧ (z * k = k * z ∧ z ≠ k) ∧ (z * r = r * z ∧ z ≠ r)
theorem Third.conj {i k r z : G} (g : G) (h : Third i k r z) :
    Third i (g * k * g⁻¹) (g * r * g⁻¹) (g * z * g⁻¹) := by
  have key : ∀ k, z * k = k * z ∧ z ≠ k → (g * z * g⁻¹) * (g * k * g⁻¹) =
      (g * k * g⁻¹) * (g * z * g⁻¹) ∧ g * z * g⁻¹ ≠ g * k * g⁻¹ := by
    rintro k ⟨h1, h2⟩
    refine ⟨?_, fun h3 => h2 (mul_left_cancel (mul_right_cancel h3))⟩
    calc (g * z * g⁻¹) * (g * k * g⁻¹) = g * (z * k) * g⁻¹ := by group
      _ = _ := by rw [h1]; group
  exact ⟨H4.conj_mem_Inv g h.1, key k h.2.1, key r h.2.2⟩
theorem def_Inv (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L (S1 (H4.Inv i)) :=
  def_congr (H5.def_cls hmul i) fun _ => ⟨fun ⟨g, h⟩ => ⟨g, h.symm⟩, fun ⟨g, h⟩ => ⟨g, h.symm⟩⟩
theorem def_third (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L {z : Fin 2 → G | ∃ y, Third i (z 0) (z 1) y} := by
  have h : IsDefinable L {z : Fin 3 → G | Third i (z 0) (z 1) (z 2)} := by
    have h1 := DF.mem (DF.coord (L := L) (2 : Fin 3)) (def_Inv hmul i)
    have hc : ∀ j : Fin 3, IsDefinable L {z : Fin 3 → G | z 2 * z j = z j * z 2} := fun j =>
      DF.eq (DF.mul hmul (DF.coord 2) (DF.coord j)) (DF.mul hmul (DF.coord j) (DF.coord 2))
    have hn : ∀ j : Fin 3, IsDefinable L {z : Fin 3 → G | z 2 ≠ z j} := fun j =>
      (DF.eq (DF.coord (L := L) (2 : Fin 3)) (DF.coord j)).compl
    exact h1.inter (((hc 0).inter (hn 0)).inter ((hc 1).inter (hn 1)))
  exact def_congr (def_ex h) fun _ => Iff.rfl
theorem gen_third (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) :
    Gen R {g : G | ∃ z, Third i i (g * i * g⁻¹) z} := by
  have hi := D.t_mem
  have hi1 := D.t_ne
  have hi2 := D.t_sq
  set J : Set G := H5.cls i \ (Subgroup.normalizer (C : Set G) : Set G) with hJ
  have hNd : IsDefinableSubgroup L (Subgroup.normalizer (C : Set G)) := def_normalizer hmul hC
  have hJd : IsDefinable L (S1 J) := def_inter1 (H5.def_cls hmul i) (def_compl1 hNd)
  let Bad : Set G := {r | r ∈ J ∧ ¬ ∃ z, Third i a r z}
  have hBad : IsDefinable L (S1 Bad) := by
    have h1 : IsDefinable L (S1 {r : G | ∃ z, Third i a r z}) :=
      def_congr (def_subst (F := fun z : Fin 1 → G => ![a, z 0])
        (Fin.forall_fin_two.2 ⟨DF.const a, DF.coord 0⟩) (def_third hmul i)) fun _ => Iff.rfl
    exact def_inter1 hJd (def_compl1 h1)
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hC
  have hclsd := H5.def_cls (L := L) hmul i
  obtain ⟨s, hs⟩ := exists_rank_eq R hclsd ⟨fun _ => i, 1, by group⟩
  have hNr := H5.rank_cls R hmul hC hti hfin hcomm hi hi1
  have hJr := H5.rank_cls_sdiff R hmul hG hproper hC hinf hti hfin hcomm hi hi1 hi2
  have hlt : R.rank (S1 Bad) < R.rank (S1 (H5.cls i)) := by
    have hle : R.rank (S1 Bad) ≤ R.rank (S1 (H5.cls i)) :=
      rank_mono R hBad hclsd fun x hx => hx.1.1
    refine lt_of_le_of_ne hle fun heq => ?_
    let Q : Set (Fin 2 → G) := {z | z 0 ∈ C ∧ z 1 ∈ Bad}
    have hQ : IsDefinable L Q := (DF.mem (DF.coord 0) hC).inter (DF.mem (DF.coord 1) hBad)
    have hF1 : DefFun L (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * (a * z 1) * (z 0)⁻¹) :=
      DF.defFun fun _ => DF.mul hmul (DF.mul hmul (DF.coord 0)
        (DF.mul hmul (DF.const a) (DF.coord 1))) (DF.inv hmul (DF.coord 0))
    have hda : ∀ d ∈ C, d * a * d⁻¹ = d ^ 2 * a := by
      intro d hd
      have h1 := D.a_mul (C.inv_mem hd)
      rw [mul_assoc, h1, inv_inv, ← mul_assoc, pow_two]
    have hQr : R.rank Q = R.rank (S1 (C : Set G)) + R.rank (S1 Bad) := by
      have hne : (S1 Bad).Nonempty := (zero_le_rank_iff R hBad).1 (by
        rw [heq, hs]; exact_mod_cast Nat.zero_le s)
      have h1 := rank_eq_image_add R (def_proj (L := L) (0 : Fin 2)) hQ s ?_
      · have e : (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) '' Q = S1 (C : Set G) := by
          obtain ⟨r, hr⟩ := hne
          ext b
          constructor
          · rintro ⟨z, hz, rfl⟩; exact hz.1
          · intro hb
            exact ⟨![b 0, r 0], ⟨hb, hr⟩, by funext j; rw [Subsingleton.elim j 0]; rfl⟩
        rw [h1, e, heq, hs]
      · rintro _ ⟨z, hz, rfl⟩
        rw [(rank_fiber_two (R := R) hQ _).2, ← hs, ← heq]
        congr 1
        ext y
        exact ⟨fun h => h.2, fun h => ⟨hz.1, h⟩⟩
    have himd := def_image hF1 hQ
    have hfib : ∀ b, {z | z ∈ Q ∧ (fun _ : Fin 1 => z 0 * (a * z 1) * (z 0)⁻¹) = b}.Finite := by
      intro b
      by_cases hw : ∃ w, w ∈ Q ∧ (fun _ : Fin 1 => w 0 * (a * w 1) * (w 0)⁻¹) = b
      · obtain ⟨w, hw, hwb⟩ := hw
        refine (Set.toFinite {w, ![i * w 0, (i * w 0)⁻¹ * (w 0 * w 1 * (w 0)⁻¹) *
          (i * w 0)]}).subset ?_
        rintro z ⟨hz, hzb⟩
        have h1 : z 0 * (a * z 1) * (z 0)⁻¹ = w 0 * (a * w 1) * (w 0)⁻¹ :=
          congrFun (hzb.trans hwb.symm) 0
        have h2 : ∀ z ∈ Q, z 0 * (a * z 1) * (z 0)⁻¹ =
            z 0 ^ 2 * a * (z 0 * z 1 * (z 0)⁻¹) := by
          intro z hz
          rw [← hda _ hz.1]; group
        have hsq : ∀ z ∈ Q, (z 0 * z 1 * (z 0)⁻¹) ^ 2 = 1 := by
          intro z hz
          obtain ⟨u, hu⟩ := hz.2.1.1
          rw [← hu, conj_pow, conj_pow, hi2]; group
        have hzN : z 0 * z 1 * (z 0)⁻¹ ∉ Subgroup.normalizer (C : Set G) := by
          intro h
          have h0 : z 0 ∈ Subgroup.normalizer (C : Set G) := Subgroup.le_normalizer hz.1
          apply hz.2.1.2
          have h3 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h0) h) h0
          have e : (z 0)⁻¹ * (z 0 * z 1 * (z 0)⁻¹) * z 0 = z 1 := by group
          rwa [e] at h3
        rw [h2 z hz, h2 w hw] at h1
        obtain ⟨h3, h4⟩ := H3.mul_injOn_coset_involutions hti D.a_sq D.inv
          (C.pow_mem hz.1 2) (C.pow_mem hw.1 2) (hsq z hz) hzN (hsq w hw) h1
        have h5 : (z 0 * (w 0)⁻¹) ^ 2 = 1 := by
          have e := hcomm _ (C.inv_mem hw.1) _ hz.1
          calc (z 0 * (w 0)⁻¹) ^ 2 = z 0 * ((w 0)⁻¹ * z 0) * (w 0)⁻¹ := by rw [pow_two]; group
            _ = z 0 ^ 2 * (w 0 ^ 2)⁻¹ := by rw [e, pow_two, pow_two]; group
            _ = 1 := by rw [h3, mul_inv_cancel]
        have h6 : z 1 = (z 0)⁻¹ * (w 0 * w 1 * (w 0)⁻¹) * z 0 := by rw [← h4]; group
        rcases D.t_uniq _ (C.mul_mem hz.1 (C.inv_mem hw.1)) h5 with h | h
        · have h7 : z 0 = w 0 := mul_inv_eq_one.1 h
          refine Or.inl (funext (Fin.forall_fin_two.2 ⟨h7, ?_⟩))
          rw [h6, h7]; group
        · have h7 : z 0 = i * w 0 := mul_inv_eq_iff_eq_mul.1 h
          refine Or.inr (funext (Fin.forall_fin_two.2 ⟨h7, ?_⟩))
          rw [h6, h7]; rfl
      · refine Set.finite_empty.subset ?_
        intro z hz
        exact hw ⟨z, hz⟩
    have him := rank_image_of_finite_fibers R hF1 hQ hfib
    let X : Set G := {x | (fun _ : Fin 1 => x) ∈
      (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * (a * z 1) * (z 0)⁻¹) '' Q}
    have hXe : S1 X = (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * (a * z 1) * (z 0)⁻¹) '' Q := by
      ext b
      have : (fun _ : Fin 1 => b 0) = b := funext fun j => by rw [Subsingleton.elim j 0]
      change (fun _ : Fin 1 => b 0) ∈ (fun (z : Fin 2 → G) (_ : Fin 1) =>
        z 0 * (a * z 1) * (z 0)⁻¹) '' Q ↔ _
      rw [this]
    have hXd : IsDefinable L (S1 X) := by rw [hXe]; exact himd
    have hXr : R.rank (S1 X) = R.rank (S1 (Set.univ : Set G)) := by
      rw [hXe, him, hQr, heq, hNr, add_comm]
    have hUd := H5.def_conjUnion hmul (H5.def_sdiff_one hC)
    obtain ⟨x, hx1, hx2⟩ := H5.inter_nonempty_univ R hmul hG hXd hUd hXr
      (H5.rank_conjUnion_C R hmul hC hinf hti hfin)
    obtain ⟨z, ⟨hzC, hzJ, hzB⟩, hzx⟩ := hx1
    have hzx' : z 0 * (a * z 1) * (z 0)⁻¹ = x := congrFun hzx 0
    obtain ⟨g, y, ⟨hy, hy1⟩, hgy⟩ := hx2
    set h := (z 0)⁻¹ * g with hh
    have h1 : a * z 1 = h * y * h⁻¹ := by
      have : a * z 1 = (z 0)⁻¹ * (z 0 * (a * z 1) * (z 0)⁻¹) * z 0 := by group
      rw [this, hzx', ← hgy, hh]; group
    apply hzB
    have ha2 := D.a_sq
    have hr2 : z 1 ^ 2 = 1 := by
      obtain ⟨u, hu⟩ := hzJ.1
      rw [← hu, conj_pow, hi2, mul_one, mul_inv_cancel]
    have h3 : (h⁻¹ * a * h) * (h⁻¹ * z 1 * h) = y := by
      have : (h⁻¹ * a * h) * (h⁻¹ * z 1 * h) = h⁻¹ * (a * z 1) * h := by group
      rw [this, h1]; group
    have hsq : ∀ v : G, v ^ 2 = 1 → (h⁻¹ * v * h) ^ 2 = 1 := by
      intro v hv
      have : (h⁻¹ * v * h) ^ 2 = h⁻¹ * v ^ 2 * h := by rw [pow_two, pow_two]; group
      rw [this, hv]; group
    obtain ⟨h4, h5⟩ := H3.commute_third_involution hti hi hi1 hi2 D.t_uniq (hsq a ha2)
      (hsq _ hr2) (by rw [h3]; exact hy) (by rw [h3]; exact hy1)
    have e : ∀ v : G, h * (h⁻¹ * v * h) * h⁻¹ = v := by intro v; group
    have haN : a ∈ Subgroup.normalizer (C : Set G) := H3.inverter_mem_normalizer ha2 D.inv
    have hne : i ≠ h⁻¹ * a * h ∧ i ≠ h⁻¹ * z 1 * h := by
      constructor
      · intro h8
        rw [← h8] at h3
        have h9 : h⁻¹ * z 1 * h ∈ C := (C.mul_mem_cancel_left hi).1 (by rw [h3]; exact hy)
        rcases D.t_uniq _ h9 (hsq _ hr2) with h10 | h10
        · apply hzJ.2
          have : z 1 = 1 := by rw [← e (z 1), h10]; group
          rw [this]; exact Subgroup.one_mem _
        · rw [h10, ← pow_two, hi2] at h3
          exact hy1 h3.symm
      · intro h8
        rw [← h8] at h3
        have h9 : h⁻¹ * a * h ∈ C := (C.mul_mem_cancel_right hi).1 (by rw [h3]; exact hy)
        rcases D.t_uniq _ h9 (hsq _ ha2) with h10 | h10
        · apply D.a_not_mem
          have : a = 1 := by rw [← e a, h10]; group
          rw [this]; exact C.one_mem
        · rw [h10, ← pow_two, hi2] at h3
          exact hy1 h3.symm
    have h6 : Third i (h⁻¹ * a * h) (h⁻¹ * z 1 * h) i :=
      ⟨⟨1, by group⟩, ⟨h4, hne.1⟩, ⟨h5, hne.2⟩⟩
    have h7 := h6.conj h
    rw [e, e] at h7
    exact ⟨_, h7⟩
  have hpre := fun {A : Set G} (hA : IsDefinable L (S1 A)) (hAi : A ⊆ H5.cls i) =>
    H5.rank_conj_preimage R hmul hC hti hfin hcomm hi hi1 hA hAi
  have hA1 : Gen R {g : G | g * i * g⁻¹ ∈ J} :=
    gen_of_rank hmul hG (H5.def_conj_preimage hmul i hJd) (by
      rw [hpre hJd fun x hx => hx.1, hJr, hNr])
  have hA2 : Gen R {g : G | g * i * g⁻¹ ∈ Bad}ᶜ := by
    refine ⟨def_compl1 (H5.def_conj_preimage hmul i hBad), ?_⟩
    rw [compl_compl, hpre hBad fun x hx => hx.1.1, hNr, hc]
    rw [hs] at hlt ⊢
    rcases hb : R.rank (S1 Bad) with _ | b
    · exact WithBot.bot_lt_coe (s + c)
    · rw [hb] at hlt
      have h1 : b < s := WithBot.coe_lt_coe.1 hlt
      exact WithBot.coe_lt_coe.2 (Nat.add_lt_add_right h1 c)
  have hd3 : ∀ k : G, IsDefinable L (S1 {g : G | ∃ z, Third i k (g * i * g⁻¹) z}) := fun k =>
    def_congr (def_subst (F := fun z : Fin 1 → G => ![k, z 0 * i * (z 0)⁻¹])
      (Fin.forall_fin_two.2 ⟨DF.const k, DF.mul hmul (DF.mul hmul (DF.coord 0) (DF.const i))
        (DF.inv hmul (DF.coord 0))⟩) (def_third hmul i)) fun _ => Iff.rfl
  have hA3 : Gen R {g : G | ∃ z, Third i a (g * i * g⁻¹) z} :=
    (hA1.inter hA2).mono (hd3 a) fun g hg => by
      by_contra hcon
      exact hg.2 ⟨hg.1, hcon⟩
  obtain ⟨u, hu⟩ := D.coset 1 C.one_mem
  rw [one_mul] at hu
  refine (hA3.lmul hmul u).mono (hd3 i) ?_
  rintro g ⟨z, hz⟩
  have h1 := hz.conj u⁻¹
  refine ⟨u⁻¹ * z * u⁻¹⁻¹, ?_⟩
  · have e1 : u⁻¹ * a * u⁻¹⁻¹ = i := by rw [hu]; group
    have e2 : u⁻¹ * (u * g * i * (u * g)⁻¹) * u⁻¹⁻¹ = g * i * g⁻¹ := by group
    rwa [e1, e2] at h1
end H8
namespace MacAlg
open Module Polynomial IntermediateField
universe u
def Mac (F : Type u) [Field F] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L],
    (∀ n : ℕ, 0 < n → Function.Surjective (fun x : L => x ^ n)) ∧
      ∀ p : ℕ, p.Prime → CharP L p → Function.Surjective (fun x : L => x ^ p - x)
lemma Mac.up {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (h : Mac F) : Mac E := by
  intro L _ _ _
  let _ : Algebra F L := ((algebraMap E L).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional F L := FiniteDimensional.trans F E L
  exact h L
lemma no_AS {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (p : ℕ) (hp : p.Prime) [CharP F p]
    (hsurj : Function.Surjective (fun x : F => x ^ p - x)) (hd : finrank F L = p) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : CharP (Module.End F L) p :=
    charP_of_injective_algebraMap (algebraMap F (Module.End F L)).injective p
  have hcard : Nat.card (L ≃ₐ[F] L) = p := by rw [IsGalois.card_aut_eq_finrank, hd]
  have : Nontrivial (L ≃ₐ[F] L) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]; exact hp.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L ≃ₐ[F] L)
  have hσp : σ ^ p = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hfix : ∀ x : L, σ x = x → ∃ c : F, algebraMap F L c = x := by
    intro x hx
    have := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).2 (by
      intro τ
      obtain ⟨k, rfl⟩ := mem_powers_of_prime_card hcard hσ (g' := τ)
      show (σ ^ k) x = x
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih])
    exact this
  let N : Module.End F L := σ.toLinearMap - 1
  have hN : ∀ x, N x = σ x - x := fun x => rfl
  have hσk : ∀ k : ℕ, ∀ x, ((σ.toLinearMap : Module.End F L) ^ k) x = (σ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, ih]; rfl
  have hNp : N ^ p = 0 := by
    have h1 : N ^ p = (σ.toLinearMap : Module.End F L) ^ p - 1 ^ p :=
      sub_pow_char_of_commute _ (Commute.one_right _)
    rw [h1, one_pow]
    ext x
    rw [LinearMap.sub_apply, hσk, hσp]; simp
  obtain ⟨y, hy1, hy2⟩ : ∃ y, N y ≠ 0 ∧ N (N y) = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ k : ℕ, ∀ y, N y ≠ 0 → (N ^ k) (N y) ≠ 0 := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih => intro y hy; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hcon y hy)
    apply hσ
    ext x
    by_contra hx
    have h2 : N x ≠ 0 := by rw [hN]; exact sub_ne_zero.2 hx
    apply h1 p x h2
    rw [hNp]; rfl
  have hy3 : σ (N y) = N y := by rw [hN (N y)] at hy2; exact sub_eq_zero.1 hy2
  let a : L := y / N y
  have ha : σ a = a + 1 := by
    show σ (y / N y) = y / N y + 1
    rw [map_div₀, hy3]
    have : σ y = y + N y := by rw [hN]; ring
    rw [this, add_div, div_self hy1]
  obtain ⟨b, hb⟩ := hfix (a ^ p - a) (by
    rw [map_sub, map_pow, ha, add_pow_char, one_pow]; ring)
  obtain ⟨c, hc⟩ := hsurj b
  have hc' : c ^ p - c = b := hc
  have ht : (a - algebraMap F L c) ^ p = a - algebraMap F L c := by
    rw [sub_pow_char, ← map_pow]
    have : algebraMap F L (c ^ p) = algebraMap F L c + (a ^ p - a) := by
      rw [← hb, ← hc', map_sub]; ring
    rw [this]; ring
  have h3 := (Subfield.mem_bot_iff_pow_eq_self L p).2 ht
  have h4 : a - algebraMap F L c ∈ (algebraMap F L).fieldRange :=
    (bot_le : (⊥ : Subfield L) ≤ _) h3
  obtain ⟨d, hd'⟩ := h4
  have h5 : σ (a - algebraMap F L c) = a - algebraMap F L c := by
    rw [← hd']; exact σ.commutes d
  rw [map_sub, ha, σ.commutes] at h5
  have : (1 : L) = 0 := by linear_combination h5
  exact one_ne_zero this
lemma surj_of_finrank_one {F L : Type u} [Field F] [Field L] [Algebra F L]
    (h : finrank F L = 1) (x : L) : ∃ c : F, algebraMap F L c = x := by
  have h1 := Subalgebra.bot_eq_top_of_finrank_eq_one h
  have h2 : x ∈ (⊥ : Subalgebra F L) := by rw [h1]; trivial
  exact Algebra.mem_bot.1 h2
lemma no_Kummer {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (q : ℕ) (hq : q.Prime) (z : F) (hz : IsPrimitiveRoot z q)
    (hsurj : Function.Surjective (fun x : F => x ^ q)) (hd : finrank F L = q) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic (L ≃ₐ[F] L) :=
    isCyclic_of_prime_card (p := q) (by rw [IsGalois.card_aut_eq_finrank, hd])
  obtain ⟨x, ⟨c, hc⟩, hx⟩ := exists_root_adjoin_eq_top_of_isCyclic F L
    ⟨z, by rw [hd]; exact (mem_primitiveRoots hq.pos).2 hz⟩
  rw [hd] at hc
  obtain ⟨d, hd'⟩ := hsurj c
  have hd2 : d ^ q = c := hd'
  have hxF : x ∈ (⊥ : IntermediateField F L) := by
    rw [IntermediateField.mem_bot]
    by_cases h0 : d = 0
    · refine ⟨0, ?_⟩
      rw [← hd2, h0, zero_pow hq.ne_zero, map_zero] at hc
      rw [map_zero]
      exact (pow_eq_zero_iff hq.ne_zero).1 hc.symm |>.symm
    · have h0' : algebraMap F L d ≠ 0 := by simpa using h0
      have h1 : (x / algebraMap F L d) ^ q = 1 := by
        rw [div_pow, ← hc, ← hd2, map_pow, div_self (pow_ne_zero _ h0')]
      have : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨i, -, hi⟩ :=
        (hz.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one h1
      refine ⟨z ^ i * d, ?_⟩
      rw [map_mul, map_pow, hi, div_mul_cancel₀ _ h0']
  rw [IntermediateField.adjoin_simple_eq_bot_iff.2 hxF] at hx
  have h3 : finrank F L = 1 := by
    rw [← IntermediateField.finrank_bot' (F := F) (E := L), hx, IntermediateField.finrank_top]
  rw [hd] at h3
  exact hq.one_lt.ne' h3
lemma galois_trivial : ∀ n : ℕ, ∀ (F L : Type u) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L], Mac F → finrank F L = n → n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F L _ _ _ _ _ hF hn
  by_contra hn1
  have hq := Nat.minFac_prime hn1
  have hqd := Nat.minFac_dvd n
  have hnpos : 0 < n := hn ▸ finrank_pos
  rcases (Nat.le_of_dvd hnpos hqd).lt_or_eq with hlt | heq
  · have : Fact n.minFac.Prime := ⟨hq⟩
    obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := L ≃ₐ[F] L) n.minFac
      (by rw [IsGalois.card_aut_eq_finrank, hn]; exact hqd)
    let E := IntermediateField.fixedField (Subgroup.zpowers σ)
    have h1 : finrank E L = n.minFac := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
    exact hq.ne_one (ih _ hlt E L hF.up h1)
  · have hnp : n.Prime := heq ▸ hq
    have : Fact n.Prime := ⟨hnp⟩
    by_cases hc : (n : F) = 0
    · obtain ⟨r, hr⟩ := CharP.exists F
      have h1 : r ∣ n := (CharP.cast_eq_zero_iff F r n).1 hc
      have h2 : r = n := ((Nat.dvd_prime hnp).1 h1).resolve_left (CharP.char_ne_one F r)
      subst h2
      exact no_AS (L := L) r hnp ((hF F).2 r hnp hr) hn
    · have : NeZero (n : F) := ⟨hc⟩
      have : NeZero n := ⟨hnp.ne_zero⟩
      have : IsGalois F (CyclotomicField n F) := IsCyclotomicExtension.isGalois {n} F _
      have : FiniteDimensional F (CyclotomicField n F) :=
        IsCyclotomicExtension.finiteDimensional {n} F _
      have hζ := IsCyclotomicExtension.zeta_spec n F (CyclotomicField n F)
      have h1 : finrank F (CyclotomicField n F) < n := by
        rw [← IsGalois.card_aut_eq_finrank]
        have h2 := Nat.card_le_card_of_injective _ (hζ.autToPow_injective F)
        have h3 : Nat.card (ZMod n)ˣ = n - 1 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units]
        have := hnp.pos
        omega
      have h4 := ih _ h1 F (CyclotomicField n F) hF rfl
      obtain ⟨z, hz⟩ := surj_of_finrank_one h4 (IsCyclotomicExtension.zeta n F (CyclotomicField n F))
      rw [← hz] at hζ
      exact no_Kummer (L := L) n hnp z (hζ.of_map_of_injective (algebraMap F _).injective)
        ((hF F).1 n hnp.pos) hn
theorem isAlgClosed_of_mac {K : Type u} [Field K] (hK : Mac K) : IsAlgClosed K := by
  have : PerfectField K := by
    obtain ⟨p, hp⟩ := ExpChar.exists K
    have : PerfectRing K p :=
      PerfectRing.ofSurjective K p ((hK K).1 p (expChar_pos K p))
    exact PerfectRing.toPerfectField K p
  apply IsAlgClosed.of_exists_root
  intro p _ hirr
  have : IsGalois K p.SplittingField :=
    IsGalois.of_separable_splitting_field (PerfectField.separable_of_irreducible hirr)
  have h1 := galois_trivial _ K p.SplittingField hK rfl
  obtain ⟨x, hx⟩ := (SplittingField.splits p).exists_eval_eq_zero (by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne')
  obtain ⟨c, rfl⟩ := surj_of_finrank_one h1 x
  refine ⟨c, ?_⟩
  rw [eval_map_algebraMap, aeval_algebraMap_apply] at hx
  simpa using hx
end MacAlg
namespace LinEnd
open Matrix Module
section forms
variable {K : Type*} [Field K] {T : Type*} [AddCommGroup T] [Module K T]
def IsHalfTurn (h : T ≃ₗ[K] T) : Prop :=
  h * h = 1 ∧ h ≠ 1 ∧
    finrank K (LinearMap.ker ((h : T →ₗ[K] T) + LinearMap.id)) = 2 ∧
    finrank K (LinearMap.ker ((h : T →ₗ[K] T) - LinearMap.id)) = 1
lemma halfTurn_formula (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K T) 
    (hBn : ∀ x, (∀ y, B y x = 0) → x = 0) (h : T ≃ₗ[K] T) (hh : IsHalfTurn h)
    (hB : ∀ x y, B (h x) (h y) = B x y) :
    ∃ u, B u u ≠ 0 ∧ ∀ x, h x = (2 * B x u / B u u) • u - x := by
  obtain ⟨h1, -, -, h4⟩ := hh
  have hinv : ∀ x, h (h x) = x := fun x => by
    have := congrArg (fun f : T ≃ₗ[K] T => f x) h1
    simpa using this
  obtain ⟨⟨u, hu⟩, hu0, hu1⟩ := finrank_eq_one_iff'.1 h4
  have hu' : h u = u := by
    have := LinearMap.mem_ker.1 hu
    simpa [sub_eq_zero] using this
  have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
  have key : ∀ x, ∃ c : K, c • u = x + h x := by
    intro x
    obtain ⟨c, hc⟩ := hu1 ⟨x + h x, by
      rw [LinearMap.mem_ker]
      simp [hinv, add_comm]⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have key2 : ∀ x (c : K), c • u = x + h x → c * B u u = 2 * B x u := by
    intro x c hc
    have h5 : B (c • u) u = B (x + h x) u := by rw [hc]
    have h6 : B (h x) u = B x u := by
      have := hB x u
      rwa [hu'] at this
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, h6] at h5
    rw [h5]; ring
  have huu : B u u ≠ 0 := by
    intro h0
    apply hu0'
    apply hBn
    intro y
    obtain ⟨c, hc⟩ := key y
    have := key2 y c hc
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h2
  refine ⟨u, huu, fun x => ?_⟩
  obtain ⟨c, hc⟩ := key x
  have : 2 * B x u / B u u = c := by
    rw [← key2 x c hc]; field_simp
  rw [this, hc]; abel
lemma formula_halfTurn (h2 : (2 : K) ≠ 0) (hT : finrank K T = 3) (B : LinearMap.BilinForm K T)
    (hBs : ∀ x y, B x y = B y x) (h : T ≃ₗ[K] T) (u : T) (huu : B u u ≠ 0)
    (hx : ∀ x, h x = (2 * B x u / B u u) • u - x) :
    IsHalfTurn h ∧ ∀ x y, B (h x) (h y) = B x y := by
  have : FiniteDimensional K T := FiniteDimensional.of_finrank_pos (by omega)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at huu
  have hneg : LinearMap.ker ((h : T →ₗ[K] T) + LinearMap.id) = LinearMap.ker (B u) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearEquiv.coe_coe, LinearMap.id_apply, hx,
      sub_add_cancel, smul_eq_zero, hu0, or_false, div_eq_zero_iff, huu, mul_eq_zero, h2, false_or]
    rw [hBs]
  have hfix : LinearMap.ker ((h : T →ₗ[K] T) - LinearMap.id) = K ∙ u := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, hx,
      Submodule.mem_span_singleton]
    constructor
    · intro h3
      refine ⟨B x u / B u u, ?_⟩
      have h4 : (2 : K) • ((B x u / B u u) • u - x) = 0 := by
        rw [← h3, smul_sub, smul_smul, mul_div_assoc, two_smul K x]; abel
      exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left h2)
    · rintro ⟨a, rfl⟩
      have : 2 * B (a • u) u / B u u = 2 * a := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp
      rw [this, mul_smul, two_smul]; abel
  have hf1 : finrank K (LinearMap.ker (B u)) = 2 := by
    have h3 := LinearMap.finrank_range_add_finrank_ker (B u)
    have h4 : LinearMap.range (B u) = ⊤ := by
      apply LinearMap.range_eq_top.2
      apply LinearMap.surjective
      intro h0
      apply huu
      rw [h0]; rfl
    rw [h4, finrank_top, finrank_self, hT] at h3
    omega
  have hf2 : finrank K (K ∙ u) = 1 := finrank_span_singleton hu0
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x
    show h (h x) = x
    rw [hx (h x), hx x]
    have : 2 * B ((2 * B x u / B u u) • u - x) u / B u u = 2 * B x u / B u u := by
      simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp; ring
    rw [this]; abel
  · rintro rfl
    have h5 : LinearMap.ker (((1 : T ≃ₗ[K] T) : T →ₗ[K] T) - LinearMap.id) = ⊤ := by
      ext x; simp
    rw [h5] at hfix
    rw [← hfix, finrank_top] at hf2
    omega
  · rw [hneg, hf1]
  · rw [hfix, hf2]
  · intro x y
    rw [hx x, hx y]
    simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hBs u y]
    field_simp; ring
end forms
section TZ
variable {K : Type*} [Field K]
abbrev TZ (K : Type*) [Field K] : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) K K)
lemma mem_TZ (M : Matrix (Fin 2) (Fin 2) K) : M ∈ TZ K ↔ M 0 0 + M 1 1 = 0 := by
  simp [TZ, Matrix.trace_fin_two]
def coordEquiv (h2 : (2 : K) ≠ 0) (i : K) (hi : i * i = -1) : (Fin 3 → K) ≃ₗ[K] TZ K where
  toFun c := ⟨!![c 0, c 1 + i * c 2; c 1 - i * c 2, -c 0], by rw [mem_TZ]; simp⟩
  map_add' x y := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' r x := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  invFun M := ![M.1 0 0, (M.1 0 1 + M.1 1 0) / 2, (M.1 1 0 - M.1 0 1) * i / 2]
  left_inv c := by
    ext a; fin_cases a
    · simp
    · simp; field_simp; ring
    · simp; field_simp; linear_combination (-2 * c 2) * hi
  right_inv M := by
    have hM := (mem_TZ M.1).1 M.2
    ext a b; fin_cases a <;> fin_cases b
    · simp
    · simp; field_simp; linear_combination (M.1 1 0 - M.1 0 1) * hi
    · simp; field_simp; linear_combination -(M.1 1 0 - M.1 0 1) * hi
    · simp; linear_combination -hM
lemma coordEquiv_trace (h2 : (2 : K) ≠ 0) (i : K) (hi : i * i = -1) (c d : Fin 3 → K) :
    trace ((coordEquiv h2 i hi c).1 * (coordEquiv h2 i hi d).1) =
      2 * (c 0 * d 0 + c 1 * d 1 + c 2 * d 2) := by
  simp [coordEquiv, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-2 * c 2 * d 2) * hi
def conjHom : GL (Fin 2) K →* (TZ K ≃ₗ[K] TZ K) where
  toFun g :=
    { toFun := fun M => ⟨g.1 * M.1 * (g⁻¹).1, by
        have := M.2
        rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at this ⊢
        rw [Matrix.trace_units_conj, this]⟩
      map_add' := fun x y => by ext1; simp [mul_add, add_mul]
      map_smul' := fun r x => by ext1; simp
      invFun := fun M => ⟨(g⁻¹).1 * M.1 * g.1, by
        have := M.2
        rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at this ⊢
        rw [Matrix.trace_units_conj', this]⟩
      left_inv := fun M => by
        ext1
        show (g⁻¹).1 * (g.1 * M.1 * (g⁻¹).1) * g.1 = M.1
        simp only [← mul_assoc, Units.inv_mul, one_mul]
        rw [mul_assoc, Units.inv_mul, mul_one]
      right_inv := fun M => by
        ext1
        show g.1 * ((g⁻¹).1 * M.1 * g.1) * (g⁻¹).1 = M.1
        simp only [← mul_assoc, Units.mul_inv, one_mul]
        rw [mul_assoc, Units.mul_inv, mul_one] }
  map_one' := by
    ext1 M; ext1
    show (1 : GL (Fin 2) K).1 * M.1 * ((1 : GL (Fin 2) K)⁻¹).1 = M.1
    simp
  map_mul' g h := by
    ext1 M; ext1
    show (g * h).1 * M.1 * ((g * h)⁻¹).1 = g.1 * (h.1 * M.1 * (h⁻¹).1) * (g⁻¹).1
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
lemma conjHom_apply (g : GL (Fin 2) K) (M : TZ K) : (conjHom g M).1 = g.1 * M.1 * (g⁻¹).1 := rfl
lemma conj_formula (g : GL (Fin 2) K) (hg : g.1 ∈ TZ K) (x : TZ K) :
    trace (g.1 * g.1) • (conjHom g x).1 =
      (2 * trace (x.1 * g.1)) • g.1 - trace (g.1 * g.1) • x.1 := by
  have key : trace (g.1 * g.1) • (g.1 * x.1) =
      ((2 * trace (x.1 * g.1)) • g.1 - trace (g.1 * g.1) • x.1) * g.1 := by
    have h1 := (mem_TZ g.1).1 hg
    have h2 := (mem_TZ x.1).1 x.2
    have h3 : g.1 1 1 = - g.1 0 0 := by linear_combination h1
    have h4 : x.1 1 1 = - x.1 0 0 := by linear_combination h2
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h3, h4] <;> ring
  rw [conjHom_apply, ← smul_mul_assoc, key, mul_assoc, Units.mul_inv, mul_one]
lemma trace_sq (g : Matrix (Fin 2) (Fin 2) K) (hg : g ∈ TZ K) : trace (g * g) = -2 * g.det := by
  have h1 := (mem_TZ g).1 hg
  have h3 : g 1 1 = - g 0 0 := by linear_combination h1
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h3]
  ring
lemma decomp (g : GL (Fin 2) K) : ∃ N : GL (Fin 2) K, N.1 ∈ TZ K ∧ (g * N).1 ∈ TZ K := by
  have main : ∃ N : Matrix (Fin 2) (Fin 2) K, N.det ≠ 0 ∧ N ∈ TZ K ∧ g.1 * N ∈ TZ K := by
    by_cases hb : g.1 0 1 = 0
    · by_cases hc : g.1 1 0 = 0
      · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], by rw [mem_TZ]; simp, ?_⟩
        rw [mem_TZ]; simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hc]
      · refine ⟨!![1, -(g.1 0 0 - g.1 1 1) / g.1 1 0; 0, -1], by simp [Matrix.det_fin_two],
          by rw [mem_TZ]; simp, ?_⟩
        rw [mem_TZ]; simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring
    · refine ⟨!![1, 0; -(g.1 0 0 - g.1 1 1) / g.1 0 1, -1], by simp [Matrix.det_fin_two],
          by rw [mem_TZ]; simp, ?_⟩
      rw [mem_TZ]; simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring
  obtain ⟨N, h1, h2, h3⟩ := main
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero N h1, h2, h3⟩
lemma ker_conjHom (h2 : (2 : K) ≠ 0) (g : GL (Fin 2) K) :
    conjHom g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) K) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg h
    have h1 : ∀ M ∈ TZ K, g.1 * M = M * g.1 := by
      intro M hM
      have := congrArg (fun f : TZ K ≃ₗ[K] TZ K => (f ⟨M, hM⟩).1) hg
      have h3 : g.1 * M * (g⁻¹).1 = M := this
      calc g.1 * M = g.1 * M * (g⁻¹).1 * g.1 := by rw [mul_assoc, Units.inv_mul, mul_one]
        _ = M * g.1 := by rw [h3]
    have h4 := h1 (h.1 - (trace h.1 / 2) • (1 : Matrix (Fin 2) (Fin 2) K)) (by
      rw [mem_TZ]; simp [Matrix.trace_fin_two]; field_simp; ring)
    ext1
    show h.1 * g.1 = g.1 * h.1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h4
    exact (sub_left_inj.1 h4).symm
  · intro hg
    ext1 M; ext1
    show g.1 * M.1 * (g⁻¹).1 = M.1
    have h1 : ∀ h : GL (Fin 2) K, h.1 * g.1 = g.1 * h.1 := fun h => congrArg Units.val (hg h)
    obtain ⟨z, hz⟩ : ∃ z : K, g.1 = z • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← Subgroup.mem_center_iff, Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
      obtain ⟨u, rfl⟩ := hg
      refine ⟨u, ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have h5 : g.1 * M.1 = M.1 * g.1 := by rw [hz]; simp
    rw [h5, mul_assoc, Units.mul_inv, mul_one]
end TZ
section main
variable {K : Type*} [Field K] {T : Type*} [AddCommGroup T] [Module K T]
lemma exists_isometry [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (hT : finrank K T = 3)
    (B : LinearMap.BilinForm K T) (hBs : B.IsSymm) (hBn : B.Nondegenerate) :
    ∃ e : T ≃ₗ[K] TZ K, ∀ x y, trace ((e x).1 * (e y).1) = B x y := by
  have : FiniteDimensional K T := FiniteDimensional.of_finrank_pos (by omega)
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hBs)
  have hv0 : ∀ k, B (v k) (v k) ≠ 0 := fun k =>
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate (B := B) (v := v) hv hBn k
  have hs : ∀ k, ∃ s : K, s ^ 2 = 2 / B (v k) (v k) := fun k =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose s hs using hs
  have hs0 : ∀ k, s k ≠ 0 := by
    intro k h0
    have := hs k
    rw [h0] at this
    have h3 : 2 / B (v k) (v k) ≠ 0 := div_ne_zero h2 (hv0 k)
    exact h3 (by rw [← this]; simp)
  let w0 : Basis (Fin (finrank K T)) K T := v.unitsSMul (fun k => Units.mk0 (s k) (hs0 k))
  let w : Basis (Fin 3) K T := w0.reindex (finCongr hT)
  have hw : ∀ a b, B (w a) (w b) = if a = b then 2 else 0 := by
    intro a b
    have h5 : ∀ a, w a = s ((finCongr hT).symm a) • v ((finCongr hT).symm a) := by
      intro a
      simp only [w, w0, Basis.reindex_apply, Basis.unitsSMul_apply]
      rfl
    rw [h5, h5]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      have := hs ((finCongr hT).symm a)
      have h6 := hv0 ((finCongr hT).symm a)
      field_simp at this
      linear_combination this
    · have h7 : (finCongr hT).symm a ≠ (finCongr hT).symm b := fun h => hab ((finCongr hT).symm.injective h)
      have h8 : B (v ((finCongr hT).symm a)) (v ((finCongr hT).symm b)) = 0 := hv h7
      rw [h8]; simp
  have hi' : i * i = -1 := by rw [← hi]; ring
  refine ⟨w.equivFun.trans (coordEquiv h2 i hi'), fun x y => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, coordEquiv_trace]
  conv_rhs => rw [← w.sum_equivFun x, ← w.sum_equivFun y]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hw]
  simp
  ring
def rho (e : T ≃ₗ[K] TZ K) : GL (Fin 2) K →* (T ≃ₗ[K] T) where
  toFun g := (e.trans (conjHom g)).trans e.symm
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp
lemma rho_apply (e : T ≃ₗ[K] TZ K) (g : GL (Fin 2) K) (x : T) :
    rho e g x = e.symm (conjHom g (e x)) := rfl
lemma rho_formula (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K T) (e : T ≃ₗ[K] TZ K)
    (he : ∀ x y, trace ((e x).1 * (e y).1) = B x y) (g : GL (Fin 2) K) (u : T)
    (hu : (e u).1 = g.1) :
    B u u ≠ 0 ∧ ∀ x, rho e g x = (2 * B x u / B u u) • u - x := by
  have hg : g.1 ∈ TZ K := hu ▸ (e u).2
  have hd : g.1.det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det g.1).1 g.isUnit
    exact this.ne_zero
  have huu : B u u ≠ 0 := by
    rw [← he, hu, trace_sq _ hg]
    exact mul_ne_zero (neg_ne_zero.2 h2) hd
  refine ⟨huu, fun x => ?_⟩
  rw [rho_apply, LinearEquiv.symm_apply_eq]
  ext1
  have h3 := conj_formula g hg (e x)
  rw [← hu, he, he] at h3
  rw [map_sub, map_smul]
  have h4 : (conjHom g (e x)).1 = (B u u)⁻¹ • (B u u • (conjHom g (e x)).1) := by
    rw [smul_smul, inv_mul_cancel₀ huu, one_smul]
  rw [h4, h3, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ huu, one_smul]
  show _ = (2 * B x u / B u u) • (e u).1 - (e x).1
  rw [div_eq_inv_mul]
theorem pgl_of_halfTurns [IsAlgClosed K] {G : Type*} [Group G] (h2 : (2 : K) ≠ 0)
    (hT : finrank K T = 3) (α : G →* (T ≃ₗ[K] T)) (hα : Function.Injective α)
    (B : LinearMap.BilinForm K T) (hBs : B.IsSymm) (hBn : B.Nondegenerate)
    (hGB : ∀ g x y, B (α g x) (α g y) = B x y) (J : Set G) (hJ : Subgroup.closure J = ⊤)
    (hJh : ∀ j ∈ J, IsHalfTurn (α j))
    (hall : ∀ h : T ≃ₗ[K] T, IsHalfTurn h → (∀ x y, B (h x) (h y) = B x y) → h ∈ α.range) :
    Nonempty (G ≃* Matrix.ProjGenLinGroup (Fin 2) K) := by
  have hsymm : ∀ x y, B x y = B y x := LinearMap.BilinForm.isSymm_def.1 hBs
  obtain ⟨e, he⟩ := exists_isometry h2 hT B hBs hBn
  have hzero : ∀ g : GL (Fin 2) K, g.1 ∈ TZ K → rho e g ∈ α.range := by
    intro g hg
    obtain ⟨h3, h4⟩ := rho_formula h2 B e he g (e.symm ⟨g.1, hg⟩) (by simp)
    obtain ⟨h5, h6⟩ := formula_halfTurn h2 hT B hsymm _ _ h3 h4
    exact hall _ h5 h6
  have hr : α.range = (rho e).range := by
    apply le_antisymm
    · rw [MonoidHom.range_eq_map, ← hJ, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨u, hu, hx⟩ := halfTurn_formula h2 B
        (fun x hx => hBn.1 x (fun y => by rw [hsymm]; exact hx y)) (α j) (hJh j hj) (hGB j)
      have hd : (e u).1.det ≠ 0 := by
        intro h0
        apply hu
        rw [← he, trace_sq _ (e u).2, h0, mul_zero]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (e u).1 hd, ?_⟩
      ext x
      rw [(rho_formula h2 B e he (Matrix.GeneralLinearGroup.mkOfDetNeZero (e u).1 hd) u rfl).2 x, hx x]
    · rintro _ ⟨g, rfl⟩
      obtain ⟨N, h3, h4⟩ := decomp g
      have h5 : g = (g * N) * N⁻¹ := by group
      rw [h5, map_mul, map_inv]
      exact mul_mem (hzero _ h4) (inv_mem (hzero _ h3))
  have hk : (rho e).ker = Subgroup.center (GL (Fin 2) K) := by
    ext g
    rw [MonoidHom.mem_ker, ← ker_conjHom h2]
    constructor
    · intro h
      ext1 M
      have h3 := congrArg (fun f : T ≃ₗ[K] T => e (f (e.symm M))) h
      simpa [rho_apply] using h3
    · intro h
      ext x
      rw [rho_apply, h]; simp
  exact ⟨(MonoidHom.ofInjective hα).trans ((MulEquiv.subgroupCongr hr).trans
    ((QuotientGroup.quotientKerEquivRange (rho e)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hk)))⟩
end main
section trace
variable {K : Type*} [Field K] {T : Type*} [AddCommGroup T] [Module K T]
lemma halfTurn_rankOne (h2 : (2 : K) ≠ 0) (h : T ≃ₗ[K] T) (hh : IsHalfTurn h) :
    ∃ (u : T) (φ : T →ₗ[K] K), φ u ≠ 0 ∧ ∀ x, x + h x = φ x • u := by
  obtain ⟨h1, -, -, h4⟩ := hh
  have hinv : ∀ x, h (h x) = x := fun x => by
    have := congrArg (fun f : T ≃ₗ[K] T => f x) h1
    simpa using this
  obtain ⟨⟨u, hu⟩, hu0, hu1⟩ := finrank_eq_one_iff'.1 h4
  have hu' : h u = u := by
    have := LinearMap.mem_ker.1 hu
    simpa [sub_eq_zero] using this
  have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton K T u)
    (LinearMap.ker_toSpanSingleton K hu0')
  have hψu : ψ u = 1 := by
    have := congrArg (fun f : K →ₗ[K] K => f 1) hψ
    simpa using this
  refine ⟨u, ψ ∘ₗ (LinearMap.id + (h : T →ₗ[K] T)), ?_, fun x => ?_⟩
  · have : (ψ ∘ₗ (LinearMap.id + (h : T →ₗ[K] T))) u = 2 := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, hu', map_add, hψu]
      norm_num
    rw [this]; exact h2
  · obtain ⟨c, hc⟩ := hu1 ⟨x + h x, by
      rw [LinearMap.mem_ker]
      simp [hinv, add_comm]⟩
    have hc' : c • u = x + h x := congrArg Subtype.val hc
    have : (ψ ∘ₗ (LinearMap.id + (h : T →ₗ[K] T))) x = c := by
      show ψ (x + h x) = c
      rw [← hc', map_smul, hψu, smul_eq_mul, mul_one]
    rw [this, hc']
lemma trace_rankOne [FiniteDimensional K T] (φ : T →ₗ[K] K) (u : T) (f : T →ₗ[K] T)
    (hf : ∀ x, f x = φ x • u) : LinearMap.trace K T f = φ u := by
  have : f = dualTensorHom K T T (φ ⊗ₜ[K] u) := by
    ext x; rw [hf, dualTensorHom_apply]
  rw [this, LinearMap.trace_eq_contract_apply, contractLeft_apply]
theorem exists_invariant_form [FiniteDimensional K T] {G : Type*} [Group G] (h2 : (2 : K) ≠ 0)
    (α : G →* (T ≃ₗ[K] T))
    (hirr : ∀ W : Submodule K T, (∀ g, ∀ x ∈ W, α g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (htr : ∀ g, LinearMap.trace K T (α g : T →ₗ[K] T) = LinearMap.trace K T (α g⁻¹ : T →ₗ[K] T))
    (j : G) (hj : IsHalfTurn (α j)) :
    ∃ B : LinearMap.BilinForm K T, B.IsSymm ∧ B.Nondegenerate ∧
      ∀ g x y, B (α g x) (α g y) = B x y := by
  obtain ⟨u, φ, hφu, hφ⟩ := halfTurn_rankOne h2 (α j) hj
  have hu0 : u ≠ 0 := by rintro rfl; simp at hφu
  have hmul : ∀ g h x, α (g * h) x = α g (α h x) := fun g h x => by rw [map_mul]; rfl
  have hjinv : α j⁻¹ = α j := by
    rw [map_inv]; exact inv_eq_of_mul_eq_one_left hj.1
  have hF1 : ∀ g, φ (α g u) = LinearMap.trace K T (α g : T →ₗ[K] T) +
      LinearMap.trace K T (α (g * j) : T →ₗ[K] T) := by
    intro g
    rw [← map_add]
    have h3 := trace_rankOne φ (α g u) ((α g : T →ₗ[K] T) + (α (g * j) : T →ₗ[K] T)) (by
      intro x
      show α g x + α (g * j) x = _
      rw [hmul, ← map_add, hφ, map_smul])
    exact h3.symm
  have hcomm : ∀ g h : G, LinearMap.trace K T (α (g * h) : T →ₗ[K] T) =
      LinearMap.trace K T (α (h * g) : T →ₗ[K] T) := by
    intro g h
    have h3 := LinearMap.trace_mul_comm K (α g : T →ₗ[K] T) (α h : T →ₗ[K] T)
    rw [map_mul, map_mul]
    exact h3
  have hF : ∀ g, φ (α g⁻¹ u) = φ (α g u) := by
    intro g
    rw [hF1, hF1, ← htr g, hcomm g j, htr (j * g), _root_.mul_inv_rev]
    have : α (g⁻¹ * j) = α (g⁻¹ * j⁻¹) := by rw [map_mul, map_mul, hjinv]
    rw [this]
  let P : (G →₀ K) →ₗ[K] T := Finsupp.linearCombination K (fun g => α g u)
  let Q : (G →₀ K) →ₗ[K] (T →ₗ[K] K) :=
    Finsupp.linearCombination K (fun g => φ ∘ₗ (α g⁻¹ : T →ₗ[K] T))
  have hP : ∀ g a, P (Finsupp.single g a) = a • α g u := fun g a =>
    Finsupp.linearCombination_single K a g
  have hQ : ∀ g a x, Q (Finsupp.single g a) x = a * φ (α g⁻¹ x) := fun g a x => by
    have : Q (Finsupp.single g a) = a • (φ ∘ₗ (α g⁻¹ : T →ₗ[K] T)) :=
      Finsupp.linearCombination_single K a g
    rw [this]; rfl
  have hPs : LinearMap.range P = ⊤ := by
    refine (hirr _ ?_).resolve_left ?_
    · rintro g _ ⟨c, rfl⟩
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => rw [map_add, map_add]; exact add_mem hc hd
      | single h a =>
        refine ⟨Finsupp.single (g * h) a, ?_⟩
        rw [hP, hP, map_smul, hmul]
    · intro h0
      have h3 : P (Finsupp.single 1 1) ∈ LinearMap.range P := ⟨_, rfl⟩
      rw [h0, Submodule.mem_bot, hP, one_smul, map_one] at h3
      exact hu0 h3
  have hsym : ∀ c d, Q c (P d) = Q d (P c) := by
    intro c d
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => rw [map_add, map_add, map_add, LinearMap.add_apply, hc, hc']
    | single g a =>
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d d' hd hd' => rw [map_add, map_add, map_add, LinearMap.add_apply, hd, hd']
      | single h b =>
        rw [hP, hP, hQ, hQ, map_smul, map_smul, map_smul, map_smul, ← hmul, ← hmul, ← hF (g⁻¹ * h),
          _root_.mul_inv_rev, inv_inv, smul_eq_mul, smul_eq_mul]
        ring
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective P hPs
  have hs' : ∀ x, P (s x) = x := fun x => LinearMap.congr_fun hs x
  let B : LinearMap.BilinForm K T := Q ∘ₗ s
  have hB : ∀ x y, B x y = Q (s x) y := fun x y => rfl
  have hBs : ∀ x y, B x y = B y x := by
    intro x y
    have := hsym (s x) (s y)
    rwa [hs', hs'] at this
  have hBP : ∀ c y, B (P c) y = Q c y := by
    intro c y
    have h3 := hsym (s (P c)) (s y)
    have h4 := hsym c (s y)
    rw [hs', hs'] at h3
    rw [hs'] at h4
    rw [hB, h3, h4]
  have hBG : ∀ g x y, B (α g x) (α g y) = B x y := by
    intro g x y
    rw [← hs' x]
    generalize s x = c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
    | single h a =>
      have h3 : α g (P (Finsupp.single h a)) = P (Finsupp.single (g * h) a) := by
        rw [hP, hP, map_smul, hmul]
      rw [h3, hBP, hBP, hQ, hQ, ← hmul]
      congr 4
      group
  have hker : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    have h3 : LinearMap.ker B = ⊥ := by
      refine (hirr _ ?_).resolve_right ?_
      · intro g x hx
        rw [LinearMap.mem_ker] at hx ⊢
        ext y
        have h4 : y = α g (α g⁻¹ y) := by rw [← hmul, mul_inv_cancel, map_one]; rfl
        rw [h4, hBG, hx]; rfl
      · intro h0
        have h4 : P (Finsupp.single 1 1) ∈ LinearMap.ker B := by rw [h0]; trivial
        have h5 := LinearMap.congr_fun (LinearMap.mem_ker.1 h4) u
        rw [hBP, hQ, one_mul, inv_one, map_one] at h5
        exact hφu h5
    intro x hx
    have : x ∈ LinearMap.ker B := LinearMap.mem_ker.2 (LinearMap.ext hx)
    rw [h3] at this
    exact (Submodule.mem_bot K).1 this
  exact ⟨B, LinearMap.BilinForm.isSymm_def.2 hBs,
    ⟨hker, fun y hy => hker y (fun x => by rw [hBs]; exact hy x)⟩, hBG⟩
end trace
section final
variable {K : Type*} [Field K] {T : Type*} [AddCommGroup T] [Module K T]
theorem pgl_of_irreducible [IsAlgClosed K] {G : Type*} [Group G] (h2 : (2 : K) ≠ 0)
    (hT : finrank K T = 3) (α : G →* (T ≃ₗ[K] T)) (hα : Function.Injective α)
    (hirr : ∀ W : Submodule K T, (∀ g, ∀ x ∈ W, α g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (htr : ∀ g, LinearMap.trace K T (α g : T →ₗ[K] T) = LinearMap.trace K T (α g⁻¹ : T →ₗ[K] T))
    (J : Set G) (hJ : Subgroup.closure J = ⊤) (hJn : J.Nonempty)
    (hJh : ∀ j ∈ J, IsHalfTurn (α j))
    (hall : ∀ B : LinearMap.BilinForm K T, B.IsSymm → B.Nondegenerate →
      (∀ g x y, B (α g x) (α g y) = B x y) →
      ∀ h : T ≃ₗ[K] T, IsHalfTurn h → (∀ x y, B (h x) (h y) = B x y) → h ∈ α.range) :
    Nonempty (G ≃* Matrix.ProjGenLinGroup (Fin 2) K) := by
  have : FiniteDimensional K T := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨j, hj⟩ := hJn
  obtain ⟨B, hBs, hBn, hBG⟩ := exists_invariant_form h2 α hirr htr j (hJh j hj)
  exact pgl_of_halfTurns h2 hT α hα B hBs hBn hBG J hJ hJh (hall B hBs hBn hBG)
end final
end LinEnd
namespace H10
open FirstOrder RankLib H5 H7
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
def relConj (X : Subgroup G) (Y : Set G) : Set G := {x | ∃ g ∈ X, ∃ y ∈ Y, g * y * g⁻¹ = x}
theorem relConj_image {X : Subgroup G} {Y : Set G} (hYX : Y ⊆ X) :
    (fun (z : Fin 2 → G) (_ : Fin 1) => z 0 * z 1 * (z 0)⁻¹) '' pairs Y (X : Set G) =
      S1 (relConj X Y) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, (X.mul_mem_cancel_right (hYX hz.1)).mp hz.2, z 1, hz.1, rfl⟩
  · rintro ⟨g, hg, y, hy, h⟩
    refine ⟨![g, y], ⟨hy, X.mul_mem hg (hYX hy)⟩, funext fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact h
theorem relConj_sub {X : Subgroup G} {Y : Set G} (hYX : Y ⊆ X) : relConj X Y ⊆ X := by
  rintro _ ⟨g, hg, y, hy, rfl⟩
  exact X.mul_mem (X.mul_mem hg (hYX hy)) (X.inv_mem hg)
theorem def_relConj (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) {Y : Set G} (hYX : Y ⊆ X)
    (hY : IsDefinable L (S1 Y)) : IsDefinable L (S1 (relConj X Y)) := by
  rw [← relConj_image hYX]
  exact def_image (defFun_conj hmul) (def_pairs hmul hY hX)
theorem rank_relConj (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) {Y : Set G} (hYX : Y ⊆ X)
    (hY : IsDefinable L (S1 Y)) {N : Subgroup G} (hN : IsDefinableSubgroup L N)
    (hr : R.rank (S1 (N : Set G)) ≤ R.rank (S1 Y))
    (h : ∀ g ∈ X, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y → g ∈ N) :
    R.rank (S1 (relConj X Y)) = R.rank (S1 (X : Set G)) := by
  have hU := def_relConj hmul hX hYX hY
  have hE := def_pairs hmul hY hX
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hN
  obtain ⟨g, hg⟩ := exists_rank_subgroup R hX
  have hYne : (S1 Y).Nonempty := by
    rw [← zero_le_rank_iff R hY]
    refine le_trans ?_ hr
    rw [hc]
    exact WithBot.coe_le_coe.2 (Nat.zero_le _)
  obtain ⟨d, hd⟩ := exists_rank_eq R hY hYne
  have hUne : (S1 (relConj X Y)).Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    exact ⟨y, 1, X.one_mem, y 0, hy, by group⟩
  obtain ⟨m, hm⟩ := exists_rank_eq R hU hUne
  have hcd : c ≤ d := by
    rw [hc, hd] at hr
    exact WithBot.coe_le_coe.1 hr
  refine le_antisymm (rank_mono R hU hX fun _ hx => relConj_sub hYX hx) ?_
  have key := not_add_le_rank R (defFun_conj hmul) hE m (c + 1)
    (by rw [relConj_image hYX, hm]) ?_
  · rw [rank_pairs R hmul hY hX hg, hd] at key
    rw [hg, hm]
    refine WithBot.coe_le_coe.2 ?_
    by_contra hlt
    apply key
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_natCast,
      ← WithBot.coe_add]
    refine WithBot.coe_le_coe.2 ?_
    have hlt : ¬ g ≤ m := hlt
    change m + (c + 1) ≤ d + g
    omega
  · rintro _ ⟨z, hz, rfl⟩ hle
    have hF := def_fiber (defFun_conj hmul) hE (fun _ => z 0 * z 1 * (z 0)⁻¹)
    have hz0 : z 0 ∈ X := (X.mul_mem_cancel_right (hYX hz.1)).mp hz.2
    rw [← rank_image_of_injOn R (def_proj 0) hF ?_] at hle
    · refine (wb_eq_iff.1 hc).2 (hle.trans ?_)
      rw [← rank_lcoset R hmul (z 0) hN]
      refine rank_mono R (def_image (def_proj 0) hF) (def_lcoset hmul _ hN) ?_
      rintro _ ⟨t, ⟨ht, hte⟩, rfl⟩
      have hte : t 0 * t 1 * (t 0)⁻¹ = z 0 * z 1 * (z 0)⁻¹ := congrFun hte 0
      have ht0 : t 0 ∈ X := (X.mul_mem_cancel_right (hYX ht.1)).mp ht.2
      refine ⟨(z 0)⁻¹ * t 0, h _ (X.mul_mem (X.inv_mem hz0) ht0) (t 1) ht.1 ?_,
        mul_inv_cancel_left _ _⟩
      have e : (z 0)⁻¹ * t 0 * t 1 * ((z 0)⁻¹ * t 0)⁻¹ = z 1 := by
        calc _ = (z 0)⁻¹ * (t 0 * t 1 * (t 0)⁻¹) * z 0 := by group
          _ = z 1 := by rw [hte]; group
      rw [e]
      exact hz.1
    · rintro t ⟨_, h1⟩ t' ⟨_, h2⟩ h0
      have h0 : t 0 = t' 0 := congrFun h0 0
      have h3 : t 0 * t 1 * (t 0)⁻¹ = t' 0 * t' 1 * (t' 0)⁻¹ :=
        (congrFun h1 0).trans (congrFun h2 0).symm
      rw [h0] at h3
      funext i
      fin_cases i
      · exact h0
      · exact mul_left_cancel (mul_right_cancel h3)
theorem sq_inj (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {E E' : Subgroup G}
    (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1)
    (hEd' : IsDefinableSubgroup L E') (hE' : ∀ e ∈ E', e ^ 2 = 1 → e = 1) {y y' : G}
    (hy : y ∈ E) (hy' : y' ∈ E') (hq : y' ^ 2 = y ^ 2) : y = y' := by
  let H := Subgroup.centralizer ({y ^ 2} : Set G)
  let D : Subgroup G := H ⊓ Subgroup.centralizer (H : Set G)
  have hDd : IsDefinableSubgroup L D :=
    def_inf (def_centralizer_singleton hmul _) (def_centralizer R hmul _)
  have hDH : ∀ d ∈ D, ∀ c ∈ H, d * c = c * d := fun d hd c hc =>
    (Subgroup.mem_centralizer_iff.mp hd.2 c hc).symm
  have hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x := fun x hx y hy => hDH x hx y hy.1
  have hyH : y ∈ H := mem_cent_one.mpr ((Commute.refl y).pow_left 2).eq
  have hyH' : y' ∈ H := mem_cent_one.mpr (by rw [← hq]; exact ((Commute.refl y').pow_left 2).eq)
  have hqD : y ^ 2 ∈ D := ⟨mem_cent_one.mpr rfl, Subgroup.mem_centralizer_iff.mpr fun c hc =>
    (mem_cent_one.mp hc).symm⟩
  obtain ⟨k, B, hBD, _, _, htf, hdec, _⟩ := decomp R hmul hDd hD fun T _ hT => hdeg T hT
  have h1 : y ∈ B := mem_div_part R hmul hdeg hEd hE hy rfl hDd hD hqD
    (fun d hd => hDH d hd y hyH) hdec hBD
  have h2 : y' ∈ B := mem_div_part R hmul hdeg hEd' hE' hy' hq hDd hD hqD
    (fun d hd => hDH d hd y' hyH') hdec hBD
  have c : Commute y y' := hD y (hBD h1) y' (hBD h2)
  have h3 : y * y'⁻¹ = 1 := htf _ (B.mul_mem h1 (B.inv_mem h2)) 1 (by
    rw [pow_one, c.inv_right.mul_pow, inv_pow, hq, mul_inv_cancel])
  exact mul_inv_eq_one.mp h3
theorem pow_inj (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {E E' : Subgroup G}
    (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1)
    (hEd' : IsDefinableSubgroup L E') (hE' : ∀ e ∈ E', e ^ 2 = 1 → e = 1) (n : ℕ) :
    ∀ {y y' : G}, y ∈ E → y' ∈ E' → y' ^ (2 ^ n) = y ^ (2 ^ n) → y = y' := by
  induction n with
  | zero => intro y y' _ _ h; simpa using h.symm
  | succ n ih =>
    intro y y' hy hy' h
    rw [pow_succ, pow_mul, pow_mul] at h
    exact ih hy hy' (sq_inj R hmul hdeg hEd hE hEd' hE' (E.pow_mem hy _) (E'.pow_mem hy' _) h).symm
theorem part_unique (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {E E' : Subgroup G}
    (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1)
    (hEd' : IsDefinableSubgroup L E') (hE' : ∀ e ∈ E', e ^ 2 = 1 → e = 1) {s s' y y' : G}
    {n m : ℕ} (hy : y ∈ E) (hy' : y' ∈ E') (hs : s ^ (2 ^ n) = 1) (hs' : s' ^ (2 ^ m) = 1)
    (hsy : s * y = y * s) (hsy' : s' * y' = y' * s') (h : s * y = s' * y') : s = s' := by
  have e1 : s ^ (2 ^ (n + m)) = 1 := by rw [pow_add, pow_mul, hs, one_pow]
  have e2 : s' ^ (2 ^ (n + m)) = 1 := by rw [pow_add, mul_comm, pow_mul, hs', one_pow]
  have hq : y' ^ (2 ^ (n + m)) = y ^ (2 ^ (n + m)) := by
    have h1 := congrArg (fun x => x ^ (2 ^ (n + m))) h
    simp only [(show Commute s y from hsy).mul_pow, (show Commute s' y' from hsy').mul_pow,
      e1, e2, one_mul] at h1
    exact h1.symm
  rw [pow_inj R hmul hdeg hEd hE hEd' hE' (n + m) hy hy' hq] at h
  exact mul_right_cancel h
theorem exists_full (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1) {u : G} (hu : u ∈ X) {n : ℕ} (hn : u ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, u * c ≠ c * u) :
    ∃ E ≤ Subgroup.centralizer ({u} : Set G) ⊓ X, IsDefinableSubgroup L E ∧
      E.relIndex (Subgroup.centralizer ({u} : Set G) ⊓ X) ≠ 0 ∧ (∀ e ∈ E, e ^ 2 = 1 → e = 1) ∧
      IsDefinable L (S1 (relConj X ((fun x => u * x) '' (E : Set G)))) ∧
      relConj X ((fun x => u * x) '' (E : Set G)) ⊆ X ∧
      R.rank (S1 (relConj X ((fun x => u * x) '' (E : Set G)))) = R.rank (S1 (X : Set G)) := by
  have hNd := def_inf (def_centralizer_singleton (L := L) hmul u) hX
  obtain ⟨E, hEN, hEd, hEi, hEc⟩ := exists_connected_component R hmul hNd
  have hEX : E < X := by
    refine lt_of_le_of_ne (hEN.trans inf_le_right) ?_
    rintro rfl
    obtain ⟨c, hc, h⟩ := hnc
    exact h (mem_cent_one.mp (hEN hc).1)
  have hE := hmin E hEX hEd hEc
  have hEs : ∀ e ∈ E, u * e = e * u := fun e he => mem_cent_one.mp (hEN he).1
  have e1 : R.rank (S1 (E : Set G)) =
      R.rank (S1 ((Subgroup.centralizer ({u} : Set G) ⊓ X : Subgroup G) : Set G)) := by
    have : (E.subgroupOf (Subgroup.centralizer ({u} : Set G) ⊓ X)).FiniteIndex := ⟨hEi⟩
    exact rank_eq_of_finiteIndex R hmul hEd hNd hEN
  have hYd := def_lcoset hmul u (S := (E : Set G)) hEd
  have hYX : (fun x => u * x) '' (E : Set G) ⊆ X := by
    rintro _ ⟨y, hy, rfl⟩
    exact X.mul_mem hu (hEX.le hy)
  refine ⟨E, hEN, hEd, hEi, hE, def_relConj hmul hX hYX hYd, relConj_sub hYX,
    rank_relConj R hmul hX hYX hYd hNd
      (e1.symm.trans (rank_lcoset R hmul u (S := (E : Set G)) hEd).symm).le ?_⟩
  rintro g hg _ ⟨y, hy, rfl⟩ ⟨y', hy', h1⟩
  have h1 : u * y' = g * (u * y) * g⁻¹ := h1
  have h2 : u = g * u * g⁻¹ := part_unique R hmul hdeg hEd hE (def_conj_subgroup hmul g hEd)
    (by
      rintro _ ⟨e, he, rfl⟩ h2
      rw [← map_pow] at h2
      have h3 : g * e ^ 2 * g⁻¹ = 1 := h2
      change g * e * g⁻¹ = 1
      rw [hE e he (conj_eq_one_iff.mp h3)]; group) (m := n) hy' ⟨y, hy, rfl⟩ hn
      (by rw [conj_pow, hn]; group) (hEs y' hy') (by
      change g * u * g⁻¹ * (g * y * g⁻¹) = g * y * g⁻¹ * (g * u * g⁻¹)
      calc g * u * g⁻¹ * (g * y * g⁻¹) = g * (u * y) * g⁻¹ := by group
        _ = g * y * g⁻¹ * (g * u * g⁻¹) := by rw [hEs y hy]; group) (by
      change u * y' = g * u * g⁻¹ * (g * y * g⁻¹)
      rw [h1]; group)
  refine ⟨mem_cent_one.mpr ?_, hg⟩
  calc u * g = g * u * g⁻¹ * g := by rw [← h2]
    _ = g * u := by group
theorem conj_two (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1) {u u' : G} (hu : u ∈ X) {n : ℕ} (hn : u ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, u * c ≠ c * u) (hu' : u' ∈ X) {m : ℕ} (hm : u' ^ (2 ^ m) = 1)
    (hnc' : ∃ c ∈ X, u' * c ≠ c * u') : ∃ k ∈ X, k * u * k⁻¹ = u' := by
  obtain ⟨E, hEN, hEd, -, hE, h1, h2, h3⟩ := exists_full R hmul hdeg hX hmin hu hn hnc
  obtain ⟨E', hEN', hEd', -, hE', h1', h2', h3'⟩ := exists_full R hmul hdeg hX hmin hu' hm hnc'
  obtain ⟨z, ⟨g, hg, _, ⟨y, hy, rfl⟩, e1⟩, ⟨g', hg', _, ⟨y', hy', rfl⟩, e2⟩⟩ :=
    inter_nonempty_of_connected R hmul hX hXc h1 h1' h2 h2' h3 h3'
  have e1 : g * (u * y) * g⁻¹ = z := e1
  have e2 : g' * (u' * y') * g'⁻¹ = z := e2
  refine ⟨g'⁻¹ * g, X.mul_mem (X.inv_mem hg') hg, ?_⟩
  have c1 : u * y = y * u := mem_cent_one.mp (hEN hy).1
  have c2 : u' * y' = y' * u' := mem_cent_one.mp (hEN' hy').1
  set k := g'⁻¹ * g with hk
  symm
  refine part_unique R hmul hdeg hEd' hE' (def_conj_subgroup hmul k hEd) (by
      rintro _ ⟨e, he, rfl⟩ h2
      rw [← map_pow] at h2
      have h3 : k * e ^ 2 * k⁻¹ = 1 := h2
      change k * e * k⁻¹ = 1
      rw [hE e he (conj_eq_one_iff.mp h3)]; group) (m := n) hy' ⟨y, hy, rfl⟩ hm
      (by rw [conj_pow, hn]; group) c2 (by
      change k * u * k⁻¹ * (k * y * k⁻¹) = k * y * k⁻¹ * (k * u * k⁻¹)
      calc k * u * k⁻¹ * (k * y * k⁻¹) = k * (u * y) * k⁻¹ := by group
        _ = k * y * k⁻¹ * (k * u * k⁻¹) := by rw [c1]; group) ?_
  change u' * y' = k * u * k⁻¹ * (k * y * k⁻¹)
  calc u' * y' = g'⁻¹ * (g' * (u' * y') * g'⁻¹) * g' := by group
    _ = g'⁻¹ * (g * (u * y) * g⁻¹) * g' := by rw [e1, e2]
    _ = k * u * k⁻¹ * (k * y * k⁻¹) := by rw [hk]; group
def Ay (X : Subgroup G) (y : G) : Subgroup G :=
  X ⊓ Subgroup.centralizer ((Subgroup.centralizer ({y} : Set G) ⊓ X : Subgroup G) : Set G)
theorem mem_Ay {X : Subgroup G} {y a : G} :
    a ∈ Ay X y ↔ a ∈ X ∧ ∀ c ∈ X, y * c = c * y → c * a = a * c := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc h => Subgroup.mem_centralizer_iff.mp h2 c ⟨mem_cent_one.mpr h, hc⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Subgroup.mem_centralizer_iff.mpr fun c hc => h2 c hc.2 (mem_cent_one.mp hc.1)⟩
theorem Ay_comm {X : Subgroup G} {y : G} (hy : y ∈ X) :
    ∀ a ∈ Ay X y, ∀ b ∈ Ay X y, a * b = b * a := by
  intro a ha b hb
  have h1 := (mem_Ay.mp ha).2 y hy rfl
  exact (mem_Ay.mp hb).2 a (mem_Ay.mp ha).1 h1
theorem def_Ay (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (y : G) : IsDefinableSubgroup L (Ay X y) :=
  def_inf hX (def_centralizer R hmul _)
theorem def_mem {S : Set G} (hS : IsDefinable L (S1 S)) {α : Type*} (i : α) :
    (Set.univ : Set G).Definable L {z : α → G | z i ∈ S} :=
  hS.preimage_comp fun _ => i
theorem def_mem_Ay (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) {α : Type*} (i j : α) :
    (Set.univ : Set G).Definable L {z : α → G | z j ∈ Ay X (z i)} := by
  refine def_congr ((def_mem hX j).inter (def_exists (((def_mem hX (Sum.inr 0)).inter
    (def_comm hmul (Sum.inl i) (Sum.inr 0))).inter
      (def_comm hmul (Sum.inr 0) (Sum.inl j)).compl)).compl) fun z => ?_
  change z j ∈ Ay X (z i) ↔ z j ∈ X ∧ ¬ ∃ c : G, (c ∈ X ∧ z i * c = c * z i) ∧ ¬ c * z j = z j * c
  rw [mem_Ay]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨c, ⟨h1, h2⟩, h3⟩
    exact h3 (h c h1 h2)
  · intro h c h1 h2
    by_contra h3
    exact h ⟨c, ⟨h1, h2⟩, h3⟩
theorem def_part (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (N : ℕ) (z : G) :
    IsDefinable L (S1 {y : G | y ∈ X ∧ ∃ a ∈ Ay X y, z * a ^ N = y}) := by
  refine def_congr ((def_mem hX 0).inter (def_exists ((def_mem_Ay hmul hX (Sum.inl 0) (Sum.inr 0)).inter
    (def_exists ((def_pow hmul N (Sum.inl (Sum.inr 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Sum.inr 0)).inter
      (def_lmul hmul z (Sum.inr 0) (Sum.inl (Sum.inl 0)))))))) fun x => ?_
  change (x 0 ∈ X ∧ ∃ a ∈ Ay X (x 0), z * a ^ N = x 0) ↔
    x 0 ∈ X ∧ ∃ a : G, a ∈ Ay X (x 0) ∧ ∃ b : G, a ^ N = b ∧ z * b = x 0
  refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ =>
    ⟨fun h => ⟨_, rfl, h⟩, fun ⟨b, h1, h2⟩ => by rw [h1, h2]⟩
theorem two_part (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (K : ℕ)
    {y : G} (hy : y ∈ X) :
    ∃ v ∈ Ay X y, ∃ a ∈ Ay X y, (∃ n : ℕ, v ^ (2 ^ n) = 1) ∧ v * a ^ (2 ^ K) = y := by
  obtain ⟨k, B, hBA, -, hdiv, -, hdec, -⟩ :=
    decomp R hmul (def_Ay R hmul hX y) (Ay_comm hy) fun T _ hT => hdeg T hT
  have hyA : y ∈ Ay X y := mem_Ay.mpr ⟨hy, fun c _ h => h.symm⟩
  obtain ⟨v, hv, b, hb, h1, h2⟩ := hdec y hyA
  have hd : ∀ m : ℕ, ∀ b ∈ B, ∃ c ∈ B, c ^ (2 ^ m) = b := by
    intro m
    induction m with
    | zero => exact fun b hb => ⟨b, hb, by simp⟩
    | succ m ih =>
      intro b hb
      obtain ⟨c, hc, h⟩ := hdiv b hb
      obtain ⟨d, hd, h'⟩ := ih c hc
      exact ⟨d, hd, by rw [pow_succ, pow_mul, h', h]⟩
  obtain ⟨a, ha, h3⟩ := hd K b hb
  exact ⟨v, hv, a, hBA ha, ⟨k, h1⟩, by rw [h3, h2]⟩
theorem two_part_unique {X : Subgroup G} {K : ℕ}
    (hK : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ^ (2 ^ K) = 1) {y v v' a a' : G} (hy : y ∈ X)
    (hv : v ∈ Ay X y) (hv' : v' ∈ Ay X y) (ha : a ∈ Ay X y) (ha' : a' ∈ Ay X y)
    (h2 : ∃ n : ℕ, v ^ (2 ^ n) = 1) (h2' : ∃ n : ℕ, v' ^ (2 ^ n) = 1)
    (h : v * a ^ (2 ^ K) = v' * a' ^ (2 ^ K)) : v = v' := by
  have hc := Ay_comm hy
  have hAX : ∀ x ∈ Ay X y, x ∈ X := fun x hx => (mem_Ay.mp hx).1
  have c1 : Commute v'⁻¹ v := (show Commute v' v from hc _ hv' _ hv).inv_left
  have c2 : Commute a' a⁻¹ := (show Commute a' a from hc _ ha' _ ha).inv_right
  have h3 : v'⁻¹ * v = (a' * a⁻¹) ^ (2 ^ K) := by
    rw [c2.mul_pow, inv_pow, eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have h4 : (v'⁻¹ * v) ^ (2 ^ K) = 1 := by
    rw [c1.mul_pow, inv_pow, hK v' (hAX _ hv') h2', hK v (hAX _ hv) h2, inv_one, one_mul]
  have h5 : (a' * a⁻¹) ^ (2 ^ K) = 1 := by
    refine hK _ (X.mul_mem (hAX _ ha') (X.inv_mem (hAX _ ha))) ⟨K + K, ?_⟩
    rw [pow_add, pow_mul, ← h3, h4]
  rw [h5] at h3
  exact (inv_mul_eq_one.mp h3).symm
end H10
namespace H11
open FirstOrder RankLib H8
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
omit [Group G] in
theorem rank_sdiff_of_lt (R : MorleyRanking (G := G) L) {A B : Set G}
    (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B))
    (h : R.rank (S1 B) < R.rank (S1 A)) :
    IsDefinable L (S1 (A \ B)) ∧ R.rank (S1 (A \ B)) = R.rank (S1 A) := by
  have hd : IsDefinable L (S1 (A \ B)) := def_inter1 hA (def_compl1 hB)
  refine ⟨hd, le_antisymm (rank_mono R hd hA fun x hx => hx.1) ?_⟩
  have h1 : R.rank (S1 A) ≤ R.rank (S1 (A \ B) ∪ S1 B) :=
    rank_mono R hA (hd.union hB) fun x hx => by
      by_cases hb : x 0 ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hx, hb⟩
  rw [rank_union R hd hB] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)
def Perp (i k : G) : Set G := {r | r ∈ H4.Inv i ∧ r * k = k * r ∧ r ≠ k}
theorem def_perp2 (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L {z : Fin 2 → G | z 1 ∈ Perp i (z 0)} := by
  have h1 := DF.mem (DF.coord (L := L) (1 : Fin 2)) (def_Inv hmul i)
  have h2 : IsDefinable L {z : Fin 2 → G | z 1 * z 0 = z 0 * z 1} :=
    DF.eq (DF.mul hmul (DF.coord 1) (DF.coord 0)) (DF.mul hmul (DF.coord 0) (DF.coord 1))
  have h3 : IsDefinable L {z : Fin 2 → G | z 1 ≠ z 0} :=
    (DF.eq (DF.coord (L := L) (1 : Fin 2)) (DF.coord 0)).compl
  exact h1.inter (h2.inter h3)
theorem def_perp (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i k : G) :
    IsDefinable L (S1 (Perp i k)) :=
  def_left (P := fun k r => r ∈ Perp i k) (def_perp2 hmul i) k
theorem rank_perp (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a i : G} (D : H4.Dih C a i) {k : G}
    (hk : k ∈ H4.Inv i) : R.rank (S1 (Perp i k)) = R.rank (S1 (C : Set G)) := by
  obtain ⟨u, rfl⟩ := hk
  have e : Perp i (u * i * u⁻¹) =
      (fun x => u * x * u⁻¹) '' ((fun x => a * x) '' (C : Set G)) := by
    ext r
    change (r ∈ H4.Inv i ∧ r * (u * i * u⁻¹) = u * i * u⁻¹ * r ∧ r ≠ u * i * u⁻¹) ↔ _
    rw [← D.mem_perp_iff, H4.mem_line]
    constructor
    · intro h
      exact ⟨_, ⟨_, h, rfl⟩, by group⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have e1 : u⁻¹ * ((u * a * u⁻¹)⁻¹ * (u * (a * c) * u⁻¹)) * u = c := by group
      change u⁻¹ * ((u * a * u⁻¹)⁻¹ * (u * (a * c) * u⁻¹)) * u ∈ C
      rw [e1]; exact hc
  rw [e, rank_conj_image R hmul u (def_lcoset hmul a hC), rank_lcoset R hmul a hC]
theorem gen_not_fix (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {i : G} (hi : i ∈ C) (hi1 : i ≠ 1) :
    Gen R {g : G | g * i * g⁻¹ ≠ i} := by
  have hd : IsDefinable L (S1 {g : G | g * i * g⁻¹ = i}) :=
    def_congr (H5.def_conj_preimage hmul i (A := {i})
      (def_congr (def_coord_const 0 i) fun _ => Iff.rfl)) fun _ => Iff.rfl
  refine ⟨def_compl1 hd, ?_⟩
  have e : ({g : G | g * i * g⁻¹ ≠ i}ᶜ : Set G) =
      ((Subgroup.centralizer ({i} : Set G) : Subgroup G) : Set G) := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq, not_not, mul_inv_eq_iff_eq_mul]
    try exact eq_comm
  rw [e, H5.rank_centralizer R hmul hC hti hfin hcomm hi hi1]
  have := rank_lt_of_connected R hmul hC def_top hG hproper
  rwa [Subgroup.coe_top] at this
theorem rank_cls_two (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) {c : ℕ} (hc : R.rank (S1 (C : Set G)) = (c : WithBot ℕ)) :
    R.rank (S1 (H5.cls i)) = ((c + c : ℕ) : WithBot ℕ) := by
  have hi := D.t_mem
  have hi1 := D.t_ne
  have hiI : i ∈ H4.Inv i := ⟨1, by group⟩
  have hsing : IsDefinable L (S1 ({i} : Set G)) :=
    def_congr (def_coord_const 0 i) fun _ => Iff.rfl
  have hsr : R.rank (S1 ({i} : Set G)) = ((0 : ℕ) : WithBot ℕ) := by
    have e : S1 ({i} : Set G) = {fun _ => i} := by
      ext x
      exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h,
        fun h => congrFun h 0⟩
    rw [e]
    exact (rank_eq_zero_iff R (def_singleton _)).2 ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩
  have hc1 : ((0 + 1 : ℕ) : WithBot ℕ) ≤ (c : WithBot ℕ) := by
    rw [← hc]; exact (one_le_rank_iff R hC).2 (H5.infinite_S1 hinf)
  have hQ : IsDefinable L {z : Fin 2 → G | z 1 ∈ Perp i (z 0) \ {i}} :=
    (def_perp2 hmul i).inter (DF.eq (DF.coord (L := L) (1 : Fin 2)) (DF.const i)).compl
  have hfib : ∀ x ∈ Perp i i, R.rank (S1 {y | y ∈ Perp i x \ {i}}) = (c : WithBot ℕ) := by
    intro x hx
    have h1 := rank_perp R hmul hC D hx.1
    refine ((rank_sdiff_of_lt R (def_perp hmul i x) hsing ?_).2.trans h1).trans hc
    rw [h1, hc, hsr]
    refine lt_of_lt_of_le ?_ hc1
    exact_mod_cast Nat.zero_lt_one
  have hT := rank_total (R := R) (Q := fun k r => r ∈ Perp i k \ {i}) hQ (def_perp hmul i i) hfib
  rw [rank_perp R hmul hC D hiI, hc] at hT
  have hTd : IsDefinable L {z : Fin 2 → G | z 0 ∈ Perp i i ∧ z 1 ∈ Perp i (z 0) \ {i}} :=
    (DF.mem (DF.coord 0) (def_perp hmul i i)).inter hQ
  let W : Set G := {r | (∃ z, Third i i r z) ∧ r ∈ H4.Inv i ∧ r ≠ i}
  have himg : (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) ''
      {z : Fin 2 → G | z 0 ∈ Perp i i ∧ z 1 ∈ Perp i (z 0) \ {i}} = S1 W := by
    ext b
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨z 0, h1.1, h1.2, h2.2.1.symm, fun h => h2.2.2 h.symm⟩, h2.1, h3⟩
    · rintro ⟨⟨k, h1, h2, h3, h4⟩, h5, h6⟩
      exact ⟨![k, b 0], ⟨⟨h1, h2⟩, ⟨h5, h3.symm, fun h => h4 h.symm⟩, h6⟩,
        by funext j; rw [Subsingleton.elim j 0]; rfl⟩
  have hinj : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 1)
      {z : Fin 2 → G | z 0 ∈ Perp i i ∧ z 1 ∈ Perp i (z 0) \ {i}} := by
    rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ hzw
    have e1 : z 1 = w 1 := congrFun hzw 0
    rw [← e1] at k2
    have hsq : ∀ {x : G}, x ∈ H4.Inv i → x ^ 2 = 1 := fun h => by rw [pow_two]; exact D.mul_self h
    obtain ⟨u, hu⟩ := h2.1
    have hr : z 1 ∈ C.map (MulAut.conj u).toMonoidHom := by
      rw [H3.mem_map_conj, hu]
      have : u⁻¹ * (u * i * u⁻¹) * u = i := by group
      rw [this]; exact hi
    have hi' : i ∈ C.map (MulAut.conj (1 : G)).toMonoidHom := by
      rw [H3.mem_map_conj]; simpa using hi
    have e0 : z 0 = w 0 := H3.third_involution_unique D.ti D.a_sq D.inv D.cover hi hi1 D.t_uniq
      hi' hi1 D.t_sq hr (D.ne_one h2.1) (hsq h2.1) (fun h => h3 h.symm)
      (D.ne_one h1.1) (hsq h1.1) h1.2.2 (fun h => h2.2.2 h.symm) h1.2.1 h2.2.1.symm
      (D.ne_one k1.1) (hsq k1.1) k1.2.2 (fun h => k2.2.2 h.symm) k1.2.1 k2.2.1.symm
    funext j
    exact (Fin.forall_fin_two (p := fun j => z j = w j)).2 ⟨e0, e1⟩ j
  have hWr := rank_image_of_injOn R (def_proj (L := L) (1 : Fin 2)) hTd hinj
  have hWd := def_image (def_proj (L := L) (1 : Fin 2)) hTd
  rw [himg] at hWr hWd
  have hWc : W ⊆ H5.cls i := fun r hr => hr.2.1.imp fun _ h => h.symm
  have hgen : Gen R {g : G | g * i * g⁻¹ ∈ W} := by
    refine ((gen_third R hmul hG hproper hC hinf hti hfin hcomm hdiv D).inter
      (gen_not_fix R hmul hG hproper hC hti hfin hcomm hi hi1)).mono
      (H5.def_conj_preimage hmul i hWd) ?_
    rintro g ⟨h1, h2⟩
    exact ⟨h1, ⟨g, rfl⟩, h2⟩
  have h1 := H5.rank_conj_preimage R hmul hC hti hfin hcomm hi hi1 hWd hWc
  have h2 := H5.rank_cls R hmul hC hti hfin hcomm hi hi1
  obtain ⟨s, hs⟩ := exists_rank_eq R (H5.def_cls (L := L) hmul i) ⟨fun _ => i, 1, by group⟩
  rw [hgen.rank_eq, h2, hWr, hT, hs, hc] at h1
  rw [hs]
  have h3 : s + c = c + c + c := by exact_mod_cast h1
  exact_mod_cast Nat.add_right_cancel h3
theorem rank_group (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) {c : ℕ} (hc : R.rank (S1 (C : Set G)) = (c : WithBot ℕ)) :
    R.rank (S1 (Set.univ : Set G)) = ((3 * c : ℕ) : WithBot ℕ) := by
  rw [H5.rank_cls R hmul hC hti hfin hcomm D.t_mem D.t_ne,
    rank_cls_two R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc, hc]
  have : c + c + c = 3 * c := by omega
  exact_mod_cast this
def Bright (C : Subgroup G) : Set G := H5.conjUnion ((C : Set G) \ {1})
theorem mem_bright {C : Subgroup G} {x : G} :
    x ∈ Bright C ↔ x ≠ 1 ∧ ∃ k, k⁻¹ * x * k ∈ C := by
  constructor
  · rintro ⟨g, y, ⟨hy, hy1⟩, rfl⟩
    refine ⟨fun h => hy1 (conj_eq_one_iff.1 h), g, ?_⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    rw [this]; exact hy
  · rintro ⟨h1, k, hk⟩
    refine ⟨k, _, ⟨hk, fun h => h1 ?_⟩, by group⟩
    have h2 : k⁻¹ * x * k = 1 := h
    calc x = k * (k⁻¹ * x * k) * k⁻¹ := by group
      _ = 1 := by rw [h2]; group
theorem gen_bright (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) : Gen R (Bright C) :=
  gen_of_rank hmul hG (H5.def_conjUnion hmul (H5.def_sdiff_one hC))
    (H5.rank_conjUnion_C R hmul hC hinf hti hfin)
theorem gen_bright_diff (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) (g : G) :
    Gen R {h : G | g⁻¹ * h ∈ Bright C} :=
  Gen.lmul hmul g⁻¹ (gen_bright R hmul hG hC hinf hti hfin)
theorem def_col (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a i : G} (D : H4.Dih C a i) :
    IsDefinable L {z : Fin 3 → G | D.geo.Col (z 0) (z 1) (z 2)} := by
  have h : ∀ j : Fin 4, IsDefinable L
      {z : Fin 4 → G | (z 3)⁻¹ * ((z 0)⁻¹ * z j) * z 3 ∈ (C : Set G)} := fun j =>
    DF.mem (DF.mul hmul (DF.mul hmul (DF.inv hmul (DF.coord 3))
      (DF.mul hmul (DF.inv hmul (DF.coord 0)) (DF.coord j))) (DF.coord 3)) hC
  exact def_congr (def_ex ((h 1).inter (h 2))) fun _ => D.col_iff
theorem def_col_term (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a i : G} (D : H4.Dih C a i) {m : ℕ}
    {f g h : (Fin m → G) → G} (hf : DF L f) (hg : DF L g) (hh : DF L h) :
    IsDefinable L {z : Fin m → G | D.geo.Col (f z) (g z) (h z)} :=
  def_congr (def_subst (F := fun z : Fin m → G => ![f z, g z, h z])
    (Fin.forall_fin_succ.2 ⟨hf, Fin.forall_fin_two.2 ⟨hg, hh⟩⟩) (def_col hmul hC D))
    fun _ => Iff.rfl
theorem def_par (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a i : G} (D : H4.Dih C a i) :
    IsDefinable L {z : Fin 4 → G | D.geo.Par (H4.Inv i) (z 0) (z 1) (z 2) (z 3)} := by
  have hc : ∀ j k l : Fin 6, IsDefinable L {z : Fin 6 → G | D.geo.Col (z j) (z k) (z l)} :=
    fun j k l => def_col_term hmul hC D (DF.coord j) (DF.coord k) (DF.coord l)
  have hm : ∀ j : Fin 6, IsDefinable L {z : Fin 6 → G | z j ∈ H4.Inv i} := fun j =>
    DF.mem (DF.coord j) (def_Inv hmul i)
  refine def_congr (def_ex (def_ex (((hm 4).inter (hm 5)).inter
    (((hc 0 1 4).inter (hc 2 3 4)).inter ((hc 0 2 5).inter (hc 1 3 5)))))) fun z => ?_
  constructor
  · rintro ⟨e, he, f, hf, h1, h2, h3, h4⟩
    exact ⟨e, f, ⟨he, hf⟩, ⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨e, f, ⟨he, hf⟩, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨e, he, f, hf, h1, h2, h3, h4⟩
theorem line_eq_image (C : Subgroup G) (x k : G) :
    H4.line C x k = (fun y => x * y) '' ((fun y => k * y * k⁻¹) '' (C : Set G)) := by
  ext y
  rw [H4.mem_line]
  constructor
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, by group⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have : k⁻¹ * (x⁻¹ * (x * (k * c * k⁻¹))) * k = c := by group
    change k⁻¹ * (x⁻¹ * (x * (k * c * k⁻¹))) * k ∈ C
    rw [this]; exact hc
theorem rank_line (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (x k : G) :
    IsDefinable L (S1 (H4.line C x k)) ∧
      R.rank (S1 (H4.line C x k)) = R.rank (S1 (C : Set G)) := by
  rw [line_eq_image]
  exact ⟨def_lcoset hmul x (def_conj_image hmul k hC),
    (rank_lcoset R hmul x (def_conj_image hmul k hC)).trans (rank_conj_image R hmul k hC)⟩
theorem rank_plane (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i g : G) :
    IsDefinable L (S1 (H4.plane i g)) ∧
      R.rank (S1 (H4.plane i g)) = R.rank (S1 (H5.cls i)) := by
  have e : H4.plane i g = (fun y => g * y) '' H5.cls i := by
    ext y
    rw [H4.mem_plane]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨g⁻¹ * y, ⟨u, hu.symm⟩, by group⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, by group⟩
  rw [e]
  exact ⟨def_lcoset hmul g (H5.def_cls hmul i), rank_lcoset R hmul g (H5.def_cls hmul i)⟩
theorem def_plane2 (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (i : G) :
    IsDefinable L {z : Fin 2 → G | z 1 ∈ H4.plane i (z 0)} :=
  DF.mem (DF.mul hmul (DF.inv hmul (DF.coord 0)) (DF.coord 1)) (def_Inv hmul i)
theorem gen_plane (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) {p q k : G} (hpq : p ≠ q) (hk : k⁻¹ * (p⁻¹ * q) * k ∈ C) :
    Gen R {x : G | (∃! g, p ∈ H4.plane i g ∧ q ∈ H4.plane i g ∧ x ∈ H4.plane i g) ∧
      x ∉ H4.line C p k} := by
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hC
  have hcl := rank_cls_two R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc
  have hG3 := rank_group R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc
  have hc1 : ((0 + 1 : ℕ) : WithBot ℕ) ≤ (c : WithBot ℕ) := by
    rw [← hc]; exact (one_le_rank_iff R hC).2 (H5.infinite_S1 hinf)
  have hc1' : 0 + 1 ≤ c := by exact_mod_cast hc1
  have hpl : p ∈ H4.line C p k := H4.line_self C p k
  have hql : q ∈ H4.line C p k := H4.mem_line.2 hk
  have huniq : ∀ {x g h : G}, x ∉ H4.line C p k →
      (p ∈ H4.plane i g ∧ q ∈ H4.plane i g ∧ x ∈ H4.plane i g) →
      (p ∈ H4.plane i h ∧ q ∈ H4.plane i h ∧ x ∈ H4.plane i h) → g = h := by
    intro x g h hx hg hh
    exact D.plane_inj (H4.Geo.plane_unique (S := D.geo) (l := H4.line C p k) ⟨g, rfl⟩ ⟨h, rfl⟩
      ⟨p, k, rfl⟩ hpq hpl hql hx hg.1 hg.2.1 hg.2.2 hh.1 hh.2.1 hh.2.2)
  have hl := rank_line R hmul hC p k
  have hZ := rank_line R hmul hC (p * (k * a * k⁻¹)) k
  have hZm : ∀ g, g ∈ H4.line C (p * (k * a * k⁻¹)) k ↔
      p ∈ H4.plane i g ∧ q ∈ H4.plane i g := by
    intro g
    rw [← D.inter_eq_line hpq hk, Set.mem_inter_iff, D.polar, D.polar (g := q)]
  have hQ : IsDefinable L {z : Fin 2 → G | z 1 ∈ H4.plane i (z 0) \ H4.line C p k} :=
    (def_plane2 hmul i).inter (DF.mem (DF.coord 1) hl.1).compl
  have hfib : ∀ x ∈ H4.line C (p * (k * a * k⁻¹)) k,
      R.rank (S1 {y | y ∈ H4.plane i x \ H4.line C p k}) = ((c + c : ℕ) : WithBot ℕ) := by
    intro x _
    have h1 := rank_plane R hmul i x
    refine ((rank_sdiff_of_lt R h1.1 hl.1 ?_).2.trans h1.2).trans hcl
    rw [h1.2, hcl, hl.2, hc]
    have : c < c + c := by omega
    exact_mod_cast this
  have hT := rank_total (R := R) (Q := fun g x => x ∈ H4.plane i g \ H4.line C p k) hQ hZ.1 hfib
  rw [hZ.2, hc] at hT
  have hTd : IsDefinable L {z : Fin 2 → G | z 0 ∈ H4.line C (p * (k * a * k⁻¹)) k ∧
      z 1 ∈ H4.plane i (z 0) \ H4.line C p k} := (DF.mem (DF.coord 0) hZ.1).inter hQ
  have himg : (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) ''
      {z : Fin 2 → G | z 0 ∈ H4.line C (p * (k * a * k⁻¹)) k ∧
        z 1 ∈ H4.plane i (z 0) \ H4.line C p k} =
      S1 {x : G | (∃! g, p ∈ H4.plane i g ∧ q ∈ H4.plane i g ∧ x ∈ H4.plane i g) ∧
        x ∉ H4.line C p k} := by
    ext b
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      have h4 := (hZm _).1 h1
      exact ⟨⟨z 0, ⟨h4.1, h4.2, h2⟩, fun g hg => huniq h3 hg ⟨h4.1, h4.2, h2⟩⟩, h3⟩
    · rintro ⟨⟨g, hg, _⟩, h3⟩
      exact ⟨![g, b 0], ⟨(hZm g).2 ⟨hg.1, hg.2.1⟩, hg.2.2, h3⟩,
        by funext j; rw [Subsingleton.elim j 0]; rfl⟩
  have hinj : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 1)
      {z : Fin 2 → G | z 0 ∈ H4.line C (p * (k * a * k⁻¹)) k ∧
        z 1 ∈ H4.plane i (z 0) \ H4.line C p k} := by
    rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ hzw
    have e1 : z 1 = w 1 := congrFun hzw 0
    rw [← e1] at k2
    have h4 := (hZm _).1 h1
    have k4 := (hZm _).1 k1
    have e0 : z 0 = w 0 := huniq h3 ⟨h4.1, h4.2, h2⟩ ⟨k4.1, k4.2, k2⟩
    funext j
    exact (Fin.forall_fin_two (p := fun j => z j = w j)).2 ⟨e0, e1⟩ j
  have hWr := rank_image_of_injOn R (def_proj (L := L) (1 : Fin 2)) hTd hinj
  have hWd := def_image (def_proj (L := L) (1 : Fin 2)) hTd
  rw [himg] at hWr hWd
  refine gen_of_rank hmul hG hWd ?_
  rw [hWr, hT, hG3]
  have : c + (c + c) = 3 * c := by omega
  exact_mod_cast this
theorem col_iff_mem_line {C : Subgroup G} {a i : G} (D : H4.Dih C a i) {p q x k : G}
    (hpq : p ≠ q) (hk : k⁻¹ * (p⁻¹ * q) * k ∈ C) :
    D.geo.Col p q x ↔ x ∈ H4.line C p k := by
  constructor
  · rintro ⟨l, hl, h1, h2, h3⟩
    have e : l = H4.line C p k := D.geo.f1 hl ⟨p, k, rfl⟩ hpq h1 h2 (H4.line_self C p k)
      (H4.mem_line.2 hk)
    rw [← e]; exact h3
  · intro h
    exact ⟨_, ⟨p, k, rfl⟩, H4.line_self C p k, H4.mem_line.2 hk, h⟩
def Tri {C : Subgroup G} {a i : G} (D : H4.Dih C a i) (p q x : G) : Prop :=
  (∃ g, p ∈ H4.plane i g ∧ q ∈ H4.plane i g ∧ x ∈ H4.plane i g) ∧ ¬ D.geo.Col p q x
theorem def_tri (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) {a i : G} (D : H4.Dih C a i) :
    IsDefinable L {z : Fin 3 → G | Tri D (z 0) (z 1) (z 2)} := by
  have h : ∀ j : Fin 4, IsDefinable L {z : Fin 4 → G | z j ∈ H4.plane i (z 3)} := fun j =>
    DF.mem (DF.mul hmul (DF.inv hmul (DF.coord 3)) (DF.coord j)) (def_Inv hmul i)
  have h1 : IsDefinable L {z : Fin 3 → G | ∃ g, z 0 ∈ H4.plane i g ∧ z 1 ∈ H4.plane i g ∧
      z 2 ∈ H4.plane i g} :=
    def_congr (def_ex ((h 0).inter ((h 1).inter (h 2)))) fun _ => Iff.rfl
  exact h1.inter (def_col hmul hC D).compl
theorem gen_bright_inv (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) (i : G) :
    Gen R {p : G | Gen R {g : G | (g * i * g⁻¹)⁻¹ * p ∈ Bright C}} := by
  have hB : IsDefinable L (S1 (Bright C)) := H5.def_conjUnion hmul (H5.def_sdiff_one hC)
  have h2 : IsDefinable L {z : Fin 2 → G | (z 0 * i * (z 0)⁻¹)⁻¹ * z 1 ∈ Bright C} :=
    DF.mem (DF.mul hmul (DF.inv hmul (DF.mul hmul (DF.mul hmul (DF.coord 0) (DF.const i))
      (DF.inv hmul (DF.coord 0)))) (DF.coord 1)) hB
  refine gen_swap (P := fun g p => (g * i * g⁻¹)⁻¹ * p ∈ Bright C) hmul hG h2 ?_
  exact Gen.univ.mono (def_gen2 (P := fun g p => (g * i * g⁻¹)⁻¹ * p ∈ Bright C) h2) fun g _ =>
    gen_bright_diff R hmul hG hC hinf hti hfin (g * i * g⁻¹)
theorem gen_not_Inv (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) : Gen R {p : G | p ∉ H4.Inv i} := by
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hC
  have hc1 : ((0 + 1 : ℕ) : WithBot ℕ) ≤ (c : WithBot ℕ) := by
    rw [← hc]; exact (one_le_rank_iff R hC).2 (H5.infinite_S1 hinf)
  have hc1' : 0 + 1 ≤ c := by exact_mod_cast hc1
  refine ⟨def_compl1 (def_Inv hmul i), ?_⟩
  have e : ({p : G | p ∉ H4.Inv i}ᶜ : Set G) = H5.cls i := by
    ext p
    constructor
    · intro h
      exact (not_not.1 h).imp fun _ h => h.symm
    · intro h
      exact not_not.2 (h.imp fun _ h => h.symm)
  rw [e, rank_cls_two R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc,
    rank_group R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc]
  have : c + c < 3 * c := by omega
  exact_mod_cast this
theorem gen_trace (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C) (hinf : Infinite C)
    (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hdiv : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y)
    {a i : G} (D : H4.Dih C a i) {p : G} (hp : p ∉ H4.Inv i)
    (hg : Gen R {g : G | (g * i * g⁻¹)⁻¹ * p ∈ Bright C}) :
    Gen R {q : G | q ≠ p ∧ ∃ e, e ∈ H4.Inv i ∧ D.geo.Col p e q} := by
  obtain ⟨c, hc⟩ := exists_rank_subgroup R hC
  have hc1 : ((0 + 1 : ℕ) : WithBot ℕ) ≤ (c : WithBot ℕ) := by
    rw [← hc]; exact (one_le_rank_iff R hC).2 (H5.infinite_S1 hinf)
  have hB : IsDefinable L (S1 (Bright C)) := H5.def_conjUnion hmul (H5.def_sdiff_one hC)
  let E : Set G := {e | e ∈ H4.Inv i ∧ e⁻¹ * p ∈ Bright C}
  have hE : IsDefinable L (S1 E) := (def_Inv hmul i).inter
    (DF.mem (DF.mul hmul (DF.inv hmul (DF.coord (0 : Fin 1))) (DF.const p)) hB)
  have hEr : R.rank (S1 E) = ((c + c : ℕ) : WithBot ℕ) := by
    have h1 := H5.rank_conj_preimage R hmul hC hti hfin hcomm D.t_mem D.t_ne hE
      (fun r hr => hr.1.imp fun _ h => h.symm)
    have h2 : Gen R {g : G | g * i * g⁻¹ ∈ E} :=
      hg.mono (H5.def_conj_preimage hmul i hE) fun g h => ⟨⟨g, rfl⟩, h⟩
    have hne : (S1 E).Nonempty := by
      obtain ⟨g, h⟩ := h2.nonempty
      exact ⟨fun _ => g * i * g⁻¹, h⟩
    obtain ⟨s, hs⟩ := exists_rank_eq R hE hne
    rw [h2.rank_eq, rank_group R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc, hs, hc] at h1
    rw [hs]
    have h3 : 3 * c = s + c := by exact_mod_cast h1
    have h4 : s = c + c := by omega
    exact_mod_cast h4
  have hsing : IsDefinable L (S1 ({p} : Set G)) :=
    def_congr (def_coord_const 0 p) fun _ => Iff.rfl
  have hsr : R.rank (S1 ({p} : Set G)) = ((0 : ℕ) : WithBot ℕ) := by
    have e : S1 ({p} : Set G) = {fun _ => p} := by
      ext x
      exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h,
        fun h => congrFun h 0⟩
    rw [e]
    exact (rank_eq_zero_iff R (def_singleton _)).2 ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩
  have hQ : IsDefinable L {z : Fin 2 → G | D.geo.Col p (z 0) (z 1) ∧ z 1 ≠ p} :=
    (def_col_term hmul hC D (DF.const p) (DF.coord 0) (DF.coord 1)).inter
      (DF.eq (DF.coord (L := L) (1 : Fin 2)) (DF.const p)).compl
  have hfib : ∀ e ∈ E, R.rank (S1 {q | D.geo.Col p e q ∧ q ≠ p}) = (c : WithBot ℕ) := by
    rintro e ⟨he, hb⟩
    obtain ⟨_, k, hk⟩ := mem_bright.1 hb
    have hpe : p ≠ e := fun h => hp (h ▸ he)
    have hk' : k⁻¹ * (p⁻¹ * e) * k ∈ C := by
      have := C.inv_mem hk
      have e1 : (k⁻¹ * (e⁻¹ * p) * k)⁻¹ = k⁻¹ * (p⁻¹ * e) * k := by group
      rwa [e1] at this
    have e2 : {q | D.geo.Col p e q ∧ q ≠ p} = H4.line C p k \ {p} := by
      ext q
      exact and_congr (col_iff_mem_line D hpe hk') Iff.rfl
    have hl := rank_line R hmul hC p k
    rw [e2]
    refine ((rank_sdiff_of_lt R hl.1 hsing ?_).2.trans hl.2).trans hc
    rw [hl.2, hc, hsr]
    refine lt_of_lt_of_le ?_ hc1
    exact_mod_cast Nat.zero_lt_one
  have hT := rank_total (R := R) (Q := fun e q => D.geo.Col p e q ∧ q ≠ p) hQ hE hfib
  rw [hEr] at hT
  have hTd : IsDefinable L {z : Fin 2 → G | z 0 ∈ E ∧ D.geo.Col p (z 0) (z 1) ∧ z 1 ≠ p} :=
    (DF.mem (DF.coord 0) hE).inter hQ
  have hinj : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 1)
      {z : Fin 2 → G | z 0 ∈ E ∧ D.geo.Col p (z 0) (z 1) ∧ z 1 ≠ p} := by
    rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ hzw
    have e1 : z 1 = w 1 := congrFun hzw 0
    rw [← e1] at k2
    have e0 : z 0 = w 0 := H4.Geo.meet_unique (S := D.geo) (H4.Dih.isPlane_Inv i) hp
      (fun h => h3 h.symm) h1.1 k1.1 h2.swap23 k2.swap23
    funext j
    exact (Fin.forall_fin_two (p := fun j => z j = w j)).2 ⟨e0, e1⟩ j
  have hWr := rank_image_of_injOn R (def_proj (L := L) (1 : Fin 2)) hTd hinj
  have hWd := def_image (def_proj (L := L) (1 : Fin 2)) hTd
  have hd : IsDefinable L (S1 {q : G | q ≠ p ∧ ∃ e, e ∈ H4.Inv i ∧ D.geo.Col p e q}) := by
    have h1 : IsDefinable L {z : Fin 2 → G | z 1 ∈ H4.Inv i ∧ D.geo.Col p (z 1) (z 0)} :=
      (DF.mem (DF.coord 1) (def_Inv hmul i)).inter
        (def_col_term hmul hC D (DF.const p) (DF.coord 1) (DF.coord 0))
    exact (def_compl1 hsing).inter (def_congr (def_ex h1) fun _ => Iff.rfl)
  have himg : (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) ''
      {z : Fin 2 → G | z 0 ∈ E ∧ D.geo.Col p (z 0) (z 1) ∧ z 1 ≠ p} =
      S1 {q : G | q ≠ p ∧ ∃ e, e ∈ E ∧ D.geo.Col p e q} := by
    ext b
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h3, z 0, h1, h2⟩
    · rintro ⟨h3, e, h1, h2⟩
      exact ⟨![e, b 0], ⟨h1, h2, h3⟩, by funext j; rw [Subsingleton.elim j 0]; rfl⟩
  rw [himg] at hWr hWd
  refine (gen_of_rank hmul hG hWd ?_).mono hd fun q hq => ⟨hq.1, hq.2.imp fun _ h => ⟨h.1.1, h.2⟩⟩
  rw [hWr, hT, rank_group R hmul hG hproper hC hinf hti hfin hcomm hdiv D hc]
  have : c + c + c = 3 * c := by omega
  exact_mod_cast this
end H11
namespace H12
open Filter
variable {P : Type*}
structure Adm (F : Filter P) where
  S : Submonoid (Function.End P)
  tend : ∀ f ∈ S, Tendsto (f : P → P) F F
namespace Adm
variable {F : Filter P} (A : Adm F)
def gc : Con A.S where
  r f g := (f.1 : P → P) =ᶠ[F] g.1
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩
  mul' := by
    intro f f' g g' h k
    exact (h.comp_tendsto (A.tend g.1 g.2)).trans (k.fun_comp f'.1)
abbrev Grp := (A.gc.Quotient)ˣ
noncomputable def fn (u : A.Grp) : P → P := (Quotient.out (s := A.gc.toSetoid) u.val).1
theorem fn_mem (u : A.Grp) : (A.fn u : Function.End P) ∈ A.S :=
  (Quotient.out (s := A.gc.toSetoid) u.val).2
theorem fn_tend (u : A.Grp) : Tendsto (A.fn u) F F := A.tend _ (A.fn_mem u)
theorem fn_mk (u : A.Grp) : ((⟨A.fn u, A.fn_mem u⟩ : A.S) : A.gc.Quotient) = u.val :=
  Quotient.out_eq (s := A.gc.toSetoid) u.val
theorem fn_eq_of {u : A.Grp} {f : Function.End P} (hf : f ∈ A.S)
    (h : ((⟨f, hf⟩ : A.S) : A.gc.Quotient) = u.val) : A.fn u =ᶠ[F] f :=
  A.gc.eq.1 ((A.fn_mk u).trans h.symm)
theorem fn_mul (u v : A.Grp) : A.fn (u * v) =ᶠ[F] A.fn u ∘ A.fn v := by
  refine A.fn_eq_of (A.S.mul_mem (A.fn_mem u) (A.fn_mem v)) ?_
  rw [Units.val_mul, ← A.fn_mk u, ← A.fn_mk v]
  rfl
theorem fn_one : A.fn (1 : A.Grp) =ᶠ[F] id := A.fn_eq_of A.S.one_mem rfl
theorem ext_fn {u v : A.Grp} (h : A.fn u =ᶠ[F] A.fn v) : u = v := by
  apply Units.ext
  rw [← A.fn_mk u, ← A.fn_mk v]
  exact A.gc.eq.2 h
theorem fn_inv_right (u : A.Grp) : ∀ᶠ x in F, A.fn u (A.fn u⁻¹ x) = x := by
  have h := (A.fn_mul u u⁻¹).symm
  rw [mul_inv_cancel] at h
  exact (h.trans A.fn_one)
def ofInv (f g : Function.End P) (hf : f ∈ A.S) (hg : g ∈ A.S)
    (h1 : ∀ᶠ x in F, f (g x) = x) (h2 : ∀ᶠ x in F, g (f x) = x) : A.Grp where
  val := ((⟨f, hf⟩ : A.S) : A.gc.Quotient)
  inv := ((⟨g, hg⟩ : A.S) : A.gc.Quotient)
  val_inv := A.gc.eq.2 h1
  inv_val := A.gc.eq.2 h2
theorem fn_ofInv (f g : Function.End P) (hf : f ∈ A.S) (hg : g ∈ A.S)
    (h1 : ∀ᶠ x in F, f (g x) = x) (h2 : ∀ᶠ x in F, g (f x) = x) :
    A.fn (A.ofInv f g hf hg h1 h2) =ᶠ[F] f := A.fn_eq_of hf rfl
def actHom {G : Type*} [Group G] [MulAction G P]
    (h : ∀ g : G, (fun x : P => g • x : Function.End P) ∈ A.S) : G →* A.Grp :=
  MonoidHom.toHomUnits
    { toFun := fun g => ((⟨fun x : P => g • x, h g⟩ : A.S) : A.gc.Quotient)
      map_one' := A.gc.eq.2 (Eventually.of_forall fun x => one_smul G x)
      map_mul' := fun a b => A.gc.eq.2 (Eventually.of_forall fun x => mul_smul a b x) }
theorem fn_actHom {G : Type*} [Group G] [MulAction G P]
    (h : ∀ g : G, (fun x : P => g • x : Function.End P) ∈ A.S) (g : G) :
    A.fn (A.actHom h g) =ᶠ[F] fun x => g • x := A.fn_eq_of (h g) rfl
end Adm
def TP (F : Filter P) (Par : P → P → P → P → Prop) (f : P → P) : Prop :=
  ∀ᶠ x in F, ∀ᶠ y in F, ∀ᶠ q in F, ∀ z, Par x q y z → Par q (f x) z (f y)
structure GenPar (F : Filter P) (Par : P → P → P → P → Prop) : Prop where
  flip : ∀ {p q x y}, Par p q x y → Par q p y x
  swap : ∀ {p q x y}, Par p q x y → Par x y p q
  trans : ∀ {p q x y}, Par p q x y → Par p x q y
  ex : ∀ᶠ a in F, ∀ᶠ b in F, ∀ᶠ q in F, ∃ z, Par a q b z
  uniq : ∀ᶠ a in F, ∀ᶠ b in F, ∀ᶠ q in F, ∀ z w, Par a q b z → Par a q b w → z = w
  uniq' : ∀ᶠ a in F, ∀ᶠ b in F, ∀ᶠ q in F, ∀ w z, Par a q b w → Par a q z w → z = b
  nons : ∀ᶠ a in F, ∀ᶠ b in F, ∀ B ∈ F, ∀ᶠ q in F, ∀ w, Par a q b w → w ∈ B
  tr1 : ∀ᶠ a in F, ∀ᶠ b in F, ∀ᶠ q in F, ∀ᶠ c in F, ∀ y z, Par a q b y → Par b y c z → Par a q c z
  tr2 : ∀ᶠ a in F, ∀ᶠ c in F, ∀ᶠ q in F, ∀ᶠ b in F, ∀ y z, Par a q b y → Par b y c z → Par a q c z
variable {F : Filter P} {Par : P → P → P → P → Prop}
theorem TP.congr {f g : P → P} (h : f =ᶠ[F] g) (hf : TP F Par f) : TP F Par g := by
  filter_upwards [hf, h] with x hx ex
  filter_upwards [hx, h] with y hy ey
  filter_upwards [hy] with q hq z hz
  rw [← ex, ← ey]
  exact hq z hz
theorem TP.one (H : GenPar F Par) : TP F Par id :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => H.flip h
theorem TP.comp (H : GenPar F Par) {f g : P → P} (hgt : Tendsto g F F) (hf : TP F Par f)
    (hg : TP F Par g) : TP F Par (f ∘ g) := by
  filter_upwards [hg, hgt.eventually hf] with x h1 h2
  filter_upwards [h1, hgt.eventually h2] with y h3 h4
  filter_upwards [h3, h4] with q h5 h6 z hz
  exact h6 z (H.flip (h5 z hz))
theorem TP.inv (H : GenPar F Par) {f g : P → P} (hgt : Tendsto g F F) (hf : TP F Par f)
    (hfg : ∀ᶠ x in F, f (g x) = x) : TP F Par g := by
  filter_upwards [hgt.eventually hf, hgt.eventually H.ex, hfg, H.uniq] with x h1 e1 i1 u1
  filter_upwards [hgt.eventually h1, hgt.eventually e1, hfg, u1] with y h2 e2 i2 u2
  filter_upwards [h2, e2, u2] with q h3 e3 u3 z hz
  obtain ⟨w, hw⟩ := e3
  have h4 := h3 w hw
  rw [i1, i2] at h4
  have : w = z := u3 w z (H.flip h4) hz
  subst this
  exact H.flip hw
theorem TP.vec [F.NeBot] (H : GenPar F Par) {f : P → P} (hft : Tendsto f F F) (hf : TP F Par f) :
    ∀ᶠ p in F, ∀ᶠ x in F, ∀ᶠ q in F, ∀ w, Par p q x w → Par p q (f x) (f w) := by
  filter_upwards [H.nons, H.tr1, H.tr2] with p n1 t1 s1
  filter_upwards [n1, t1, hft.eventually s1, hf, H.ex] with x n2 t2 s2 f2 e2
  filter_upwards [n2 _ (f2.and e2), t2, s2] with q n3 t3 s3 w hw
  obtain ⟨f3, e3⟩ := n3 w hw
  obtain ⟨m, f4, ⟨n, hn⟩, t4, s4⟩ := (f3.and (e3.and (t3.and s3))).exists
  have h1 : Par m (f x) n (f w) := f4 n hn
  have h2 : Par p q m n := t4 w n hw (H.trans hn)
  exact s4 n (f w) h2 (H.trans h1)
theorem TP.comm [F.NeBot] (H : GenPar F Par) {f g : P → P} (hft : Tendsto f F F) (hgt : Tendsto g F F)
    (hf : TP F Par f) (hg : TP F Par g) : ∀ᶠ x in F, f (g x) = g (f x) := by
  have A := TP.vec H hft hf
  obtain ⟨p, a1, a2, g1, u1, e1⟩ :=
    (A.and ((hgt.eventually A).and (hg.and ((hgt.eventually H.uniq').and H.ex)))).exists
  filter_upwards [a1, hgt.eventually a2, g1, hft.eventually g1, (hgt.comp hft).eventually u1, e1]
    with x a3 a4 g3 g4 u3 e3
  obtain ⟨q, a5, a6, g5, g6, u5, w, hw⟩ :=
    (a3.and (a4.and (g3.and (g4.and (u3.and e3))))).exists
  have h1 : Par (g p) q (f (g x)) (f w) := a6 w (H.flip (g5 w hw))
  have h2 : Par (g p) q (g (f x)) (f w) := H.flip (g6 (f w) (a5 w hw))
  exact u5 (f w) _ h2 h1
theorem TP.conj {f s t : P → P} (ht : Tendsto t F F) (hst : ∀ x, s (t x) = x)
    (hs : ∀ {p q x y}, Par p q x y → Par (s p) (s q) (s x) (s y))
    (ht' : ∀ {p q x y}, Par p q x y → Par (t p) (t q) (t x) (t y))
    (hf : TP F Par f) : TP F Par (s ∘ f ∘ t) := by
  filter_upwards [ht.eventually hf] with x h1
  filter_upwards [ht.eventually h1] with y h2
  filter_upwards [ht.eventually h2] with q h3 z hz
  have h := hs (h3 (t z) (ht' hz))
  rw [hst, hst] at h
  exact h
namespace Adm
variable (A : Adm F)
def T (H : GenPar F Par) : Subgroup A.Grp where
  carrier := {u | TP F Par (A.fn u)}
  one_mem' := (TP.one H).congr A.fn_one.symm
  mul_mem' := fun {u v} hu hv => (TP.comp H (A.fn_tend v) hu hv).congr (A.fn_mul u v).symm
  inv_mem' := fun {u} hu => TP.inv H (A.fn_tend u⁻¹) hu (A.fn_inv_right u)
theorem mem_T (H : GenPar F Par) {u : A.Grp} : u ∈ A.T H ↔ TP F Par (A.fn u) := Iff.rfl
theorem T_comm [F.NeBot] (H : GenPar F Par) {u v : A.Grp} (hu : u ∈ A.T H) (hv : v ∈ A.T H) :
    u * v = v * u := by
  have h : A.fn u ∘ A.fn v =ᶠ[F] A.fn v ∘ A.fn u := TP.comm H (A.fn_tend u) (A.fn_tend v) hu hv
  exact A.ext_fn (((A.fn_mul u v).trans h).trans (A.fn_mul v u).symm)
theorem T_conj {G : Type*} [Group G] [MulAction G P]
    (h : ∀ g : G, (fun x : P => g • x : Function.End P) ∈ A.S) (H : GenPar F Par)
    (hP : ∀ (g : G) {p q x y}, Par p q x y → Par (g • p) (g • q) (g • x) (g • y))
    (g : G) {u : A.Grp} (hu : u ∈ A.T H) : A.actHom h g * u * (A.actHom h g)⁻¹ ∈ A.T H := by
  rw [← map_inv]
  have hs := A.tend _ (h g⁻¹)
  have h1 : TP F Par ((fun x => g • x) ∘ A.fn u ∘ fun x => g⁻¹ • x) :=
    TP.conj (f := A.fn u) (s := fun x => g • x) (t := fun x => g⁻¹ • x) hs (fun x => smul_inv_smul g x) (hP g) (hP g⁻¹) hu
  refine h1.congr ?_
  have h2 := A.fn_mul (A.actHom h g * u) (A.actHom h g⁻¹)
  filter_upwards [h2, A.fn_actHom h g⁻¹, hs.eventually (A.fn_mul (A.actHom h g) u),
    ((A.fn_tend u).comp hs).eventually (A.fn_actHom h g)] with x e1 e2 e3 e4
  simp only [Function.comp_apply] at *
  rw [e1, e2, e3, e4]
end Adm
end H12
namespace H12
open Filter
variable {P : Type*} {F : Filter P} {Par : P → P → P → P → Prop}
structure GenCol (F : Filter P) (Col : P → P → P → Prop) (I0 : Set P) : Prop where
  refl : ∀ e ∈ I0, ∀ᶠ x in F, Col x e x
  symm : ∀ e ∈ I0, ∀ x y, Col x e y → Col y e x
  trans : ∀ e ∈ I0, ∀ x y z, y ≠ e → Col x e y → Col y e z → Col x e z
  ne : ∀ e ∈ I0, ∀ᶠ x in F, x ≠ e
  sep : ∀ e ∈ I0, ∀ e' ∈ I0, e ≠ e' → ∀ᶠ x in F, ∀ y, Col x e y → Col x e' y → y = x
namespace Adm
variable (A : Adm F) {Col : P → P → P → Prop} {I0 : Set P}
def Te (H : GenPar F Par) (K : GenCol F Col I0) (e : P) (he : e ∈ I0) : Subgroup A.Grp where
  carrier := {u | u ∈ A.T H ∧ ∀ᶠ x in F, Col x e (A.fn u x)}
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    filter_upwards [A.fn_one, K.refl e he] with x h1 h2
    rw [h1]
    exact h2
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨mul_mem hu hv, ?_⟩
    filter_upwards [A.fn_mul u v, hv', (A.fn_tend v).eventually hu', (A.fn_tend v).eventually (K.ne e he)]
      with x h1 h2 h3 h4
    rw [h1]
    exact K.trans e he _ _ _ h4 h2 h3
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨inv_mem hu, ?_⟩
    filter_upwards [(A.fn_tend u⁻¹).eventually hu', A.fn_inv_right u] with x h1 h2
    rw [h2] at h1
    exact K.symm e he _ _ h1
theorem Te_inf (H : GenPar F Par) (K : GenCol F Col I0) {e e' : P} (he : e ∈ I0) (he' : e' ∈ I0)
    (hne : e ≠ e') : A.Te H K e he ⊓ A.Te H K e' he' = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rw [Subgroup.mem_bot]
  apply A.ext_fn
  filter_upwards [h1, h2, K.sep e he e' he' hne, A.fn_one] with x h3 h4 h5 h6
  rw [h6]
  exact h5 _ h3 h4
theorem Te_conj {G : Type*} [Group G] [MulAction G P]
    (h : ∀ g : G, (fun x : P => g • x : Function.End P) ∈ A.S) (H : GenPar F Par) (K : GenCol F Col I0)
    (hP : ∀ (g : G) {p q x y}, Par p q x y → Par (g • p) (g • q) (g • x) (g • y))
    (hC : ∀ (g : G) {x y z}, Col x y z → Col (g • x) (g • y) (g • z))
    (g : G) {e : P} (he : e ∈ I0) (hge : g • e ∈ I0) {u : A.Grp} (hu : u ∈ A.Te H K e he) :
    A.actHom h g * u * (A.actHom h g)⁻¹ ∈ A.Te H K (g • e) hge := by
  refine ⟨A.T_conj h H hP g hu.1, ?_⟩
  rw [← map_inv]
  have hs : Tendsto (fun x : P => g⁻¹ • x) F F := A.tend _ (h g⁻¹)
  have h2 := A.fn_mul (A.actHom h g * u) (A.actHom h g⁻¹)
  filter_upwards [h2, A.fn_actHom h g⁻¹, hs.eventually (A.fn_mul (A.actHom h g) u),
    ((A.fn_tend u).comp hs).eventually (A.fn_actHom h g), hs.eventually hu.2] with x e1 e2 e3 e4 e5
  simp only [Function.comp_apply] at *
  rw [e1, e2, e3, e4]
  have := hC g e5
  rwa [smul_inv_smul] at this
abbrev commT [F.NeBot] (H : GenPar F Par) : CommGroup (A.T H) :=
  { (inferInstance : Group (A.T H)) with
    mul_comm := fun u v => Subtype.ext (A.T_comm H u.2 v.2) }
end Adm
end H12
namespace H12
open Filter
variable {P : Type*} {F : Filter P} {Par : P → P → P → P → Prop}
def Tr3 (F : Filter P) (Par : P → P → P → P → Prop) : Prop :=
  ∀ᶠ p in F, ∀ᶠ q in F, ∀ᶠ x in F, ∀ᶠ y in F, ∀ᶠ m in F, ∀ u v z,
    Par p q x u → Par p q y v → Par x y m z → Par u v m z
namespace Adm
variable (A : Adm F)
end Adm
end H12
namespace H12
section Ring
variable {V : Type*} [AddCommGroup V] {ι : Type*} (D : ι → AddSubgroup V)
def EE : Subring (AddMonoid.End V) where
  carrier := {a | ∀ i, ∀ t ∈ D i, a t ∈ D i}
  mul_mem' := fun {a b} ha hb i t ht => ha i _ (hb i t ht)
  one_mem' := fun _ _ ht => ht
  add_mem' := fun {a b} ha hb i t ht => (D i).add_mem (ha i t ht) (hb i t ht)
  zero_mem' := fun i _ _ => (D i).zero_mem
  neg_mem' := fun {a} ha i t ht => (D i).neg_mem (ha i t ht)
variable {D}
theorem EE_injective (hsep : ∀ i j, i ≠ j → D i ⊓ D j = ⊥)
    (hcov : ∀ t : V, t ≠ 0 → AddSubgroup.closure {v | ∃ i j, i ≠ j ∧ v ∈ D i ∧ v + t ∈ D j} = ⊤)
    {a : AddMonoid.End V} (ha : a ∈ EE D) (h0 : a ≠ 0) : Function.Injective a := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra hne
  apply h0
  have h1 : AddSubgroup.closure {v | ∃ i j, i ≠ j ∧ v ∈ D i ∧ v + t ∈ D j} ≤ AddMonoidHom.ker a := by
    rw [AddSubgroup.closure_le]
    rintro v ⟨i, j, hij, hi, hj⟩
    have h2 := ha j _ hj
    rw [map_add, ht, add_zero] at h2
    have h3 : a v ∈ D i ⊓ D j := ⟨ha i v hi, h2⟩
    rw [hsep i j hij, AddSubgroup.mem_bot] at h3
    exact h3
  rw [hcov t hne] at h1
  ext v
  exact h1 (AddSubgroup.mem_top v)
noncomputable abbrev EE_divisionRing [Nontrivial V] (h : ∀ a : EE D, IsUnit a ∨ a = 0) :
    DivisionRing (EE D) :=
  haveI : Nontrivial (EE D) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    refine ⟨1, 0, fun h1 => hx ?_⟩
    exact DFunLike.congr_fun (congrArg Subtype.val h1) x
  DivisionRing.ofIsUnitOrEqZero h
theorem EE_finrank [Nontrivial V] (h : ∀ a : EE D, IsUnit a ∨ a = 0)
    (htr : ∀ i, ∀ s ∈ D i, ∀ t ∈ D i, s ≠ 0 → ∃ a : EE D, (a : AddMonoid.End V) s = t)
    (i j k : ι) (hi : D i ≠ ⊥) (hj : D j ≠ ⊥) (hk : D k ≠ ⊥) (hij : D i ⊓ D j = ⊥)
    (hijk : (D i ⊔ D j) ⊓ D k = ⊥) (htop : D i ⊔ D j ⊔ D k = ⊤) :
    letI := EE_divisionRing h
    Module.finrank (EE D) V = 3 := by
  letI := EE_divisionRing h
  obtain ⟨u, hu, hu0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left hi
  obtain ⟨v, hv, hv0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left hj
  obtain ⟨w, hw, hw0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left hk
  have hsm : ∀ (a : EE D) (x : V), a • x = (a : AddMonoid.End V) x := fun _ _ => rfl
  have hz : ∀ (a : EE D) (x : V), x ≠ 0 → a • x = 0 → a = 0 := by
    intro a x hx hax
    exact (smul_eq_zero.1 hax).resolve_right hx
  have li : LinearIndependent (EE D) ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hg
    have m0 : g 0 • u ∈ D i := (g 0).2 i u hu
    have m1 : g 1 • v ∈ D j := (g 1).2 j v hv
    have m2 : g 2 • w ∈ D k := (g 2).2 k w hw
    have m3 : g 2 • w ∈ (D i ⊔ D j) ⊓ D k := by
      refine AddSubgroup.mem_inf.2 ⟨?_, m2⟩
      have : g 2 • w = -(g 0 • u + g 1 • v) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hg
      rw [this]
      exact neg_mem (add_mem (AddSubgroup.mem_sup_left m0) (AddSubgroup.mem_sup_right m1))
    rw [hijk, AddSubgroup.mem_bot] at m3
    rw [m3, add_zero] at hg
    have m4 : g 1 • v ∈ D i ⊓ D j := by
      refine AddSubgroup.mem_inf.2 ⟨?_, m1⟩
      have : g 1 • v = -(g 0 • u) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hg
      rw [this]
      exact neg_mem m0
    rw [hij, AddSubgroup.mem_bot] at m4
    rw [m4, add_zero] at hg
    intro n
    fin_cases n
    · exact hz _ _ hu0 hg
    · exact hz _ _ hv0 m4
    · exact hz _ _ hw0 m3
  have sp : ⊤ ≤ Submodule.span (EE D) (Set.range ![u, v, w]) := by
    intro x _
    have hx : x ∈ D i ⊔ D j ⊔ D k := by rw [htop]; exact AddSubgroup.mem_top x
    obtain ⟨y, hy, z, hz1, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := AddSubgroup.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := htr i u hu y1 hy1 hu0
    obtain ⟨b, rfl⟩ := htr j v hv y2 hy2 hv0
    obtain ⟨c, rfl⟩ := htr k w hw z hz1 hw0
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨2, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk li sp)]
  rfl
end Ring
end H12
namespace H12
open FirstOrder RankLib H8 Filter
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G]
def genF [Nonempty G] (R : MorleyRanking (G := G) L) : Filter G where
  sets := {A | ∃ B, B ⊆ A ∧ Gen R B}
  univ_sets := ⟨Set.univ, subset_rfl, Gen.univ⟩
  sets_of_superset := fun ⟨B, hB, hg⟩ h => ⟨B, hB.trans h, hg⟩
  inter_sets := fun ⟨B, hB, hg⟩ ⟨B', hB', hg'⟩ => ⟨B ∩ B', Set.inter_subset_inter hB hB', hg.inter hg'⟩
variable [Nonempty G] {R : MorleyRanking (G := G) L}
theorem mem_genF {A : Set G} : A ∈ genF R ↔ ∃ B, B ⊆ A ∧ Gen R B := Iff.rfl
instance genF_neBot : (genF R).NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : (∅ : Set G) ∈ genF R := by rw [h]; exact Filter.mem_bot
  obtain ⟨B, hB, hg⟩ := h1
  obtain ⟨x, hx⟩ := hg.nonempty
  exact hB hx
theorem mem_genF_iff {A : Set G} (hA : IsDefinable L (S1 A)) : A ∈ genF R ↔ Gen R A :=
  ⟨fun ⟨_, hB, hg⟩ => hg.mono hA hB, fun h => ⟨A, subset_rfl, h⟩⟩
theorem eventually_two {P : G → G → Prop} (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) :
    (∀ᶠ x in genF R, ∀ᶠ y in genF R, P x y) ↔ Gen R {x | Gen R {y | P x y}} := by
  have h1 : ∀ x, (∀ᶠ y in genF R, P x y) ↔ Gen R {y | P x y} := fun x => mem_genF_iff (def_left hP x)
  have h2 : (∀ᶠ x in genF R, ∀ᶠ y in genF R, P x y) ↔ ∀ᶠ x in genF R, Gen R {y | P x y} :=
    eventually_congr (Eventually.of_forall h1)
  rw [h2]
  exact mem_genF_iff (def_gen2 hP)
theorem eventually_swap [Group G] (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) {P : G → G → Prop}
    (hP : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)}) :
    (∀ᶠ x in genF R, ∀ᶠ y in genF R, P x y) ↔ ∀ᶠ y in genF R, ∀ᶠ x in genF R, P x y := by
  have h3 := eventually_two (R := R) (P := fun y x => P x y) (def_swap hP)
  exact (eventually_two hP).trans ((gen_swap_iff (P := P) hmul hG hP).trans h3.symm)
def defAdm (R : MorleyRanking (G := G) L) : Adm (genF R) where
  S :=
    { carrier := {f | IsDefinable L {z : Fin 2 → G | f (z 0) = z 1} ∧ Tendsto (f : G → G) (genF R) (genF R)}
      one_mem' := ⟨DF.eq (DF.coord 0) (DF.coord 1), tendsto_id⟩
      mul_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        refine ⟨?_, hf'.comp hg'⟩
        have h1 : IsDefinable L {w : Fin 3 → G | g (w 0) = w 2} :=
          def_subst (F := fun w : Fin 3 → G => ![w 0, w 2])
            (Fin.forall_fin_two.2 ⟨DF.coord 0, DF.coord 2⟩) hg
        have h2 : IsDefinable L {w : Fin 3 → G | f (w 2) = w 1} :=
          def_subst (F := fun w : Fin 3 → G => ![w 2, w 1])
            (Fin.forall_fin_two.2 ⟨DF.coord 2, DF.coord 1⟩) hf
        have h3 := def_ex (h1.inter h2)
        have h4 : {z : Fin 2 → G | (f * g) (z 0) = z 1} =
            {b : Fin 2 → G | ∃ y : G, (Fin.snoc b y : Fin (2 + 1) → G) ∈
              {w : Fin 3 → G | g (w 0) = w 2} ∩ {w : Fin 3 → G | f (w 2) = w 1}} := by
          ext z
          constructor
          · intro h
            exact ⟨g (z 0), rfl, h⟩
          · rintro ⟨y, h5, h6⟩
            have h7 : g (z 0) = y := h5
            have h8 : f y = z 1 := h6
            change f (g (z 0)) = z 1
            rw [h7, h8]
        rw [h4]
        exact h3 }
  tend := fun f hf => hf.2
theorem mem_defAdm {f : Function.End G} : f ∈ (defAdm R).S ↔
    IsDefinable L {z : Fin 2 → G | f (z 0) = z 1} ∧ Tendsto (f : G → G) (genF R) (genF R) := Iff.rfl
section Conj
variable [Group G]
theorem conj_mem (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (g : ConjAct G) :
    (fun x : G => g • x : Function.End G) ∈ (defAdm R).S := by
  refine ⟨?_, ?_⟩
  · exact DF.eq (DF.mul hmul (DF.mul hmul (DF.const (ConjAct.ofConjAct g)) (DF.coord 0))
      (DF.inv hmul (DF.const (ConjAct.ofConjAct g)))) (DF.coord 1)
  · rintro U ⟨B, hBU, hB⟩
    exact ⟨_, fun x hx => hBU hx, hB.conj hmul (ConjAct.ofConjAct g)⟩
def conjGerm (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) (R : MorleyRanking (G := G) L) :
    ConjAct G →* (defAdm R).Grp := (defAdm R).actHom (conj_mem hmul)
end Conj
end H12
namespace H10
open FirstOrder RankLib H5 H7
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem no_involution_of_central (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hall : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → ∀ c ∈ X, x * c = c * x) :
    ∀ i ∈ X, i ^ 2 = 1 → i = 1 := by
  intro i hi hi2
  let A : Subgroup G := X ⊓ Subgroup.centralizer (X : Set G)
  have hAd : IsDefinableSubgroup L A := def_inf hX (def_centralizer R hmul _)
  have hAX : ∀ x ∈ A, ∀ c ∈ X, c * x = x * c := fun x hx c hc =>
    Subgroup.mem_centralizer_iff.mp hx.2 c hc
  have hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy => hAX y hy x hx.1
  have hin : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ∈ A := fun x hx h =>
    ⟨hx, Subgroup.mem_centralizer_iff.mpr fun c hc => (hall x hx h c hc).symm⟩
  obtain ⟨k, B, hBA, -, -, -, hdec, huniq⟩ := decomp R hmul hAd hA fun T _ hT => hdeg T hT
  have hK : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ^ (2 ^ k) = 1 := by
    intro x hx h
    have hxA := hin x hx h
    obtain ⟨n, hn⟩ := h
    obtain ⟨v, hv, b, hb, h1, h2⟩ := hdec x hxA
    have h3 := (huniq x hxA v hv 1 B.one_mem b hb n k hn h1 (by rw [mul_one, h2])).1
    rw [h3]; exact h1
  have hfin : {z : G | z ∈ A ∧ z ^ (2 ^ k) = 1}.Finite := finite_pow_torsion hodd hA k
  let P : G → Set G := fun z => {y : G | y ∈ X ∧ ∃ a ∈ Ay X y, z * a ^ (2 ^ k) = y}
  have hPd : ∀ z, IsDefinable L (S1 (P z)) := fun z => def_part hmul hX (2 ^ k) z
  have hcov : S1 (X : Set G) ⊆ ⋃ z ∈ hfin.toFinset, S1 (P z) := by
    intro x hx
    obtain ⟨v, hv, a, ha, h1, h2⟩ := two_part R hmul hdeg hX k (y := x 0) hx
    have hvX := (mem_Ay.mp hv).1
    refine Set.mem_iUnion₂.mpr ⟨v, hfin.mem_toFinset.mpr ⟨hin v hvX h1, hK v hvX h1⟩, hx, a, ha, h2⟩
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hX
  have hle := rank_mono R hX (Set.definable_biUnion_finset hPd hfin.toFinset) hcov
  replace hle := hr.symm.le.trans hle
  obtain ⟨z, hz, hzr⟩ := exists_le_rank_of_biUnion R hfin.toFinset (fun z => S1 (P z)) hPd r hle
  have hzA := (hfin.mem_toFinset.mp hz).1
  have hz2 : ∃ n : ℕ, z ^ (2 ^ n) = 1 := ⟨k, (hfin.mem_toFinset.mp hz).2⟩
  have hPX : P z ⊆ X := fun y hy => hy.1
  have hPr : R.rank (S1 (P z)) = R.rank (S1 (X : Set G)) :=
    le_antisymm (rank_mono R (hPd z) hX fun _ hx => hPX hx) (by rw [hr]; exact hzr)
  have hiA := hin i hi ⟨1, by rw [pow_one]; exact hi2⟩
  obtain ⟨_, ⟨y, ⟨hyX, a, ha, h1⟩, rfl⟩, ⟨-, a', ha', h2⟩⟩ :=
    inter_nonempty_of_connected R hmul hX hXc (def_lcoset hmul i (hPd z)) (hPd z)
      (by rintro _ ⟨y, hy, rfl⟩; exact X.mul_mem hi (hPX hy)) hPX
      ((rank_lcoset R hmul i (hPd z)).trans hPr) hPr
  have h2 : z * a' ^ (2 ^ k) = i * y := h2
  have ha' : a' ∈ Ay X (i * y) := ha'
  have hcen : ∀ x ∈ A, x ∈ Ay X (i * y) := fun x hx =>
    mem_Ay.mpr ⟨hx.1, fun c hc _ => hAX x hx c hc⟩
  have ha1 : a ∈ Ay X (i * y) := by
    refine mem_Ay.mpr ⟨(mem_Ay.mp ha).1, fun c hc h => (mem_Ay.mp ha).2 c hc ?_⟩
    have h3 := hAX i hiA c hc
    refine mul_left_cancel (a := i) ?_
    calc i * (y * c) = i * y * c := by rw [mul_assoc]
      _ = c * i * y := by rw [h, mul_assoc]
      _ = i * (c * y) := by rw [h3, mul_assoc]
  have hizA := A.mul_mem hiA hzA
  have h4 := two_part_unique hK (X.mul_mem hi hyX) (hcen z hzA) (hcen _ hizA) ha' ha1 hz2
    ⟨k + 1, by
      rw [(show Commute i z from hA i hiA z hzA).mul_pow, pow_succ, pow_mul z,
        (hfin.mem_toFinset.mp hz).2, one_pow, mul_one, mul_comm, pow_mul, hi2, one_pow]⟩
    (by rw [h2, mul_assoc, h1])
  exact (mul_eq_right.mp h4.symm)
end H10
namespace H10
open FirstOrder RankLib H5 H7
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem exponent (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1) {u : G} (hu : u ∈ X) {n : ℕ} (hn : u ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, u * c ≠ c * u) : ∀ x ∈ X, (∃ m : ℕ, x ^ (2 ^ m) = 1) → x ^ (2 ^ n) = 1 := by
  rintro x hx ⟨m, hm⟩
  by_cases hc : ∃ c ∈ X, x * c ≠ c * x
  · obtain ⟨k, -, rfl⟩ := conj_two R hmul hdeg hX hXc hmin hu hn hnc hx hm hc
    rw [conj_pow, hn]; group
  · push Not at hc
    have hxu : Commute x u := hc u hu
    have h1 : (x * u) ^ (2 ^ (m + n)) = 1 := by
      rw [hxu.mul_pow, pow_add, pow_mul x, hm, one_pow, mul_comm (2 ^ m), pow_mul u, hn, one_pow,
        one_mul]
    obtain ⟨k, -, h2⟩ := conj_two R hmul hdeg hX hXc hmin hu hn hnc (X.mul_mem hx hu) h1 (by
      obtain ⟨c, hcX, h⟩ := hnc
      refine ⟨c, hcX, fun h' => h (mul_left_cancel (a := x) ?_)⟩
      calc x * (u * c) = x * u * c := by rw [mul_assoc]
        _ = c * x * u := by rw [h', mul_assoc]
        _ = x * (c * u) := by rw [← hc c hcX, mul_assoc])
    have h3 : (x * u) ^ (2 ^ n) = 1 := by rw [← h2, conj_pow, hn]; group
    rwa [hxu.mul_pow, hn, mul_one] at h3
theorem sq_central (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1) {u : G} (hu : u ∈ X) (hn : ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, u * c ≠ c * u) : ∀ c ∈ X, u ^ 2 * c = c * u ^ 2 := by
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := hn
  induction n with
  | zero =>
    obtain ⟨c, -, h1⟩ := hnc
    rw [pow_zero, pow_one] at hn
    exact h1 (by rw [hn, one_mul, mul_one])
  | succ n ih =>
    have h1 : (u ^ 2) ^ (2 ^ n) = 1 := by rw [← pow_mul, ← pow_succ', hn]
    obtain ⟨k, -, h2⟩ := conj_two R hmul hdeg hX hXc hmin hu hn hnc (X.pow_mem hu 2) h1 h
    refine ih ?_
    have h3 : k * u ^ (2 ^ n) * k⁻¹ = 1 := by rw [← conj_pow, h2, h1]
    exact conj_eq_one_iff.mp h3
theorem sq_eq (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) {X : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1) {u u' : G} (hu : u ∈ X) {n : ℕ} (hn : u ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, u * c ≠ c * u) (hu' : u' ∈ X) {m : ℕ} (hm : u' ^ (2 ^ m) = 1)
    (hnc' : ∃ c ∈ X, u' * c ≠ c * u') : u' ^ 2 = u ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := conj_two R hmul hdeg hX hXc hmin hu hn hnc hu' hm hnc'
  rw [conj_pow, ← sq_central R hmul hdeg hX hXc hmin hu ⟨n, hn⟩ hnc k hk, mul_inv_cancel_right]
end H10
namespace H10
open FirstOrder RankLib H5 H7
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem theorem1_of_core (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    (core : ∀ X : Subgroup G, IsDefinableSubgroup L X → IsDefinablyConnected L X →
      (∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H → ∀ e ∈ H, e ^ 2 = 1 → e = 1) →
      ∀ s ∈ X, (∃ n : ℕ, s ^ (2 ^ n) = 1) → (∃ c ∈ X, s * c ≠ c * s) →
        ¬ ∀ c ∈ X, s ^ 2 * c = c * s ^ 2) :
    ∀ X : Subgroup G, IsDefinableSubgroup L X → IsDefinablyConnected L X →
      ∀ x ∈ X, x ^ 2 = 1 → x = 1 := by
  haveI := wellFoundedLT_definable R hmul
  have key : ∀ Y : {H : Subgroup G // IsDefinableSubgroup L H}, IsDefinablyConnected L Y.1 →
      ∀ i ∈ Y.1, i ^ 2 = 1 → i = 1 := by
    intro Y
    induction Y using WellFoundedLT.induction with
    | ind Y ih =>
      intro hc
      have hmin : ∀ H < Y.1, IsDefinableSubgroup L H → IsDefinablyConnected L H →
          ∀ e ∈ H, e ^ 2 = 1 → e = 1 := fun H hH hd hcH => ih ⟨H, hd⟩ hH hcH
      refine no_involution_of_central R hmul hodd hdeg Y.2 hc ?_
      intro x hx hn
      by_contra hne
      push Not at hne
      exact core Y.1 Y.2 hc hmin x hx hn hne
        (sq_central R hmul hdeg Y.2 hc hmin hx hn hne)
  exact fun X hX hc => key ⟨X, hX⟩ hc
end H10
namespace H10
open FirstOrder RankLib H5 H7 H8
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
variable {X : Subgroup G} {K : ℕ} {s g w a z : G}
def Factor (X : Subgroup G) (K : ℕ) (z w a : G) : Prop :=
  w ∈ Ay X z ∧ a ∈ Ay X z ∧ w ^ (2 ^ K) = 1 ∧ w * a ^ (2 ^ (K + 1)) = z
def dif (s g : G) : G := s * (g * s * g⁻¹)⁻¹
theorem dif_mem (hs : s ∈ X) (hg : g ∈ X) : dif s g ∈ X :=
  X.mul_mem hs (X.inv_mem (X.mul_mem (X.mul_mem hg hs) (X.inv_mem hg)))
theorem ay_inv {b : G} (hb : b ∈ Ay X z) : b⁻¹ ∈ Ay X z⁻¹ := by
  have hb' := mem_Ay.mp ((Ay X z).inv_mem hb)
  refine mem_Ay.mpr ⟨hb'.1, fun c hc h => hb'.2 c hc ?_⟩
  simpa using (show Commute z⁻¹ c from h).inv_left.eq
theorem ay_conj {b : G} (hb : b ∈ Ay X z) (hg : g ∈ X) :
    g * b * g⁻¹ ∈ Ay X (g * z * g⁻¹) := by
  obtain ⟨hbX, hc⟩ := mem_Ay.mp hb
  refine mem_Ay.mpr ⟨X.mul_mem (X.mul_mem hg hbX) (X.inv_mem hg), fun c hcX h => ?_⟩
  have h1 : z * (g⁻¹ * c * g) = g⁻¹ * c * g * z := by
    calc z * (g⁻¹ * c * g) = g⁻¹ * (g * z * g⁻¹ * c) * g := by group
      _ = g⁻¹ * c * g * z := by rw [h]; group
  have h2 := hc _ (X.mul_mem (X.mul_mem (X.inv_mem hg) hcX) hg) h1
  calc c * (g * b * g⁻¹) = g * (g⁻¹ * c * g * b) * g⁻¹ := by group
    _ = g * b * g⁻¹ * c := by rw [h2]; group
theorem Factor.inv (h : Factor X K z w a) (hz : z ∈ X) : Factor X K z⁻¹ w⁻¹ a⁻¹ := by
  obtain ⟨hw, ha, h2, he⟩ := h
  refine ⟨ay_inv hw, ay_inv ha, by rw [inv_pow, h2, inv_one], ?_⟩
  have hc : Commute w a := Ay_comm hz _ hw _ ha
  rw [inv_pow, ← mul_inv_rev, ← (hc.pow_right _).eq, he]
theorem Factor.conj (h : Factor X K z w a) (hg : g ∈ X) :
    Factor X K (g * z * g⁻¹) (g * w * g⁻¹) (g * a * g⁻¹) := by
  obtain ⟨hw, ha, h2, he⟩ := h
  refine ⟨ay_conj hw hg, ay_conj ha hg, by rw [conj_pow, h2]; group, ?_⟩
  rw [conj_pow, ← he]; group
theorem Factor.unique
    (hK : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ^ (2 ^ K) = 1)
    (hz : z ∈ X) {v b : G} (h : Factor X K z w a) (h' : Factor X K z v b) :
    w = v ∧ a ^ (2 ^ K) = b ^ (2 ^ K) := by
  obtain ⟨hw, ha, hw2, he⟩ := h
  obtain ⟨hv, hb, hv2, he'⟩ := h'
  have h1 : w = v := two_part_unique hK hz hw hv ((Ay X z).pow_mem ha 2)
    ((Ay X z).pow_mem hb 2) ⟨K, hw2⟩ ⟨K, hv2⟩ (by
      rw [← pow_mul, ← pow_mul, ← pow_succ', he, he'])
  refine ⟨h1, ?_⟩
  rw [← h1] at he'
  have h2 := mul_left_cancel (he.trans he'.symm)
  have hc := (show Commute a b from Ay_comm hz _ ha _ hb).inv_right
  have h3 := hK (a * b⁻¹) (X.mul_mem (mem_Ay.mp ha).1 (X.inv_mem (mem_Ay.mp hb).1))
    ⟨K + 1, by rw [hc.mul_pow, inv_pow, h2, mul_inv_cancel]⟩
  rw [hc.mul_pow, inv_pow] at h3
  exact mul_inv_eq_one.mp h3
theorem Factor.inverted
    (hK : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ^ (2 ^ K) = 1)
    (hs : s ∈ X) (hg : g ∈ X) (hsc : ∀ c ∈ X, s ^ 2 * c = c * s ^ 2)
    (h : Factor X K (dif s g) w a) :
    s * w * s⁻¹ = w⁻¹ ∧ s * a ^ (2 ^ K) * s⁻¹ = (a ^ (2 ^ K))⁻¹ := by
  have hi : s * dif s g * s⁻¹ = (dif s g)⁻¹ := by
    have hsq : (g * s * g⁻¹) ^ 2 = s ^ 2 := by
      rw [conj_pow, ← hsc g hg, mul_inv_cancel_right]
    unfold dif
    calc s * (s * (g * s * g⁻¹)⁻¹) * s⁻¹ = s ^ 2 * (g * s * g⁻¹)⁻¹ * s⁻¹ := by rw [pow_two]; group
      _ = (s * (g * s * g⁻¹)⁻¹)⁻¹ := by rw [← hsq, pow_two]; group
  have h1 := h.conj hs
  rw [hi] at h1
  have hz := dif_mem hs hg
  obtain ⟨he, he'⟩ := Factor.unique hK (X.inv_mem hz) h1 (h.inv hz)
  rw [conj_pow, inv_pow] at he'
  exact ⟨he, he'⟩
theorem Factor.action
    (hK : ∀ x ∈ X, (∃ n : ℕ, x ^ (2 ^ n) = 1) → x ^ (2 ^ K) = 1)
    (hs : s ∈ X) (hg : g ∈ X) (hsc : ∀ c ∈ X, s ^ 2 * c = c * s ^ 2)
    (h : Factor X K (dif s g) w a) :
    (a ^ (2 ^ K) * g) * s * (a ^ (2 ^ K) * g)⁻¹ = w⁻¹ * s := by
  have hi := (h.inverted hK hs hg hsc).2
  have he := h.2.2.2
  rw [pow_succ, pow_mul] at he
  set t := a ^ (2 ^ K)
  have hc : Commute w t := (show Commute w a from Ay_comm (dif_mem hs hg) _ h.1 _ h.2.1).pow_right _
  have hh : g * s * g⁻¹ = (w * t ^ 2)⁻¹ * s := by rw [he]; unfold dif; group
  have ht : s * t⁻¹ = t * s := by
    calc s * t⁻¹ = (s * t * s⁻¹)⁻¹ * s := by group
      _ = t * s := by rw [hi, inv_inv]
  calc t * g * s * (t * g)⁻¹ = t * (g * s * g⁻¹) * t⁻¹ := by group
    _ = t * ((w * t ^ 2)⁻¹ * (s * t⁻¹)) := by rw [hh]; group
    _ = t⁻¹ * (w⁻¹ * t) * s := by rw [ht, pow_two]; group
    _ = w⁻¹ * s := by rw [hc.inv_left.eq]; group
end H10
namespace H10
open FirstOrder RankLib H5 H7 H8
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem finite_lifts {X E : Subgroup G} {s : G}
    (hi : E.relIndex (Subgroup.centralizer ({s} : Set G) ⊓ X) ≠ 0)
    {F : Set G} (hf : F.Finite) :
    ∃ A : Finset G, ∀ x ∈ X, x * s * x⁻¹ ∈ F → ∃ n ∈ A, n⁻¹ * x ∈ E := by
  classical
  let C := Subgroup.centralizer ({s} : Set G) ⊓ X
  haveI : (E.subgroupOf C).FiniteIndex := ⟨hi⟩
  letI := Fintype.ofFinite (C ⧸ E.subgroupOf C)
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅, fun x _ hx => False.elim hx⟩
  | @insert y S _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    by_cases hex : ∃ g ∈ X, g * s * g⁻¹ = y
    · obtain ⟨g, hg, rfl⟩ := hex
      let f : C ⧸ E.subgroupOf C → G := fun q => g * (q.out : G)
      refine ⟨A ∪ Finset.univ.image f, fun x hx h => ?_⟩
      rcases Set.mem_insert_iff.mp h with h|h
      · have hC : g⁻¹ * x ∈ C := by
          refine ⟨mem_cent_one.mpr ?_, X.mul_mem (X.inv_mem hg) hx⟩
          calc s * (g⁻¹ * x) = g⁻¹ * (g * s * g⁻¹) * x := by group
            _ = g⁻¹ * x * s := by rw [← h]; group
        let q : C ⧸ E.subgroupOf C := QuotientGroup.mk (⟨g⁻¹ * x,hC⟩ : C)
        have hr := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
        refine ⟨f q, Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ q)), ?_⟩
        change (g * (q.out : G))⁻¹ * x ∈ E
        rw [mul_inv_rev, mul_assoc]
        exact Subgroup.mem_subgroupOf.1 hr
      · obtain ⟨n, hn, hne⟩ := hA x hx h
        exact ⟨n, Finset.mem_union_left _ hn, hne⟩
    · refine ⟨A, fun x hx h => hA x hx ?_⟩
      exact (Set.mem_insert_iff.mp h).resolve_left fun e => hex ⟨x,hx,e⟩
def piece (X E Z : Subgroup G) (s : G) (K : ℕ) (b : Bool) (n : G) : Set G :=
  {g | g ∈ X ∧ ∃ w a : G, Factor X K (dif s g) w a ∧
    if b then w ∈ Z ∧ n⁻¹ * (a ^ (2 ^ K) * g) ∈ E else w ∉ Z ∧ n⁻¹ * w ∈ E}
theorem def_piece
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) {X E Z : Subgroup G}
    (hX : IsDefinableSubgroup L X) (hE : IsDefinableSubgroup L E)
    (hZ : IsDefinableSubgroup L Z) (s : G) (K : ℕ) (b : Bool) (n : G) :
    IsDefinable L (S1 (piece X E Z s K b n)) := by
  have hz : DF L (fun z : Fin 3 → G => dif s (z 0)) :=
    DF.mul hmul (DF.const s) (DF.inv hmul (DF.mul hmul
      (DF.mul hmul (DF.coord 0) (DF.const s)) (DF.inv hmul (DF.coord 0))))
  have hp (i : Fin 3) (m : ℕ) : DF L (fun z : Fin 3 → G => z i ^ m) :=
    ⟨fun e j => def_pow hmul m (e i) j⟩
  have hA (i : Fin 3) : IsDefinable L {z : Fin 3 → G | z i ∈ Ay X (dif s (z 0))} := by
    exact def_subst (F := fun z => ![dif s (z 0),z i])
      (Fin.forall_fin_two.mpr ⟨hz, DF.coord i⟩) (def_mem_Ay hmul hX (0 : Fin 2) 1)
  have hF : IsDefinable L {z : Fin 3 → G | Factor X K (dif s (z 0)) (z 1) (z 2)} :=
    (hA 1).inter ((hA 2).inter (((hp 1 (2 ^ K)).eq (DF.const 1)).inter
      ((DF.mul hmul (DF.coord 1) (hp 2 (2 ^ (K + 1)))).eq hz)))
  have hB : IsDefinable L {z : Fin 3 → G |
      if b then z 1 ∈ Z ∧ n⁻¹ * (z 2 ^ (2 ^ K) * z 0) ∈ E else z 1 ∉ Z ∧ n⁻¹ * z 1 ∈ E} := by
    cases b
    · exact (def_mem hZ (1 : Fin 3)).compl.inter
        ((DF.mul hmul (DF.const n⁻¹) (DF.coord 1)).mem hE)
    · exact (def_mem hZ (1 : Fin 3)).inter
        ((DF.mul hmul (DF.const n⁻¹) (DF.mul hmul (hp 2 (2 ^ K)) (DF.coord 0))).mem hE)
  exact Set.Definable.inter hX (def_ex (def_ex (hF.inter hB)))
theorem generic_piece (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    {X E : Subgroup G} (hX : IsDefinableSubgroup L X) (hE : IsDefinableSubgroup L E)
    {K : ℕ} (hK : ∀ x ∈ X, (∃ m : ℕ, x ^ (2 ^ m) = 1) → x ^ (2 ^ K) = 1)
    {s : G} (hs : s ∈ X) (hsc : ∀ c ∈ X, s ^ 2 * c = c * s ^ 2)
    (hi : E.relIndex (Subgroup.centralizer ({s} : Set G) ⊓ X) ≠ 0)
    (hsq : ∀ w ∈ X, (∃ m : ℕ, w ^ (2 ^ m) = 1) →
      (∃ c ∈ X, w * c ≠ c * w) → w ^ 2 = s ^ 2) :
    ∃ b n, R.rank (S1 (piece X E (X ⊓ Subgroup.centralizer (X : Set G)) s K b n)) =
      R.rank (S1 (X : Set G)) := by
  classical
  let Z := X ⊓ Subgroup.centralizer (X : Set G)
  have hZ : IsDefinableSubgroup L Z := def_inf hX (def_centralizer R hmul _)
  have hfin := finite_pow_torsion hodd (A := Z) (fun x hx y hy =>
    Subgroup.mem_centralizer_iff.mp hy.2 x hx.1) K
  obtain ⟨A, hA⟩ := finite_lifts hi (hfin.image (fun x => x * s))
  let I := (Finset.univ : Finset Bool) ×ˢ A
  let P := fun j : Bool × G => piece X E Z s K j.1 j.2
  have hP : ∀ j, IsDefinable L (S1 (P j)) := fun j => def_piece hmul hX hE hZ s K j.1 j.2
  have hcover : S1 (X : Set G) ⊆ ⋃ j ∈ I, S1 (P j) := by
    intro x hx
    let g := x 0
    have hg : g ∈ X := hx
    obtain ⟨w, hw, a, ha, hw2, he⟩ := two_part R hmul hdeg hX (K+1) (dif_mem hs hg)
    have hwX := (mem_Ay.mp hw).1
    have hf : Factor X K (dif s g) w a := ⟨hw, ha, hK w hwX hw2, he⟩
    by_cases h : w ∈ Z
    · obtain ⟨n, hn, he'⟩ := hA (a ^ (2 ^ K) * g)
        (X.mul_mem (X.pow_mem (mem_Ay.mp ha).1 _) hg)
        ⟨w⁻¹, ⟨Z.inv_mem h, by rw [inv_pow, hf.2.2.1, inv_one]⟩, (hf.action hK hs hg hsc).symm⟩
      exact Set.mem_iUnion₂.mpr ⟨(true, n), Finset.mem_product.mpr
        ⟨Finset.mem_univ _,hn⟩, hg, w, a, hf, h, he'⟩
    · have hwc : ∃ c ∈ X, w * c ≠ c * w := by
        by_contra hn
        push Not at hn
        exact h ⟨hwX, Subgroup.mem_centralizer_iff.mpr fun c hc => (hn c hc).symm⟩
      have hwZ : w ^ 2 ∈ Z := ⟨X.pow_mem hwX _, Subgroup.mem_centralizer_iff.mpr fun c hc => by
        rw [hsq w hwX hw2 hwc]; exact (hsc c hc).symm⟩
      have hwi := (hf.inverted hK hs hg hsc).1
      have heq : w ^ 2 * s = w * s * w⁻¹ := by
        calc w ^ 2 * s = w * (s * w * s⁻¹)⁻¹ * s := by rw [hwi, inv_inv, pow_two]
          _ = w * s * w⁻¹ := by group
      obtain ⟨n,hn,he'⟩ := hA w hwX
        ⟨w ^ 2, ⟨hwZ, by rw [← pow_mul, mul_comm, pow_mul, hf.2.2.1, one_pow]⟩, heq⟩
      exact Set.mem_iUnion₂.mpr ⟨(false, n), Finset.mem_product.mpr
        ⟨Finset.mem_univ _,hn⟩, hg, w, a, hf, h, he'⟩
  obtain ⟨r, hr⟩ := exists_rank_subgroup R hX
  have hle := rank_mono R hX (Set.definable_biUnion_finset hP I) hcover
  obtain ⟨j, -, hj⟩ := exists_le_rank_of_biUnion R I (fun j => S1 (P j)) hP r (hr.symm.le.trans hle)
  exact ⟨j.1, j.2, le_antisymm (rank_mono R (hP j) hX fun _ hx => hx.1) (hr.le.trans hj)⟩
end H10
namespace H10
open FirstOrder RankLib H5 H7 H8
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
theorem sq_conj (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    {E : Subgroup G} (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1)
    {x y g : G} (hx : x ∈ E) (hy : y ∈ E) (h : g * x ^ 2 * g⁻¹ = y ^ 2) :
    g * x * g⁻¹ = y := by
  symm
  refine sq_inj R hmul hdeg hEd hE (def_conj_subgroup hmul g hEd) ?_ hy ⟨x,hx,rfl⟩ ?_
  · rintro _ ⟨u, hu, rfl⟩ h1
    change (g * u * g⁻¹) ^ 2 = 1 at h1
    rw [conj_pow] at h1
    change g * u * g⁻¹ = 1
    rw [hE u hu (conj_eq_one_iff.mp h1)]; group
  · rw [conj_pow, h]
theorem fusion (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    {E : Subgroup G} (hEd : IsDefinableSubgroup L E) (hE : ∀ e ∈ E, e ^ 2 = 1 → e = 1)
    {w v : G} (hw : w ^ 2 = 1) (hv : v ^ 2 = 1) (he : w⁻¹ * v ∈ E) :
    ∃ e ∈ E, e * w * e⁻¹ = v := by
  obtain ⟨k, B, hB, -, hdiv, -, hdec, -⟩ :=
    decomp R hmul (def_Ay R hmul hEd (w⁻¹ * v)) (Ay_comm he) fun T _ hT => hdeg T hT
  obtain ⟨u, hu, b, hb, hu2, heq⟩ := hdec (w⁻¹ * v) (mem_Ay.mpr ⟨he, fun _ _ h => h.symm⟩)
  rw [two_elt_eq_one hE (mem_Ay.mp hu).1 hu2, one_mul] at heq
  obtain ⟨d, hd, hd2⟩ := hdiv b hb
  have hdE := (mem_Ay.mp (hB hd)).1
  have h1 := hd2.trans heq
  have h2 := sq_conj R hmul hdeg hEd hE (g := w) hdE (E.inv_mem hdE) (by
    rw [inv_pow, h1, mul_inv_rev, inv_inv, H3.inv_eq_self_of_sq hv]
    rw [mul_inv_cancel_left, H3.inv_eq_self_of_sq hw])
  refine ⟨d⁻¹, E.inv_mem hdE, ?_⟩
  calc d⁻¹ * w * d⁻¹⁻¹ = (w * d * w⁻¹) * w * d := by rw [h2, inv_inv]
    _ = w * d ^ 2 := by rw [pow_two]; group
    _ = v := by rw [h1, mul_inv_cancel_left]
theorem no_swap (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    {X : Subgroup G} (hX : IsDefinableSubgroup L X)
    (hexp : ∀ x ∈ X, (∃ m : ℕ, x ^ (2 ^ m) = 1) → x ^ 2 = 1)
    {h s w : G} (hh : h ∈ X) (hs : s ∈ X) (hs2 : s ^ 2 = 1) (hw2 : w ^ 2 = 1)
    (hfix : h * w * h⁻¹ = w) (hact : h * s * h⁻¹ = w * s) : w = 1 := by
  have h1 : h ^ 2 * s * (h ^ 2)⁻¹ = s := by
    calc h ^ 2 * s * (h ^ 2)⁻¹ = h * (h * s * h⁻¹) * h⁻¹ := by rw [pow_two]; group
      _ = h * w * h⁻¹ * (h * s * h⁻¹) := by nth_rw 1 [hact]; group
      _ = s := by rw [hfix, hact, ← mul_assoc, ← pow_two, hw2, one_mul]
  obtain ⟨k, B, hB, hBd, -, htf, hdec, -⟩ :=
    decomp R hmul (def_Ay R hmul hX h) (Ay_comm hh) fun T _ hT => hdeg T hT
  obtain ⟨v, hv, b, hb, hv2, he⟩ := hdec h (mem_Ay.mpr ⟨hh, fun _ _ e => e.symm⟩)
  have hvX := (mem_Ay.mp hv).1
  have hv1 := hexp v hvX ⟨k,hv2⟩
  have hc : Commute v b := Ay_comm hh _ hv _ (hB hb)
  have h2 : b ^ 2 = h ^ 2 := by rw [← he, hc.mul_pow, hv1, one_mul]
  have h3 := sq_conj R hmul hdeg hBd (fun y hy e => htf y hy 1 (by simpa using e))
    (g := s) hb hb (by
      rw [h2]
      calc s * h ^ 2 * s⁻¹ = (h ^ 2 * s * (h ^ 2)⁻¹) * h ^ 2 * s⁻¹ := by rw [h1]
        _ = h ^ 2 := by group)
  have h4 : b * s * b⁻¹ = s := by
    calc b * s * b⁻¹ = (s * b * s⁻¹) * s * b⁻¹ := by rw [h3]
      _ = s := by group
  have h5 : (v * s) ^ 2 = w := by
    calc (v * s) ^ 2 = v * s * v⁻¹ * s := by rw [pow_two, H3.inv_eq_self_of_sq hv1]; group
      _ = v * b * s * (v * b)⁻¹ * s := by
        calc v * s * v⁻¹ * s = v * (b * s * b⁻¹) * v⁻¹ * s := by rw [h4]
          _ = _ := by group
      _ = w := by rw [he,hact,mul_assoc,← pow_two,hs2,mul_one]
  exact h5.symm.trans (hexp _ (X.mul_mem hvX hs)
    ⟨2, by rw [show 2 ^ (2 : ℕ) = (2 : ℕ) * 2 from rfl, pow_mul, h5, hw2]⟩)
theorem coset_diff {E : Subgroup G} {x y n : G} (hx : n⁻¹ * x ∈ E) (hy : n⁻¹ * y ∈ E) :
    x⁻¹ * y ∈ E := by
  have h := E.mul_mem (E.inv_mem hx) hy
  rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
theorem noncentral {X : Subgroup G} {x : G} (hx : x ∈ X)
    (hn : x ∉ X ⊓ Subgroup.centralizer (X : Set G)) : ∃ c ∈ X, x * c ≠ c * x := by
  by_contra h
  push Not at h
  exact hn ⟨hx, Subgroup.mem_centralizer_iff.mpr fun c hc => (h c hc).symm⟩
end H10
namespace H10
open FirstOrder RankLib H5 H7 H8
universe u v w
variable {G : Type w} {L : Language.{u, v}} [L.Structure G] [Group G]
set_option maxHeartbeats 1200000 in
theorem core (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1)
    (X : Subgroup G) (hX : IsDefinableSubgroup L X) (hXc : IsDefinablyConnected L X)
    (hmin : ∀ H < X, IsDefinableSubgroup L H → IsDefinablyConnected L H →
      ∀ e ∈ H, e ^ 2 = 1 → e = 1)
    (s : G) (hs : s ∈ X) (hsn : ∃ n : ℕ, s ^ (2 ^ n) = 1)
    (hnc : ∃ c ∈ X, s * c ≠ c * s) :
    ¬ ∀ c ∈ X, s ^ 2 * c = c * s ^ 2 := by
  intro hsc
  obtain ⟨K, hn⟩ := hsn
  obtain ⟨E, hEN, hEd, hEi, hE, -⟩ := exists_full R hmul hdeg hX hmin hs hn hnc
  have hK := exponent R hmul hdeg hX hXc hmin hs hn hnc
  have hsq : ∀ w ∈ X, (∃ m : ℕ, w ^ (2 ^ m) = 1) →
      (∃ c ∈ X, w * c ≠ c * w) → w ^ 2 = s ^ 2 := by
    rintro w hw ⟨m,hm⟩ hwc
    exact sq_eq R hmul hdeg hX hXc hmin hs hn hnc hw hm hwc
  let Z := X ⊓ Subgroup.centralizer (X : Set G)
  have hZd : IsDefinableSubgroup L Z := def_inf hX (def_centralizer R hmul _)
  obtain ⟨b,n,hr⟩ := generic_piece R hmul hodd hdeg hX hEd hK hs hsc hEi hsq
  let Y := piece X E Z s K b n
  have hY : IsDefinable L (S1 Y) := def_piece hmul hX hEd hZd s K b n
  have hYX : Y ⊆ X := fun _ hx => hx.1
  cases b
  case true =>
    obtain ⟨_,⟨g,hgY,rfl⟩,hgsY⟩ :=
      inter_nonempty_of_connected R hmul hX hXc (def_rcoset hmul s hY) hY
        (by rintro _ ⟨x,hx,rfl⟩; exact X.mul_mem (hYX hx) hs) hYX
        ((rank_rcoset R hmul s hY).trans hr) hr
    obtain ⟨hg,w,a,hf,_,he⟩ := hgY
    obtain ⟨_,w',a',hf',_,he'⟩ := hgsY
    have heq : dif s (g * s) = dif s g := by unfold dif; group
    rw [heq] at hf'
    have hu := (Factor.unique hK (dif_mem hs hg) hf hf').2
    rw [← hu, ← mul_assoc (a ^ (2 ^ K)) g s, ← mul_assoc n⁻¹] at he'
    have hse := (E.mul_mem_cancel_left he).mp he'
    have hs1 := two_elt_eq_one hE hse hn
    obtain ⟨c, -, hc⟩ := hnc
    exact hc (by rw [hs1, one_mul, mul_one])
  case false =>
    have hs2 : s ^ 2 = 1 := by
      obtain ⟨_,⟨g,hgY,rfl⟩,hsgY⟩ :=
        inter_nonempty_of_connected R hmul hX hXc (def_lcoset hmul s hY) hY
          (by rintro _ ⟨x,hx,rfl⟩; exact X.mul_mem hs (hYX hx)) hYX
          ((rank_lcoset R hmul s hY).trans hr) hr
      obtain ⟨hg,w,a,hf,hwz,he⟩ := hgY
      obtain ⟨hsg,w',a',hf',_,he'⟩ := hsgY
      have hh := hf.conj hs
      have heq : s * dif s g * s⁻¹ = dif s (s * g) := by unfold dif; group
      rw [heq] at hh
      have hu := (Factor.unique hK (dif_mem hs hsg) hh hf').1
      rw [(hf.inverted hK hs hg hsc).1] at hu
      rw [← hu] at he'
      have hwE := coset_diff he' he
      rw [inv_inv, ← pow_two] at hwE
      have hw2 := two_elt_eq_one hE hwE (n := K)
        (by rw [← pow_mul,mul_comm,pow_mul,hf.2.2.1,one_pow])
      have hwX := (mem_Ay.mp hf.1).1
      exact (hsq w hwX ⟨K,hf.2.2.1⟩ (noncentral hwX hwz)).symm.trans hw2
    have hexp : ∀ x ∈ X, (∃ m : ℕ, x ^ (2 ^ m) = 1) → x ^ 2 = 1 :=
      exponent R hmul hdeg hX hXc hmin hs (n := 1) (by simpa using hs2) hnc
    obtain ⟨_,⟨g,hgY,rfl⟩,hgiY⟩ :=
      inter_nonempty_of_connected R hmul hX hXc (def_inv_image hmul hY) hY
        (by rintro _ ⟨x,hx,rfl⟩; exact X.inv_mem (hYX hx)) hYX
        ((rank_inv_image R hmul hY).trans hr) hr
    obtain ⟨hg,w,a,hf,hwz,he⟩ := hgY
    obtain ⟨hgi,v,b,hf',_,he'⟩ := hgiY
    have hwX := (mem_Ay.mp hf.1).1
    have hw2 := hexp w hwX ⟨K,hf.2.2.1⟩
    have hv2 := hexp v (mem_Ay.mp hf'.1).1 ⟨K,hf'.2.2.1⟩
    have hh := (hf.inv (dif_mem hs hg)).conj (X.inv_mem hg)
    have heq : g⁻¹ * (dif s g)⁻¹ * g⁻¹⁻¹ = dif s g⁻¹ := by unfold dif; group
    rw [heq, H3.inv_eq_self_of_sq hw2, inv_inv] at hh
    have hv := (Factor.unique hK (dif_mem hs hgi) hh hf').1
    obtain ⟨e,heE,hconj⟩ := fusion R hmul hdeg hEd hE hw2 hv2 (coset_diff he he')
    let t := a ^ (2 ^ K)
    have htX : t ∈ X := X.pow_mem (mem_Ay.mp hf.2.1).1 _
    have htw : Commute t w :=
      (show Commute a w from Ay_comm (dif_mem hs hg) _ hf.2.1 _ hf.1).pow_left _
    have hfix : t * g * e * w * (t * g * e)⁻¹ = w := by
      calc t * g * e * w * (t * g * e)⁻¹ = t * g * (e * w * e⁻¹) * g⁻¹ * t⁻¹ := by group
        _ = t * w * t⁻¹ := by rw [hconj, ← hv]; group
        _ = w := by rw [htw.eq, mul_inv_cancel_right]
    have hact : t * g * e * s * (t * g * e)⁻¹ = w * s := by
      have hse : s * e = e * s := mem_cent_one.mp (hEN heE).1
      calc t * g * e * s * (t * g * e)⁻¹ = t * g * (e * s) * (t * g * e)⁻¹ := by group
        _ = t * g * s * (t * g)⁻¹ := by rw [← hse]; group
        _ = w * s := (hf.action hK hs hg hsc).trans (by rw [H3.inv_eq_self_of_sq hw2])
    have hw1 := no_swap R hmul hdeg hX hexp
      (X.mul_mem (X.mul_mem htX hg) (hEN heE).2) hs hs2 hw2 hfix hact
    exact hwz (hw1.symm ▸ Z.one_mem)
theorem theorem1 (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    (hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1) :
    ∀ X : Subgroup G, IsDefinableSubgroup L X → IsDefinablyConnected L X →
      ∀ x ∈ X, x ^ 2 = 1 → x = 1 :=
  theorem1_of_core R hmul hodd hdeg (core R hmul hodd hdeg)
theorem involution (R : MorleyRanking (G := G) L)
    (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
    (hG : IsDefinablyConnected L (⊤ : Subgroup G)) (hinv : ∃ g : G, orderOf g = 2)
    (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
    {C : Subgroup G} (hproper : C < ⊤) (hC : IsDefinableSubgroup L C)
    (hconn : IsDefinablyConnected L C) (hti : HasTrivialIntersections C)
    (hfin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))) :
    ∃ i ∈ C, i ≠ 1 ∧ i ^ 2 = 1 := by
  by_contra h
  have hdeg : ∀ T : Subgroup G, Tor T → ∀ x ∈ T, x = 1 :=
    fun T ht x hx => by
      by_contra hne
      exact h (exists_involution_of_tor R hmul hG hodd hproper hC hconn hti hfin ht ⟨x,hx,hne⟩)
  obtain ⟨s,hs⟩ := hinv
  have h1 := theorem1 R hmul hodd hdeg ⊤ def_top hG s trivial (by rw [← hs]; exact pow_orderOf_eq_one s)
  rw [h1, orderOf_one] at hs
  norm_num at hs
end H10
namespace A1
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
structure Space (R : MorleyRanking (G := G) L) (C : Subgroup G) (a i : G) : Prop where
  mul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}
  conn : IsDefinablyConnected L (⊤ : Subgroup G)
  proper : C < ⊤
  dC : IsDefinableSubgroup L C
  connC : IsDefinablyConnected L C
  infC : Infinite C
  fin : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G))
  comm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x
  div : ∀ y ∈ C, ∃ x ∈ C, x ^ 2 = y
  D : Dih C a i
namespace Space
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
def Nice (S : Space R C a i) (p : G) := p ∉ Inv i ∧ Gen R {g | (g * i * g⁻¹)⁻¹ * p ∈ Bright C}
include S in
theorem bright (p : G) : Gen R {x | p⁻¹ * x ∈ Bright C} :=
  gen_bright_diff R S.mul S.conn S.dC S.infC S.D.ti S.fin p
theorem nice : Gen R {p | S.Nice p} :=
  (gen_not_Inv R S.mul S.conn S.proper S.dC S.infC S.D.ti S.fin S.comm S.div S.D).inter
    (gen_bright_inv R S.mul S.conn S.dC S.infC S.D.ti S.fin i)
theorem trace {p : G} (hp : S.Nice p) :
    Gen R {q | q ≠ p ∧ ∃ e ∈ Inv i, S.D.geo.Col p e q} :=
  gen_trace R S.mul S.conn S.proper S.dC S.infC S.D.ti S.fin S.comm S.div S.D hp.1 hp.2
theorem tri {p q : G} (hpq : p ≠ q) (hc : S.D.geo.Col p q p) :
    Gen R {x | Tri S.D p q x} := by
  obtain ⟨k,hk,-⟩ := S.D.col_iff.mp hc
  have ht := gen_plane R S.mul S.conn S.proper S.dC S.infC S.D.ti S.fin S.comm S.div S.D hpq hk
  refine ht.mono (def_subst (F := fun z : Fin 1 → G => ![p,q,z 0])
    (Fin.forall_fin_succ.mpr ⟨DF.const p,Fin.forall_fin_two.mpr ⟨DF.const q,DF.coord 0⟩⟩)
    (def_tri S.mul S.dC S.D)) ?_
  rintro x ⟨⟨g,hg,-⟩,hn⟩
  exact ⟨⟨g,hg⟩,fun h => hn ((col_iff_mem_line S.D hpq hk).mp h)⟩
theorem linked {p q : G} (hb : p⁻¹ * q ∈ Bright C) : p ≠ q ∧ S.D.geo.Col p q p := by
  obtain ⟨h,k,hk⟩ := mem_bright.mp hb
  exact ⟨fun e => h (inv_mul_eq_one.mpr e),
    line C p k, ⟨p,k,rfl⟩, line_self C p k, hk, line_self C p k⟩
include S in
theorem gen_ne (p : G) : Gen R {x | x ≠ p} :=
  (S.bright p).mono ((def_coord_const (0 : Fin 1) p).compl)
    fun _ h => (S.linked h).1.symm
theorem def_fib_eq {Q : G → G → Prop} (hQ : IsDefinable L {z : Fin 2 → G | Q (z 0) (z 1)})
    (c : ℕ) : IsDefinable L (S1 {x | R.rank (S1 {y | Q x y}) = ↑c}) := by
  refine def_congr (def_fiber_rank R (def_proj (0 : Fin 2)) hQ c) fun x => ?_
  obtain ⟨h1,h2⟩ := rank_fiber_two (R := R) hQ x
  change R.rank (S1 {y | Q (x 0) y}) = ↑c ↔ _ ∧ _
  constructor
  · intro h
    refine ⟨?_, h2.trans h⟩
    obtain ⟨y, hy⟩ := (zero_le_rank_iff R (def_left (P := Q) hQ (x 0))).mp
      (by rw [h]; exact_mod_cast Nat.zero_le c)
    exact ⟨![x 0,y 0], hy, funext fun j => by rw [Subsingleton.elim j 0]; rfl⟩
  · exact fun h => h2.symm.trans h.2
theorem slice {p : G} (hp : S.Nice p) {X : Set G} (hX : Gen R X) :
    ∀ᶠ g in genF R, ∃ l, IsLine C l ∧ p ∈ l ∧ g * i * g⁻¹ ∈ l ∧
      IsDefinable L (S1 (l ∩ X)) ∧ R.rank (S1 (l ∩ X)) = R.rank (S1 (C : Set G)) := by
  obtain ⟨c,hc⟩ := exists_rank_subgroup R S.dC
  let Q : G → G → Prop := fun f x => S.D.geo.Col p f x ∧ x ≠ p ∧ x ∉ X
  have hd : IsDefinable L {z : Fin 2 → G | Q (z 0) (z 1)} :=
    (def_col_term S.mul S.dC S.D (DF.const p) (DF.coord 0) (DF.coord 1)).inter
      ((def_coord_const 1 p).compl.inter (DF.mem (DF.coord 1) hX.1).compl)
  let B : Set G := {f | f ∈ Inv i ∧ R.rank (S1 {x | Q f x}) = ↑c}
  have hB : IsDefinable L (S1 B) :=
    (def_Inv S.mul i).inter (def_fib_eq (R := R) (Q := Q) hd c)
  have hbt : R.rank (S1 {g | g * i * g⁻¹ ∈ B}) < R.rank (S1 (Set.univ : Set G)) := by
    have h1 := H5.rank_conj_preimage R S.mul S.dC S.D.ti S.fin S.comm S.D.t_mem S.D.t_ne hB
      (fun _ h => h.1.imp fun _ e => e.symm)
    have h2 := rank_total (R := R) (Q := Q) hd hB (fun _ h => h.2)
    have hU : IsDefinable L {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} :=
      (DF.mem (DF.coord 0) hB).inter hd
    have hiU : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 1)
        {z : Fin 2 → G | z 0 ∈ B ∧ Q (z 0) (z 1)} := by
      rintro z ⟨hz,h1,h2,-⟩ w ⟨hw,h3,-⟩ e
      have e1 : z 1 = w 1 := congrFun e 0
      rw [← e1] at h3
      have e0 := Geo.meet_unique (S := S.D.geo) (Dih.isPlane_Inv i) hp.1
        (Ne.symm h2) hz.1 hw.1 h1.swap23 h3.swap23
      exact funext fun j => (Fin.forall_fin_two (p := fun j => z j = w j)).mpr ⟨e0,e1⟩ j
    rw [h1,hc,← h2,← rank_image_of_injOn R (def_proj (1 : Fin 2)) hU hiU]
    refine lt_of_le_of_lt (rank_mono R (def_image (def_proj (1 : Fin 2)) hU) hX.1.compl ?_) hX.2
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2.2.2
  have hnot : Gen R {g | g * i * g⁻¹ ∈ B}ᶜ :=
    ⟨(H5.def_conj_preimage S.mul i hB).compl, by rw [compl_compl]; exact hbt⟩
  refine mem_genF.mpr ⟨_, ?_, hp.2.inter hnot⟩
  rintro g ⟨hg,hg'⟩
  let f := g * i * g⁻¹
  obtain ⟨hfp, l, hl, hf, hpl, -⟩ := S.linked (p := f) (q := p) hg
  obtain ⟨u,k,rfl⟩ := hl
  let l := line C u k
  obtain ⟨hl,hr⟩ := rank_line R S.mul S.dC u k
  have hcn : {x | Q f x} = (l \ {p}) \ X := by
    ext x
    have hiff : S.D.geo.Col p f x ↔ x ∈ l := by
      constructor
      · rintro ⟨m,hm,hpm,hfm,hxm⟩
        rwa [S.D.f1 hm ⟨u,k,rfl⟩ hfp hfm hpm hf hpl] at hxm
      · intro hx; exact ⟨l,⟨u,k,rfl⟩,hpl,hf,hx⟩
    exact ⟨fun h => ⟨⟨hiff.mp h.1,h.2.1⟩,h.2.2⟩,
      fun h => ⟨hiff.mpr h.1.1,h.1.2,h.2⟩⟩
  have hq : R.rank (S1 ((l \ {p}) \ X)) ≠ ↑c := by
    rw [← hcn]
    exact fun h => hg' ⟨⟨g,rfl⟩,h⟩
  have hsg : IsDefinable L (S1 ({p} : Set G)) := def_coord_const 0 p
  have hs : R.rank (S1 ({p} : Set G)) < R.rank (S1 l) := by
    rw [hr]
    refine lt_of_lt_of_le ?_ ((one_le_rank_iff R S.dC).mpr (H5.infinite_S1 S.infC))
    have he : S1 ({p} : Set G) = {fun _ => p} := by
      ext x
      exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h,
        fun h => congrFun h 0⟩
    rw [he, (rank_eq_zero_iff R (def_singleton _)).mpr
      ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩]
    exact_mod_cast Nat.zero_lt_one
  obtain ⟨hld,hldR⟩ := rank_sdiff_of_lt R hl hsg hs
  have hsd : IsDefinable L (S1 ((l \ {p}) \ X)) := Set.Definable.sdiff hld hX.1
  have hlt := lt_of_le_of_ne (rank_mono R hsd hld fun _ h => h.1)
    (by rw [hldR,hr,hc]; exact hq)
  obtain ⟨h1,h2⟩ := rank_sdiff_of_lt R hld hsd hlt
  have h3 := def_inter1 hl hX.1
  refine ⟨l,⟨u,k,rfl⟩,hpl,hf,h3,le_antisymm
    ((rank_mono R h3 hl fun _ h => h.1).trans hr.le) ?_⟩
  rw [← hr,← hldR,← h2]
  exact rank_mono R h1 h3 fun _ h => ⟨h.1.1,by by_contra hn; exact h.2 ⟨h.1,hn⟩⟩
end Space
end A1
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
include S in
theorem line_meet {m A B : Set G} (hm : IsLine C m)
    (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B))
    (hAm : A ⊆ m) (hBm : B ⊆ m) (hAr : R.rank (S1 A) = R.rank (S1 (C : Set G)))
    (hBr : R.rank (S1 B) = R.rank (S1 (C : Set G))) : (A ∩ B).Nonempty := by
  obtain ⟨x,k,rfl⟩ := hm
  let f : G → G := fun y => k⁻¹ * (x⁻¹ * y) * k
  have hf : IsDefinable L {z : Fin 2 → G | f (z 0) = z 1} :=
    DF.eq (DF.mul S.mul (DF.mul S.mul (DF.const k⁻¹)
      (DF.mul S.mul (DF.const x⁻¹) (DF.coord 0))) (DF.const k)) (DF.coord 1)
  have hfi : Function.Injective f := fun _ _ h =>
    mul_left_cancel (mul_left_cancel (mul_right_cancel h))
  have hfA : f '' A ⊆ C := by rintro _ ⟨y,hy,rfl⟩; exact hAm hy
  have hfB : f '' B ⊆ C := by rintro _ ⟨y,hy,rfl⟩; exact hBm hy
  obtain ⟨_,⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩ := inter_nonempty_of_connected R S.mul S.dC S.connC
    (def_image1 hf hA) (def_image1 hf hB) hfA hfB
    ((rank_image1 R hf hA hfi.injOn).trans hAr) ((rank_image1 R hf hB hfi.injOn).trans hBr)
  exact ⟨x,hx,hfi h ▸ hy⟩
theorem proj_exists {x e g : G} (he : e ∈ plane i g) (hx : x ∈ plane i g)
    (hb : e⁻¹ * x ∈ Bright C) :
    ∃ r ∈ plane i g ∩ plane i e, S.D.geo.Col e x r := by
  obtain ⟨h,k,hk⟩ := mem_bright.mp hb
  let r := e * (k * i * k⁻¹)
  have hr : r ∈ line C e k := by
    rw [mem_line,show k⁻¹ * (e⁻¹ * r) * k = i from by dsimp [r]; group]
    exact S.D.t_mem
  have hc : S.D.geo.Col e x r := ⟨line C e k, ⟨e,k,rfl⟩,line_self _ _ _,hk,hr⟩
  refine ⟨r,⟨hc.mem_plane ⟨g,rfl⟩ (fun he => h (inv_mul_eq_one.mpr he)) he hx,?_⟩,hc⟩
  rw [mem_plane,show e⁻¹ * r = k * i * k⁻¹ from inv_mul_cancel_left _ _]
  exact ⟨k,rfl⟩
include S in
theorem proj_line {e g : G} (he : e ∈ plane i g) :
    IsLine C (plane i g ∩ plane i e) := by
  obtain ⟨k,hk⟩ := mem_plane.mp he
  have hne : g ≠ e := fun h => S.D.ne_one (mem_plane.mp he) (inv_mul_eq_one.mpr h)
  exact S.D.f3_of_bright (k := k) hne ⟨i,S.D.t_mem,hk.symm⟩
theorem project {l A : Set G} {e g : G} (hl : IsLine C l)
    (he : e ∈ plane i g) (hel : e ∉ l) (hlg : l ⊆ plane i g)
    (hAl : A ⊆ l) (hA : IsDefinable L (S1 A))
    (hAr : R.rank (S1 A) = R.rank (S1 (C : Set G)))
    (hb : ∀ x ∈ A, e⁻¹ * x ∈ Bright C) :
    ∃ B : Set G, IsDefinable L (S1 B) ∧ B ⊆ plane i g ∩ plane i e ∧
      R.rank (S1 B) = R.rank (S1 (C : Set G)) ∧
      ∀ r ∈ B, ∃ x ∈ A, S.D.geo.Col e x r := by
  let m := plane i g ∩ plane i e
  have hm := S.proj_line he
  have hme : e ∉ m := fun h => S.D.ne_one (mem_plane.mp h.2) (inv_mul_cancel _)
  have hd := def_inter1 (rank_plane R S.mul i g).1 (rank_plane R S.mul i e).1
  let U := {z : Fin 2 → G | z 0 ∈ A ∧ z 1 ∈ m ∧ S.D.geo.Col e (z 0) (z 1)}
  have hU : IsDefinable L U := (DF.mem (DF.coord 0) hA).inter
    ((DF.mem (DF.coord 1) hd).inter (def_col_term S.mul S.dC S.D (DF.const e) (DF.coord 0) (DF.coord 1)))
  have hinj : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) U := by
    rintro z ⟨hz,hmz,L,hL,heL,hzL,h1⟩ w ⟨hw,hmw,M,hM,heM,hwM,h2⟩ heq
    have e1 : z 1 = w 1 := congrFun heq 0
    rw [← e1] at h2
    have eL := S.D.f1 hL hM (show e ≠ z 1 from fun h => hme (h.symm ▸ hmz)) heL h1 heM h2
    subst M
    have e0 : z 0 = w 0 := by
      by_contra hh
      have h3 := S.D.f1 hL hl hh hzL hwM (hAl hz) (hAl hw)
      exact hel (h3 ▸ heL)
    exact funext fun j => (Fin.forall_fin_two (p := fun j => z j = w j)).mpr ⟨e0,e1⟩ j
  have hinj' : Set.InjOn (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) U := by
    rintro z ⟨hz,hmz,L,hL,heL,hzL,h1⟩ w ⟨hw,hmw,M,hM,heM,hwM,h2⟩ heq
    have e0 : z 0 = w 0 := congrFun heq 0
    rw [← e0] at hwM
    have eL := S.D.f1 hL hM (show e ≠ z 0 from fun h => hel (h.symm ▸ hAl hz)) heL hzL heM hwM
    subst M
    have e1 : z 1 = w 1 := by
      by_contra hh
      have h3 := S.D.f1 hL hm hh h1 h2 hmz hmw
      exact hme (by rw [h3] at heL; exact heL)
    exact funext fun j => (Fin.forall_fin_two (p := fun j => z j = w j)).mpr ⟨e0,e1⟩ j
  have hfst : (fun (z : Fin 2 → G) (_ : Fin 1) => z 0) '' U = S1 A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz.1
    · intro hx
      obtain ⟨r,hr,heq⟩ := S.proj_exists he (hlg (hAl hx)) (hb _ hx)
      exact ⟨![x 0,r],⟨hx,hr,heq⟩,funext fun j => by rw [Subsingleton.elim j 0]; rfl⟩
  let B := {r | ∃ x ∈ A, r ∈ m ∧ S.D.geo.Col e x r}
  have hsnd : (fun (z : Fin 2 → G) (_ : Fin 1) => z 1) '' U = S1 B := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z 0,hz⟩
    · rintro ⟨y,hy,h1,h2⟩
      exact ⟨![y,x 0],⟨hy,h1,h2⟩,funext fun j => by rw [Subsingleton.elim j 0]; rfl⟩
  refine ⟨B,hsnd ▸ def_image (def_proj (1 : Fin 2)) hU,?_,?_,?_⟩
  · rintro r ⟨_,_,h,-⟩; exact h
  · rw [← hsnd,rank_image_of_injOn R (def_proj (1 : Fin 2)) hU hinj,
        ← rank_image_of_injOn R (def_proj (0 : Fin 2)) hU hinj',hfst,hAr]
  · rintro r ⟨x,hx,-,h⟩; exact ⟨x,hx,h⟩
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
include S in
theorem onLine {l A : Set G} (hl : IsLine C l) (hA : IsDefinable L (S1 A))
    (hr : R.rank (S1 A) = R.rank (S1 (C : Set G))) (ha : A ⊆ l) :
    ∃ x ∈ A, x ∈ l := by
  obtain ⟨c,hc⟩ := exists_rank_subgroup R S.dC
  obtain ⟨x,hx⟩ := (zero_le_rank_iff R hA).mp (by rw [hr,hc]; exact_mod_cast Nat.zero_le c)
  exact ⟨x 0,hx,ha hx⟩
theorem project_meet {l m A B : Set G} {e g : G} (hl : IsLine C l) (hm : IsLine C m)
    (he : e ∈ plane i g) (hel : e ∉ l) (hem : e ∉ m)
    (hlg : l ⊆ plane i g) (hmg : m ⊆ plane i g)
    (hAl : A ⊆ l) (hBm : B ⊆ m) (hA : IsDefinable L (S1 A)) (hB : IsDefinable L (S1 B))
    (hAr : R.rank (S1 A) = R.rank (S1 (C : Set G)))
    (hBr : R.rank (S1 B) = R.rank (S1 (C : Set G)))
    (hb : ∀ x ∈ A, e⁻¹ * x ∈ Bright C) (hb' : ∀ y ∈ B, e⁻¹ * y ∈ Bright C) :
    ∃ x ∈ A, ∃ y ∈ B, S.D.geo.Col x y e := by
  obtain ⟨U,hU,hUm,hUr,hUx⟩ := S.project hl he hel hlg hAl hA hAr hb
  obtain ⟨V,hV,hVm,hVr,hVy⟩ := S.project hm he hem hmg hBm hB hBr hb'
  obtain ⟨r,hr,hr'⟩ := S.line_meet (S.proj_line he) hU hV hUm hVm hUr hVr
  obtain ⟨x,hx,k,hk,he1,hx1,hr1⟩ := hUx r hr
  obtain ⟨y,hy,k',hk',he2,hy2,hr2⟩ := hVy r hr'
  have her : e ≠ r := fun h => S.D.ne_one (mem_plane.mp (hUm hr).2) (inv_mul_eq_one.mpr h)
  rw [← S.D.f1 hk hk' her he1 hr1 he2 hr2] at hy2
  exact ⟨x,hx,y,hy,k,hk,hx1,hy2,he1⟩
abbrev Par (p q x y : G) := S.D.geo.Par (Inv i) p q x y
theorem proj_hits {p q e : G} (hp : S.Nice p) (hq : S.Nice q) (hpq : p ≠ q)
    (hpe : p ≠ e) (hqe : q ≠ e) (hc : S.D.geo.Col p q e)
    {X Y : Set G} (hX : Gen R X) (hY : Gen R Y) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ f ∈ Inv i, S.D.geo.Col x y e ∧ S.D.geo.Col p x f ∧ S.D.geo.Col q y f := by
  obtain ⟨d,hd,hpd,hqd,hed⟩ := hc
  have ht := S.tri hpq ⟨d,hd,hpd,hqd,hpd⟩
  have h1 := S.slice hp ((hX.inter (S.bright e)).inter ht)
  have h2 := S.slice hq (hY.inter (S.bright e))
  obtain ⟨u,⟨l,hl,hpl,hfl,hA,hAr⟩,m,hm,hqm,hfm,hB,hBr⟩ := (h1.and h2).exists
  let f := u * i * u⁻¹
  have hf : f ∈ Inv i := ⟨u,rfl⟩
  have hpf : p ≠ f := fun h => hp.1 (h.symm ▸ hf)
  have hqf : q ≠ f := fun h => hq.1 (h.symm ▸ hf)
  obtain ⟨x,⟨hxl,_,⟨g,hpg,hqg,hxg⟩,hn⟩,-⟩ := S.onLine hl hA hAr Set.inter_subset_left
  have hpx : p ≠ x := fun h => hn ⟨d,hd,hpd,hqd,h ▸ hpd⟩
  have hfd : f ∉ d := fun h =>
    hn ⟨d,hd,hpd,hqd,by rw [S.D.f1 hd hl hpf hpd h hpl hfl]; exact hxl⟩
  have hel : e ∉ l := fun h => hfd (by rw [S.D.f1 hd hl hpe hpd hed hpl h]; exact hfl)
  have hem : e ∉ m := fun h => hfd (by rw [S.D.f1 hd hm hqe hqd hed hqm h]; exact hfm)
  have hlg := S.D.f2 hl ⟨g,rfl⟩ hpx hpl hxl hpg hxg
  have hmg := S.D.f2 hm ⟨g,rfl⟩ hqf hqm hfm hqg (hlg hfl)
  have heg := S.D.f2 hd ⟨g,rfl⟩ hpq hpd hqd hpg hqg hed
  obtain ⟨x,⟨hx,hxX⟩,y,⟨hy,hyY⟩,hxy⟩ := S.project_meet hl hm heg hel hem hlg hmg
    Set.inter_subset_left Set.inter_subset_left hA hB hAr hBr (fun _ h => h.2.1.2) (fun _ h => h.2.2)
  exact ⟨x,hxX.1.1,y,hyY.1,f,hf,hxy,
    ⟨l,hl,hpl,hx,hfl⟩,⟨m,hm,hqm,hy,hfm⟩⟩
theorem defPar {n : ℕ} {p q x y : (Fin n → G) → G} (hp : DF L p) (hq : DF L q)
    (hx : DF L x) (hy : DF L y) :
    IsDefinable L {z | S.Par (p z) (q z) (x z) (y z)} :=
  def_subst (F := fun z => ![p z, q z, x z, y z])
    (Fin.forall_fin_succ.mpr ⟨hp, Fin.forall_fin_succ.mpr ⟨hq, Fin.forall_fin_two.mpr ⟨hx,hy⟩⟩⟩)
    (def_par S.mul S.dC S.D)
def Pair (p q : G) := S.Nice p ∧ S.Nice q ∧ p ≠ q ∧ ∃ e ∈ Inv i, S.D.geo.Col p q e
theorem gen_pair {p : G} (hp : S.Nice p) : ∀ᶠ q in genF R, S.Pair p q := by
  refine mem_genF.mpr ⟨_,?_,S.nice.inter (S.trace hp)⟩
  rintro q ⟨hq,hqp,e,he,h⟩
  exact ⟨hp,hq,Ne.symm hqp,e,he,h.swap23⟩
theorem Pair.flip {S : Space R C a i} {p q : G} (h : S.Pair p q) : S.Pair q p := by
  obtain ⟨hp,hq,hpq,e,he,h⟩ := h
  exact ⟨hq,hp,Ne.symm hpq,e,he,h.swap12⟩
theorem Pair.col {S : Space R C a i} {p q : G} (h : S.Pair p q) : S.D.geo.Col p q p := by
  obtain ⟨_,_,_,_,_,l,hl,hp,hq,-⟩ := h
  exact ⟨l,hl,hp,hq,hp⟩
theorem fourth {p q : G} (h : S.Pair p q) {Y : Set G} (hY : Gen R Y) :
    Gen R {x | ∃ y ∈ Y, S.Par p q x y} := by
  have hd : IsDefinable L (S1 {x | ∃ y ∈ Y, S.Par p q x y}) :=
    def_congr (def_ex ((DF.mem (DF.coord (1 : Fin 2)) hY.1).inter
      (S.defPar (DF.const p) (DF.const q) (DF.coord 0) (DF.coord 1)))) fun _ => Iff.rfl
  by_contra hn
  obtain ⟨hp,hq,hpq,e,he,hpe⟩ := h
  obtain ⟨x,hx,y,hy,f,hf,hxy⟩ := S.proj_hits hp hq hpq
    (fun h => hp.1 (h.symm ▸ he)) (fun h => hq.1 (h.symm ▸ he)) hpe
    ((not_gen_iff S.mul S.conn hd).mp hn) hY
  exact hx ⟨y,hy,e,he,f,hf,hpe,hxy⟩
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q x y z : G}
theorem ev {X : Set G} (h : Gen R X) : ∀ᶠ x in genF R, x ∈ X :=
  mem_genF.mpr ⟨X,subset_rfl,h⟩
theorem ev_nice : ∀ᶠ x in genF R, S.Nice x := ev S.nice
include S in
theorem ev_ne (p : G) : ∀ᶠ x in genF R, x ≠ p := ev (S.gen_ne p)
include S in
theorem off_plane (g : G) : ∀ᶠ x in genF R, x ∉ plane i g :=
  ev (Gen.lmul S.mul g⁻¹ (gen_not_Inv R S.mul S.conn S.proper S.dC
    S.infC S.D.ti S.fin S.comm S.div S.D))
include S in
theorem third_from {f : G} (hf : f ∈ Inv i) :
    ∀ᶠ u in genF R, ∃ j, Third i f (u * i * u⁻¹) j := by
  obtain ⟨k,rfl⟩ := hf
  have h := gen_third R S.mul S.conn S.proper S.dC S.infC S.D.ti S.fin S.comm S.div S.D
  filter_upwards [ev (Gen.lmul S.mul k⁻¹ h)] with u hu
  obtain ⟨j,hj⟩ := hu
  have e := hj.conj k
  rw [show k * (k⁻¹ * u * i * (k⁻¹ * u)⁻¹) * k⁻¹ = u * i * u⁻¹ by group] at e
  exact ⟨_,e⟩
theorem trace_third (hp : S.Nice p) {f : G} (hf : f ∈ Inv i) :
    ∀ᶠ x in genF R, ∃ f' ∈ Inv i, S.D.geo.Col p x f' ∧ ∃ j, Third i f f' j := by
  let A := {x | ∃ f' ∈ Inv i, S.D.geo.Col p x f' ∧ ∃ j, Third i f f' j}
  have hd : IsDefinable L (S1 A) := by
    have h : IsDefinable L {z : Fin 2 → G | ∃ j, Third i f (z 1) j} :=
      def_subst (F := fun z : Fin 2 → G => ![f,z 1])
        (Fin.forall_fin_two.mpr ⟨DF.const f, DF.coord 1⟩) (def_third S.mul i)
    exact def_congr (def_ex ((DF.mem (DF.coord 1) (def_Inv S.mul i)).inter
      ((def_col_term S.mul S.dC S.D (DF.const p) (DF.coord 0) (DF.coord 1)).inter h))) fun _ => Iff.rfl
  apply ev (X := A)
  by_contra hn
  obtain ⟨u,⟨l,hl,hp',hf',hd',hr⟩,h3⟩ :=
    ((S.slice hp ((not_gen_iff S.mul S.conn hd).mp hn)).and (S.third_from hf)).exists
  obtain ⟨x,⟨hx,hnx⟩,-⟩ := S.onLine hl hd' hr Set.inter_subset_left
  exact hnx ⟨_,⟨u,rfl⟩,⟨l,hl,hp',hx,hf'⟩,h3⟩
structure Good (p q x : G) : Prop where
  pair : S.Pair p q
  nice : S.Nice x
  ne : p ≠ x
  nc : ¬ S.D.geo.Col p q x
  cop : ∃ g, p ∈ plane i g ∧ q ∈ plane i g ∧ x ∈ plane i g
theorem good (h : S.Pair p q) : ∀ᶠ x in genF R, S.Good p q x := by
  filter_upwards [ev (S.tri h.2.2.1 h.col), S.ev_nice, S.ev_ne p] with x hx hx' hx''
  exact ⟨h,hx',Ne.symm hx'',hx.2,hx.1⟩
theorem Good.unique {S : Space R C a i} (h : S.Good p q x) (r : S.Par p q x y) (r' : S.Par p q x z) :
    y = z :=
  Geo.Par.unique (Dih.isPlane_Inv i) h.pair.1.1 h.pair.2.1.1 h.nice.1 h.pair.2.2.1 h.ne h.nc r r'
theorem fourth_ev (h : S.Pair p q) {P : G → Prop} (hY : ∀ᶠ y in genF R, P y) :
    ∀ᶠ x in genF R, ∃ y, P y ∧ S.Par p q x y := by
  obtain ⟨Y,hYP,hY⟩ := hY
  filter_upwards [ev (S.fourth h hY)] with x hx
  obtain ⟨y,hy,he⟩ := hx
  exact ⟨y,hYP hy,he⟩
theorem nons (h : S.Pair p q) {P : G → Prop} (hY : ∀ᶠ y in genF R, P y) :
    ∀ᶠ x in genF R, ∀ y, S.Par p q x y → P y := by
  filter_upwards [S.good h, S.fourth_ev h hY] with x hx ⟨z,hz,r⟩ y r'
  rwa [hx.unique r' r]
theorem ne_diag (h : S.Good p q x) (r : S.Par p q x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,f,hf,_,_,⟨l,hl,hp,hx,hfl⟩,m,hm,hq,hx',hfm⟩ := r
  have hxf : x ≠ f := fun e => h.nice.1 (e.symm ▸ hf)
  rw [← S.D.f1 hl hm hxf hx hfl hx' hfm] at hq
  exact h.nc ⟨l,hl,hp,hq,hx⟩
theorem pair_xy (h : S.Good p q x) (hy : S.Nice y) (r : S.Par p q x y) : S.Pair x y :=
  ⟨h.nice,hy,S.ne_diag h r,by
    obtain ⟨e,he,_,_,_,hxy,-⟩ := r
    exact ⟨e,he,hxy⟩⟩
theorem pair_px (h : S.Good p q x) (r : S.Par p q x y) : S.Pair p x :=
  ⟨h.pair.1,h.nice,h.ne,by
    obtain ⟨_,_,f,hf,_,_,hpx,-⟩ := r
    exact ⟨f,hf,hpx⟩⟩
theorem gen_section (h : S.Pair p x) :
    ∀ᶠ x' in genF R, ∃ A, S.D.geo.Plane A ∧ p ∈ A ∧ x ∈ A ∧ x' ∈ A ∧
      ¬ S.D.geo.Col p x x' ∧ S.D.geo.Line (A ∩ Inv i) := by
  obtain ⟨hp,hx,hpx,f,hf,hpxf⟩ := h
  have hc : S.D.geo.Col p x p := by
    obtain ⟨l,hl,hp',hx',-⟩ := hpxf
    exact ⟨l,hl,hp',hx',hp'⟩
  filter_upwards [S.trace_third hp hf,ev (S.tri hpx hc),S.ev_ne p] with x' h1 h2 hne
  obtain ⟨f',hf',hx'f',j,hj,hjf,hjf'⟩ := h1
  obtain ⟨⟨g,hpg,hxg,hx'g⟩,hn⟩ := h2
  have hff := Geo.trace_ne hp.1 hf hpxf hx'f' hn
  obtain ⟨l,hl,hfl,hf'l⟩ := (Dih.exists_line_iff C f f').mpr
    ((S.D.collinear_Inv_iff hf hf' hff).mpr
      ⟨j,hj,hjf.1.symm,Ne.symm hjf.2,hjf'.1.symm,Ne.symm hjf'.2⟩)
  have hgi : plane i g ≠ Inv i := fun h => hp.1 (h ▸ hpg)
  refine ⟨plane i g,⟨g,rfl⟩,hpg,hxg,hx'g,hn,?_⟩
  rw [S.D.f3 hl ⟨g,rfl⟩ (Dih.isPlane_Inv i) hgi hff hfl hf'l
    (hpxf.mem_plane ⟨g,rfl⟩ hpx hpg hxg) (hx'f'.mem_plane ⟨g,rfl⟩ (Ne.symm hne) hpg hx'g) hf hf']
  exact hl
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q x y z : G}
structure Rect (p q x y : G) : Prop where
  base : S.Good p q x
  rel : S.Par p q x y
  nice : S.Nice y
variable {S} in
theorem Good.swap (h : S.Good p q x) (r : S.Par p q x y) : S.Good p x q := by
  obtain ⟨g,hg,hq,hx⟩ := h.cop
  exact ⟨S.pair_px h r,h.pair.2.1,h.pair.2.2.1,fun he => h.nc he.swap23,g,hg,hx,hq⟩
namespace Rect
variable {S}
theorem swap (h : S.Rect p q x y) : S.Rect p x q y :=
  ⟨h.base.swap h.rel, h.rel.symm_qx, h.nice⟩
theorem xy (h : S.Rect p q x y) : S.Pair x y := S.pair_xy h.base h.nice h.rel
theorem qy (h : S.Rect p q x y) : S.Pair q y := h.swap.xy
theorem px (h : S.Rect p q x y) : S.Pair p x := h.swap.base.pair
theorem flip (h : S.Rect p q x y) : S.Rect q p y x := by
  have hb := h.base
  refine ⟨⟨hb.pair.flip,h.nice,h.qy.2.2.1,?_,?_⟩,h.rel.symm_pq,hb.nice⟩
  · obtain ⟨e,he,_,_,⟨l,hl,hp,hq,hel⟩,⟨m,hm,hx,hy,hem⟩,-⟩ := h.rel
    rintro ⟨d,hd,hqd,hpd,hyd⟩
    have hye : y ≠ e := fun h' => h.nice.1 (h'.symm ▸ he)
    rw [S.D.f1 hd hl hb.pair.2.2.1 hpd hqd hp hq] at hyd
    rw [S.D.f1 hm hl hye hy hem hyd hel] at hx
    exact hb.nc ⟨l,hl,hp,hq,hx⟩
  · obtain ⟨g,hp,hq,hx⟩ := hb.cop
    obtain ⟨e,he,_,_,hc,hc',-⟩ := h.rel
    have hxne : x ≠ e := fun e' => hb.nice.1 (e'.symm ▸ he)
    exact ⟨g,hq,hp,hc'.swap23.mem_plane ⟨g,rfl⟩ hxne hx
      (hc.mem_plane ⟨g,rfl⟩ hb.pair.2.2.1 hp hq)⟩
theorem rot (h : S.Rect p q x y) : S.Rect x y p q := h.swap.flip.swap
theorem travel (h : S.Rect p q x y) (r : S.Par p q x z) : z = y :=
  h.base.unique r h.rel
end Rect
theorem gen_rect (h : S.Pair p q) : ∀ᶠ x in genF R, ∃ y, S.Rect p q x y := by
  filter_upwards [S.good h, S.fourth_ev h S.ev_nice] with x hx ⟨y,hy,hr⟩
  exact ⟨y,hx,hr,hy⟩
theorem d_fixed (h : S.Rect p q x y) :
    ∀ᶠ x' in genF R, ∀ y', S.Par p q x' y' → S.Par x y x' y' := by
  have hb := h.base
  obtain ⟨g0,hp0,hq0,hx0⟩ := hb.cop
  have hY := (ev (S.tri h.qy.2.2.1 h.qy.col)).and
    ((S.ev_ne q).and (S.gen_pair h.nice))
  filter_upwards [S.gen_section h.px, S.off_plane g0, S.gen_pair hb.nice,
    ev (S.tri h.xy.2.2.1 h.xy.col), S.ev_ne p, S.nons hb.pair hY] with
      x' ⟨P,hP,hp1,hx1,hx1',hn,hm⟩ hoff hxx h3 hpx' hny y' hr'
  obtain ⟨⟨⟨g2,hq2,hy2,hy2'⟩,_⟩,hqy',hyy⟩ := hny y' hr'
  obtain ⟨⟨g3,hx3,hy3,hx3'⟩,_⟩ := h3
  have hq3 : q ∉ plane i g3 := by
    intro hq
    obtain ⟨e,he,_,_,⟨l,hl,hpl,hql,hel⟩,hc,-⟩ := h.rel
    have he3 := hc.mem_plane ⟨g3,rfl⟩ h.xy.2.2.1 hx3 hy3
    have hqe : q ≠ e := fun e' => hb.pair.2.1.1 (e'.symm ▸ he)
    have hp3 := S.D.f2 hl ⟨g3,rfl⟩ hqe hql hel hq he3 hpl
    have e' := Geo.plane_unique (S := S.D.geo) ⟨g3,rfl⟩ ⟨g0,rfl⟩ hl hb.pair.2.2.1
      hpl hql (show x ∉ l from fun hx => hb.nc ⟨l,hl,hpl,hql,hx⟩)
      hp3 hq hx3 hp0 hq0 hx0
    exact hoff (e' ▸ hx3')
  obtain ⟨r,hr,hc⟩ := hxx.2.2.2
  have hly : ∃ l, S.D.geo.Line l ∧ y ∈ l ∧ y' ∈ l := by
    obtain ⟨l,hl,hy,hy',-⟩ := hyy.col
    exact ⟨l,hl,hy,hy'⟩
  exact Geo.lemmaD (S := S.D.geo) (Dih.isPlane_Inv i) hP ⟨g2,rfl⟩ ⟨g3,rfl⟩ hm rfl
    hp1 hx1 hx1' hq2 hy2 hy2' hx3 hy3 hx3' hq3 hb.pair.1.1 hb.nice.1 hxx.2.1.1
    hb.pair.2.2.1 h.xy.2.2.1 h.qy.2.2.1 (Ne.symm hqy') hyy.2.2.1 hn hb.ne (Ne.symm hpx')
    hxx.2.2.1 hr hc hly h.rel hr'
theorem relay (h : S.Rect p q x y) :
    ∀ᶠ c in genF R, ∀ z, S.Par x y c z → S.Par p q c z := by
  filter_upwards [S.d_fixed h, S.gen_rect h.base.pair, S.good h.xy] with c hc ⟨u,hu⟩ hxy z hz
  rw [hxy.unique hz (hc u hu.rel)]
  exact hu.rel
theorem d_gen : ∀ᶠ p in genF R, ∀ᶠ q in genF R, ∀ᶠ x in genF R, ∀ᶠ x' in genF R,
    ∀ y y', S.Par p q x y → S.Par p q x' y' → S.Par x y x' y' := by
  filter_upwards [S.ev_nice] with p hp
  filter_upwards [S.gen_pair hp] with q hq
  filter_upwards [S.gen_rect hq] with x ⟨y,hy⟩
  filter_upwards [S.d_fixed hy] with x' h y₁ y₂ h1 h2
  rw [hy.travel h1]
  exact h y₂ h2
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q x y z : G}
theorem both (h : S.Rect p q x y) :
    ∀ᶠ b in genF R, ∀ u v, S.Par p q b u → S.Par b u x v → S.Par p q x v := by
  filter_upwards [S.d_fixed h, S.good h.xy, S.nons h.base.pair S.ev_nice] with b hb hxy hn u v h1 h2
  have h3 : S.Rect x y b u := ⟨hxy,hb _ h1,hn _ h1⟩
  rw [h3.rot.travel h2]
  exact h.rel
theorem genPar : GenPar (genF R) S.Par where
  flip := fun h => h.symm_pq
  swap := fun h => h.symm_px
  trans := fun h => h.symm_qx
  ex := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with x hx
    filter_upwards [S.gen_rect hx] with q ⟨y,hy⟩
    exact ⟨y,hy.swap.rel⟩
  uniq := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with x hx
    filter_upwards [S.good hx] with q hq z w hz hw
    exact hq.unique hz.symm_qx hw.symm_qx
  uniq' := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with x hx
    filter_upwards [S.gen_rect hx] with q ⟨y,hy⟩ w z hw hz
    rw [hy.swap.travel hw] at hz
    exact hy.swap.flip.travel hz.symm_pq
  nons := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with x hx B hB
    filter_upwards [S.nons hx (P := fun y => y ∈ B) hB] with q hq w h
    exact hq w h.symm_qx
  tr1 := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with x hx
    filter_upwards [S.gen_rect hx] with q ⟨u,hu⟩
    filter_upwards [S.relay hu.swap] with c hc y z hy hz
    rw [hu.swap.travel hy] at hz
    exact hc z hz
  tr2 := by
    filter_upwards [S.ev_nice] with p hp
    filter_upwards [S.gen_pair hp] with c hc
    filter_upwards [S.gen_rect hc] with q ⟨z,hz⟩
    exact S.both hz.swap
theorem tr3 : Tr3 (genF R) S.Par := by
  filter_upwards [S.ev_nice] with p hp
  filter_upwards [S.gen_pair hp] with q hq
  filter_upwards [S.gen_rect hq] with x ⟨u,hu⟩
  filter_upwards [S.gen_rect hq, S.d_fixed hu, S.good hu.xy] with y ⟨v,hv⟩ hd hg
  have hr : S.Rect x u y v := ⟨hg,hd _ hv.rel,hv.nice⟩
  filter_upwards [S.d_fixed hr.swap] with m hm u' v' z h1 h2 h3
  rw [hu.travel h1,hv.travel h2]
  exact hm z h3
theorem genCol : GenCol (genF R) S.D.geo.Col (Inv i) where
  refl := by
    intro e _
    filter_upwards [ev (S.bright e)] with x hx
    obtain ⟨_,l,hl,he,hx',_⟩ := S.linked hx
    exact ⟨l,hl,hx',he,hx'⟩
  symm := by
    rintro e _ x y ⟨l,hl,hx,he,hy⟩
    exact ⟨l,hl,hy,he,hx⟩
  trans := by
    rintro e _ x y z hne ⟨l,hl,hx,he,hy⟩ ⟨m,hm,hy',he',hz⟩
    rw [← S.D.f1 hl hm hne hy he hy' he'] at hz
    exact ⟨l,hl,hx,he,hz⟩
  ne := fun e _ => S.ev_ne e
  sep := by
    intro e he f hf hef
    filter_upwards [S.ev_nice] with x hx y ⟨l,hl,hxl,hel,hyl⟩ ⟨m,hm,hxm,hfm,hym⟩
    by_contra hne
    rw [← S.D.f1 hl hm hne hyl hxl hym hxm] at hfm
    exact hx.1 (S.D.f2 hl (Dih.isPlane_Inv i) hef hel hfm he hf hxl)
def Single (p q x y : G) := S.Par p q x y ∧ ∀ z, S.Par p q x z → y = z
noncomputable def tau (p q x : G) : G := by
  classical
  exact if h : ∃ y, S.Single p q x y then h.choose else 1
theorem tau_graph {p q x y : G} :
    S.tau p q x = y ↔ S.Single p q x y ∨ (¬ ∃ z, S.Single p q x z) ∧ y = 1 := by
  classical
  unfold tau
  split_ifs with h
  · exact ⟨fun e => Or.inl (e ▸ h.choose_spec), fun he =>
      h.choose_spec.2 y (he.resolve_right (fun hn => hn.1 h)).1⟩
  · exact ⟨fun e => Or.inr ⟨h,e.symm⟩, fun he => (he.resolve_left fun h1 => h ⟨y,h1⟩).2.symm⟩
theorem def_single :
    IsDefinable L {z : Fin 4 → G | S.Single (z 0) (z 1) (z 2) (z 3)} := by
  have hd : IsDefinable L {z : Fin 5 → G | S.Par (z 0) (z 1) (z 2) (z 4) ∧ z 3 ≠ z 4} :=
    (S.defPar (DF.coord 0) (DF.coord 1) (DF.coord 2) (DF.coord 4)).inter
      (def_coord_eq 3 4).compl
  refine def_congr ((def_par S.mul S.dC S.D).inter (def_ex hd).compl) fun z => ?_
  refine and_congr_right fun _ => ⟨fun h ⟨v,hv,hn⟩ => hn (h v hv), ?_⟩
  intro h v hv
  by_contra hn
  exact h ⟨v,hv,hn⟩
theorem def_tau :
    IsDefinable L {z : Fin 4 → G | S.tau (z 0) (z 1) (z 2) = z 3} := by
  have hd : IsDefinable L {z : Fin 3 → G | ∃ y, S.Single (z 0) (z 1) (z 2) y} :=
    def_congr (def_ex S.def_single) fun _ => Iff.rfl
  have hn := hd.compl.preimage_comp (fun j : Fin 3 => j.castSucc)
  exact def_congr (S.def_single.union (hn.inter (def_coord_const 3 (1 : G)))) fun _ => S.tau_graph
theorem Rect.tau {S : Space R C a i} (h : S.Rect p q x y) : S.tau p q x = y :=
  S.tau_graph.mpr (Or.inl ⟨h.rel,fun _ r => h.base.unique h.rel r⟩)
theorem tau_rect (h : S.Pair p q) : ∀ᶠ x in genF R, S.Rect p q x (S.tau p q x) := by
  filter_upwards [S.gen_rect h] with x ⟨y,hy⟩
  rwa [hy.tau]
theorem tau_tend (h : S.Pair p q) : Tendsto (S.tau p q) (genF R) (genF R) := by
  intro B hB
  change ∀ᶠ x in genF R, S.tau p q x ∈ B
  filter_upwards [S.tau_rect h, S.nons h (P := fun y => y ∈ B) hB] with x hx hx'
  exact hx' _ hx.rel
theorem tau_mem (h : S.Pair p q) : (S.tau p q : Function.End G) ∈ (defAdm R).S :=
  mem_defAdm.mpr ⟨def_subst (F := fun z : Fin 2 → G => ![p,q,z 0,z 1])
    (Fin.forall_fin_succ.mpr ⟨DF.const p, Fin.forall_fin_succ.mpr ⟨DF.const q,
      Fin.forall_fin_two.mpr ⟨DF.coord 0,DF.coord 1⟩⟩⟩) S.def_tau, S.tau_tend h⟩
theorem tau_inv (h : S.Pair p q) : ∀ᶠ x in genF R, S.tau q p (S.tau p q x) = x := by
  filter_upwards [S.tau_rect h] with x hx
  exact hx.flip.tau
noncomputable def unit (h : S.Pair p q) : (defAdm R).Grp :=
  (defAdm R).ofInv _ _ (S.tau_mem h) (S.tau_mem h.flip) (S.tau_inv h.flip) (S.tau_inv h)
theorem unit_fn (h : S.Pair p q) : (defAdm R).fn (S.unit h) =ᶠ[genF R] S.tau p q :=
  (defAdm R).fn_ofInv _ _ (S.tau_mem h) (S.tau_mem h.flip) (S.tau_inv h.flip) (S.tau_inv h)
theorem unit_rect (h : S.Pair p q) :
    ∀ᶠ x in genF R, S.Rect p q x ((defAdm R).fn (S.unit h) x) := by
  filter_upwards [S.tau_rect h, S.unit_fn h] with x hx he
  rwa [he]
theorem unit_T (h : S.Pair p q) : S.unit h ∈ (defAdm R).T S.genPar := by
  apply ((defAdm R).mem_T S.genPar).mpr
  filter_upwards [S.unit_rect h] with x hx
  filter_upwards [S.unit_rect h,S.d_fixed hx,S.good hx.xy] with y hy hd hg
  have hr : S.Rect x _ y _ := ⟨hg,hd _ hy.rel,hy.nice⟩
  filter_upwards [S.d_fixed hr.swap] with m hm z hz
  exact (hm z hz.symm_qx).symm_px.symm_qx
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q x y z : G}
abbrev V := Additive ((defAdm R).T S.genPar)
instance commV : AddCommGroup S.V := @Additive.addCommGroup _ ((defAdm R).commT S.genPar)
noncomputable def act (v : S.V) : G → G := (defAdm R).fn v.toMul.val
theorem act_tend (v : S.V) : Tendsto (S.act v) (genF R) (genF R) :=
  (defAdm R).fn_tend _
theorem act_add (v w : S.V) : ∀ᶠ x in genF R, S.act (v+w) x = S.act v (S.act w x) :=
  (defAdm R).fn_mul _ _
theorem extVect {v w : S.V} (h : S.act v =ᶠ[genF R] S.act w) : v = w :=
  Additive.toMul.injective (Subtype.ext ((defAdm R).ext_fn h))
noncomputable def delta (p q : G) : S.V := by
  classical
  exact if h : S.Pair p q then Additive.ofMul ⟨S.unit h, S.unit_T h⟩ else 0
theorem delta_fn (h : S.Pair p q) : S.act (S.delta p q) =ᶠ[genF R] S.tau p q := by
  classical
  unfold delta
  rw [dif_pos h]
  exact S.unit_fn h
theorem delta_rect (h : S.Pair p q) :
    ∀ᶠ x in genF R, S.Rect p q x (S.act (S.delta p q) x) := by
  filter_upwards [S.delta_fn h, S.tau_rect h] with x he h'
  rwa [he]
theorem rect_eq (h : S.Rect p q x y) : S.delta p q = S.delta x y := by
  apply S.extVect
  filter_upwards [S.delta_rect h.base.pair, S.delta_rect h.xy, S.d_fixed h] with u h1 h2 h3
  exact h2.travel (h3 _ h1.rel)
theorem delta_inj (h : S.Pair p x) (h' : S.Pair q x) (e : S.delta p x = S.delta q x) : p = q := by
  obtain ⟨r,h1,h2⟩ := ((S.delta_rect h).and (S.delta_rect h')).exists
  rw [e] at h1
  exact h2.flip.rot.travel h1.flip.rot.rel
theorem delta_ne (h : S.Pair p q) : S.delta p q ≠ 0 := by
  intro hz
  obtain ⟨r,h1,h2⟩ := ((S.delta_rect h).and (defAdm R).fn_one).exists
  have ht : S.act (S.delta p q) r = r := by rw [hz]; exact h2
  exact h1.xy.2.2.1 ht.symm
theorem df_unary {f : G → G} (hf : IsDefinable L {z : Fin 2 → G | f (z 0) = z 1})
    {α : Type} (i : α) : DF L (fun z : α → G => f (z i)) :=
  ⟨fun e j => hf.preimage_comp ![e i,j]⟩
theorem df_tau {α : Type} (p : G) (j k : α) :
    DF L (fun z : α → G => S.tau p (z j) (z k)) := by
  have h : IsDefinable L {z : Fin 3 → G | S.tau p (z 0) (z 1) = z 2} :=
    def_subst (F := fun z : Fin 3 → G => ![p,z 0,z 1,z 2])
      (Fin.forall_fin_succ.mpr ⟨DF.const p, Fin.forall_fin_succ.mpr ⟨DF.coord 0,
        Fin.forall_fin_two.mpr ⟨DF.coord 1,DF.coord 2⟩⟩⟩) S.def_tau
  exact ⟨fun e l => h.preimage_comp ![e j,e k,l]⟩
theorem change_base (h : S.Pair p q) :
    ∀ᶠ r in genF R, S.delta q r + S.delta p q = S.delta p r := by
  have hd : IsDefinable L {z : Fin 2 → G |
      S.Par q (z 1) (S.tau p q (z 0)) (S.tau p (z 1) (z 0))} :=
    S.defPar (DF.const q) (DF.coord 1)
      (df_unary (f := S.tau p q) (mem_defAdm.mp (S.tau_mem h)).1 0) (S.df_tau p 1 0)
  have h1 : ∀ᶠ r in genF R, ∀ᶠ u in genF R, S.Par q r (S.tau p q u) (S.tau p r u) := by
    refine (eventually_swap (P := fun u r => S.Par q r (S.tau p q u) (S.tau p r u))
      S.mul S.conn hd).mp ?_
    filter_upwards [S.tau_rect h] with u hu
    filter_upwards [S.d_fixed hu.swap, S.tau_rect hu.px] with r hr hr'
    have hr1 : S.tau p r u = S.tau p u r := hr'.swap.tau
    rw [hr1]
    exact (hr _ hr'.rel).symm_qx
  filter_upwards [h1, S.gen_pair h.1, S.gen_pair h.2.1] with r hr hpr hqr
  apply S.extVect
  filter_upwards [S.act_add (S.delta q r) (S.delta p q), S.delta_fn h, S.delta_fn hpr,
    hr, (S.tau_tend h).eventually (S.delta_rect hqr)] with u h2 h3 h4 h5 h6
  rw [h2,h3,h4]
  exact (h6.travel h5).symm
theorem delta_diff (h : S.Pair p q) :
    ∀ᶠ r in genF R, S.delta p r - S.delta q r = S.delta p q := by
  filter_upwards [S.change_base h] with r hr
  rw [← hr]; abel
theorem diff_exists (hp : S.Nice p) (hq : S.Nice q) :
    ∃ v : S.V, ∀ᶠ r in genF R, S.delta p r - S.delta q r = v := by
  obtain ⟨x,hx,hy⟩ := ((S.gen_pair hp).and (S.gen_pair hq)).exists
  refine ⟨S.delta p x - S.delta q x,?_⟩
  filter_upwards [S.change_base hx,S.change_base hy] with r h1 h2
  rw [← h1,← h2]; abel
noncomputable def origin : G := S.nice.nonempty.choose
theorem origin_nice : S.Nice S.origin := S.nice.nonempty.choose_spec
noncomputable def pt (p : G) : S.V := by
  classical
  exact if h : S.Nice p then (S.diff_exists S.origin_nice h).choose else 0
theorem pt_rule (h : S.Nice p) :
    ∀ᶠ r in genF R, S.delta S.origin r - S.delta p r = S.pt p := by
  classical
  unfold pt
  rw [dif_pos h]
  exact (S.diff_exists S.origin_nice h).choose_spec
theorem pt_inj (hp : S.Nice p) (hq : S.Nice q) (e : S.pt p = S.pt q) : p = q := by
  obtain ⟨r,h1,h2,h3,h4⟩ := ((S.pt_rule hp).and ((S.pt_rule hq).and
    ((S.gen_pair hp).and (S.gen_pair hq)))).exists
  exact S.delta_inj h3 h4 (sub_right_inj.mp (h1.trans (e.trans h2.symm)))
theorem pt_sub (h : S.Pair p q) : S.pt q - S.pt p = S.delta p q := by
  obtain ⟨r,h1,h2,h3⟩ := ((S.pt_rule h.1).and ((S.pt_rule h.2.1).and (S.delta_diff h))).exists
  rw [← h1,← h2,← h3]; abel
theorem rect_sub (h : S.Rect p q x y) : S.pt y - S.pt x = S.pt q - S.pt p := by
  rw [S.pt_sub h.base.pair, S.pt_sub h.xy, S.rect_eq h]
theorem act_pt (v : S.V) :
    ∀ᶠ p in genF R, S.pt (S.act v p) = S.pt p + v := by
  have ht : TP (genF R) S.Par (S.act v) := v.toMul.property
  have hv : IsDefinable L {z : Fin 2 → G | S.act v (z 0) = z 1} :=
    (mem_defAdm.mp ((defAdm R).fn_mem v.toMul.val)).1
  filter_upwards [ht,S.ev_nice,(S.act_tend v).eventually S.ev_nice] with p ht' hp hp'
  have hd : IsDefinable L {z : Fin 2 → G |
      S.Par (z 1) (S.act v p) (S.tau p (z 1) (z 0)) (S.act v (z 0))} :=
    S.defPar (DF.coord 1) (DF.const _) (S.df_tau p 1 0) (df_unary (f := S.act v) hv 0)
  have h1 : ∀ᶠ q in genF R, ∀ᶠ x in genF R, S.Par q (S.act v p) (S.tau p q x) (S.act v x) := by
    refine (eventually_swap (P := fun x q => S.Par q (S.act v p) (S.tau p q x) (S.act v x))
      S.mul S.conn hd).mp ?_
    filter_upwards [ht',S.gen_pair hp] with x hx hpx
    filter_upwards [hx,S.tau_rect hpx] with q hq hq'
    rw [hq'.swap.tau]
    exact hq _ hq'.swap.rel
  obtain ⟨q,hq,hpq,hpq'⟩ := (h1.and ((S.gen_pair hp).and (S.gen_pair hp'))).exists
  have h2 : S.delta q (S.act v p) + S.delta p q = v := by
    apply S.extVect
    filter_upwards [S.act_add (S.delta q (S.act v p)) (S.delta p q), S.delta_fn hpq,
      hq,(S.tau_tend hpq).eventually (S.delta_rect hpq'.flip)] with x h3 h4 h5 h6
    rw [h3,h4]
    exact (h6.travel h5).symm
  rw [← S.pt_sub hpq'.flip,← S.pt_sub hpq] at h2
  rw [sub_add_sub_cancel] at h2
  exact sub_eq_iff_eq_add'.mp h2
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q x y z : G}
def dir (e : Inv i) : AddSubgroup S.V where
  carrier := {v | v.toMul.val ∈ (defAdm R).Te S.genPar S.genCol e e.2}
  zero_mem' := ((defAdm R).Te S.genPar S.genCol e e.2).one_mem
  add_mem' := fun {v u} h k => ((defAdm R).Te S.genPar S.genCol e e.2).mul_mem (x := v.toMul.val) (y := u.toMul.val) h k
  neg_mem' := fun {v} h => ((defAdm R).Te S.genPar S.genCol e e.2).inv_mem (x := v.toMul.val) h
theorem in_dir {e : Inv i} {v : S.V} :
    v ∈ S.dir e ↔ ∀ᶠ p in genF R, S.D.geo.Col p e (S.act v p) :=
  ⟨fun h => h.2,fun h => ⟨v.toMul.property,h⟩⟩
theorem dir_sep {e f : Inv i} {v : S.V} (he : v ∈ S.dir e) (hf : v ∈ S.dir f)
    (hne : v ≠ 0) : e = f := by
  by_contra h
  have h1 : v.toMul.val ∈ (defAdm R).Te S.genPar S.genCol e e.2 ⊓
      (defAdm R).Te S.genPar S.genCol f f.2 := ⟨he,hf⟩
  rw [(defAdm R).Te_inf S.genPar S.genCol e.2 f.2 (fun eq => h (Subtype.ext eq)),
    Subgroup.mem_bot] at h1
  exact hne (Additive.toMul.injective (Subtype.ext h1))
theorem col_dir (hp : S.Nice p) (hq : S.Nice q) {e : Inv i}
    (hc : S.D.geo.Col p q e) : S.pt q - S.pt p ∈ S.dir e := by
  by_cases h : p = q
  · rw [h,sub_self]; exact (S.dir e).zero_mem
  have hpq : S.Pair p q := ⟨hp,hq,h,e,e.2,hc⟩
  rw [S.pt_sub hpq]
  apply S.in_dir.mpr
  filter_upwards [S.delta_rect hpq] with x hx
  obtain ⟨f,hf,_,_,h1,h2,-⟩ := hx.rel
  have eq := Geo.meet_unique (Dih.isPlane_Inv i) hp.1 h e.2 hf hc h1
  rw [eq]
  exact h2.swap23
theorem pair_dir (h : S.Pair p q) :
    ∃ e : Inv i, S.pt q - S.pt p ∈ S.dir e ∧ S.D.geo.Col p q e := by
  obtain ⟨e,he,hc⟩ := h.2.2.2
  exact ⟨⟨e,he⟩,S.col_dir h.1 h.2.1 hc,hc⟩
theorem dir_col (h : S.Pair p q) {e : Inv i} (hv : S.pt q - S.pt p ∈ S.dir e) :
    S.D.geo.Col p q e := by
  obtain ⟨f,hf,hc⟩ := S.pair_dir h
  rw [S.dir_sep hv hf (by rw [S.pt_sub h]; exact S.delta_ne h)]
  exact hc
noncomputable def vf : Filter S.V := map S.pt (genF R)
instance vf_neBot : S.vf.NeBot := Filter.map_neBot
theorem vf_iff {P : S.V → Prop} : (∀ᶠ v in S.vf, P v) ↔ ∀ᶠ x in genF R, P (S.pt x) := Iff.rfl
theorem shift (v : S.V) : Tendsto (fun t => t + v) S.vf S.vf := by
  intro B hB
  change ∀ᶠ x in genF R, S.pt x + v ∈ B
  have h : ∀ᶠ x in genF R, S.pt x ∈ B := hB
  filter_upwards [(S.act_tend v).eventually h, S.act_pt v] with x hx he
  rwa [← he]
theorem org_zero : S.pt S.origin = 0 := by
  obtain ⟨r,hr⟩ := (S.pt_rule S.origin_nice).exists
  rw [← hr, sub_self]
theorem ev_dir : ∀ᶠ v in S.vf, ∃ e : Inv i, v ∈ S.dir e := by
  apply S.vf_iff.mpr
  filter_upwards [S.gen_pair S.origin_nice] with x hx
  obtain ⟨e,he,_⟩ := S.pair_dir hx
  rw [S.org_zero,sub_zero] at he
  exact ⟨_,he⟩
theorem ev_dir_avoid (e : Inv i) : ∀ᶠ v in S.vf, v ∉ S.dir e := by
  obtain ⟨p,hp,hb⟩ := (S.nice.inter (S.bright e)).nonempty
  obtain ⟨hep,l,hl,hel,hpl,-⟩ := S.linked hb
  have h : ∀ᶠ v in S.vf, v - S.pt p ∉ S.dir e := by
    apply S.vf_iff.mpr
    filter_upwards [S.gen_pair hp, ev (S.tri hep ⟨l,hl,hel,hpl,hel⟩)] with x hx ht hmem
    exact ht.2 (S.dir_col hx hmem).swap23.swap12
  filter_upwards [(S.shift (S.pt p)).eventually h] with v hv
  simpa only [add_sub_cancel_right] using hv
theorem ev_many {t : S.V} (ht : t ≠ 0) :
    ∀ᶠ v in S.vf, ∃ e f : Inv i, e ≠ f ∧ v ∈ S.dir e ∧ v + t ∈ S.dir f := by
  by_cases h : ∃ e : Inv i, t ∈ S.dir e
  · obtain ⟨k,hk⟩ := h
    filter_upwards [S.ev_dir,(S.shift t).eventually S.ev_dir, S.ev_dir_avoid k]
      with v ⟨e,he⟩ ⟨f,hf⟩ hv
    refine ⟨e,f,?_,he,hf⟩
    rintro rfl
    have ht' : t ∈ S.dir e := (S.dir e).add_mem_cancel_left he |>.mp hf
    exact hv ((S.dir_sep ht' hk ht) ▸ he)
  · filter_upwards [S.ev_dir,(S.shift t).eventually S.ev_dir] with v ⟨e,he⟩ ⟨f,hf⟩
    refine ⟨e,f,?_,he,hf⟩
    rintro rfl
    exact h ⟨e,((S.dir e).add_mem_cancel_left he).mp hf⟩
theorem spans {U : AddSubgroup S.V} (h : ∀ᶠ v in S.vf, v ∈ U) : U = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨v,hv,hv'⟩ := (h.and ((S.shift x).eventually h)).exists
  exact (U.add_mem_cancel_left hv).mp hv'
theorem ee_inj {a' : AddMonoid.End S.V} (ha : a' ∈ EE S.dir) (h0 : a' ≠ 0) :
    Function.Injective a' := by
  refine EE_injective ?_ ?_ ha h0
  · intro e f h
    rw [eq_bot_iff]
    intro v hv
    exact AddSubgroup.mem_bot.mpr (by by_contra hn; exact h (S.dir_sep hv.1 hv.2 hn))
  · intro t ht
    apply S.spans
    filter_upwards [S.ev_many ht] with v hv
    exact AddSubgroup.subset_closure hv
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {m n : Set G} {e f : Inv i} {s t : S.V}
include S in
theorem plane_through (hm : IsLine C m) :
    ∀ᶠ p in genF R, ∃ g, m ⊆ plane i g ∧ p ∈ plane i g := by
  obtain ⟨x,k,rfl⟩ := hm
  let y := x * (k * i * k⁻¹)
  have hxy : x ≠ y := by
    intro h
    have he : k * i * k⁻¹ = 1 := mul_eq_left.mp h.symm
    exact S.D.t_ne (conj_eq_one_iff.mp he)
  have hy : y ∈ line C x k := mem_line_iff_map.mpr (by
    change x⁻¹ * (x * (k * i * k⁻¹)) ∈ _
    rw [inv_mul_cancel_left]
    exact ⟨i,S.D.t_mem,rfl⟩)
  have hx := line_self C x k
  filter_upwards [ev (S.tri hxy ⟨_,⟨x,k,rfl⟩,hx,hy,hx⟩)] with p ⟨⟨g,h1,h2,h3⟩,_⟩
  exact ⟨g,S.D.f2 ⟨x,k,rfl⟩ ⟨g,rfl⟩ hxy hx hy h1 h2,h3⟩
def InM (m : Set G) (v : S.V) : Prop :=
  ∀ᶠ p in genF R, ∀ g, m ⊆ plane i g → p ∈ plane i g → S.act v p ∈ plane i g
theorem inM_of_dir (he : e.val ∈ m) (hv : s ∈ S.dir e) : S.InM m s := by
  filter_upwards [S.ev_nice,S.in_dir.mp hv] with p hp hc g hm hpg
  exact hc.mem_plane ⟨g,rfl⟩ (fun h => hp.1 (h.symm ▸ e.2)) hpg (hm he)
theorem InM.add {S : Space R C a i} {s t : S.V} (hs : S.InM m s) (ht : S.InM m t) :
    S.InM m (s+t) := by
  filter_upwards [ht,(S.act_tend t).eventually hs,S.act_add s t] with p h1 h2 h3 g hg hp
  rw [h3]
  exact h2 g hg (h1 g hg hp)
theorem act_ne (hs : s ≠ 0) : ∀ᶠ p in genF R, p ≠ S.act s p := by
  filter_upwards [S.act_pt s] with p hp h
  exact hs (add_eq_left.mp (hp.symm.trans (congrArg S.pt h.symm)))
theorem direction_mem (hm : IsLine C m) (hmi : m ⊆ Inv i) (hs : S.InM m s)
    (hse : s ∈ S.dir e) (hne : s ≠ 0) : e.val ∈ m := by
  obtain ⟨p,⟨g,hg,hp⟩,hs',h1,h2,h3⟩ :=
    ((S.plane_through hm).and (hs.and (S.ev_nice.and ((S.in_dir.mp hse).and (S.act_ne hne))))).exists
  have he := h2.swap23.mem_plane ⟨g,rfl⟩ h3 hp (hs' g hg hp)
  obtain ⟨x,k,rfl⟩ := hm
  have hgi : plane i g ≠ Inv i := fun eq => h1.1 (eq ▸ hp)
  let y := x * (k * i * k⁻¹)
  have hxy : x ≠ y := fun h => S.D.t_ne (conj_eq_one_iff.mp
    (show k * i * k⁻¹ = 1 from mul_eq_left.mp h.symm))
  have hy : y ∈ line C x k := mem_line_iff_map.mpr (by
    dsimp [y]; rw [inv_mul_cancel_left]; exact ⟨i,S.D.t_mem,rfl⟩)
  have hx := line_self C x k
  rw [← S.D.f3 ⟨x,k,rfl⟩ ⟨g,rfl⟩ (Dih.isPlane_Inv i) hgi hxy hx hy
    (hg hx) (hg hy) (hmi hx) (hmi hy)]
  exact ⟨he,e.2⟩
theorem meetM (hm : IsLine C m) (hn : IsLine C n) (hmi : m ⊆ Inv i) (hni : n ⊆ Inv i)
    (hem : e.val ∈ m) (hen : e.val ∈ n) (hmn : m ≠ n)
    (h1 : S.InM m s) (h2 : S.InM n s) : s ∈ S.dir e := by
  apply S.in_dir.mpr
  filter_upwards [S.plane_through hm,S.plane_through hn,h1,h2,S.ev_nice,ev (S.bright e)]
    with p ⟨g,hg,hpg⟩ ⟨k,hk,hpk⟩ hs ht hp hb
  have hne : plane i g ≠ plane i k := by
    intro eq
    rw [← eq] at hk
    have hgi : plane i g ≠ Inv i := fun h => hp.1 (h ▸ hpg)
    have key : ∀ l, IsLine C l → l ⊆ plane i g → l ⊆ Inv i → plane i g ∩ Inv i = l := by
      rintro _ ⟨x,u,rfl⟩ hg' hi'
      let y := x * (u * i * u⁻¹)
      have hxy : x ≠ y := fun h => S.D.t_ne (conj_eq_one_iff.mp
        (show u * i * u⁻¹ = 1 from mul_eq_left.mp h.symm))
      have hy : y ∈ line C x u := mem_line_iff_map.mpr (by
        dsimp [y]; rw [inv_mul_cancel_left]; exact ⟨i,S.D.t_mem,rfl⟩)
      have hx := line_self C x u
      exact S.D.f3 ⟨x,u,rfl⟩ ⟨g,rfl⟩ (Dih.isPlane_Inv i) hgi hxy hx hy
        (hg' hx) (hg' hy) (hi' hx) (hi' hy)
    exact hmn ((key m hm hg hmi).symm.trans (key n hn hk hni))
  obtain ⟨hep,l,hl,he,hp',-⟩ := S.linked hb
  refine ⟨l,hl,hp',he,?_⟩
  rw [← S.D.f3 hl ⟨g,rfl⟩ ⟨k,rfl⟩ hne hep he hp' (hg hem) hpg (hk hen) hpk]
  exact ⟨hs g hg hpg,ht k hk hpk⟩
theorem evade (hm : IsLine C m) :
    ∀ᶠ v in S.vf, ∃ f : Inv i, v ∈ S.dir f ∧ f.val ∉ m := by
  obtain ⟨p,⟨g,hg,hp⟩,hp'⟩ := ((S.plane_through hm).and S.ev_nice).exists
  have h : ∀ᶠ v in S.vf, ∃ f : Inv i, v - S.pt p ∈ S.dir f ∧ f.val ∉ m := by
    apply S.vf_iff.mpr
    filter_upwards [S.gen_pair hp', S.off_plane g] with x hx hoff
    obtain ⟨f,hf,hc⟩ := S.pair_dir hx
    exact ⟨f,hf,fun h => hoff (hc.swap23.mem_plane ⟨g,rfl⟩
      (fun e => hp'.1 (e.symm ▸ f.2)) hp (hg h))⟩
  filter_upwards [(S.shift (S.pt p)).eventually h] with v hv
  simpa only [add_sub_cancel_right] using hv
theorem ev_pencil (e : Inv i) :
    ∀ᶠ v in S.vf, ∃ m, IsLine C m ∧ m ⊆ Inv i ∧ e.val ∈ m ∧ S.InM m v := by
  apply S.vf_iff.mpr
  filter_upwards [S.trace_third S.origin_nice e.2,S.ev_nice,S.ev_ne S.origin,
    S.vf_iff.mp (S.ev_dir_avoid e)] with p ⟨f,hf,hc,j,hj,h1,h2⟩ hp hn hne
  have hv := S.col_dir S.origin_nice hp (e := ⟨f,hf⟩) hc
  rw [S.org_zero,sub_zero] at hv
  have hef : e.val ≠ f := by
    intro eq
    subst f
    exact hne hv
  obtain ⟨l,hl,hel,hfl⟩ := (Dih.exists_line_iff C e f).mpr
    ((S.D.collinear_Inv_iff e.2 hf hef).mpr ⟨j,hj,h1.1.symm,Ne.symm h1.2,h2.1.symm,Ne.symm h2.2⟩)
  exact ⟨l,hl,S.D.f2 hl (Dih.isPlane_Inv i) hef hel hfl e.2 hf,hel,
    S.inM_of_dir (e := ⟨f,hf⟩) hfl hv⟩
theorem ev_nonzero : ∀ᶠ v in S.vf, v ≠ 0 := by
  apply S.vf_iff.mpr
  filter_upwards [S.ev_nice,S.ev_ne S.origin] with x hx hn h
  exact hn (S.pt_inj hx S.origin_nice (h.trans S.org_zero.symm))
theorem ee_of_generic (u : AddMonoid.End S.V)
    (h : ∀ᶠ v in S.vf, ∃ e : Inv i, v ∈ S.dir e ∧ u v ∈ S.dir e) : u ∈ EE S.dir := by
  intro e t ht
  have h1 : ∀ᶠ v in S.vf, ∃ m, IsLine C m ∧ m ⊆ Inv i ∧ e.val ∈ m ∧
      S.InM m v ∧ S.InM m (u t) := by
    filter_upwards [S.ev_pencil e,h,S.ev_nonzero,(S.shift t).eventually h,
      (S.shift t).eventually S.ev_nonzero] with v ⟨m,hm,hi,he,hv⟩ ⟨f,hf,huf⟩ hne ⟨g,hg,hug⟩ hne'
    have hf' := S.direction_mem hm hi hv hf hne
    have hg' := S.direction_mem hm hi (hv.add (S.inM_of_dir he ht)) hg hne'
    refine ⟨m,hm,hi,he,hv,?_⟩
    have hu := (S.inM_of_dir hf' ((S.dir f).neg_mem huf)).add (S.inM_of_dir hg' hug)
    rw [map_add,neg_add_cancel_left] at hu
    exact hu
  obtain ⟨v,m,hm,hi,he,-,hu⟩ := h1.exists
  obtain ⟨w,⟨n,hn,hj,he',hw,hu'⟩,⟨f,hf,hfm⟩,hne⟩ := (h1.and ((S.evade hm).and S.ev_nonzero)).exists
  refine S.meetM hm hn hi hj he he' ?_ hu hu'
  rintro rfl
  exact hfm (S.direction_mem hm hi hw hf hne)
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q r x y z : G}
structure Homot (p q r : G) : Prop where
  pq : S.Pair p q
  pr : S.Pair p r
  qr : S.Pair q r
  col : S.D.geo.Col q r p
abbrev Dil (p q r x y : G) := S.D.geo.Dil (Inv i) p q r x y
theorem defDil (p q r : G) :
    IsDefinable L {z : Fin 2 → G | S.Dil p q r (z 0) (z 1)} := by
  exact def_congr (def_ex ((DF.mem (DF.coord (2 : Fin 3)) (def_Inv S.mul i)).inter
    ((def_col_term S.mul S.dC S.D (DF.const p) (DF.coord 0) (DF.coord 1)).inter
    ((def_col_term S.mul S.dC S.D (DF.const q) (DF.coord 0) (DF.coord 2)).inter
    (def_col_term S.mul S.dC S.D (DF.const r) (DF.coord 1) (DF.coord 2)))))) fun _ => Iff.rfl
def SingleD (p q r x y : G) := S.Dil p q r x y ∧ ∀ z, S.Dil p q r x z → y = z
noncomputable def dil (p q r x : G) : G := by
  classical
  exact if h : ∃ y, S.SingleD p q r x y then h.choose else 1
theorem dil_graph :
    S.dil p q r x = y ↔ S.SingleD p q r x y ∨ (¬ ∃ z, S.SingleD p q r x z) ∧ y = 1 := by
  classical
  unfold dil
  split_ifs with h
  · exact ⟨fun e => Or.inl (e ▸ h.choose_spec), fun he =>
      h.choose_spec.2 y (he.resolve_right (fun hn => hn.1 h)).1⟩
  · exact ⟨fun e => Or.inr ⟨h,e.symm⟩, fun he => (he.resolve_left fun h1 => h ⟨y,h1⟩).2.symm⟩
theorem def_dil (p q r : G) :
    IsDefinable L {z : Fin 2 → G | S.dil p q r (z 0) = z 1} := by
  have hs : IsDefinable L {z : Fin 2 → G | S.SingleD p q r (z 0) (z 1)} := by
    have hd : IsDefinable L {z : Fin 3 → G | S.Dil p q r (z 0) (z 2) ∧ z 1 ≠ z 2} :=
      ((S.defDil p q r).preimage_comp ![0,2]).inter (def_coord_eq 1 2).compl
    refine def_congr ((S.defDil p q r).inter (def_ex hd).compl) fun z => ?_
    refine and_congr_right fun _ => ⟨fun h ⟨v,hv,hn⟩ => hn (h v hv), ?_⟩
    intro h v hv
    by_contra hn
    exact h ⟨v,hv,hn⟩
  have hd : IsDefinable L {z : Fin 1 → G | ∃ y, S.SingleD p q r (z 0) y} :=
    def_congr (def_ex hs) fun _ => Iff.rfl
  have hn := hd.compl.preimage_comp (fun j : Fin 1 => j.castSucc)
  exact def_congr (hs.union (hn.inter (def_coord_const 1 (1 : G)))) fun _ => S.dil_graph
theorem dil_ev (h : S.Homot p q r) {P : G → Prop} (hY : ∀ᶠ y in genF R, P y) :
    ∀ᶠ x in genF R, S.Dil p q r x (S.dil p q r x) ∧ P (S.dil p q r x) := by
  obtain ⟨Y,hYP,hY⟩ := hY
  have hd : IsDefinable L (S1 {x | ∃ y ∈ Y, S.Dil p q r x y}) :=
    def_congr (def_ex ((DF.mem (DF.coord (1 : Fin 2)) hY.1).inter
      (S.defDil p q r))) fun _ => Iff.rfl
  have hg : Gen R {x | ∃ y ∈ Y, S.Dil p q r x y} := by
    by_contra hn
    obtain ⟨x,hx,y,hy,f,hf,hc,hf'⟩ := S.proj_hits h.qr.1 h.qr.2.1 h.qr.2.2.1
      (Ne.symm h.pq.2.2.1) (Ne.symm h.pr.2.2.1) h.col ((not_gen_iff S.mul S.conn hd).mp hn) hY
    exact hx ⟨y,hy,f,hf,hc.swap23.swap12,hf'⟩
  filter_upwards [ev hg,S.good h.pr,S.ev_ne q] with x ⟨y,hy,hd⟩ hx hn
  have eq : S.dil p q r x = y := S.dil_graph.mpr (Or.inl ⟨hd,fun _ hd' =>
    Geo.Dil.unique (Dih.isPlane_Inv i) h.qr.1.1 h.qr.2.1.1 (Ne.symm hn) hx.ne
      (fun hc => hx.nc hc.swap23) hd hd'⟩)
  rw [eq]
  exact ⟨hd,hYP hy⟩
theorem dil_tend (h : S.Homot p q r) : Tendsto (S.dil p q r) (genF R) (genF R) := by
  intro B hB
  change ∀ᶠ x in genF R, S.dil p q r x ∈ B
  exact (S.dil_ev h (P := fun y => y ∈ B) hB).mono fun _ hx => hx.2
theorem d'_fixed (h : S.Homot p q r) (hx : S.Good p r x) (hqx : S.Pair q x)
    (hpx : S.Pair p x) (hry : S.Pair r y) (hd : S.Dil p q r x y) :
    ∀ᶠ x' in genF R, ∀ g ∈ Inv i, S.D.geo.Col x x' g → S.D.geo.Col y (S.dil p q r x') g := by
  obtain ⟨g0,hp0,hr0,hx0⟩ := hx.cop
  have hY := (S.good hry).and (S.gen_pair hry.2.1)
  filter_upwards [S.gen_section hqx, S.off_plane g0, S.ev_ne x, S.ev_ne q,
    S.good hpx, S.dil_ev h hY] with x' ⟨P,hP,hq1,hx1,hx1',hn,hm⟩ hoff hxx hqx' h3
      ⟨hd',h2,hyy⟩ g hg hc
  obtain ⟨g2,hr2,hy2,hy2'⟩ := h2.cop
  obtain ⟨g3,hp3,hx3,hx3'⟩ := h3.cop
  have hr3 : r ∉ plane i g3 := by
    intro hr
    obtain ⟨l,hl,hpl,hrl,-⟩ := h.pr.col
    have e' := Geo.plane_unique (S := S.D.geo) ⟨g3,rfl⟩ ⟨g0,rfl⟩ hl h.pr.2.2.1
      hpl hrl (show x ∉ l from fun h' => hx.nc ⟨l,hl,hpl,hrl,h'⟩)
      hp3 hr hx3 hp0 hr0 hx0
    exact hoff (e' ▸ hx3')
  obtain ⟨l,hl,hy,hy',-⟩ := hyy.col
  exact Geo.lemmaD' (S := S.D.geo) (Dih.isPlane_Inv i) hP ⟨g2,rfl⟩ ⟨g3,rfl⟩ hm rfl
    hq1 hx1 hx1' hr2 hy2 hy2' hp3 hx3 hx3' hr3 h.qr.1.1 hn hqx.2.2.1
    (Ne.symm hqx') (Ne.symm hxx) hx.ne h3.ne hry.2.2.1 h2.ne hyy.2.2.1 hg hc ⟨l,hl,hy,hy'⟩ hd hd'
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q r x y z : G}
theorem df_comp {f : G → G} (hf : IsDefinable L {z : Fin 2 → G | f (z 0) = z 1})
    {α : Type} {g : (α → G) → G} (hg : DF L g) : DF L (fun z => f (g z)) := by
  refine ⟨fun {β} e j => ?_⟩
  refine def_congr (def_exists
    ((hg.out (fun a => Sum.inl (e a)) (Sum.inr 0)).inter
      (hf.preimage_comp ![Sum.inr 0,Sum.inl j]))) fun z => ?_
  constructor
  · intro h
    exact ⟨g (z ∘ e),rfl,h⟩
  · rintro ⟨y,h1,h2⟩
    have h1' : g (z ∘ e) = y := h1
    have h2' : f y = z j := h2
    change f (g (z ∘ e)) = z j
    rw [h1',h2']
theorem same_line {e : G} (hne : p ≠ x) (h : S.D.geo.Col p x y) (h' : S.D.geo.Col p x e) :
    S.D.geo.Col p y e := by
  obtain ⟨l,hl,hp,hx,hy⟩ := h
  obtain ⟨m,hm,hp',hx',he⟩ := h'
  rw [← S.D.f1 hl hm hne hp hx hp' hx'] at he
  exact ⟨l,hl,hp,hy,he⟩
def Side (p q r x y : G) := ∃ g ∈ Inv i,
  S.D.geo.Col p (S.dil p q r y) g ∧
    S.D.geo.Col (S.dil p q r x) (S.dil p q r (S.tau p x y)) g
theorem sides (h : S.Homot p q r) : ∀ᶠ x in genF R, ∀ᶠ y in genF R, S.Side p q r x y := by
  filter_upwards [S.good h.pr, S.gen_pair h.qr.1, S.gen_pair h.pq.1,
    S.dil_ev h (S.gen_pair h.pr.2.1)] with x hx hqx hpx ⟨hd,hry⟩
  filter_upwards [S.tau_rect hpx,(S.tau_tend hpx).eventually (S.d'_fixed h hx hqx hpx hry hd),
    S.dil_ev h S.ev_nice] with y hr hs ⟨⟨_,_,hc,_⟩,_⟩
  obtain ⟨_,_,g,hg,_,_,h1,h2⟩ := hr.rel
  exact ⟨g,hg,S.same_line hr.base.ne hc h1,hs g hg h2⟩
theorem def_side (p q r : G) : IsDefinable L {z : Fin 2 → G | S.Side p q r (z 0) (z 1)} := by
  have hd := S.def_dil p q r
  exact def_congr (def_ex ((DF.mem (DF.coord (2 : Fin 3)) (def_Inv S.mul i)).inter
    ((def_col_term S.mul S.dC S.D (DF.const p) (df_unary (f := S.dil p q r) hd 1) (DF.coord 2)).inter
      (def_col_term S.mul S.dC S.D (df_unary (f := S.dil p q r) hd 0)
        (df_comp (f := S.dil p q r) hd (S.df_tau p 0 1)) (DF.coord 2))))) fun _ => Iff.rfl
theorem dil_add (h : S.Homot p q r) : ∀ᶠ x in genF R, ∀ᶠ y in genF R,
    S.pt (S.dil p q r (S.tau p x y)) - S.pt p =
      (S.pt (S.dil p q r y) - S.pt p) + (S.pt (S.dil p q r x) - S.pt p) := by
  have ht := S.dil_tend h
  have h' := (eventually_swap (P := S.Side p q r) S.mul S.conn (S.def_side p q r)).mp (S.sides h)
  filter_upwards [S.sides h, h', ht.eventually (S.gen_pair h.pq.1), S.gen_pair h.pq.1]
    with x hx hx' hpx hx''
  filter_upwards [hx,hx',ht.eventually (S.good hpx),(S.tau_tend hx'').eventually
    (ht.eventually S.ev_nice),S.tau_rect hx''] with y ⟨g,hg,hg1,hg2⟩ ⟨f,hf,hf1,hf2⟩ hy hn hr
  rw [hr.swap.tau] at hf2
  have hrect : S.Rect p (S.dil p q r x) (S.dil p q r y) (S.dil p q r (S.tau p x y)) :=
    ⟨hy,⟨f,hf,g,hg,hf1,hf2,hg1,hg2⟩,hn⟩
  rw [← S.rect_sub hrect]
  abel
def Step (F : G → S.V) (s t : S.V) : Prop :=
  ∀ᶠ x in genF R, F (S.act s x) = F x + t
namespace Step
variable {S} {F : G → S.V} {s t u v : S.V}
theorem add (h : S.Step F s t) (k : S.Step F u v) : S.Step F (s+u) (t+v) := by
  filter_upwards [k,(S.act_tend u).eventually h,S.act_add s u] with x h1 h2 h3
  rw [h3,h2,h1]; abel
theorem neg (h : S.Step F s t) : S.Step F (-s) (-t) := by
  filter_upwards [(S.act_tend (-s)).eventually h,S.act_add s (-s),(defAdm R).fn_one] with x h1 h2 h3
  rw [add_neg_cancel] at h2
  have h4 : S.act 0 x = x := h3
  rw [← h2,h4] at h1
  rw [h1,add_neg_cancel_right]
theorem uniq (h : S.Step F s t) (k : S.Step F s v) : t = v := by
  obtain ⟨x,hx,hx'⟩ := (h.and k).exists
  exact add_left_cancel (hx.symm.trans hx')
end Step
theorem extend (F : G → S.V) (p : G)
    (h : ∀ᶠ x in genF R, S.Step F (S.pt x - S.pt p) (F x)) :
    ∃ u : AddMonoid.End S.V, ∀ᶠ x in genF R, u (S.pt x - S.pt p) = F x := by
  have he : ∀ s, ∃ t, S.Step F s t := by
    intro s
    obtain ⟨x,hx,hy,hpt⟩ := (h.and (((S.act_tend s).eventually h).and (S.act_pt s))).exists
    have hk := hy.add hx.neg
    rw [hpt,show S.pt x + s - S.pt p + -(S.pt x - S.pt p) = s by abel] at hk
    exact ⟨_,hk⟩
  choose u hu using he
  have ha : ∀ x y, u (x+y) = u x + u y := fun x y => (hu _).uniq ((hu x).add (hu y))
  have hz : u 0 = 0 := by simpa using (ha 0 0).symm
  exact ⟨⟨⟨u,hz⟩,ha⟩,h.mono fun x hx => (hu _).uniq hx⟩
end A1.Space
namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {p q r x y z : G}
abbrev E := EE S.dir
theorem ae_same_zero {t : S.V}
    (h : ∀ᶠ v in S.vf, ∃ e : Inv i, v ∈ S.dir e ∧ t ∈ S.dir e) : t = 0 := by
  by_contra hn
  obtain ⟨_,e,_,he⟩ := h.exists
  obtain ⟨v,⟨f,hf,hf'⟩,hne⟩ := (h.and (S.ev_dir_avoid e)).exists
  exact hne ((S.dir_sep hf' he hn) ▸ hf)
theorem from_point {p : G} {P : S.V → Prop}
    (h : ∀ᶠ x in genF R, P (S.pt x - S.pt p)) : ∀ᶠ v in S.vf, P v := by
  have h' := (S.vf_iff (P := fun v => P (v - S.pt p))).mpr h
  filter_upwards [(S.shift (S.pt p)).eventually h'] with v hv
  simpa only [add_sub_cancel_right] using hv
theorem homot_scalar (h : S.Homot p q r) :
    ∃ b : S.E, b.val (S.pt q - S.pt p) = S.pt r - S.pt p := by
  let F := fun x => S.pt (S.dil p q r x) - S.pt p
  have hs : ∀ᶠ x in genF R, S.Step F (S.pt x - S.pt p) (F x) := by
    filter_upwards [S.dil_add h,S.gen_pair h.pq.1] with x hx hpx
    rw [S.pt_sub hpx]
    filter_upwards [hx,S.delta_fn hpx] with y hy he
    rw [he]; exact hy
  obtain ⟨u,hu⟩ := S.extend F p hs
  have hb : u ∈ S.E := by
    apply S.ee_of_generic
    apply S.from_point (p := p)
    filter_upwards [hu,S.gen_pair h.pq.1,S.dil_ev h S.ev_nice] with x hx hp ⟨⟨_,_,hc,_⟩,hn⟩
    obtain ⟨e,he,hpe⟩ := S.pair_dir hp
    rw [hx]
    exact ⟨e,he,S.col_dir h.pq.1 hn (S.same_line hp.2.2.1 hc hpe)⟩
  refine ⟨⟨u,hb⟩,sub_eq_zero.mp ?_⟩
  apply S.ae_same_zero
  apply S.from_point (p := q)
  filter_upwards [hu,S.ev_nice,S.dil_ev h S.ev_nice] with x hx hxn ⟨⟨f,hf,_,hqx,hry⟩,hn⟩
  let e : Inv i := ⟨f,hf⟩
  have hx' := S.col_dir h.qr.1 hxn (e := e) hqx
  refine ⟨e,hx',?_⟩
  change u (S.pt q - S.pt p) - (S.pt r - S.pt p) ∈ S.dir e
  have hm := (S.dir e).sub_mem (S.col_dir h.qr.2.1 hn (e := e) hry) (hb e _ hx')
  dsimp [F] at hx
  rw [map_sub] at hx hm ⊢
  convert hm using 1
  rw [sub_eq_iff_eq_add.mp hx]
  abel
theorem trans_dir (e : Inv i) (s : S.V) (hs : s ∈ S.dir e)
    (t : S.V) (ht : t ∈ S.dir e) (hs0 : s ≠ 0) : ∃ b : S.E, b.val s = t := by
  by_cases ht0 : t = 0
  · exact ⟨0,ht0.symm⟩
  by_cases hst : s = t
  · exact ⟨1,hst⟩
  obtain ⟨p,hp,hq,hr,h1,h2,h3,h4⟩ := (S.ev_nice.and (((S.act_tend s).eventually S.ev_nice).and
    (((S.act_tend t).eventually S.ev_nice).and ((S.act_pt s).and ((S.act_pt t).and
    ((S.in_dir.mp hs).and (S.in_dir.mp ht))))))).exists
  have qne : p ≠ S.act s p := fun e => hs0 (add_eq_left.mp (h1.symm.trans (congrArg S.pt e.symm)))
  have rne : p ≠ S.act t p := fun e => ht0 (add_eq_left.mp (h2.symm.trans (congrArg S.pt e.symm)))
  have ne : S.act s p ≠ S.act t p :=
    fun h => hst (add_left_cancel (h1.symm.trans ((congrArg S.pt h).trans h2)))
  obtain ⟨l,hl,hpl,hel,hql⟩ := h3
  obtain ⟨m,hm,hpm,hem,hrm⟩ := h4
  rw [← S.D.f1 hl hm (show p ≠ e.val from fun eq => hp.1 (eq.symm ▸ e.2)) hpl hel hpm hem] at hrm
  have h : S.Homot p (S.act s p) (S.act t p) :=
    ⟨⟨hp,hq,qne,e,e.2,l,hl,hpl,hql,hel⟩,⟨hp,hr,rne,e,e.2,l,hl,hpl,hrm,hel⟩,
      ⟨hq,hr,ne,e,e.2,l,hl,hql,hrm,hel⟩,l,hl,hql,hrm,hpl⟩
  obtain ⟨b,hb⟩ := S.homot_scalar h
  rw [h1,h2,add_sub_cancel_left,add_sub_cancel_left] at hb
  exact ⟨b,hb⟩
theorem eval_inj {s : S.V} (hs : s ≠ 0) {b c : S.E} (h : b.val s = c.val s) : b = c := by
  by_contra hn
  apply hs
  apply S.ee_inj (S.E.sub_mem b.2 c.2) (sub_ne_zero.mpr (fun e => hn (Subtype.ext e)))
  rw [map_zero]
  exact sub_eq_zero.mpr h
theorem units (b : S.E) : IsUnit b ∨ b = 0 := by
  by_cases h : b = 0
  · exact Or.inr h
  obtain ⟨s,⟨e,hs⟩,hs0⟩ := (S.ev_dir.and S.ev_nonzero).exists
  have hb : b.val s ≠ 0 := fun h' => hs0 (S.ee_inj b.2 (fun e => h (Subtype.ext e))
    (h'.trans (map_zero b.val).symm))
  obtain ⟨c,hc⟩ := S.trans_dir e _ (b.2 e _ hs) _ hs hb
  left
  exact ⟨⟨b,c,S.eval_inj hb (congrArg b.val hc),S.eval_inj hs0 hc⟩,rfl⟩
instance ntV : Nontrivial S.V := by
  obtain ⟨v,hv⟩ := S.ev_nonzero.exists
  exact ⟨v,0,hv⟩
noncomputable instance division : DivisionRing S.E := EE_divisionRing S.units
end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

theorem df_pull {X : (Fin n → G) → G} (h : DF L X) (e : Fin n → Fin m) :
    DF L (fun z => X (z ∘ e)) := ⟨fun ρ j => h.out (ρ ∘ e) j⟩

theorem df_if {P : (Fin n → G) → Prop} [DecidablePred P] {f : (Fin n → G) → G}
    (h : IsDefinable L {z | P z}) (hf : DF L f) (a : G) :
    DF L (fun z => if P z then f z else a) := by
  refine ⟨fun e j => ?_⟩
  refine def_congr (((h.preimage_comp e).inter (hf.out e j)).union
    ((h.compl.preimage_comp e).inter ((DF.const a).out e j))) fun z => ?_
  by_cases hp : P (z ∘ e)
  · rw [Set.mem_setOf,if_pos hp]
    exact ⟨fun he => Or.inl ⟨hp,he⟩,fun he => (he.resolve_right fun k => k.1 hp).2⟩
  · rw [Set.mem_setOf,if_neg hp]
    exact ⟨fun he => Or.inr ⟨hp,he⟩,fun he => (he.resolve_left fun k => hp k.1).2⟩

theorem dfTau {f g h : (Fin n → G) → G} (hf : DF L f) (hg : DF L g) (hh : DF L h) :
    DF L (fun z => S.tau (f z) (g z) (h z)) := by
  have hd : IsDefinable L {z : Fin (n+1) → G |
      S.tau (f (z ∘ Fin.castSucc)) (g (z ∘ Fin.castSucc)) (h (z ∘ Fin.castSucc)) = z (Fin.last n)} :=
    def_subst (F := fun z : Fin (n+1) → G =>
      ![f (z ∘ Fin.castSucc),g (z ∘ Fin.castSucc),h (z ∘ Fin.castSucc),z (Fin.last n)])
      (Fin.forall_fin_succ.mpr ⟨df_pull hf _, Fin.forall_fin_succ.mpr ⟨df_pull hg _,
        Fin.forall_fin_two.mpr ⟨df_pull hh _,DF.coord _⟩⟩⟩) S.def_tau
  refine ⟨fun e j => def_congr (hd.preimage_comp (Fin.snoc e j)) fun z => ?_⟩
  simp [Function.comp_def]

theorem dEv {P : (Fin n → G) → G → Prop}
    (hd : IsDefinable L {z : Fin (n+1) → G | P (z ∘ Fin.castSucc) (z (Fin.last n))}) :
    IsDefinable L {z | ∀ᶠ x in genF R, P z x} := by
  refine def_congr (def_gen (R := R) hd) fun z => ?_
  have h := (rank_fiber_snoc (R := R) hd z).1
  simp only [Set.mem_setOf_eq,Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last] at h ⊢
  exact mem_genF_iff h

theorem dEx {P : (Fin n → G) → G → Prop}
    (hd : IsDefinable L {z : Fin (n+1) → G | P (z ∘ Fin.castSucc) (z (Fin.last n))}) :
    IsDefinable L {z | ∃ x, P z x} := by
  refine def_congr (def_ex hd) fun z => ?_
  simp [Function.comp_def]

noncomputable def tidy (p : G) := by
  classical
  exact if S.Nice p then p else S.origin

theorem tidy_nice (p : G) : S.Nice (S.tidy p) := by
  classical
  unfold tidy
  split_ifs with h
  · exact h
  · exact S.origin_nice

theorem df_tidy {X : (Fin n → G) → G} (h : DF L X) : DF L (fun z => S.tidy (X z)) := by
  classical
  exact df_if (P := fun z => S.Nice (X z)) (DF.mem h S.nice.1) h S.origin

theorem gen_delta_pt (p : G) :
    ∀ᶠ r in genF R, S.delta (S.tidy p) r = S.delta S.origin r - S.pt p ∧ S.Pair (S.tidy p) r := by
  have h : S.pt (S.tidy p) = S.pt p := by
    classical
    unfold tidy
    split_ifs with hp
    · rfl
    · rw [S.org_zero]; unfold pt; rw [dif_neg hp]
  filter_upwards [S.pt_rule (S.tidy_nice p),S.gen_pair (S.tidy_nice p)] with r hr hpr
  rw [h] at hr
  exact ⟨by rw [← hr]; abel,hpr⟩

theorem compare (x y z w : G) :
    S.pt y - S.pt x = S.pt w - S.pt z ↔
      ∀ᶠ r in genF R, ∀ᶠ b in genF R,
        S.tau (S.tidy x) r (S.tau (S.tidy w) r b) = S.tau (S.tidy y) r (S.tau (S.tidy z) r b) := by
  have h1 (x y r : G) (hx : S.Pair (S.tidy x) r) (hy : S.Pair (S.tidy y) r) :
      S.act (S.delta (S.tidy x) r + S.delta (S.tidy y) r) =ᶠ[genF R]
        fun b => S.tau (S.tidy x) r (S.tau (S.tidy y) r b) := by
    filter_upwards [S.act_add (S.delta (S.tidy x) r) (S.delta (S.tidy y) r), S.delta_fn hy,
      (S.tau_tend hy).eventually (S.delta_fn hx)] with b he h2 h3
    rw [he,h2]; exact h3
  have h2 := (S.gen_delta_pt x).and ((S.gen_delta_pt y).and ((S.gen_delta_pt z).and (S.gen_delta_pt w)))
  constructor
  · intro h
    filter_upwards [h2] with r ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,hw,hw'⟩
    have he : S.delta (S.tidy x) r + S.delta (S.tidy w) r =
        S.delta (S.tidy y) r + S.delta (S.tidy z) r := by
      rw [hx,hy,hz,hw,sub_eq_iff_eq_add.mp h]; abel
    have h3 := h1 x w r hx' hw'
    rw [he] at h3
    exact h3.symm.trans (h1 y z r hy' hz')
  · intro h
    obtain ⟨r,⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,hw,hw'⟩,hr⟩ := (h2.and h).exists
    have he := S.extVect ((h1 x w r hx' hw').trans (EventuallyEq.trans hr (h1 y z r hy' hz').symm))
    rw [hx,hw,hy,hz] at he
    apply sub_eq_zero.mp
    rw [show S.pt y - S.pt x - (S.pt w - S.pt z) =
      (S.delta S.origin r - S.pt x + (S.delta S.origin r - S.pt w)) -
      (S.delta S.origin r - S.pt y + (S.delta S.origin r - S.pt z)) by abel,he,sub_self]

theorem dCompare {x y z w : (Fin n → G) → G} (hx : DF L x) (hy : DF L y)
    (hz : DF L z) (hw : DF L w) :
    IsDefinable L {b | S.pt (y b) - S.pt (x b) = S.pt (w b) - S.pt (z b)} := by
  simp_rw [S.compare]
  apply dEv
  apply dEv
  exact DF.eq (S.dfTau (S.df_tidy (df_pull (df_pull hx _) _)) (DF.coord _)
    (S.dfTau (S.df_tidy (df_pull (df_pull hw _) _)) (DF.coord _) (DF.coord _)))
    (S.dfTau (S.df_tidy (df_pull (df_pull hy _) _)) (DF.coord _)
    (S.dfTau (S.df_tidy (df_pull (df_pull hz _) _)) (DF.coord _) (DF.coord _)))

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

def DV (v : (Fin n → G) → S.V) : Prop :=
  ∀ ⦃m : ℕ⦄ (e : Fin n → Fin m) {x y : (Fin m → G) → G}, DF L x → DF L y →
    IsDefinable L {z | v (z ∘ e) = S.pt (y z) - S.pt (x z)}

theorem dDiff {x y : (Fin n → G) → G} (hx : DF L x) (hy : DF L y) :
    S.DV (fun z => S.pt (y z) - S.pt (x z)) :=
  fun _ e _ _ h h' => S.dCompare (df_pull hx e) (df_pull hy e) h h'

theorem dPoint {x : (Fin n → G) → G} (hx : DF L x) : S.DV (fun z => S.pt (x z)) := by
  simpa only [S.org_zero,sub_zero] using S.dDiff (DF.const S.origin) hx

theorem diffSurj (s : S.V) : ∃ x y, S.Nice x ∧ S.Nice y ∧ s = S.pt y - S.pt x := by
  obtain ⟨x,hx,hy,he⟩ := (S.ev_nice.and (((S.act_tend s).eventually S.ev_nice).and (S.act_pt s))).exists
  exact ⟨x,_,hx,hy,by rw [he,add_sub_cancel_left]⟩

theorem dConst (s : S.V) : S.DV (n := n) (fun _ => s) := by
  obtain ⟨x,y,_,_,rfl⟩ := S.diffSurj s
  exact S.dDiff (DF.const x) (DF.const y)

namespace DV
variable {S} {v t : (Fin n → G) → S.V}

theorem pull (h : S.DV v) (e : Fin n → Fin m) : S.DV (fun z => v (z ∘ e)) :=
  fun _ g _ _ hx hy => h (g ∘ e) hx hy

theorem test (h : S.DV v) {x y : (Fin n → G) → G} (hx : DF L x) (hy : DF L y) :
    IsDefinable L {z | v z = S.pt (y z) - S.pt (x z)} := h id hx hy

theorem eq (h : S.DV v) (k : S.DV t) : IsDefinable L {z | v z = t z} := by
  have he (z : Fin n → G) : v z = t z ↔ ∃ x y, v z = S.pt y - S.pt x ∧ t z = S.pt y - S.pt x := by
    obtain ⟨x,y,_,_,hx⟩ := S.diffSurj (v z)
    exact ⟨fun e => ⟨x,y,hx,e.symm.trans hx⟩, fun ⟨_,_,a,b⟩ => a.trans b.symm⟩
  simp_rw [he]
  apply dEx
  apply dEx
  exact (h (Fin.castSucc ∘ Fin.castSucc) (DF.coord _) (DF.coord _)).inter
    (k (Fin.castSucc ∘ Fin.castSucc) (DF.coord _) (DF.coord _))

theorem neg (h : S.DV v) : S.DV (fun z => - v z) := by
  intro m e x y hx hy
  exact def_congr (h e hy hx) fun _ => by simp only [Set.mem_setOf_eq,neg_eq_iff_eq_neg,neg_sub]

theorem add (h : S.DV v) (k : S.DV t) : S.DV (fun z => v z + t z) := by
  intro m e x y hx hy
  have he (z : Fin m → G) : v (z ∘ e) + t (z ∘ e) = S.pt (y z) - S.pt (x z) ↔
      ∃ p q r, v (z ∘ e) = S.pt q - S.pt p ∧ t (z ∘ e) = S.pt r - S.pt q ∧
        S.pt r - S.pt p = S.pt (y z) - S.pt (x z) := by
    constructor
    · intro h1
      obtain ⟨p,h2,h3⟩ := ((S.act_pt (v (z ∘ e))).and (S.act_pt (v (z ∘ e) + t (z ∘ e)))).exists
      exact ⟨p,S.act (v (z ∘ e)) p,S.act (v (z ∘ e) + t (z ∘ e)) p,
        by rw [h2,add_sub_cancel_left],by rw [h2,h3,← add_assoc,add_sub_cancel_left],
        by rw [h3,add_sub_cancel_left,h1]⟩
    · rintro ⟨p,q,r,h1,h2,h3⟩
      rw [h1,h2,add_comm,sub_add_sub_cancel,h3]
  simp_rw [he]
  apply dEx
  apply dEx
  apply dEx
  exact (h (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ e) (DF.coord _) (DF.coord _)).inter
    ((k (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ e) (DF.coord _) (DF.coord _)).inter
    (S.dCompare (DF.coord _) (DF.coord _) (df_pull (df_pull (df_pull hx _) _) _)
      (df_pull (df_pull (df_pull hy _) _) _)))

theorem sub (h : S.DV v) (k : S.DV t) : S.DV (fun z => v z - t z) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

theorem dir (h : S.DV v) (f : Inv i) : IsDefinable L {z | v z ∈ S.dir f} := by
  have he (z : Fin n → G) : v z ∈ S.dir f ↔ ∀ᶠ p in genF R, ∃ q,
      S.Nice q ∧ v z = S.pt q - S.pt p ∧ S.D.geo.Col p f q := by
    rw [S.in_dir]
    apply eventually_congr
    filter_upwards [S.act_pt (v z),(S.act_tend (v z)).eventually S.ev_nice] with p hp hn
    refine ⟨fun hc => ⟨_,hn,by rw [hp,add_sub_cancel_left],hc⟩,?_⟩
    rintro ⟨q,hq,h1,h2⟩
    rwa [S.pt_inj hn hq (hp.trans (by rw [h1,add_sub_cancel]))]
  simp_rw [he]
  apply dEv
  apply dEx
  exact (DF.mem (DF.coord _) S.nice.1).inter
    ((h (Fin.castSucc ∘ Fin.castSucc) (DF.coord _) (DF.coord _)).inter
    (def_col_term S.mul S.dC S.D (DF.coord _) (DF.const _) (DF.coord _)))
end DV

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

theorem one_nice : S.Nice 1 := by
  have hc : ∀ g : G, (g * i * g⁻¹)⁻¹ * 1 ∈ Bright C := by
    intro g
    rw [S.D.inv_eq (show g * i * g⁻¹ ∈ Inv i from ⟨g,rfl⟩),mul_one]
    exact ⟨g,i,⟨S.D.t_mem,S.D.t_ne⟩,rfl⟩
  refine ⟨fun h => S.D.ne_one h rfl,?_⟩
  rw [show {g : G | (g * i * g⁻¹)⁻¹ * 1 ∈ Bright C} = Set.univ from Set.eq_univ_of_forall hc]
  exact Gen.univ

theorem nice_conj {x : G} (hx : S.Nice x) (g : G) : S.Nice (g * x * g⁻¹) := by
  refine ⟨fun h => hx.1 (by simpa only [inv_mul_cancel_left,inv_mul_eq_iff_eq_mul,
    mul_assoc,mul_inv_cancel, mul_one,inv_mul_cancel,one_mul] using conj_mem_Inv g⁻¹ h),?_⟩
  have h1 : {k | (k * i * k⁻¹)⁻¹ * (g * x * g⁻¹) ∈ Bright C} =
      {k | (g⁻¹ * k * i * (g⁻¹ * k)⁻¹)⁻¹ * x ∈ Bright C} := by
    ext k
    let y := (k * i * k⁻¹)⁻¹ * (g * x * g⁻¹)
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,show (g⁻¹ * k * i * (g⁻¹ * k)⁻¹)⁻¹ * x =
        g⁻¹ * y * g by unfold y; group]
    change y ∈ Bright C ↔ g⁻¹ * y * g ∈ Bright C
    constructor
    · rintro ⟨b,c,hc,h⟩
      exact ⟨g⁻¹ * b,c,hc,by rw [← h]; group⟩
    · rintro ⟨b,c,hc,h⟩
      exact ⟨g * b,c,hc,by rw [show g * b * c * (g * b)⁻¹ = g * (b * c * b⁻¹) * g⁻¹ by group,h]; group⟩
  rw [h1]
  exact Gen.lmul S.mul g⁻¹ hx.2

theorem thick (e : Inv i) :
    ∃ X : Set G, IsDefinable L (S1 X) ∧ R.rank (S1 X) = R.rank (S1 (C : Set G)) ∧
      ∀ x ∈ X, S.Nice x ∧ S.D.geo.Col 1 x e := by
  obtain ⟨g,l,hl,h1,hf,hA,hr⟩ := (S.slice S.one_nice S.nice).exists
  obtain ⟨u,hu⟩ := e.2
  let b := u * g⁻¹
  have hd : IsDefinable L {z : Fin 2 → G | b * z 0 * b⁻¹ = z 1} :=
    DF.eq (DF.mul S.mul (DF.mul S.mul (DF.const b) (DF.coord 0)) (DF.const b⁻¹)) (DF.coord 1)
  refine ⟨(fun x => b * x * b⁻¹) '' (l ∩ {x | S.Nice x}),def_image1 hd hA,
    (rank_image1 R hd hA (MulAut.conj b).injective.injOn).trans hr,?_⟩
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  have h := S.D.col_conj b (show S.D.geo.Col 1 x (g*i*g⁻¹) from ⟨l,hl,h1,hx,hf⟩)
  rw [mul_one,mul_inv_cancel,show b * (g*i*g⁻¹) * b⁻¹ = e.val by rw [hu]; unfold b; group] at h
  exact ⟨S.nice_conj hx' b,h⟩

theorem inf_dir (e : Inv i) : Infinite (S.dir e) := by
  obtain ⟨X,hX,hr,h⟩ := S.thick e
  have hx : (S1 X).Infinite := (one_le_rank_iff R hX).mp (hr.symm ▸
    (one_le_rank_iff R S.dC).mpr (H5.infinite_S1 S.infC))
  haveI := hx.to_subtype
  let f : S1 X → S.dir e := fun x =>
    ⟨S.pt (x.val 0) - S.pt 1,S.col_dir S.one_nice (h _ x.property).1 (h _ x.property).2⟩
  apply Infinite.of_injective f
  intro x y he
  have h0 := S.pt_inj (h _ x.property).1 (h _ y.property).1 (sub_left_inj.mp (congrArg Subtype.val he))
  exact Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)

theorem dir_ne (e : Inv i) : S.dir e ≠ ⊥ := by
  have h := S.inf_dir e
  intro he
  rw [he] at h
  exact h.false

instance infiniteE : Infinite S.E := by
  obtain ⟨s,hs,hs0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne ⟨i,1,by group⟩)
  haveI := S.inf_dir ⟨i,1,by group⟩
  let e : Inv i := ⟨i,1,by group⟩
  let f : S.E → S.dir e := fun b => ⟨b.val s,b.2 e _ hs⟩
  apply Infinite.of_surjective f
  intro x
  obtain ⟨b,hb⟩ := S.trans_dir e _ hs _ x.property hs0
  exact ⟨b,Subtype.ext hb⟩

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

def Visible (W : Set S.V) := ∀ ⦃n : ℕ⦄ {f : (Fin n → G) → S.V},
  S.DV f → IsDefinable L {z | f z ∈ W}

noncomputable def code (z : Fin 2 → G) := S.pt (z 1) - S.pt (z 0)

theorem dCode : S.DV S.code := S.dDiff (DF.coord 0) (DF.coord 1)

def Large (W : Set S.V) (k : ℕ) := S.Visible W ∧
  ∀ t, (↑k : WithBot ℕ) ≤ R.rank {z | S.code z - t ∈ W}

theorem large_zero {N : ℕ} (hN : R.rank (S1 (Set.univ : Set G)) = ↑N) :
    S.Large {0} N := by
  have h : S.Visible {0} := fun _ _ hf => hf.eq (S.dConst _)
  refine ⟨h,fun t => ?_⟩
  have hd := h (S.dCode.sub (S.dConst t))
  obtain ⟨X,hX,hg⟩ := S.act_pt t
  let F := fun (x : Fin 1 → G) => ![x 0,S.act t (x 0)]
  have hdF : DefFun L F := DF.defFun (Fin.forall_fin_two.mpr ⟨DF.coord 0,
    df_unary (f := S.act t) (mem_defAdm.mp ((defAdm R).fn_mem t.toMul.val)).1 0⟩)
  have hi : Set.InjOn F (S1 X) := fun x _ y _ h =>
    funext fun j => by rw [Subsingleton.elim j 0]; exact congrFun h 0
  rw [← hN,← hg.rank_eq,← rank_image_of_injOn R hdF hg.1 hi]
  refine rank_mono R (def_image hdF hg.1) hd ?_
  rintro _ ⟨x,hx,rfl⟩
  change S.pt (S.act t (x 0)) - S.pt (x 0) - t = 0
  rw [hX hx,add_sub_cancel_left,sub_self]

def layer (W : Set S.V) (A : Set (Fin 1 → G)) : Set S.V :=
  {v | ∃ x : G, (fun _ => x) ∈ A ∧ v - (S.pt x - S.pt 1) ∈ W}

theorem vis_layer {W : Set S.V} (hw : S.Visible W) {A : Set (Fin 1 → G)}
    (ha : IsDefinable L A) : S.Visible (S.layer W A) := by
  intro n f hf
  change IsDefinable L {z | ∃ x : G, (fun _ => x) ∈ A ∧ f z - (S.pt x - S.pt 1) ∈ W}
  apply dEx
  exact (ha.preimage_comp (fun _ => Fin.last n)).inter
    (hw ((hf.pull Fin.castSucc).sub (S.dDiff (DF.const 1) (DF.coord _))))

theorem large_layer {k d : ℕ} {U : AddSubgroup S.V} {W : Set S.V}
    (hw : S.Large W k) (hwu : W ⊆ U) {e : Inv i} (hd : U ⊓ S.dir e = ⊥)
    {A : Set (Fin 1 → G)} (ha : IsDefinable L A)
    (hpt : ∀ x ∈ A, S.Nice (x 0) ∧ S.pt (x 0) - S.pt 1 ∈ S.dir e)
    (hr : (↑d : WithBot ℕ) ≤ R.rank A) : S.Large (S.layer W A) (k+d) := by
  induction d generalizing A with
  | zero =>
    obtain ⟨x,hx⟩ := (zero_le_rank_iff R ha).mp hr
    refine ⟨S.vis_layer hw.1 ha,fun t => (hw.2 (t + (S.pt (x 0) - S.pt 1))).trans ?_⟩
    refine rank_mono R (hw.1 (S.dCode.sub (S.dConst _))) ((S.vis_layer hw.1 ha)
      (S.dCode.sub (S.dConst _))) ?_
    intro z hz
    refine ⟨x 0,?_,?_⟩
    · rwa [show (fun _ : Fin 1 => x 0) = x from funext fun j => by rw [Subsingleton.elim j 0] ]
    · rw [← sub_add_eq_sub_sub]; exact hz
  | succ d ih =>
    obtain ⟨B,hB,hB'⟩ := (R.disjoint_family ha d).mp hr
    have hb (j : ℕ) := ih (hB' j).1 (fun x hx => hpt x ((hB' j).2.1 hx)) (hB' j).2.2
    refine ⟨S.vis_layer hw.1 ha,fun t => ?_⟩
    rw [← Nat.add_assoc]
    refine (R.disjoint_family ((S.vis_layer hw.1 ha) (S.dCode.sub (S.dConst t))) (k+d)).mpr
      ⟨fun j => {z | S.code z - t ∈ S.layer W (B j)},?_,?_⟩
    · intro j l hjl
      apply Set.disjoint_left.mpr
      rintro z ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
      obtain ⟨nx,h1⟩ := hpt _ ((hB' j).2.1 hx)
      obtain ⟨ny,h2⟩ := hpt _ ((hB' l).2.1 hy)
      have h3 : S.pt y - S.pt x ∈ U ⊓ S.dir e := by
        refine ⟨?_,?_⟩
        · have h' := U.sub_mem (hwu hx') (hwu hy')
          rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right] at h'
          exact h'
        · have h' := (S.dir e).sub_mem h2 h1
          rw [sub_sub_sub_cancel_right] at h'
          exact h'
      rw [hd,AddSubgroup.mem_bot,sub_eq_zero] at h3
      exact Set.disjoint_left.mp (hB hjl) hx (by rwa [S.pt_inj ny nx h3] at hy)
    · intro j
      refine ⟨(hb j).1 (S.dCode.sub (S.dConst t)),?_,(hb j).2 t⟩
      rintro z ⟨x,hx,h⟩
      exact ⟨x,(hB' j).2.1 hx,h⟩

theorem large_generic {N : ℕ} (hN : R.rank (S1 (Set.univ : Set G)) = ↑N)
    {W : Set S.V} (hw : S.Large W (N+N)) : ∀ᶠ v in S.vf, v ∈ W := by
  have hr := hw.2 0
  simp only [sub_zero] at hr
  let Q : G → G → Prop := fun x y => S.pt y - S.pt x ∈ W
  have hd : IsDefinable L {z : Fin 2 → G | Q (z 0) (z 1)} := hw.1 S.dCode
  by_contra hn
  apply rank_small hN (Q := Q) hd _ hr
  have hall : ∀ x, Gen R {y | ¬ Q x y} := by
    intro x
    apply (not_gen_iff S.mul S.conn (def_left (P := Q) hd x)).mp
    intro hx
    exact hn (S.from_point (p := x) (P := fun v => v ∈ W) (ev hx))
  rw [show {x | Gen R {y | ¬ Q x y}} = Set.univ from Set.eq_univ_of_forall hall]
  exact Gen.univ

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}
variable {e f g : Inv i}

def Ray (e : Inv i) (x : G) := S.Nice x ∧ S.D.geo.Col 1 x e

theorem ray_dir {x : G} (hx : S.Ray e x) : S.pt x - S.pt 1 ∈ S.dir e :=
  S.col_dir S.one_nice hx.1 hx.2

theorem sep (hef : e ≠ f) : S.dir e ⊓ S.dir f = ⊥ :=
  eq_bot_iff.mpr fun _ h => AddSubgroup.mem_bot.mpr (by
    by_contra hn; exact hef (S.dir_sep h.1 h.2 hn))

structure Frame (e f g : Inv i) : Prop where
  first : S.dir e ⊓ S.dir f = ⊥
  second : (S.dir e ⊔ S.dir f) ⊓ S.dir g = ⊥

theorem frame {l : Set G} (hl : IsLine C l) (hi : l ⊆ Inv i)
    (he : e.val ∈ l) (hf : f.val ∈ l) (hg : g.val ∉ l) (hef : e ≠ f) :
    S.Frame e f g := by
  refine ⟨S.sep hef,eq_bot_iff.mpr fun x h => AddSubgroup.mem_bot.mpr ?_⟩
  by_contra hn
  obtain ⟨u,hu,v,hv,heq⟩ := AddSubgroup.mem_sup.mp h.1
  have hl' := (S.inM_of_dir he hu).add (S.inM_of_dir hf hv)
  rw [heq] at hl'
  exact hg (S.direction_mem hl hi hl' h.2 hn)

theorem level {k c : ℕ} (hc : R.rank (S1 (C : Set G)) = ↑c)
    {W : Set S.V} {U : AddSubgroup S.V} (hw : S.Large W k) (hwu : W ⊆ U)
    (hd : U ⊓ S.dir e = ⊥) :
    ∃ A, S.Large A (k+c) ∧ A ⊆ (↑(U ⊔ S.dir e) : Set S.V) ∧
      ∀ t ∈ A, ∃ x, S.Ray e x ∧ t - (S.pt x - S.pt 1) ∈ W := by
  obtain ⟨X,hX,hr,h⟩ := S.thick e
  refine ⟨S.layer W (S1 X),S.large_layer hw hwu hd hX
    (fun x hx => ⟨(h _ hx).1,S.ray_dir (e := e) (h _ hx)⟩) (hr.trans hc).symm.le,?_,?_⟩
  · rintro t ⟨x,hx,hw'⟩
    exact AddSubgroup.mem_sup.mpr ⟨_,hwu hw',_,S.ray_dir (e := e) (h x hx),sub_add_cancel _ _⟩
  · rintro t ⟨x,hx,hw'⟩
    exact ⟨x,h x hx,hw'⟩

theorem frame_generic (h : S.Frame e f g) :
    ∀ᶠ t in S.vf, ∃ x y z, S.Ray e x ∧ S.Ray f y ∧ S.Ray g z ∧
      t = (S.pt x - S.pt 1) + (S.pt y - S.pt 1) + (S.pt z - S.pt 1) := by
  obtain ⟨c,hc⟩ := exists_rank_subgroup R S.dC
  have hN := rank_group R S.mul S.conn S.proper S.dC S.infC S.D.ti S.fin S.comm S.div S.D hc
  obtain ⟨A,hA,ha,h1⟩ := S.level hc (S.large_zero hN) (U := ⊥)
    (fun _ hx => AddSubgroup.mem_bot.mpr hx) (e := e) (bot_inf_eq _)
  rw [bot_sup_eq] at ha
  obtain ⟨B,hB,hb,h2⟩ := S.level hc hA ha h.first
  obtain ⟨D,hD,_,h3⟩ := S.level hc hB hb h.second
  rw [show 3*c+c+c+c = 3*c+3*c by omega] at hD
  filter_upwards [S.large_generic hN hD] with t ht
  obtain ⟨z,hz,hz'⟩ := h3 t ht
  obtain ⟨y,hy,hy'⟩ := h2 _ hz'
  obtain ⟨x,hx,hx'⟩ := h1 _ hy'
  rw [Set.mem_singleton_iff,sub_eq_zero,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hx'
  exact ⟨x,y,z,hx,hy,hz,hx'⟩

theorem total (h : S.Frame e f g) : S.dir e ⊔ S.dir f ⊔ S.dir g = ⊤ := by
  apply S.spans
  filter_upwards [S.frame_generic h] with t ht
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := ht
  exact AddSubgroup.mem_sup.mpr ⟨_,AddSubgroup.mem_sup.mpr ⟨_,S.ray_dir hx,_,S.ray_dir hy,rfl⟩,
    _,S.ray_dir hz,rfl⟩

theorem decompose (h : S.Frame e f g) {t : S.V} (ht : t ∈ S.dir g) :
    ∃ x y, S.Ray g x ∧ S.Ray g y ∧ t = S.pt y - S.pt x := by
  obtain ⟨v,⟨x,y,z,hx,hy,hz,h1⟩,x',y',z',hx',hy',hz',h2⟩ :=
    ((S.frame_generic h).and ((S.shift t).eventually (S.frame_generic h))).exists
  refine ⟨z,z',hz,hz',sub_eq_zero.mp ?_⟩
  have h3 : S.pt z' - S.pt z ∈ S.dir g := by
    simpa only [sub_sub_sub_cancel_right] using (S.dir g).sub_mem (S.ray_dir hz') (S.ray_dir hz)
  have h4 : t - (S.pt z' - S.pt z) ∈ (S.dir e ⊔ S.dir f) ⊓ S.dir g := by
    refine ⟨AddSubgroup.mem_sup.mpr ⟨_,(S.dir e).sub_mem (S.ray_dir hx') (S.ray_dir hx),
      _,(S.dir f).sub_mem (S.ray_dir hy') (S.ray_dir hy),?_⟩,(S.dir g).sub_mem ht h3⟩
    rw [show t = (v+t)-v by abel,h2,h1]; abel
  rwa [h.second,AddSubgroup.mem_bot] at h4

def pole : Inv i := ⟨i,1,by group⟩
def side (S : Space R C a i) : Inv i := ⟨a,by simpa only [one_mul] using S.D.coset_mem C.one_mem⟩
def side' (S : Space R C a i) : Inv i := ⟨i*a,S.D.coset_mem S.D.t_mem⟩

theorem base_frame : S.Frame S.side S.side' pole := by
  have h : i ∈ Inv i := pole.2
  have he : a * i = i * a := by rw [S.D.a_mul S.D.t_mem,S.D.inv_eq h]
  have h1 (x : G) : x ∈ line C a 1 ↔ x ∈ Inv i ∧ x * i = i * x ∧ x ≠ i := by
    simpa only [one_mul,inv_one,mul_one] using (S.D.mem_perp_iff (x := x) (k := 1))
  have hne : a ≠ i := fun e => S.D.a_not_mem (e.symm ▸ S.D.t_mem)
  refine S.frame ⟨a,1,rfl⟩ (l := line C a 1) (fun x hx => ((h1 x).mp hx).1)
    (line_self C a 1) ((h1 _).mpr ⟨S.side'.2,?_,?_⟩) (fun hx => ((h1 _).mp hx).2.2 rfl) ?_
  · change i * a * i = i * (i * a)
    rw [mul_assoc,he]
  · change i * a ≠ i
    exact fun e => S.D.a_not_mem ((mul_eq_left.mp e).symm ▸ C.one_mem)
  · intro eq
    exact S.D.t_ne (mul_eq_right.mp (congrArg Subtype.val eq.symm : i * a = a))

theorem dimension : Module.finrank S.E S.V = 3 :=
  EE_finrank S.units S.trans_dir S.side S.side' pole (S.dir_ne _) (S.dir_ne _) (S.dir_ne _)
    S.base_frame.first S.base_frame.second (S.total S.base_frame)

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

def turn (g : G) (e : Inv i) : Inv i := ⟨g * e * g⁻¹,conj_mem_Inv g e.2⟩

noncomputable def gem (S : Space R C a i) : G →* (defAdm R).Grp :=
  (conjGerm S.mul R).comp ConjAct.toConjAct.toMonoidHom

noncomputable def rot (g : G) : AddMonoid.End S.V where
  toFun v := Additive.ofMul ⟨S.gem g * v.toMul.val * (S.gem g)⁻¹, (defAdm R).T_conj
    (conj_mem S.mul) S.genPar (fun b _ _ _ _ => S.D.par_conj (ConjAct.ofConjAct b))
    (ConjAct.toConjAct g) v.toMul.property⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change S.gem g * 1 * (S.gem g)⁻¹ = 1
    group
  map_add' v w := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change S.gem g * (v.toMul.val * w.toMul.val) * (S.gem g)⁻¹ =
      S.gem g * v.toMul.val * (S.gem g)⁻¹ * (S.gem g * w.toMul.val * (S.gem g)⁻¹)
    group

theorem rot_one (t : S.V) : S.rot 1 t = t := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change S.gem 1 * t.toMul.val * (S.gem 1)⁻¹ = t.toMul.val
  rw [map_one]; group

theorem rot_mul (g h : G) (t : S.V) : S.rot (g*h) t = S.rot g (S.rot h t) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change S.gem (g*h) * t.toMul.val * (S.gem (g*h))⁻¹ =
    S.gem g * (S.gem h * t.toMul.val * (S.gem h)⁻¹) * (S.gem g)⁻¹
  rw [map_mul]; group

theorem rot_cancel (g : G) (t : S.V) : S.rot g⁻¹ (S.rot g t) = t := by
  rw [← S.rot_mul,inv_mul_cancel,S.rot_one]

theorem rot_dir (g : G) {e : Inv i} {v : S.V} (h : v ∈ S.dir e) :
    S.rot g v ∈ S.dir (turn g e) :=
  (defAdm R).Te_conj (conj_mem S.mul) S.genPar S.genCol
    (fun b _ _ _ _ => S.D.par_conj (ConjAct.ofConjAct b))
    (fun b _ _ _ => S.D.col_conj (ConjAct.ofConjAct b)) (ConjAct.toConjAct g)
    e.2 (turn g e).2 (u := v.toMul.val) h

theorem pair_turn (g : G) {p q : G} (h : S.Pair p q) :
    S.Pair (g*p*g⁻¹) (g*q*g⁻¹) := by
  obtain ⟨hp,hq,hne,e,he,h⟩ := h
  exact ⟨S.nice_conj hp g,S.nice_conj hq g,(MulAut.conj g).injective.ne hne,
    _,conj_mem_Inv g he,S.D.col_conj g h⟩

theorem rot_delta (g : G) {p q : G} (h : S.Pair p q) :
    S.rot g (S.delta p q) = S.delta (g*p*g⁻¹) (g*q*g⁻¹) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change S.gem g * (S.delta p q).toMul.val * (S.gem g)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul]
  apply (defAdm R).ext_fn
  have hf : (defAdm R).fn (S.gem g) =ᶠ[genF R] fun x => g*x*g⁻¹ :=
    (defAdm R).fn_actHom (conj_mem S.mul) (ConjAct.toConjAct g)
  have ht : Tendsto (fun x => g*x*g⁻¹) (genF R) (genF R) :=
    (mem_defAdm.mp (conj_mem (R := R) S.mul (ConjAct.toConjAct g))).2
  filter_upwards [(defAdm R).fn_mul (S.gem g) (S.delta p q).toMul.val,
    (defAdm R).fn_mul (S.delta (g*p*g⁻¹) (g*q*g⁻¹)).toMul.val (S.gem g),hf,
    (S.act_tend (S.delta p q)).eventually hf,S.delta_rect h,ht.eventually (S.delta_rect (S.pair_turn g h))]
    with x h1 h2 h3 h4 hx hx'
  simp only [Function.comp_apply] at h1 h2
  rw [h1,h2,h3]
  exact h4.trans (hx'.travel (S.D.par_conj g hx.rel))

theorem rot_pt (g : G) {p q : G} (hp : S.Nice p) (hq : S.Nice q) :
    S.rot g (S.pt q - S.pt p) = S.pt (g*q*g⁻¹) - S.pt (g*p*g⁻¹) := by
  obtain ⟨x,hx,hy⟩ := ((S.gen_pair hp).and (S.gen_pair hq)).exists
  rw [show S.pt q - S.pt p = (S.pt x - S.pt p) - (S.pt x - S.pt q) by abel,
    map_sub,S.pt_sub hx,S.pt_sub hy,S.rot_delta g hx,S.rot_delta g hy,
    ← S.pt_sub (S.pair_turn g hx),← S.pt_sub (S.pair_turn g hy)]
  abel

theorem rot_fixes {g : G} (hg : g ∈ C) {v : S.V} (hv : v ∈ S.dir pole) :
    S.rot g v = v := by
  obtain ⟨x,y,hx,hy,rfl⟩ := S.decompose S.base_frame hv
  have h1 (z : G) (hz : S.Ray pole z) : g*z*g⁻¹ = z := by
    have h : z ∈ line C 1 1 := (col_iff_mem_line S.D (Ne.symm S.D.t_ne)
      (k := 1) (by simpa using S.D.t_mem)).mp hz.2.swap23
    have hc : z ∈ C := by simpa [mem_line] using h
    rw [S.comm g hg z hc,mul_inv_cancel_right]
  rw [S.rot_pt g hx.1 hy.1,h1 x hx,h1 y hy]

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

theorem rot_right (g : G) (t : S.V) : S.rot g (S.rot g⁻¹ t) = t := by
  rw [← S.rot_mul,mul_inv_cancel,S.rot_one]

theorem rot_inj (g : G) : Function.Injective (S.rot g) :=
  Function.LeftInverse.injective (S.rot_cancel g)

theorem turn_inv (g : G) (e : Inv i) : turn g (turn g⁻¹ e) = e := by
  apply Subtype.ext
  change g * (g⁻¹*e.val*(g⁻¹)⁻¹) * g⁻¹ = e.val
  group

theorem turn_inv' (g : G) (e : Inv i) : turn g⁻¹ (turn g e) = e := by
  simpa using turn_inv g⁻¹ e

theorem rot_nonzero (g : G) {s : S.V} (h : s ≠ 0) : S.rot g s ≠ 0 :=
  fun e => h (S.rot_inj g (e.trans (map_zero _).symm))

theorem rot_faithful {g : G} (h : ∀ v, S.rot g v = v) : g = 1 := by
  have h1 (p : G) (hp : S.Nice p) : g*p = p*g := by
    have h2 := S.rot_pt g S.one_nice hp
    rw [h,mul_one,mul_inv_cancel] at h2
    exact mul_inv_eq_iff_eq_mul.mp (S.pt_inj (S.nice_conj hp g) hp (sub_left_inj.mp h2.symm))
  obtain ⟨y,hy,hy2⟩ := S.D.sq_ne
  refine H3.center_trivial S.D.ti S.D.inv S.D.cover ?_ hy hy2 ?_
  · intro he
    obtain ⟨k,hk⟩ := (gen_not_fix R S.mul S.conn S.proper S.dC S.D.ti S.fin
      S.comm S.D.t_mem S.D.t_ne).nonempty
    exact hk (norm_fix S.D.t_mem S.D.t_ne S.D.t_sq S.D.t_uniq (he.symm ▸ Subgroup.mem_top k))
  · intro x
    obtain ⟨p,hp,hxp⟩ := (S.nice.inter (S.nice.lmul S.mul x)).nonempty
    apply mul_right_cancel (b := p)
    rw [mul_assoc,h1 _ hxp,mul_assoc,← h1 p hp,mul_assoc]

theorem turn_pole (e : Inv i) : ∃ g, e = turn g pole := by
  obtain ⟨g,hg⟩ := e.2
  exact ⟨g,Subtype.ext hg⟩

theorem inv_fix (e : Inv i) {v : S.V} (h : v ∈ S.dir e) : S.rot e v = v := by
  obtain ⟨g,rfl⟩ := turn_pole e
  have ht := S.rot_dir g⁻¹ h
  rw [turn_inv'] at ht
  change S.rot (g * i * g⁻¹) v = v
  rw [S.rot_mul,S.rot_mul,S.rot_fixes S.D.t_mem ht,S.rot_right]

theorem rot_linear_at (g : G) (e : Inv i) (h : ∀ v ∈ S.dir e, S.rot g v = v)
    (b : S.E) (v : S.V) : S.rot g (b • v) = b • S.rot g v := by
  let d := (S.rot g).comp (b.val.comp (S.rot g⁻¹))
  have hd : d ∈ S.E := by
    intro f x hx
    have h1 := S.rot_dir g (b.2 _ _ (S.rot_dir g⁻¹ hx))
    rw [turn_inv] at h1
    exact h1
  obtain ⟨s,hs,hs0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne e)
  have he : (⟨d,hd⟩ : S.E) = b := by
    apply S.eval_inj hs0
    change S.rot g (b.val (S.rot g⁻¹ s)) = b.val s
    have he : S.rot g⁻¹ s = s := by rw [← h s hs,S.rot_cancel,h s hs]
    rw [he,h _ (b.2 _ _ hs)]
  have h1 : d (S.rot g v) = b.val (S.rot g v) := DFunLike.congr_fun (congrArg Subtype.val he) _
  change S.rot g (b.val (S.rot g⁻¹ (S.rot g v))) = _ at h1
  rw [S.rot_cancel] at h1
  exact h1

include S in
theorem bright_prod {x : G} (h : x ∈ Bright C) : ∃ e f : Inv i, x = e.val * f.val := by
  obtain ⟨g,c,⟨hc,_⟩,rfl⟩ := h
  refine ⟨turn g ⟨c*a,S.D.coset_mem hc⟩,turn g S.side,?_⟩
  change g * c * g⁻¹ = g * (c*a) * g⁻¹ * (g * a * g⁻¹)
  have ha := S.D.a_sq
  rw [show g * (c*a) * g⁻¹ * (g * a * g⁻¹) = g * c * a^2 * g⁻¹ by rw [pow_two]; group,ha,mul_one]

include S in
theorem four (g : G) : ∃ e f j k : Inv i, g = e.val * f.val * (j.val * k.val) := by
  have ht := gen_bright R S.mul S.conn S.dC S.infC S.D.ti S.fin
  obtain ⟨x,hx,hgx⟩ := (ht.inter (ht.lmul S.mul g)).nonempty
  obtain ⟨e,f,h1⟩ := S.bright_prod hgx
  obtain ⟨j,k,h2⟩ := S.bright_prod hx
  refine ⟨e,f,k,j,?_⟩
  have h3 : g*x=e.val*f.val := h1
  rw [← h3,h2,mul_assoc]
  rw [show j.val * k.val * (k.val * j.val) = 1 by
    rw [mul_assoc,← mul_assoc k.val k.val,S.D.mul_self k.2,one_mul,S.D.mul_self j.2],mul_one]

include S in
theorem generate : Subgroup.closure (Inv i) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨e,f,j,k,rfl⟩ := S.four x
  exact mul_mem (mul_mem (Subgroup.subset_closure e.2) (Subgroup.subset_closure f.2))
    (mul_mem (Subgroup.subset_closure j.2) (Subgroup.subset_closure k.2))

theorem rot_linear (g : G) (b : S.E) (v : S.V) :
    S.rot g (b • v) = b • S.rot g v := by
  have h (e : Inv i) := S.rot_linear_at e e (fun _ => S.inv_fix e) b
  obtain ⟨e,f,j,k,rfl⟩ := S.four g
  simp only [S.rot_mul,h]

noncomputable def alpha : G →* (S.V ≃ₗ[S.E] S.V) where
  toFun g :=
    { toFun := S.rot g
      invFun := S.rot g⁻¹
      left_inv := S.rot_cancel g
      right_inv := S.rot_right g
      map_add' := map_add _
      map_smul' := S.rot_linear g }
  map_one' := LinearEquiv.ext (S.rot_one)
  map_mul' g h := LinearEquiv.ext (S.rot_mul g h)

theorem alpha_inj : Function.Injective S.alpha := by
  rw [injective_iff_map_eq_one]
  intro g hg
  exact S.rot_faithful fun v => DFunLike.congr_fun hg v

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

def Per (e f : Inv i) := e.val * f.val = f.val * e.val ∧ e ≠ f

theorem per_iff {f : Inv i} : Per pole f ↔ ∃ c ∈ C, f = turn c S.side := by
  have he : i ∈ Inv i := pole.2
  constructor
  · rintro ⟨h1,h2⟩
    change i * f.val = f.val * i at h1
    have hN := H3.mem_normalizer_of_conj_mem S.D.ti S.D.t_mem S.D.t_ne
      (g := f.val) (by rw [← h1,mul_inv_cancel_right]; exact S.D.t_mem)
    obtain hf|⟨x,hx,he⟩ := S.D.cover f.val hN
    · have hsq : f.val ^ 2 = 1 := by rw [pow_two,S.D.mul_self f.2]
      exact (h2 (Subtype.ext ((S.D.t_uniq _ hf hsq).resolve_left (S.D.ne_one f.2)).symm)).elim
    obtain ⟨c,hc,h2⟩ := S.div _ hx
    refine ⟨c,hc,Subtype.ext ?_⟩
    change f.val = c * a * c⁻¹
    rw [he,← h2,mul_assoc,S.D.a_mul (C.inv_mem hc),inv_inv,pow_two,mul_assoc]
  · rintro ⟨c,hc,rfl⟩
    have h1 : c * a * c⁻¹ = c * c * a := by
      rw [mul_assoc,S.D.a_mul (C.inv_mem hc),inv_inv,mul_assoc]
    refine ⟨?_,?_⟩
    · change i * (c*a*c⁻¹) = c*a*c⁻¹*i
      rw [h1,← mul_assoc,S.comm i S.D.t_mem _ (C.mul_mem hc hc),mul_assoc,
        mul_assoc (c*c) a,S.D.a_mul S.D.t_mem,S.D.inv_eq he]
    · intro hn
      have he : i = c * a * c⁻¹ := congrArg Subtype.val hn
      rw [h1] at he
      exact S.D.a_not_mem ((C.mul_mem_cancel_left (C.mul_mem hc hc)).mp (he ▸ S.D.t_mem))

theorem per_side : Per pole S.side := (S.per_iff).mpr ⟨1,C.one_mem,by
  apply Subtype.ext; change a = 1*a*1⁻¹; group⟩

theorem turn_rot {g x : G} (v : S.V) :
    S.rot (g*x*g⁻¹) (S.rot g v) = S.rot g (S.rot x v) := by
  rw [S.rot_mul,S.rot_cancel,S.rot_mul]

theorem intr {e f : Inv i} (h : Per e f) {v : S.V} (hv : v ∈ S.dir f) :
    S.rot e v ∈ S.dir f := by
  have he : turn e.val f = f := Subtype.ext (by
    change e.val*f.val*e.val⁻¹ = f.val
    rw [h.1,mul_inv_cancel_right])
  exact he ▸ S.rot_dir e.val hv

theorem knot : ∃ r ∈ C, r^2 = i ∧ turn r S.side = S.side' := by
  obtain ⟨r,hr,hr2⟩ := S.div _ S.D.t_mem
  refine ⟨r,hr,hr2,Subtype.ext ?_⟩
  change r*a*r⁻¹ = i*a
  rw [mul_assoc,S.D.a_mul (C.inv_mem hr),inv_inv,← mul_assoc,← pow_two,hr2]

theorem axes (v : S.V) :
    ∃ x ∈ S.dir S.side, ∃ y ∈ S.dir S.side', ∃ z ∈ S.dir pole, v = x + y + z := by
  have h : v ∈ S.dir S.side ⊔ S.dir S.side' ⊔ S.dir pole := by
    rw [S.total S.base_frame]; trivial
  obtain ⟨u,hu,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hu
  exact ⟨x,hx,y,hy,z,hz,rfl⟩

theorem commute_rot {x y : G} (h : x*y=y*x) (t : S.V) :
    S.rot x (S.rot y t) = S.rot y (S.rot x t) := by rw [← S.rot_mul,h,S.rot_mul]

theorem no_fix_side {v : S.V} (hv : v ∈ S.dir S.side) (hf : S.rot i v = v) : v = 0 := by
  by_contra hn
  have h1 : ∀ t ∈ S.dir S.side, S.rot i t = t := by
    intro t ht
    obtain ⟨b,rfl⟩ := S.trans_dir _ _ hv _ ht hn
    exact (S.rot_linear i b v).trans (congrArg (b • ·) hf)
  obtain ⟨r,hr,_,he⟩ := S.knot
  apply S.D.t_ne
  apply S.rot_faithful
  intro t
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
  have h2 : S.rot r⁻¹ y ∈ S.dir S.side := by
    rw [← he] at hy
    have h' := S.rot_dir r⁻¹ hy
    rw [turn_inv'] at h'
    exact h'
  have h3 : S.rot i y = y := S.rot_inj r⁻¹
    ((S.commute_rot (S.comm _ (C.inv_mem hr) _ S.D.t_mem) y).trans (h1 _ h2))
  rw [map_add,map_add,h1 x hx,h3,S.rot_fixes S.D.t_mem hz]

theorem neg_side {v : S.V} (hv : v ∈ S.dir S.side) : S.rot i v = -v := by
  rw [eq_neg_iff_add_eq_zero]
  refine S.no_fix_side ((S.dir S.side).add_mem (S.intr S.per_side hv) hv) ?_
  rw [map_add,← S.rot_mul,← pow_two,S.D.t_sq,S.rot_one,add_comm]

theorem two_ne : (2 : S.E) ≠ 0 := by
  obtain ⟨v,hv,h0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne S.side)
  intro h
  have h2 : (2 : S.E) • v = 0 := by rw [h,zero_smul]
  rw [two_smul] at h2
  exact h0 (S.no_fix_side hv ((S.neg_side hv).trans (neg_eq_iff_add_eq_zero.mpr h2)))

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {e f : Inv i} {s t : S.V}

theorem Per.rev (h : Per e f) : Per f e := ⟨h.1.symm,Ne.symm h.2⟩

theorem Per.move (h : Per e f) (g : G) : Per (turn g e) (turn g f) := by
  refine ⟨?_,fun eq => h.2 (Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val eq)))⟩
  change g*e.val*g⁻¹*(g*f.val*g⁻¹) = g*f.val*g⁻¹*(g*e.val*g⁻¹)
  rw [show g*e.val*g⁻¹*(g*f.val*g⁻¹) = g*(e.val*f.val)*g⁻¹ by group,h.1]
  group

theorem Per.pair (S : Space R C a i) (h : Per e f) :
    ∃ g, e = turn g pole ∧ f = turn g S.side := by
  obtain ⟨g,rfl⟩ := turn_pole e
  have h' := h.move g⁻¹
  rw [turn_inv'] at h'
  obtain ⟨c,hc,he⟩ := S.per_iff.mp h'
  refine ⟨g*c,Subtype.ext ?_,Subtype.ext ?_⟩
  · change g*i*g⁻¹ = g*c*i*(g*c)⁻¹
    rw [mul_assoc g c i,S.comm _ hc _ S.D.t_mem]; group
  · have eq := congrArg Subtype.val he
    change g⁻¹ * f.val * (g⁻¹)⁻¹ = c * a * c⁻¹ at eq
    change f.val = g*c*a*(g*c)⁻¹
    rw [show g*c*a*(g*c)⁻¹ = g * (c*a*c⁻¹) * g⁻¹ by group, ← eq]
    group

theorem rot_neg (h : Per e f) (ht : t ∈ S.dir f) : S.rot e t = -t := by
  obtain ⟨g,rfl,rfl⟩ := h.pair S
  have h1 := S.rot_dir g⁻¹ ht
  rw [turn_inv'] at h1
  change S.rot (g*i*g⁻¹) t = -t
  rw [S.rot_mul,S.rot_mul,S.neg_side h1,map_neg,S.rot_right]

theorem per_side' : Per pole S.side' := by
  obtain ⟨r,hr,_,he⟩ := S.knot
  rw [← he]; exact S.per_iff.mpr ⟨_,hr,rfl⟩

theorem per_sides : Per S.side S.side' := by
  have h1 : a*i=i*a := by rw [S.D.a_mul S.D.t_mem,S.D.inv_eq (show i ∈ Inv i from pole.2)]
  refine ⟨?_,fun h => S.D.t_ne (mul_eq_right.mp (congrArg Subtype.val h.symm : i*a=a))⟩
  change a * (i*a) = i*a*a
  rw [← mul_assoc,h1]

theorem double_inj (h : s+s = t+t) : s = t := by
  have h' : (2 : S.E) • (s-t) = 0 := by rw [smul_sub,two_smul,two_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left S.two_ne)

theorem eq_neg_zero (h : s = -s) : s = 0 :=
  S.double_inj (by rw [zero_add]; exact eq_neg_iff_add_eq_zero.mp h)

theorem peel {A : Type*} [AddCommGroup A] {x y z : A}
    (h : x + -y + -z = -(x+y+z)) : x = -x := by
  rw [neg_add,neg_add,add_left_inj,add_left_inj] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem neg_plane' (h : S.rot a t = -t) : t ∈ S.dir S.side' ⊔ S.dir pole := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
  change S.rot S.side.val (x+y+z) = _ at h
  rw [map_add,map_add,S.inv_fix S.side hx,S.rot_neg S.per_sides hy,S.rot_neg S.per_side.rev hz] at h
  rw [S.eq_neg_zero (peel h),zero_add]
  exact AddSubgroup.mem_sup.mpr ⟨y,hy,z,hz,rfl⟩

theorem gen_per : ∀ᶠ v in S.vf, ∃ e : Inv i, Per pole e ∧ S.rot e v = -v := by
  apply S.from_point (p := 1)
  filter_upwards [S.trace_third S.one_nice (show i ∈ Inv i from pole.2),S.ev_nice]
    with x ⟨f,hf,hc,j,hj,h1,h2⟩ hx
  exact ⟨⟨j,hj⟩,⟨h1.1.symm,fun h => h1.2 (congrArg Subtype.val h.symm)⟩,
    S.rot_neg (f := ⟨f,hf⟩) ⟨h2.1,fun h => h2.2 (congrArg Subtype.val h)⟩
      (S.col_dir S.one_nice hx hc)⟩

theorem gen_rotate : ∀ᶠ v in S.vf, ∃ c ∈ C, ∃ y ∈ S.dir S.side', ∃ z ∈ S.dir pole,
    v = S.rot c y + z := by
  filter_upwards [S.gen_per] with v ⟨e,he,hv⟩
  obtain ⟨c,hc,rfl⟩ := S.per_iff.mp he
  change S.rot (c*a*c⁻¹) v = -v at hv
  rw [S.rot_mul,S.rot_mul] at hv
  have ht : S.rot a (S.rot c⁻¹ v) = - S.rot c⁻¹ v := by
    apply S.rot_inj c
    rw [hv,map_neg,S.rot_right]
  obtain ⟨y,hy,z,hz,h⟩ := AddSubgroup.mem_sup.mp (S.neg_plane' ht)
  refine ⟨c,hc,y,hy,z,hz,?_⟩
  rw [← S.rot_fixes hc hz,← map_add,h,S.rot_right]

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {s t : S.V} {c d : G}

noncomputable def P : AddMonoid.End S.V := 1 + S.rot (i*a)

noncomputable def wave (c : G) : AddMonoid.End S.V := S.rot c + S.rot c⁻¹

theorem P_ap (t : S.V) : S.P t = t + S.rot (i*a) t := rfl

theorem wave_ap (c : G) (t : S.V) : S.wave c t = S.rot c t + S.rot c⁻¹ t := rfl

theorem P_side' (ht : t ∈ S.dir S.side') : S.P t = t + t := by
  have he : S.rot (i*a) t = t := S.inv_fix S.side' ht
  rw [S.P_ap,he]

theorem P_side (ht : t ∈ S.dir S.side) : S.P t = 0 := by
  change t + S.rot S.side'.val t = 0
  rw [S.rot_neg S.per_sides.rev ht,add_neg_cancel]

theorem P_pole (ht : t ∈ S.dir pole) : S.P t = 0 := by
  change t + S.rot S.side'.val t = 0
  rw [S.rot_neg S.per_side'.rev ht,add_neg_cancel]

theorem P_dir (t : S.V) : S.P t ∈ S.dir S.side' := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
  rw [map_add,map_add,S.P_pole hz,S.P_side hx,S.P_side' hy,zero_add,add_zero]
  exact add_mem hy hy

theorem P_rot (hc : c ∈ C) (ht : t ∈ S.dir S.side') : S.P (S.rot c t) = S.wave c t := by
  have he : S.rot (i*a) t = t := S.inv_fix S.side' ht
  have he' : i*a*c = c⁻¹*(i*a) := by
    rw [mul_assoc,S.D.a_mul hc,← mul_assoc,S.comm _ S.D.t_mem _ (C.inv_mem hc),mul_assoc]
  rw [S.P_ap,S.wave_ap,← S.rot_mul,he',S.rot_mul,he]

theorem wave_linear (c : G) (b : S.E) (t : S.V) :
    S.wave c (b • t) = b • S.wave c t := by
  rw [S.wave_ap,S.rot_linear,S.rot_linear,S.wave_ap,smul_add]

theorem wave_comm (hc : c ∈ C) (hd : d ∈ C) (t : S.V) :
    S.wave c (S.wave d t) = S.wave d (S.wave c t) := by
  simp only [S.wave_ap,map_add]
  rw [S.commute_rot (S.comm _ hc _ hd),S.commute_rot (S.comm _ hc _ (C.inv_mem hd)),
    S.commute_rot (S.comm _ (C.inv_mem hc) _ hd),S.commute_rot (S.comm _ (C.inv_mem hc) _ (C.inv_mem hd))]
  abel

def Coeff (s : S.V) (k : S.E) := ∃ c ∈ C, S.wave c s = k • s

theorem coeff_comm (hs : s ≠ 0) {k l : S.E} (hk : S.Coeff s k) (hl : S.Coeff s l) :
    Commute k l := by
  obtain ⟨c,hc,hk⟩ := hk
  obtain ⟨d,hd,hl⟩ := hl
  have h := S.wave_comm hd hc s
  rw [hk,hl,S.wave_linear,S.wave_linear,hk,hl,smul_smul,smul_smul] at h
  exact S.eval_inj hs (b := k*l) (c := l*k) h

theorem coefficient (hs : s ∈ S.dir S.side') (hne : s ≠ 0) (hc : c ∈ C) :
    ∃ k : S.E, S.Coeff s k ∧ S.wave c s = k • s := by
  have h := S.P_dir (S.rot c s)
  rw [S.P_rot hc hs] at h
  obtain ⟨k,hk⟩ := S.trans_dir _ _ hs _ h hne
  exact ⟨k,⟨c,hc,hk.symm⟩,hk.symm⟩

theorem ratios (hs : s ∈ S.dir S.side') (hne : s ≠ 0) {r : G} (hr : r ∈ C)
    (d : S.E) (hd : ∀ k, S.Coeff s k → Commute k d) :
    ∀ᶠ v in S.vf, S.P v ≠ 0 → ∃ b l : S.E,
      Commute l d ∧ S.P v = b • s ∧ S.P (S.rot r v) = (b*l) • s := by
  filter_upwards [S.gen_rotate] with v hv hPv
  obtain ⟨c,hc,y,hy,z,hz,rfl⟩ := hv
  obtain ⟨w,hw⟩ := S.trans_dir _ _ hs _ hy hne
  change w • s = y at hw
  obtain ⟨k,hk,hk'⟩ := S.coefficient hs hne hc
  obtain ⟨l,hl,hl'⟩ := S.coefficient hs hne (C.mul_mem hr hc)
  have h1 : S.P (S.rot c y + z) = (w*k) • s := by
    rw [map_add,S.P_pole hz,add_zero,S.P_rot hc hy,← hw,S.wave_linear,hk',smul_smul]
  have hk0 : k ≠ 0 := fun eq => hPv (by rw [h1,eq,mul_zero,zero_smul])
  refine ⟨w*k,k⁻¹*l,((hd k hk).inv_left₀.mul_left (hd l hl)),h1,?_⟩
  rw [map_add,S.rot_fixes hr hz,← S.rot_mul,map_add,S.P_pole hz,add_zero,
    S.P_rot (C.mul_mem hr hc) hy,← hw,S.wave_linear,hl',smul_smul,mul_assoc,
    mul_inv_cancel_left₀ hk0]

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

theorem gen_move (v : S.V) (h : S.P v ≠ 0) {Q : S.V → Prop} (hq : ∀ᶠ w in S.vf, Q w) :
    ∃ w, Q w ∧ S.P w ≠ 0 := by
  obtain ⟨w,hw,hv⟩ := (hq.and ((S.shift v).eventually hq)).exists
  by_cases he : S.P w = 0
  · exact ⟨w+v,hv,by rw [map_add,he,zero_add]; exact h⟩
  · exact ⟨w,hw,he⟩

set_option maxHeartbeats 1200000 in
theorem commute_all {s : S.V} (hs : s ∈ S.dir S.side') (hn : s ≠ 0) (d : S.E)
    (hd : ∀ k, S.Coeff s k → Commute k d) (t : S.E) : Commute t d := by
  obtain ⟨r,hr,_,hk⟩ := S.knot
  let F : S.E → S.V := fun u => S.rot r⁻¹ (u • s)
  have hF (u : S.E) : S.P (F u) = 0 := by
    have h := S.rot_dir r⁻¹ (u.2 _ _ hs)
    rw [← hk,turn_inv'] at h
    exact S.P_side h
  have hrat := S.ratios hs hn hr d hd
  have hne : S.P s ≠ 0 := by
    rw [S.P_side' hs]
    exact fun h => hn (S.eq_neg_zero (eq_neg_iff_add_eq_zero.mpr h))
  obtain ⟨v,⟨hv,h1,h2⟩,hv0⟩ := S.gen_move s hne
    (hrat.and (((S.shift (F 1)).eventually hrat).and ((S.shift (F t)).eventually hrat)))
  obtain ⟨b,l,hl,hb,hbl⟩ := hv hv0
  have h3 (u : S.E) (hu : S.P (v + F u) ≠ 0 → ∃ b' l' : S.E,
      Commute l' d ∧ S.P (v + F u) = b' • s ∧ S.P (S.rot r (v + F u)) = (b'*l') • s) :
      ∃ m : S.E, Commute m d ∧ b*m = 2*u := by
    have he : S.P (v + F u) = S.P v := by rw [map_add,hF,add_zero]
    obtain ⟨b',l',hl',hb',hbl'⟩ := hu (he ▸ hv0)
    have ebb : b' = b := S.eval_inj hn (hb'.symm.trans (he.trans hb))
    subst b'
    refine ⟨l'-l,hl'.sub_left hl,?_⟩
    have h' : S.rot r (F u) = u • s := S.rot_right _ _
    have hu' : u • s ∈ S.dir S.side' := u.2 _ _ hs
    rw [map_add,h',map_add,hbl,S.P_side' hu'] at hbl'
    refine S.eval_inj hn (b := b*(l'-l)) (c := 2*u) ?_
    change (b*(l'-l)) • s = (2*u) • s
    rw [mul_sub,sub_smul,← hbl',add_sub_cancel_left,two_mul,add_smul]
  obtain ⟨m,hm,hm'⟩ := h3 1 h1
  obtain ⟨n,hn',hn''⟩ := h3 t h2
  rw [mul_one] at hm'
  have h0 : b*m ≠ 0 := hm'.symm ▸ S.two_ne
  have hb0 := left_ne_zero_of_mul h0
  have hm0 := right_ne_zero_of_mul h0
  have he : t = m⁻¹ * n := by
    apply mul_left_cancel₀ hm0
    rw [mul_inv_cancel_left₀ hm0]
    exact mul_left_cancel₀ hb0 (by rw [← mul_assoc,hm',hn''])
  rw [he]
  exact hm.inv_left₀.mul_left hn'

theorem commutative (x y : S.E) : x*y = y*x := by
  obtain ⟨s,hs,hn⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne S.side')
  exact S.commute_all hs hn y (fun k hk =>
    (S.commute_all hs hn k (fun l hl => S.coeff_comm hn hl hk) y).symm) x

noncomputable instance field : Field S.E := { S.division with mul_comm := S.commutative }

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

theorem dAll {ι : Type*} [Finite ι] {P : (Fin n → G) → ι → Prop}
    (h : ∀ j, IsDefinable L {z | P z j}) : IsDefinable L {z | ∀ j, P z j} :=
  def_congr (Set.definable_iInter_of_finite h) fun z => by simp

theorem dEXV {P : (Fin n → G) → S.V → Prop}
    (h : ∀ ⦃m : ℕ⦄ (ρ : Fin n → Fin m) {v : (Fin m → G) → S.V}, S.DV v →
      IsDefinable L {z | P (z ∘ ρ) (v z)}) : IsDefinable L {z | ∃ t, P z t} := by
  have he (z : Fin n → G) : (∃ t, P z t) ↔ ∃ x y, P z (S.pt y - S.pt x) := by
    refine ⟨fun ⟨t,ht⟩ => ?_,fun ⟨_,_,ht⟩ => ⟨_,ht⟩⟩
    obtain ⟨x,y,_,_,rfl⟩ := S.diffSurj t
    exact ⟨x,y,ht⟩
  simp_rw [he]
  apply dEx
  apply dEx
  exact h (Fin.castSucc ∘ Fin.castSucc) (S.dDiff (DF.coord _) (DF.coord _))

def Aligned (s t : S.V) := ∃ e : Inv i, s ∈ S.dir e ∧ t ∈ S.dir e

def Along (f : G) (t : S.V) := ∀ᶠ p in genF R, ∃ q,
  S.Nice q ∧ t = S.pt q - S.pt p ∧ S.D.geo.Col p f q

theorem along_iff (t : S.V) (f : Inv i) : S.Along f t ↔ t ∈ S.dir f := by
  rw [S.in_dir]
  apply eventually_congr
  filter_upwards [S.act_pt t,(S.act_tend t).eventually S.ev_nice] with p hp hn
  refine ⟨?_,fun hc => ⟨_,hn,by rw [hp,add_sub_cancel_left],hc⟩⟩
  rintro ⟨q,hq,h1,h2⟩
  rwa [S.pt_inj hn hq (hp.trans (by rw [h1,add_sub_cancel]))]

theorem dAlong {t : (Fin n → G) → S.V} (h : S.DV t) {f : (Fin n → G) → G} (hf : DF L f) :
    IsDefinable L {z | S.Along (f z) (t z)} := by
  unfold Along
  apply dEv
  apply dEx
  exact (DF.mem (DF.coord _) S.nice.1).inter
    ((h (Fin.castSucc ∘ Fin.castSucc) (DF.coord _) (DF.coord _)).inter
    (def_col_term S.mul S.dC S.D (DF.coord _) (df_pull (df_pull hf _) _) (DF.coord _)))

theorem dAligned {s t : (Fin n → G) → S.V} (hs : S.DV s) (ht : S.DV t) :
    IsDefinable L {z | S.Aligned (s z) (t z)} := by
  have h (x y : S.V) : S.Aligned x y ↔ ∃ e ∈ Inv i, S.Along e x ∧ S.Along e y := by
    constructor
    · rintro ⟨e,h1,h2⟩
      exact ⟨e,e.2,(S.along_iff x e).mpr h1,(S.along_iff y e).mpr h2⟩
    · rintro ⟨e,he,h1,h2⟩
      exact ⟨⟨e,he⟩,(S.along_iff _ _).mp h1,(S.along_iff _ _).mp h2⟩
  simp_rw [h]
  apply dEx
  exact (DF.mem (DF.coord _) (def_Inv S.mul i)).inter
    ((S.dAlong (hs.pull _) (DF.coord _)).inter (S.dAlong (ht.pull _) (DF.coord _)))

def Probe (e : Inv i) (s t x y : S.V) := x ∉ S.dir e ∧ S.Aligned x y ∧ S.Aligned (x+s) (y+t)

theorem probe_iff {e : Inv i} {s : S.V} (hs : s ∈ S.dir e) (hn : s ≠ 0)
    (b : S.E) (x y : S.V) :
    b • x = y ↔ ∃ u v, S.Probe e s (b • s) u v ∧ S.Probe e s (b • s) (x+u) (y+v) := by
  have hu : ∀ᶠ u in S.vf, S.Probe e s (b • s) u (b • u) := by
    filter_upwards [S.ev_dir_avoid e,S.ev_dir,(S.shift s).eventually S.ev_dir] with u he ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨he,⟨f,hf,b.2 f _ hf⟩,g,hg,by rw [← smul_add]; exact b.2 g _ hg⟩
  have hv (u v : S.V) (h : S.Probe e s (b • s) u v) : b • u = v := by
    obtain ⟨hne,⟨f,hf,hf'⟩,g,hg,hg'⟩ := h
    have hfg : f ≠ g := by
      rintro rfl
      have h1 := ((S.dir f).add_mem_cancel_left hf).mp hg
      exact hne ((S.dir_sep h1 hs hn) ▸ hf)
    have h1 : b • (u+s) - (v + b • s) ∈ S.dir g := (S.dir g).sub_mem (b.2 _ _ hg) hg'
    rw [smul_add,add_sub_add_right_eq_sub] at h1
    have h2 : b • u - v ∈ S.dir f ⊓ S.dir g := ⟨(S.dir f).sub_mem (b.2 _ _ hf) hf',h1⟩
    rwa [S.sep hfg,AddSubgroup.mem_bot,sub_eq_zero] at h2
  constructor
  · rintro rfl
    obtain ⟨u,h1,h2⟩ := (hu.and ((S.shift x).eventually hu)).exists
    rw [add_comm,smul_add] at h2
    exact ⟨_,_,h1,h2⟩
  · rintro ⟨u,v,h1,h2⟩
    have h3 := hv _ _ h2
    rwa [smul_add,hv _ _ h1,add_left_inj] at h3

theorem dProbe (e : Inv i) (s : S.V) {t x y : (Fin n → G) → S.V}
    (ht : S.DV t) (hx : S.DV x) (hy : S.DV y) :
    IsDefinable L {z | S.Probe e s (t z) (x z) (y z)} :=
  (hx.dir e).compl.inter ((S.dAligned hx hy).inter (S.dAligned (hx.add (S.dConst s)) (hy.add ht)))

def DS (f : (Fin n → G) → S.E) := ∀ t : S.V, S.DV (fun z => f z • t)

theorem dScale {e : Inv i} {s : S.V} (hs : s ∈ S.dir e) (hn : s ≠ 0)
    {b : (Fin n → G) → S.E} (hb : S.DV (fun z => b z • s))
    {x : (Fin n → G) → S.V} (hx : S.DV x) : S.DV (fun z => b z • x z) := by
  intro m ρ u v hu hv
  simp_rw [S.probe_iff hs hn]
  apply S.dEXV
  intro k α w hw
  apply S.dEXV
  intro l β w' hw'
  have h := ((hb.pull ρ).pull α).pull β
  exact (S.dProbe e s h (hw.pull β) hw').inter (S.dProbe e s h
    ((((hx.pull ρ).pull α).pull β).add (hw.pull β))
    ((((S.dDiff hu hv).pull α).pull β).add hw'))

theorem dScalar {e : Inv i} {s : S.V} (hs : s ∈ S.dir e) (hn : s ≠ 0)
    {b : (Fin n → G) → S.E} (hb : S.DV (fun z => b z • s)) : S.DS b :=
  fun _ => S.dScale hs hn hb (S.dConst _)

theorem dAct {b : (Fin n → G) → S.E} (hb : S.DS b)
    {x : (Fin n → G) → S.V} (hx : S.DV x) : S.DV (fun z => b z • x z) := by
  obtain ⟨s,hs,hn⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne pole)
  exact S.dScale hs hn (hb s) hx

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}

theorem dRot {v : (Fin n → G) → S.V} (hv : S.DV v) {g : (Fin n → G) → G}
    (hg : DF L g) : S.DV (fun z => S.rot (g z) (v z)) := by
  intro m ρ x y hx hy
  have he (z : Fin m → G) : S.rot (g (z ∘ ρ)) (v (z ∘ ρ)) = S.pt (y z) - S.pt (x z) ↔
      ∃ p q, S.Nice p ∧ S.Nice q ∧ v (z ∘ ρ) = S.pt q - S.pt p ∧
        S.pt (g (z ∘ ρ) * q * (g (z ∘ ρ))⁻¹) - S.pt (g (z ∘ ρ) * p * (g (z ∘ ρ))⁻¹) =
          S.pt (y z) - S.pt (x z) := by
    constructor
    · intro h
      obtain ⟨p,q,hp,hq,hv⟩ := S.diffSurj (v (z ∘ ρ))
      exact ⟨p,q,hp,hq,hv,by rw [← S.rot_pt _ hp hq,← hv,h]⟩
    · rintro ⟨p,q,hp,hq,hv,h⟩
      rw [hv,S.rot_pt _ hp hq,h]
  simp_rw [he]
  apply dEx
  apply dEx
  have h := df_pull hg (Fin.castSucc ∘ Fin.castSucc ∘ ρ)
  exact (DF.mem (DF.coord _) S.nice.1).inter ((DF.mem (DF.coord _) S.nice.1).inter
    ((hv (Fin.castSucc ∘ Fin.castSucc ∘ ρ) (DF.coord _) (DF.coord _)).inter
    (S.dCompare (DF.mul S.mul (DF.mul S.mul h (DF.coord _)) (DF.inv S.mul h))
      (DF.mul S.mul (DF.mul S.mul h (DF.coord _)) (DF.inv S.mul h))
      (df_pull (df_pull hx _) _) (df_pull (df_pull hy _) _))))

theorem fixed_pole {t : S.V} (h : S.rot i t = t) : t ∈ S.dir pole := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
  change S.rot pole.val (x+y+z) = _ at h
  rw [map_add,map_add,S.rot_neg S.per_side hx,S.rot_neg S.per_side' hy,S.inv_fix pole hz,
    add_left_inj,← neg_add] at h
  rw [S.eq_neg_zero h.symm,zero_add]
  exact hz

theorem fixed (e : Inv i) {t : S.V} (h : S.rot e t = t) : t ∈ S.dir e := by
  obtain ⟨g,rfl⟩ := turn_pole e
  change S.rot (g*i*g⁻¹) t = t at h
  rw [S.rot_mul,S.rot_mul] at h
  have ht := S.fixed_pole (t := S.rot g⁻¹ t) (S.rot_inj g (h.trans (S.rot_right g t).symm))
  have h1 := S.rot_dir g ht
  rwa [S.rot_right] at h1

theorem axis_add (e : Inv i) (t : S.V) : t + S.rot e t ∈ S.dir e := by
  apply S.fixed
  rw [map_add,← S.rot_mul,S.D.mul_self e.2,S.rot_one,add_comm]

theorem recover (t : S.V) : (t + S.rot S.side t) + (t + S.rot S.side' t) +
    (t + S.rot (pole (i := i)).val t) = (2 : S.E) • t := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
  simp only [map_add,S.inv_fix S.side hx,S.inv_fix S.side' hy,S.inv_fix pole hz,
    S.rot_neg S.per_side hx,S.rot_neg S.per_side' hy,S.rot_neg S.per_side.rev hz,
    S.rot_neg S.per_side'.rev hz,S.rot_neg S.per_sides hy,S.rot_neg S.per_sides.rev hx,two_smul]
  abel

theorem dSC (t : S.E) : S.DS (n := n) (fun _ => t) := fun _ => S.dConst _

theorem dLinear {v : (Fin n → G) → S.V} (hv : S.DV v) (F : S.V →ₗ[S.E] S.V) :
    S.DV (fun z => F (v z)) := by
  have h (e : Inv i) : S.DV (fun z => F (v z + S.rot e (v z))) := by
    obtain ⟨t,ht,hn⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne e)
    choose b hb using fun z => S.trans_dir e t ht _ (S.axis_add e (v z)) hn
    have he (z) : b z • t = v z + S.rot e (v z) := hb z
    have h1 : S.DV (fun z => b z • t) := by
      simp_rw [he]
      exact hv.add (S.dRot hv (DF.const _))
    simp_rw [← he,map_smul]
    exact S.dScalar ht hn h1 _
  have h' := ((h S.side).add (h S.side')).add (h pole)
  have hh := S.dAct (S.dSC (2 : S.E)⁻¹) h'
  simp only [← map_add,S.recover,map_smul,inv_smul_smul₀ S.two_ne] at hh
  exact hh

theorem dEval {v : (Fin n → G) → S.V} (hv : S.DV v) (F : S.V →ₗ[S.E] S.E) :
    S.DS (fun z => F (v z)) := fun t => S.dLinear hv (F.smulRight t)

theorem dSum {ι : Type*} (s : Finset ι) {f : (Fin n → G) → ι → S.E}
    (h : ∀ j, S.DS (fun z => f z j)) : S.DS (fun z => ∑ j ∈ s, f z j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using S.dSC (n := n) 0
  | @insert a s ha ih =>
    intro t
    simp only [Finset.sum_insert ha,add_smul]
    exact (h a t).add (ih t)

theorem dMul {b c : (Fin n → G) → S.E} (hb : S.DS b) (hc : S.DS c) :
    S.DS (fun z => b z * c z) := by
  intro t
  simp only [mul_smul]
  exact S.dAct hb (hc t)

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}
variable {N : ℕ} (hN : R.rank (S1 (Set.univ : Set G)) = ↑N)

include hN in
theorem box {P : Fin n → Set G} (h : ∀ j, Gen R (P j)) :
    IsDefinable L {z | ∀ j, z j ∈ P j} ∧ R.rank {z | ∀ j, z j ∈ P j} = ↑(n*N) := by
  have hd : IsDefinable L {z | ∀ j, z j ∈ P j} :=
    dAll fun j => DF.mem (DF.coord j) (h j).1
  refine ⟨hd,?_⟩
  induction n with
  | zero =>
    rw [zero_mul]
    exact (rank_eq_zero_iff R hd).mpr ⟨Set.toFinite _,⟨fun _ => 1,fun j => j.elim0⟩⟩
  | succ n ih =>
    let F := fun (z : Fin (n+1) → G) => z ∘ Fin.castSucc
    have hf : DefFun L F := DF.defFun fun _ => DF.coord _
    have h1 (b : Fin n → G) (hb : ∀ j, b j ∈ P j.castSucc) :
        {y | ∀ j, (Fin.snoc b y : Fin (n+1) → G) j ∈ P j} = P (Fin.last n) := by
      ext y
      rw [Set.mem_setOf_eq,Fin.forall_fin_succ',Fin.snoc_last]
      simp [hb]
    have he : F '' {z | ∀ j, z j ∈ P j} = {b | ∀ j, b j ∈ P j.castSucc} := by
      ext b
      refine ⟨fun ⟨z,hz,e⟩ j => by rw [← e]; exact hz _,fun hb => ?_⟩
      obtain ⟨y,hy⟩ := (h (Fin.last n)).nonempty
      exact ⟨Fin.snoc b y,show y ∈ {y | ∀ j, (Fin.snoc b y : Fin (n+1) → G) j ∈ P j} by
        rwa [h1 b hb],by funext j; simp [F]⟩
    rw [rank_eq_image_add R hf hd N,he,ih (P := fun j => P j.castSucc)
      (fun _ => h _) (by rw [← he]; exact def_image hf hd),Nat.succ_mul]
    · rfl
    · intro b hb
      rw [he] at hb
      have hh := (rank_fiber_snoc (R := R) hd b).2
      change R.rank _ = R.rank (S1 {y | ∀ j, (Fin.snoc b y : Fin (n+1) → G) j ∈ P j}) at hh
      rw [h1 b hb,(h _).rank_eq,hN] at hh
      exact hh

include hN in
theorem box_upper {X : Set (Fin n → G)} (hd : IsDefinable L X) :
    R.rank X ≤ ↑(n*N) := by
  have h := box hN (P := fun _ : Fin n => Set.univ) (fun _ => Gen.univ)
  exact (rank_mono R hd h.1 (fun _ _ _ => trivial)).trans h.2.le

include S hN in
theorem drop_large {A : Set (Fin (n+1) → G)} (ha : IsDefinable L A)
    (hr : (↑((n+1)*N) : WithBot ℕ) ≤ R.rank A) :
    (↑(n*N) : WithBot ℕ) ≤ R.rank {b : Fin n → G |
      Gen R {y | (Fin.snoc b y : Fin (n+1) → G) ∈ A}} := by
  let F := fun (z : Fin (n+1) → G) => z ∘ Fin.castSucc
  have hf : DefFun L F := DF.defFun fun _ => DF.coord _
  let B := {b : Fin n → G | Gen R {y | (Fin.snoc b y : Fin (n+1) → G) ∈ A}}
  let X := {z | z ∈ A ∧ F z ∈ B}
  have hb : IsDefinable L B := def_gen ha
  have hx : IsDefinable L X := ha.inter (def_preimage hf hb)
  have hy : IsDefinable L (A \ X) := ha.sdiff hx
  have he : X ∪ (A \ X) = A := by
    ext z; simp [X]; tauto
  rw [Nat.succ_mul,← he] at hr
  rcases le_rank_union R _ hx hy hr with h|h
  · have h1 := rank_eq_image_add R hf hx N (by
      intro b hb
      have h2 : b ∈ B := by obtain ⟨z,hz,rfl⟩ := hb; exact hz.2
      have h3 : {z | z ∈ X ∧ F z = b} = {z | z ∈ A ∧ F z = b} :=
        Set.ext fun z => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ h2⟩,h.2⟩⟩
      rw [h3]
      exact (rank_fiber_snoc (R := R) ha b).2.trans (Gen.rank_eq h2 |>.trans hN))
    have h2 := rank_mono R (def_image hf hx) hb (by rintro _ ⟨z,hz,rfl⟩; exact hz.2)
    rw [h1] at h
    exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp h |>.trans h2
  · apply (not_add_le_rank R hf hy (n*N) N (box_upper hN (def_image hf hy)) ?_ h).elim
    rintro _ ⟨z,hz,rfl⟩ h0
    have h1 := rank_mono R (def_fiber hf hy (F z)) (def_fiber hf ha (F z)) (fun _ h => ⟨h.1.1,h.2⟩)
    obtain ⟨hd,hf'⟩ := rank_fiber_snoc (R := R) ha (F z)
    have h2 := h0.trans (h1.trans hf'.le)
    exact hz.2 ⟨hz.1,gen_of_rank S.mul S.conn hd (le_antisymm
      (rank_mono R hd H5.def_univ1 fun _ _ => trivial) (hN.le.trans h2))⟩

include S hN in
theorem meet_large {A B : Set (Fin n → G)} (ha : IsDefinable L A) (hb : IsDefinable L B)
    (hr : (↑(n*N) : WithBot ℕ) ≤ R.rank A) (hs : (↑(n*N) : WithBot ℕ) ≤ R.rank B) :
    (A ∩ B).Nonempty := by
  induction n with
  | zero =>
    rw [zero_mul] at hr hs
    obtain ⟨x,hx⟩ := (zero_le_rank_iff R ha).mp hr
    obtain ⟨y,hy⟩ := (zero_le_rank_iff R hb).mp hs
    exact ⟨x,hx,Subsingleton.elim y x ▸ hy⟩
  | succ n ih =>
    obtain ⟨x,hx,hy⟩ := ih (def_gen ha) (def_gen hb) (S.drop_large hN ha hr) (S.drop_large hN hb hs)
    obtain ⟨y,hy⟩ := (Gen.inter hx hy).nonempty
    exact ⟨Fin.snoc x y,hy⟩

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}
variable {N : ℕ} (hN : R.rank (S1 (Set.univ : Set G)) = ↑N)

def left (n m : ℕ) (z : Fin (n+m) → G) := z ∘ Fin.castAdd m
def right (n m : ℕ) (z : Fin (n+m) → G) := z ∘ Fin.natAdd n

theorem dLeft : DefFun (G := G) L (left n m) := DF.defFun fun _ => DF.coord _
theorem dRight : DefFun (G := G) L (right n m) := DF.defFun fun _ => DF.coord _

theorem join_eq (z : Fin (n+m) → G) : Fin.append (left n m z) (right n m z) = z :=
  Fin.append_castAdd_natAdd

theorem join_l (x : Fin n → G) (y : Fin m → G) : left n m (Fin.append x y) = x :=
  funext fun _ => Fin.append_left _ _ _

theorem join_r (x : Fin n → G) (y : Fin m → G) : right n m (Fin.append x y) = y :=
  funext fun _ => Fin.append_right _ _ _

theorem join_inj {x y : Fin (n+m) → G} (h : left n m x = left n m y)
    (k : right n m x = right n m y) : x = y := by rw [← join_eq (n := n) (m := m) x,h,k,join_eq]

noncomputable def tag (z : Fin (n+n) → G) : Fin n → S.V :=
  fun j => S.pt (right n n z j) - S.pt (left n n z j)

def Valid (z : Fin n → G) := ∀ j, S.Nice (z j)

theorem dValid : IsDefinable L {z : Fin n → G | S.Valid z} :=
  dAll fun _ => DF.mem (DF.coord _) S.nice.1

include hN in
theorem tag_rank (v : Fin n → S.V) :
    R.rank {z | S.Valid (right n n z) ∧ S.tag z = v} = ↑(n*N) := by
  let A := {z | S.Valid (right n n z) ∧ S.tag z = v}
  have hd : IsDefinable L A := by
    refine (S.dValid.preimage_comp (Fin.natAdd n)).inter ?_
    simp_rw [funext_iff (f := S.tag _)]
    exact dAll fun j => (S.dDiff (DF.coord _) (DF.coord _)).eq (S.dConst (v j))
  have hi : Set.InjOn (left n n) A := by
    intro x hx y hy h
    apply join_inj h
    funext j
    have he := congrFun (hx.2.trans hy.2.symm) j
    unfold tag at he
    rw [h] at he
    exact S.pt_inj (hx.1 j) (hy.1 j) (sub_left_inj.mp he)
  rw [← rank_image_of_injOn R dLeft hd hi]
  refine le_antisymm (box_upper hN (def_image dLeft hd)) ?_
  choose X hx hg using fun j => mem_genF.mp ((S.act_pt (v j)).and
    ((S.act_tend (v j)).eventually S.ev_nice) : ∀ᶠ p in genF R,
      S.pt (S.act (v j) p) = S.pt p + v j ∧ S.Nice (S.act (v j) p))
  obtain ⟨hdX,hrX⟩ := box hN hg
  rw [← hrX]
  refine rank_mono R hdX (def_image dLeft hd) ?_
  intro x h
  let y := fun j => S.act (v j) (x j)
  refine ⟨Fin.append x y,?_,join_l _ _⟩
  unfold A tag
  rw [Set.mem_setOf_eq,join_r,join_l]
  exact ⟨fun j => (hx j (h j)).2,funext fun j => by
    dsimp only [y]; rw [(hx j (h j)).1,add_sub_cancel_left]⟩

def Smooth (f : (Fin n → S.V) → Fin n → S.V) :=
  ∀ j, S.DV (fun z : Fin n → G => f (S.pt ∘ z) j)

include hN in
theorem output {f : (Fin n → S.V) → Fin n → S.V} (hf : S.Smooth f)
    (hfin : ∀ v, {x | f x = v}.Finite) :
    ∃ A : Set (Fin (n+n) → G), IsDefinable L A ∧ R.rank A = ↑((n+n)*N) ∧
      ∀ z ∈ A, ∃ x, S.tag z = f x := by
  let F := left (G := G) n (n+n)
  let H := right (G := G) n (n+n)
  let A := {z | S.Valid (F z) ∧ S.Valid (right n n (H z)) ∧ S.tag (H z) = f (S.pt ∘ F z)}
  have ha : IsDefinable L A := by
    refine (S.dValid.preimage_comp (Fin.castAdd (n+n))).inter
      ((S.dValid.preimage_comp (Fin.natAdd n ∘ Fin.natAdd n)).inter ?_)
    simp_rw [funext_iff (f := S.tag _)]
    exact dAll fun j => (S.dDiff (DF.coord _) (DF.coord _)).eq ((hf j).pull (Fin.castAdd (n+n)))
  refine ⟨H '' A,def_image dRight ha,?_,by rintro _ ⟨z,hz,rfl⟩; exact ⟨_,hz.2.2⟩⟩
  have hfinite (b) : {x | x ∈ A ∧ H x = b}.Finite := by
    apply Set.Finite.of_finite_image (f := fun x => S.pt ∘ F x)
    · apply (hfin (S.tag b)).subset
      rintro _ ⟨x,hx,rfl⟩
      exact hx.1.2.2.symm.trans (congrArg S.tag hx.2)
    · intro x hx y hy he
      exact join_inj (funext fun j => S.pt_inj (hx.1.1 j) (hy.1.1 j) (congrFun he j))
        (hx.2.trans hy.2.symm)
  have him : F '' A = {x | S.Valid x} := by
    ext x
    refine ⟨fun ⟨z,hz,h⟩ => h ▸ hz.1,fun hx => ?_⟩
    let v := f (S.pt ∘ x)
    choose p q hp hq he using fun j => S.diffSurj (v j)
    refine ⟨Fin.append x (Fin.append p q),?_,join_l _ _⟩
    simp only [A,Set.mem_setOf_eq,F,H,join_l,join_r]
    exact ⟨hx,hq,funext fun j => by unfold tag; rw [join_l,join_r]; exact (he j).symm⟩
  rw [rank_image_of_finite_fibers R dRight ha hfinite,rank_eq_image_add R dLeft ha (n*N)]
  · rw [show left n (n+n) '' A = {x | S.Valid x} from him,
      (show R.rank {x : Fin n → G | S.Valid x} = ↑(n*N) from (box hN (fun _ => S.nice)).2),add_mul]
    rfl
  · intro x hx
    have hx' : S.Valid x := by change x ∈ F '' A at hx; rw [him] at hx; exact hx
    rw [← rank_image_of_injOn R (dRight (n := n) (m := n+n)) (def_fiber dLeft ha x)
      (fun _ h _ k e => join_inj (h.2.trans k.2.symm) e)]
    rw [← S.tag_rank hN (f (S.pt ∘ x))]
    congr 1
    ext z
    constructor
    · rintro ⟨w,⟨hw,rfl⟩,rfl⟩
      exact hw.2
    · intro hz
      refine ⟨Fin.append x z,⟨?_,join_l _ _⟩,join_r _ _⟩
      simp only [A,Set.mem_setOf_eq,F,H,join_l,join_r]
      exact ⟨hx',hz⟩

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
variable {n m : ℕ}
open Module
variable {K : Type w} [Field K] [Algebra S.E K] [FiniteDimensional S.E K]

def DK (x : (Fin n → G) → K) := ∀ φ : K →ₗ[S.E] S.E, S.DS (fun z => φ (x z))

namespace DK
variable {S} {x y : (Fin n → G) → K}
theorem sub (hx : S.DK x) (hy : S.DK y) : S.DK (fun z => x z - y z) := by
  intro φ t
  simp only [map_sub,sub_smul]
  exact (hx φ t).sub (hy φ t)

theorem mul (hx : S.DK x) (hy : S.DK y) : S.DK (fun z => x z * y z) := by
  let B := Module.finBasis S.E K
  intro φ
  have he (z : Fin n → G) :
      φ (x z * y z) = ∑ j, (B.coord j) (x z) * (φ.comp (LinearMap.mulLeft S.E (B j))) (y z) := by
    have h := congrArg (fun u : K => φ (u * y z)) (B.sum_repr (x z))
    simpa only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
      Basis.coord_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply] using h.symm
  simp_rw [he]
  exact S.dSum _ (fun j => S.dMul (hx _) (hy _))

theorem pow (hx : S.DK x) (d : ℕ) : S.DK (fun z => x z ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact fun _ => S.dSC _
  | succ d ih => simp only [pow_succ]; exact ih.mul hx
end DK

def Poly (f : K → K) := ∀ ⦃n : ℕ⦄ {x : (Fin n → G) → K}, S.DK x → S.DK (fun z => f (x z))

def Few {T : Type w} (f : T → T) := ∀ v, {x | f x = v}.Finite

theorem intersect {f g : (Fin n → S.V) → Fin n → S.V}
    (hf : S.Smooth f) (hg : S.Smooth g) (h1 : Few f) (h2 : Few g) : ∃ x y, f x = g y := by
  obtain ⟨N,hN⟩ := exists_rank_eq R (H5.def_univ1 (G := G) (L := L)) ⟨fun _ => 1,trivial⟩
  obtain ⟨A,ha,hr,hA⟩ := S.output hN hf h1
  obtain ⟨B,hb,hs,hB⟩ := S.output hN hg h2
  obtain ⟨z,hz,hz'⟩ := S.meet_large hN ha hb hr.ge hs.ge
  obtain ⟨x,hx⟩ := hA z hz
  obtain ⟨y,hy⟩ := hB z hz'
  exact ⟨x,y,hx.symm.trans hy⟩

set_option maxHeartbeats 1800000 in
theorem poly_meet {f g : K → K} (hf : S.Poly f) (hg : S.Poly g) (h1 : Few f) (h2 : Few g) :
    ∃ x y, f x = g y := by
  obtain ⟨t,ht⟩ := exists_ne (0 : S.V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one S.E ht
  let n := Module.finrank S.E K
  let B : Basis (Fin n) S.E K := Module.finBasis S.E K
  let J := B.equivFun
  let q (v : Fin n → S.V) : K := J.symm (fun j => φ (v j))
  let F (h : K → K) (v : Fin n → S.V) (j : Fin n) :=
    v j + (J (h (q v) - q v) j) • t
  have hq (h : K → K) (v) : q (F h v) = h (q v) := by
    apply J.injective
    have he (v) : J (q v) = fun j => φ (v j) := J.apply_symm_apply _
    rw [he]
    funext j
    dsimp only [F]
    rw [map_add,map_smul,hφ,smul_eq_mul,mul_one,map_sub,Pi.sub_apply,he]
    exact add_sub_cancel _ _
  have sm (h : K → K) (hh : S.Poly h) : S.Smooth (F h) := by
    have hd : S.DK (fun z : Fin n → G => q (S.pt ∘ z)) := by
      intro ψ
      have he (z : Fin n → G) : ψ (q (S.pt ∘ z)) = ∑ j, φ (S.pt (z j)) * ψ (B j) := by
        have h' := congrArg ψ (B.sum_equivFun (q (S.pt ∘ z)))
        have hx : B.equivFun (q (S.pt ∘ z)) = (fun j => φ (S.pt (z j))) := J.apply_symm_apply _
        rw [hx,map_sum] at h'
        simpa only [map_smul,smul_eq_mul] using h'.symm
      simp_rw [he]
      exact S.dSum _ (fun j => S.dMul (S.dEval (S.dPoint (DF.coord j)) φ) (S.dSC _))
    intro j
    exact (S.dPoint (DF.coord j)).add (((hh hd).sub hd) (B.coord j) t)
  have few (h : K → K) (hh : Few h) : Few (F h) := by
    intro v
    apply Set.Finite.of_finite_image (f := q)
    · apply (hh (q v)).subset
      rintro _ ⟨x,hx,rfl⟩
      exact (hq h x).symm.trans (congrArg q hx)
    · intro x hx y hy he
      funext j
      have h' := congrFun (show F h x = F h y from Eq.trans hx (Eq.symm hy)) j
      dsimp only [F] at h'
      rw [he] at h'
      exact add_right_cancel h'
  obtain ⟨x,y,hxy⟩ := S.intersect (sm f hf) (sm g hg) (few f h1) (few g h2)
  exact ⟨q x,q y,(hq f x).symm.trans ((congrArg q hxy).trans (hq g y))⟩

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
open Polynomial
variable {K : Type w} [Field K]

theorem few_pow {n : ℕ} (hn : n ≠ 0) : Few (fun x : K => x ^ n) := by
  intro y
  have hp : (X : K[X])^n - Polynomial.C y ≠ 0 := by
    intro h
    have h1 := congrArg (fun P : K[X] => P.coeff n) h
    simp [coeff_X_pow,coeff_C,hn] at h1
  apply (finite_setOfPred_isRoot hp).subset
  intro x hx
  rw [Set.mem_setOf_eq,IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact hx

theorem few_sub {f : K → K} (hf : Few f) (a : K) : Few (fun x => f x - a) := by
  intro y
  exact (hf (y+a)).subset fun x hx => sub_eq_iff_eq_add.mp hx

theorem few_comp {f g : K → K} (hf : Few f) (hg : Few g) : Few (fun x => f (g x)) := by
  intro y
  exact ((hf y).biUnion (fun z _ => hg z)).subset fun x hx => Set.mem_biUnion hx rfl

theorem few_AS {n : ℕ} (hn : 1 < n) : Few (fun x : K => x ^ n - x) := by
  intro y
  have hp : (X : K[X])^n - X - Polynomial.C y ≠ 0 := by
    intro h
    have h1 := congrArg (fun P : K[X] => P.coeff n) h
    simp [coeff_X_pow,coeff_X,coeff_C,show 1 ≠ n by omega,show n ≠ 0 by omega] at h1
  apply (finite_setOfPred_isRoot hp).subset
  intro x hx
  rw [Set.mem_setOf_eq,IsRoot.def,eval_sub,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact hx

theorem mac : MacAlg.Mac S.E := by
  intro K hK hA hF
  have dc {n : ℕ} (k : K) : S.DK (n := n) (fun _ => k) := fun _ => S.dSC _
  constructor
  · intro n hn a
    by_contra h
    have ha : a ≠ 0 := fun e => h ⟨0,(zero_pow hn.ne').trans e.symm⟩
    let f := fun x : K => (x^n - a)^n
    have hf : S.Poly f := fun _ _ hx => ((hx.pow n).sub (dc a)).pow n
    have hg : S.Poly (fun x => a*f x) := fun _ _ hx => (dc a).mul (hf hx)
    have h1 : Few f := few_comp (few_pow hn.ne') (few_sub (few_pow hn.ne') a)
    have h2 : Few (fun x => a*f x) := by
      intro y
      exact (h1 (a⁻¹*y)).subset fun x h' => by
        change f x = _
        rw [← show a*f x = y from h',inv_mul_cancel_left₀ ha]
    obtain ⟨x,y,hxy⟩ := S.poly_meet hf hg h1 h2
    have hy : y^n - a ≠ 0 := fun h' => h ⟨y,sub_eq_zero.mp h'⟩
    exact h ⟨(x^n-a)/(y^n-a),by dsimp only; rw [div_pow]; exact (div_eq_iff (pow_ne_zero n hy)).mpr hxy⟩
  · intro p hp hc a
    haveI : Fact p.Prime := ⟨hp⟩
    let f := fun x : K => x^p - x
    have hf : S.Poly f := fun _ _ h => (h.pow p).sub h
    have hg : S.Poly (fun x => f x - a) := fun _ _ h => (hf h).sub (dc a)
    obtain ⟨x,y,h⟩ := S.poly_meet hg hf (few_sub (few_AS hp.one_lt) a) (few_AS hp.one_lt)
    refine ⟨x-y,?_⟩
    dsimp [f] at h
    dsimp
    rw [sub_pow_char]
    linear_combination h

theorem closed : IsAlgClosed S.E := MacAlg.isAlgClosed_of_mac S.mac

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)
open Module LinEnd

theorem half (e : Inv i) : IsHalfTurn (S.alpha e.val) := by
  haveI : FiniteDimensional S.E S.V := FiniteDimensional.of_finrank_pos (by rw [S.dimension]; decide)
  let F := (S.alpha e.val : S.V →ₗ[S.E] S.V)
  have hfix : ∀ t, t ∈ LinearMap.ker (F - LinearMap.id) ↔ t ∈ S.dir e := by
    intro t
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact ⟨S.fixed e,S.inv_fix e⟩
  obtain ⟨v,hv,hv0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne e)
  have h1 : finrank S.E (LinearMap.ker (F - LinearMap.id)) = 1 := by
    refine finrank_eq_one_iff'.mpr ⟨⟨v,(hfix v).mpr hv⟩,fun h => hv0 (congrArg Subtype.val h),?_⟩
    intro t
    obtain ⟨b,hb⟩ := S.trans_dir e _ hv _ ((hfix t).mp t.2) hv0
    exact ⟨b,Subtype.ext hb⟩
  have he : LinearMap.range (F + LinearMap.id) = LinearMap.ker (F - LinearMap.id) := by
    ext t
    rw [hfix]
    constructor
    · rintro ⟨x,rfl⟩
      change S.rot e x + x ∈ S.dir e
      rw [add_comm]; exact S.axis_add e x
    · intro ht
      refine ⟨(2 : S.E)⁻¹ • t,?_⟩
      rw [map_smul]
      change (2 : S.E)⁻¹ • (S.rot e t + t) = _
      rw [S.inv_fix e ht,← two_smul S.E,inv_smul_smul₀ S.two_ne]
  have h2 := LinearMap.finrank_range_add_finrank_ker (F + LinearMap.id)
  rw [he,h1,S.dimension] at h2
  refine ⟨by rw [← map_mul,S.D.mul_self e.2,map_one],fun he =>
    S.D.ne_one e.2 (S.alpha_inj (he.trans (map_one _).symm)),?_,h1⟩
  change finrank S.E (LinearMap.ker (F + LinearMap.id)) = 2
  omega

theorem irr (W : Submodule S.E S.V)
    (h : ∀ g, ∀ x ∈ W, S.alpha g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases he : ∃ e : Inv i, ∃ v ∈ S.dir e, v ∈ W ∧ v ≠ 0
  · right
    obtain ⟨e,v,hv,hw,hv0⟩ := he
    obtain ⟨g,rfl⟩ := turn_pole e
    have hall (f : Inv i) (t) (ht : t ∈ S.dir f) : t ∈ W := by
      obtain ⟨k,rfl⟩ := turn_pole f
      have h' := S.rot_dir g⁻¹ hv
      rw [turn_inv'] at h'
      obtain ⟨b,hb⟩ := S.trans_dir _ _ (S.rot_dir k h') _ ht
        (S.rot_nonzero _ (S.rot_nonzero _ hv0))
      rw [← hb]
      exact W.smul_mem b (h k _ (h g⁻¹ _ hw))
    refine eq_top_iff.mpr fun t _ => ?_
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := S.axes t
    exact W.add_mem (W.add_mem (hall _ _ hx) (hall _ _ hy)) (hall _ _ hz)
  · left
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot S.E).mpr ?_
    have h0 (e : Inv i) : x + S.rot e x = 0 := by
      by_contra hne
      exact he ⟨e,_,S.axis_add e x,W.add_mem hx (h _ _ hx),hne⟩
    have h1 := S.recover x
    rw [h0,h0,h0,zero_add,zero_add] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left S.two_ne

theorem generic_vanish {K V : Type w} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : G → V) (h : ∀ g, ∃ F : V →ₗ[K] V, ∀ x, F (f x) = f (g*x))
    (U : Submodule K V) (hu : ∀ᶠ x in genF R, f x ∈ U) (g : G)
    (hm : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2}) : f g ∈ U := by
  classical
  let P (k : ℕ) := ∃ W : Submodule K V, (∀ᶠ x in genF R, f x ∈ W) ∧ finrank K W = k
  have hp : ∃ k, P k := ⟨_,U,hu,rfl⟩
  obtain ⟨W,hw,he⟩ := Nat.find_spec hp
  have h1 (Z : Submodule K V) (hz : ∀ᶠ x in genF R, f x ∈ Z) : W ≤ Z := by
    have h2 : P (finrank K (W ⊓ Z : Submodule K V)) := ⟨W ⊓ Z,hw.and hz,rfl⟩
    have h3 : W ⊓ Z = W := Submodule.eq_of_le_of_finrank_le inf_le_left
      (he.le.trans (Nat.find_min' hp h2))
    exact inf_eq_left.mp h3
  obtain ⟨x,hx⟩ := hw.exists
  obtain ⟨F,hF⟩ := h (g*x⁻¹)
  have h2 : ∀ᶠ y in genF R, f y ∈ U.comap F := by
    obtain ⟨X,hX,hg⟩ := hu
    filter_upwards [ev (hg.lmul hm (g*x⁻¹))] with y hy
    rw [Submodule.mem_comap,hF]
    exact hX hy
  have h3 : F (f x) ∈ U := h1 _ h2 hx
  rwa [hF,inv_mul_cancel_right] at h3

set_option maxHeartbeats 1200000 in
theorem traces (g : G) :
    LinearMap.trace S.E S.V (S.alpha g : S.V →ₗ[S.E] S.V) =
    LinearMap.trace S.E S.V (S.alpha g⁻¹ : S.V →ₗ[S.E] S.V) := by
  haveI : FiniteDimensional S.E S.V := FiniteDimensional.of_finrank_pos (by rw [S.dimension]; decide)
  let A (x) := (S.alpha x : S.V →ₗ[S.E] S.V)
  let T := LinearMap.trace S.E S.V
  let U := LinearMap.ker ((T.comp (LinearMap.fst S.E _ _)) - (T.comp (LinearMap.snd S.E _ _)))
  have hA (x y) : A (x*y) = (A x).comp (A y) := by unfold A; rw [map_mul]; rfl
  have hU (x) : (A x,A x⁻¹) ∈ U ↔ T (A x) = T (A x⁻¹) := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]; rfl
  apply (hU _).mp
  refine generic_vanish (R := R) (fun x => (A x,A x⁻¹)) ?_ U ?_ g S.mul
  · intro x
    refine ⟨{ toFun := fun p => ((A x).comp p.1,p.2.comp (A x⁻¹))
              map_add' := by intro p q; ext <;> simp
              map_smul' := by intro b p; ext <;> simp },?_⟩
    intro y
    change ((A x).comp (A y),(A y⁻¹).comp (A x⁻¹)) = (A (x*y),A (x*y)⁻¹)
    rw [hA,mul_inv_rev,hA]
  · filter_upwards [ev (gen_bright R S.mul S.conn S.dC S.infC S.D.ti S.fin)] with x hx
    obtain ⟨e,f,rfl⟩ := S.bright_prod hx
    rw [hU,mul_inv_rev,S.D.inv_eq f.2,S.D.inv_eq e.2,hA,hA]
    exact LinearMap.trace_mul_comm S.E (A e.val) (A f.val)

end A1.Space

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

theorem transport (k : S.V ≃ₗ[S.E] S.V) : ∀ᶠ v in S.vf, ∃ e : Inv i, k v ∈ S.dir e := by
  let P := fun x y => S.Aligned (k (S.pt x) + S.pt y) (k (S.pt x) + S.pt y)
  have hd : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)} := by
    have h : S.DV (fun z : Fin 2 → G => k (S.pt (z 0)) + S.pt (z 1)) :=
      (S.dLinear (S.dPoint (DF.coord 0)) k.toLinearMap).add (S.dPoint (DF.coord 1))
    exact S.dAligned h h
  have h : ∀ᶠ x in genF R, ∀ᶠ y in genF R, P x y := by
    apply Eventually.of_forall
    intro x
    filter_upwards [S.vf_iff.mp ((S.shift (k (S.pt x))).eventually S.ev_dir)] with y ⟨e,he⟩
    unfold P
    rw [add_comm]
    exact ⟨e,he,he⟩
  obtain ⟨y,hy⟩ := ((eventually_swap (P := P) S.mul S.conn hd).mp h).exists
  have hy' := (S.vf_iff (P := fun v => S.Aligned (k v + S.pt y) (k v + S.pt y))).mpr hy
  filter_upwards [(S.shift (-(k.symm (S.pt y)))).eventually hy'] with v ⟨e,he,_⟩
  exact ⟨e,by simpa using he⟩

def Cross (k : S.V ≃ₗ[S.E] S.V) (g : G) := ∃ h : G, ∀ v, k (S.rot g v) = S.rot h (k v)

variable {S} {k : S.V ≃ₗ[S.E] S.V} {x y : G}

theorem Cross.mul (hx : S.Cross k x) (hy : S.Cross k y) : S.Cross k (x*y) := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  exact ⟨b*c,fun v => by rw [S.rot_mul,hb,hc,S.rot_mul]⟩

theorem Cross.inv (hx : S.Cross k x) : S.Cross k x⁻¹ := by
  obtain ⟨b,hb⟩ := hx
  exact ⟨b⁻¹,fun v => S.rot_inj b (by rw [← hb,S.rot_right,S.rot_right])⟩

variable (S) (k : S.V ≃ₗ[S.E] S.V)

theorem dCross {n : ℕ} {g : (Fin n → G) → G} (hg : DF L g) :
    IsDefinable L {z | S.Cross k (g z)} := by
  have he (x y : G) : (∀ v, k (S.rot x v) = S.rot y (k v)) ↔
      ¬ ∃ v, k (S.rot x v) ≠ S.rot y (k v) := not_exists_not.symm
  unfold Cross
  simp_rw [he]
  apply dEx
  have h : IsDefinable L {z : Fin (n+1) → G |
      ∃ v, k (S.rot (g (z ∘ Fin.castSucc)) v) ≠ S.rot (z (Fin.last n)) (k v)} := by
    apply S.dEXV
    intro m ρ v hv
    exact ((S.dLinear (S.dRot hv (df_pull (df_pull hg Fin.castSucc) ρ)) k.toLinearMap).eq
      (S.dRot (S.dLinear hv k.toLinearMap) (DF.coord (ρ (Fin.last n))))).compl
  exact h.compl

set_option maxHeartbeats 900000 in
theorem allCross (h0 : ∀ᶠ g in genF R, S.Cross k (g*i*g⁻¹)) (t : G) : S.Cross k t := by
  have h (e : Inv i) : ∀ᶠ g in genF R, S.Cross k (g*e.val*g⁻¹) := by
    obtain ⟨b,rfl⟩ := turn_pole e
    obtain ⟨X,hX,hg⟩ := h0
    filter_upwards [ev (hg.rmul S.mul b)] with g hx
    change S.Cross k (g*(b*i*b⁻¹)*g⁻¹)
    rw [show g*(b*i*b⁻¹)*g⁻¹ = (g*b)*i*(g*b)⁻¹ by group]
    exact hX hx
  let P := fun x g => S.Cross k (g*x*g⁻¹)
  have h1 : ∀ᶠ x in genF R, ∀ᶠ g in genF R, P x g := by
    apply Eventually.of_forall
    intro x
    obtain ⟨e,f,j,l,rfl⟩ := S.four x
    filter_upwards [h e,h f,h j,h l] with g he hf hj hl
    unfold P
    rw [show g*(e.val*f.val*(j.val*l.val))*g⁻¹ =
      g*e.val*g⁻¹*(g*f.val*g⁻¹)*(g*j.val*g⁻¹*(g*l.val*g⁻¹)) by group]
    exact (he.mul hf).mul (hj.mul hl)
  have hd : IsDefinable L {z : Fin 2 → G | P (z 0) (z 1)} :=
    S.dCross k (DF.mul S.mul (DF.mul S.mul (DF.coord 1) (DF.coord 0)) (DF.inv S.mul (DF.coord 1)))
  obtain ⟨g,X,hX,hg⟩ := ((eventually_swap (P := P) S.mul S.conn hd).mp h1).exists
  obtain ⟨z,hz,hgz⟩ := (hg.inter (hg.lmul S.mul (g⁻¹*t*g))).nonempty
  have h3 : S.Cross k (g*(g⁻¹*t*g*z)*g⁻¹) := hX hgz
  have h4 : S.Cross k (g*z*g⁻¹) := hX hz
  have h2 := h3.mul h4.inv
  rwa [show g*(g⁻¹*t*g*z)*g⁻¹*(g*z*g⁻¹)⁻¹ = t by group] at h2

end A1.Space

namespace LinEnd
open Module
variable {K : Type*} [Field K] {T : Type*} [AddCommGroup T] [Module K T]

lemma at_axis (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K T)
    (hBn : ∀ x, (∀ y, B y x = 0) → x = 0) (h : T ≃ₗ[K] T) (hh : IsHalfTurn h)
    (hB : ∀ x y, B (h x) (h y) = B x y) {u : T} (hu0' : u ≠ 0) (hu' : h u = u) :
    B u u ≠ 0 ∧ ∀ x, h x = (2 * B x u / B u u) • u - x := by
  obtain ⟨h1, -, -, h4⟩ := hh
  have hinv : ∀ x, h (h x) = x := fun x => by
    have := congrArg (fun f : T ≃ₗ[K] T => f x) h1
    simpa using this
  let t : LinearMap.ker ((h : T →ₗ[K] T) - LinearMap.id) :=
    ⟨u,by rw [LinearMap.mem_ker]; simp [hu']⟩
  have ht : t ≠ 0 := fun h => hu0' (congrArg Subtype.val h)
  have hu1 := (finrank_eq_one_iff_of_nonzero' t ht).mp h4
  have key : ∀ x, ∃ c : K, c • u = x + h x := by
    intro x
    obtain ⟨c, hc⟩ := hu1 ⟨x + h x, by
      rw [LinearMap.mem_ker]
      simp [hinv, add_comm]⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have key2 : ∀ x (c : K), c • u = x + h x → c * B u u = 2 * B x u := by
    intro x c hc
    have h5 : B (c • u) u = B (x + h x) u := by rw [hc]
    have h6 : B (h x) u = B x u := by
      have := hB x u
      rwa [hu'] at this
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, h6] at h5
    rw [h5]; ring
  have huu : B u u ≠ 0 := by
    intro h0
    apply hu0'
    apply hBn
    intro y
    obtain ⟨c, hc⟩ := key y
    have := key2 y c hc
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h2
  refine ⟨huu, fun x => ?_⟩
  obtain ⟨c, hc⟩ := key x
  have : 2 * B x u / B u u = c := by
    rw [← key2 x c hc]; field_simp
  rw [this, hc]; abel

lemma transfer (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K T)
    (hBn : ∀ x, (∀ y, B y x = 0) → x = 0) (h j k : T ≃ₗ[K] T)
    (hh : IsHalfTurn h) (hj : IsHalfTurn j)
    (bh : ∀ x y, B (h x) (h y) = B x y) (bj : ∀ x y, B (j x) (j y) = B x y)
    (bk : ∀ x y, B (k x) (k y) = B x y) {u : T} (hu : u ≠ 0)
    (hu' : h u = u) (hv : j (k u) = k u) (x : T) : k (h x) = j (k x) := by
  rw [(at_axis h2 B hBn h hh bh hu hu').2,
    (at_axis h2 B hBn j hj bj (by simpa using hu : k u ≠ 0) hv).2,
    map_sub,map_smul,bk,bk]

lemma move_axis [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (hT : finrank K T = 3)
    (B : LinearMap.BilinForm K T) (bs : ∀ x y, B x y = B y x)
    (bn : ∀ x, (∀ y, B y x = 0) → x = 0) (j : T ≃ₗ[K] T)
    (hj : IsHalfTurn j) (bj : ∀ x y, B (j x) (j y) = B x y) {u : T} (hu : B u u ≠ 0) :
    ∃ k : T ≃ₗ[K] T, (∀ x y, B (k x) (k y) = B x y) ∧ j (k u) = k u := by
  obtain ⟨w,hw,he⟩ := halfTurn_formula h2 B bn j hj bj
  have hw' : j w = w := by
    rw [he,mul_div_cancel_right₀ _ hw,two_smul,add_sub_cancel_left]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (B u u / B w w) (n := 2) (by decide)
  let z := b • w
  have hz : B z z = B u u := by
    simp only [z,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq,hb,
      div_mul_cancel₀ _ hw]
  have hjz : j z = z := by rw [show z = b • w from rfl,map_smul,hw']
  have ex : ∃ v, j v = v ∧ B v v = B u u ∧ B (u+v) (u+v) ≠ 0 := by
    by_cases h : B (u+z) (u+z) = 0
    · refine ⟨-z,by rw [map_neg,hjz],by simp [hz],?_⟩
      intro h'
      simp only [map_add,LinearMap.add_apply,map_neg,LinearMap.neg_apply,hz,neg_neg] at h h'
      apply mul_ne_zero h2 (mul_ne_zero h2 hu)
      linear_combination h + h'
    · exact ⟨z,hjz,hz,h⟩
  obtain ⟨v,hv,hn,hp⟩ := ex
  let p := u+v
  let f : Module.Dual K T := (2 / B p p) • B p
  have hf : f p = 2 := by
    change 2 / B p p * B p p = 2
    exact div_mul_cancel₀ _ hp
  let k := (Module.reflection hf).trans (LinearEquiv.neg K)
  have hk (x) : k x = (2 * B x p / B p p) • p - x := by
    rw [show k x = -(x - f x • p) from rfl,neg_sub]
    have he' : f x = 2 * B x p / B p p := by
      change 2 / B p p * B p x = _
      rw [bs p x]
      ring
    rw [he']
  refine ⟨k,(formula_halfTurn h2 hT B bs k p hp hk).2,?_⟩
  have hs : 2 * B u p = B p p := by
    simp only [p,map_add,LinearMap.add_apply,hn,bs v u]
    ring
  rw [hk,hs,div_self hp,one_smul,show p = u + v from rfl,add_sub_cancel_left,hv]

end LinEnd

namespace A1.Space
open RankLib H5 H8 H11 H12 H4 Filter LinEnd
universe u v w
variable {G : Type w} {L : Language.{u,v}} [L.Structure G] [Group G]
variable {R : MorleyRanking (G := G) L} {C : Subgroup G} {a i : G} (S : Space R C a i)

set_option maxHeartbeats 900000 in
theorem isom_cross (B : LinearMap.BilinForm S.E S.V)
    (bn : ∀ x, (∀ y, B y x = 0) → x = 0)
    (bg : ∀ g x y, B (S.alpha g x) (S.alpha g y) = B x y)
    (k : S.V ≃ₗ[S.E] S.V) (bk : ∀ x y, B (k x) (k y) = B x y) (t : G) :
    S.Cross k t := by
  apply S.allCross k _ t
  have hg : ∀ᶠ x in genF R, S.Nice x ∧ S.pt x - S.pt 1 ≠ 0 ∧
      ∃ f : Inv i, k (S.pt x - S.pt 1) ∈ S.dir f := by
    apply S.ev_nice.and
    simp only [sub_eq_add_neg]
    exact S.vf_iff.mp ((S.shift (-S.pt 1)).eventually (S.ev_nonzero.and (S.transport k)))
  obtain ⟨X,hX,hgX⟩ := hg
  filter_upwards [S.slice S.one_nice hgX] with g ⟨l,hl,h1,he,hd,hr⟩
  obtain ⟨x,⟨hxl,hx⟩,_⟩ := S.onLine hl hd hr Set.inter_subset_left
  obtain ⟨hn,hu,f,hf⟩ := hX hx
  let e : Inv i := turn g pole
  have hd' := S.col_dir S.one_nice hn (e := e) ⟨l,hl,h1,hxl,he⟩
  exact ⟨f.val,transfer S.two_ne B bn (S.alpha e) (S.alpha f) k
    (S.half e) (S.half f) (bg e) (bg f) bk hu (S.inv_fix e hd') (S.inv_fix f hf)⟩

set_option maxHeartbeats 1100000 in
theorem result : Nonempty (G ≃* Matrix.ProjGenLinGroup (Fin 2) S.E) := by
  haveI := S.closed
  refine pgl_of_irreducible S.two_ne S.dimension S.alpha S.alpha_inj S.irr S.traces
    (Inv i) S.generate ⟨i,(pole (i := i)).2⟩ (fun j hj => S.half ⟨j,hj⟩) ?_
  intro B hs hn bg j hj bj
  have bs : ∀ x y, B x y = B y x := LinearMap.BilinForm.isSymm_def.1 hs
  have bn : ∀ x, (∀ y, B y x = 0) → x = 0 :=
    fun x hx => hn.1 x (fun y => by rw [bs]; exact hx y)
  let e : Inv i := pole
  obtain ⟨u,hu,hu0⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (S.dir_ne e)
  have hu' : S.alpha i u = u := S.inv_fix e hu
  have h := (at_axis S.two_ne B bn (S.alpha i) (S.half e) (bg i) hu0 hu').1
  obtain ⟨k,bk,hk⟩ := move_axis S.two_ne S.dimension B bs bn j hj bj h
  obtain ⟨g,hg⟩ := S.isom_cross B bn bg k bk i
  refine ⟨g,LinearEquiv.ext fun v => ?_⟩
  obtain ⟨x,rfl⟩ := k.surjective v
  exact (hg x).symm.trans (transfer S.two_ne B bn (S.alpha i) j k (S.half e) hj
    (bg i) bj bk hu0 hu' hk x)

end A1.Space

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04453.main := by
  intro G _ L _ hrank hmul hconnected hinvolution hodd C hproper hdef hconn hti hindex heven
  obtain ⟨R⟩ := hrank
  obtain ⟨i,hi,hi1,hi2⟩ :=
    H10.involution R hmul hconnected hinvolution hodd hproper hdef hconn hti hindex
  obtain ⟨hinf,hcomm,hdiv,_⟩ :=
    H5.dihedral_summary R hmul hconnected hodd C hproper hdef hconn hti hindex heven
  obtain ⟨a,hD⟩ :=
    H8.exists_dih R hmul hconnected hodd C hproper hdef hconn hti hindex heven hi hi1 hi2
  have S : A1.Space R C a i := ⟨hmul,hconnected,hproper,hdef,hconn,hinf,hindex,hcomm,hdiv,hD⟩
  exact ⟨S.E,S.field,S.closed,S.two_ne,S.result⟩
