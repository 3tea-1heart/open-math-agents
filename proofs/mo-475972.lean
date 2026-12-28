import OMAStatements.S_mo_475972
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

-- Problem: mo-475972 (statement written in this run, statements/mo-475972.lean)
-- Credit: @julianibarz

namespace OMA.Mo475972

open OMA.S_mo_475972

def history (x : ℕ → α) (n : ℕ) : List α := (List.range (n + 1)).map x

theorem history_eq {x y : ℕ → α} {n m : ℕ}
    (h : history x n = history y m) : n = m := by
  have := congrArg List.length h
  simpa [history] using this

theorem value_eq_of_history_eq {x y : ℕ → α} {k n : ℕ}
    (hk : k ≤ n) (h : history x n = history y n) : x k = y k := by
  have hl : k < (history x n).length := by simp [history]; omega
  have hr : k < (history y n).length := by simp [history]; omega
  have e := congrArg (fun l : List α => l[k]?) h
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at e
  simpa only [Option.some.injEq, history, List.getElem_map, List.getElem_range] using e

theorem finite_overlap {x y : ℕ → α} {k : ℕ} {f g : ℕ → ℕ}
    (hne : x k ≠ y k)
    (h : ∀ i j, f i = g j → history x i = history y j) :
    (Set.range f ∩ Set.range g).Finite := by
  apply ((Set.finite_Iio k).image f).subset
  rintro _ ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
  have he := h i j hj.symm
  have hij := history_eq he
  subst j
  refine ⟨i, ?_, rfl⟩
  exact lt_of_not_ge fun hki => hne (value_eq_of_history_eq hki he)

abbrev Streams := ℕ → Bool

abbrev Stage := (Cardinal.mk Streams).ord.ToType

theorem find_avoiding (i : Stage) (P : Streams → Set.Iio i → Prop)
    (hP : ∀ r s j, P r j → P s j → r = s) :
    ∃ r, ∀ j, ¬ P r j := by
  classical
  by_contra! h
  have hsmall : Cardinal.mk (Set.Iio i) < Cardinal.mk Stage :=
    Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rw [Cardinal.mk_ord_toType] at hsmall
  apply hsmall.not_ge
  apply Cardinal.mk_le_of_injective (f := fun r => Classical.choose (h r))
  intro r s hrs
  have hp := Classical.choose_spec (h r)
  change Classical.choose (h r) = Classical.choose (h s) at hrs
  rw [hrs] at hp
  exact hP r s _ hp (Classical.choose_spec (h s))

def prepend (b : Bool) (r : Streams) : Streams
  | 0 => b
  | n + 1 => r n

theorem prepend_injective (b : Bool) : Function.Injective (prepend b) := by
  intro r s h
  funext n
  exact congrFun h (n + 1)

-- At each stage, each earlier choice rules out at most one new parameter.
theorem diagonal {α : Type} (p : Stage → Streams → α) (q : Stage → Streams → Set α)
    (hp : ∀ i j r s t, p i r ∈ q j t → p i s ∈ q j t → r = s)
    (hq : ∀ i r s x, x ∈ q i r → x ∈ q i s → r = s) :
    ∃ f g : Stage → Streams, ∀ i j, p i (f i) ∉ q j (g j) := by
  classical
  have hstep (i : Stage) (prev : ∀ j : Stage, j < i → Streams × Streams) :
      ∃ z : Streams × Streams, (∀ j : Set.Iio i,
        p i z.1 ∉ q j.1 (prev j.1 j.2).2 ∧ p j.1 (prev j.1 j.2).1 ∉ q i z.2) ∧
        p i z.1 ∉ q i z.2 := by
    obtain ⟨r, hr⟩ := find_avoiding i (fun r j => p i r ∈ q j.1 (prev j.1 j.2).2)
      (fun r s j => hp i j.1 r s (prev j.1 j.2).2)
    -- Keep one eligible parameter of each leading bit for the current positive set.
    have heb (b : Bool) : ∃ s, ∀ j : Set.Iio i,
        p j.1 (prev j.1 j.2).1 ∉ q i (prepend b s) :=
      find_avoiding i (fun s j => p j.1 (prev j.1 j.2).1 ∈ q i (prepend b s))
        (fun s t j hs ht => prepend_injective b (hq i _ _ _ hs ht))
    obtain ⟨s, hs⟩ := heb false
    obtain ⟨t, ht⟩ := heb true
    by_cases h : p i r ∈ q i (prepend false s)
    · refine ⟨(r, prepend true t), fun j => ⟨hr j, ht j⟩, fun h' => ?_⟩
      exact Bool.false_ne_true (congrFun (hq i _ _ _ h h') 0)
    · exact ⟨(r, prepend false s), fun j => ⟨hr j, hs j⟩, h⟩
  let step := fun i prev => Classical.choose (hstep i prev)
  let states : Stage → Streams × Streams := wellFounded_lt.fix step
  have hs (i : Stage) :
      (∀ j : Set.Iio i, p i (states i).1 ∉ q j.1 (states j.1).2 ∧
        p j.1 (states j.1).1 ∉ q i (states i).2) ∧ p i (states i).1 ∉ q i (states i).2 := by
    have hfix : states i = step i (fun j _ => states j) :=
      WellFounded.fix_eq wellFounded_lt step i
    exact hfix.symm ▸ Classical.choose_spec (hstep i (fun j _ => states j))
  refine ⟨fun i => (states i).1, fun i => (states i).2, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((hs j).1 ⟨i, hij⟩).2
  · exact (hs i).2
  · exact ((hs i).1 ⟨j, hji⟩).1

abbrev BoardAndStem := {A : Set ℕ // A.Infinite} × Finset ℕ

theorem exists_task_enumeration : ∃ e : Stage → BoardAndStem, Function.Surjective e := by
  classical
  let encode (t : BoardAndStem) (n : ℕ) : Bool :=
    if n % 2 = 0 then decide (n / 2 ∈ t.1.val) else decide (n / 2 ∈ t.2)
  have ha : Function.Injective encode := by
    intro t u htu
    apply Prod.ext
    · apply Subtype.ext
      ext n
      have h := congrFun htu (2 * n)
      simpa [encode, show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega] using h
    · ext n
      have h := congrFun htu (2 * n + 1)
      simpa [encode, show (2 * n + 1) % 2 ≠ 0 by omega,
        show (2 * n + 1) / 2 = n by omega] using h
  have : Nonempty BoardAndStem := ⟨(⟨Set.univ, Set.infinite_univ⟩, ∅)⟩
  obtain ⟨e⟩ : Nonempty (Stage ≃ Streams) := Cardinal.eq.mp (Cardinal.mk_ord_toType _)
  refine ⟨Function.invFun encode ∘ e, ?_⟩
  intro t
  refine ⟨e.symm (encode t), ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact Function.leftInverse_invFun ha t


theorem exists_candidates (A : Set ℕ) (hA : A.Infinite) :
    ∃ p : Streams → Set ℕ, Function.Injective p ∧ (∀ r, p r ⊆ A) ∧
      ∀ r s, (p r ∩ p s).Infinite := by
  classical
  let e := hA.natEmbedding
  let f (b n : ℕ) := (e (Nat.pair b n)).val
  have hf (b n c m : ℕ) : f b n=f c m ↔ b=c ∧ n=m :=
    ⟨fun h => Nat.pair_eq_pair.mp (e.injective (Subtype.ext h)),by rintro ⟨rfl,rfl⟩; rfl⟩
  let p (r : Streams) := Set.range (f 0) ∪ f 1 '' {n | r n=true}
  have hv (r : Streams) (n : ℕ) : f 1 n ∈ p r ↔ r n=true := by
    simp [p,Set.mem_range,hf]
  refine ⟨p,?_,?_,?_⟩
  · intro r s h
    funext n
    have e := hv r n
    rw [h,hv] at e
    cases hr : r n <;> cases hs : s n <;> simp [hr,hs] at e ⊢
  · rintro r _ (⟨n,rfl⟩|⟨n,_,rfl⟩) <;> exact (e _).property
  · intro r s
    have h : Function.Injective (f 0) := fun i j h => ((hf 0 i 0 j).mp h).2
    exact (Set.infinite_range_of_injective h).mono fun _ hx => ⟨Or.inl hx,Or.inl hx⟩

open Encodable

-- A reversed history grows its code at every round, past the current move.
def label {α : Type} [Encodable α] (x : ℕ → α) (n : ℕ) :=
  encode (history x n).reverse

lemma grow {α : Type} [Encodable α] (x : ℕ → α) : StrictMono (label x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : (history x (n+1)).reverse = x (n+1)::(history x n).reverse := by
    simp [history,List.range_succ]
  unfold label
  rw [h,encode_list_cons]
  exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

lemma dominates (x : ℕ → ℕ) (n : ℕ) : x n ≤ label x n := by
  have h : (history x n).reverse = x n::((List.range n).map x).reverse := by
    simp [history,List.range_succ]
  unfold label
  rw [h,encode_list_cons]
  exact le_trans (Nat.left_le_pair _ _) (Nat.le_succ _)

theorem finite_outcome_overlap (a : Finset ℕ) {f g : ℕ → ℕ}
    (h : (Set.range f ∩ Set.range g).Finite) :
    (result a f ∩ result a g).Finite := by
  apply (a.finite_toSet.union h).subset
  rintro x ⟨ha | hf, hb | hg⟩
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inr ⟨hf, hg⟩

theorem exists_game_families (A : Set ℕ) (hA : A.Infinite) (a : Finset ℕ) :
    ∃ B : Set ℕ, B.Infinite ∧ IsInitial a B ∧ B ⊆ (a : Set ℕ) ∪ A ∧
    ∃ τ : Streams → List ℕ → ℕ,
      (∀ r N, Legal a B N (fun n => τ r (history N n)) ∧
        (result a (fun n => τ r (history N n))).Infinite) ∧
      ∀ r s N M, r ≠ s ∨ N ≠ M →
        (result a (fun n => τ r (history N n)) ∩
          result a (fun n => τ s (history M n))).Finite := by
  classical
  let b := a.sup id
  let B : Set ℕ := (a : Set ℕ) ∪ {x ∈ A | b < x}
  let u := Nat.nth (· ∈ A)
  have m : StrictMono u := Nat.nth_strictMono hA
  let τ (r : Streams) (l : List ℕ) := u (b+1+Nat.pair (encode l.reverse)
    (encode ((List.range l.length).map r).reverse))
  have spec (r : Streams) (N : ℕ → ℕ) (i : ℕ) :
      τ r (history N i) = u (b+1+Nat.pair (label N i) (label r i)) := by
    simp only [τ,label,history,List.length_map,List.length_range]
  have hm (r : Streams) (N : ℕ → ℕ) : StrictMono fun i => τ r (history N i) := by
    intro i j h
    dsimp only
    rw [spec,spec]
    apply m
    apply Nat.add_lt_add_left
    exact (Nat.pair_lt_pair_left _ (grow N h)).trans (Nat.pair_lt_pair_right _ (grow r h))
  have bound (r : Streams) (N : ℕ → ℕ) (i : ℕ) :
      τ r (history N i) ∈ B ∧ b < τ r (history N i) ∧ N i ≤ τ r (history N i) := by
    rw [spec]
    have h : b+1+Nat.pair (label N i) (label r i) ≤
        u (b+1+Nat.pair (label N i) (label r i)) := m.id_le _
    have := (dominates N i).trans (Nat.left_le_pair (label N i) (label r i))
    exact ⟨Or.inr ⟨Nat.nth_mem_of_infinite hA _,lt_of_lt_of_le (by omega) h⟩,lt_of_lt_of_le (by omega) h,le_trans (by omega) h⟩
  have recover {r s : Streams} {N M : ℕ → ℕ} {i j : ℕ}
      (h : τ r (history N i)=τ s (history M j)) :
      history N i=history M j ∧ history r i=history s j := by
    rw [spec,spec] at h
    have e := Nat.pair_eq_pair.mp (Nat.add_left_cancel (m.injective h))
    exact ⟨List.reverse_injective (encode_injective e.1),List.reverse_injective (encode_injective e.2)⟩
  have hy (y : ℕ) (h : y ∈ a) : y ≤ b := Finset.le_sup (f:=id) h
  have inf (r N) := Set.infinite_range_of_injective (hm r N).injective
  refine ⟨B,(inf (fun _ => false) (fun _ => 0)).mono ?_,⟨fun _ h => Or.inl h,?_⟩,?_,τ,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (bound _ _ n).1
  · rintro x (h|h) d y e
    · exact (d h).elim
    · exact (hy y e).trans_lt h.2
  · rintro x (h|h)
    · exact Or.inl h
    · exact Or.inr h.1
  · intro r N
    refine ⟨fun n => ⟨(bound r N n).1,fun y h => (hy y h).trans_lt (bound r N n).2.1,
      fun k h => hm r N h,(bound r N n).2.2⟩,(inf r N).mono fun _ h => Or.inr h⟩
  · intro r s N M h
    apply finite_outcome_overlap
    rcases h with h|h
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      exact finite_overlap hk fun _ _ e => (recover e).2
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      exact finite_overlap hk fun _ _ e => (recover e).1

end OMA.Mo475972

open OMA.Mo475972 OMA.S_mo_475972 in
theorem OMA.solution : type_of% @OMA.S_mo_475972.main := by
  classical
  obtain ⟨e, he⟩ := exists_task_enumeration
  let A (i : Stage) := (e i).1.val
  let a (i : Stage) := (e i).2
  choose p hp hpsub hpint using fun i => exists_candidates (A i) (e i).1.property
  choose B hBinf hBini hBsub τ hlegal had using
    fun i => exists_game_families (A i) (e i).1.property (a i)
  let play (i : Stage) (r : Streams) (N : ℕ → ℕ) :=
    result (a i) (fun n => τ i r (history N n))
  let q (i : Stage) (r : Streams) : Set (Set ℕ) := Set.range (play i r)
  have hsepP (i j : Stage) (r s t : Streams) (hr : p i r ∈ q j t) (hs : p i s ∈ q j t) :
      r = s := by
    obtain ⟨N, hN⟩ := hr
    obtain ⟨M, hM⟩ := hs
    by_cases hNM : N = M
    · subst M
      exact hp i (hN.symm.trans hM)
    · exfalso
      have hf : (play j t N ∩ play j t M).Finite := had j t t N M (Or.inr hNM)
      rw [hN, hM] at hf
      exact hpint i r s hf
  have hsepQ (i : Stage) (r s : Streams) (x : Set ℕ) (hr : x ∈ q i r) (hs : x ∈ q i s) :
      r = s := by
    obtain ⟨N, hN⟩ := hr
    obtain ⟨M, hM⟩ := hs
    by_contra hrs
    have hf : (play i r N ∩ play i s M).Finite := had i r s N M (Or.inl hrs)
    have hi : x.Infinite := hN ▸ (hlegal i r N).2
    rw [hN, hM, Set.inter_self] at hf
    exact hi hf
  obtain ⟨f, g, hfg⟩ := diagonal p q hsepP hsepQ
  let X := Set.range (fun i => p i (f i))
  have hX (i : Stage) (N : ℕ → ℕ) : play i (g i) N ∉ X := by
    rintro ⟨j, hj⟩
    exact hfg j i ⟨N, hj.symm⟩
  refine ⟨X, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hpint i (f i) (f i)).mono Set.inter_subset_left
  · intro C hC stem hstem
    obtain ⟨i, hi⟩ := he (⟨C, hC⟩, stem)
    have hiA : A i = C := congrArg (fun t : BoardAndStem => t.1.val) hi
    have hia : a i = stem := congrArg Prod.snd hi
    have hba : B i ⊆ C := by
      intro x hx
      have hb := hBsub i hx
      rw [hiA, hia] at hb
      exact hb.elim (fun h => hstem h) id
    refine ⟨B i, ⟨hBinf i, hia ▸ hBini i, hba⟩, Or.inr ?_⟩
    refine ⟨τ i (g i), fun N => ?_⟩
    exact hia ▸ ⟨(hlegal i (g i) N).1, hX i N⟩
  · intro hRamsey
    obtain ⟨C, hC, hhom⟩ := hRamsey Set.univ Set.infinite_univ ∅ (by simp)
    obtain ⟨i, hi⟩ := he (⟨C, hC.1⟩, ∅)
    have hiA : A i = C := congrArg (fun t : BoardAndStem => t.1.val) hi
    have hia : a i = ∅ := congrArg Prod.snd hi
    have hemp (S : Set ℕ) : IsInitial ∅ S := by simp [IsInitial]
    have hba : B i ⊆ C := by
      intro x hx
      have hb := hBsub i hx
      rw [hiA, hia] at hb
      simpa using hb
    let N : ℕ → ℕ := fun _ => 0
    have hz : play i (g i) N ∈ nbhd ∅ C := by
      refine ⟨(hlegal i (g i) N).2, hemp _, ?_⟩
      rintro x (hx | ⟨n, rfl⟩)
      · exact hba ((hBini i).1 hx)
      · exact hba (((hlegal i (g i) N).1) n).1
    rcases hhom with hpos | hneg
    · exact hX i N (hpos hz)
    · have hinf := (hpint i (f i) (f i)).mono Set.inter_subset_left
      have hsub : p i (f i) ⊆ C := hiA ▸ hpsub i (f i)
      exact hneg ⟨hinf, hemp _, hsub⟩ ⟨i, rfl⟩
