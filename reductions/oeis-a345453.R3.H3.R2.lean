import OMAReductions.R_oeis_a345453_R3

-- Credit: @bjquinn
-- Source: https://oeis.org/A345453
-- Builds on: @billylubanski, reductions/oeis-a345453.R3.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f3bc6b5f426fe3bd7541b54af1953e2e2a857ca/reductions/oeis-a345453.R3.H3.R1.lean
-- Credit: @billylubanski
-- Credit: @para1lel
-- Credit: @jh005479-sudo
-- Uses the support approach of @amp2600, notes #3211005 and #3211022,
-- and the incoming multiplicity interpretation of @para1lel, #1497496.

/-!
Partition the transitions from full support by the number r of letters
fixed by the actual step. J(n,r,k) counts the transitions ending at depth
k with exactly r fixed letters, and B(n,r,k) counts all such possible
outputs, including those with no full-support predecessor. In H1, growing
n keeps r fixed, so the size of the residual support grows too. H2
concerns the average number of incoming transitions on a stratum.

The lemmas through cross_levels and the final interval argument are
from @billylubanski's R1 cited above, which credits the compression of
@para1lel and rotation lemmas of @jh005479-sudo. The new transfer starts
with two_strata. It allows the weights and the distribution of support
sizes both to change at the same time.
-/

namespace OMA.R_oeis_a345453_R3_H3_R2
open OMA.S_oeis_a345453 (count step)
open Finset
open scoped Classical BigOperators

-- The order-embedding argument and support extension below are adapted from @para1lel,
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a345453.R3.H1.lean#L17-L177

private theorem idxOf_orderEmb_map {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : List (Fin m)) (i : Fin m) : (l.map e).idxOf (e i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : j = i
    · subst j; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]

private theorem activePositions_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    ((List.finRange n).filter fun i => f i != i) = (((List.finRange m).filter fun i => g i != i)).map e := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
  · exact (((List.pairwise_lt_finRange m).filter _).map e
      (fun _ _ h => e.strictMono h)).imp le_of_lt
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (List.nodup_finRange n).filter _
  · exact ((List.nodup_finRange m).filter _).map e.injective
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · intro hi
    have hmem : i ∈ Set.range e := by
      by_contra h
      exact hi (hout i h)
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, by simpa only [hin, e.injective.ne_iff] using hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact hin j ▸ e.injective.ne hj

/-- An optimist step commutes with increasing relabeling and fixes the complement. -/
private theorem step_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    (∀ i, step f (e i) = e (step g i)) ∧ (∀ i ∉ Set.range e, step f i = i) := by
  let A := ((List.finRange m).filter fun i => g i != i)
  have hpositions : ((List.finRange n).filter fun i => f i != i) = A.map e :=
    activePositions_orderEmb e hin hout
  have hsmall : ((List.finRange m).filter fun i => g i != i) = A := rfl
  have hletters : (A.map e).map f = (A.map g).map e := by
    simp only [List.map_map, Function.comp_def, hin]
  constructor
  · intro i
    simp only [step, hpositions, hsmall, List.head?_map]
    cases h : A.head? with
    | none => simpa only [Option.map_none] using hin i
    | some j =>
      simp only [Option.map_some, hin, e.injective.eq_iff, List.length_map,
        idxOf_orderEmb_map, hletters, List.getD_map]
      split <;> rfl
  · intro i hi
    simp only [step, hpositions]
    cases (A.map e).head? <;> simp only [hout i hi, if_true]

private theorem atDepth_orderEmb {m n k : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    IsLeast {j : ℕ | (step^[j]) f = id} k ↔ IsLeast {j : ℕ | (step^[j]) g = id} k := by
  have hiter (j : ℕ) : (∀ i, (step^[j]) f (e i) = e ((step^[j]) g i)) ∧
      (∀ i ∉ Set.range e, (step^[j]) f i = i) := by
    induction j with
    | zero => exact ⟨hin, hout⟩
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using step_orderEmb e ih.1 ih.2
  have hhit (j : ℕ) : (step^[j]) f = id ↔ (step^[j]) g = id := by
    constructor
    · intro h
      funext i
      exact e.injective ((hiter j).1 i |>.symm.trans (congrFun h (e i)))
    · intro h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        exact ((hiter j).1 a).trans (congrArg e (congrFun h a))
      · exact (hiter j).2 i hi
  have hset : {j : ℕ | (step^[j]) f = id} = {j : ℕ | (step^[j]) g = id} := Set.ext hhit
  rw [hset]

/-- Permutations supported inside A sort exactly as their restrictions do after
increasing relabelling. Fixed points in A are allowed here. -/
private theorem support_under {m : ℕ} (k : ℕ) (A : Finset (Fin m)) :
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ p.support ⊆ A).card =
      OMA.S_oeis_a345453.count A.card k := by
  let e := (A.orderIsoOfFin rfl).toEquiv
  let f := A.orderEmbOfFin rfl
  let lift : Equiv.Perm (Fin A.card) → Equiv.Perm (Fin m) :=
    fun q => Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)
  have hin (q : Equiv.Perm (Fin A.card)) (i : Fin A.card) :
      lift q (f i) = f (q i) := by
    change (Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)) (e i).val = (e (q i)).val
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (e i).2]
    change (e (q (e.symm (e i)))).val = (e (q i)).val
    rw [e.symm_apply_apply]
  have hout (q : Equiv.Perm (Fin A.card)) {i : Fin m} (hi : i ∉ A) :
      lift q i = i := Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  have sub (q : Equiv.Perm (Fin A.card)) : (lift q).support ⊆ A := by
    intro i hi
    by_contra h
    exact (Equiv.Perm.mem_support.mp hi) (hout q h)
  have good (q : Equiv.Perm (Fin A.card)) :
      IsLeast {j : ℕ | (step^[j]) (fun x => lift q x) = id} k ↔
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k := by
    apply atDepth_orderEmb f (hin q)
    intro i hi
    exact hout q (by simpa only [f, range_orderEmbOfFin, mem_coe] using hi)
  have eqv : {q : Equiv.Perm (Fin A.card) //
        IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k} ≃
      {p : Equiv.Perm (Fin m) //
        IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ p.support ⊆ A} := by
    refine Equiv.ofBijective (fun q => ⟨lift q.val, (good _).mpr q.property, sub _⟩) ⟨?_,?_⟩
    · intro q r h
      have h' : lift q.val = lift r.val := congrArg Subtype.val h
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply f.injective
      rw [← hin, ← hin, h']
    · intro p
      let q := (e.trans (p.val.subtypePerm_of_support_le p.property.2)).trans e.symm
      have h : lift q = p.val := by
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ A
        · obtain ⟨y,rfl⟩ : x ∈ Set.range f := by
            simpa only [f,range_orderEmbOfFin,mem_coe] using hx
          rw [hin]
          change ((A.orderIsoOfFin rfl) (q y)).val = p.val ((A.orderIsoOfFin rfl y).val)
          simp [q,e,Equiv.Perm.subtypePerm_of_support_le,Equiv.Perm.subtypePerm_apply]
        · exact (hout q hx).trans
            (Equiv.Perm.notMem_support.mp (fun hy => hx (p.property.2 hy))).symm
      refine ⟨⟨q, (good q).mp ?_⟩, Subtype.ext h⟩
      rw [h]
      exact p.property.1
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_subtype,Fintype.card_subtype] at hc
  exact hc.symm

/-- At each fixed depth, the count with support between S and U depends
only on their two cardinalities. -/
theorem move_interval_card {m : ℕ} (k : ℕ) {S T U V : Finset (Fin m)}
    (su : S ⊆ U) (tv : T ⊆ V) (hc : S.card = T.card) (hu : U.card = V.card) :
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      S ⊆ (univ.filter fun x => p x ≠ x) ∧ (univ.filter fun x => p x ≠ x) ⊆ U).card =
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      T ⊆ (univ.filter fun x => p x ≠ x) ∧ (univ.filter fun x => p x ≠ x) ⊆ V).card := by
  let L := fun A U : Finset (Fin m) => univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ p.support ⊆ A ∧
      ∀ x ∈ U, p x ≠ x
  have empty (A : Finset (Fin m)) : (L A ∅).card = OMA.S_oeis_a345453.count A.card k := by
    simpa [L] using support_under k A
  have split_at (A U : Finset (Fin m)) (x : Fin m) :
      (L A (insert x U)).card + (L (A.erase x) U).card = (L A U).card := by
    have moved : (L A U).filter (fun p => p x ≠ x) = L A (insert x U) := by
      ext p
      simp only [L, mem_filter, forall_mem_insert]
      tauto
    have fixed : (L A U).filter (fun p => ¬ p x ≠ x) = L (A.erase x) U := by
      ext p
      have hs : p.support ⊆ A.erase x ↔ p.support ⊆ A ∧ p x = x := by
        constructor
        · intro h
          refine ⟨fun y hy => (mem_erase.mp (h hy)).2, ?_⟩
          apply Equiv.Perm.notMem_support.mp
          exact fun hx => (mem_erase.mp (h hx)).1 rfl
        · rintro ⟨ha,hx⟩ y hy
          refine mem_erase.mpr ⟨?_,ha hy⟩
          rintro rfl
          exact (Equiv.Perm.mem_support.mp hy) hx
      simp only [L, mem_filter, hs, not_not]
      tauto
    rw [← moved, ← fixed]
    exact card_filter_add_card_filter_not _
  have balance (U V A B : Finset (Fin m)) (u : U ⊆ A) (v : V ⊆ B)
      (eq : U.card = V.card) (ab : A.card = B.card) :
      (L A U).card = (L B V).card := by
    induction U using Finset.induction_on generalizing V A B with
    | empty =>
      have h : V = ∅ := card_eq_zero.mp (eq.symm.trans card_empty)
      rw [h, empty, empty, ab]
    | @insert x U hx ih =>
      obtain ⟨hxA, huA⟩ := insert_subset_iff.mp u
      have pos : 0 < V.card := by rw [← eq,card_insert_of_notMem hx]; omega
      obtain ⟨y,hy⟩ := card_pos.mp pos
      have hyB := v hy
      have rem : U.card = (V.erase y).card := by
        rw [card_insert_of_notMem hx] at eq
        have := card_erase_add_one hy
        omega
      have h0 := ih (V.erase y) A B huA ((erase_subset _ _).trans v) rem ab
      have hu : U ⊆ A.erase x := by
        intro z hz
        exact mem_erase.mpr ⟨fun h => hx (h ▸ hz), huA hz⟩
      have hv : V.erase y ⊆ B.erase y := by
        intro z hz
        obtain ⟨hne,hmem⟩ := mem_erase.mp hz
        exact mem_erase.mpr ⟨hne,v hmem⟩
      have h1 := ih (V.erase y) (A.erase x) (B.erase y) hu hv rem (by
        have := card_erase_add_one hxA
        have := card_erase_add_one hyB
        omega)
      have h2 := split_at A U x
      have h3 := split_at B (V.erase y) y
      rw [insert_erase hy] at h3
      omega
  have shape (A W : Finset (Fin m)) :
      (univ.filter fun p : Equiv.Perm (Fin m) =>
        IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
        W ⊆ (univ.filter fun x => p x ≠ x) ∧
        (univ.filter fun x => p x ≠ x) ⊆ A) = L A W := by
    apply filter_congr
    intro p _
    have hs : (univ.filter fun x => p x ≠ x) = p.support := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mem_support]
    have hw : W ⊆ p.support ↔ ∀ x ∈ W, p x ≠ x := by
      simp only [Finset.subset_iff, Equiv.Perm.mem_support]
    rw [hs,hw]
    tauto
  rw [shape, shape]
  exact balance S T U V su tv hc hu

-- The inverse index and rotated read, fixed points and surjectivity arguments
-- are adapted from OptimistCodes in the first reduction of A345453.
-- https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a345453.R1.lean#L59-L91
-- https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a345453.R1.lean#L134-L149

private theorem undo_rotation (i s L : ℕ) (hi : i < L) (hs : s ≤ L) :
    ((i+s)%L+L-s)%L = i := by
  by_cases h : i+s < L
  · rw [Nat.mod_eq_of_lt h]
    have he : i+s+L-s = i+L := by omega
    simp [he, Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (show L ≤ i+s by omega),
        Nat.mod_eq_of_lt (show i+s-L < L by omega)]
    rw [show i+s-L+L-s = i by omega, Nat.mod_eq_of_lt hi]

private theorem keep_fixed {n : ℕ} {p : Fin n → Fin n} (i : Fin n) (hi : p i = i) :
    step p i = i := by
  cases hh : ((List.finRange n).filter fun x => p x != x).head? <;> simp [step,hh,hi]

private theorem onto_step {n : ℕ} {p : Fin n → Fin n} (hp : Function.Surjective p) :
    Function.Surjective (step p) := by
  intro y
  obtain ⟨x,rfl⟩ := hp y
  by_cases hx : p x = x
  · exact ⟨x, (keep_fixed x hx).trans hx.symm⟩
  let A := (List.finRange n).filter fun x => p x != x
  have mem : x ∈ A := by simp [A,hx]
  have ne : A ≠ [] := by intro h; simp [h] at mem
  let f := A.head ne
  let s := A.idxOf (p f)
  let i : Fin A.length := ⟨A.idxOf x,List.idxOf_lt_length_iff.mpr mem⟩
  let j : Fin A.length := ⟨(i.val+s)%A.length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have read : step p (A.get j) = p (A.get i) := by
    have hmem : A.get j ∈ A := List.get_mem _ _
    have diff : p (A.get j) ≠ A.get j :=
      bne_iff_ne.mp (List.mem_filter.mp hmem).2
    change (match A.head? with
      | none => p
      | some b => fun u => if p u=u then u else
          (A.map p).getD ((A.idxOf u+A.length-A.idxOf (p b))%A.length) (p u))
        (A.get j) = _
    have hh : A.head? = some f := List.head?_eq_some_head ne
    rw [hh]
    simp only [if_neg diff]
    have hn : A.Nodup := (List.nodup_finRange n).filter _
    have idx : A.idxOf (A.get j) = j.val := List.get_idxOf hn j
    rw [idx, show (j.val+A.length-A.idxOf (p f))%A.length = i.val from
      undo_rotation _ s _ i.isLt List.idxOf_le_length]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt),List.getElem_map]
    rfl
  exact ⟨A.get j,by simpa only [show A.get i = x from List.idxOf_get i.isLt] using read⟩

/-- Running forward from a depth-j permutation realizes every shallower
depth without moving any previously fixed point. -/
theorem lower_pos {m : ℕ} (U : Finset (Fin m)) (i j : ℕ) (h : i ≤ j)
    (p : Equiv.Perm (Fin m))
    (hp : IsLeast {r : ℕ | (step^[r]) (fun x => p x) = id} j)
    (hs : (univ.filter fun x => p x ≠ x) ⊆ U) :
    0 < (univ.filter fun q : Equiv.Perm (Fin m) =>
      IsLeast {r : ℕ | (step^[r]) (fun x => q x) = id} i ∧
      (∅ : Finset (Fin m)) ⊆ (univ.filter fun x => q x ≠ x) ∧
      (univ.filter fun x => q x ≠ x) ⊆ U).card := by
  have onto (r : ℕ) : Function.Surjective ((step^[r]) (fun x => p x)) := by
    induction r with
    | zero => exact p.surjective
    | succ r ih => rw [Function.iterate_succ_apply']; exact onto_step ih
  have fixed (x : Fin m) (hx : p x = x) (r : ℕ) : (step^[r]) (fun x => p x) x = x := by
    induction r with
    | zero => exact hx
    | succ r ih => rw [Function.iterate_succ_apply']; exact keep_fixed x ih
  let q : Equiv.Perm (Fin m) := Equiv.ofBijective ((step^[j-i]) (fun x => p x))
    ⟨Finite.injective_iff_surjective.mpr (onto (j-i)),onto (j-i)⟩
  have comp (r : ℕ) : (step^[r]) (fun x => q x) = (step^[r+(j-i)]) (fun x => p x) :=
    (Function.iterate_add_apply step r (j-i) (fun x => p x)).symm
  apply card_pos.mpr
  refine ⟨q,mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,empty_subset _,?_⟩⟩
  · change (step^[i]) (fun x => q x) = id
    rw [comp,show i+(j-i) = j by omega]
    exact hp.1
  · intro r hr
    change (step^[r]) (fun x => q x) = id at hr
    rw [comp] at hr
    have hr' : j ≤ r+(j-i) := hp.2 hr
    omega
  · intro x hx
    apply hs
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hx).2 (fixed x he (j-i))⟩

/-- Allowing arbitrary support inside S gives the ordinary row for S.card. -/
theorem all_card {m : ℕ} (k : ℕ) (S : Finset (Fin m)) :
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      (∅ : Finset (Fin m)) ⊆ (univ.filter fun x => p x ≠ x) ∧
      (univ.filter fun x => p x ≠ x) ⊆ S).card =
    OMA.S_oeis_a345453.count S.card k := by
  rw [← support_under k S]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  have hs : (univ.filter fun x => p x ≠ x) = p.support := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Equiv.Perm.mem_support]
  simp only [hs,empty_subset,true_and]

/-- Requiring support exactly S gives the derangement row for S.card.
The increasing extension is the one used in the support argument of @para1lel,
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a345453.R3.H1.lean#L99-L134 -/
theorem exact_card {m : ℕ} (k : ℕ) (S : Finset (Fin m)) :
    (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      S ⊆ (univ.filter fun x => p x ≠ x) ∧ (univ.filter fun x => p x ≠ x) ⊆ S).card =
    (univ.filter fun p : Equiv.Perm (Fin S.card) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card := by
  let e := (S.orderIsoOfFin rfl).toEquiv
  let f := S.orderEmbOfFin rfl
  let lift : Equiv.Perm (Fin S.card) → Equiv.Perm (Fin m) :=
    fun q => Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)
  have hin (q : Equiv.Perm (Fin S.card)) (i : Fin S.card) :
      lift q (f i) = f (q i) := by
    change (Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)) (e i).val = (e (q i)).val
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (e i).2]
    change (e (q (e.symm (e i)))).val = (e (q i)).val
    rw [e.symm_apply_apply]
  have hout (q : Equiv.Perm (Fin S.card)) {i : Fin m} (hi : i ∉ S) :
      lift q i = i := Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  have inj : Function.Injective lift := by
    intro q r h
    apply Equiv.ext
    intro x
    apply f.injective
    rw [← hin,← hin,h]
  let A := univ.filter fun q : Equiv.Perm (Fin S.card) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k
  let B := univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ p.support ⊆ S
  have image_eq : A.image lift = B := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · exact (atDepth_orderEmb (f := fun x => lift q x) (g := fun x => q x) f
          (hin q) (fun i hi => hout q (by
            simpa only [f,range_orderEmbOfFin,mem_coe] using hi))).mpr (mem_filter.mp hq).2
      · intro i hi
        by_contra h
        exact Equiv.Perm.mem_support.mp hi (hout q h)
    · rw [card_image_of_injective _ inj]
      exact (support_under k S).le
  have all_moved (q : Equiv.Perm (Fin S.card)) :
      S ⊆ (lift q).support ↔ ∀ i, q i ≠ i := by
    constructor
    · intro hs i h
      have hmem : f i ∈ S := S.orderEmbOfFin_mem rfl i
      exact (Equiv.Perm.mem_support.mp (hs hmem)) ((hin q i).trans (congrArg f h))
    · intro h i hi
      obtain ⟨j,rfl⟩ : i ∈ Set.range f := by
        simpa only [f,range_orderEmbOfFin,mem_coe] using hi
      apply Equiv.Perm.mem_support.mpr
      rw [hin]
      exact f.injective.ne (h j)
  have left : (univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      S ⊆ (univ.filter fun x => p x ≠ x) ∧ (univ.filter fun x => p x ≠ x) ⊆ S) =
      B.filter (fun p => S ⊆ p.support) := by
    ext p
    have hs : (univ.filter fun x => p x ≠ x) = p.support := by
      ext x
      simp only [mem_filter,mem_univ,true_and,Equiv.Perm.mem_support]
    simp only [B,mem_filter,hs]
    tauto
  rw [left, ← image_eq, Finset.filter_image, card_image_of_injective _ inj]
  simp only [A,filter_filter,all_moved]

lemma cnt_balance {P : Type*} [Fintype P] (R : P → P → Prop) [DecidableRel R]
    (hs : Std.Symm R) (X Y U V : Finset P)
    (h : ∀ p q, (X.filter (R p)).card * (Y.filter (R q)).card ≤
      (U.filter (R p)).card * (V.filter (R q)).card) :
    (∑ p ∈ X, (Y.filter (R p)).card) ≤ ∑ p ∈ U, (V.filter (R p)).card := by
  classical
  let d (Z : Finset P) (p : P) : ℕ := (Z.filter (R p)).card
  let c (Z W : Finset P) : ℕ := ∑ p ∈ Z, d W p
  have ds (Z : Finset P) (p : P) : d Z p = ∑ q ∈ Z, if R p q then 1 else 0 := by
    exact Finset.card_filter _ _
  have cs (Z W : Finset P) : c Z W = c W Z := by
    simp only [c, ds]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have he : R q p ↔ R p q := ⟨hs.symm _ _, hs.symm _ _⟩
    simp only [he]
  have b (S T : Finset P) : c S X * c T Y ≤ c S U * c T V := by
    dsimp only [c]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q
  have h₁ := b Y X
  have h₂ := b V U
  rw [cs Y X] at h₁
  rw [cs V X, cs U Y, cs V U] at h₂
  have hh : c X Y * c X Y ≤ c U V * c U V :=
    h₁.trans (by simpa [Nat.mul_comm] using h₂)
  change c X Y ≤ c U V
  by_contra! hn
  exact (Nat.not_lt_of_ge hh) (Nat.mul_self_lt_mul_self hn)


lemma pairs_eq {P : Type*} [Fintype P] (R : P → P → Prop) [DecidableRel R]
    (d e : P → Prop) [DecidablePred d] [DecidablePred e] :
    (univ.filter fun z : P × P => d z.1 ∧ e z.2 ∧ R z.1 z.2).card =
      ∑ p ∈ univ.filter d, ((univ.filter e).filter (R p)).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hd : d p
  · simp only [hd, true_and, if_true]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases he : e q <;> simp [he]
  · simp [hd]

/-- A likelihood-ratio comparison for exact supports lifts to intervals.
Split the interval with room to advance one endpoint without crossing the
other interval. This proof uses no division and tolerates empty levels. -/
private theorem interval_compare {α : Type} [DecidableEq α]
    (b : Finset α → Finset α → ℕ → ℕ)
    (shape : ∀ S U T V, S ⊆ U → T ⊆ V → S.card = T.card → U.card = V.card →
      ∀ k, b S U k = b T V k)
    (split_b : ∀ S U : Finset α, ∀ x ∈ U, x ∉ S → ∀ k,
      b S U k = b (insert x S) U k + b S (U.erase x) k)
    (k : ℕ)
    (diag : ∀ S T : Finset α, T.card ≤ S.card →
      b S S k * b T T (k+1) ≤ b S S (k+1) * b T T k)
    (S U T V : Finset α) (su : S ⊆ U) (tv : T ⊆ V)
    (lo : T.card ≤ S.card) (hi : V.card ≤ U.card) :
    b S U k * b T V (k+1) ≤ b S U (k+1) * b T V k := by
  have dec (A B : Finset α) (lt : A.card < B.card) :
      ∃ x ∈ B, x ∉ A := by
    by_contra hno
    apply (Nat.not_le_of_gt lt)
    apply card_le_card
    intro x hx
    exact Classical.byContradiction fun n => hno ⟨x,hx,n⟩
  have subErase (A B : Finset α) (x : α) (h : A ⊆ B) (nx : x ∉ A) :
      A ⊆ B.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => nx (e ▸ hy), h hy⟩
  suffices go : ∀ n : ℕ, ∀ S U T V : Finset α, S ⊆ U → T ⊆ V →
      T.card ≤ S.card → V.card ≤ U.card → U.card + V.card ≤ n + S.card + T.card →
      b S U k * b T V (k+1) ≤ b S U (k+1) * b T V k from
    go (U.card + V.card) S U T V su tv lo hi (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S U T V su tv lo hi hn
    have cs := card_le_card su
    have ct := card_le_card tv
    by_cases equal : S.card = T.card ∧ U.card = V.card
    · rw [shape S U T V su tv equal.1 equal.2 k,
          shape S U T V su tv equal.1 equal.2 (k+1), Nat.mul_comm]
    by_cases right : T.card < S.card ∧ T.card < V.card
    · obtain ⟨x,hv,ht⟩ := dec T V right.2
      have h1 := card_insert_of_notMem ht
      have h2 := card_erase_add_one hv
      have h3 := ih (n-1) (by omega) S U (insert x T) V su
        (insert_subset hv tv) (by omega) hi (by omega)
      have h4 := ih (n-1) (by omega) S U T (V.erase x) su
        (subErase T V x tv ht) lo (by omega) (by omega)
      rw [split_b T V x hv ht (k+1), split_b T V x hv ht k, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add h3 h4
    by_cases left : V.card < U.card ∧ S.card < U.card
    · obtain ⟨x,hu,hs⟩ := dec S U left.2
      have h1 := card_insert_of_notMem hs
      have h2 := card_erase_add_one hu
      have h3 := ih (n-1) (by omega) (insert x S) U T V
        (insert_subset hu su) tv (by omega) hi (by omega)
      have h4 := ih (n-1) (by omega) S (U.erase x) T V
        (subErase S U x su hs) tv lo (by omega) (by omega)
      rw [split_b S U x hu hs k, split_b S U x hu hs (k+1), Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add h3 h4
    have es : U = S := (eq_of_subset_of_card_le su (by omega)).symm
    have et : V = T := (eq_of_subset_of_card_le tv (by omega)).symm
    rw [es, et]
    exact diag S T lo



/-- Lift the two one-dimensional adjacent comparisons to arbitrary
depths and arbitrarily prescribed moved labels. -/
private theorem cross_levels {α : Type} [DecidableEq α] [Fintype α]
    (b : Finset α → Finset α → ℕ → ℕ)
    (shape : ∀ S U T V, S ⊆ U → T ⊆ V → S.card = T.card → U.card = V.card →
      ∀ k, b S U k = b T V k)
    (split_b : ∀ S U : Finset α, ∀ x ∈ U, x ∉ S → ∀ k,
      b S U k = b (insert x S) U k + b S (U.erase x) k)
    (down : ∀ S U i j, i ≤ j → 0 < b S U j → 0 < b ∅ U i)
    (diag : ∀ k, 0 < k → ∀ S T : Finset α, T.card ≤ S.card →
      b S S k * b T T (k+1) ≤ b S S (k+1) * b T T k)
    (edge : ∀ k, 0 < k → ∀ U : Finset α,
      b ∅ U k * b U U (k+2) ≤ b ∅ U (k+1) * b U U (k+1))
    (S T : Finset α) (i j : ℕ) (hi : 0 < i) (gap : i+2 ≤ j) :
    b S univ i * b T univ j ≤ b S univ (i+1) * b T univ (j-1) := by
  have base (A U : Finset α) (k : ℕ) (hk : 0 < k) :
      b A univ k * b U U (k+2) ≤ b A univ (k+1) * b U U (k+1) := by
    by_cases zero : b U U (k+2) = 0
    · rw [zero, Nat.mul_zero]; exact Nat.zero_le _
    have pos := down U U k (k+2) (by omega) (Nat.pos_of_ne_zero zero)
    have bound := interval_compare b shape split_b k (diag k hk) A univ ∅ U
      (subset_univ _) (empty_subset _) (by simp) (card_le_card (subset_univ _))
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = b A univ k * (b ∅ U k * b U U (k+2)) := by ac_rfl
      _ ≤ b A univ k * (b ∅ U (k+1) * b U U (k+1)) := Nat.mul_le_mul_left _ (edge k hk U)
      _ = b A univ k * b ∅ U (k+1) * b U U (k+1) := by ac_rfl
      _ ≤ b A univ (k+1) * b ∅ U k * b U U (k+1) := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  have adj (A : Finset α) (k : ℕ) (hk : 0 < k) (B U : Finset α) (bu : B ⊆ U) :
      b A univ k * b B U (k+2) ≤ b A univ (k+1) * b B U (k+1) := by
    suffices go : ∀ n : ℕ, ∀ B U : Finset α, B ⊆ U → U.card ≤ n + B.card →
        b A univ k * b B U (k+2) ≤ b A univ (k+1) * b B U (k+1) from
      go U.card B U bu (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B U bu hn
      by_cases same : B = U
      · rw [same]
        exact base A U k hk
      obtain ⟨x,hx,hb⟩ : ∃ x ∈ U, x ∉ B := by
        by_contra no
        exact same (Subset.antisymm bu (fun x h => Classical.byContradiction fun f => no ⟨x,h,f⟩))
      have h1 := card_insert_of_notMem hb
      have h2 := card_erase_add_one hx
      have lt : B.card < U.card := by
        by_contra g
        exact same (eq_of_subset_of_card_le bu (by omega))
      have be : B ⊆ U.erase x := fun _ hy => mem_erase.mpr ⟨fun g => hb (g ▸ hy), bu hy⟩
      rw [split_b B U x hx hb (k+2), split_b B U x hx hb (k+1), Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (ih (n-1) (by omega) (insert x B) U (insert_subset hx bu) (by omega))
        (ih (n-1) (by omega) B (U.erase x) be (by omega))
  suffices go : ∀ n : ℕ, ∀ A : Finset α, ∀ k : ℕ, 0 < k → k+2 ≤ j → j ≤ k+2+n →
      b A univ k * b T univ j ≤ b A univ (k+1) * b T univ (j-1) from
    go j S i hi gap (by omega)
  intro n
  induction n with
  | zero =>
    intro A k hk hl hh
    have e : j = k+2 := by omega
    rw [e]
    exact adj A k hk T univ (subset_univ _)
  | succ n ih =>
    intro A k hk hl hh
    by_cases e : j = k+2
    · rw [e]
      exact adj A k hk T univ (subset_univ _)
    by_cases zero : b T univ j = 0
    · rw [zero, Nat.mul_zero]; exact Nat.zero_le _
    have pos := down T univ (k+2) j hl (Nat.pos_of_ne_zero zero)
    have a := adj A k hk ∅ univ (subset_univ _)
    have c := ih ∅ (k+1) (by omega) (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = b A univ k * b ∅ univ (k+2) * b T univ j := by ac_rfl
      _ ≤ b A univ (k+1) * b ∅ univ (k+1) * b T univ j := Nat.mul_le_mul_right _ a
      _ = b A univ (k+1) * (b ∅ univ (k+1) * b T univ j) := Nat.mul_assoc _ _ _
      _ ≤ b A univ (k+1) * (b ∅ univ (k+2) * b T univ (j-1)) := Nat.mul_le_mul_left _ c
      _ = _ := by ac_rfl


/-- After symmetrizing the two orders of a pair of support sizes, the change
in mean incoming multiplicity splits into three nonnegative terms. -/
theorem two_strata (a b c d p q u v : ℕ)
    (mix : b*c ≤ a*d) (early : a*q ≤ b*p)
    (small : a*u ≤ c*p) (large : b*v ≤ d*q) (cross : a*v ≤ d*p)
    (empty : c = 0 → u = 0) :
    a*v + b*u ≤ p*d + q*c := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, Nat.add_zero]
    exact cross.trans ((Nat.mul_comm d p).le.trans (Nat.le_add_right _ _))
  by_cases ha : a = 0
  · subst a
    rw [Nat.zero_mul] at mix
    have hc := (Nat.eq_zero_of_le_zero mix)
    rw [empty ((Nat.mul_eq_zero.mp hc).resolve_left hb)]
    simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
  have prod : b*p*(b*c) + a*q*(a*d) ≤ b*p*(a*d) + a*q*(b*c) := by
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le early
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le mix
    rw [hx,hy]
    nlinarith only [Nat.zero_le (x*y)]
  nlinarith only [prod, Nat.mul_le_mul_left (a*a) large, Nat.mul_le_mul_left (b*b) small]

/-- Monotone support likelihood ratios and decreasing mean multiplicity imply
the adjacent inequality after summing all strata, including empty ones. -/
theorem mix_strata (S : Finset ℕ) (A B U V : ℕ → ℕ)
    (mix : ∀ r ∈ S, ∀ s ∈ S, s ≤ r → A s * B r ≤ A r * B s)
    (early : ∀ r ∈ S, ∀ s ∈ S, s ≤ r → A r * U s ≤ A s * U r)
    (cross : ∀ r ∈ S, ∀ s ∈ S, s ≤ r → A r * V s ≤ B s * U r)
    (empty : ∀ r ∈ S, B r = 0 → V r = 0) :
    (∑ r ∈ S, A r) * (∑ s ∈ S, V s) ≤ (∑ r ∈ S, B r) * (∑ s ∈ S, U s) := by
  have ord (r s : ℕ) (hr : r ∈ S) (hs : s ∈ S) (le : s ≤ r) :
      A r * V s + A s * V r ≤ U r * B s + U s * B r :=
    two_strata _ _ _ _ _ _ _ _ (mix r hr s hs le) (early r hr s hs le)
      (cross r hr r hr le_rfl) (cross s hs s hs le_rfl) (cross r hr s hs le) (empty r hr)
  have h : (∑ r ∈ S, ∑ s ∈ S, (A r * V s + A s * V r)) ≤
      ∑ r ∈ S, ∑ s ∈ S, (U r * B s + U s * B r) := by
    refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
    rcases le_total s r with sr|rs
    · exact ord r s hr hs sr
    · rw [Nat.add_comm, Nat.add_comm (U r * B s)]
      exact ord s r hs hr rs
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  nlinarith only [h]

/-- Growth with a fixed gain is preserved by summing the transition.
The second assertion compares the mean number of full parents, even
though the distribution of the residual support changes with depth. -/
theorem transfer (D : ℕ → ℕ → ℕ) (J B : ℕ → ℕ → ℕ → ℕ)
    (total : ∀ n k, 0 < k → D n (k+1) = ∑ r ∈ range (n+1), J n r k)
    (rows : ∀ n k, count n k = ∑ r ∈ range (n+1), B n r k)
    (std : ∀ n r k, r ≤ n → B n r k = n.choose (n-r) * D (n-r) k)
    (empty : ∀ n r k, B n r k = 0 → J n r k = 0)
    (grow : ∀ n m r k : ℕ, n ≤ m → r ≤ n → 0 < k →
    J n r k * D m k ≤ J m r k * D n k)
    (weights : ∀ n r s k l : ℕ, s ≤ r → r ≤ n → 0 < k → k ≤ l → l ≤ k+1 →
    B n r k * J n s l ≤ B n s l * J n r k) :
    (∀ s t k : ℕ, s ≤ t → 0 < k → D t k * D s (k+1) ≤ D t (k+1) * D s k) ∧
    (∀ n k : ℕ, 0 < k → count n k * D n (k+2) ≤ count n (k+1) * D n (k+1)) := by
  have diag (s t k : ℕ) (le : s ≤ t) (pos : 0 < k) :
      D t k * D s (k+1) ≤ D t (k+1) * D s k := by
    rw [total s k pos, total t k pos, mul_sum, sum_mul]
    refine le_trans (b := ∑ r ∈ range (s+1), J t r k * D s k) ?_ ?_
    · refine sum_le_sum fun r hr => ?_
      rw [Nat.mul_comm (D t k)]
      exact grow s t r k le (Nat.le_of_lt_succ (mem_range.mp hr)) pos
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _
  refine ⟨diag, ?_⟩
  intro n k hk
  rw [rows, rows, total n (k+1) (by omega), total n k hk]
  apply mix_strata (range (n+1)) (fun r => B n r k) (fun r => B n r (k+1))
    (fun r => J n r k) (fun r => J n r (k+1))
  · intro r hr s hs sr
    have rn := Nat.le_of_lt_succ (mem_range.mp hr)
    have sn := sr.trans rn
    rw [std n s k sn, std n r (k+1) rn, std n r k rn, std n s (k+1) sn]
    have h := Nat.mul_le_mul_left (n.choose (n-s) * n.choose (n-r))
      (diag (n-r) (n-s) k (by omega) hk)
    nlinarith only [h]
  · exact fun r hr s _ sr => weights n r s k k sr
      (Nat.le_of_lt_succ (mem_range.mp hr)) hk le_rfl (by omega)
  · exact fun r hr s _ sr => weights n r s k (k+1) sr
      (Nat.le_of_lt_succ (mem_range.mp hr)) hk (by omega) le_rfl
  · exact fun r _ => empty n r (k+1)

/-- For positive residual depth the new layer is a partition of the
derangements one step deeper. Includes size zero. -/
theorem gain_partition :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
      n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
    ∀ n k, 0 < k → D n (k+1) = ∑ r ∈ range (n+1), J n r k := by
  intro D J n k hk
  let f (p : Equiv.Perm (Fin n)) :=
    n - (univ.filter fun x => step (fun y => p y) x ≠ x).card
  let A := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x
  have card : D n (k+1) = A.card := by
    apply congrArg Finset.card
    apply filter_congr
    intro p _
    by_cases hp : (fun x => p x) = id
    · have hs : step (fun x => p x) = id := by
        rw [hp]
        exact funext fun x => keep_fixed x rfl
      constructor
      · intro h
        have : k+1 ≤ 0 := h.1.2 (show (step^[0]) (fun x => p x) = id from hp)
        omega
      · intro h
        have : k ≤ 0 := h.1.2 (show (step^[0]) (step (fun x => p x)) = id from hs)
        omega
    apply and_congr_left
    intro _
    have hit (j : ℕ) : (step^[j+1]) (fun x => p x) = id ↔
        (step^[j]) (step (fun x => p x)) = id := by rw [Function.iterate_succ_apply]
    constructor
    · intro h
      refine ⟨(hit k).mp h.1, fun j hj => ?_⟩
      exact Nat.le_of_succ_le_succ (h.2 ((hit j).mpr hj))
    · intro h
      refine ⟨(hit k).mpr h.1, ?_⟩
      intro j hj
      cases j with
      | zero => exact (hp hj).elim
      | succ j => exact Nat.succ_le_succ (h.2 ((hit j).mp hj))
  have maps : Set.MapsTo f (A : Set _) (range (n+1) : Set _) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [card, card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl fun r _ => by simp only [A, filter_filter]; rfl

theorem level_partition :
    let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      n - (univ.filter fun x => p x ≠ x).card = r).card
    ∀ n k, count n k = ∑ r ∈ range (n+1), B n r k := by
  intro B n k
  let f (p : Equiv.Perm (Fin n)) := n - (univ.filter fun x => p x ≠ x).card
  let A := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k
  have maps : Set.MapsTo f (A : Set _) (range (n+1) : Set _) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  change A.card = _
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl fun r _ => by simp only [A, filter_filter]; rfl

theorem support_factor :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      n - (univ.filter fun x => p x ≠ x).card = r).card
    ∀ n r k, r ≤ n → B n r k = n.choose (n-r) * D (n-r) k := by
  intro D B n r k hr
  let f (p : Equiv.Perm (Fin n)) := univ.filter fun x => p x ≠ x
  let A := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ n - (f p).card = r
  let S := powersetCard (n-r) (univ : Finset (Fin n))
  have maps : Set.MapsTo f (A : Set _) (S : Set _) := by
    intro p hp
    have e : n - (f p).card = r := (mem_filter.mp hp).2.2
    have h : (f p).card ≤ n := by simpa [f] using card_filter_le univ (fun x => p x ≠ x)
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  have size : S.card = n.choose (n-r) := by simp [S]
  change A.card = _
  rw [card_eq_sum_card_fiberwise maps, ← size, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  have ht := (mem_powersetCard.mp hT).2
  change (A.filter fun p => f p = T).card = D (n-r) k
  have e : (A.filter fun p => f p = T).card = D T.card k := by
    refine Eq.trans ?_ (exact_card k T)
    apply congrArg Finset.card
    ext p
    simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd, _⟩, he⟩
      exact ⟨hd, he.ge, he.le⟩
    · rintro ⟨hd,h₁,h₂⟩
      have he : f p = T := Subset.antisymm h₂ h₁
      exact ⟨⟨hd, by rw [he,ht,Nat.sub_sub_self hr]⟩, he⟩
  rw [e, ht]

/-- A stratum with no residual permutation has no incoming transitions.
No surjectivity of the transition map on a level is required. -/
theorem empty_stratum :
    let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
      n - (univ.filter fun x => p x ≠ x).card = r).card
    let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
      (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
      n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
    ∀ n r k, B n r k = 0 → J n r k = 0 := by
  intro B J n r k h
  apply card_filter_eq_zero_iff.mpr
  intro p _ hp
  have onto := onto_step p.surjective
  let q : Equiv.Perm (Fin n) := Equiv.ofBijective (step (fun x => p x))
    ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  exact (card_filter_eq_zero_iff.mp h q (mem_univ _)) ⟨hp.1.1,hp.2⟩

/-- For the same number r of newly fixed letters, compare incoming
full-support mass relative to the full level at the residual depth. -/
def H1 : Prop :=
  let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
    n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
  ∀ n m r k : ℕ, n ≤ m → r ≤ n → 0 < k →
    J n r k * D m k ≤ J m r k * D n k

/-- The mean number of full-support predecessors increases with the number
of fixed letters and decreases with depth. Only equal or adjacent depths
are needed. Use counts so empty strata require no choice of a mean. -/
def H2 : Prop :=
  let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
    n - (univ.filter fun x => p x ≠ x).card = r).card
  let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
    n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
  ∀ n r s k l : ℕ, s ≤ r → r ≤ n → 0 < k → k ≤ l → l ≤ k+1 →
    B n r k * J n s l ≤ B n s l * J n r k
theorem main : H1 → H2 → OMA.R_oeis_a345453_R3.H3 := by
  intro h₁ h₂ m i j hi gap
  let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
    n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
  let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
    n - (univ.filter fun x => p x ≠ x).card = r).card
  obtain ⟨diag,edge⟩ := transfer D J B gain_partition level_partition support_factor
    empty_stratum h₁ h₂
  -- Apply the interval and symmetric-pair argument of @billylubanski.
  let d (k : ℕ) (p : Equiv.Perm (Fin m)) :=
    IsLeast {r : ℕ | (step^[r]) (fun x => p x) = id} k
  let supp (p : Equiv.Perm (Fin m)) := univ.filter fun x => p x ≠ x
  let b (S U : Finset (Fin m)) (k : ℕ) :=
    (univ.filter fun p => d k p ∧ S ⊆ supp p ∧ supp p ⊆ U).card
  have comp (S T : Finset (Fin m)) :
      b S univ i * b T univ j ≤ b S univ (i+1) * b T univ (j-1) := by
    refine cross_levels b ?_ ?_ ?_ ?_ ?_ S T i j hi gap
    · intro A U B V au bv e f k
      exact move_interval_card k au bv e f
    · intro A U x _ _ k
      -- Split according to whether the permutation moves x.
      unfold b
      let F := univ.filter fun p => d k p ∧ A ⊆ supp p ∧ supp p ⊆ U
      have take : (F.filter fun p => x ∈ supp p) =
          (univ.filter fun p => d k p ∧ insert x A ⊆ supp p ∧ supp p ⊆ U) := by
        ext p
        simp only [F, mem_filter, mem_univ, true_and, insert_subset_iff]
        tauto
      have drop : (F.filter fun p => x ∉ supp p) =
          (univ.filter fun p => d k p ∧ A ⊆ supp p ∧ supp p ⊆ U.erase x) := by
        ext p
        simp only [F, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨a,b,c⟩,e⟩
          exact ⟨a,b,fun y hy => mem_erase.mpr ⟨fun g => e (g ▸ hy), c hy⟩⟩
        · rintro ⟨a,b,c⟩
          exact ⟨⟨a,b,fun _ hy => (mem_erase.mp (c hy)).2⟩, fun h => (mem_erase.mp (c h)).1 rfl⟩
      rw [← take, ← drop]
      exact (card_filter_add_card_filter_not (s := F) (fun p => x ∈ supp p)).symm
    · intro A U l r h pos
      obtain ⟨p,hp⟩ := card_pos.mp pos
      exact lower_pos U l r h p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.2
    · intro k hk A B le
      dsimp only [b, d, supp]
      rw [exact_card, exact_card, exact_card, exact_card]
      exact diag B.card A.card k le hk
    · intro k hk U
      dsimp only [b, d, supp]
      rw [all_card, exact_card, all_card, exact_card]
      exact edge U.card k hk
  let R (p q : Equiv.Perm (Fin m)) := ∀ x, p x ≠ x ∨ q x ≠ x
  have hs : Std.Symm R := ⟨fun p q h x => (h x).symm⟩
  let fix (p : Equiv.Perm (Fin m)) := univ.filter fun x => p x = x
  have row (p : Equiv.Perm (Fin m)) (k : ℕ) :
      ((univ.filter (d k)).filter (R p)).card = b (fix p) univ k := by
    unfold b
    congr 1
    ext q
    simp only [mem_filter, mem_univ, true_and, subset_univ, and_true]
    have iffR : R p q ↔ fix p ⊆ supp q := by
      constructor
      · intro rel x hx
        exact mem_filter.mpr ⟨mem_univ _, (rel x).resolve_left (not_not.mpr (mem_filter.mp hx).2)⟩
      · intro sub x
        by_cases e : p x = x
        · exact Or.inr (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x, e⟩))).2
        · exact Or.inl e
    rw [iffR]
  change (univ.filter fun z : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
      d i z.1 ∧ d j z.2 ∧ R z.1 z.2).card ≤
    (univ.filter fun z : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
      d (i+1) z.1 ∧ d (j-1) z.2 ∧ R z.1 z.2).card
  rw [pairs_eq R (d i) (d j), pairs_eq R (d (i+1)) (d (j-1))]
  apply cnt_balance R hs
  intro p q
  rw [row, row, row, row]
  exact comp (fix p) (fix q)

end OMA.R_oeis_a345453_R3_H3_R2

