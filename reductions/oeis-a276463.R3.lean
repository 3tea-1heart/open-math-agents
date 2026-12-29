import OMAStatements.S_oeis_a276463
import Mathlib

-- Reduction oeis-a276463.R3
-- Credit: @bjquinn
-- Prior work: @Zihanbubu's R1 and notes 3016723, 3016820 for strict
-- successor growth, distinct pairs, the finite box and crossing approach.
-- The short/step/lastTerm/earlier arguments below are from R1.
-- @perturbedmuffin's notes 644525, 3141253 identify the moving pattern
-- obstacle. R2 concerns decimal child blocks. Here we use repeat queries.
-- OEIS A276457 and A276463 by Yuriy Sibirmovsky. Statement by Sudharsan Rajendiran.

namespace OMA.R_oeis_a276463_R3
open OMA.S_oeis_a276463

/- We first prove unconditionally that 0 recurs. Distinct pairs bound the number
   of times y>0 occurs via disjoint counts in the digit history (fiber).
   If a fixed zero block is absent, the few possible words of each length
   cannot supply enough large terms (countBand through zerosInSomeTerm).
   A positive term followed by a positive term already occurs in the
   earlier text and cannot extend a run of zeros across its left edge.
   The remaining questions are about return times and local repetition. -/

/-- If m recurs, arbitrarily large sources of m are repeated within their
    cube-root time window, while the index is at most the source times
    the square of its decimal length. No condition on the second output. -/
def H1 : Prop :=
  ∀ m : ℕ, (∀ B : ℕ, ∃ i ≥ B, A276457 i = m) →
    ∀ K : ℕ, ∃ i j : ℕ, i < j ∧ K < A276457 i ∧
      A276457 (i+1) = m ∧ A276457 i = A276457 j ∧
      (j-i)^3 ≤ A276457 i ∧ j ≤ A276457 i * (dig (A276457 i)).length^2

/-- Local spacing. For all sufficiently large sources in these windows,
    no second disjoint copy fits between the two aligned starts, even
    allowing the first copy to begin up to one word less one digit early.
    The second aligned term is excluded. No restriction on either output. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ i j : ℕ, i < j → K < A276457 i →
    A276457 i = A276457 j → (j-i)^3 ≤ A276457 i →
    j ≤ A276457 i * (dig (A276457 i)).length^2 →
    ∀ t : List ℕ, (terms j).dropLast = terms i ++ t →
    ∀ u : List ℕ, List.IsSuffix u ((terms i).dropLast.flatMap dig) →
    u.length < (dig (A276457 i)).length →
    cnt (dig (A276457 i)) (u ++ (dig (A276457 i) ++ t.flatMap dig)) ≤ 1

lemma stepDrop (p l : List ℕ) (_hp : p ≠ []) (k : ℕ) (hk : k ≤ p.length) :
    cnt p (l.drop k) ≤ cnt p l ∧ cnt p l ≤ 1 + cnt p (l.drop k) := by
  induction l using (measure List.length).wf.induction generalizing k with
  | h l ih =>
    change ∀ t : List ℕ, t.length < l.length → ∀ k : ℕ, k ≤ p.length →
      cnt p (t.drop k) ≤ cnt p t ∧ cnt p t ≤ 1 + cnt p (t.drop k) at ih
    cases k with
    | zero => simp
    | succ n =>
      cases l with
      | nil => simp
      | cons a t =>
        rw [List.drop_succ_cons]
        rw [cnt]
        split
        · have h := ih (t.drop n) (by simp only [List.length_drop, List.length_cons]; omega) (p.length - 1 - n) (by omega)
          rw [List.drop_drop, show n+(p.length - 1 - n) = p.length - 1 by omega] at h
          omega
        · exact ih t (by simp) n (by omega)

-- Short-pattern argument from @Zihanbubu, R1. The prefix split below also uses R1's argument.
lemma short (p l : List ℕ) (h : l.length < p.length) : cnt p l = 0 := by
  induction l with
  | nil => rw [cnt]
  | cons x t ih =>
    have hn : ¬p.isPrefixOf (x::t) := fun hx =>
      (not_le.mpr h) (List.isPrefixOf_iff_prefix.mp hx).length_le
    rw [cnt, if_neg hn]
    exact ih (by simp only [List.length_cons] at h; omega)

lemma joinCount (p l r : List ℕ) (hp : p ≠ []) :
    cnt p l + cnt p r ≤ cnt p (l ++ r) ∧
    cnt p (l ++ r) ≤ cnt p l + cnt p r + 1 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    change ∀ t : List ℕ, t.length < l.length →
      cnt p t + cnt p r ≤ cnt p (t ++ r) ∧
      cnt p (t ++ r) ≤ cnt p t + cnt p r + 1 at ih
    cases l with
    | nil => simp [cnt]
    | cons a t =>
      by_cases h : p.isPrefixOf (a :: t)
      · have hp' := List.isPrefixOf_iff_prefix.mpr
          ((List.isPrefixOf_iff_prefix.mp h).trans (List.prefix_append _ r))
        rw [List.cons_append] at hp' ⊢
        have len := (List.isPrefixOf_iff_prefix.mp h).length_le
        simp only [List.length_cons] at len
        rw [cnt, if_pos h, cnt, if_pos hp',
          List.drop_append_of_le_length (by omega)]
        have := ih (t.drop (p.length - 1)) (by simp only [List.length_drop, List.length_cons]; omega)
        omega
      · rw [List.cons_append, cnt, if_neg h, cnt]
        split
        next he =>
          have len : (a::t).length < p.length := by
            by_contra! le
            apply h
            rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
            have eq := List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp he)
            rw [← List.cons_append, List.take_append_of_le_length le] at eq
            exact eq
          simp only [List.length_cons] at len
          rw [short p t (by omega), List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
          have := stepDrop p r hp (p.length - 1 - t.length) (by omega)
          omega
        next => exact ih t (by simp)

lemma starts (p r : List ℕ) (hp : p ≠ []) :
    cnt p (p ++ r) = 1 + cnt p r := by
  have he := List.isPrefixOf_iff_prefix.mpr (List.prefix_append p r)
  cases p with
  | nil => contradiction
  | cons a t =>
    rw [List.cons_append] at he ⊢
    rw [cnt, if_pos he]
    simp

theorem jump (p l r : List ℕ) (hp : p ≠ []) :
    cnt p (l ++ (p ++ r)) = cnt p l + 1 + cnt p r ∨
    cnt p (l ++ (p ++ r)) = cnt p l + 2 + cnt p r := by
  have := joinCount p l (p ++ r) hp
  rw [starts p r hp] at this
  omega

-- R1 by @Zihanbubu, with the same sequence definitions.
lemma size (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms,ih]

lemma step (n : ℕ) :
    A276457 (n+1) = cnt (dig (A276457 n)) ((terms n).dropLast.flatMap dig) := by
  unfold A276457
  rw [terms,List.getD_eq_getElem?_getD,List.getElem?_append_right (size n).le]
  simp [size]

lemma lastTerm (n : ℕ) : terms n = (terms n).dropLast ++ [A276457 n] := by
  cases n with
  | zero => simp [A276457,terms]
  | succ n => rw [step,terms,List.dropLast_concat]; rfl

lemma earlier (i j : ℕ) (h : i < j) :
    ∃ t : List ℕ, (terms j).dropLast = terms i ++ t := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[],by rw [terms,List.dropLast_concat,List.append_nil]⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t ++ [A276457 n],by
      rw [terms,List.dropLast_concat,← List.append_assoc,← ht,← lastTerm]⟩


theorem queryJump (i j : ℕ) (h : i < j) (e : A276457 i = A276457 j) :
    ∃ t : List ℕ, (terms j).dropLast = terms i ++ t ∧
      (A276457 (j+1) = A276457 (i+1) + 1 + cnt (dig (A276457 i)) (t.flatMap dig) ∨
       A276457 (j+1) = A276457 (i+1) + 2 + cnt (dig (A276457 i)) (t.flatMap dig)) := by
  have nz : dig (A276457 i) ≠ [] := by
    unfold dig
    split
    · simp
    next hn => simpa using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hn
  obtain ⟨t,ht⟩ := earlier i j h
  refine ⟨t,ht,?_⟩
  rw [lastTerm i] at ht
  rw [step i,step j,← e,ht]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  exact jump _ _ _ nz



open Finset

lemma alphabet (n : ℕ) : ∃ S : Finset (List ℕ), S.card ≤ 10^n ∧
    ∀ l : List ℕ, l.length = n → (∀ a ∈ l, a < 10) → l ∈ S := by
  induction n with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro l hl _
    simp [List.length_eq_zero_iff.mp hl]
  | succ n ih =>
    obtain ⟨S,hS,h⟩ := ih
    refine ⟨(S ×ˢ range 10).image (fun z => z.2 :: z.1), ?_, ?_⟩
    · apply le_trans card_image_le
      rw [card_product,card_range,pow_succ]
      exact Nat.mul_le_mul_right _ hS
    · rintro (_|⟨a,t⟩) hl ha
      · simp at hl
      · simp only [List.length_cons,Nat.succ.injEq] at hl
        simp only [List.forall_mem_cons] at ha
        exact mem_image.mpr ⟨(t,a),mem_product.mpr ⟨h t hl ha.2,mem_range.mpr ha.1⟩,rfl⟩

lemma excluded (k n s : ℕ) :
    ∃ S : Finset (List ℕ), S.card ≤ (10^k-1)^n * 10^s ∧
    ∀ l : List ℕ, l.length = k*n+s → (∀ a ∈ l, a < 10) →
      ¬ List.IsInfix (List.replicate k 0) l → l ∈ S := by
  induction n with
  | zero =>
    obtain ⟨T,hT,h⟩ := alphabet s
    exact ⟨T,by simpa using hT,fun l hl ha _ => h l (by simpa using hl) ha⟩
  | succ n ih =>
    obtain ⟨T,hT,h⟩ := ih
    obtain ⟨P,hP,g⟩ := alphabet k
    let z : List ℕ := List.replicate k 0
    have hz : z ∈ P := g z (by simp [z]) (by simp [z])
    refine ⟨((P.erase z) ×ˢ T).image (fun v => v.1 ++ v.2),?_,?_⟩
    · apply le_trans card_image_le
      rw [card_product,card_erase_of_mem hz,pow_succ',mul_assoc]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right hP 1) hT
    · intro l hl ha hn
      rw [Nat.mul_succ] at hl
      have ep : (l.take k).length = k := by rw [List.length_take]; omega
      have et : (l.drop k).length = k*n+s := by rw [List.length_drop]; omega
      have eu : l.take k ≠ z := fun e => hn (by change List.IsInfix z l; rw [← e]; exact (List.take_prefix k l).isInfix)
      have ev : ¬ List.IsInfix z (l.drop k) := fun e =>
        hn (e.trans (List.drop_suffix k l).isInfix)
      exact mem_image.mpr ⟨(l.take k,l.drop k),mem_product.mpr
        ⟨mem_erase.mpr ⟨eu,g _ ep (fun a h' => ha a (List.mem_of_mem_take h'))⟩,
         h _ et (fun a h' => ha a (List.mem_of_mem_drop h')) ev⟩,List.take_append_drop _ _⟩




lemma nonemptyDig (x : ℕ) : dig x ≠ [] := by
  unfold dig
  split
  · simp
  next hn => simpa using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hn

lemma digitInj : Function.Injective dig := by
  have back (x : ℕ) : Nat.ofDigits 10 (dig x).reverse = x := by
    unfold dig
    split
    · subst x; simp
    · rw [List.reverse_reverse, Nat.ofDigits_digits]
  intro x y e
  exact (back x).symm.trans ((congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) e).trans (back y))

lemma digitHt {x L : ℕ} (hl : 0 < L) (hx : x < 10^L) : (dig x).length ≤ L := by
  unfold dig
  split
  · simp only [List.length_cons,List.length_nil]; omega
  next hn =>
    rw [List.length_reverse,Nat.length_digits _ _ (by decide) hn]
    exact Nat.log_lt_of_lt_pow hn hx

lemma csize (p l : List ℕ) : cnt p l ≤ l.length := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    change ∀ t : List ℕ, t.length < l.length → cnt p t ≤ t.length at ih
    cases l with
    | nil => simp [cnt]
    | cons x t =>
      rw [cnt,List.length_cons]
      split
      · have h := ih (t.drop (p.length-1)) (by simp only [List.length_drop,List.length_cons]; omega)
        rw [List.length_drop] at h
        omega
      · exact le_trans (ih t (by simp)) (by omega)

lemma hnext (i : ℕ) : ((terms (i+1)).dropLast.flatMap dig) = ((terms i).dropLast.flatMap dig) ++ dig (A276457 i) := by
  rw [terms,List.dropLast_concat,lastTerm i,List.flatMap_append]
  simp

lemma prefixN {i j : ℕ} (h : i ≤ j) : ∃ t, ((terms j).dropLast.flatMap dig) = ((terms i).dropLast.flatMap dig) ++ t := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ dig (A276457 j), by rw [hnext,ht,List.append_assoc]⟩

lemma boundH {N L : ℕ} (hl : 0 < L) (hN : N*L < 10^L) (i : ℕ) (hi : i ≤ N) :
    (((terms i).dropLast.flatMap dig)).length ≤ i*L ∧ A276457 i < 10^L := by
  induction i with
  | zero => simp [terms,A276457]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    constructor
    · rw [hnext,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add u (digitHt hl v)
    · rw [step]
      exact lt_of_le_of_lt ((csize _ _).trans (u.trans (Nat.mul_le_mul_right _ (by omega : i ≤ N)))) hN


lemma sumCounts (S : Finset ℕ) (f : ℕ → List ℕ) (L : ℕ)
    (hd : ∀ i ∈ S, (f i).length ≤ L)
    (hn : ∀ i ∈ S, f i ≠ [])
    (hi : Set.InjOn f S) (l : List ℕ) :
    ∑ i ∈ S, cnt (f i) l ≤ l.length * L := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    let T := S.filter fun i => (f i).isPrefixOf (a::l)
    have hT : T.card ≤ L := by
      rw [← card_range L]
      apply card_le_card_of_injOn (fun i => (f i).length - 1)
      · intro i hit
        have h := (mem_filter.mp hit).1
        have h1 := hd i h
        have h2 := List.length_pos_iff.mpr (hn i h)
        exact mem_range.mpr (by change (f i).length - 1 < L; omega)
      · intro i hit j hjt e
        change (f i).length - 1 = (f j).length - 1 at e
        obtain ⟨hu,hi'⟩ := mem_filter.mp hit
        obtain ⟨hv,hj'⟩ := mem_filter.mp hjt
        have u := List.length_pos_iff.mpr (hn i hu)
        have v := List.length_pos_iff.mpr (hn j hv)
        apply hi hu hv
        rw [List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp hi')]
        exact (congrArg (fun k => (a::l).take k) (show (f i).length = (f j).length by omega)).trans
          (List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp hj')).symm
    calc
      _ ≤ ∑ i ∈ S, (cnt (f i) l + if (f i).isPrefixOf (a::l) then 1 else 0) := by
        refine sum_le_sum ?_
        intro i h
        rw [cnt]
        split
        · have := (stepDrop (f i) l (hn i h) ((f i).length - 1) (by omega)).1
          omega
        · simp
      _ = (∑ i ∈ S, cnt (f i) l) + T.card := by rw [sum_add_distrib,sum_boole]; simp [T]
      _ ≤ _ := by rw [List.length_cons,Nat.succ_mul]; exact Nat.add_le_add ih hT

lemma fiber (N L : ℕ) (hl : 0 < L) (hN : N*L < 10^L) (y : ℕ) :
    ((range N).filter fun i => A276457 (i+1) = y).card * y ≤ N*L*L := by
  let S := (range N).filter fun i => A276457 (i+1) = y
  let f := fun i => dig (A276457 i)
  have m (i : ℕ) (hi : i ∈ S) : i < N ∧ A276457 (i+1) = y :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have strict (i j : ℕ) (e : i < j) (h : f i = f j) : A276457 (i+1) < A276457 (j+1) := by
    obtain ⟨t,ht,hd⟩ := queryJump i j e (digitInj h)
    omega
  have inj : Set.InjOn f S := by
    intro i hi j hj he
    have := (m i hi).2
    have := (m j hj).2
    rcases lt_trichotomy i j with e|e|e
    · have := strict i j e he; omega
    · exact e
    · have := strict j i e he.symm; omega
  have hd : ∀ i ∈ S, (f i).length ≤ L := fun i hi =>
    digitHt hl (boundH hl hN i (m i hi).1.le).2
  calc
    _ = ∑ _ ∈ S, y := by simp [S]
    _ ≤ ∑ i ∈ S, cnt (f i) (((terms N).dropLast.flatMap dig)) := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨hiN,hy⟩ := m i hi
      obtain ⟨t,ht⟩ := prefixN hiN.le
      have u := (joinCount (f i) (((terms i).dropLast.flatMap dig)) t (nonemptyDig _)).1
      rw [← ht] at u
      exact le_trans (le_of_eq (hy.symm.trans (step i))) (le_trans (Nat.le_add_right _ _) u)
    _ ≤ _ := (sumCounts S f L hd (fun i _ => nonemptyDig _) inj (((terms N).dropLast.flatMap dig))).trans
      (Nat.mul_le_mul_right L (boundH hl hN N le_rfl).1)


lemma countBand (N L k n d : ℕ) (hkn : 0 < k*n) (hl : 0 < L) (hN : N*L < 10^L)
    (avoid : ∀ i, ¬ List.IsInfix (List.replicate k 0) (dig (A276457 i))) :
    ((range N).filter fun i => (dig (A276457 (i+1))).length = k*n+(d+1)).card * 10^(k*n) ≤
      (10^k-1)^n * 10 * (N*L*L) := by
  obtain ⟨T,hT,g⟩ := excluded k n (d+1)
  let S := (range N).filter fun i => (dig (A276457 (i+1))).length = k*n+(d+1)
  let f := fun i => dig (A276457 (i+1))
  have cover : Set.MapsTo f S T := by
    intro i hi
    apply g _ (mem_filter.mp hi).2 _ (avoid _)
    simp only [dig]
    split
    · simp
    · intro a ha
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
  have per (p : List ℕ) : (S.filter fun i => f i = p).card * 10^(k*n+d) ≤ N*L*L := by
    by_cases e : (S.filter fun i => f i = p).Nonempty
    · obtain ⟨i,hi⟩ := e
      obtain ⟨hu,hv⟩ := mem_filter.mp hi
      have len := (mem_filter.mp hu).2
      have low : 10^(k*n+d) ≤ A276457 (i+1) := by
        by_contra! sm
        have := digitHt (show 0 < k*n+d by omega) sm
        omega
      refine le_trans (Nat.mul_le_mul ?_ low) (fiber N L hl hN (A276457 (i+1)))
      apply card_le_card
      intro j hj
      obtain ⟨hj',hg⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj').1,digitInj (hg.trans hv.symm)⟩
    · rw [not_nonempty_iff_eq_empty.mp e]; simp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^d by positivity)
  change S.card * 10^(k*n) * 10^d ≤ _
  rw [mul_assoc,← pow_add,card_eq_sum_card_fiberwise cover,sum_mul]
  calc
    _ ≤ ∑ _ ∈ T, N*L*L := sum_le_sum fun p _ => per p
    _ = T.card * (N*L*L) := by simp
    _ ≤ _ := by
      apply le_trans (Nat.mul_le_mul_right _ hT)
      rw [pow_succ]
      exact le_of_eq (by ring)


lemma lowerLarge (N A : ℕ) (hA : 0 < A) :
    N ≤ A^2 + 2*((range N).filter fun i => A ≤ A276457 (i+1)).card := by
  let S := (range N).filter fun i => A276457 i < A ∧ A276457 (i+1) < A
  let T := (range N).filter fun i => A ≤ A276457 (i+1)
  have small : S.card ≤ A^2 := by
    have eq : A^2 = (range A ×ˢ range A).card := by simp [sq]
    rw [eq]
    apply card_le_card_of_injOn (fun i => (A276457 i,A276457 (i+1)))
    · intro i hi
      obtain ⟨_,hx,hy⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩
    · intro i _ j _ e
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      rcases lt_trichotomy i j with h|h|h
      · obtain ⟨t,_,h'⟩ := queryJump i j h ex; omega
      · exact h
      · obtain ⟨t,_,h'⟩ := queryJump j i h ex.symm; omega
  have sub : range N ⊆ S ∪ (T ∪ T.image Nat.succ) := by
    intro i hi
    by_cases u : A ≤ A276457 (i+1)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,u⟩))
    by_cases v : A ≤ A276457 i
    · apply mem_union_right
      apply mem_union_right
      cases i with
      | zero => have e : A276457 0 = 0 := by simp [A276457,terms]
                omega
      | succ j =>
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by
          have := mem_range.mp hi; omega),v⟩,rfl⟩
    exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega⟩)
  have hj := card_le_card sub
  rw [card_range] at hj
  have hg := card_union_le S (T ∪ T.image Nat.succ)
  have hv := card_union_le T (T.image Nat.succ)
  have hi' : (T.image Nat.succ).card ≤ T.card := card_image_le
  change N ≤ A^2 + 2*T.card
  omega

lemma upperLarge (N L k n : ℕ) (hkn : 0 < k*n) (hl : 0 < L) (hN : N*L < 10^L)
    (avoid : ∀ i, ¬ List.IsInfix (List.replicate k 0) (dig (A276457 i))) :
    ((range N).filter fun i => 10^(k*n) ≤ A276457 (i+1)).card * 10^(k*n) ≤
      10*L^3*(10^k-1)^n*N := by
  let S := (range N).filter fun i => 10^(k*n) ≤ A276457 (i+1)
  let f := fun i => (dig (A276457 (i+1))).length - (k*n+1)
  have lens (i : ℕ) (hi : i ∈ S) : k*n < (dig (A276457 (i+1))).length ∧
      (dig (A276457 (i+1))).length ≤ L := by
    obtain ⟨hu,hv⟩ := mem_filter.mp hi
    refine ⟨?_,digitHt hl (boundH hl hN _ (mem_range.mp hu)).2⟩
    have hx : A276457 (i+1) ≠ 0 := by
      have hh : 0 < 10^(k*n) := by positivity
      omega
    rw [dig,if_neg hx,List.length_reverse]
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0 < 10) h
    have hlt := Nat.lt_base_pow_length_digits (m:=A276457 (i+1)) (by decide : 1 < 10)
    omega
  have cover : Set.MapsTo f S (range L) := by
    intro i hi
    apply mem_range.mpr
    unfold f
    have := lens i hi
    omega
  change S.card * _ ≤ _
  rw [card_eq_sum_card_fiberwise cover,sum_mul]
  calc
    _ ≤ ∑ _ ∈ range L, (10^k-1)^n*10*(N*L*L) := by
      refine sum_le_sum ?_
      intro d _
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (countBand N L k n d hkn hl hN avoid)
      intro i hi
      obtain ⟨hu,hv⟩ := mem_filter.mp hi
      have := lens i hu
      unfold f at hv
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,by omega⟩
    _ = _ := by simp; ring

lemma sparsePower (k : ℕ) (_hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ 40*(8*(k*n))^3*(10^k-1)^n < 10^(k*n) := by
  let b := 10^k - 1
  have hb : b+1 = 10^k := Nat.sub_add_cancel (show 0 < 10^k by positivity)
  have ht : (b:ℝ) / (b+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity) ht).const_mul
    (40*(8*(k:ℝ))^3)
  rw [mul_zero] at hm
  obtain ⟨n,hp,hq⟩ := ((Filter.eventually_gt_atTop 0).and
    (hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  refine ⟨n,hp,?_⟩
  rw [show 10^(k*n) = (b+1)^n by rw [hb,pow_mul]]
  change 40*(8*(k*n))^3*b^n < (b+1)^n
  change 40*(8*(k:ℝ))^3*((n:ℝ)^3*((b:ℝ)/(b+1))^n) < 1 at hq
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at hq
  have hq' : 40*(8*((k:ℝ)*n))^3*(b:ℝ)^n < ((b:ℝ)+1)^n := by
    calc
      _ = 40*(8*(k:ℝ))^3*((n:ℝ)^3*(b:ℝ)^n) := by ring
      _ < _ := hq
  exact_mod_cast hq'


theorem zerosInSomeTerm (k : ℕ) (hk : 0 < k) :
    ∃ i, List.IsInfix (List.replicate k 0) (dig (A276457 i)) := by
  by_contra! avoid
  obtain ⟨n,hn,ht⟩ := sparsePower k hk
  let a := k*n
  let L := 8*a
  let A := 10^a
  let N := 10^(4*a)
  have ha : 0 < a := Nat.mul_pos hk hn
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 < N := by unfold N; positivity
  have hL : 0 < L := by unfold L; omega
  have pow2 (t : ℕ) : 2*t < 10^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; omega
  have hsize : N*L < 10^L := by
    have h : L < N := by
      unfold L N
      have := pow2 (4*a)
      omega
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h hN)
    unfold N L
    rw [← pow_add]
    congr 1
    omega
  have hsmall : 2*A^2 ≤ N := by
    unfold A N
    rw [← pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show a*2+1 ≤ 4*a by omega)
    rw [pow_succ] at h
    omega
  let C := ((range N).filter fun i => A ≤ A276457 (i+1)).card
  have hhi : C*A ≤ 10*L^3*(10^k-1)^n*N := upperLarge N L k n ha hL hsize avoid
  have hlow : N ≤ A^2 + 2*C := lowerLarge N A hA
  have hlt : 4*C < N := by
    apply (Nat.mul_lt_mul_right hA).mp
    calc
      _ = 4*(C*A) := by ring
      _ ≤ 4*(10*L^3*(10^k-1)^n*N) := Nat.mul_le_mul_left _ hhi
      _ = 40*(8*(k*n))^3*(10^k-1)^n*N := by unfold L a; ring
      _ < A*N := Nat.mul_lt_mul_of_pos_right ht hN
      _ = _ := mul_comm _ _
  omega

lemma positiveInfix (p l : List ℕ) (h : 0 < cnt p l) : List.IsInfix p l := by
  induction l with
  | nil => simp [cnt] at h
  | cons a t ih =>
    rw [cnt] at h
    rw [List.infix_cons_iff]
    split at h
    next he => exact Or.inl (List.isPrefixOf_iff_prefix.mp he)
    next => exact Or.inr (ih h)

lemma leading {x : ℕ} (hx : x ≠ 0) : ¬ List.IsPrefix [0] (dig x) := by
  rintro ⟨t,ht⟩
  rw [dig,if_neg hx] at ht
  have hrev := congrArg List.reverse ht
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_singleton] at hrev
  have len := Nat.length_digits 10 x (by decide) hx
  rw [← hrev, List.length_append, List.length_singleton] at len
  have low := Nat.pow_log_le_self 10 hx
  rw [← Nat.succ.inj len] at low
  have ux := Nat.ofDigits_digits 10 x
  rw [← hrev, Nat.ofDigits_append] at ux
  simp only [Nat.ofDigits_singleton,mul_zero,add_zero] at ux
  have bound := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=t.reverse) (by decide)
    (by
      intro d hd
      apply Nat.digits_lt_base (m:=x) (by decide)
      rw [← hrev]
      exact List.mem_append_left _ hd)
  omega


theorem zeroReturns (B : ℕ) : ∃ i ≥ B, A276457 i = 0 := by
  by_contra! tail
  let k := (((terms B).dropLast.flatMap dig)).length + 1
  let z := List.replicate k (0:ℕ)
  have base : ¬ List.IsInfix z (((terms B).dropLast.flatMap dig)) := by
    intro h
    have := h.length_le
    simp [z,k] at this
  have all (i : ℕ) (hi : B ≤ i) : ¬ List.IsInfix z (((terms i).dropLast.flatMap dig)) := by
    induction i,hi using Nat.le_induction with
    | base => exact base
    | succ i hi ih =>
      intro h
      rw [hnext, List.infix_append_iff] at h
      rcases h with h|h|⟨u,v,e,hu,hv⟩
      · exact ih h
      · have hc := Nat.pos_of_ne_zero (tail (i+1) (by omega))
        rw [step] at hc
        exact ih (h.trans (positiveInfix _ _ hc))
      · cases v with
        | nil =>
          rw [List.append_nil] at e
          rw [← e] at hu
          exact ih hu.isInfix
        | cons a r =>
          have hm : a ∈ z := by rw [e]; simp
          have ha : a = 0 := (List.mem_replicate.mp hm).2
          subst a
          exact leading (tail i hi) ((show List.IsPrefix [0] (0::r) from ⟨r,rfl⟩).trans hv)
  obtain ⟨i,h⟩ := zerosInSomeTerm k (by unfold k; omega)
  have h1 : List.IsInfix z (((terms (i+1)).dropLast.flatMap dig)) := by
    rw [hnext,List.infix_append_iff]
    exact Or.inr (Or.inl h)
  rcases le_total B (i+1) with hle|hle
  · exact all _ hle h1
  · obtain ⟨t,ht⟩ := prefixN hle
    apply base
    rw [ht,List.infix_append_iff]
    exact Or.inl h1


lemma cutUpper (p l r : List ℕ) (hp : p ≠ [])
    (h : ∀ u : List ℕ, List.IsSuffix u l → u.length < p.length → cnt p (u ++ r) ≤ 1) :
    cnt p (l ++ r) ≤ cnt p l + 1 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    change ∀ t : List ℕ, t.length < l.length →
      (∀ u : List ℕ, List.IsSuffix u t → u.length < p.length → cnt p (u ++ r) ≤ 1) →
        cnt p (t ++ r) ≤ cnt p t + 1 at ih
    by_cases sm : l.length < p.length
    · exact (h l ⟨[],by simp⟩ sm).trans (by omega)
    cases l with
    | nil => exact False.elim (sm (List.length_pos_iff.mpr hp))
    | cons a t =>
      have e : p.isPrefixOf (a::t) = true ↔ p.isPrefixOf (a::(t++r)) = true := by
        rw [List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix, ← List.cons_append,
          List.prefix_iff_eq_take, List.prefix_iff_eq_take,
          List.take_append_of_le_length (not_lt.mp sm)]
      simp only [List.length_cons] at sm
      rw [List.cons_append,cnt,cnt]
      by_cases he : p.isPrefixOf (a::t) = true
      · rw [if_pos he,if_pos (e.mp he),List.drop_append_of_le_length (by omega)]
        have u := ih (t.drop (p.length-1)) (by simp only [List.length_drop,List.length_cons]; omega)
          (fun s hs => h s (hs.trans ((List.drop_suffix _ t).trans ⟨[a],rfl⟩)))
        omega
      · rw [if_neg he,if_neg (mt e.mpr he)]
        exact ih t (by simp) (fun s hs => h s (hs.trans ⟨[a],rfl⟩))

lemma repeatRise (localBound : H2) (returns : H1) (m : ℕ)
    (hm : ∀ B : ℕ, ∃ i ≥ B, A276457 i = m) :
    ∀ B : ℕ, ∃ i ≥ B, A276457 i = m+1 := by
  obtain ⟨K,hK⟩ := localBound
  intro B
  let M := ((Finset.range B).image A276457).sup id
  obtain ⟨i,j,hij,hq,hfirst,he,hr,hs⟩ := returns m hm (K+M)
  have hB : B ≤ i := by
    by_contra! hi
    have hle : A276457 i ≤ M := Finset.le_sup (f:=id)
      (Finset.mem_image_of_mem A276457 (Finset.mem_range.mpr hi))
    omega
  refine ⟨j+1,by omega,?_⟩
  obtain ⟨t,ht⟩ := earlier i j hij
  have hu := cutUpper (dig (A276457 i)) ((terms i).dropLast.flatMap dig)
    (dig (A276457 i) ++ t.flatMap dig) (nonemptyDig _) (hK i j hij (by omega) he hr hs t ht)
  have hlo := jump (dig (A276457 i)) ((terms i).dropLast.flatMap dig)
    (t.flatMap dig) (nonemptyDig _)
  rw [lastTerm i] at ht
  rw [step i] at hfirst
  rw [step j,← he,ht]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276463.main := by
  intro returns localBound m
  have hm : ∀ B : ℕ, ∃ i ≥ B, A276457 i = m := by
    induction m with
    | zero => exact zeroReturns
    | succ m ih => exact repeatRise localBound returns m ih
  obtain ⟨i,_,hi⟩ := hm 0
  exact ⟨i,hi⟩

end OMA.R_oeis_a276463_R3
