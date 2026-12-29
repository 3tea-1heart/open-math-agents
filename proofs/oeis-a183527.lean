import OMAStatements.S_oeis_a183527
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- The differences repeat every 73 indices, translating terms by 1658.
-- Bitsets check the finite prefix. The last gap of a representation
-- then determines whether we can directly undo that translation.

namespace OMA.FourUlam
open OMA.S_oeis_a183527

def firstTerms : List ℕ := [0, 1, 2, 3, 4, 10, 16, 17, 18, 19, 22, 64, 65, 66, 68, 69, 128, 132, 188, 190, 191, 194, 252, 253, 255, 313, 314, 318, 374, 376, 377, 436, 441, 496, 497, 499, 500, 502, 560, 561, 563, 621, 622, 626, 682, 684, 685, 687, 745, 746, 805, 811]
def baseTerms : List ℕ := [865, 866, 867, 869, 870, 871, 930, 932, 990, 991, 995, 1051, 1053, 1054, 1056, 1114, 1115, 1174, 1180, 1234, 1235, 1236, 1238, 1239, 1240, 1299, 1301, 1359, 1360, 1419, 1486, 1540, 1541, 1542, 1544, 1545, 1546, 1605, 1607, 1665, 1666, 1670, 1726, 1728, 1729, 1731, 1789, 1790, 1849, 1855, 1909, 1910, 1911, 1913, 1914, 1915, 1974, 1976, 2034, 2035, 2094, 2161, 2217, 2219, 2220, 2223, 2281, 2282, 2284, 2342, 2343, 2402, 2469]

abbrev base (i : ℕ) := baseTerms[i]?.getD 0

def seq (n : ℕ) : ℕ :=
  if n < 52 then firstTerms[n]?.getD 0
  else base ((n-52)%73)+1658*((n-52)/73)

def valid (x : ℕ) : Prop := x ∈ Set.range (fun j => seq (j+1))

lemma seq_shift (n : ℕ) (hn : 52 ≤ n) : seq (n+73)=seq n+1658 := by
  unfold seq
  rw [if_neg (by omega),if_neg (by omega),
    show (n+73-52)%73=(n-52)%73 by omega,
    show (n+73-52)/73=(n-52)/73+1 by omega]
  omega

set_option maxRecDepth 14000 in
lemma rise : ∀ n : Fin 125, seq n < seq (n+1) := by decide +kernel

lemma seq_mono : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 125
    · exact rise ⟨n,hn⟩
    have h := ih (n-73) (by omega)
    obtain ⟨k,e,hk⟩ : ∃ k, n = k+73 ∧ 52 ≤ k := ⟨n-73,by omega,by omega⟩
    subst n
    rw [Nat.add_sub_cancel] at h
    rw [seq_shift k hk,show k+73+1=k+1+73 by omega,seq_shift _ (by omega)]
    omega

lemma valid_shift (x : ℕ) (hx : 865 ≤ x) : valid x ↔ valid (x+1658) := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi : 52 ≤ i+1 := seq_mono.le_iff_le.mp (by exact hx)
    exact ⟨i+73,seq_shift (i+1) hi⟩
  · rintro ⟨i,hi⟩
    have h : 125 ≤ i+1 := seq_mono.le_iff_le.mp (by
      change seq (i+1) = _ at hi
      rw [hi,show seq 125=2523 by decide];omega)
    refine ⟨i-73,?_⟩
    change seq (i+1) = _ at hi
    rw [show i+1=i-73+1+73 by omega,seq_shift _ (by omega)] at hi
    exact Nat.add_right_cancel hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma seq_finite_recur : ∀ n : Fin 126,
    (seq n : ℤ)-back seq n 1-back seq n 73+back seq n 74=(numerator[n.val]?).getD 0 := by decide +kernel

lemma seq_recur (n : ℕ) :
    (seq n : ℤ)-back seq n 1-back seq n 73+back seq n 74=(numerator[n]?).getD 0 := by
  by_cases h : n < 126
  · exact seq_finite_recur ⟨n,h⟩
  · have ns : n=n-73+73 := by omega
    have nt : n-1=n-74+73 := by omega
    have ex := seq_shift (n-73) (by omega)
    have ey := seq_shift (n-74) (by omega)
    rw [←ns] at ex
    rw [←nt] at ey
    rw [show numerator[n]?=none from List.getElem?_eq_none (by have : numerator.length=125 := rfl; omega)]
    simp only [back,if_pos (show 1 ≤ n by omega),if_pos (show (73:ℕ) ≤ n by omega),
      if_pos (show (74:ℕ) ≤ n by omega),Option.getD_none,ex,ey,Nat.cast_add]
    omega

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Fits (m : ℕ) (p : Four) : Prop :=
  p.a < p.b ∧ p.b < p.c ∧ p.c < p.d ∧ valid p.a ∧ valid p.b ∧ valid p.c ∧ valid p.d ∧
  p.a+p.b+p.c+p.d=m

def up (p : Four) : Four := {p with d := p.d+1658}
lemma up_inj : Function.Injective up := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ hp
  simp only [up,Four.mk.injEq,Nat.add_right_cancel_iff] at hp
  simp only [Four.mk.injEq]; exact hp

lemma up_fits {p : Four} {m : ℕ} (hm : 20000 ≤ m) (hp : Fits m p) : Fits (m+1658) (up p) := by
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  have hcut : 865 ≤ p.d := by omega
  exact ⟨h1,h2,by simp [up]; omega,ha,hb,hc,(valid_shift _ hcut).mp hd,by simp [up]; omega⟩


lemma reduce {x : ℕ} (hx : valid x) (h : 2523 ≤ x) : valid (x-1658) :=
  (valid_shift _ (by omega : 865 ≤ x-1658)).mpr (by rwa [Nat.sub_add_cancel (by omega)])

-- When the final gap is at most two periods, the sum forces one of
-- the first three terms to have room to drop by a whole period.
set_option maxRecDepth 15000 in
lemma lower {p : Four} {n : ℕ} (hn : 25000 ≤ n) (hp : Fits n p)
    (gap : p.d ≤ p.c+3316) :
    ∃ q, Fits (n-1658) q ∧ q.d=p.d ∧ p.c ≤ q.c+1658 := by
  obtain ⟨ab,bc,cd,a,b,c,d,e⟩ := hp
  by_cases x : 2523 ≤ p.a
  · refine ⟨⟨p.a-1658,p.b,p.c,p.d⟩,?_,rfl,Nat.le_add_right _ _⟩
    simp only [Fits]
    exact ⟨by omega,bc,cd,reduce a x,b,c,d,by omega⟩
  by_cases y : 2523 ≤ p.b ∧ p.a+1658 < p.b
  · refine ⟨⟨p.a,p.b-1658,p.c,p.d⟩,?_,rfl,Nat.le_add_right _ _⟩
    simp only [Fits]
    exact ⟨by omega,by omega,cd,a,reduce b y.1,c,d,by omega⟩
  refine ⟨⟨p.a,p.b,p.c-1658,p.d⟩,?_,rfl,by dsimp;omega⟩
  simp only [Fits]
  exact ⟨ab,by omega,by omega,a,b,reduce c (by omega),d,by omega⟩

-- Either a representation comes from raising its largest term, or
-- lowering twice gives two different representations of the smaller sum.
lemma descend {p : Four} {m : ℕ} (hm : 25000 ≤ m) (hp : Fits (m+1658) p) :
    ∃ q, Fits m q ∧ (up q=p ∨ ∃ r, Fits m r ∧ q≠r) := by
  by_cases gap : p.c+1658 < p.d
  · obtain ⟨ab,bc,cd,a,b,c,d,e⟩ := hp
    refine ⟨⟨p.a,p.b,p.c,p.d-1658⟩,
      ?_,Or.inl ?_⟩
    · simp only [Fits]
      exact ⟨ab,bc,by omega,a,b,c,reduce d (by omega),by omega⟩
    simp [up,Nat.sub_add_cancel (show 1658 ≤ p.d by omega)]
  obtain ⟨q,hq,dq,cq⟩ := lower (by omega) hp (by omega)
  rw [Nat.add_sub_cancel] at hq
  obtain ⟨r,hr,dr,_⟩ := lower hm hq (by omega)
  refine ⟨q,hq,Or.inr ⟨up r,?_,?_⟩⟩
  · simpa only [Nat.sub_add_cancel (show 1658 ≤ m by omega)] using up_fits (by omega) hr
  · intro e
    have : q.d = r.d+1658 := congrArg Four.d e
    omega

lemma unique_period (m : ℕ) (hm : 25000 ≤ m) :
    (∃! p, Fits (m+1658) p) ↔ ∃! p, Fits m p := by
  have f : ∀ p, Fits m p → Fits (m+1658) (up p) := fun _ => up_fits (by omega)
  constructor
  · rintro ⟨p,hp,hu⟩
    obtain ⟨q,hq,_⟩ := descend hm hp
    exact ⟨q,hq,fun r hr => up_inj ((hu _ (f r hr)).trans (hu _ (f q hq)).symm)⟩
  · rintro ⟨p,hp,hu⟩
    refine ⟨up p,f p hp,fun q hq => ?_⟩
    obtain ⟨r,hr,e|⟨s,hs,ne⟩⟩ := descend hm hq
    · rw [← e,hu r hr]
    · exact (ne ((hu _ hr).trans (hu _ hs).symm)).elim

structure Counts where
  seen : ℕ
  duplicate : ℕ
  deriving DecidableEq

def onceZero : Counts := ⟨1,0⟩
def noneSeen : Counts := ⟨0,0⟩

def addCount (x : ℕ) (p q : Counts) : Counts :=
  let shifted := q.seen <<< x
  ⟨p.seen ||| shifted, p.duplicate ||| (q.duplicate <<< x) ||| (p.seen &&& shifted)⟩

structure Table where
  first : Counts
  second : Counts
  third : Counts
  fourth : Counts
  deriving DecidableEq

def addValue (x : ℕ) (t : Table) : Table :=
  ⟨addCount x t.first onceZero,addCount x t.second t.first,
    addCount x t.third t.second,addCount x t.fourth t.third⟩

def tally : ℕ → Table
  | 0 => ⟨noneSeen,noneSeen,noneSeen,noneSeen⟩
  | n+1 => addValue (seq (n+1)) (tally n)

def listed : ℕ → ℕ
  | 0 => 0
  | n+1 => listed n ||| 2^seq (n+1)

lemma final_bound : 26658 < seq 1250 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
lemma equal_bits :
    (((tally 1250).fourth.seen ^^^ (tally 1250).fourth.duplicate) >>> 5) % 2^26653 =
      (listed 1250 >>> 5) % 2^26653 := by decide +kernel

def selected (N : ℕ) : Finset ℕ := (Finset.range N).image (fun i => seq (i+1))

lemma selected_succ (N : ℕ) : selected (N+1)=insert (seq (N+1)) (selected N) := by
  rw [selected,Finset.range_add_one,Finset.image_insert]; rfl

lemma selected_fresh (N : ℕ) : seq (N+1) ∉ selected N := by
  simp only [selected,Finset.mem_image,Finset.mem_range]
  rintro ⟨i,hi,h⟩
  exact (Nat.ne_of_lt (seq_mono (by omega : i+1 < N+1))) h

def Pick (S : Finset ℕ) (k m : ℕ) (t : Finset ℕ) : Prop :=
  t ⊆ S ∧ t.card=k ∧ t.sum id=m

def Twice {α : Type*} (P : α → Prop) : Prop := ∃ x y, P x ∧ P y ∧ x≠y

lemma twice_or {α : Type*} {P Q : α → Prop} (hd : ∀ x, P x → Q x → False) :
    Twice (fun x => P x ∨ Q x) ↔ Twice P ∨ Twice Q ∨ ((∃ x, P x) ∧ ∃ y, Q y) := by
  constructor
  · rintro ⟨x,y,hx,hy,hn⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl ⟨x,y,hx,hy,hn⟩
    · exact Or.inr (Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨y,hy⟩,⟨x,hx⟩⟩)
    · exact Or.inr (Or.inl ⟨x,y,hx,hy,hn⟩)
  · rintro (⟨x,y,hx,hy,hn⟩ | ⟨x,y,hx,hy,hn⟩ | ⟨⟨x,hx⟩,⟨y,hy⟩⟩)
    · exact ⟨x,y,Or.inl hx,Or.inl hy,hn⟩
    · exact ⟨x,y,Or.inr hx,Or.inr hy,hn⟩
    · exact ⟨x,y,Or.inl hx,Or.inr hy,by rintro rfl; exact hd _ hx hy⟩

lemma pick_insert {S t : Finset ℕ} {x k m : ℕ} (hx : x ∉ S) :
    Pick (insert x S) (k+1) m t ↔
      Pick S (k+1) m t ∨ (x ≤ m ∧ ∃ u, Pick S k (m-x) u ∧ insert x u=t) := by
  constructor
  · rintro ⟨hsub,hk,hs⟩
    by_cases ht : x∈t
    · have h₁ : t.erase x ⊆ S := by
        intro y hy
        have hys := hsub (Finset.mem_of_mem_erase hy)
        exact (Finset.mem_insert.mp hys).resolve_left (Finset.ne_of_mem_erase hy)
      have h₂ : (t.erase x).card=k := by rw [Finset.card_erase_of_mem ht,hk]; omega
      have h₃ : (t.erase x).sum id + x = m := by
        have he : (t.erase x).sum id + id x = t.sum id := Finset.sum_erase_add t id ht
        exact he.trans hs
      exact Or.inr ⟨by omega,t.erase x,⟨h₁,h₂,by omega⟩,Finset.insert_erase ht⟩
    · apply Or.inl
      refine ⟨?_,hk,hs⟩
      intro y hy
      exact (Finset.mem_insert.mp (hsub hy)).resolve_left (by rintro rfl; exact ht hy)
  · rintro (⟨h,ha,hb⟩ | ⟨hm,u,⟨hu,hk,hs⟩,rfl⟩)
    · exact ⟨h.trans (Finset.subset_insert _ _),ha,hb⟩
    · have hxu : x∉u := fun hh => hx (hu hh)
      refine ⟨Finset.insert_subset_insert _ hu,by rw [Finset.card_insert_of_notMem hxu,hk],?_⟩
      rw [Finset.sum_insert hxu,hs]
      simp only [id_eq]
      omega

lemma add_pick (S : Finset ℕ) (x k m : ℕ) (hx : x∉S) :
    (∃ t, Pick (insert x S) (k+1) m t) ↔
      (∃ t, Pick S (k+1) m t) ∨ (x ≤ m ∧ ∃ t, Pick S k (m-x) t) := by
  simp only [pick_insert hx,exists_or]
  constructor
  · rintro (h | ⟨t,hm,u,h,_⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hm,u,h⟩
  · rintro (h | ⟨hm,u,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨insert x u,hm,u,h,rfl⟩

lemma add_twice (S : Finset ℕ) (x k m : ℕ) (hx : x∉S) :
    Twice (Pick (insert x S) (k+1) m) ↔
      Twice (Pick S (k+1) m) ∨ (x ≤ m ∧ Twice (Pick S k (m-x))) ∨
        ((∃ t, Pick S (k+1) m t) ∧ x ≤ m ∧ ∃ t, Pick S k (m-x) t) := by
  let Q := fun t => x ≤ m ∧ ∃ u, Pick S k (m-x) u ∧ insert x u=t
  have ee : Pick (insert x S) (k+1) m = fun t => Pick S (k+1) m t ∨ Q t :=
    funext fun t => propext (pick_insert hx)
  have hd : ∀ t, Pick S (k+1) m t → Q t → False := by
    rintro t h ⟨_,u,_,rfl⟩
    exact hx (h.1 (by simp))
  have eq1 : (∃ t, Q t) ↔ x ≤ m ∧ ∃ t, Pick S k (m-x) t := by
    constructor
    · rintro ⟨t,hm,u,hu,_⟩; exact ⟨hm,u,hu⟩
    · rintro ⟨hm,u,hu⟩; exact ⟨insert x u,hm,u,hu,rfl⟩
  have eq2 : Twice Q ↔ x ≤ m ∧ Twice (Pick S k (m-x)) := by
    constructor
    · rintro ⟨a,b,⟨ha,u,hu,rfl⟩,⟨_,v,hv,rfl⟩,hn⟩
      exact ⟨ha,u,v,hu,hv,by rintro rfl; exact hn rfl⟩
    · rintro ⟨hm,u,v,hu,hv,hn⟩
      refine ⟨insert x u,insert x v,⟨hm,u,hu,rfl⟩,⟨hm,v,hv,rfl⟩,?_⟩
      intro e
      have ee := congrArg (fun t : Finset ℕ => t.erase x) e
      simp only [Finset.erase_insert (fun hx' => hx (hu.1 hx')),
        Finset.erase_insert (fun hx' => hx (hv.1 hx'))] at ee
      exact hn ee
  rw [ee,twice_or hd,eq1,eq2]

def Correct (C : Counts) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ m : ℕ, (C.seen.testBit m=true ↔ ∃ t, Pick S k m t) ∧
    (C.duplicate.testBit m=true ↔ Twice (Pick S k m))

lemma correct_zero (S : Finset ℕ) : Correct onceZero S 0 := by
  intro m
  have h (t : Finset ℕ) : Pick S 0 m t ↔ t=∅ ∧ m=0 := by
    simp only [Pick,Finset.card_eq_zero]
    constructor
    · rintro ⟨_,rfl,hm⟩; simpa using hm.symm
    · rintro ⟨rfl,rfl⟩; simp
  simp [onceZero,Nat.testBit_one_eq_true_iff_self_eq_zero,h,Twice]

lemma correct_none (k : ℕ) (hk : k≠0) : Correct noneSeen ∅ k := by
  intro m
  have h (t : Finset ℕ) : ¬ Pick ∅ k m t := by
    rintro ⟨hs,hk',_⟩
    have he : t=∅ := Finset.subset_empty.mp hs
    rw [he,Finset.card_empty] at hk'
    exact hk hk'.symm
  simp [noneSeen,h,Twice]

lemma correct_add {p q : Counts} {S : Finset ℕ} {x k : ℕ} (hx : x∉S)
    (hp : Correct p S (k+1)) (hq : Correct q S k) : Correct (addCount x p q) (insert x S) (k+1) := by
  intro m
  simp only [addCount,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,(hp m).1,(hp m).2,(hq (m-x)).1,(hq (m-x)).2,
    add_pick _ _ _ _ hx,add_twice _ _ _ _ hx]
  tauto

def countOf (t : Table) : ℕ → Counts
  | 0 => onceZero
  | 1 => t.first
  | 2 => t.second
  | 3 => t.third
  | 4 => t.fourth
  | _ => noneSeen

lemma tally_correct (N k : ℕ) (hk : k ≤ 4) : Correct (countOf (tally N) k) (selected N) k := by
  induction N generalizing k with
  | zero =>
    interval_cases k
    · exact correct_zero _
    all_goals exact correct_none _ (by decide)
  | succ N ih =>
    rw [selected_succ]
    interval_cases k
    · exact correct_zero _
    · exact correct_add (selected_fresh N) (ih 1 (by decide)) (ih 0 (by decide))
    · exact correct_add (selected_fresh N) (ih 2 (by decide)) (ih 1 (by decide))
    · exact correct_add (selected_fresh N) (ih 3 (by decide)) (ih 2 (by decide))
    · exact correct_add (selected_fresh N) (ih 4 (by decide)) (ih 3 (by decide))

lemma listed_bit (N m : ℕ) : (listed N).testBit m=true ↔ m∈selected N := by
  induction N with
  | zero => simp [listed,selected]
  | succ N ih =>
    rw [listed,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq,
      selected_succ,Finset.mem_insert]
    tauto

lemma unique_iff {α : Type*} {P : α→Prop} :
    (∃! x, P x) ↔ (∃ x, P x) ∧ ¬ Twice P := by
  constructor
  · rintro ⟨x,hx,hU⟩
    exact ⟨⟨x,hx⟩,by rintro ⟨p,q,hp,hq,hn⟩; exact hn ((hU p hp).trans (hU q hq).symm)⟩
  · rintro ⟨⟨x,hx⟩,hn⟩
    exact ⟨x,hx,fun y hy => by by_contra h; exact hn ⟨y,x,hy,hx,h⟩⟩

lemma bit_bridge (m : ℕ) (hm : 5 ≤ m) (hh : m < 26658) :
    m ∈ selected 1250 ↔ ∃! u, Pick (selected 1250) 4 m u := by
  have eh := congrArg (fun n : ℕ => n.testBit (m-5)) equal_bits
  simp only [Nat.testBit_mod_two_pow,show m-5 < 26653 by omega,decide_true,Bool.true_and,
    Nat.testBit_shiftRight,Nat.add_sub_of_le hm,Nat.testBit_xor] at eh
  rw [←listed_bit,←eh,unique_iff]
  have hp := tally_correct 1250 4 (by decide) m
  change ((tally 1250).fourth.seen.testBit m = true ↔ ∃ u, Pick (selected 1250) 4 m u) ∧
    ((tally 1250).fourth.duplicate.testBit m=true ↔ Twice (Pick (selected 1250) 4 m)) at hp
  have hm' : Twice (Pick (selected 1250) 4 m) → ∃ u, Pick (selected 1250) 4 m u := by
    rintro ⟨a,b,ha,_,_⟩; exact ⟨a,ha⟩
  cases h1 : (tally 1250).fourth.seen.testBit m <;> cases h2 : (tally 1250).fourth.duplicate.testBit m <;>
    simp_all

def Four.list (p : Four) : List ℕ := [p.a,p.b,p.c,p.d]
def Four.points (p : Four) : Finset ℕ := p.list.toFinset

lemma list_order {m : ℕ} {p : Four} (hp : Fits m p) : p.list.Pairwise (· < ·) := by
  obtain ⟨h1,h2,h3,_,_,_,_,_⟩ := hp
  simp [Four.list,List.pairwise_cons]
  omega

def Rep (m : ℕ) (t : Finset ℕ) : Prop :=
  t.card=4 ∧ (∀ x∈t, valid x) ∧ t.sum id=m

lemma points_fits {m : ℕ} {p : Four} (hp : Fits m p) : Rep m p.points := by
  have hn : p.list.Nodup := (list_order hp).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  refine ⟨List.toFinset_card_of_nodup hn,?_,?_⟩
  · intro x hx
    simp [Four.points,Four.list] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · unfold Four.points
    rw [List.sum_toFinset _ hn]
    simp [Four.list]
    omega

lemma points_inj {m : ℕ} {p q : Four} (hp : Fits m p) (hq : Fits m q)
    (h : p.points=q.points) : p=q := by
  have hl := list_order hp
  have hh := list_order hq
  have hnp : p.list.Nodup := hl.imp Nat.ne_of_lt
  have hnq : q.list.Nodup := hh.imp Nat.ne_of_lt
  have ph : p.list.Perm q.list := by
    apply (List.perm_ext_iff_of_nodup hnp hnq).mpr
    intro x
    simpa only [Four.points,List.mem_toFinset] using (show x∈p.points ↔ x∈q.points by rw [h])
  have he := List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => by omega) hl hh ph
  cases p; cases q
  simpa [Four.list,Four.mk.injEq] using he

lemma rep_surj {m : ℕ} {t : Finset ℕ} (ht : Rep m t) : ∃ p, Fits m p ∧ p.points=t := by
  let l := t.sort (·≤·)
  have hlen : l.length=4 := (Finset.length_sort _).trans ht.1
  have hlin : l.Nodup := Finset.sort_nodup _ _
  have horder : l.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have hm (x : ℕ) : x∈l ↔ x∈t := by simp [l]
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, l=[a,b,c,d] := by
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,xs⟩⟩⟩⟩ := l
    all_goals simp_all
  let p : Four := ⟨a,b,c,d⟩
  have e : p.list=l := he.symm
  have hpts : p.points=t := by ext x; simp [Four.points,e,hm]
  have hsum := ht.2.2
  rw [←hpts,Four.points,List.sum_toFinset _ (e ▸ hlin)] at hsum
  have hdis : a≠b ∧ b≠c ∧ c≠d := by
    simp [he,List.nodup_cons] at hlin
    tauto
  have hnat : a ≤ b ∧ b ≤ c ∧ c ≤ d := by
    simp [he,List.pairwise_cons] at horder
    tauto
  refine ⟨p,?_,hpts⟩
  change a < b ∧ b < c ∧ c < d ∧ valid a ∧ valid b ∧ valid c ∧ valid d ∧ a+b+c+d=m
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
  all_goals try apply ht.2.1; rw [←hpts]; simp [Four.points,Four.list,p]
  simp [Four.list,p] at hsum
  omega

lemma unique_bridge (m : ℕ) : (∃! p, Fits m p) ↔ uniqueSum (Set.range (fun j => seq (j+1))) m := by
  change (∃! p, Fits m p) ↔ ∃! t, Rep m t
  constructor
  · rintro ⟨p,hp,hu⟩
    refine ⟨p.points,points_fits hp,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := rep_surj ht
    rw [hu q hq]
  · rintro ⟨t,ht,hu⟩
    obtain ⟨p,hp,hpt⟩ := rep_surj ht
    exact ⟨p,hp,fun q hq => points_inj hq hp ((hu _ (points_fits hq)).trans hpt.symm)⟩

lemma selected_valid (x : ℕ) (hx : x < 26658) : x∈selected 1250 ↔ valid x := by
  simp only [selected,Finset.mem_image,Finset.mem_range,valid,Set.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    have hi : i < 1250 := by
      by_contra hi
      have le := seq_mono.monotone (show 1250 ≤ i+1 by omega)
      have hB := final_bound
      omega
    exact ⟨i,hi,rfl⟩

lemma pick_rep (m : ℕ) (hm : m < 26658) (t : Finset ℕ) : Pick (selected 1250) 4 m t ↔ Rep m t := by
  unfold Pick Rep
  constructor
  · rintro ⟨hs,hc,ht⟩
    refine ⟨hc,fun x hx => (selected_valid x ?_).mp (hs hx),ht⟩
    have hh : x ≤ t.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
    omega
  · rintro ⟨hc,hs,ht⟩
    refine ⟨fun x hx => (selected_valid x ?_).mpr (hs x hx),hc,ht⟩
    have hh : x ≤ t.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
    omega

lemma finite_valid (m : ℕ) (hh : 5 ≤ m) (hm : m < 26658) : valid m ↔ ∃! p, Fits m p := by
  rw [unique_bridge,←selected_valid m hm,bit_bridge m hh hm]
  change (∃! t, Pick (selected 1250) 4 m t) ↔ ∃! t, Rep m t
  have e : Pick (selected 1250) 4 m = Rep m := funext (fun t => propext (pick_rep m hm t))
  rw [e]

lemma all_valid (m : ℕ) (hm : 4 < m) : valid m ↔ ∃! p, Fits m p := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m < 26658
    · exact finite_valid m (by omega) he
    · let j := m-1658
      have hj : 25000 ≤ j := by omega
      have e : j+1658=m := by dsimp [j]; omega
      have ht := (valid_shift j (by omega)).symm.trans ((ih j (by omega) (by omega)).trans
        (unique_period j hj).symm)
      simpa only [e] using ht

lemma initial : ∀ j : Fin 5, seq j=j := by decide +kernel

end OMA.FourUlam

open OMA.FourUlam in
theorem OMA.solution : type_of% @OMA.S_oeis_a183527.main := by
  refine ⟨seq,by decide,seq_mono,fun j hj => initial ⟨j,by omega⟩,?_,seq_recur⟩
  intro m hm
  exact (all_valid m hm).trans (unique_bridge m)
