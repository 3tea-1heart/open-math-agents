import OMAStatements.S_oeis_a228410
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold

/-! A least-unused walk visits every decimal parity class. Representatives
with two ones permit a nonzero leading digit in each palindrome. -/
namespace GreedyPaths
noncomputable section
open Finset

def Legal (b : ℕ) (C : ℕ → ℕ → Prop) (a : ℕ → ℕ) : Prop :=
  a 0 = b ∧ ∀ n, IsLeast {m : ℕ | b ≤ m ∧ (∀ i ≤ n, a i ≠ m) ∧ C (a n) m} (a (n+1))

def walk (b : ℕ) (C : ℕ → ℕ → Prop) : ℕ → ℕ
  | 0 => b
  | n+1 => sInf {m : ℕ | b ≤ m ∧ (∀ i, i ≤ n → walk b C i ≠ m) ∧ C (walk b C n) m}
termination_by n => n
decreasing_by all_goals omega

lemma existence {b : ℕ} {C : ℕ → ℕ → Prop} (many : ∀ x B, ∃ y, B < y ∧ C x y) :
    ∃ a, Legal b C a := by
  refine ⟨walk b C,by rw [walk],fun n => ?_⟩
  rw [walk.eq_2 b C n]
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  obtain ⟨y,hy,hc⟩ := many (walk b C n) (max b ((range (n+1)).sup (walk b C)))
  refine ⟨y,by omega,fun i hi => ?_,hc⟩
  have := le_sup (f:=walk b C) (mem_range.mpr (show i<n+1 by omega))
  omega

lemma injective {b C a} (h : Legal b C a) : Function.Injective a := by
  have diff {i j : ℕ} (lt : i<j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (h.2 k).1.2.1 i (by omega)
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => diff h e.symm) (le_of_not_gt fun h => diff h e)

/-- Infinitely many chances to use y force it into a least-unused injective walk. -/
lemma forced {b C a} (h : Legal b C a) {y : ℕ} (hy : b ≤ y)
    (chances : ∀ N, ∃ i, N ≤ i ∧ C (a i) y) : y ∈ Set.range a := by
  classical
  by_contra missing
  let small := (Set.Iic y).preimage a
  have fin : small.Finite := (Set.finite_Iic y).preimage (injective h).injOn
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨i,hi,hc⟩ := chances B
  have leq : a (i+1) ≤ y := (h.2 i).2 ⟨hy,fun j _ eqn => missing ⟨j,eqn⟩,hc⟩
  have := hB (show i+1 ∈ small from leq)
  omega
end
end GreedyPaths

namespace ParityWords
open List
def bag (f : ℕ → ℕ) := (List.range 10).flatMap (fun d => List.replicate (f d) d)

lemma count_bag (f : ℕ → ℕ) (d : ℕ) : (bag f).count d = if d < 10 then f d else 0 := by
  have aux (l : List ℕ) (hl : l.Nodup) :
      (l.flatMap (fun v => List.replicate (f v) v)).count d = if d ∈ l then f d else 0 := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have ⟨hn,ht⟩ := List.nodup_cons.mp hl
      by_cases e : d=v
      · subst d; simp [ih ht,hn]
      · simp [ih ht,e,Ne.symm e,List.count_replicate]
  simpa [bag] using aux (List.range 10) List.nodup_range

lemma small_bag (f : ℕ → ℕ) (d : ℕ) (hd : d ∈ bag f) : d < 10 := by
  obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hd
  rw [(List.mem_replicate.mp he).2]
  exact List.mem_range.mp hv

abbrev Mask := Finset (Fin 10)
def mask (l : List ℕ) : Mask := Finset.univ.filter (fun d => l.count d.val % 2 = 1)
def Rich (l : List ℕ) : Prop := 2 ≤ l.count 1
def Near (s t : Mask) : Prop := ∃ j : Fin 10, ∀ i ≠ j, (i ∈ s ↔ i ∈ t)

lemma near_same (s : Mask) : Near s s := ⟨0,by simp⟩
lemma near_insert (s : Mask) (v : Fin 10) : Near s (insert v s) := ⟨v,fun i h => by simp [h]⟩
lemma near_symm {s t : Mask} (h : Near s t) : Near t s :=
  ⟨h.choose,fun i ne => (h.choose_spec i ne).symm⟩

lemma palindrome {l u : List ℕ} (small : ∀ d ∈ l++u, d < 10)
    (near : Near (mask l) (mask u)) (rich : Rich l ∨ Rich u) :
    ∃ w : List ℕ, w.Perm (l++u) ∧ w.reverse = w ∧ ∃ d : ℕ, w.head? = some d ∧ 0<d := by
  classical
  obtain ⟨j,hj⟩ := near
  let c (d : ℕ) := (l++u).count d
  let h := bag (fun d => (c d - (if d=1 then 2 else 0))/2)
  let mid := if c j.val % 2 = 1 then [j.val] else []
  have midrev : mid.reverse = mid := by dsimp [mid]; split <;> simp
  let w := [1] ++ h ++ mid ++ h.reverse ++ [1]
  refine ⟨w,List.perm_iff_count.mpr ?_,by simp [w,midrev,List.append_assoc],1,by simp [w],by decide⟩
  intro d
  have pair : 2 ≤ c 1 := by
    dsimp [c]; rw [List.count_append]; rcases rich with hr|hr <;> unfold Rich at hr <;> omega
  have even (hd : d < 10) (dif : d ≠ j.val) : c d % 2 = 0 := by
    have eqn := hj ⟨d,hd⟩ (by intro he; exact dif (congrArg Fin.val he))
    simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and] at eqn
    dsimp [c]; rw [List.count_append]; omega
  have outside (hd : ¬d < 10) : c d = 0 := List.count_eq_zero.mpr (fun mem => hd (small d mem))
  have hc : h.count d = (c d - (if d=1 then 2 else 0))/2 := by
    rw [show h.count d = _ from count_bag _ d]
    split <;> simp [*]

  have mc : mid.count d = c d % 2 := by
    by_cases e : d = j.val
    · subst d; dsimp [mid]; split_ifs with h <;> simp [h]; omega
    · have : c d % 2 = 0 := by
        by_cases hd : d < 10
        · exact even hd e
        · simp [outside hd]
      rw [this]
      dsimp [mid]; split <;> simp [Ne.symm e]
  change w.count d = c d
  simp only [w,List.count_append,List.count_reverse,hc,mc,List.count_singleton]
  by_cases e : d = 1
  · subst d; simp; omega
  · simp [e,Ne.symm e]; omega

lemma representatives (s : Mask) (B : ℕ) :
    ∃ y, B < y ∧ mask (Nat.digits 10 y) = s ∧ Rich (Nat.digits 10 y) := by
  classical
  let f (d : ℕ) := if h : d<10 then if (⟨d,h⟩:Fin 10) ∈ s then 1 else 0 else 0
  let k := (Nat.digits 10 B).length
  let w := bag f ++ List.replicate (2*k) 1 ++ [1,1]
  let y := Nat.ofDigits 10 w
  have word : Nat.digits 10 y = w := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with hl|hr
      · rcases List.mem_append.mp hl with hb|ho
        · exact small_bag _ _ hb
        · have := (List.mem_replicate.mp ho).2
          omega
      · simp at hr; omega
    · intro h; simp [w]
  refine ⟨y,?_,?_,?_⟩
  · by_contra! bad
    have cmp := Nat.le_length_digits_le 10 y B bad
    rw [word] at cmp
    simp [w] at cmp
    change _ ≤ k at cmp
    omega
  · rw [word]
    ext i
    simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and]
    have parity : w.count i.val % 2 = f i.val % 2 := by
      simp only [w,List.count_append,count_bag,if_pos i.isLt]
      by_cases hi : i.val = 1
      · rw [hi]; simp
      · simp [List.count_replicate,Ne.symm hi]
    rw [parity]
    dsimp [f]
    rw [dif_pos i.isLt]
    by_cases hs : i ∈ s <;> simp [hs]
  · rw [word]; simp [Rich,w,List.count_append]; omega
end ParityWords

open ParityWords
namespace GreedyPaths

lemma coverage {b : ℕ} {C : ℕ → ℕ → Prop} (tag : ℕ → Mask) (good : ℕ → Prop)
    (supply : ∀ s B, ∃ y, B < y ∧ tag y = s ∧ good y)
    (compatible : ∀ x y, Near (tag x) (tag y) → (good x ∨ good y) → C x y) :
    ∃ a, Legal b C a ∧ Function.Injective a ∧ Set.range a = {y : ℕ | b ≤ y} := by
  classical
  have many (x B : ℕ) : ∃ y, B < y ∧ C x y := by
    obtain ⟨y,hy,ht,hg⟩ := supply (tag x) B
    exact ⟨y,hy,compatible _ _ (ht ▸ near_same _) (.inr hg)⟩
  obtain ⟨a,ha⟩ := existence (b:=b) many
  let frequent (s : Mask) := ∀ N : ℕ, ∃ i, N ≤ i ∧ tag (a i) = s
  have spread {s t} (hs : frequent s) (hnear : Near s t) :
      ∀ N : ℕ, ∃ i, N ≤ i ∧ tag (a i) = t ∧ good (a i) := by
    intro N
    let bound := (Finset.range N).sup a
    obtain ⟨y,hy,ht,hg⟩ := supply t (max b bound)
    have mem : y ∈ Set.range a := forced ha (by omega) (by
      intro M
      obtain ⟨i,hi,hs'⟩ := hs M
      exact ⟨i,hi,compatible _ _ (by simpa [hs',ht] using hnear) (.inr hg)⟩)
    obtain ⟨i,ei⟩ := mem
    refine ⟨i,?_,ei ▸ ht,ei ▸ hg⟩
    by_contra! low
    have lim : a i ≤ bound := Finset.le_sup (f:=a) (Finset.mem_range.mpr low)
    omega
  have step {s t} (hs : frequent s) (ht : Near s t) : frequent t := fun N =>
    let ⟨i,hi,h,_⟩ := spread hs ht N; ⟨i,hi,h⟩
  have conn (t : Mask) : frequent t ↔ frequent ∅ := by
    induction t using Finset.induction_on with
    | empty => rfl
    | @insert i t _ ih =>
      exact (Iff.intro (fun h => step h (near_symm (near_insert t i)))
        (fun h => step h (near_insert t i))).trans ih
  obtain ⟨s,inf⟩ := Finite.exists_infinite_fiber (fun n => tag (a n))
  have frequent0 : frequent ∅ := (conn s).mp fun N => by
    obtain ⟨i,hi,hN⟩ := (Set.infinite_coe_iff.mp inf).exists_gt N
    exact ⟨i,hN.le,hi⟩
  refine ⟨a,ha,injective ha,Set.ext fun y => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact ha.1.ge
    | succ i => exact (ha.2 i).1.1
  · intro hy
    refine forced ha hy fun N => ?_
    obtain ⟨i,hi,ht,hg⟩ := spread ((conn (tag y)).mpr frequent0) (near_same _) N
    exact ⟨i,hi,compatible _ _ (by rw [ht]; exact near_same _) (.inl hg)⟩
end GreedyPaths

open OMA.S_oeis_a228410
theorem OMA.solution : type_of% @OMA.S_oeis_a228410.main := by
  let tag (x : ℕ) := mask (digitWord x)
  let good (x : ℕ) := Rich (digitWord x)
  have comp (x y : ℕ) (hn : Near (tag x) (tag y)) (hg : good x ∨ good y) : Compatible x y := by
    apply palindrome _ hn hg
    intro d hd
    rcases List.mem_append.mp hd with h|h <;> exact Nat.digits_lt_base (by decide : 1 < 10) h
  exact GreedyPaths.coverage (b:=1) tag good representatives comp
