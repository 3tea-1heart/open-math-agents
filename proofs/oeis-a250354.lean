import OMAStatements.S_oeis_a250354
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Original proof by @eliayousf. The split by subsets and spans also follows A250355.
-- Split the positions into a uniform set and its complement.
-- The lower and upper positions determine the interval of common values.

namespace Windows250
open Finset OMA.S_oeis_a250354

def sets (k : ℕ) : Finset (Finset (Fin 5)) := Finset.univ.powersetCard k

abbrev same {α : Type*} (f : Fin 5 → α) (s : Finset (Fin 5)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, f i=f j

def lo (s : Finset (Fin 5)) : ℕ := if h : s.Nonempty then (s.min' h).val else 0

def hi (s : Finset (Fin 5)) : ℕ := if h : s.Nonempty then (s.max' h).val else 0

def span (s : Finset (Fin 5)) : ℕ := hi s-lo s

def width (n : ℕ) (s : Finset (Fin 5)) : ℕ := n+1-span s

theorem mem_sets {s : Finset (Fin 5)} {k : ℕ} : s ∈ sets k ↔ s.card=k := by
  simp [sets]

open scoped Classical

-- At most one value can occur three times. Its m positions supply
-- exactly choose(m,k) uniform subsets of any size k ≥ 3.
lemma indicator {n : ℕ} (w : ArrayChoice n) :
    (if bad w then (0:ℤ) else 1) =
      1 - (∑ s ∈ sets 3, if same (value w) s then (1 : ℤ) else 0) +
      3 * (∑ s ∈ sets 4, if same (value w) s then (1 : ℤ) else 0) -
      6 * (∑ s ∈ sets 5, if same (value w) s then (1 : ℤ) else 0) := by
  have mem (x i) : i ∈ positions w x ↔ value w i=x := by simp [positions]
  have pos (s : Finset (Fin 5)) (hs : 3 ≤ #s) (h : same (value w) s) :
      ∃ x, s ⊆ positions w x := by
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < #s)
    exact ⟨_,fun i hi => (mem _ i).mpr (h _ hi _ hj)⟩
  simp only [sum_boole]
  by_cases hb : bad w
  · rw [if_pos hb]
    obtain ⟨x,hx⟩ := hb
    have count (k) (hk : 3 ≤ k) :
        #(filter (same (value w)) (sets k)) = (#(positions w x)).choose k := by
      rw [← card_powersetCard]
      congr 1
      ext s
      rw [mem_filter,mem_sets,mem_powersetCard]
      constructor
      · rintro ⟨rfl,hu⟩
        obtain ⟨y,hy⟩ := pos _ hk hu
        have eq : x=y := by
          by_contra e
          have d : Disjoint (positions w x) s :=
            disjoint_left.mpr fun i a b => e (((mem _ _).mp a).symm.trans ((mem _ _).mp (hy b)))
          have hh := card_le_univ (positions w x ∪ s)
          rw [card_union_of_disjoint d,Fintype.card_fin] at hh
          omega
        exact ⟨eq.symm ▸ hy,rfl⟩
      · exact fun ⟨h,c⟩ => ⟨c,fun i hi j hj =>
          ((mem _ _).mp (h hi)).trans ((mem _ _).mp (h hj)).symm⟩
    simp (disch := decide) only [count]
    have hu := card_le_univ (positions w x)
    rw [Fintype.card_fin] at hu
    generalize #(positions w x) = m at *
    interval_cases m <;> decide
  · have empty (k) (hk : 3 ≤ k) : filter (same (value w)) (sets k) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro s hs hu
      have h := hk.trans (mem_sets.mp hs).ge
      obtain ⟨x,hx⟩ := pos s h hu
      exact hb ⟨x,h.trans (card_le_card hx)⟩
    simp (disch := decide) [empty,hb]

abbrev commonOn {n : ℕ} {s : Finset (Fin 5)} (f : s → Fin (n+1)) : Prop :=
  ∀ i j : s, (f i).val + i.val.val = (f j).val + j.val.val

lemma restrict_common {n : ℕ} (w : ArrayChoice n) (s : Finset (Fin 5)) :
    same (value w) s ↔ commonOn (fun i : s => w i.val) :=
  ⟨fun h i j => h i.val i.property j.val j.property,
   fun h i hi j hj => h ⟨i,hi⟩ ⟨j,hj⟩⟩

def commonOffset (n : ℕ) (s : Finset (Fin 5)) (hs : s.Nonempty) :
    {f : s → Fin (n+1) // commonOn f} ≃ Fin (width n s) := by
  let l : s := ⟨s.min' hs, s.min'_mem hs⟩
  let u : s := ⟨s.max' hs, s.max'_mem hs⟩
  have hl (i : s) : l.val.val ≤ i.val.val := s.min'_le _ i.property
  have hu (i : s) : i.val.val ≤ u.val.val := s.le_max' _ i.property
  have hwidth : width n s = n+1-(u.val.val-l.val.val) := by
    simp [width, span, hi, lo, hs, l, u]
  let offset (t : Fin (width n s)) (i : s) : Fin (n+1) :=
    ⟨t.val + (u.val.val-i.val.val), by
      have := t.isLt
      have := hl i
      have := hu i
      omega⟩
  refine
    { toFun := fun f => ⟨(f.val u).val, ?_⟩
      invFun := fun t => ⟨offset t, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have e := f.property u l
    have bl := (f.val l).isLt
    rw [hwidth]
    have := hl u
    omega
  · intro i j
    dsimp [offset]
    have := hu i
    have := hu j
    omega
  · intro f
    ext i
    dsimp [offset]
    have := f.property u i
    have := hu i
    omega
  · intro t
    apply Fin.ext
    simp [offset]

def splitWindow (n : ℕ) (s : Finset (Fin 5))
    (P : (↥(sᶜ : Finset (Fin 5)) → Fin (n+1)) → Prop) :
    {w : ArrayChoice n // same (value w) s ∧ P (fun i : ↥(sᶜ : Finset (Fin 5)) => w i.val)} ≃
    {f : s → Fin (n+1) // commonOn f} × {g : ↥(sᶜ : Finset (Fin 5)) → Fin (n+1) // P g} := by
  let e : {i : Fin 5 // i ∉ s} ≃ ↥(sᶜ : Finset (Fin 5)) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  let r := (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin (n+1))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl _)))
  refine (Equiv.subtypeEquiv r ?_).trans Equiv.subtypeProdEquivProd
  exact fun w => and_congr (restrict_common w s) Iff.rfl

lemma indicator_count {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ w : α, if P w then (1:ℤ) else 0) = (Fintype.card {w // P w} : ℤ) := by
  classical
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

lemma sum_same (n : ℕ) (s : Finset (Fin 5)) (hs : s.Nonempty) :
    (∑ w : ArrayChoice n, if same (value w) s then (1 : ℤ) else 0) =
    (width n s : ℤ) * (n+1 : ℤ)^(5-s.card) := by
  have h := Fintype.card_congr (splitWindow n s (fun _ => True))
  have hc := Fintype.card_congr (commonOffset n s hs)
  rw [Fintype.card_prod, hc, Fintype.card_fin] at h
  simp at h
  rw [indicator_count (fun w : ArrayChoice n => same (value w) s)]
  exact_mod_cast h

def raw (n : ℕ) : ℤ :=
  let x := (n:ℤ)+1
  x^5 - (∑ s ∈ sets 3, (width n s:ℤ))*x^2
    + 3*((∑ s ∈ sets 4, (width n s:ℤ))*x)
    - 6*((∑ s ∈ sets 5, (width n s:ℤ))*x^0)

theorem cast_width {n : ℕ} (hn : 3≤n) (s : Finset (Fin 5)) :
    (width n s:ℤ)=(n:ℤ)+1-(span s:ℤ) := by
  have hh : hi s≤4 := by
    unfold hi
    split_ifs with h
    · exact Nat.le_of_lt_succ (s.max' h).isLt
    · decide
  have hs : span s≤n+1 := by dsimp [span]; omega
  simp only [width,Nat.cast_sub hs,Nat.cast_add,Nat.cast_one]

theorem sum_width {n : ℕ} (hn : 3≤n) (S : Finset (Finset (Fin 5))) :
    (∑ s ∈ S, (width n s:ℤ))=S.card*((n:ℤ)+1) - ∑ s ∈ S, (span s:ℤ) := by
  simp only [cast_width hn,sum_sub_distrib,sum_const,nsmul_eq_mul]

def polynomial (n : ℤ) := n^5+5*n^4+25*n^2+5*n

lemma raw_polynomial {n : ℕ} (hn : 3≤n) : raw n = polynomial n := by
  have h3 : (sets 3).card=10 := by decide +kernel
  have h4 : (sets 4).card=5 := by decide +kernel
  have h5 : (sets 5).card=1 := by decide +kernel
  have s3 : (∑ s ∈ sets 3,(span s:ℤ))=30 := by decide +kernel
  have s4 : (∑ s ∈ sets 4,(span s:ℤ))=18 := by decide +kernel
  have s5 : (∑ s ∈ sets 5,(span s:ℤ))=4 := by decide +kernel
  simp only [raw,sum_width hn,h3,h4,h5,s3,s4,s5,polynomial]
  norm_num
  ring

lemma count_formula (n : ℕ) (hn : n≠0) : (a n : ℤ)=raw n := by
  have base : (a n:ℤ)=∑ w : ArrayChoice n,if bad w then (0:ℤ) else 1 := by
    rw [a,if_neg hn,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : bad w <;> simp [h]
  have sum_k (k : ℕ) (hk : 0<k) :
      (∑ w : ArrayChoice n,∑ s ∈ sets k,if same (value w) s then (1:ℤ) else 0) =
        (∑ s ∈ sets k,(width n s:ℤ))*((n:ℤ)+1)^(5-k) := by
    rw [sum_comm,Finset.sum_mul]
    apply sum_congr rfl
    intro s hs
    have hcard := mem_sets.mp hs
    rw [sum_same n s (card_pos.mp (by omega)),hcard]
  rw [base]
  simp only [indicator, sum_add_distrib,sum_sub_distrib,←mul_sum,sum_k _ (by decide : 0<3),
    sum_k _ (by decide : 0<4),sum_k _ (by decide : 0<5)]
  simp [raw,Fintype.card_pi]

end Windows250

open Windows250 OMA.S_oeis_a250354 PowerSeries in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250354.main := by
  have h0 : a 0 = 0 := by simp [a]
  have h1 : (a 1:ℤ) = 32 := by rw [count_formula _ (by decide)]; decide +kernel
  have h2 : (a 2:ℤ) = 216 := by rw [count_formula _ (by decide)]; decide +kernel

  have hp (n) (hn : 3 ≤ n) : (a n : ℤ) = polynomial n :=
    (count_formula n (by omega)).trans (raw_polynomial hn)
  generalize a = f at h0 h1 h2 hp ⊢
  constructor
  · rw [mul_comm _ (mk _),show ((1-X)^6 : ℤ⟦X⟧) = 1 - 6*X + 15*X^2 - 20*X^3 + 15*X^4 - 6*X^5 + X^6 by ring]
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat C] <;>
      simp (disch := omega) [h0,h1,h2,hp,polynomial] <;> try norm_num
    all_goals ring
  · rintro (_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    simp (disch := omega) [Nat.add_assoc,hp,polynomial]
    ring
