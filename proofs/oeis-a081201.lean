import OMAStatements.S_oeis_a081201
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
We count the six-point lines in the grid specified by R. H. Hardin in
OEIS A081201. The coordinate encoding uses six constants and two orientations.
Wolfdieter Lang records a related eight-letter interpretation in A081201 and
A081200. Lean statement credit: @anmolspace.
https://oeis.org/A081201
https://oeis.org/A081200
-/

namespace OMA.S_oeis_a081201

private abbrev Symbol := Fin 6 ⊕ Bool
private abbrev Word (n : ℕ) := Fin n → Symbol

private def value : Symbol → Fin 6 → Fin 6
  | .inl a, _ => a
  | .inr true, t => t
  | .inr false, t => t.rev

private def point {n : ℕ} (w : Word n) (t : Fin 6) : Grid n :=
  fun i => value (w i) t

private def active {n : ℕ} (w : Word n) : Prop :=
  ∃ (i : Fin n) (b : Bool), w i = .inr b

private noncomputable def entries {n : ℕ} (w : Word n) : Finset (Grid n) := by
  classical
  exact Finset.univ.image (point w)

private theorem mem_entries {n : ℕ} {w : Word n} {p : Grid n} :
    p ∈ entries w ↔ ∃ t, point w t = p := by
  classical
  simp [entries]

private theorem value_affine : ∀ (c : Symbol) (t : Fin 6),
    (value c t : ℤ) = (value c 0 : ℤ) + (t : ℤ) * ((value c 1 : ℤ)-value c 0) := by
  decide +kernel

private theorem value_active_injective (b : Bool) : Function.Injective (value (.inr b)) := by
  cases b <;> simp [value, Function.Injective]

private theorem symbol_injective :
    Function.Injective (fun c : Symbol => (value c 0, value c 5)) := by
  decide

private theorem entries_valid {n : ℕ} {w : Word n} (hw : active w) :
    (entries w).card = 6 ∧ Collinear (entries w) := by
  classical
  obtain ⟨i, b, hi⟩ := hw
  have hp : Function.Injective (point w) := by
    intro u v h
    apply value_active_injective b
    simpa [point, hi] using congrFun h i
  constructor
  · simp [entries, Finset.card_image_of_injective _ hp]
  · refine ⟨point w 0, mem_entries.mpr ⟨0, rfl⟩, point w 1,
      mem_entries.mpr ⟨1, rfl⟩, fun h => (by decide : (0 : Fin 6) ≠ 1) (hp h), ?_⟩
    intro z hz j k
    obtain ⟨t, rfl⟩ := mem_entries.mp hz
    dsimp only [point]
    rw [value_affine (w j) t,value_affine (w k) t]
    ring

-- The values at parameters 0, 1, and 5 force the integral step to be 0 or ±1.
private theorem classify : ∀ a b c : Fin 6,
    (c : ℤ) = (a : ℤ) + 5 * ((b : ℤ) - (a : ℤ)) →
    ∃ u : Symbol, ∀ t : Fin 6,
      (value u t : ℤ) = (a : ℤ) + (t : ℤ) * ((b : ℤ) - (a : ℤ)) := by
  decide +kernel

private theorem entries_surj {n : ℕ} {s : Finset (Grid n)}
    (hs : s.card = 6) (hl : Collinear s) :
    ∃ w : Word n, active w ∧ entries w = s := by
  classical
  obtain ⟨a, _, b, _, hab, hline⟩ := hl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hd : (b i : ℤ)-(a i : ℤ) ≠ 0 := by omega
  have hproj : Set.InjOn (fun p : Grid n => p i) (s : Set (Grid n)) := by
    intro x hx y hy hxy
    funext j
    have h := hline x hx j i
    rw [show x i = y i from hxy,←hline y hy j i] at h
    have := mul_right_cancel₀ hd h
    omega
  have full : s.image (fun p => p i) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_image_of_injOn hproj,hs])
  have hp (t : Fin 6) : ∃ x ∈ s,x i = t := by
    apply Finset.mem_image.mp
    rw [full]
    exact Finset.mem_univ t
  choose x hx hxi using hp
  have haff (j : Fin n) (t : Fin 6) :
      (x t j : ℤ) = (x 0 j : ℤ) + (t : ℤ) * ((x 1 j : ℤ) - (x 0 j : ℤ)) := by
    have h0 := hline (x 0) (hx 0) j i
    have h1 := hline (x 1) (hx 1) j i
    have ht := hline (x t) (hx t) j i
    rw [hxi] at h0 h1 ht
    change _ = ((0:ℤ)-a i)*_ at h0
    change _ = ((1:ℤ)-a i)*_ at h1
    apply mul_right_cancel₀ hd
    linear_combination ht - h0 - (t : ℤ) * (h1 - h0)
  have hc (j : Fin n) := classify (x 0 j) (x 1 j) (x 5 j) (haff j 5)
  choose w hw using hc
  have he : point w = x := by
    funext t j
    exact Fin.ext (by exact_mod_cast (hw j t).trans (haff j t).symm)
  refine ⟨w,?_,?_⟩
  · cases e : w i with
    | inl a =>
      have h (t : Fin 6) : a=t := by
        have u := hxi t
        rwa [←he,point,e,value] at u
      exact False.elim ((by decide : (0:Fin 6)≠1) ((h 0).symm.trans (h 1)))
    | inr b => exact ⟨i,b,e⟩
  · ext z
    rw [mem_entries,he]
    exact ⟨fun ⟨t,h⟩ => h ▸ hx t,fun hz => ⟨z i,hproj (hx _) hz (hxi _)⟩⟩

private def flip : Symbol → Symbol
  | .inl a => .inl a
  | .inr b => .inr (!b)

private def reverse {n : ℕ} (w : Word n) : Word n := fun i => flip (w i)

private theorem reverse_reverse {n : ℕ} (w : Word n) : reverse (reverse w) = w := by
  funext i
  rcases h : w i with a | b <;> simp [reverse, flip, h]

private theorem reverse_point {n : ℕ} (w : Word n) (t : Fin 6) :
    point (reverse w) t = point w t.rev := by
  funext i
  rcases h : w i with a | (_ | _) <;> simp [point, reverse, flip, value, h]

private theorem entries_reverse {n : ℕ} (w : Word n) : entries (reverse w) = entries w := by
  ext z
  simp only [mem_entries, reverse_point]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.rev, ht⟩, fun ⟨t, ht⟩ => ⟨t.rev, by simpa using ht⟩⟩

private theorem reverse_active {n : ℕ} {w : Word n} (h : active w) : active (reverse w) := by
  obtain ⟨i, b, hb⟩ := h
  exact ⟨i, !b, by simp [reverse, flip, hb]⟩

private theorem reverse_ne {n : ℕ} {w : Word n} (h : active w) : w ≠ reverse w := by
  obtain ⟨i, b, hb⟩ := h
  intro he
  have hi := congrFun he i
  cases b <;> simp [reverse, flip, hb] at hi

private theorem entries_fiber {n : ℕ} {w v : Word n} (hw : active w)
    (hv : entries v = entries w) : v = w ∨ v = reverse w := by
  obtain ⟨i, b, hb⟩ := hw
  have h_aligned (u : Word n) (hu : entries u = entries w) (hi : u i = .inr b) : u = w := by
    have hp (t : Fin 6) : point u t = point w t := by
      have hm : point u t ∈ entries w := by
        rw [← hu]
        exact mem_entries.mpr ⟨t, rfl⟩
      obtain ⟨k, hk⟩ := mem_entries.mp hm
      have hkt : k = t := value_active_injective b (by simpa [point, hb, hi] using congrFun hk i)
      exact hkt ▸ hk.symm
    funext j
    exact symbol_injective (Prod.ext (congrFun (hp 0) j) (congrFun (hp 5) j))
  have hvar : ∃ c, v i = .inr c := by
    cases hi : v i with
    | inr c => exact ⟨c, rfl⟩
    | inl a =>
      have hp (t : Fin 6) : value (.inr b) t = a := by
        have hm : point w t ∈ entries v := by
          rw [hv]
          exact mem_entries.mpr ⟨t, rfl⟩
        obtain ⟨k, hk⟩ := mem_entries.mp hm
        simpa [point, hb, hi, value] using (congrFun hk i).symm
      exact ((by decide : (0 : Fin 6) ≠ 1)
        (value_active_injective b ((hp 0).trans (hp 1).symm))).elim
  obtain ⟨c, hc⟩ := hvar
  by_cases he : c = b
  · exact Or.inl (h_aligned v hv (by simpa [he] using hc))
  · right
    have hf : (!c) = b := by cases c <;> cases b <;> simp_all
    have hrev := h_aligned (reverse v) ((entries_reverse v).trans hv) (by
      change flip (v i) = .inr b
      rw [hc]
      exact congrArg Sum.inr hf)
    simpa only [reverse_reverse] using congrArg reverse hrev

private noncomputable def words (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter active

private noncomputable def lines (n : ℕ) : Finset (Finset (Grid n)) := by
  classical
  exact Finset.univ.filter (fun s => s.card = 6 ∧ Collinear s)

private theorem words_card (n : ℕ) : (words n).card = 8 ^ n - 6 ^ n := by
  classical
  let f : Grid n → Word n := fun a i => .inl (a i)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact Sum.inl.inj (congrFun h i)
  have hrest : (Finset.univ.filter (fun w : Word n => ¬ active w)) =
      (Finset.univ : Finset (Grid n)).image f := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hi (i : Fin n) : ∃ a : Fin 6, w i = .inl a := by
        cases e : w i with
        | inl a => exact ⟨a, rfl⟩
        | inr b => exact (h ⟨i, b, e⟩).elim
      choose a ha using hi
      exact ⟨a, funext fun i => (ha i).symm⟩
    · rintro ⟨a, rfl⟩ ⟨i, b, hb⟩
      cases hb
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word n)))
    (p := active)
  rw [hrest, Finset.card_image_of_injective _ hf] at h
  simpa [words, Word, Grid, Symbol, Fintype.card_pi_const] using (Nat.eq_sub_of_add_eq h)

private theorem twice_lines (n : ℕ) : (words n).card = (lines n).card * 2 := by
  classical
  have hmap : ∀ w ∈ words n, entries w ∈ lines n := by
    intro w hw
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, entries_valid (Finset.mem_filter.mp hw).2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:=entries) (t:=lines n) hmap]
  suffices h : ∀ s ∈ lines n, ((words n).filter fun w => entries w = s).card = 2 by
    rw [Finset.sum_congr rfl h];simp
  intro s hs
  have hls := (Finset.mem_filter.mp hs).2
  obtain ⟨w, hw, he⟩ := entries_surj hls.1 hls.2
  have hpair : ((words n).filter fun v => entries v = s) = {w, reverse w} := by
    ext v
    simp only [Finset.mem_filter, words, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hv⟩
      exact entries_fiber hw (hv.trans he.symm)
    · rintro (rfl | rfl)
      · exact ⟨hw, he⟩
      · exact ⟨reverse_active hw, (entries_reverse w).trans he⟩
  rw [hpair]
  exact Finset.card_pair_eq_two_iff.mpr (reverse_ne hw)

end OMA.S_oeis_a081201

open OMA.S_oeis_a081201 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081201.main := by
  intro n
  change (lines n).card = (8 ^ n - 6 ^ n) / 2
  have h := (twice_lines n).symm.trans (words_card n)
  omega
