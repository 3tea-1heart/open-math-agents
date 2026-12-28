import OMAStatements.S_oeis_a344611
import Mathlib

open OMA.S_oeis_a344611

lemma ras2 (a b : ℕ) (t : List ℕ) :
    revAltSum (a :: b :: t) = (-1 : ℤ) ^ t.length * ((b : ℤ) - a) + revAltSum t := by
  unfold revAltSum
  simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_sub_cancel, Nat.sub_zero,
    show ∀ i : ℕ, t.length + 1 - (i+1+1) = t.length - 1 - i by omega, pow_succ]
  ring

def P (L : List ℕ) : Prop := L.Pairwise (· ≥ ·) ∧ (∀ x ∈ L, 0 < x) ∧ 0 ≤ revAltSum L

lemma ras_even : ∀ t : List ℕ, t.Pairwise (· ≥ ·) → Even t.length → revAltSum t ≤ 0
  | [], _, _ => by simp [revAltSum]
  | [_], _, h => by simp at h
  | a :: b :: t, hd, he => by
    have he : Even t.length := by simpa [Nat.even_add_one] using he
    have := ras_even t hd.of_cons.of_cons he
    have := List.rel_of_pairwise_cons hd (by simp : b ∈ b :: t)
    rw [ras2, he.neg_one_pow]
    omega

lemma key {a t} (g : P (a :: t)) (h : ¬Even t.length) : ∃ s, t = a :: s := by
  rcases t with _ | ⟨b, s⟩
  · simp at h
  have he : Even s.length := by simpa [Nat.even_add_one] using h
  have := ras_even s g.1.of_cons.of_cons he
  have := List.rel_of_pairwise_cons g.1 (by simp : b ∈ b :: s)
  have := g.2.2
  rw [ras2, he.neg_one_pow] at this
  exact ⟨s, by congr 1; omega⟩

def img : List ℕ → List ℕ
  | [] => [1]
  | a :: t => if Even t.length then (a + 1) :: t else a :: (t ++ [1])

lemma img_P {L} (g : P L) : (img L).Pairwise (· ≥ ·) ∧ (∀ x ∈ img L, 0 < x) := by
  obtain ⟨hd, hp, -⟩ := g
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;>
    simp_all [List.pairwise_append, or_imp, forall_and]
  exacts [fun x hx => (hd.1 x hx).trans a.le_succ, hp]

-- A repeated maximum signals an appended 1, otherwise the first part was raised.
def back : List ℕ → List ℕ
  | [] => []
  | [a] => if a = 1 then [] else [a-1]
  | a :: b :: t => if a = b then (a :: b :: t).dropLast else (a-1) :: b :: t

lemma recover {L} (g : P L) : back (img L) = L := by
  rcases L with _ | ⟨a, t⟩
  · rfl
  rw [img]
  split
  next he =>
    cases t with
    | nil => simp [back, (g.2.1 a (by simp)).ne']
    | cons b s =>
      have : b ≤ a := List.rel_of_pairwise_cons g.1 List.mem_cons_self
      simp [back, show a + 1 ≠ b by omega]
  next he =>
    obtain ⟨s, rfl⟩ := key g he
    rw [List.cons_append, back, if_pos rfl]
    change ((a :: a :: s) ++ [1]).dropLast = a :: a :: s
    rw [List.dropLast_concat]

lemma img_sum (L : List ℕ) : (img L).sum = L.sum + 1 := by
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;> simp <;> ring

lemma img_odd (L : List ℕ) : Odd (img L).length := by
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a344611.main := by
  intro n
  have g (x : {p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·))}) : P (x.1.parts.sort (· ≥ ·)) :=
    ⟨Multiset.pairwise_sort _ _, fun _ h => x.1.parts_pos ((Multiset.mem_sort _).1 h), x.2⟩
  refine Nat.card_le_card_of_injective (fun x => ⟨⟨img (x.1.parts.sort (· ≥ ·)),
    fun h => (img_P (g x)).2 _ (Multiset.mem_coe.1 h), ?_⟩, by simp [img_odd]⟩) fun x y h => ?_
  · rw [Multiset.sum_coe, img_sum, ← Multiset.sum_coe, Multiset.sort_eq, x.1.parts_sum]
  simp only [Subtype.mk.injEq, Nat.Partition.mk.injEq, Multiset.coe_eq_coe] at h
  have := congrArg back (h.eq_of_pairwise' (img_P (g x)).1 (img_P (g y)).1)
  rw [recover (g x), recover (g y)] at this
  exact Subtype.ext (Nat.Partition.ext (by rw [← Multiset.sort_eq x.1.parts (· ≥ ·), this, Multiset.sort_eq]))
