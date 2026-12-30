import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The recursive search enumerates exactly the permitted extensions of
a fixed prefix. Starting at zero, its local tests suffice for global
uniqueness because one can cancel the overlap of two equal intervals.
-/

namespace OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H3

open OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1 Finset

private def clear (f : ℕ → ℕ) (d x : ℕ) : Bool :=
  (List.range d).all fun c =>
    (List.range (c+1)).all fun b =>
      (List.range b).all fun a =>
        decide (f b - f a ≤ d ∨ f b - f a ≠ x - f c)

private noncomputable def live (u : ℕ → ℕ) (f : ℕ → ℕ) (d n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ → Bool)
    (fun _ _ => true)
    (fun _ prev v j =>
      let lo := v (j-1) + j + 1
      (List.range' lo (u j + 1 - lo)).any fun x =>
        clear v j x && prev (Function.update v j x) (j+1)) n f d

private lemma live_succ (u f : ℕ → ℕ) (d n : ℕ) :
    live u f d (n+1) =
      (List.range' (f (d-1) + d + 1) (u d + 1 - (f (d-1) + d + 1))).any
        (fun x => clear f d x && live u (Function.update f d x) (d+1) n) := by
  rfl

private lemma choices (v d u x : ℕ) :
    x ∈ List.range' (v + d + 1) (u + 1 - (v + d + 1)) ↔ v + d < x ∧ x ≤ u := by
  rw [List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro h
    exact ⟨x-(v+d+1), by omega, by omega⟩

private lemma clear_iff (f : ℕ → ℕ) (d x : ℕ) :
    clear f d x = true ↔ ∀ a b c, a < b → b ≤ c → c < d → d < f b - f a →
      f b - f a ≠ x - f c := by
  simp only [clear, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h a b c hab hbc hcd hd
    exact (h c hcd b (by omega) a hab).resolve_left hd.not_ge
  · intro h c hc b hb a ha
    exact or_iff_not_imp_left.mpr fun hn => h a b c ha (by omega) hc (by omega)

private theorem search :
  ∀ (u f : ℕ → ℕ) (d n : ℕ), 0 < d →
    (live u f d n = true ↔
      ∃ g : ℕ → ℕ, (∀ i < d, g i = f i) ∧
        ∀ j, d ≤ j → j < d+n →
          g (j-1) + j < g j ∧ g j ≤ u j ∧
            ∀ a b c, a < b → b ≤ c → c < j → j < g b - g a →
              g b - g a ≠ g j - g c) := by
  intro u f d n hd
  induction n generalizing f d with
  | zero =>
    constructor
    · exact fun _ => ⟨f, fun _ _ => rfl, fun j hj hlt => by omega⟩
    · intro _
      rfl
  | succ n ih =>
    simp only [live_succ, List.any_eq_true, choices, Bool.and_eq_true, clear_iff]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, good, next⟩
      obtain ⟨g,hg,hrest⟩ := (ih _ (d+1) (by omega)).mp next
      have he (i : ℕ) (hi : i < d) : g i = f i := by
        rw [hg i (by omega), Function.update_of_ne hi.ne]
      have hgd : g d = x := by rw [hg d (by omega), Function.update_self]
      refine ⟨g, he, ?_⟩
      intro j hj hj'
      rcases hj.eq_or_lt with rfl | hlt
      · rw [hgd, he _ (by omega)]
        refine ⟨hx, hx', ?_⟩
        intro a b c hab hbc hcd
        rw [he b (by omega), he a (by omega), he c hcd]
        exact good a b c hab hbc hcd
      exact hrest j hlt (by omega)
    · rintro ⟨g,hg,hrest⟩
      obtain ⟨hx,hx',good⟩ := hrest d le_rfl (by omega)
      rw [hg _ (by omega)] at hx
      refine ⟨g d, ⟨hx,hx'⟩, ?_, (ih _ (d+1) (by omega)).mpr ?_⟩
      · intro a b c hab hbc hcd
        rw [← hg b (by omega), ← hg a (by omega), ← hg c hcd]
        exact good a b c hab hbc hcd
      refine ⟨g, ?_, fun j hj hj' => hrest j (by omega) (by omega)⟩
      intro i hi
      by_cases he : i = d
      · subst i
        rw [Function.update_self]
      rw [Function.update_of_ne he, hg i (by omega)]

/-- Two overlapping equal intervals leave two disjoint equal intervals
after the common middle is removed. The new right interval ends at the
same rank, so its length still exceeds that rank. -/
private lemma unique (g : ℕ → ℕ) (n : ℕ)
    (inc : ∀ j, 0 < j → j ≤ n → g (j-1) + j < g j)
    (test : ∀ j, 0 < j → j ≤ n → ∀ a b c, a < b → b ≤ c → c < j →
      j < g b - g a → g b - g a ≠ g j - g c) :
    ∀ a b c d, a < b → c < d → b ≤ n → d ≤ n → g b - g a = g d - g c → b = d := by
  have far (i j : ℕ) (hij : i < j) (hj : j ≤ n) : g i + j < g j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := inc (j+1) (by omega) hj
      rw [Nat.add_sub_cancel] at h
      rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with rfl | lt
      · exact h
      · have := ih lt (by omega)
        omega
  have rule (a b c d : ℕ) (hab : a < b) (hcd : c < d) (hbd : b < d) (hd : d ≤ n)
      (e : g b - g a = g d - g c) : False := by
    have h₁ := far a b hab (by omega)
    have h₂ := far c d hcd hd
    have h₃ := far b d hbd hd
    have hac : a < c := by
      rcases lt_trichotomy a c with h | h | h
      · exact h
      · subst c
        omega
      · have := far c a h (by omega)
        omega
    rcases le_or_gt b c with h | h
    · exact test d (by omega) hd a b c hab h hcd (by omega) e
    · exact test d (by omega) hd a c b hac h.le hbd (by omega) (by omega)
  intro a b c d hab hcd hb hd e
  exact le_antisymm (le_of_not_gt fun lt => rule c d a b hcd hab lt hb e.symm)
    (le_of_not_gt fun lt => rule a b c d hab hcd lt hd e)

end OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H3

open OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1.H3 := by
  intro u n
  change live u (fun _ => 0) 1 n = true ↔ _
  rw [search u _ 1 n (by decide)]
  constructor
  · rintro ⟨g,h0,h⟩
    refine ⟨g, h0 0 (by decide), ?_, unique g n ?_ ?_⟩
    · intro j hj hj'
      exact ⟨(h j hj (by omega)).1, (h j hj (by omega)).2.1⟩
    · intro j hj hj'
      exact (h j hj (by omega)).1
    · intro j hj hj'
      exact (h j hj (by omega)).2.2
  · rintro ⟨g,h0,h,hu⟩
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rwa [show i = 0 by omega]
    intro j hj hj'
    obtain ⟨hl,hr⟩ := h j hj (by omega)
    refine ⟨hl,hr,?_⟩
    intro a b c hab hbc hc _ e
    exact (hbc.trans_lt hc).ne (hu a b c j hab hc (by omega) (by omega) e)
