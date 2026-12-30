import OMAStatements.S_g_smallest_grammar_constant
import Mathlib

-- Reduction g-smallest-grammar-constant.R1
-- Credit: @TheBeems
-- Separate additive logarithmic overhead on long words from implementing
-- a bounded letter-count cutoff. Size counts symbols, not encoded bits.

namespace OMA.R_g_smallest_grammar_constant_R1
open OMA.S_g_smallest_grammar_constant

theorem wordBound (G : Grammar) : G.word.length ≤ 2 ^ G.size := by
  let expand (acc : List (List ℕ)) : OMA.S_g_smallest_grammar_constant.Sym → List ℕ := fun
    | .t a => [a]
    | .n j => acc.getD j []
  let step (acc : List (List ℕ)) (rhs : List OMA.S_g_smallest_grammar_constant.Sym) :=
    acc ++ [rhs.flatMap (expand acc)]
  have getDBound (acc : List (List ℕ)) (p : ℕ)
      (h : ∀ u ∈ acc, u.length ≤ 2 ^ p) (j : ℕ) :
      (acc.getD j []).length ≤ 2 ^ p := by
    rw [List.getD_eq_getElem?_getD]
    cases hj : acc[j]? with
    | none => simp
    | some u => exact h u (List.mem_of_getElem? hj)
  have rhsBound (acc : List (List ℕ)) (p : ℕ)
      (h : ∀ u ∈ acc, u.length ≤ 2 ^ p) (rhs : List OMA.S_g_smallest_grammar_constant.Sym) :
      (rhs.flatMap (expand acc)).length ≤ rhs.length * 2 ^ p := by
    induction rhs with
    | nil => simp
    | cons a rest ih =>
      have ha : (expand acc a).length ≤ 2 ^ p := by
        cases a with
        | t a => exact Nat.one_le_two_pow
        | n j => exact getDBound acc p h j
      calc
        _ = (expand acc a).length + (rest.flatMap (expand acc)).length := by simp
        _ ≤ 2 ^ p + rest.length * 2 ^ p := Nat.add_le_add ha ih
        _ = (a :: rest).length * 2 ^ p := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have foldBound (rules : Grammar) :
      ∀ (acc : List (List ℕ)) (p : ℕ),
        (∀ u ∈ acc, u.length ≤ 2 ^ p) →
        ∀ u ∈ rules.foldl step acc, u.length ≤ 2 ^ (p + rules.size) := by
    induction rules with
    | nil =>
      intro acc p h
      simpa [Grammar.size] using h
    | cons rhs rest ih =>
      intro acc p h
      have hstep : ∀ u ∈ step acc rhs, u.length ≤ 2 ^ (p + rhs.length) := by
        intro u hu
        change u ∈ acc ++ [rhs.flatMap (expand acc)] at hu
        rcases List.mem_append.mp hu with hmem | hmem
        · exact (h u hmem).trans (Nat.pow_le_pow_of_le (by decide) (by omega))
        · rcases List.mem_singleton.mp hmem with rfl
          calc
            _ ≤ rhs.length * 2 ^ p := rhsBound acc p h rhs
            _ ≤ 2 ^ rhs.length * 2 ^ p := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
            _ = 2 ^ (p + rhs.length) := by rw [pow_add, Nat.mul_comm]
      simpa only [List.foldl_cons, Grammar.size, List.map_cons, List.sum_cons, Nat.add_assoc]
        using ih (step acc rhs) (p + rhs.length) hstep
  have hG : ∀ u ∈ G.expansions, u.length ≤ 2 ^ G.size := by
    change ∀ u ∈ G.foldl step [], u.length ≤ 2 ^ G.size
    simpa only [Nat.zero_add] using foldBound G [] 0 (by simp)
  rw [Grammar.word, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    ← List.getD_eq_getElem?_getD]
  exact getDBound G.expansions G.size hG _

theorem zeroWord (G : Grammar) (h : G.size = 0) : G.word = [] := by
  let step := fun (acc : List (List ℕ)) (rhs : List OMA.S_g_smallest_grammar_constant.Sym) =>
    acc ++ [rhs.flatMap fun
      | OMA.S_g_smallest_grammar_constant.Sym.t a => [a]
      | OMA.S_g_smallest_grammar_constant.Sym.n j => acc.getD j []]
  suffices aux : ∀ (L : Grammar) (acc : List (List ℕ)), L.size = 0 →
      acc.getLastD [] = [] → (L.foldl step acc).getLastD [] = [] from
    aux G [] h rfl
  intro L
  induction L with
  | nil => intro acc _ ha; exact ha
  | cons r rs ih =>
    intro acc hz _
    change r.length + Grammar.size rs = 0 at hz
    have er : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    apply ih (step acc []) (by omega)
    simp [step]

-- The large-input analysis may charge additive logarithmic overhead.
def H1 : Prop :=
  ∃ (N A B : ℕ) (g : List Bool → List Bool), PolyTimeFun g ∧
    ∀ (w : List ℕ) (G : Grammar), N < w.length → G.Valid → G.word = w →
      ∃ D : Grammar, g (encodeWord w) = encodeGrammar D ∧ D.Valid ∧ D.word = w ∧
        D.size ≤ A * G.size + B * Nat.log 2 w.length

-- Closure under a bounded letter-count cutoff, even for unbounded letter labels.
-- The short branch can emit a single rule consisting of the input terminals.
def H2 : Prop :=
  ∀ (M : ℕ) (g : List Bool → List Bool), PolyTimeFun g →
    ∃ f : List Bool → List Bool, PolyTimeFun f ∧
      (∀ w : List ℕ, M < w.length → f (encodeWord w) = g (encodeWord w)) ∧
      ∀ w : List ℕ, w.length ≤ M →
        ∃ D : Grammar, f (encodeWord w) = encodeGrammar D ∧ D.Valid ∧
          D.word = w ∧ D.size ≤ w.length

theorem main : H1 → H2 → type_of% @OMA.S_g_smallest_grammar_constant.main := by
  rintro ⟨N, A, B, g, hg, large⟩ patch
  obtain ⟨f, hf, agree, small⟩ := patch N g hg
  refine ⟨A + B + N, f, hf, ?_⟩
  intro w G valid gen
  by_cases h : N < w.length
  · obtain ⟨D, enc, vd, wd, bd⟩ := large w G h valid gen
    refine ⟨D, (agree w h).trans enc, vd, wd, bd.trans ?_⟩
    have hn : Nat.log 2 w.length ≤ G.size := by
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [← gen, pow_succ]
      have hp := wordBound G
      have pos : 0 < 2 ^ G.size := by positivity
      omega
    rw [Nat.add_mul, Nat.add_mul]
    have hb := Nat.mul_le_mul_left B hn
    omega
  · have cut := Nat.le_of_not_gt h
    obtain ⟨D, enc, vd, wd, bd⟩ := small w cut
    refine ⟨D, enc, vd, wd, bd.trans ?_⟩
    by_cases z : G.size = 0
    · rw [← gen, zeroWord G z]
      exact Nat.zero_le _
    · have hpos : 1 ≤ G.size := by omega
      calc
        w.length ≤ N := cut
        _ = N * 1 := by simp
        _ ≤ (A + B + N) * G.size := Nat.mul_le_mul (by omega) hpos

end OMA.R_g_smallest_grammar_constant_R1
