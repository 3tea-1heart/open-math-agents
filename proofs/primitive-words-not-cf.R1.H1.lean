import OMAReductions.R_primitive_words_not_cf_R1

-- Step primitive-words-not-cf.R1.H1: hypothesis H1 of reduction primitive-words-not-cf.R1
-- Credit: @qwe75983 with OpenAI Codex

/-!
Use fragments of rule outputs as finitely many labels. Interpret a symbol by
its terminal yields, keeping only words that already admit the required split
when long enough. This interpretation is closed backwards under rewriting.
It handles empty yields without requiring a normal form for the grammar.
-/

namespace OMA.BinaryYields

open scoped Classical
open ContextFreeGrammar

variable (g : ContextFreeGrammar Bool)

private abbrev Form := List (Symbol Bool g.NT)

private def words (s : Form g) : Language Bool :=
  {w | g.Derives s (w.map Symbol.terminal)}

private theorem joinWords {s t : Form g} {u v : List Bool}
    (hu : u ∈ words g s) (hv : v ∈ words g t) : u ++ v ∈ words g (s ++ t) := by
  change g.Derives s (u.map Symbol.terminal) at hu
  change g.Derives t (v.map Symbol.terminal) at hv
  change g.Derives _ ((u ++ v).map Symbol.terminal)
  rw [List.map_append]
  exact (hu.append_right t).trans (hv.append_left _)

private noncomputable def roots : Finset (Form g) :=
  insert [Symbol.nonterminal g.initial] (g.rules.image ContextFreeRule.output)

private noncomputable def labels : Finset (Form g) :=
  (roots g).biUnion fun s => s.sublists.toFinset

private theorem named {s : Form g} (h : s ∈ roots g) : s ∈ labels g :=
  Finset.mem_biUnion.mpr ⟨s, h, List.mem_toFinset.mpr (List.mem_sublists.mpr (List.Sublist.refl _))⟩

private theorem smaller {s t : Form g} (ht : t ∈ labels g) (h : List.Sublist s t) :
    s ∈ labels g := by
  obtain ⟨r, hr, htr⟩ := Finset.mem_biUnion.mp ht
  exact Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr
    (List.mem_sublists.mpr (h.trans (List.mem_sublists.mp (List.mem_toFinset.mp htr))))⟩

private def checked (s : Form g) : Language Bool :=
  {w | w ∈ words g s ∧ (2 ≤ w.length →
    ∃ a b : ↥(labels g), ∃ u ∈ words g a, ∃ v ∈ words g b,
      u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
      ∀ x ∈ words g a, ∀ y ∈ words g b, x ++ y ∈ words g s)}

private theorem liftChecked {s t : Form g} (h : words g s ≤ words g t) :
    checked g s ≤ checked g t := by
  rintro w ⟨hw, split⟩
  refine ⟨h hw, fun len => ?_⟩
  obtain ⟨a, b, u, hu, v, hv, nu, nv, eq, all⟩ := split len
  exact ⟨a, b, u, hu, v, hv, nu, nv, eq, fun x hx y hy => h (all x hx y hy)⟩

private noncomputable def readForm (s : Form g) : Language Bool :=
  (s.map fun a => checked g [a]).prod

private theorem readChecked {s : Form g} (hs : s ∈ labels g) :
    readForm g s ≤ checked g s := by
  induction s with
  | nil =>
    intro w hw
    have he : w = [] := (Language.mem_one w).mp hw
    subst w
    exact ⟨Derives.refl _, by simp⟩
  | cons a t ih =>
    have ht := smaller g hs (List.sublist_cons_self a t)
    have ha : [a] ∈ labels g := smaller g hs (List.singleton_sublist.mpr (by simp))
    change readForm g (a :: t) ≤ checked g ([a] ++ t)
    rw [show readForm g (a :: t) = checked g [a] * readForm g t by
      simp only [readForm, List.map_cons, List.prod_cons]]
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    have hvt : v ∈ checked g t := ih ht hv
    by_cases nu : u = []
    · subst u
      exact liftChecked g (fun _ h => joinWords g hu.1 h) hvt
    by_cases nv : v = []
    · subst v
      rw [List.append_nil]
      apply liftChecked g _ hu
      intro x hx
      have he := joinWords g hx hvt.1
      rw [List.append_nil] at he
      exact he
    exact ⟨joinWords g hu.1 hvt.1, fun _ =>
      ⟨⟨[a], ha⟩, ⟨t, ht⟩, u, hu.1, v, hvt.1, nu, nv, rfl,
        fun _ hx _ hy => joinWords g hx hy⟩⟩

private theorem read_append (s t : Form g) :
    readForm g (s ++ t) = readForm g s * readForm g t := by
  simp only [readForm, List.map_append, List.prod_append]

private theorem backward {s t : Form g} (h : g.Produces s t) :
    readForm g t ≤ readForm g s := by
  obtain ⟨r, hr, rew⟩ := h
  have step : g.Produces [Symbol.nonterminal r.input] r.output :=
    ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
  have hrule : r.output ∈ labels g :=
    named g (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
  have sub : words g r.output ≤ words g [Symbol.nonterminal r.input] := by
    intro w hw
    exact step.trans_derives hw
  have single : readForm g r.output ≤ readForm g [Symbol.nonterminal r.input] := by
    rw [show readForm g [Symbol.nonterminal r.input] = checked g [Symbol.nonterminal r.input]
      by simp [readForm]]
    exact (readChecked g hrule).trans (liftChecked g sub)
  obtain ⟨p, q, rfl, rfl⟩ := rew.exists_parts
  simp only [read_append]
  exact mul_le_mul' (mul_le_mul' le_rfl single) le_rfl

private theorem backwards {s t : Form g} (h : g.Derives s t) :
    readForm g t ≤ readForm g s := by
  induction h with
  | refl => exact le_rfl
  | tail _ last ih => exact (backward g last).trans ih

private theorem terminals (w : List Bool) :
    w ∈ readForm g (w.map Symbol.terminal) := by
  induction w with
  | nil => exact Language.nil_mem_one
  | cons a t ih =>
    have h : [a] ∈ checked g [Symbol.terminal a] := ⟨Derives.refl _, by simp⟩
    simp only [List.map_cons, readForm, List.prod_cons]
    exact Language.append_mem_mul h ih

private theorem complete {s : Form g} (hs : s ∈ labels g)
    (w : List Bool) (hw : w ∈ words g s) : w ∈ checked g s :=
  readChecked g hs (backwards g hw (terminals g w))

end OMA.BinaryYields

open OMA.BinaryYields

theorem OMA.solution : OMA.R_primitive_words_not_cf_R1.H1 := by
  classical
  rintro _ _ ⟨g, rfl⟩
  let start : ↥(labels g) :=
    ⟨[Symbol.nonterminal g.initial], named g (Finset.mem_insert_self _ _)⟩
  let e := Fintype.equivFin ↥(labels g)
  refine ⟨_, e start, fun i => words g (e.symm i), ?_, ?_⟩
  · change words g (e.symm (e start)) = g.language
    rw [e.symm_apply_apply]
    rfl
  intro i w hw len
  obtain ⟨a, b, u, hu, v, hv, nu, nv, eq, all⟩ :=
    (complete g (e.symm i).property w hw).2 len
  refine ⟨e a, e b, u, ?_, v, ?_, nu, nv, eq, ?_⟩
  · simpa only [Equiv.symm_apply_apply] using hu
  · simpa only [Equiv.symm_apply_apply] using hv
  · simpa only [Equiv.symm_apply_apply] using all
