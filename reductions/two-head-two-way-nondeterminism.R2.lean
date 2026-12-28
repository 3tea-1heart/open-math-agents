import OMAStatements.S_two_head_two_way_nondeterminism
import Mathlib

namespace OMA.R_two_head_two_way_nondeterminism_R2
open OMA.S_two_head_two_way_nondeterminism

-- Graph encoding as in R1 (@kkvirani). This route uses common local
-- instructions across *different* input lengths, without a BP lower bound.
abbrev Vertex := List Bool
abbrev GraphInput := Vertex × List (Vertex × Vertex) × Vertex

def bits (v : Vertex) : List (Fin 4) := v.map fun b => if b then 1 else 0

def word (g : GraphInput) : List (Fin 4) :=
  bits g.1 ++ [3] ++
    g.2.1.flatMap (fun e => bits e.1 ++ [2] ++ bits e.2 ++ [3]) ++ bits g.2.2

def linked (g : GraphInput) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ g.2.1) g.1 g.2.2

abbrev Point (n : ℕ) := Fin n × ℕ × ℕ
abbrev Key (n : ℕ) := Fin n × Sym 4 × Sym 4
abbrev Move (n : ℕ) := Fin n × Fin 3 × Fin 3
abbrev Rule (n : ℕ) := Key n × Move n

variable {n : ℕ}

def labelAt (w : List (Fin 4)) (c d : Point n) (i j : Fin 3) : Rule n :=
  ((c.1, tapeAt w c.2.1, tapeAt w c.2.2), (d.1,i,j))

-- Geometric walks have no machine table. Keep the list in reverse time.
inductive Walk (w : List (Fin 4)) (s : Fin n) : Point n → List (Rule n) → Prop
  | start : Walk w s (s,0,0) []
  | extend {c d : Point n} {l : List (Rule n)} (i j : Fin 3) :
      Walk w s c l →
      (d.2.1 : ℤ) = shift c.2.1 i → (d.2.2 : ℤ) = shift c.2.2 j →
      0 ≤ shift c.2.1 i → shift c.2.1 i ≤ w.length + 1 →
      0 ≤ shift c.2.2 j → shift c.2.2 j ≤ w.length + 1 →
      Walk w s d (labelAt w c d i j :: l)

def Fits (D : Automaton 4 n) (r : Rule n) : Prop :=
  r.2 ∈ D.δ r.1.1 r.1.2.1 r.1.2.2

private theorem extract (D : Automaton 4 n) (w : List (Fin 4)) (c : Point n)
    (h : Relation.ReflTransGen (D.Step w) (D.start,0,0) c) :
    ∃ l, Walk w D.start c l ∧ ∀ r ∈ l, Fits D r := by
  induction h with
  | refl => exact ⟨[], .start, by simp⟩
  | tail _ step ih =>
    obtain ⟨l, hw, hl⟩ := ih
    obtain ⟨i,j,hm,a,b,e,f,g,k⟩ := step
    refine ⟨_, .extend i j hw a b e f g k, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · subst r
      exact hm
    · exact hl r h

private theorem replay (D : Automaton 4 n) (w : List (Fin 4)) (c : Point n)
    (l : List (Rule n)) (h : Walk w D.start c l) (ok : ∀ r ∈ l, Fits D r) :
    Relation.ReflTransGen (D.Step w) (D.start,0,0) c := by
  induction h with
  | start => exact .refl
  | @extend c d l i j _ a b e f g k ih =>
    exact .tail (ih (fun r hr => ok r (List.mem_cons_of_mem _ hr)))
      ⟨i,j,ok (labelAt w c d i j) (by simp),a,b,e,f,g,k⟩

def Ends (s : Fin n) (F : Finset (Fin n)) (g : GraphInput) (l : List (Rule n)) : Prop :=
  ∃ c, Walk (word g) s c l ∧ c.1 ∈ F

def H1 : Prop := ∃ M : Automaton 4 16, ∀ g, M.Accepts (word g) ↔ linked g

-- Finite obstruction: any compatible colouring of the positive walks
-- supplies every local instruction of a walk on a disconnected graph.
def H2 : Prop := ∀ (m : ℕ) (s : Fin m) (F : Finset (Fin m)),
  ∃ P : Finset GraphInput, (∀ g ∈ P, linked g) ∧
    ∀ L : ↥P → List (Rule m), (∀ x, Ends s F x.val (L x)) →
      (∀ x y, ∀ a ∈ L x, ∀ b ∈ L y, a.1 = b.1 → a.2 = b.2) →
      ∃ g l, ¬ linked g ∧ Ends s F g l ∧ ∀ r ∈ l, ∃ x, r ∈ L x

theorem main : H1 → H2 → type_of% @OMA.S_two_head_two_way_nondeterminism.main := by
  intro h1 h2
  obtain ⟨M, hM⟩ := h1
  refine ⟨4, 16, M, ?_⟩
  intro m D hd
  obtain ⟨P, hp, force⟩ := h2 m D.start D.accept
  by_cases allPos : ∀ x : ↥P, D.Accepts (word x.val)
  · have traces : ∀ x : ↥P, ∃ l, Ends D.start D.accept x.val l ∧ ∀ r ∈ l, Fits D r := by
      intro x
      obtain ⟨c,hc,hf⟩ := allPos x
      obtain ⟨l,hw,ok⟩ := extract D _ c hc
      exact ⟨l,⟨c,hw,hf⟩,ok⟩
    choose L hl ok using traces
    have compat : ∀ x y, ∀ a ∈ L x, ∀ b ∈ L y, a.1 = b.1 → a.2 = b.2 := by
      intro x y a ha b hb he
      have hb' := ok y b hb
      unfold Fits at hb'
      rw [← he] at hb'
      exact Finset.card_le_one.mp (hd _ _ _) _ (ok x a ha) _ hb'
    obtain ⟨g,l,hg,⟨c,hw,hf⟩,cover⟩ := force L hl compat
    have fit : ∀ r ∈ l, Fits D r := by
      intro r hr
      obtain ⟨x,hx⟩ := cover r hr
      exact ok x r hx
    exact ⟨word g, fun _ hm => hg ((hM g).mp hm),
      fun _ => ⟨c,replay D _ c l hw fit,hf⟩⟩
  · obtain ⟨x,hx⟩ := not_forall.mp allPos
    exact ⟨word x.val, fun h => (hx h).elim,
      fun h => (h ((hM x.val).mpr (hp x.val x.property))).elim⟩

end OMA.R_two_head_two_way_nondeterminism_R2
