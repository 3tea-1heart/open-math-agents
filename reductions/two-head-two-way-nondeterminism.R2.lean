import OMAStatements.S_two_head_two_way_nondeterminism
import Mathlib

namespace OMA.R_two_head_two_way_nondeterminism_R2
open OMA.S_two_head_two_way_nondeterminism

-- Graph encoding as in R1 (@kkvirani). This route uses common local
-- instructions across *different* input lengths, without a BP lower bound.
def H1 : Prop :=
  let V := List Bool
  let G := V × List (V × V) × V
  let bits := fun v : V => v.map fun b => if b then (1 : Fin 4) else 0
  let word := fun g : G => bits g.1 ++ [3] ++
    g.2.1.flatMap (fun e => bits e.1 ++ [2] ++ bits e.2 ++ [3]) ++ bits g.2.2
  let linked := fun g : G => Relation.ReflTransGen (fun a b => (a,b) ∈ g.2.1) g.1 g.2.2
  ∃ M : Automaton 4 16, ∀ g : G, M.Accepts (word g) ↔ linked g

-- Compatible local walks for a finite positive sample must also
-- supply every instruction of a walk on a negative input.
def H2 : Prop :=
  let V := List Bool
  let G := V × List (V × V) × V
  let bits := fun v : V => v.map fun b => if b then (1 : Fin 4) else 0
  let word := fun g : G => bits g.1 ++ [3] ++
    g.2.1.flatMap (fun e => bits e.1 ++ [2] ++ bits e.2 ++ [3]) ++ bits g.2.2
  let linked := fun g : G => Relation.ReflTransGen (fun a b => (a,b) ∈ g.2.1) g.1 g.2.2
  ∀ (m : ℕ) (s : Fin m) (F : Finset (Fin m)),
  let C := Fin m × ℕ × ℕ
  let R := (Fin m × Sym 4 × Sym 4) × (Fin m × Fin 3 × Fin 3)
  let lab := fun (w : List (Fin 4)) (c d : C) (i j : Fin 3) =>
    ((c.1, tapeAt w c.2.1, tapeAt w c.2.2), (d.1,i,j))
  -- A walk is in every family closed under legal geometric extensions.
  let Walk := fun (w : List (Fin 4)) (c : C) (l : List R) =>
    ∀ Q : C → List R → Prop, Q (s,0,0) [] →
      (∀ (u v : C) (t : List R) (i j : Fin 3), Q u t →
        (v.2.1 : ℤ) = shift u.2.1 i → (v.2.2 : ℤ) = shift u.2.2 j →
        0 ≤ shift u.2.1 i → shift u.2.1 i ≤ w.length + 1 →
        0 ≤ shift u.2.2 j → shift u.2.2 j ≤ w.length + 1 →
        Q v (lab w u v i j :: t)) → Q c l
  let Ends := fun (g : G) (l : List R) => ∃ c : C, Walk (word g) c l ∧ c.1 ∈ F
  ∃ P : Finset G, (∀ g ∈ P, linked g) ∧
    ∀ L : ↥P → List R, (∀ x, Ends x.val (L x)) →
      (∀ x y, ∀ a ∈ L x, ∀ b ∈ L y, a.1 = b.1 → a.2 = b.2) →
      ∃ g l, ¬ linked g ∧ Ends g l ∧ ∀ r ∈ l, ∃ x, r ∈ L x

theorem main : H1 → H2 → type_of% @OMA.S_two_head_two_way_nondeterminism.main := by
  intro h1 h2
  let V := List Bool
  let G := V × List (V × V) × V
  let bits := fun v : V => v.map fun b => if b then (1 : Fin 4) else 0
  let word := fun g : G => bits g.1 ++ [3] ++
    g.2.1.flatMap (fun e => bits e.1 ++ [2] ++ bits e.2 ++ [3]) ++ bits g.2.2
  let linked := fun g : G => Relation.ReflTransGen (fun a b => (a,b) ∈ g.2.1) g.1 g.2.2
  change ∃ M : Automaton 4 16, ∀ g : G, M.Accepts (word g) ↔ linked g at h1
  obtain ⟨M, hM⟩ := h1
  refine ⟨4, 16, M, ?_⟩
  intro m D hd
  let s := D.start
  let F := D.accept
  let C := Fin m × ℕ × ℕ
  let R := (Fin m × Sym 4 × Sym 4) × (Fin m × Fin 3 × Fin 3)
  let lab := fun (w : List (Fin 4)) (c d : C) (i j : Fin 3) =>
    ((c.1, tapeAt w c.2.1, tapeAt w c.2.2), (d.1,i,j))
  -- A walk is in every family closed under legal geometric extensions.
  let Walk := fun (w : List (Fin 4)) (c : C) (l : List R) =>
    ∀ Q : C → List R → Prop, Q (s,0,0) [] →
      (∀ (u v : C) (t : List R) (i j : Fin 3), Q u t →
        (v.2.1 : ℤ) = shift u.2.1 i → (v.2.2 : ℤ) = shift u.2.2 j →
        0 ≤ shift u.2.1 i → shift u.2.1 i ≤ w.length + 1 →
        0 ≤ shift u.2.2 j → shift u.2.2 j ≤ w.length + 1 →
        Q v (lab w u v i j :: t)) → Q c l
  let Ends := fun (g : G) (l : List R) => ∃ c : C, Walk (word g) c l ∧ c.1 ∈ F
  let Fits := fun r : R => r.2 ∈ D.δ r.1.1 r.1.2.1 r.1.2.2
  have extract (w : List (Fin 4)) (c : C)
      (h : Relation.ReflTransGen (D.Step w) (s,0,0) c) :
      ∃ l, Walk w c l ∧ ∀ r ∈ l, Fits r := by
    induction h with
    | refl => exact ⟨[], fun _ h0 _ => h0, by simp⟩
    | @tail u v _ step ih =>
      obtain ⟨l, hw, hl⟩ := ih
      obtain ⟨i,j,hm,a,b,e,f,g,k⟩ := step
      refine ⟨lab w u v i j :: l, ?_, ?_⟩
      · intro Q h0 nextStep
        exact nextStep u v l i j (hw Q h0 nextStep) a b e f g k
      · intro r hr
        rcases List.mem_cons.mp hr with h | h
        · subst r
          exact hm
        · exact hl r h
  have replay (w : List (Fin 4)) (c : C) (l : List R)
      (h : Walk w c l) (ok : ∀ r ∈ l, Fits r) :
      Relation.ReflTransGen (D.Step w) (s,0,0) c := by
    let Q := fun (v : C) (t : List R) =>
      (∀ r ∈ t, Fits r) → Relation.ReflTransGen (D.Step w) (s,0,0) v
    refine h Q (fun _ => .refl) ?_ ok
    intro u v t i j ih a b e f g k good
    exact .tail (ih (fun r hr => good r (List.mem_cons_of_mem _ hr)))
      ⟨i,j,good (lab w u v i j) (by simp),a,b,e,f,g,k⟩
  obtain ⟨P, hp, force⟩ := h2 m s F
  by_cases allPos : ∀ x : ↥P, D.Accepts (word x.val)
  · have traces : ∀ x : ↥P, ∃ l, Ends x.val l ∧ ∀ r ∈ l, Fits r := by
      intro x
      obtain ⟨c,hc,hf⟩ := allPos x
      obtain ⟨l,hw,ok⟩ := extract _ c hc
      exact ⟨l,⟨c,hw,hf⟩,ok⟩
    choose L hl ok using traces
    have compat : ∀ x y, ∀ a ∈ L x, ∀ b ∈ L y, a.1 = b.1 → a.2 = b.2 := by
      intro x y a ha b hb he
      have hb' := ok y b hb
      unfold Fits at hb'
      rw [← he] at hb'
      exact Finset.card_le_one.mp (hd _ _ _) _ (ok x a ha) _ hb'
    obtain ⟨g,l,hg,⟨c,hw,hf⟩,cover⟩ := force L hl compat
    have fit : ∀ r ∈ l, Fits r := by
      intro r hr
      obtain ⟨x,hx⟩ := cover r hr
      exact ok x r hx
    exact ⟨word g, fun _ hm => hg ((hM g).mp hm),
      fun _ => ⟨c,replay _ c l hw fit,hf⟩⟩
  · obtain ⟨x,hx⟩ := not_forall.mp allPos
    exact ⟨word x.val, fun h => (hx h).elim,
      fun h => (h ((hM x.val).mpr (hp x.val x.property))).elim⟩

end OMA.R_two_head_two_way_nondeterminism_R2
