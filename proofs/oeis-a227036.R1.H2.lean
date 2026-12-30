import OMAReductions.R_oeis_a227036_R1

/-!
# Proof of `oeis-a227036.R1.H2`

Davis-Knuth subdivision. `dragonTurns (n + 1)` is obtained from `dragonTurns n` by
inserting alternating turns (`I`). Correspondingly every edge `e` of level `n` is replaced
by the two edges `c e` of level `n + 1`; these pairs are disjoint for different `e`.
-/

-- Step oeis-a227036.R1.H2: hypothesis H2 of reduction oeis-a227036.R1
-- Credit: @tomduenas

namespace DragonNodupProof

open OMA.S_oeis_a227036

def I : Bool → List Bool → List Bool
  | b, [] => [b]
  | b, t :: s => b :: t :: I (!b) s

lemma app (y : Bool) (m : List Bool) : ∀ l b,
    I b (l ++ y :: m) = I b l ++ y :: I (not^[l.length] !b) m
  | [], _ => rfl
  | x :: l, b => congrArg (b :: x :: ·) (app y m l _)

lemma fold : ∀ l b, I b (l ++ [true] ++ l.reverse.map (! ·)) =
    I b l ++ [true] ++ (I b l).reverse.map (! ·)
  | [], _ => rfl
  | x :: l, b => by
    have h := app (!x) [] (l ++ [true] ++ l.reverse.map (! ·)) (!b)
    rw [fold l] at h
    simp [I, Function.iterate_add_apply,
      Function.LeftInverse.iterate Bool.not_not l.length _] at h ⊢
    exact h

lemma D : ∀ n, dragonTurns (n + 1) = I true (dragonTurns n)
  | 0 => rfl
  | n + 1 => (congrArg (fun l => l ++ [true] ++ l.reverse.map (! ·)) (D n)).trans (fold _ _).symm

def c : GridEdge → List GridEdge
  | .horiz u v => [.horiz (u - v) (u + v + (u + v) % 2), .vert (u - v + 1 - (u + v) % 2) (u + v)]
  | .vert u v => [.horiz (u - v - 1) (u + v + 1 - (u + v) % 2), .vert (u - v - (u + v) % 2) (u + v)]

lemma cu (e e' f : GridEdge) (h : f ∈ c e) (h' : f ∈ c e') : e = e' := by
  cases e <;> cases e' <;> cases f <;> simp [c] at h h' ⊢ <;> omega

lemma tr (s : List Bool) : ∀ p d : ℤ × ℤ, d ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (-1, 0), (0, -1)] →
    (p.1 + p.2) % 2 = d.2 % 2 →
    traceEdges (p.1 - p.2, p.1 + p.2) (d.1 - d.2, 0) (I (d.2 == 0) s) =
      (traceEdges p d s).flatMap c := by
  induction s with
  | nil =>
    intro p d hd hp
    fin_cases hd <;> simp [I, traceEdges, stepEdge, c] at hp ⊢ <;> omega
  | cons t s ih =>
    intro p d hd hp
    simp only [I, traceEdges, List.flatMap_cons]
    rw [← ih _ _ ?_ ?_]
    all_goals fin_cases hd <;> cases t <;> simp [stepEdge, c] at hp ⊢ <;> ring_nf <;> (try simp) <;> omega

end DragonNodupProof

theorem OMA.solution : OMA.R_oeis_a227036_R1.H2 := by
  intro n
  induction n with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    rw [DragonNodupProof.D]
    exact (congrArg List.Nodup (DragonNodupProof.tr _ (0, 0) (1, 0) (by simp) rfl)).mpr
      (List.nodup_flatMap.2 ⟨fun e _ => by cases e <;> simp [DragonNodupProof.c],
        ih.imp fun h f hf hf' => h (DragonNodupProof.cu _ _ f hf hf')⟩)
