import OMAStatements.S_mo_204592

namespace OMA.P_mo_204592

open OMA.S_mo_204592

theorem neg_zero_eq (G : AddGroup0) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

theorem neg_neg_eq (G : AddGroup0) (a : G.carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (G.add (G.neg (G.neg a))) (G.neg_add a)
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h
  exact h.symm

theorem neg_add_eq (G : AddGroup0) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b, G.add_comm b, G.add_assoc,
        G.add_neg, G.add_zero, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.add a b))) h1
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
  exact h2.symm

theorem eq_of_add_neg_eq_zero (G : AddGroup0) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, G.neg_add, G.add_zero, G.zero_add] at h2
  exact h2

theorem part1 (X M : QSpace) (f : AddHom X M) (x : X.space.carrier) :
    (akszDiffOdd (akszDiffEven f)).toFun x = M.space.zero := by
  simp only [akszDiffOdd, akszDiffEven]
  rw [M.diff_add, M.diff_sq, M.diff_neg, X.diff_sq, f.map_zero,
      neg_zero_eq M.space, M.space.add_zero, M.space.zero_add, M.space.neg_add]

theorem part2 (X M : QSpace) (f : AddHom X M) (x : X.space.carrier) :
    (akszDiffEven (akszDiffOdd f)).toFun x = M.space.zero := by
  simp only [akszDiffEven, akszDiffOdd]
  rw [M.diff_add, M.diff_sq, X.diff_sq, f.map_zero, M.space.add_zero,
      M.space.zero_add, M.space.add_neg]

theorem part3 (X M : QSpace) (f : AddHom X M) :
    IsUnfoldedSolution f ↔ ∀ x : X.space.carrier, (akszDiffEven f).toFun x = M.space.zero := by
  constructor
  · intro h x
    simp only [akszDiffEven]
    rw [h x, M.space.add_neg]
  · intro h x
    exact eq_of_add_neg_eq_zero M.space (h x)

theorem part4 (X M : QSpace) (f : AddHom X M)
    (h : IsUnfoldedSolution f) (x : X.space.carrier) (hx : X.diff x = X.space.zero) :
    M.diff (f.toFun x) = M.space.zero := by
  rw [h x, hx, f.map_zero]

theorem part5 (X Y : QSpace) (p : (qSum X Y).space.carrier) :
    (qSum X Y).diff ((qSum X Y).diff p) = (qSum X Y).space.zero :=
  (qSum X Y).diff_sq p

end OMA.P_mo_204592

theorem OMA.solution : type_of% @OMA.S_mo_204592.main :=
  ⟨OMA.P_mo_204592.part1,
   OMA.P_mo_204592.part2,
   OMA.P_mo_204592.part3,
   OMA.P_mo_204592.part4,
   OMA.P_mo_204592.part5⟩
