import OMAStatements.S_wp_gan_gross_prasad_conjecture

namespace OMA.S_wp_gan_gross_prasad_conjecture

/-- Standard basis vector `e_i : Fin r → Bool`. -/
private def basis {r : Nat} (i : Fin r) : Fin r → Bool :=
  fun j => decide (j = i)

/-- Fold over a list multiplying by `-1` at each step equals `(-1)^length`. -/
private lemma foldl_neg_eq {α : Type} (l : List α) (init : Int) :
    l.foldl (fun acc _ => -acc) init = init * (-1 : Int) ^ l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    rw [Int.pow_succ, Int.mul_comm ((-1 : Int) ^ rest.length) (-1), ← Int.mul_assoc]
    simp

/-- `signChar s a` expressed as a product over a list of indices. -/
private def signProd {r : Nat} (s a : Fin r → Bool) (l : List (Fin r)) : Int :=
  (l.filter (fun i => s i && a i)).foldl (fun acc _ => -acc) 1

private lemma signProd_nil {r : Nat} (s a : Fin r → Bool) :
    signProd s a [] = 1 := rfl

private lemma signProd_cons {r : Nat} (s a : Fin r → Bool) (i : Fin r) (l : List (Fin r)) :
    signProd s a (i :: l) = (if s i && a i then -1 else 1) * signProd s a l := by
  simp only [signProd, List.filter_cons]
  split
  · rw [foldl_neg_eq, foldl_neg_eq]
    simp [Int.pow_succ, Int.mul_comm]
  · simp

private lemma signChar_basis {r : Nat} (s : Fin r → Bool) (i : Fin r) :
    signChar s (basis i) = if s i then -1 else 1 := by
  have hmem : ∀ (l : List (Fin r)), l.Nodup →
      signProd s (basis i) l = if i ∈ l ∧ s i then -1 else 1 := by
    intro l hnd
    induction l with
    | nil => simp [signProd_nil]
    | cons j rest ih =>
      rw [signProd_cons, ih (List.nodup_cons.mp hnd).2]
      by_cases hji : j = i
      · subst hji
        have hnot : j ∉ rest := (List.nodup_cons.mp hnd).1
        simp [basis, hnot]
      · have hne : decide (j = i) = false := by simp [hji]
        simp [basis, hne, Ne.symm hji]
  have h := hmem (List.finRange r) (List.nodup_finRange r)
  simp [List.mem_finRange] at h
  exact h

/-- Truncation of a vector to the indices in a list `l`. -/
private def maskVec {r : Nat} (a : Fin r → Bool) (l : List (Fin r)) : Fin r → Bool :=
  fun j => if j ∈ l then a j else false

private lemma maskVec_nil {r : Nat} (a : Fin r → Bool) :
    maskVec a [] = fun _ => false := by
  funext j; simp [maskVec]

private lemma maskVec_cons_eq {r : Nat} (a : Fin r → Bool) (i : Fin r) (l : List (Fin r))
    (hnot : i ∉ l) :
    maskVec a (i :: l) = xorVec (if a i then basis i else fun _ => false) (maskVec a l) := by
  funext j
  simp only [maskVec, xorVec, List.mem_cons]
  by_cases hji : j = i
  · subst hji
    simp [hnot]
    cases a j <;> simp [basis]
  · simp [hji]
    cases a i <;> simp [basis, hji]

private lemma signProd_eq_eps_mask {r : Nat} (eps : (Fin r → Bool) → Int)
    (h0 : eps (fun _ => false) = 1)
    (hmul : ∀ a b, eps (xorVec a b) = eps a * eps b)
    (s : Fin r → Bool)
    (hs : ∀ i : Fin r, (if s i then (-1 : Int) else 1) = eps (basis i))
    (a : Fin r → Bool) (l : List (Fin r)) (hnd : l.Nodup) :
    signProd s a l = eps (maskVec a l) := by
  induction l with
  | nil =>
    rw [signProd_nil, maskVec_nil, h0]
  | cons i rest ih =>
    have ⟨hnot, hnd_rest⟩ := List.nodup_cons.mp hnd
    rw [signProd_cons, ih hnd_rest, maskVec_cons_eq a i rest hnot, hmul]
    have hhead : (if s i && a i then (-1 : Int) else 1) =
        eps (if a i then basis i else fun _ => false) := by
      cases ha : a i
      · simp [h0]
      · simp [hs i]
    rw [hhead]

end OMA.S_wp_gan_gross_prasad_conjecture

theorem OMA.solution : type_of% @OMA.S_wp_gan_gross_prasad_conjecture.main := by
  intro r eps h0 hpm hmul
  let s0 : Fin r → Bool := fun i => decide (eps (OMA.S_wp_gan_gross_prasad_conjecture.basis i) = -1)
  have hs0 : ∀ i : Fin r, (if s0 i then (-1 : Int) else 1) = eps (OMA.S_wp_gan_gross_prasad_conjecture.basis i) := by
    intro i
    rcases hpm (OMA.S_wp_gan_gross_prasad_conjecture.basis i) with h | h <;> simp [s0, h]
  refine ⟨s0, ?_, ?_⟩
  · intro a
    have h := OMA.S_wp_gan_gross_prasad_conjecture.signProd_eq_eps_mask eps h0 hmul s0 hs0 a (List.finRange r) (List.nodup_finRange r)
    have hmask : OMA.S_wp_gan_gross_prasad_conjecture.maskVec a (List.finRange r) = a := by
      funext j; simp [OMA.S_wp_gan_gross_prasad_conjecture.maskVec, List.mem_finRange]
    rw [hmask] at h
    exact h
  · intro s hs
    funext i
    have h1 := hs (OMA.S_wp_gan_gross_prasad_conjecture.basis i)
    rw [OMA.S_wp_gan_gross_prasad_conjecture.signChar_basis] at h1
    have h2 := hs0 i
    have heq : (if s i then (-1 : Int) else 1) = (if s0 i then (-1 : Int) else 1) := h1.trans h2.symm
    cases hsi : s i <;> cases hs0i : s0 i <;> simp [hsi, hs0i] at heq ⊢
