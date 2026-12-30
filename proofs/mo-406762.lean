import OMAStatements.S_mo_406762

open OMA.S_mo_406762

-- Evaluate coefficient lists by Horner's rule. Multiplication by a
-- content factor shifts the coefficients and adds a scaled copy.
def ev (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + x * ev x p

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

lemma ev_plus (x : ℤ) (p q) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q <;> cases q <;> simp [plus, ev, *]; ring

def terms (d : ℤ) : List ℤ → List ℤ
  | [] => [d]
  | c :: cs => plus (0 :: terms d cs) ((terms d cs).map (c * ·))

lemma ev_terms (x d : ℤ) (cs) :
    ev x (terms d cs) = d * (cs.map (x + ·)).prod := by
  have scale (c : ℤ) (p : List ℤ) : ev x (p.map (c * ·)) = c * ev x p := by
    induction p <;> simp [ev, *]; ring
  induction cs <;> simp [terms, ev_plus, ev, *]; ring

def total : List (List ℕ) → List ℤ
  | [] => []
  | t :: ts => plus (terms ((dim t : ℤ)^2) (contents t)) (total ts)

theorem OMA.solution : type_of% @OMA.S_mo_406762.main := by
  intro r hr N
  have evalSum (ts : List (List ℕ)) : ev N (total ts) =
      (ts.map (fun t => (dim t : ℤ)^2 * ((contents t).map (N + ·)).prod)).sum := by
    induction ts <;> simp [total, ev, ev_plus, ev_terms, *]
  have mono (i : ℕ) (d : ℤ) : ev N (List.replicate i 0 ++ [d]) = d * N^i := by
    induction i <;> simp [List.replicate_succ, ev, *, pow_succ]; ring
  have h : ∀ i ≤ 10, total (partitions i) = List.replicate i 0 ++ [(i.factorial : ℤ)] := by
    decide +kernel
  rw [← evalSum, h r hr, mono]
