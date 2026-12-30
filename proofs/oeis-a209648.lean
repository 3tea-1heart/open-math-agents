import OMAStatements.S_oeis_a209648
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open OMA.S_oeis_a209648 PowerSeries

def rs := rows 6 1 4
def L : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,r => ((below rs r).map (L n)).sum

lemma num (n) : a (n+1) = 22 * (L n 63 : ℤ) := by
  have size (h) : ∀ r, (tails rs h r).length = L h r := by
    induction h with
    | zero => intro r; rfl
    | succ h ih => intro r; simp only [tails,L,List.length_flatMap,List.length_map,ih]
  change ((rs.flatMap fun r => (tails rs n 63).map (r :: ·)).length : ℤ) = _
  simp only [List.length_flatMap,List.length_map,size,List.map_const',List.sum_replicate,
    show rs.length = 22 by decide +kernel]
  norm_num

-- Fifth differences vanish at height zero for every allowed row.
-- Extending by one row just sums such differences.
abbrev ok (n : ℕ) (f : ℕ → ℕ) :=
  f (n+5) + 10*f (n+3) + 5*f (n+1) = 5*f (n+4) + 10*f (n+2) + f n

lemma stable (n) : ∀ r ∈ rs, ok n (fun i => L i r) := by
  induction n with
  | zero =>
    have h : rs.all (fun r => decide (ok 0 (fun i => L i r))) = true := by decide +kernel
    simpa using List.all_eq_true.mp h
  | succ n ih =>
    have s (l : List ℕ) (p : ∀ x ∈ l, x ∈ rs) : ok n (fun i => (l.map (L i)).sum) := by
      induction l with
      | nil => simp [ok]
      | cons x l hl =>
        have u := ih x (p x (by simp))
        have v := hl fun y hy => p y (by simp [hy])
        simp only [ok,List.map_cons,List.sum_cons] at u v ⊢
        omega
    intro r _
    exact s (below rs r) fun x hx => (List.mem_filter.mp hx).1

lemma recurrence (n : ℕ) : a (n+6) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) -
    5*a (n+2) + a (n+1) := by
  have h := stable n 63 (by decide +kernel)
  simp only [ok] at h
  rw [num (n+5),num (n+4),num (n+3),num (n+2),num (n+1),num n]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a209648.main := by
  refine ⟨?_,recurrence⟩
  have ini : a 1 = 22 ∧ a 2 = 484 ∧ a 3 = 2354 ∧ a 4 = 7128 ∧ a 5 = 16830 := by
    rw [num 0,num 1,num 2,num 3,num 4]
    decide +kernel
  obtain ⟨h1,h2,h3,h4,h5⟩ := ini
  have p : mk a * (1-X)^5 = mk a - C 5*(mk a*X^1) + C 10*(mk a*X^2)
      - C 10*(mk a*X^3) + C 5*(mk a*X^4) - mk a*X^5 := by
    simp only [map_ofNat]; ring
  have q : (22 * X * (1 + 17*X + 7*X^2 - X^3) : ℤ⟦X⟧) = C 22*X^1 + C 374*X^2 + C 154*X^3 - C 22*X^4 := by
    simp only [map_ofNat]; ring
  rw [p,q]
  ext n
  simp only [map_add,map_sub,coeff_C,coeff_C_mul,coeff_mul_X_pow',coeff_mk]
  obtain _|_|_|_|_|_|j := n
  all_goals first
    | norm_num [show a 0 = 0 from rfl,h1,h2,h3,h4,h5]; done
    | simp; rw [recurrence j]; ring
