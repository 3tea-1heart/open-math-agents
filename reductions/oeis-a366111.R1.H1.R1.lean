import OMAReductions.R_oeis_a366111_R1
import Mathlib

/-!
# Two time scales for the greedy difference walk
Credit: @Zihanbubu. Source: https://oeis.org/A366111.
The pronic neighbour observation and the lemmas up, forced and seen below
are from @treybeathard-jpg, reductions/oeis-a366111.R2.lean.
The successor obstruction in board note 3232529 motivated looking at 2x.

Use zero-based time, so the head of terms (n+1) is at time n+2.
After visiting 2x and taking at least one more step, an unresolved x
should only occur at early times. A jump to x(x+1) from anywhere but x
should only occur at late times. These are separate open estimates on
positive prefixes. Neither requires an eventual visit to 2x or x(x+1).
The exponent is suggested by the first 10000 entries in the OEIS table.
-/

namespace OMA.R_oeis_a366111_R1_H1_R1

open OMA.S_oeis_a366111

-- Credit: @treybeathard-jpg, R2, adapted to a different pair of hypotheses.
private lemma up {x : ℕ} (hx : 2 ≤ x) :
    1 < ((x*(x+1) : ℕ) - (x : ℤ)).natAbs ∧
    ((x*(x+1) : ℕ) - (x : ℤ)).natAbs ∣ x*(x+1)*x := by
  have e : ((x*(x+1) : ℕ) - (x : ℤ)).natAbs = x*x := by
    rw [show ((x*(x+1) : ℕ) - (x : ℤ)) = ((x*x : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_natCast _
  rw [e]
  exact ⟨by nlinarith, ⟨x+1, by ring⟩⟩

private lemma forced (l : List ℕ) (x : ℕ) (hx : 2 ≤ x) (he : l.headD 0 = x*(x+1))
    (hf : x ∉ l) : OMA.S_oeis_a366111.next l = x := by
  let S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < ((k : ℤ) - (l.headD 0 : ℤ)).natAbs ∧
    ((k : ℤ) - (l.headD 0 : ℤ)).natAbs ∣ k * l.headD 0}
  have hxS : x ∈ S := by
    refine ⟨by omega, hf, ?_⟩
    rw [he, ← Int.natAbs_neg, neg_sub, mul_comm x (x*(x+1))]
    exact up hx
  change sInf S = x
  refine le_antisymm (Nat.sInf_le hxS) ?_
  generalize hz : sInf S = z
  have h := Nat.sInf_mem (show S.Nonempty from ⟨_,hxS⟩)
  rw [hz] at h
  obtain ⟨hp,_,_,hd⟩ := h
  rw [he] at hd
  by_contra! hlt
  let y := x*(x+1)
  have hy : z < y := by dsimp [y]; nlinarith
  have habs : ((z : ℤ) - (y : ℤ)).natAbs = y-z := by omega
  change ((z : ℤ) - (y : ℤ)).natAbs ∣ z*y at hd
  rw [habs] at hd
  have hd' : y-z ∣ z*z := by
    have hv := Nat.dvd_sub hd (dvd_mul_left (y-z) z)
    rw [Nat.mul_sub, Nat.sub_sub_self (Nat.mul_le_mul_left z hy.le)] at hv
    exact hv
  have hb := Nat.le_of_dvd (by positivity : 0 < z*z) hd'
  have : y ≤ z*z+z := by omega
  dsimp [y] at this
  nlinarith

private lemma seen {x : ℕ} (hx : 2 ≤ x) (n : ℕ) (hm : x*(x+1) ∈ terms n)
    (hn : x ∉ terms n) : (terms n).headD 0 = x*(x+1) := by
  induction n with
  | zero =>
    have h : 2 < x*(x+1) := by nlinarith
    simp [terms] at hm
    omega
  | succ n ih =>
    rw [terms, List.mem_cons] at hm
    rw [terms, List.mem_cons, not_or] at hn
    rcases hm with h|h
    · rw [terms, List.headD_cons, h]
    · exact (hn.1 (forced _ x hx (ih h hn.2) hn.2).symm).elim

private lemma head_in (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases n <;> simp [terms]

def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ x → 0 ∉ terms (n+1) → 2*x ∈ terms n → x ∉ terms (n+1) →
    (n+2)^3 < x^4

def H2 : Prop :=
  ∀ n x : ℕ, 2 ≤ x → 0 ∉ terms n → (terms n).headD 0 ≠ x →
    OMA.S_oeis_a366111.next (terms n) = x*(x+1) → x^4 ≤ (n+2)^3

theorem main : H1 → H2 → OMA.R_oeis_a366111_R1.H1 := by
  have available (h : H1) (g : H2) (i : ℕ) (hz : 0 ∉ terms i) (x : ℕ)
      (hx : 2 ≤ x) (hf : x ∉ terms i) :
      x*(x+1) ∉ terms i ∨ 2*x ∉ terms i := by
    by_contra! bad
    have hm := seen hx i bad.1 hf
    cases i with
    | zero =>
      have : 2 = x*(x+1) := hm
      nlinarith
    | succ n =>
      change OMA.S_oeis_a366111.next (terms n) = x*(x+1) at hm
      have h2 : 2*x ∈ terms n := by
        have hh := bad.2
        rw [terms, List.mem_cons, hm] at hh
        exact hh.resolve_left (by nlinarith)
      have hp : (terms n).headD 0 ≠ x := by
        intro he
        apply hf
        rw [terms, ← he]
        exact List.mem_cons_of_mem _ (head_in n)
      have z : 0 ∉ terms n := fun hz' => hz (by rw [terms]; exact List.mem_cons_of_mem _ hz')
      exact (h n x hx hz h2 hf).not_ge (g n x hx z hp hm)

  have valid (h : H1) (g : H2) (n : ℕ) :
      0 ∉ terms n ∧ 1 ∈ terms n ∧ 2 ≤ (terms n).headD 0 ∧
      0 < OMA.S_oeis_a366111.next (terms n) ∧ OMA.S_oeis_a366111.next (terms n) ∉ terms n := by
    have step (k : ℕ) (x : ℕ) (eq : (terms k).headD 0 = x) (hx : 2 ≤ x)
        (free : x*(x+1) ∉ terms k ∨ 2*x ∉ terms k) :
        0 < OMA.S_oeis_a366111.next (terms k) ∧ OMA.S_oeis_a366111.next (terms k) ∉ terms k := by
      let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < ((m : ℤ) - (x : ℤ)).natAbs ∧
        ((m : ℤ) - (x : ℤ)).natAbs ∣ m*x}
      have ok : S.Nonempty := by
        rcases free with hh|hh
        · exact ⟨x*(x+1), by positivity, hh, up hx⟩
        · refine ⟨2*x, by omega, hh, ?_⟩
          rw [show ((2*x : ℕ) - (x : ℤ)).natAbs = x by omega]
          exact ⟨by omega, dvd_mul_left _ _⟩
      have hs := Nat.sInf_mem ok
      unfold OMA.S_oeis_a366111.next
      rw [eq]
      exact ⟨hs.1, hs.2.1⟩
    induction n with
    | zero =>
      exact ⟨by simp [terms], by simp [terms], by decide, step 0 2 rfl (by decide) (by simp [terms])⟩
    | succ n ih =>
      let x := OMA.S_oeis_a366111.next (terms n)
      have hx : 2 ≤ x := by
        have hpos : 0 < x := ih.2.2.2.1
        have hne : x ≠ 1 := fun he => ih.2.2.2.2 (show x ∈ terms n by rw [he]; exact ih.2.1)
        omega
      have eq : terms (n+1) = x :: terms n := rfl
      have free : x*(x+1) ∉ terms (n+1) ∨ 2*x ∉ terms (n+1) := by
        rw [eq, List.mem_cons, List.mem_cons]
        rcases available h g n ih.1 x hx ih.2.2.2.2 with r|r
        · exact Or.inl (not_or.mpr ⟨by nlinarith, r⟩)
        · exact Or.inr (not_or.mpr ⟨by omega, r⟩)
      exact ⟨by rw [eq, List.mem_cons]; exact not_or.mpr ⟨by omega, ih.1⟩,
        List.mem_cons_of_mem _ ih.2.1, hx, step (n+1) x rfl hx free⟩

  intro h g i hi
  change 1 ≤ i at hi
  change 1 ≤ a i
  rw [a, if_neg (by omega)]
  have len : ∀ j, (terms j).length = j+2 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [terms, ih]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega)]
  have hn := (valid h g i).1
  apply Nat.pos_of_ne_zero
  intro e
  apply hn
  rw [← e]
  exact List.mem_reverse.mp (List.getElem_mem _)

end OMA.R_oeis_a366111_R1_H1_R1
