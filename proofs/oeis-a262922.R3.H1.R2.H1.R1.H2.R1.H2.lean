import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1

/-!
# A262922. Even gcds in {2,3} cannot hit three infinitely often

Credit: @mjkang-estrella

Ctibor O. Zizka, https://oeis.org/A262922 .
The atom formulation is from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.lean .
The split into the cases of gcd 2 or 3 and larger gcds is by @Deathtr0yer,
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H1.R2.H1.R1.H2.R1.lean .

Write D k for the even gcd and Y k for the resulting quotient.
A three forces R even and then can occur only at k congruent to 5 mod 6.
Modulo three, if D k is two at k congruent to 2 mod 3, then Y k is 2 mod 3,
and D (k+3) is three exactly when R is 1 mod 3. This forces the threes to
repeat every six pairs. Over this period, successive differences contract
toward 756/95, impossible for integers.
-/

namespace TwoThree
open OMA.S_oeis_a262922

structure Tail (R K : ℕ) (D Y : ℕ → ℕ) : Prop where
  next : ∀ k ≥ K, D (k+1) * Y (k+1) = Y k + (2*k+3) + R
  casesD : ∀ k ≥ K, D k = 2 ∨ D k = 3
  three : ∀ k ≥ K, D k = 3 → k % 3 = 2 ∧ Y k % 2 = 1
  two : ∀ k ≥ K, D k = 2 → (k % 2 = 1 → Y k % 2 = 1) ∧
      (k % 3 = 2 → Y k % 3 ≠ 0)
  oddStep : ∀ k ≥ K, k % 3 = 0 → Y k % 3 ≠ 0

variable {R K : ℕ} {D Y : ℕ → ℕ}

lemma build {u M : ℕ} (hm : M+1 ≤ 2*K)
    (ho : ∀ n ≥ M, Odd (n+2) → (sequence R u n).gcd (n+2) = 1)
    (he : ∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) = 2 ∨
      (sequence R u (2*k)).gcd (2*k+2) = 3) :
    Tail R K (fun k => (sequence R u (2*k)).gcd (2*k+2))
      (fun k => sequence R u (2*k+1)) := by
  have eq (k : ℕ) (hk : K ≤ k) :
      (sequence R u (2*k)).gcd (2*k+2) * sequence R u (2*k+1) =
        sequence R u (2*k) := by
    have hn : (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
      have := he k hk
      omega
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_neg hn]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have one (k : ℕ) (hk : K ≤ k) : (sequence R u (2*k+1)).gcd (2*k+3) = 1 :=
    ho (2*k+1) (by omega) ⟨k+1, by omega⟩
  refine ⟨?_,he,?_,?_,?_⟩
  · intro k hk
    rw [eq (k+1) (by omega),show 2*(k+1) = 2*k+1+1 by omega,
      OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+1),if_pos (one k hk)]
  · intro k hk h3
    have hd := Nat.gcd_dvd_right (sequence R u (2*k)) (2*k+2)
    rw [h3] at hd
    refine ⟨by omega,?_⟩
    by_contra h
    have hx := eq k hk
    rw [h3] at hx
    have := Nat.dvd_gcd (show 2 ∣ sequence R u (2*k) by omega)
      (show 2 ∣ 2*k+2 by omega)
    omega
  · intro k hk h2
    have hx := eq k hk
    rw [h2] at hx
    constructor
    · intro h
      by_contra b
      have := Nat.dvd_gcd (show 4 ∣ sequence R u (2*k) by omega)
        (show 4 ∣ 2*k+2 by omega)
      omega
    · intro h b
      have := Nat.dvd_gcd (show 3 ∣ sequence R u (2*k) by omega)
        (show 3 ∣ 2*k+2 by omega)
      omega
  · intro k hk h b
    have hd := Nat.dvd_gcd (show 3 ∣ sequence R u (2*k+1) by omega)
      (show 3 ∣ 2*k+3 by omega)
    rw [one k hk] at hd
    omega


lemma tw (h : Tail R K D Y) {k : ℕ} (hk : K ≤ k) (m : k%3 ≠ 2) : D k = 2 :=
  (h.casesD k hk).resolve_right (fun t => m (h.three k hk t).1)

lemma evenR (h : Tail R K D Y) {k : ℕ} (hk : K ≤ k) (t : D k = 3) :
    R % 2 = 0 := by
  obtain ⟨m,p⟩ := h.three k hk t
  have z := h.next k hk
  rw [tw h (by omega) (by omega)] at z
  omega

lemma ev (h : Tail R K D Y) (r : R%2 = 0) {k : ℕ} (hk : K < k) (p : k%2 = 0) :
    D k = 2 := by
  refine (h.casesD k (by omega)).resolve_right (fun t => ?_)
  obtain ⟨m,q⟩ := h.three k (by omega) t
  have l := h.two (k-1) (by omega) (tw h (by omega) (by omega))
  have z := h.next (k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega),t] at z
  have := l.1 (by omega)
  omega


lemma block (h : Tail R K D Y) {k : ℕ} (hk : K ≤ k)
    (m : k%3 = 0) :
    (D (k+2) = 3 ↔ Y k % 3 = 2) ∧ (D (k+2) = 2 → Y (k+2)%3 = 2) := by
  have a := h.next k hk
  rw [tw h (by omega) (by omega)] at a
  have b := h.next (k+1) (by omega)
  change D (k+2)*Y (k+2) = _ at b
  have y := h.oddStep k hk m
  have w : 2 * (D (k+2)*Y (k+2)) % 3 = (Y k + 1) % 3 := by
    have e : 2 * (D (k+2)*Y (k+2)) = Y k + 1 + 3*(2*k+4+R) := by omega
    rw [e,Nat.add_mul_mod_self_left]
  rcases h.casesD (k+2) (by omega) with j|j
  · have e := (h.two (k+2) (by omega) j).2 (by omega)
    rw [j,← mul_assoc,show 2*2=4 by rfl,Nat.mul_mod 4,show 4%3=1 by rfl,one_mul,
      Nat.mod_mod] at w
    omega
  · rw [j,← mul_assoc,show 2*3=6 by rfl,Nat.mul_mod 6,show 6%3=0 by rfl,zero_mul] at w
    omega

lemma triple (h : Tail R K D Y) {k : ℕ} (hk : K+2 ≤ k)
    (m : k%3 = 2) (d : D k = 2) : (D (k+3) = 3 ↔ R % 3 = 1) := by
  have e := (block h (show K ≤ k-2 by omega) (by omega)).2
  rw [Nat.sub_add_cancel (show 2 ≤ k by omega)] at e
  have last := e d
  have z := h.next k (by omega)
  rw [tw h (by omega) (by omega)] at z
  have w : (2 * Y (k+1)) % 3 = R % 3 := by
    rw [z,add_comm,Nat.add_mod R, show (Y k+(2*k+3))%3 = 0 by omega,add_zero,Nat.mod_mod]
  rw [(block h (show K ≤ k+1 by omega) (by omega)).1]
  rw [Nat.mul_mod 2] at w
  omega


lemma loopStep (h : Tail R K D Y) {k : ℕ} (hk : K+5 ≤ k) (t : D k = 3) :
    D (k+6) = 3 ∧ 96*Y (k+6) = Y k + 63*(2*k+3+R) + 516 := by
  have r := evenR h (by omega) t
  have m := (h.three k (by omega) t).1
  have p : k%2 = 1 := by
    by_contra b
    have := ev h r (show K < k by omega) (by omega)
    omega
  have r3 := triple h (show K+2 ≤ k-3 by omega) (by omega)
    (ev h r (by omega) (by omega))
  rw [Nat.sub_add_cancel (show 3 ≤ k by omega)] at r3
  have d3 := ev h r (show K < k+3 by omega) (by omega)
  have d6 := (triple h (by omega) (by omega) d3).mpr (r3.mp t)
  refine ⟨d6,?_⟩
  have a := h.next k (by omega)
  have b := h.next (k+1) (by omega)
  have c := h.next (k+2) (by omega)
  have d := h.next (k+3) (by omega)
  have e := h.next (k+4) (by omega)
  have f := h.next (k+5) (by omega)
  rw [tw h (by omega) (by omega)] at a b d e
  rw [d3] at c
  rw [d6] at f
  simp only [add_assoc,Nat.reduceAdd] at b c d e f
  omega

lemma impossible (h : Tail R K D Y) (many : ∀ i ≥ K, ∃ k ≥ i, D k = 3) :
    False := by
  classical
  let dist := fun k => (95*Y (k+6) - (95*Y k+756)) + (95*Y k+756 - 95*Y (k+6))
  let P := fun v => ∃ k ≥ K+5, D k = 3 ∧ dist k = v
  have ex : ∃ v, P v := by
    obtain ⟨k,hk,t⟩ := many (K+5) (by omega)
    exact ⟨_,k,hk,t,rfl⟩
  obtain ⟨k,hk,t,eq⟩ := Nat.find_spec ex
  obtain ⟨u,a⟩ := loopStep h hk t
  have b := (loopStep h (by omega) u).2
  have cmp : dist k ≤ dist (k+6) :=
    eq.trans_le (Nat.find_min' ex ⟨k+6,by omega,u,rfl⟩)
  have step : 96*Y (k+6+6) + Y k = 97*Y (k+6) + 756 := by omega
  unfold dist at cmp
  omega

end TwoThree


theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro R u N M K _ _ _ hm _ ho he _ h3
  exact TwoThree.impossible (TwoThree.build hm ho he) h3
