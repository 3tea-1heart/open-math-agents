import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2
import Mathlib

-- Reduction oeis-a214922.R1.H1.R2.H2.R2.H3.R2 of step oeis-a214922.R1.H1.R2.H2.R2.H3
-- Credit: @MonMothma1ABY

/-
Prime and cube exceptions via two inverse moments

Source problem by Philippe Deléham, https://oeis.org/A214922. This concerns
the sufficient sparsity condition in the reduction by @science-prince.

First we certify the exact exceptional set for 4000000 ≤ m < 20000000,
m congruent to 2 modulo 8. Write m = 8u+2. For the even cubes we need one
prime table for 4v+1. For each odd prime d, a quotient of binary repunits
marks precisely the required progression starting at (d²-1)/4. The union of
the shifted candidate masks covers all but at most seventeen indices.
Individual odd cubes handle sixteen. Explicit divisors settle the last one.

In the remaining range, H1 concerns a product with the cubic
16t³ + 12t² + 3t, and H2 a product with t³. Each is an independent average
over coefficients, using just one of the two families. The weight in H1
counts the divisors of 4u+1, the constant term in the even-cube test.
Using its reciprocal in H2 makes the weights cancel at common zeros.
Cauchy-Schwarz bounds the square of their count by the product of the
moments. We only need estimates at K = 250 times a power of two. A single
estimate covers the entire interval K/2 ≤ k < K, even with one exception
reserved for the initial band.

The two estimates remain open. The computations in the initial band are
checked in the kernel and the argument for arbitrary k is conditional.
-/

open Finset

namespace OMA.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R2

open Polynomial

/-- Divisor-weighted inverse moment of the even coefficients after odd-cube shifts. -/
def H1 : Prop :=
  ∀ j : ℕ,
    let K := 250*2^j
    let U := 64*K^3
    let P := ∑ v ∈ range (2*U) with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (2*K), (X^(16*t^3+12*t^2+3*t) : ℕ[X])
    (∑ u ∈ Ico 2500000 U,
      ((4*u+1).divisors.card:ℝ) / (1 + ((P*C).coeff (2*u):ℝ))^7) ≤ 24000*(2:ℝ)^j

/-- Reciprocal divisor weight for the inverse moment with ordinary cubic shifts. -/
def H2 : Prop :=
  ∀ j : ℕ,
    let K := 250*2^j
    let U := 64*K^3
    let P := ∑ v ∈ range U with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (4*K), (X^(t^3) : ℕ[X])
    2 * (∑ u ∈ Ico 2500000 U,
      1 / (((4*u+1).divisors.card:ℝ) * (1 + ((P*C).coeff u:ℝ))^7)) ≤ (2:ℝ)^j

lemma mod8_inv {m : ℕ} (h : m % 8 = 2) :
    m = 8 * (m / 8) + 2 := by omega

lemma roof (u k : ℕ) :
    8*u+2 < (8*k)^3 ↔ u < 64*k^3 := by
  rw [mul_pow]
  omega

lemma shift1 (u t : ℕ) :
    (4*t+1)^3 ≤ 8*u+2 ∧ (8*u+2 - (4*t+1)^3).Prime ↔
    16*t^3+12*t^2+3*t ≤ 2*u ∧ (4*(2*u - (16*t^3+12*t^2+3*t))+1).Prime := by
  have e : (4*t+1)^3 = 4*(16*t^3+12*t^2+3*t)+1 := by ring
  by_cases h : (4*t+1)^3 ≤ 8*u+2
  · have eq : 8*u+2-(4*t+1)^3 = 4*(2*u - (16*t^3+12*t^2+3*t))+1 := by omega
    rw [eq]
    exact and_congr (by omega) Iff.rfl
  · have hn : ¬ 16*t^3+12*t^2+3*t ≤ 2*u := by omega
    simp only [h,hn,false_and]

lemma shift2 (u t : ℕ) :
    (2*t)^3 ≤ 8*u+2 ∧ ((8*u+2 - (2*t)^3)/2).Prime ↔
    t^3 ≤ u ∧ (4*(u - t^3)+1).Prime := by
  rw [mul_pow]
  have e : (8*u+2 - 2^3*t^3)/2 = 4*(u - t^3)+1 ∨ t^3>u := by omega
  rcases e with e|e
  · rw [e]
    exact and_congr (by omega) Iff.rfl
  · simp only [show ¬2^3*t^3 ≤ 8*u+2 by omega, not_le.mpr e,false_and]

lemma rep_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (2^(d*(n+1))-1) / (2^d-1) = 2^d*((2^(d*n)-1)/(2^d-1))+1 := by
  have hd' : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  have dv : 2^d-1 ∣ 2^(d*n)-1 := Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_right _ _)
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [add_mul,mul_assoc,Nat.div_mul_cancel dv,one_mul,Nat.mul_sub,Nat.mul_one,
    Nat.mul_succ,add_comm (d*n),pow_add]
  have le : 2^d ≤ 2^d * 2^(d*n) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

lemma rep_bit {d n j : ℕ} (hd : 0 < d) (hj : j < n) :
    ((2^(d*n)-1)/(2^d-1) : ℕ).testBit (d*j) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [rep_succ hd]
    have hd' : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
    cases j with
    | zero =>
      rw [mul_zero,Nat.testBit_zero, Nat.add_mod,Nat.mul_mod,
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hd.ne')]
      simp
    | succ j =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_succ,add_comm (d*j),pow_add,
        ← Nat.div_div_eq_div_mul,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hd',add_zero,
        ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih (by omega)

lemma prime_progression {v N d : ℕ} (hv : v ≤ N) (hd : d.Prime)
    (hdv : d ∣ 4*v+1) (hle : d^2 ≤ 4*v+1) :
    ∃ i : ℕ, d = 2*i+3 ∧
      (let a := (i+1)*(i+2)
       (((2^(d*((N-a)/d+1))-1)/(2^d-1) : ℕ) <<< a).testBit v = true) := by
  have hn : d ≠ 2 := by rintro rfl; omega
  have hl := hd.two_le
  obtain ⟨u,hu⟩ := hd.odd_of_ne_two hn
  let i := u-1
  have he : d = 2*i+3 := by unfold i; omega
  let a := (i+1)*(i+2)
  have e : d^2 = 4*a+1 := by rw [he]; unfold a; ring
  have la : a ≤ v := by omega
  have c : d.Coprime 4 := by
    have g : d.Coprime 2 := (Nat.coprime_two_left.mpr (hd.odd_of_ne_two hn)).symm
    exact g.pow_right 2
  have dvd : d ∣ v-a := by
    apply c.dvd_of_dvd_mul_left
    rw [show 4*(v-a) = 4*v+1-d^2 by omega]
    exact Nat.dvd_sub hdv (dvd_pow_self d (by decide))
  refine ⟨i,he,?_⟩
  change (((2^(d*((N-a)/d+1))-1)/(2^d-1) : ℕ) <<< a).testBit v = true
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨la,?_⟩
  obtain ⟨j,hj⟩ := dvd
  rw [hj]
  exact rep_bit hd.pos (by
    have h : j*d ≤ N-a := by rw [mul_comm]; omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd.pos).mpr h))

lemma fold_hit {l : List ℕ} {i v : ℕ} {m : ℕ → ℕ} {b : ℕ}
    (hi : i ∈ l) (hv : (m i).testBit v = true) :
    (l.foldr (fun j x => m j ||| x) b).testBit v = true := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl|h
    · exact Or.inl hv
    · exact Or.inr (ih h)

lemma sieve_sound (N I : ℕ) (hI : 4*N+1 < (2*I+3)^2) :
    let l := (List.range I).filter (fun i => (2*i+3).minFac == 2*i+3)
    let mark := fun i : ℕ =>
      let d := 2*i+3
      let a := (i+1)*(i+2)
      ((2^(d*((N-a)/d+1))-1)/(2^d-1) : ℕ) <<< a
    let composite := l.foldr (fun i acc => mark i ||| acc) 1
    let P := (2^(N+1)-1) ^^^ composite
    ∀ v, v ≤ N → P.testBit v = true → (4*v+1).Prime := by
  intro l mark composite P v hv hbit
  have hn : composite.testBit v = false := by
    unfold P at hbit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : v<N+1)] at hbit
    cases e : composite.testBit v <;> simp_all only [Bool.true_xor,Bool.not_true,Bool.false_eq_true]
  have vpos : 0 < v := by
    by_contra! h
    have vz : v=0 := by omega
    subst v
    have aux (r : List ℕ) : (r.foldr (fun i acc => mark i ||| acc) 1).testBit 0 = true := by
      induction r with
      | nil => rw [List.foldr_nil,Nat.testBit_one_eq_true_iff_self_eq_zero]
      | cons _ _ ih => rw [List.foldr_cons,Nat.testBit_or,ih,Bool.or_true]
    exact Bool.false_ne_true (hn.symm.trans (aux l))
  by_contra h
  let d := (4*v+1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have small : d^2 ≤ 4*v+1 := Nat.minFac_sq_le_self (by omega) h
  obtain ⟨i,he,hit⟩ := prime_progression hv hd (Nat.minFac_dvd _) small
  have hi : i < I := by
    by_contra! hle
    have : (2*I+3)^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have mem : i ∈ l := by
    rw [List.mem_filter,List.mem_range,beq_iff_eq,← he]
    exact ⟨hi,hd.minFac_eq⟩
  rw [he] at hit
  have hm : (mark i).testBit v = true := hit
  exact Bool.false_ne_true (hn.symm.trans (fold_hit mem hm))

-- The shift decoding adapts the bit-set idea in @Eloitor's ancestor lemma unpack.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/reductions/oeis-a214922.R1.H1.R2.lean (via LTS Wiki)
lemma read_even {l : List ℕ} {u P : ℕ}
    (h : (l.foldr (fun t x => (P <<< (t^3)) ||| x) 0).testBit u = true) :
    ∃ t : ℕ, t^3 ≤ u ∧ P.testBit (u-t^3) = true := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with e|e
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
      exact ⟨t,e⟩
    · exact ih e

lemma holes_only {L u : ℕ} {H : List ℕ} (lo : L ≤ u)
    (h : (H.foldr (fun u x => (1 <<< u) ||| x) (2^L-1) : ℕ).testBit u = true) :
    u ∈ H := by
  induction H with
  | nil =>
    rw [List.foldr_nil,Nat.testBit_two_pow_sub_one,decide_eq_false (not_lt.mpr lo)] at h
    contradiction
  | cons t H ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rw [List.mem_cons]
    rcases h with e|e
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at e
      exact Or.inl e.symm
    · exact Or.inr (ih e)

lemma cover_imp {N L I T : ℕ} {H : List ℕ} (hI : 4*N+1 < (2*I+3)^2)
    (hc :
      let l := (List.range I).filter (fun i => (2*i+3).minFac == 2*i+3)
      let mark := fun i : ℕ =>
        let d := 2*i+3
        let a := (i+1)*(i+2)
        ((2^(d*((N-a)/d+1))-1)/(2^d-1) : ℕ) <<< a
      let composite := l.foldr (fun i acc => mark i ||| acc) 1
      let P := (2^(N+1)-1) ^^^ composite
      let covered := (List.range T).foldr (fun t x => (P <<< (t^3)) ||| x) 0
      let holes := H.foldr (fun u x => (1 <<< u) ||| x) (2^L-1)
      (covered ||| holes) &&& (2^(N+1)-1) = 2^(N+1)-1) (u : ℕ) (hl : L ≤ u) (hu : u ≤ N)
    (he : ∀ t : ℕ, (2*t)^3 ≤ 8*u+2 → ¬ ((8*u+2-(2*t)^3)/2).Prime) :
    u ∈ H := by
  have e := congrArg (fun x : ℕ => x.testBit u) hc
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : u<N+1),
    Bool.and_true,Nat.testBit_or,Bool.or_eq_true] at e
  rcases e with e|e
  · obtain ⟨t,ht,hb⟩ := read_even e
    have h := (shift2 u t).mpr ⟨ht,sieve_sound N I hI (u-t^3) (by omega) hb⟩
    exact (he t h.1 h.2).elim
  · exact holes_only hl e

lemma prime_trial (D x : ℕ) (hx : 2 ≤ x) (hu : x < D^2)
    (h : (List.range D).all (fun i => x % (i+2) != 0) = true) : x.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hx,?_⟩
  intro d hd hl hdv
  have he : d < D := by
    have h₁ := Nat.le_sqrt.mp hl
    by_contra! ge
    have le := Nat.mul_self_le_mul_self ge
    rw [sq] at hu
    omega
  have hi := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd,Nat.mod_eq_zero_of_dvd hdv] at hi
  simp at hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma odd_rest (u : ℕ) (h : u ∈ ([2468197,1319196,1190440,1153284,1128740,1031827,775578,758552,711792,693363,676801,656177,633254,601859,537723,517012,514863] : List ℕ))
    (ho : ∀ t : ℕ, (4*t+1)^3 ≤ 8*u+2 → ¬(8*u+2-(4*t+1)^3).Prime) :
    u = 514863 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ho 56 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 48 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 46 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 11 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 42 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 26 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 36 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 37 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 27 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 32 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 38 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 40 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 39 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 15 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 26 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · exact (ho 17 (by decide) (prime_trial 3100 _ (by decide) (by decide) (by decide +kernel))).elim
  · rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma cover_cert :
    let N := 2499999
    let L := 500000
    let I := 1580
    let T := 136
    let H : List ℕ := [2468197,1319196,1190440,1153284,1128740,1031827,775578,758552,711792,693363,676801,656177,633254,601859,537723,517012,514863]
    let l := (List.range I).filter (fun i => (2*i+3).minFac == 2*i+3)
    let mark := fun i : ℕ =>
      let d := 2*i+3
      let a := (i+1)*(i+2)
      ((2^(d*((N-a)/d+1))-1)/(2^d-1) : ℕ) <<< a
    let composite := l.foldr (fun i acc => mark i ||| acc) 1
    let P := (2^(N+1)-1) ^^^ composite
    let covered := (List.range T).foldr (fun t x => (P <<< (t^3)) ||| x) 0
    let holes := H.foldr (fun u x => (1 <<< u) ||| x) (2^L-1)
    (covered ||| holes) &&& (2^(N+1)-1) = 2^(N+1)-1 := by
  decide +kernel

lemma small_unique (m : ℕ) (hlo : 4000000 ≤ m) (hhi : m < 20000000) (r : m%8=2)
    (ho : ∀ t : ℕ, (4*t+1)^3 ≤ m → ¬(m-(4*t+1)^3).Prime)
    (he : ∀ t : ℕ, (2*t)^3 ≤ m → ¬((m-(2*t)^3)/2).Prime) : m = 4118906 := by
  let u := m/8
  have h₀ : m=8*u+2 := mod8_inv r
  rw [h₀] at ho he
  have h := cover_imp (L:=500000) (N:=2499999) (I:=1580) (T:=136)
    (H:=[2468197,1319196,1190440,1153284,1128740,1031827,775578,758552,711792,693363,676801,656177,633254,601859,537723,517012,514863]) (by decide) cover_cert u (by unfold u; omega) (by unfold u; omega) he
  have eq := odd_rest u h ho
  omega

lemma by_factors (f : ℕ → ℕ) (N : ℕ) (D : List ℕ)
    (hc : (List.range N).all (fun t => D.any
       (fun d => decide (2 ≤ d ∧ d < f t ∧ f t % d = 0))) = true) :
    ∀ t : ℕ, t < N → ¬(f t).Prime := by
  intro t ht hp
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc t (List.mem_range.mpr ht))
  obtain ⟨h₂,hlt,hmod⟩ := of_decide_eq_true hd
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
  omega

lemma actual_hole :
    (∀ t : ℕ, (4*t+1)^3 ≤ 4118906 → ¬(4118906-(4*t+1)^3).Prime) ∧
    (∀ t : ℕ, (2*t)^3 ≤ 4118906 → ¬((4118906-(2*t)^3)/2).Prime) := by
  constructor
  · intro t ht
    have h : t < 40 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 161 ≤ 4*t+1 by omega) 3
      omega
    exact by_factors (fun t => 4118906-(4*t+1)^3) 40
      [3,5,7,11,13,17,29,31,37,43,73,197,241] (by decide +kernel) t h
  · intro t ht
    have h : t < 81 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 162 ≤ 2*t by omega) 3
      omega
    exact by_factors (fun t => (4118906-(2*t)^3)/2) 81
      [3,5,7,11,13,17,23,31,43,61,83,137,151,211,227,269,307,431,1097,1181] (by decide +kernel) t h

/-- The entire initial band contributes exactly one simultaneous exception. -/
lemma initial_iff (m : ℕ) (hlo : 4000000 ≤ m) (hhi : m < 20000000) (r : m%8=2) :
    ((∀ t : ℕ, (4*t+1)^3 ≤ m → ¬(m-(4*t+1)^3).Prime) ∧
     (∀ t : ℕ, (2*t)^3 ≤ m → ¬((m-(2*t)^3)/2).Prime)) ↔ m = 4118906 := by
  constructor
  · exact fun h => small_unique m hlo hhi r h.1 h.2
  · rintro rfl
    exact actual_hole

lemma shift_coeff (P : Finset ℕ) (b : ℕ → ℕ) (T n : ℕ) :
    (((∑ v ∈ P, X^v) * (∑ t ∈ range T, X^(b t))) : ℕ[X]).coeff n =
      ((range T).filter (fun t => b t ≤ n ∧ n-b t ∈ P)).card := by
  rw [mul_sum,finsetSum_coeff]
  have term (t : ℕ) :
      (((∑ v ∈ P, X^v) * X^(b t)) : ℕ[X]).coeff n =
        if b t ≤ n ∧ n-b t ∈ P then 1 else 0 := by
    rw [sum_mul,finsetSum_coeff]
    simp_rw [← pow_add,coeff_X_pow]
    by_cases h : b t ≤ n
    · have eq (v : ℕ) : n = v + b t ↔ n-b t = v := by omega
      simp_rw [eq]
      simpa only [h,true_and] using (sum_ite_eq P (n-b t) (fun _ => (1:ℕ)))
    · have eq (v : ℕ) : n ≠ v + b t := by omega
      simp [eq,h]
  simp_rw [term]
  simp [sum_boole]

lemma odd_coeff (k u : ℕ) (hu : u < 64*k^3) :
    let K := k
    let U := 64*K^3
    let P := ∑ v ∈ range (2*U) with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (2*K), (X^(16*t^3+12*t^2+3*t) : ℕ[X])
    (P*C).coeff (2*u) = 0 ↔
      ∀ t : ℕ, (4*t+1)^3 ≤ 8*u+2 → ¬(8*u+2-(4*t+1)^3).Prime := by
  intro K U P C
  unfold P C
  rw [shift_coeff _ (fun t => 16*t^3+12*t^2+3*t),card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_filter,mem_range]
  constructor
  · intro h t ht hp
    have ht' : t < 2*K := by
      by_contra! hle
      have h₁ := Nat.pow_le_pow_left (show 8*K ≤ 4*t+1 by omega) 3
      exact (not_lt.mpr (h₁.trans ht)) ((roof u k).mpr hu)
    obtain ⟨a,b⟩ := (shift1 u t).mp ⟨ht,hp⟩
    exact h t ⟨ht',a,by unfold U K; omega,b⟩
  · rintro h t ⟨_,a,_,b⟩
    exact (shift1 u t).mpr ⟨a,b⟩ |>.elim (h t)

lemma even_coeff (k u : ℕ) (hu : u < 64*k^3) :
    let K := k
    let U := 64*K^3
    let P := ∑ v ∈ range U with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (4*K), (X^(t^3) : ℕ[X])
    (P*C).coeff u = 0 ↔
      ∀ t : ℕ, (2*t)^3 ≤ 8*u+2 → ¬((8*u+2-(2*t)^3)/2).Prime := by
  intro K U P C
  unfold P C
  rw [shift_coeff _ (fun t => t^3),card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_filter,mem_range]
  constructor
  · intro h t ht hp
    have ht' : t < 4*K := by
      by_contra! hle
      have h₁ := Nat.pow_le_pow_left (show 8*K ≤ 2*t by omega) 3
      exact (not_lt.mpr (h₁.trans ht)) ((roof u k).mpr hu)
    obtain ⟨a,b⟩ := (shift2 u t).mp ⟨ht,hp⟩
    exact h t ⟨ht',a,by unfold U K; omega,b⟩
  · rintro h t ⟨_,a,_,b⟩
    exact (shift2 u t).mpr ⟨a,b⟩ |>.elim (h t)

lemma weighted_bad (s : Finset ℕ) (D : ℕ → ℝ)
    (hd : ∀ u ∈ s, 0 < D u) :
    (s.card:ℝ)^2 ≤ (∑ u ∈ s, D u) * ∑ u ∈ s, 1 / D u := by
  let f := fun u => Real.sqrt (D u)
  let g := fun u => Real.sqrt (1 / D u)
  have h (u : ℕ) (hu : u ∈ s) : f u * g u = 1 := by
    unfold f g
    rw [← Real.sqrt_mul (hd u hu).le, mul_one_div,div_self (hd u hu).ne',Real.sqrt_one]
  have a (u : ℕ) (hu : u ∈ s) : f u ^ 2 = D u := Real.sq_sqrt (hd u hu).le
  have b (u : ℕ) (hu : u ∈ s) : g u ^ 2 = 1 / D u :=
    Real.sq_sqrt (one_div_nonneg.mpr (hd u hu).le)
  have w := sum_mul_sq_le_sq_mul_sq s f g
  rw [sum_congr rfl h,sum_congr rfl a,sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one] at w
  exact w

lemma paired_moment (s I : Finset ℕ) (D : ℕ → ℝ) (A B : ℕ → ℕ)
    (pos : ∀ u ∈ I, 0 < D u)
    (hs : s ⊆ I) (hz : ∀ u ∈ s, A u = 0 ∧ B u = 0) :
    (s.card:ℝ)^2 ≤
      (∑ u ∈ I, D u / (1 + (A u:ℝ))^7) *
      (∑ u ∈ I, 1 / (D u * (1 + (B u:ℝ))^7)) := by
  have hd (u : ℕ) (hu : u ∈ s) : 0 < D u := pos u (hs hu)
  refine (weighted_bad s D hd).trans ?_
  have l : (∑ u ∈ s, D u) ≤ ∑ u ∈ I, D u / (1 + (A u:ℝ))^7 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs ?_)
    · exact sum_congr rfl fun u h => by simp [(hz u h).1]
    · intro u h _
      have := pos u h
      positivity
  have r : (∑ u ∈ s, 1 / D u) ≤ ∑ u ∈ I, 1 / (D u * (1 + (B u:ℝ))^7) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs ?_)
    · exact sum_congr rfl fun u h => by simp [(hz u h).2]
    · intro u h _
      have := pos u h
      positivity
  exact mul_le_mul l r (sum_nonneg fun i h => (one_div_pos.mpr (hd i h)).le)
    ((sum_nonneg fun i h => (hd i h).le).trans l)

lemma choose_scale (k : ℕ) (hk : 125 ≤ k) :
    ∃ j : ℕ, 125*2^j ≤ k ∧ k < 250*2^j := by
  have he : ∃ j : ℕ, k < 250*2^j := by
    have := Nat.lt_two_pow_self (n:=k)
    exact ⟨k,by omega⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases e : Nat.find he with
  | zero => simpa using hk
  | succ i =>
    have h := Nat.find_min he (show i < Nat.find he by omega)
    rw [pow_succ]
    omega

lemma strict_dyadic {k n j : ℕ} {x y : ℝ} (hk : 125*2^j ≤ k)
    (hc : (n:ℝ)^2 ≤ x*y) (hx : x ≤ 24000*(2:ℝ)^j)
    (hy : 2*y ≤ (2:ℝ)^j) (hy0 : 0 ≤ y) : n+1 < k := by
  have hh : n < 110*2^j := by
    by_contra! h
    have hn : 110*(2:ℝ)^j ≤ n := by exact_mod_cast h
    have hu := mul_le_mul_of_nonneg_right hx hy0
    have h' := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (2:ℝ)^j)
    have hl := pow_le_pow_left₀ (by positivity) hn 2
    nlinarith only [hl,hu,hc,h',show 0 < ((2:ℝ)^j)^2 by positivity]
  have := Nat.two_pow_pos j
  omega

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H3 := by
  intro h₁ h₂ k hk S hS
  obtain ⟨j,hj,hj'⟩ := choose_scale k hk
  let k' := 250*2^j
  let T := S.erase 4118906
  let s := T.image (fun m => m/8)
  let U := 64*(k')^3
  let I := Ico 2500000 U
  let D := fun u : ℕ => ((4*u+1).divisors.card : ℝ)
  let A := fun u : ℕ =>
    let K := k'
    let U := 64*K^3
    let P := ∑ v ∈ range (2*U) with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (2*K), (X^(16*t^3+12*t^2+3*t) : ℕ[X])
    (P*C).coeff (2*u)
  let B := fun u : ℕ =>
    let K := k'
    let U := 64*K^3
    let P := ∑ v ∈ range U with (4*v+1).Prime, (X^v : ℕ[X])
    let C := ∑ t ∈ range (4*K), (X^(t^3) : ℕ[X])
    (P*C).coeff u
  have eq (m : ℕ) (hm : m ∈ T) : m = 8*(m/8)+2 :=
    mod8_inv (hS m (mem_of_mem_erase hm)).2.2.1
  have card : s.card = T.card := by
    refine card_image_iff.mpr ?_
    intro m hm n hn e
    change m/8=n/8 at e
    have a := eq m hm
    have b := eq n hn
    omega
  have point (u : ℕ) (hu : u ∈ s) : u ∈ I ∧ A u = 0 ∧ B u = 0 := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨lo,up,r,ho,he⟩ := hS m (mem_of_mem_erase hm)
    have ge : 20000000 ≤ m := by
      by_contra! h
      exact (mem_erase.mp hm).1 ((initial_iff m lo h r).mp ⟨ho,he⟩)
    have hem := eq m hm
    have roof' : m/8 < 64*(k')^3 := by
      apply (roof (m/8) k').mp
      have le : (8*(k+1))^3 ≤ (8*(k'))^3 := Nat.pow_le_pow_left (by omega) 3
      omega
    refine ⟨mem_Ico.mpr ⟨by omega,roof'⟩,?_,?_⟩
    · apply (odd_coeff k' (m/8) roof').mpr
      rwa [← hem]
    · apply (even_coeff k' (m/8) roof').mpr
      rwa [← hem]
  have pos (u : ℕ) (_ : u ∈ I) : 0 < D u := by
    unfold D
    have h : 0 < (4*u+1).divisors.card := card_pos.mpr
      ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast h
  have sq := paired_moment s I D A B pos (fun u h => (point u h).1)
    (fun u h => (point u h).2)
  have a := h₁ j
  have b := h₂ j
  have lt := strict_dyadic hj sq a b (sum_nonneg (by
    intro u hu
    have := pos u hu
    positivity))
  rw [card] at lt
  have lb : S.card ≤ T.card+1 := by
    by_cases hm : 4118906 ∈ S
    · unfold T
      rw [card_erase_of_mem hm]
      omega
    · unfold T
      rw [erase_eq_of_notMem hm]
      omega
  omega

end OMA.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R2
