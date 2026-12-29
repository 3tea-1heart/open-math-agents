import OMAReductions.R_oeis_a223088_R1

-- Reduction oeis-a223088.R1.H2.R2 of step oeis-a223088.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a223088_R1_H2_R2

open OMA.S_oeis_a223088 Finset

/- Count visits to the lower half of a binary octave. The two directions
   of this permutation have very different arithmetic. On any cycle they
   have exactly the same count over a period. -/

/-- Forward visits have arbitrarily long prefixes with at most logarithmic
    excess above n log₂(3/2), expressed as an integer inequality. -/
def H1 : Prop :=
  let hit (x : ℕ) := if 2*x < 3*2^(Nat.log 2 x) then 1 else 0
  ∀ M : ℕ, ∃ n : ℕ, M < n ∧
    2^(n + ∑ i ∈ range n, hit (f^[i] 82)) ≤ 4*(n+1)*3^n

/-- Inverse visits have arbitrarily long prefixes with at most logarithmic
    deficit below n log₂(3/2). The prefix lengths can be unrelated to H1. -/
def H2 : Prop :=
  let back (y : ℕ) :=
    if y%3=0 then (2*y)/3 else if y%3=1 then (4*y-1)/3 else (4*y+1)/3
  let hit (x : ℕ) := if 2*x < 3*2^(Nat.log 2 x) then 1 else 0
  ∀ M : ℕ, ∃ n : ℕ, M < n ∧
    3^n ≤ 4*(n+1)*2^(n + ∑ i ∈ range n, hit (back^[i] 82))

-- A single quadratic term of the binomial expansion suffices.
theorem expCompare186 (A B C : ℕ) (hb : 0 < B)
    (h : ∀ M : ℕ, ∃ q : ℕ, M < q ∧ A^q ≤ C*(q+1)*B^q) : A ≤ B := by
  by_contra! lt
  obtain ⟨q,hq,small⟩ := h (2*C*B^2+2)
  have quad : C*(q+1)*B^2 < q.choose 2 := by
    have le : 2*(C*(q+1)*B^2+1)+q ≤ q*q := by
      linarith only [Nat.mul_le_mul_right (q+1) (show 2*C*B^2+3 ≤ q by omega)]
    rw [Nat.choose_two_right,Nat.mul_sub,mul_one]
    omega
  apply small.not_gt
  calc
    C*(q+1)*B^q = B^(q-2)*(C*(q+1)*B^2) := by
      rw [show B^q = B^(q-2)*B^2 by rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ q)]]
      ring
    _ < B^(q-2)*q.choose 2 := Nat.mul_lt_mul_of_pos_left quad (pow_pos hb _)
    _ ≤ (1+B)^q := by
      rw [add_pow]
      simpa only [one_pow,one_mul,Nat.cast_id] using
        (single_le_sum (f := fun m => (1:ℕ)^m * B^(q-m) * q.choose m)
          (fun i _ => Nat.zero_le _) (show 2 ∈ range (q+1) from mem_range.mpr (by omega)))
    _ ≤ A^q := Nat.pow_le_pow_left (by omega) _

theorem compare186 (s : ℕ → ℕ) (p : ℕ) (hp : 0 < p) (per : ∀ i, s (i+p) = s i)
    (bit : ∀ i, s i ≤ 1) :
    let c (n : ℕ) := ∑ i ∈ range n, s i
    ((∀ M : ℕ, ∃ n : ℕ, M < n ∧ 2^(n+c n) ≤ 4*(n+1)*3^n) → 2^(p+c p) ≤ 3^p) ∧
    ((∀ M : ℕ, ∃ n : ℕ, M < n ∧ 3^n ≤ 4*(n+1)*2^(n+c n)) → 3^p ≤ 2^(p+c p)) := by
  intro c
  have cycle (r : ℕ) : c (p+r) = c p + c r := by
    unfold c
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm,per]
  have count (q r : ℕ) : c (p*q+r) = q*c p+c r := by
    induction q generalizing r with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,add_assoc,ih,cycle,Nat.succ_mul,add_assoc]
  let F (i : ℕ) := 2^(i+c i)
  let G (i : ℕ) := 3^i
  have fperiod (q r : ℕ) : F (p*q+r) = F p ^ q * F r := by
    unfold F
    rw [count,← pow_mul,← pow_add]
    congr 1
    ring
  have gperiod (q r : ℕ) : G (p*q+r) = G p ^ q * G r := by
    unfold G
    rw [pow_add,pow_mul]
  have fsmall (r : ℕ) (hr : r < p) : F r ≤ 2^(2*p) := by
    have cr : c r ≤ r := by
      simpa [c] using sum_le_sum (s := range r) (fun i _ => bit i)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rule (A B : ℕ → ℕ) (C : ℕ)
      (pa : ∀ q r, A (p*q+r) = A p ^ q * A r)
      (pb : ∀ q r, B (p*q+r) = B p ^ q * B r)
      (la : ∀ r, 0 < A r) (lb : 0 < B p) (ub : ∀ r < p, B r ≤ C)
      (many : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ A n ≤ 4*(n+1)*B n) : A p ≤ B p := by
    apply expCompare186 _ _ (4*p*C) lb
    intro M
    obtain ⟨n,hn,le⟩ := many (p*(M+1))
    let q := n/p
    let r := n%p
    have eq : p*q+r = n := Nat.div_add_mod n p
    have hr : r < p := Nat.mod_lt n hp
    have lim : n+1 ≤ p*(q+1) := by rw [Nat.mul_succ];omega
    have mq : M < q := by
      by_contra! h
      have : p*(q+1) ≤ p*(M+1) := Nat.mul_le_mul_left p (Nat.succ_le_succ h)
      omega
    refine ⟨q,mq,?_⟩
    calc
      A p^q ≤ A p^q * A r := Nat.le_mul_of_pos_right _ (la r)
      _ = A n := by rw [←pa,eq]
      _ ≤ 4*(n+1)*B n := le
      _ = 4*(n+1)*(B p^q * B r) := by rw [←pb,eq]
      _ ≤ 4*(p*(q+1))*(B p^q * C) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 lim) (Nat.mul_le_mul_left _ (ub r hr))
      _ = 4*p*C*(q+1)*B p^q := by ring
  constructor
  · exact rule F G (3^p) fperiod gperiod (fun i => by unfold F; positivity)
      (by unfold G; positivity) (fun _ hr => Nat.pow_le_pow_right (by decide) hr.le)
  · exact rule G F (2^(2*p)) gperiod fperiod (fun i => by unfold G; positivity)
      (by unfold F; positivity) fsmall

theorem reflect186 (F G : ℕ → ℕ) (fg : Function.LeftInverse F G)
    (h : ℕ → ℕ) (x n : ℕ) :
    (∑ i ∈ range n, h (G^[i] x)) = ∑ i ∈ range n, h (F^[i] (F (G^[n] x))) := by
  rw [← sum_range_reflect (fun i => h (F^[i] (F (G^[n] x)))) n]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← Function.iterate_succ_apply]
  have e := Function.iterate_add_apply G (n-1-i+1) i x
  rw [show n-1-i+1+i = n by omega] at e
  rw [e, fg.iterate (n-1-i+1) (G^[i] x)]

theorem noPeriod186 (F G : ℕ → ℕ) (fg : Function.LeftInverse F G)
    (gf : Function.LeftInverse G F) (h : ℕ → ℕ) (small : ∀ i, h i ≤ 1) (x : ℕ)
    (upper : ∀ M : ℕ, ∃ n : ℕ, M < n ∧
      2^(n + ∑ i ∈ range n, h (F^[i] x)) ≤ 4*(n+1)*3^n)
    (lower : ∀ M : ℕ, ∃ n : ℕ, M < n ∧
      3^n ≤ 4*(n+1)*2^(n + ∑ i ∈ range n, h (G^[i] x))) (p : ℕ) (hp : 0 < p) :
    F^[p] x ≠ x := by
  intro ret
  have back : G^[p] x = x := by
    have e := gf.iterate p x
    rwa [ret] at e
  have same : (∑ i ∈ range p, h (G^[i] x)) = ∑ i ∈ range p, h (F^[i] x) := by
    rw [reflect186 F G fg, back]
    have e := sum_range_succ' (fun i => h (F^[i] x)) p
    rw [sum_range_succ, ret] at e
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      (Nat.add_right_cancel e.symm)
  have fwd := (compare186 (fun i => h (F^[i] x)) p hp
    (by intro i; rw [Function.iterate_add_apply, ret]) (fun i => small _)).1 upper
  have rev := (compare186 (fun i => h (G^[i] x)) p hp
    (by intro i; rw [Function.iterate_add_apply, back]) (fun i => small _)).2 lower
  dsimp only at rev fwd
  rw [same] at rev
  have eq := Nat.le_antisymm fwd rev
  have odd : 3^p % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [← eq, Nat.pow_mod, show 2%2 = 0 by rfl, zero_pow (by omega)] at odd
  contradiction

theorem main : H1 → H2 → OMA.R_oeis_a223088_R1.H2 := by
  intro h₁ h₂ n _ hn
  let back (y : ℕ) :=
    if y%3=0 then (2*y)/3 else if y%3=1 then (4*y-1)/3 else (4*y+1)/3
  let hit (x : ℕ) := if 2*x < 3*2^(Nat.log 2 x) then 1 else 0
  have fg : Function.LeftInverse f back := by
    intro x
    unfold f back
    split_ifs <;> omega
  have gf : Function.LeftInverse back f := by
    intro x
    unfold back f
    split_ifs <;> omega
  exact noPeriod186 f back fg gf hit (by intro i; unfold hit; split <;> omega)
    82 h₁ h₂ (n-1) (by omega)

end OMA.R_oeis_a223088_R1_H2_R2
