import OMAReductions.R_oeis_a309268_R1_H2_R1

-- Credit: @kumagi
namespace OMA.R_oeis_a309268_R1_H2_R1_H2_R2
open Finset OMA.S_oeis_a309268

/-- Passing every local test on the cofactor gives a determinant one
identity for its reciprocal sum. -/
theorem reciprocal {P n : ℕ} (hp : P.Prime) (hn : 1 < n)
    (hs : Squarefree n)
    (pass : ∀ q ∈ n.primeFactors, q ∣ P*n/q - 1) :
    ∃ k : ℕ, P*(∑ q ∈ n.primeFactors, n/q) = k*n + 1 := by
  let E := ∑ q ∈ n.primeFactors, n/q
  have hE : 0 < E := by
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hn
    have h := Nat.dvd_of_mem_primeFactors hq
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd (by omega) h)
      (Nat.prime_of_mem_primeFactors hq).pos) (single_le_sum (f := fun r => n/r)
        (fun _ _ => Nat.zero_le _) hq)
  have big : 0 < P*E := Nat.mul_pos hp.pos hE
  have div : n ∣ P*E-1 := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have rest : q ∣ ∑ r ∈ n.primeFactors.erase q, n/r := by
      apply dvd_sum
      intro r hr
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      exact Nat.dvd_div_of_mul_dvd (((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hr) hq').mpr hne).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hr) hqn)
    have eq : P*E-1 = (P*n/q-1) + P*(∑ r ∈ n.primeFactors.erase q, n/r) := by
      have large : 0 < P*(n/q) := Nat.mul_pos hp.pos
        (Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq'.pos)
      dsimp [E]
      rw [← add_sum_erase _ _ hq, mul_add, Nat.mul_div_assoc P hqn]
      omega
    rw [eq]
    exact Nat.dvd_add (pass q hq) (dvd_mul_of_dvd_right rest _)
  obtain ⟨k,hk⟩ := div
  refine ⟨k,?_⟩
  change P*E = k*n + 1
  rw [mul_comm k n]
  omega

/-- A determinant-one pair leaves no room for a better lower rational
until the sum of the denominators. -/
theorem best {E n k P : ℕ} (h : P*E = k*n+1) :
    k*n < E*P ∧ ∀ c r : ℕ, 0 < r → r < P+n → c*n < E*r → c*P ≤ k*r := by
  constructor
  · rw [mul_comm E, h]; omega
  intro c r _ hr hc
  by_contra! hw
  have h1 := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hc)
  have h2 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hw)
  linarith only [h1,h2,hr,congrArg (fun t : ℕ => t*r) h]

/-- The shifted divisibility condition produces a second neighbor.
Writing n-1 = (P-1)(r+1), the second denominator is exactly r. -/
theorem descend {n P E k : ℕ} (hp : P.Prime) (hn : P < n)
    (hd : P-1 ∣ n-1) (he : P*E = k*n+1) :
    ∃ r j : ℕ, 0 < r ∧ n = P + (P-1)*r ∧
      E+j = (r+1)*k ∧ r*k = j*P+1 := by
  have hp1 := hp.one_lt
  obtain ⟨d,h⟩ := hd
  have hd1 : 1 < d := by
    by_contra! bad
    have hle := Nat.mul_le_mul_left (P-1) bad
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hr : 0 < r := by omega
  have hnr : n = P + (P-1)*r := by rw [Nat.mul_succ] at h; omega
  have hn' : n+r = P*(r+1) := by
    have hh := congrArg (fun t : ℕ => t*r) (show P-1+1=P by omega)
    linarith only [hnr,hh]
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0,zero_mul,zero_add] at he
    exact hp.not_dvd_one ⟨E,he.symm⟩)
  have hle : E ≤ (r+1)*k := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    linarith only [he,congrArg (fun t : ℕ => t*k) hn', Nat.mul_pos hr hk]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨r,j,hr,hnr,hj.symm,?_⟩
  linarith only [he,congrArg (fun t : ℕ => t*k) hn',congrArg (fun t : ℕ => P*t) hj]

/-- The necessary direction of Korselt's criterion. -/
def H1 : Prop := ∀ m : ℕ, IsCarmichael m →
    Squarefree m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q-1 ∣ m-1

/-- A two-stage lower approximation question for a sum of unit fractions.
The first record k/P approximates E/n from below through order n.
The second j/r approximates k/P from below through order r. The two
linear relations specify which pairs of records to test. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → 3 ≤ n.primeFactors.card →
    let E := ∑ q ∈ n.primeFactors, n/q
    ∀ P k r j : ℕ, P.Prime → P < n → 0 < r →
      n = P+(P-1)*r → E+j = (r+1)*k →
      (∀ q ∈ n.primeFactors, q-1 ∣ P*n-1) →
      k*n < E*P → (∀ c s : ℕ, 0 < s → s ≤ n → c*n < E*s → c*P ≤ k*s) →
      j*P < k*r → (∀ c s : ℕ, 0 < s → s ≤ r → c*P < k*s → c*r ≤ j*s) →
      P ∣ k+1

theorem main : H1 → H2 → OMA.R_oeis_a309268_R1_H2_R1.H2 := by
  intro korselt records m hm hc P hp hd hf
  obtain ⟨sf,localCond⟩ := korselt m hm
  obtain ⟨n,rfl⟩ := hd
  have hp1 := hp.one_lt
  have hn : 1 < n := by
    have hpos := hm.1
    by_contra! h
    interval_cases n
    · simp at hpos
    · exact hm.2.1 (by simpa)
  have hs : Squarefree n := by
    refine Nat.squarefree_iff_prime_squarefree.mpr (fun q hq h => ?_)
    exact Nat.squarefree_iff_prime_squarefree.mp sf q hq (dvd_mul_of_dvd_right h P)
  have small : 3 ≤ n.primeFactors.card := by
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors] at hc
    have h := card_union_le ({P} : Finset ℕ) n.primeFactors
    rw [card_singleton] at h
    omega
  have hpn : ¬ P ∣ n := fun h => Nat.squarefree_iff_prime_squarefree.mp sf P hp
    (Nat.mul_dvd_mul_left P h)
  have hshift : P-1 ∣ n-1 := by
    have h := localCond P hp (dvd_mul_right _ _)
    have e : P*n-1 = (P-1)*n+(n-1) := by
      rw [Nat.sub_mul, one_mul]
      have hle : n ≤ P*n := by simpa using Nat.mul_le_mul_right n hp.pos
      omega
    rw [e] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h
  have hlt : P < n := by
    have hle := Nat.le_of_dvd (by omega) hshift
    have hne : P ≠ n := fun h => hpn (h ▸ dvd_refl P)
    omega
  rw [Nat.mul_div_cancel_left n hp.pos] at hf
  by_contra! unique
  have pass (q : ℕ) (hq : q ∈ n.primeFactors) : q ∣ P*n/q-1 := by
    obtain ⟨hq',d,-⟩ := Nat.mem_primeFactors.mp hq
    exact unique q hq' (dvd_mul_of_dvd_right d P) (fun h => hpn (h ▸ d))
  obtain ⟨k,hk⟩ := reciprocal hp hn hs pass
  obtain ⟨r,j,hr,hnr,hej,hjk⟩ := descend hp hlt hshift hk
  obtain ⟨hl,first⟩ := best hk
  obtain ⟨hl',second⟩ := best hjk
  have hnum := records n hs small P k r j hp hlt hr hnr hej
    (fun q hq => localCond q (Nat.prime_of_mem_primeFactors hq)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) P))
    hl (fun c s hpos hle => first c s hpos (by omega))
    hl' (fun c s hpos hle => second c s hpos (by omega))
  have hd : P ∣ r+1 := by
    have h := dvd_mul_of_dvd_right hnum r
    rw [mul_add,hjk,mul_one,add_assoc,add_comm 1 r] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr h
  apply hf
  rw [show n-1 = (P-1)*(r+1) by rw [Nat.mul_succ]; omega]
  exact dvd_mul_of_dvd_right hd _

end OMA.R_oeis_a309268_R1_H2_R1_H2_R2
