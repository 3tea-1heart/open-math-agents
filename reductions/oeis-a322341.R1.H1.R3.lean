import OMAReductions.R_oeis_a322341_R1

/-!
# A322341. Earlier choices forced by decimal doubling

Credit: @bjquinn. Parent by @perturbedmuffin (#118671). The initial
invariants are adapted from the merged R1.H2 file by @AaronChapman
(#221082, same text in @joaonevess #142538 and #164339).

Write F(x) = 2x, adding one if doubling increases the decimal length.
If F(x) is chosen with quotient one, the cheaper label x was eligible
at that start. Its earlier ending must be a positive multiple of x
strictly below 2x, hence x itself. Thus the single occurrence in H1
forces a whole chain of earlier choices, in order.

H1 contains no modulus. H2 concerns only arithmetic, without the greedy
sequence. One approach to H2 is to code the carries of doubling by an
irrational rotation. If w(j+1) = 2w(j) + e(j), these bits are the
increments of the decimal length, and w(j) = floor(2^j * alpha) with
alpha = w(0) + sum e(j)/2^(j+1). For the odd part of m take blocks
with 2^r = 1 modulo that part, r at least 2. A one-sided change at an
interior floor discontinuity changes the block translation by a power
of 2. This suggests minimality of the finite group extension. The
power-of-two component uses the preceding carry bits.
-/

namespace OMA.R_oeis_a322341_R1_H1_R3

open OMA.S_oeis_a322341
open OMA.R_oeis_a322341_R1 (mem_pre_mono mem_pre_succ)

/-- Labels obtained by arbitrarily many lifts occur with quotient one. -/
def H1 : Prop :=
  ∀ F : ℕ → ℕ, (∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1) →
    ∀ n : ℕ, ∃ x i : ℕ, 0 < x ∧ next (pre i) = F^[n] x ∧
      ((pre (i+1)).map ndig).sum = F^[n] x

/-- Uniform hitting along the arithmetic orbit of decimal doubling. -/
def H2 : Prop :=
  ∀ F : ℕ → ℕ, (∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1) →
    ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ x : ℕ, 0 < x →
      ∃ j ≤ K, m ∣ (F^[j] x - ndig (F^[j] x)) + ndig m

theorem ndig_pos {x : ℕ} (hx : 0 < x) : 0 < ndig x := by
  unfold ndig
  have h : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  exact List.length_pos_of_ne_nil h

theorem ndig_mono {u v : ℕ} (h : u ≤ v) : ndig u ≤ ndig v := Nat.le_length_digits_le 10 u v h

theorem ndig_le_of_lt {n k : ℕ} (h : n < 10 ^ k) : ndig n ≤ k :=
  (Nat.digits_length_le_iff (by norm_num) n).mpr h

theorem ndig_one : ndig 1 = 1 := by
  norm_num [ndig]

theorem exists_cand (S : ℕ) : ∃ m, 0 < m ∧ m = S + ndig m := by
  have hex : ∃ m, 0 < m ∧ S + ndig m ≤ m := by
    refine ⟨2 * 10 ^ (S + 1), by positivity, ?_⟩
    have hp : 10 ^ (S + 2) = 10 ^ (S + 1) * 10 := pow_succ 10 (S + 1)
    have hpos : 0 < 10 ^ (S + 1) := by positivity
    have h1 : ndig (2 * 10 ^ (S + 1)) ≤ S + 2 := ndig_le_of_lt (by omega)
    have h2 : S + 1 < 10 ^ (S + 1) := Nat.lt_pow_self (by norm_num)
    omega
  classical
  have hm : 0 < Nat.find hex ∧ S + ndig (Nat.find hex) ≤ Nat.find hex := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, ?_⟩
  rcases Nat.lt_or_ge 1 (Nat.find hex) with h1 | h1
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hmono := ndig_mono (show Nat.find hex - 1 ≤ Nat.find hex by omega)
    have h3 : ¬ (S + ndig (Nat.find hex - 1) ≤ Nat.find hex - 1) := fun h => hmin ⟨by omega, h⟩
    omega
  · have hm1 : Nat.find hex = 1 := by omega
    have h4 := ndig_one
    rw [hm1] at hm ⊢
    omega

theorem T_succ (n : ℕ) :
    ((pre (n + 1)).map ndig).sum = ((pre n).map ndig).sum + ndig (next (pre n)) := by
  simp [pre]

theorem next_spec (n : ℕ) (ih : ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum) :
    0 < next (pre n) ∧ next (pre n) ∉ pre n ∧
      next (pre n) ∣ ((pre n).map ndig).sum + ndig (next (pre n)) := by
  obtain ⟨m, hm0, hm⟩ := exists_cand ((pre n).map ndig).sum
  have hne : {m : ℕ | 0 < m ∧ m ∉ pre n ∧ m ∣ ((pre n).map ndig).sum + ndig m}.Nonempty := by
    refine ⟨m, hm0, fun hmem => ?_, ?_⟩
    · have h1 := ih m hmem
      have h2 := ndig_pos hm0
      omega
    · exact Dvd.intro 1 (by rw [mul_one]; exact hm)
  exact Nat.sInf_mem hne

theorem inv : ∀ n, ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum
  | 0 => by simp [pre]
  | n + 1 => by
    have ih := inv n
    have hnext := next_spec n ih
    intro x hx
    rw [T_succ]
    rcases mem_pre_succ.1 hx with h | h
    · have := ih x h
      omega
    · rw [h]
      refine ⟨hnext.1, Nat.le_of_dvd ?_ hnext.2.2⟩
      have := ndig_pos hnext.1
      omega

lemma legal (n : ℕ) : 0 < next (pre n) ∧ next (pre n) ∉ pre n ∧
    next (pre n) ∣ ((pre n).map ndig).sum + ndig (next (pre n)) :=
  next_spec n (inv n)

lemma used {x n : ℕ} (hx : x ∈ pre n) : ∃ i < n, next (pre i) = x := by
  induction n with
  | zero => simp [pre] at hx
  | succ n ih =>
    rcases mem_pre_succ.mp hx with h | h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, h.symm⟩


lemma inc : StrictMono (fun i => ((pre i).map ndig).sum) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [T_succ]
  exact Nat.lt_add_of_pos_right (ndig_pos (legal i).1)

lemma digit_upper (x : ℕ) : x < 10^ndig x := Nat.lt_base_pow_length_digits (by decide)

lemma lift_eq (F : ℕ → ℕ)
    (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    (x : ℕ) :
    2*x + ndig (F x) = F x + ndig x ∧ 2*x ≤ F x := by
  rw [hF]
  split
  · rename_i h
    omega
  · rename_i h
    have low := ndig_mono (show x ≤ 2*x by omega)
    have low' := ndig_mono (show 2*x ≤ 2*x+1 by omega)
    have high := ndig_le_of_lt (show 2*x+1 < 10^(ndig x+1) by
      rw [pow_succ]
      have := digit_upper x
      omega)
    omega

lemma earlier {x y i : ℕ} (hx : 0 < x) (hy : x < y)
    (eq : 2*x + ndig y = y + ndig x) (hi : next (pre i) = y)
    (he : ((pre (i+1)).map ndig).sum = y) :
    ∃ j < i, next (pre j) = x ∧ ((pre (j+1)).map ndig).sum = x := by
  rw [T_succ,hi] at he
  have hs : ((pre i).map ndig).sum + ndig x = 2*x := by omega
  have mem : x ∈ pre i := by
    by_contra h
    have hd : x ∣ ((pre i).map ndig).sum + ndig x := by rw [hs]; exact dvd_mul_left _ _
    have : next (pre i) ≤ x := Nat.sInf_le ⟨hx,h,hd⟩
    omega
  obtain ⟨j,hj,hjx⟩ := used mem
  have hdiv : x ∣ ((pre (j+1)).map ndig).sum := by
    rw [T_succ,← hjx]
    exact (legal j).2.2
  have hlt : ((pre (j+1)).map ndig).sum < 2*x := by
    rw [T_succ,hjx,← hs]
    exact Nat.add_lt_add_right (inc hj) _
  obtain ⟨p,hp⟩ := hdiv
  have hpp : 0 < p := by
    have hpos : 0 < ((pre (j+1)).map ndig).sum := by
      rw [T_succ,hjx]
      have := ndig_pos hx
      omega
    by_contra! h
    rw [show p = 0 by omega, mul_zero] at hp
    omega
  rw [hp,Nat.mul_comm 2 x] at hlt
  have hpt : p < 2 := Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨j,hj,hjx,by rw [hp,show p = 1 by omega,mul_one]⟩

lemma lift_pos (F : ℕ → ℕ) (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < F^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_lt_of_le (Nat.mul_pos (by decide) ih) (lift_eq F hF _).2

lemma ancestors (F : ℕ → ℕ) (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    {x : ℕ} (hx : 0 < x) (n i : ℕ) (hi : next (pre i) = F^[n] x)
    (he : ((pre (i+1)).map ndig).sum = F^[n] x) :
    n ≤ i ∧ ∀ j ≤ n, ∃ t ≥ j, next (pre t) = F^[j] x ∧
      ((pre (t+1)).map ndig).sum = F^[j] x := by
  induction n generalizing i with
  | zero =>
    refine ⟨by omega,fun j hj => ?_⟩
    rw [show j = 0 by omega]
    exact ⟨i,by omega,hi,he⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hi he
    have hp := lift_pos F hF hx n
    obtain ⟨eq,lo⟩ := lift_eq F hF (F^[n] x)
    obtain ⟨k,hk,h₁,h₂⟩ := earlier hp (by omega) eq hi he
    obtain ⟨hle,old⟩ := ih k h₁ h₂
    refine ⟨by omega,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · rw [Function.iterate_succ_apply']
      exact ⟨i,by omega,hi,he⟩
    · exact old j (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a322341_R1.H1 := by
  intro h₁ h₂ m N hm
  let F : ℕ → ℕ := fun x => if ndig (2*x) = ndig x then 2*x else 2*x+1
  have hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1 := fun _ => rfl
  obtain ⟨K,hK⟩ := h₂ F hF m hm
  obtain ⟨x,i,hx,hi,he⟩ := h₁ F hF (K+N)
  obtain ⟨j,hj,hd⟩ := hK (F^[N] x) (lift_pos F hF hx N)
  obtain ⟨t,ht,htx,hte⟩ := (ancestors F hF hx _ i hi he).2 (j+N) (by omega)
  rw [T_succ,htx,Function.iterate_add_apply] at hte
  have ez : F^[j] (F^[N] x) - ndig (F^[j] (F^[N] x)) = ((pre t).map ndig).sum := by omega
  rw [ez] at hd
  exact ⟨t,by omega,hd⟩

end OMA.R_oeis_a322341_R1_H1_R3
