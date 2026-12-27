import OMAReductions.R_oeis_a267824_R1_H3_R1
import Mathlib

-- Credit: @masmt555
/-!
Independent local copy of adopted parent auxiliaries:
oeis-a267824.R1, credit @julianibarz, and
oeis-a267824.R1.H3.R1, credit @Alewawa.
Source snapshots are stored in the two .lean.txt files. Only namespace/import changed.
The new consequences start at oneStepSq below.
-/
namespace OMA.R_oeis_a267824_R1_H3_R1_H1_R1

private def W (n : ℕ) : ℕ := (2 * n - 1).choose (n - 1)

lemma prod_Ico_eq_factorial (n : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.Ico 1 n, j = (n - 1).factorial := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      rw [ih (by omega), Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]

lemma factorial_mul_prod_Ico_add (n : ℕ) (hn : 1 ≤ n) :
    n.factorial * ∏ j ∈ Finset.Ico 1 n, (n + j) = (2 * n - 1).factorial := by
  have hgen : ∀ m : ℕ, n.factorial * ∏ j ∈ Finset.Ico 1 (m + 1), (n + j) = (n + m).factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← mul_assoc, ih]
      rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.factorial_succ, mul_comm]
  have h := hgen (n - 1)
  rw [show n - 1 + 1 = n by omega, show n + (n - 1) = 2 * n - 1 by omega] at h
  exact h

lemma prod_Ico_mul_choose (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Ico 1 n, j) * (2 * n - 1).choose (n - 1) =
      ∏ j ∈ Finset.Ico 1 n, (n + j) := by
  have hfac : (2 * n - 1).choose (n - 1) * ((n - 1).factorial * n.factorial) =
      (2 * n - 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 1 by omega)
    rw [show 2 * n - 1 - (n - 1) = n by omega] at h1
    linarith
  have hmul : n.factorial * ((∏ j ∈ Finset.Ico 1 n, j) * (2 * n - 1).choose (n - 1)) =
      n.factorial * ∏ j ∈ Finset.Ico 1 n, (n + j) := by
    rw [factorial_mul_prod_Ico_add n hn, prod_Ico_eq_factorial n hn]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) hmul

lemma prod_filter_dvd_Ico (a p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℕ) :
    ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => p ∣ j), f j =
      ∏ i ∈ Finset.Ico 1 a, f (i * p) := by
  symm
  refine Finset.prod_bij (fun i _ => i * p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico, Finset.mem_filter] at hi ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_left p i⟩
    · exact Nat.mul_pos hi.1 hp
    · exact Nat.mul_lt_mul_of_pos_right hi.2 hp
  · intro i₁ _ i₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨hj1, hja⟩, ⟨i, rfl⟩⟩ := hj
    refine ⟨i, ?_, mul_comm i p⟩
    simp only [Finset.mem_Ico]
    constructor
    · by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      omega
    · exact Nat.lt_of_mul_lt_mul_left (show p * i < p * a by linarith)
  · intro i _
    rfl

lemma choose_mul_step_identity (a p : ℕ) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    (∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
        (2 * (a * p) - 1).choose (a * p - 1) =
      (2 * a - 1).choose (a - 1) *
        ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j) := by
  have hap : 1 ≤ a * p := Nat.mul_pos ha hp
  have h1 := prod_Ico_mul_choose (a * p) hap
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (a * p)) (fun j => p ∣ j) (fun j => j)] at h1
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (a * p)) (fun j => p ∣ j) (fun j => a * p + j)] at h1
  rw [prod_filter_dvd_Ico a p hp (fun j => j)] at h1
  rw [prod_filter_dvd_Ico a p hp (fun j => a * p + j)] at h1
  have hL : ∏ i ∈ Finset.Ico 1 a, (i * p) = (∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have hR : ∏ i ∈ Finset.Ico 1 a, (a * p + i * p) =
      (∏ i ∈ Finset.Ico 1 a, (a + i)) * p ^ (a - 1) := by
    have heq : ∀ i ∈ Finset.Ico 1 a, a * p + i * p = (a + i) * p := fun i _ => by ring
    rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  rw [hL, hR, ← prod_Ico_mul_choose a ha] at h1
  have hCpos : 0 < (∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) := by
    rw [prod_Ico_eq_factorial a ha]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hp)
  apply Nat.eq_of_mul_eq_mul_left hCpos
  calc ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1)) *
        ((∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
          (2 * (a * p) - 1).choose (a * p - 1))
      = ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
          (2 * (a * p) - 1).choose (a * p - 1) := by ring
    _ = (∏ i ∈ Finset.Ico 1 a, i) * (2 * a - 1).choose (a - 1) * p ^ (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j) := h1
    _ = ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1)) *
        ((2 * a - 1).choose (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j)) := by ring

lemma prod_modEq_of_forall {α : Type*} (s : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∏ x ∈ s, f x) ≡ (∏ x ∈ s, g x) [MOD m] := by
  induction s using Finset.cons_induction with
  | empty => simp [Nat.ModEq]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a t)).mul
      (ih (fun x hx => h x (Finset.mem_cons_of_mem hx)))

-- Pair the indices not divisible by p via j ↦ N - j.
private lemma pair_units (N p : ℕ) (hN : Odd N) (hpN : p ∣ N) :
    (∏ j ∈ (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j), (N + j)) ≡
      (∏ j ∈ (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j), j) [MOD N ^ 2] := by
  let S := (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j)
  have hreflect {j : ℕ} (hj : j < N) (h : ¬ p ∣ j) : ¬ p ∣ N - j := by
    intro hd
    exact h (by simpa only [Nat.sub_sub_self hj.le] using Nat.dvd_sub hpN hd)
  have hpair (f : ℕ → ℕ) :
      ∏ j ∈ S, f j = ∏ j ∈ S.filter (fun j => 2 * j < N), (f j * f (N - j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => 2 * j < N) f,
      Finset.prod_mul_distrib]
    congr 1
    symm
    refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hreflect hj.1.1.2 hj.1.2⟩, by omega⟩
    · intro j k hj hk heq
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj hk
      omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj
      obtain ⟨r, hr⟩ := hN
      refine ⟨N - j, ?_, Nat.sub_sub_self hj.1.1.2.le⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, hreflect hj.1.1.2 hj.1.2⟩, by omega⟩
    · intro j _
      rfl
  change (∏ j ∈ S, (N + j)) ≡ (∏ j ∈ S, j) [MOD N ^ 2]
  rw [hpair (N + ·), hpair (fun j => j)]
  refine prod_modEq_of_forall _ _ _ _ fun j hj => ?_
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj
  have hs : j + (N - j) = N := by omega
  rw [show (N + j) * (N + (N - j)) = 2 * N ^ 2 + j * (N - j) by
    linear_combination N * hs]
  have hz : 2 * N ^ 2 ≡ 0 [MOD N ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (N ^ 2) 2)
  simpa only [zero_add] using hz.add_right (j * (N - j))

private lemma one_prime_step {a p e : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hodd : Odd (a * p)) (hd : p ^ e ∣ a * p) :
    W (a * p) ≡ W a [MOD (p ^ e) ^ 2] := by
  let S := (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j)
  let P := ∏ j ∈ S, j
  let Q := ∏ j ∈ S, (a * p + j)
  have hid : P * W (a * p) = W a * Q := choose_mul_step_identity a p ha hp.pos
  have hQP : Q ≡ P [MOD (p ^ e) ^ 2] :=
    (pair_units _ _ hodd (dvd_mul_left p a)).of_dvd (pow_dvd_pow_of_dvd hd 2)
  have hcop : ((p ^ e) ^ 2).Coprime P := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    simp only [S, Finset.mem_filter] at hj
    exact ((hp.coprime_iff_not_dvd.mpr hj.2).pow_left e).pow_left 2
  apply Nat.ModEq.cancel_left_of_coprime hcop
  rw [hid, mul_comm P (W a)]
  exact hQP.mul_left _


theorem oneStepSq {A q : ℕ} (hA : 0 < A) (hAo : Odd A)
    (hq : q.Prime) (hqo : Odd q) :
    W (A*q) ≡ W A [MOD q^2] := by
  simpa using (one_prime_step (e := 1) hA hq (hAo.mul hqo)
    (by simpa using dvd_mul_left q A))

theorem powStripSq {q A : ℕ}
    (hA : 0 < A) (hAo : Odd A) (hq : q.Prime) (hqo : Odd q) (b : ℕ) :
    W (A*q^b) ≡ W A [MOD q^2] := by
  induction b with
  | zero => simp [Nat.ModEq]
  | succ b ih =>
    rw [show A*q^(b+1) = (A*q^b)*q by rw [pow_succ q b, mul_assoc]]
    exact (oneStepSq (Nat.mul_pos hA (pow_pos hq.pos _))
      (hAo.mul hqo.pow) hq hqo).trans ih

theorem necessarySq {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (h : W (p^(a+1)*q^b) ≡ 1 [MOD (q^(b+1))^2]) :
    W (p^(a+1)) ≡ 1 [MOD q^2] := by
  have he : q ∣ q^(b+1) := by rw [pow_succ]; exact dvd_mul_left q _
  have hd : q^2 ∣ (q^(b+1))^2 := pow_dvd_pow_of_dvd he 2
  exact (powStripSq (pow_pos hp.pos _) hpo.pow hq hqo b).symm.trans (h.of_dvd hd)


private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_263 : Nat.Prime 263 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem pow_4481_3_4480 : (3 : ZMod 4481)^4480 = (1 : ZMod 4481) := by
  have h0 : (3 : ZMod 4481)^0 = (1 : ZMod 4481) := by simp
  have h1 : (3 : ZMod 4481)^1 = (3 : ZMod 4481) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4481)^2 = (9 : ZMod 4481) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4481)^4 = (81 : ZMod 4481) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4481)^8 = (2080 : ZMod 4481) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4481)^17 = (2224 : ZMod 4481) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4481)^35 = (1937 : ZMod 4481) := by
    calc
      _ = (_^17)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4481)^70 = (1372 : ZMod 4481) := by
    calc
      _ = (_^35)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4481)^140 = (364 : ZMod 4481) := by
    calc
      _ = (_^70)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4481)^280 = (2547 : ZMod 4481) := by
    calc
      _ = (_^140)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4481)^560 = (3202 : ZMod 4481) := by
    calc
      _ = (_^280)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 4481)^1120 = (276 : ZMod 4481) := by
    calc
      _ = (_^560)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 4481)^2240 = (4480 : ZMod 4481) := by
    calc
      _ = (_^1120)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 4481)^4480 = (1 : ZMod 4481) := by
    calc
      _ = (_^2240)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_4481_3_2240 : (3 : ZMod 4481)^2240 = (4480 : ZMod 4481) := by
  have h0 : (3 : ZMod 4481)^0 = (1 : ZMod 4481) := by simp
  have h1 : (3 : ZMod 4481)^1 = (3 : ZMod 4481) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4481)^2 = (9 : ZMod 4481) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4481)^4 = (81 : ZMod 4481) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4481)^8 = (2080 : ZMod 4481) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4481)^17 = (2224 : ZMod 4481) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4481)^35 = (1937 : ZMod 4481) := by
    calc
      _ = (_^17)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4481)^70 = (1372 : ZMod 4481) := by
    calc
      _ = (_^35)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4481)^140 = (364 : ZMod 4481) := by
    calc
      _ = (_^70)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4481)^280 = (2547 : ZMod 4481) := by
    calc
      _ = (_^140)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4481)^560 = (3202 : ZMod 4481) := by
    calc
      _ = (_^280)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 4481)^1120 = (276 : ZMod 4481) := by
    calc
      _ = (_^560)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 4481)^2240 = (4480 : ZMod 4481) := by
    calc
      _ = (_^1120)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem pow_4481_3_896 : (3 : ZMod 4481)^896 = (475 : ZMod 4481) := by
  have h0 : (3 : ZMod 4481)^0 = (1 : ZMod 4481) := by simp
  have h1 : (3 : ZMod 4481)^1 = (3 : ZMod 4481) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4481)^3 = (27 : ZMod 4481) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4481)^7 = (2187 : ZMod 4481) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4481)^14 = (1742 : ZMod 4481) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4481)^28 = (927 : ZMod 4481) := by
    calc
      _ = (_^14)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4481)^56 = (3458 : ZMod 4481) := by
    calc
      _ = (_^28)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4481)^112 = (2456 : ZMod 4481) := by
    calc
      _ = (_^56)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4481)^224 = (510 : ZMod 4481) := by
    calc
      _ = (_^112)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4481)^448 = (202 : ZMod 4481) := by
    calc
      _ = (_^224)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4481)^896 = (475 : ZMod 4481) := by
    calc
      _ = (_^448)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem pow_4481_3_640 : (3 : ZMod 4481)^640 = (1591 : ZMod 4481) := by
  have h0 : (3 : ZMod 4481)^0 = (1 : ZMod 4481) := by simp
  have h1 : (3 : ZMod 4481)^1 = (3 : ZMod 4481) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4481)^2 = (9 : ZMod 4481) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4481)^5 = (243 : ZMod 4481) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4481)^10 = (796 : ZMod 4481) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4481)^20 = (1795 : ZMod 4481) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4481)^40 = (186 : ZMod 4481) := by
    calc
      _ = (_^20)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4481)^80 = (3229 : ZMod 4481) := by
    calc
      _ = (_^40)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4481)^160 = (3635 : ZMod 4481) := by
    calc
      _ = (_^80)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4481)^320 = (3237 : ZMod 4481) := by
    calc
      _ = (_^160)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4481)^640 = (1591 : ZMod 4481) := by
    calc
      _ = (_^320)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem prime_4481 : Nat.Prime 4481 := by
  apply lucas_primality 4481 (3 : ZMod 4481)
  · exact pow_4481_3_4480
  · intro q hq hd
    have hd' : q ∣ ((2^7 : ℕ) * ((5^1 : ℕ) * (7^1 : ℕ))) := by
      rw [show ((2^7 : ℕ) * ((5^1 : ℕ) * (7^1 : ℕ))) = 4481-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (3 : ZMod 4481)^2240 ≠ 1
      rw [pow_4481_3_2240]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL2
        subst q
        change (3 : ZMod 4481)^896 ≠ 1
        rw [pow_4481_3_896]
        decide +kernel
      · have heq : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hdR2
        subst q
        change (3 : ZMod 4481)^640 ≠ 1
        rw [pow_4481_3_640]
        decide +kernel

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem pow_4129_13_4128 : (13 : ZMod 4129)^4128 = (1 : ZMod 4129) := by
  have h0 : (13 : ZMod 4129)^0 = (1 : ZMod 4129) := by simp
  have h1 : (13 : ZMod 4129)^1 = (13 : ZMod 4129) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 4129)^2 = (169 : ZMod 4129) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 4129)^4 = (3787 : ZMod 4129) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 4129)^8 = (1352 : ZMod 4129) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 4129)^16 = (2886 : ZMod 4129) := by
    calc
      _ = (_^8)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 4129)^32 = (803 : ZMod 4129) := by
    calc
      _ = (_^16)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 4129)^64 = (685 : ZMod 4129) := by
    calc
      _ = (_^32)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 4129)^129 = (1392 : ZMod 4129) := by
    calc
      _ = (_^64)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 4129)^258 = (1163 : ZMod 4129) := by
    calc
      _ = (_^129)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 4129)^516 = (2386 : ZMod 4129) := by
    calc
      _ = (_^258)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (13 : ZMod 4129)^1032 = (3234 : ZMod 4129) := by
    calc
      _ = (_^516)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (13 : ZMod 4129)^2064 = (4128 : ZMod 4129) := by
    calc
      _ = (_^1032)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (13 : ZMod 4129)^4128 = (1 : ZMod 4129) := by
    calc
      _ = (_^2064)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_4129_13_2064 : (13 : ZMod 4129)^2064 = (4128 : ZMod 4129) := by
  have h0 : (13 : ZMod 4129)^0 = (1 : ZMod 4129) := by simp
  have h1 : (13 : ZMod 4129)^1 = (13 : ZMod 4129) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 4129)^2 = (169 : ZMod 4129) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 4129)^4 = (3787 : ZMod 4129) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 4129)^8 = (1352 : ZMod 4129) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 4129)^16 = (2886 : ZMod 4129) := by
    calc
      _ = (_^8)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 4129)^32 = (803 : ZMod 4129) := by
    calc
      _ = (_^16)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 4129)^64 = (685 : ZMod 4129) := by
    calc
      _ = (_^32)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 4129)^129 = (1392 : ZMod 4129) := by
    calc
      _ = (_^64)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 4129)^258 = (1163 : ZMod 4129) := by
    calc
      _ = (_^129)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 4129)^516 = (2386 : ZMod 4129) := by
    calc
      _ = (_^258)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (13 : ZMod 4129)^1032 = (3234 : ZMod 4129) := by
    calc
      _ = (_^516)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (13 : ZMod 4129)^2064 = (4128 : ZMod 4129) := by
    calc
      _ = (_^1032)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem pow_4129_13_1376 : (13 : ZMod 4129)^1376 = (2149 : ZMod 4129) := by
  have h0 : (13 : ZMod 4129)^0 = (1 : ZMod 4129) := by simp
  have h1 : (13 : ZMod 4129)^1 = (13 : ZMod 4129) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 4129)^2 = (169 : ZMod 4129) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 4129)^5 = (3812 : ZMod 4129) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 4129)^10 = (1393 : ZMod 4129) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 4129)^21 = (1776 : ZMod 4129) := by
    calc
      _ = (_^10)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 4129)^43 = (3318 : ZMod 4129) := by
    calc
      _ = (_^21)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 4129)^86 = (1210 : ZMod 4129) := by
    calc
      _ = (_^43)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 4129)^172 = (2434 : ZMod 4129) := by
    calc
      _ = (_^86)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 4129)^344 = (3370 : ZMod 4129) := by
    calc
      _ = (_^172)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 4129)^688 = (2150 : ZMod 4129) := by
    calc
      _ = (_^344)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (13 : ZMod 4129)^1376 = (2149 : ZMod 4129) := by
    calc
      _ = (_^688)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  exact h11

private theorem pow_4129_13_96 : (13 : ZMod 4129)^96 = (898 : ZMod 4129) := by
  have h0 : (13 : ZMod 4129)^0 = (1 : ZMod 4129) := by simp
  have h1 : (13 : ZMod 4129)^1 = (13 : ZMod 4129) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 4129)^3 = (2197 : ZMod 4129) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 4129)^6 = (8 : ZMod 4129) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 4129)^12 = (64 : ZMod 4129) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 4129)^24 = (4096 : ZMod 4129) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 4129)^48 = (1089 : ZMod 4129) := by
    calc
      _ = (_^24)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 4129)^96 = (898 : ZMod 4129) := by
    calc
      _ = (_^48)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  exact h7

private theorem prime_4129 : Nat.Prime 4129 := by
  apply lucas_primality 4129 (13 : ZMod 4129)
  · exact pow_4129_13_4128
  · intro q hq hd
    have hd' : q ∣ ((2^5 : ℕ) * ((3^1 : ℕ) * (43^1 : ℕ))) := by
      rw [show ((2^5 : ℕ) * ((3^1 : ℕ) * (43^1 : ℕ))) = 4129-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (13 : ZMod 4129)^2064 ≠ 1
      rw [pow_4129_13_2064]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL2
        subst q
        change (13 : ZMod 4129)^1376 ≠ 1
        rw [pow_4129_13_1376]
        decide +kernel
      · have heq : q = 43 := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hdR2
        subst q
        change (13 : ZMod 4129)^96 ≠ 1
        rw [pow_4129_13_96]
        decide +kernel

private theorem pow_49549_6_49548 : (6 : ZMod 49549)^49548 = (1 : ZMod 49549) := by
  have h0 : (6 : ZMod 49549)^0 = (1 : ZMod 49549) := by simp
  have h1 : (6 : ZMod 49549)^1 = (6 : ZMod 49549) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 49549)^3 = (216 : ZMod 49549) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 49549)^6 = (46656 : ZMod 49549) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 49549)^12 = (45217 : ZMod 49549) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 49549)^24 = (36702 : ZMod 49549) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 49549)^48 = (47239 : ZMod 49549) := by
    calc
      _ = (_^24)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 49549)^96 = (34357 : ZMod 49549) := by
    calc
      _ = (_^48)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 49549)^193 = (35281 : ZMod 49549) := by
    calc
      _ = (_^96)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 49549)^387 = (22545 : ZMod 49549) := by
    calc
      _ = (_^193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 49549)^774 = (3383 : ZMod 49549) := by
    calc
      _ = (_^387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 49549)^1548 = (48419 : ZMod 49549) := by
    calc
      _ = (_^774)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 49549)^3096 = (38175 : ZMod 49549) := by
    calc
      _ = (_^1548)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 49549)^6193 = (22171 : ZMod 49549) := by
    calc
      _ = (_^3096)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 49549)^12387 = (14319 : ZMod 49549) := by
    calc
      _ = (_^6193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (6 : ZMod 49549)^24774 = (49548 : ZMod 49549) := by
    calc
      _ = (_^12387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (6 : ZMod 49549)^49548 = (1 : ZMod 49549) := by
    calc
      _ = (_^24774)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  exact h16

private theorem pow_49549_6_24774 : (6 : ZMod 49549)^24774 = (49548 : ZMod 49549) := by
  have h0 : (6 : ZMod 49549)^0 = (1 : ZMod 49549) := by simp
  have h1 : (6 : ZMod 49549)^1 = (6 : ZMod 49549) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 49549)^3 = (216 : ZMod 49549) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 49549)^6 = (46656 : ZMod 49549) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 49549)^12 = (45217 : ZMod 49549) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 49549)^24 = (36702 : ZMod 49549) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 49549)^48 = (47239 : ZMod 49549) := by
    calc
      _ = (_^24)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 49549)^96 = (34357 : ZMod 49549) := by
    calc
      _ = (_^48)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 49549)^193 = (35281 : ZMod 49549) := by
    calc
      _ = (_^96)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 49549)^387 = (22545 : ZMod 49549) := by
    calc
      _ = (_^193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 49549)^774 = (3383 : ZMod 49549) := by
    calc
      _ = (_^387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 49549)^1548 = (48419 : ZMod 49549) := by
    calc
      _ = (_^774)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 49549)^3096 = (38175 : ZMod 49549) := by
    calc
      _ = (_^1548)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 49549)^6193 = (22171 : ZMod 49549) := by
    calc
      _ = (_^3096)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 49549)^12387 = (14319 : ZMod 49549) := by
    calc
      _ = (_^6193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (6 : ZMod 49549)^24774 = (49548 : ZMod 49549) := by
    calc
      _ = (_^12387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  exact h15

private theorem pow_49549_6_16516 : (6 : ZMod 49549)^16516 = (42415 : ZMod 49549) := by
  have h0 : (6 : ZMod 49549)^0 = (1 : ZMod 49549) := by simp
  have h1 : (6 : ZMod 49549)^1 = (6 : ZMod 49549) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 49549)^2 = (36 : ZMod 49549) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 49549)^4 = (1296 : ZMod 49549) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 49549)^8 = (44499 : ZMod 49549) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 49549)^16 = (34314 : ZMod 49549) := by
    calc
      _ = (_^8)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 49549)^32 = (17709 : ZMod 49549) := by
    calc
      _ = (_^16)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 49549)^64 = (13060 : ZMod 49549) := by
    calc
      _ = (_^32)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 49549)^129 = (46103 : ZMod 49549) := by
    calc
      _ = (_^64)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 49549)^258 = (32705 : ZMod 49549) := by
    calc
      _ = (_^129)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 49549)^516 = (2762 : ZMod 49549) := by
    calc
      _ = (_^258)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 49549)^1032 = (47647 : ZMod 49549) := by
    calc
      _ = (_^516)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 49549)^2064 = (527 : ZMod 49549) := by
    calc
      _ = (_^1032)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 49549)^4129 = (31257 : ZMod 49549) := by
    calc
      _ = (_^2064)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 49549)^8258 = (42416 : ZMod 49549) := by
    calc
      _ = (_^4129)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (6 : ZMod 49549)^16516 = (42415 : ZMod 49549) := by
    calc
      _ = (_^8258)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  exact h15

private theorem pow_49549_6_12 : (6 : ZMod 49549)^12 = (45217 : ZMod 49549) := by
  have h0 : (6 : ZMod 49549)^0 = (1 : ZMod 49549) := by simp
  have h1 : (6 : ZMod 49549)^1 = (6 : ZMod 49549) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 49549)^3 = (216 : ZMod 49549) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 49549)^6 = (46656 : ZMod 49549) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 49549)^12 = (45217 : ZMod 49549) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  exact h4

private theorem prime_49549 : Nat.Prime 49549 := by
  apply lucas_primality 49549 (6 : ZMod 49549)
  · exact pow_49549_6_49548
  · intro q hq hd
    have hd' : q ∣ ((2^2 : ℕ) * ((3^1 : ℕ) * (4129^1 : ℕ))) := by
      rw [show ((2^2 : ℕ) * ((3^1 : ℕ) * (4129^1 : ℕ))) = 49549-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (6 : ZMod 49549)^24774 ≠ 1
      rw [pow_49549_6_24774]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL2
        subst q
        change (6 : ZMod 49549)^16516 ≠ 1
        rw [pow_49549_6_16516]
        decide +kernel
      · have heq : q = 4129 := Nat.prime_eq_prime_of_dvd_pow hq prime_4129 hdR2
        subst q
        change (6 : ZMod 49549)^12 ≠ 1
        rw [pow_49549_6_12]
        decide +kernel

private theorem pow_198197_2_198196 : (2 : ZMod 198197)^198196 = (1 : ZMod 198197) := by
  have h0 : (2 : ZMod 198197)^0 = (1 : ZMod 198197) := by simp
  have h1 : (2 : ZMod 198197)^1 = (2 : ZMod 198197) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 198197)^3 = (8 : ZMod 198197) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 198197)^6 = (64 : ZMod 198197) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 198197)^12 = (4096 : ZMod 198197) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 198197)^24 = (128668 : ZMod 198197) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 198197)^48 = (58814 : ZMod 198197) := by
    calc
      _ = (_^24)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 198197)^96 = (152552 : ZMod 198197) := by
    calc
      _ = (_^48)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 198197)^193 = (38322 : ZMod 198197) := by
    calc
      _ = (_^96)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 198197)^387 = (70025 : ZMod 198197) := by
    calc
      _ = (_^193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 198197)^774 = (106845 : ZMod 198197) := by
    calc
      _ = (_^387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 198197)^1548 = (103219 : ZMod 198197) := by
    calc
      _ = (_^774)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 198197)^3096 = (82226 : ZMod 198197) := by
    calc
      _ = (_^1548)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 198197)^6193 = (41630 : ZMod 198197) := by
    calc
      _ = (_^3096)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 198197)^12387 = (44664 : ZMod 198197) := by
    calc
      _ = (_^6193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 198197)^24774 = (20091 : ZMod 198197) := by
    calc
      _ = (_^12387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 198197)^49549 = (40181 : ZMod 198197) := by
    calc
      _ = (_^24774)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 198197)^99098 = (198196 : ZMod 198197) := by
    calc
      _ = (_^49549)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 198197)^198196 = (1 : ZMod 198197) := by
    calc
      _ = (_^99098)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_198197_2_99098 : (2 : ZMod 198197)^99098 = (198196 : ZMod 198197) := by
  have h0 : (2 : ZMod 198197)^0 = (1 : ZMod 198197) := by simp
  have h1 : (2 : ZMod 198197)^1 = (2 : ZMod 198197) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 198197)^3 = (8 : ZMod 198197) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 198197)^6 = (64 : ZMod 198197) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 198197)^12 = (4096 : ZMod 198197) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 198197)^24 = (128668 : ZMod 198197) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 198197)^48 = (58814 : ZMod 198197) := by
    calc
      _ = (_^24)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 198197)^96 = (152552 : ZMod 198197) := by
    calc
      _ = (_^48)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 198197)^193 = (38322 : ZMod 198197) := by
    calc
      _ = (_^96)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 198197)^387 = (70025 : ZMod 198197) := by
    calc
      _ = (_^193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 198197)^774 = (106845 : ZMod 198197) := by
    calc
      _ = (_^387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 198197)^1548 = (103219 : ZMod 198197) := by
    calc
      _ = (_^774)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 198197)^3096 = (82226 : ZMod 198197) := by
    calc
      _ = (_^1548)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 198197)^6193 = (41630 : ZMod 198197) := by
    calc
      _ = (_^3096)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 198197)^12387 = (44664 : ZMod 198197) := by
    calc
      _ = (_^6193)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 198197)^24774 = (20091 : ZMod 198197) := by
    calc
      _ = (_^12387)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 198197)^49549 = (40181 : ZMod 198197) := by
    calc
      _ = (_^24774)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 198197)^99098 = (198196 : ZMod 198197) := by
    calc
      _ = (_^49549)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_198197_2_4 : (2 : ZMod 198197)^4 = (16 : ZMod 198197) := by
  have h0 : (2 : ZMod 198197)^0 = (1 : ZMod 198197) := by simp
  have h1 : (2 : ZMod 198197)^1 = (2 : ZMod 198197) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 198197)^2 = (4 : ZMod 198197) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 198197)^4 = (16 : ZMod 198197) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  exact h3

private theorem prime_198197 : Nat.Prime 198197 := by
  apply lucas_primality 198197 (2 : ZMod 198197)
  · exact pow_198197_2_198196
  · intro q hq hd
    have hd' : q ∣ ((2^2 : ℕ) * (49549^1 : ℕ)) := by
      rw [show ((2^2 : ℕ) * (49549^1 : ℕ)) = 198197-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL2 | hdR2
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL2
      subst q
      change (2 : ZMod 198197)^99098 ≠ 1
      rw [pow_198197_2_99098]
      decide +kernel
    · have heq : q = 49549 := Nat.prime_eq_prime_of_dvd_pow hq prime_49549 hdR2
      subst q
      change (2 : ZMod 198197)^4 ≠ 1
      rw [pow_198197_2_4]
      decide +kernel

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem pow_4817_3_4816 : (3 : ZMod 4817)^4816 = (1 : ZMod 4817) := by
  have h0 : (3 : ZMod 4817)^0 = (1 : ZMod 4817) := by simp
  have h1 : (3 : ZMod 4817)^1 = (3 : ZMod 4817) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4817)^2 = (9 : ZMod 4817) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4817)^4 = (81 : ZMod 4817) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4817)^9 = (415 : ZMod 4817) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4817)^18 = (3630 : ZMod 4817) := by
    calc
      _ = (_^9)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4817)^37 = (2398 : ZMod 4817) := by
    calc
      _ = (_^18)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4817)^75 = (1535 : ZMod 4817) := by
    calc
      _ = (_^37)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4817)^150 = (712 : ZMod 4817) := by
    calc
      _ = (_^75)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4817)^301 = (3477 : ZMod 4817) := by
    calc
      _ = (_^150)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4817)^602 = (3676 : ZMod 4817) := by
    calc
      _ = (_^301)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 4817)^1204 = (1291 : ZMod 4817) := by
    calc
      _ = (_^602)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 4817)^2408 = (4816 : ZMod 4817) := by
    calc
      _ = (_^1204)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 4817)^4816 = (1 : ZMod 4817) := by
    calc
      _ = (_^2408)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_4817_3_2408 : (3 : ZMod 4817)^2408 = (4816 : ZMod 4817) := by
  have h0 : (3 : ZMod 4817)^0 = (1 : ZMod 4817) := by simp
  have h1 : (3 : ZMod 4817)^1 = (3 : ZMod 4817) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4817)^2 = (9 : ZMod 4817) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4817)^4 = (81 : ZMod 4817) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4817)^9 = (415 : ZMod 4817) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4817)^18 = (3630 : ZMod 4817) := by
    calc
      _ = (_^9)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4817)^37 = (2398 : ZMod 4817) := by
    calc
      _ = (_^18)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4817)^75 = (1535 : ZMod 4817) := by
    calc
      _ = (_^37)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4817)^150 = (712 : ZMod 4817) := by
    calc
      _ = (_^75)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4817)^301 = (3477 : ZMod 4817) := by
    calc
      _ = (_^150)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4817)^602 = (3676 : ZMod 4817) := by
    calc
      _ = (_^301)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 4817)^1204 = (1291 : ZMod 4817) := by
    calc
      _ = (_^602)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 4817)^2408 = (4816 : ZMod 4817) := by
    calc
      _ = (_^1204)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem pow_4817_3_688 : (3 : ZMod 4817)^688 = (1517 : ZMod 4817) := by
  have h0 : (3 : ZMod 4817)^0 = (1 : ZMod 4817) := by simp
  have h1 : (3 : ZMod 4817)^1 = (3 : ZMod 4817) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4817)^2 = (9 : ZMod 4817) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4817)^5 = (243 : ZMod 4817) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4817)^10 = (1245 : ZMod 4817) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4817)^21 = (1670 : ZMod 4817) := by
    calc
      _ = (_^10)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4817)^43 = (4388 : ZMod 4817) := by
    calc
      _ = (_^21)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4817)^86 = (995 : ZMod 4817) := by
    calc
      _ = (_^43)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 4817)^172 = (2540 : ZMod 4817) := by
    calc
      _ = (_^86)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 4817)^344 = (1637 : ZMod 4817) := by
    calc
      _ = (_^172)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 4817)^688 = (1517 : ZMod 4817) := by
    calc
      _ = (_^344)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem pow_4817_3_112 : (3 : ZMod 4817)^112 = (742 : ZMod 4817) := by
  have h0 : (3 : ZMod 4817)^0 = (1 : ZMod 4817) := by simp
  have h1 : (3 : ZMod 4817)^1 = (3 : ZMod 4817) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 4817)^3 = (27 : ZMod 4817) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 4817)^7 = (2187 : ZMod 4817) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 4817)^14 = (4505 : ZMod 4817) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 4817)^28 = (1004 : ZMod 4817) := by
    calc
      _ = (_^14)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 4817)^56 = (1263 : ZMod 4817) := by
    calc
      _ = (_^28)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 4817)^112 = (742 : ZMod 4817) := by
    calc
      _ = (_^56)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  exact h7

private theorem prime_4817 : Nat.Prime 4817 := by
  apply lucas_primality 4817 (3 : ZMod 4817)
  · exact pow_4817_3_4816
  · intro q hq hd
    have hd' : q ∣ ((2^4 : ℕ) * ((7^1 : ℕ) * (43^1 : ℕ))) := by
      rw [show ((2^4 : ℕ) * ((7^1 : ℕ) * (43^1 : ℕ))) = 4817-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (3 : ZMod 4817)^2408 ≠ 1
      rw [pow_4817_3_2408]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hdL2
        subst q
        change (3 : ZMod 4817)^688 ≠ 1
        rw [pow_4817_3_688]
        decide +kernel
      · have heq : q = 43 := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hdR2
        subst q
        change (3 : ZMod 4817)^112 ≠ 1
        rw [pow_4817_3_112]
        decide +kernel

private theorem prime_439 : Nat.Prime 439 := by norm_num

private theorem pow_70241_6_70240 : (6 : ZMod 70241)^70240 = (1 : ZMod 70241) := by
  have h0 : (6 : ZMod 70241)^0 = (1 : ZMod 70241) := by simp
  have h1 : (6 : ZMod 70241)^1 = (6 : ZMod 70241) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 70241)^2 = (36 : ZMod 70241) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 70241)^4 = (1296 : ZMod 70241) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 70241)^8 = (64073 : ZMod 70241) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 70241)^17 = (52335 : ZMod 70241) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 70241)^34 = (44912 : ZMod 70241) := by
    calc
      _ = (_^17)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 70241)^68 = (47188 : ZMod 70241) := by
    calc
      _ = (_^34)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 70241)^137 = (54659 : ZMod 70241) := by
    calc
      _ = (_^68)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 70241)^274 = (45828 : ZMod 70241) := by
    calc
      _ = (_^137)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 70241)^548 = (69925 : ZMod 70241) := by
    calc
      _ = (_^274)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 70241)^1097 = (37208 : ZMod 70241) := by
    calc
      _ = (_^548)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 70241)^2195 = (51406 : ZMod 70241) := by
    calc
      _ = (_^1097)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 70241)^4390 = (40175 : ZMod 70241) := by
    calc
      _ = (_^2195)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 70241)^8780 = (32927 : ZMod 70241) := by
    calc
      _ = (_^4390)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (6 : ZMod 70241)^17560 = (17494 : ZMod 70241) := by
    calc
      _ = (_^8780)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (6 : ZMod 70241)^35120 = (70240 : ZMod 70241) := by
    calc
      _ = (_^17560)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (6 : ZMod 70241)^70240 = (1 : ZMod 70241) := by
    calc
      _ = (_^35120)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_70241_6_35120 : (6 : ZMod 70241)^35120 = (70240 : ZMod 70241) := by
  have h0 : (6 : ZMod 70241)^0 = (1 : ZMod 70241) := by simp
  have h1 : (6 : ZMod 70241)^1 = (6 : ZMod 70241) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 70241)^2 = (36 : ZMod 70241) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 70241)^4 = (1296 : ZMod 70241) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 70241)^8 = (64073 : ZMod 70241) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 70241)^17 = (52335 : ZMod 70241) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 70241)^34 = (44912 : ZMod 70241) := by
    calc
      _ = (_^17)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 70241)^68 = (47188 : ZMod 70241) := by
    calc
      _ = (_^34)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 70241)^137 = (54659 : ZMod 70241) := by
    calc
      _ = (_^68)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 70241)^274 = (45828 : ZMod 70241) := by
    calc
      _ = (_^137)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 70241)^548 = (69925 : ZMod 70241) := by
    calc
      _ = (_^274)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 70241)^1097 = (37208 : ZMod 70241) := by
    calc
      _ = (_^548)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 70241)^2195 = (51406 : ZMod 70241) := by
    calc
      _ = (_^1097)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 70241)^4390 = (40175 : ZMod 70241) := by
    calc
      _ = (_^2195)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 70241)^8780 = (32927 : ZMod 70241) := by
    calc
      _ = (_^4390)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (6 : ZMod 70241)^17560 = (17494 : ZMod 70241) := by
    calc
      _ = (_^8780)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (6 : ZMod 70241)^35120 = (70240 : ZMod 70241) := by
    calc
      _ = (_^17560)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  exact h16

private theorem pow_70241_6_14048 : (6 : ZMod 70241)^14048 = (45760 : ZMod 70241) := by
  have h0 : (6 : ZMod 70241)^0 = (1 : ZMod 70241) := by simp
  have h1 : (6 : ZMod 70241)^1 = (6 : ZMod 70241) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 70241)^3 = (216 : ZMod 70241) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 70241)^6 = (46656 : ZMod 70241) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 70241)^13 = (12235 : ZMod 70241) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 70241)^27 = (69924 : ZMod 70241) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 70241)^54 = (30248 : ZMod 70241) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 70241)^109 = (33910 : ZMod 70241) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 70241)^219 = (46857 : ZMod 70241) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (6 : ZMod 70241)^439 = (52108 : ZMod 70241) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (6 : ZMod 70241)^878 = (7568 : ZMod 70241) := by
    calc
      _ = (_^439)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (6 : ZMod 70241)^1756 = (28209 : ZMod 70241) := by
    calc
      _ = (_^878)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (6 : ZMod 70241)^3512 = (57633 : ZMod 70241) := by
    calc
      _ = (_^1756)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (6 : ZMod 70241)^7024 = (6281 : ZMod 70241) := by
    calc
      _ = (_^3512)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (6 : ZMod 70241)^14048 = (45760 : ZMod 70241) := by
    calc
      _ = (_^7024)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  exact h14

private theorem pow_70241_6_160 : (6 : ZMod 70241)^160 = (52915 : ZMod 70241) := by
  have h0 : (6 : ZMod 70241)^0 = (1 : ZMod 70241) := by simp
  have h1 : (6 : ZMod 70241)^1 = (6 : ZMod 70241) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (6 : ZMod 70241)^2 = (36 : ZMod 70241) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (6 : ZMod 70241)^5 = (7776 : ZMod 70241) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (6 : ZMod 70241)^10 = (58916 : ZMod 70241) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (6 : ZMod 70241)^20 = (65800 : ZMod 70241) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (6 : ZMod 70241)^40 = (55001 : ZMod 70241) := by
    calc
      _ = (_^20)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (6 : ZMod 70241)^80 = (40854 : ZMod 70241) := by
    calc
      _ = (_^40)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (6 : ZMod 70241)^160 = (52915 : ZMod 70241) := by
    calc
      _ = (_^80)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  exact h8

private theorem prime_70241 : Nat.Prime 70241 := by
  apply lucas_primality 70241 (6 : ZMod 70241)
  · exact pow_70241_6_70240
  · intro q hq hd
    have hd' : q ∣ ((2^5 : ℕ) * ((5^1 : ℕ) * (439^1 : ℕ))) := by
      rw [show ((2^5 : ℕ) * ((5^1 : ℕ) * (439^1 : ℕ))) = 70241-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (6 : ZMod 70241)^35120 ≠ 1
      rw [pow_70241_6_35120]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL2
        subst q
        change (6 : ZMod 70241)^14048 ≠ 1
        rw [pow_70241_6_14048]
        decide +kernel
      · have heq : q = 439 := Nat.prime_eq_prime_of_dvd_pow hq prime_439 hdR2
        subst q
        change (6 : ZMod 70241)^160 ≠ 1
        rw [pow_70241_6_160]
        decide +kernel

private theorem prime_101 : Nat.Prime 101 := by norm_num

private theorem prime_601 : Nat.Prime 601 := by norm_num

private theorem prime_349 : Nat.Prime 349 := by norm_num

private theorem pow_81667_3_81666 : (3 : ZMod 81667)^81666 = (1 : ZMod 81667) := by
  have h0 : (3 : ZMod 81667)^0 = (1 : ZMod 81667) := by simp
  have h1 : (3 : ZMod 81667)^1 = (3 : ZMod 81667) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 81667)^2 = (9 : ZMod 81667) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 81667)^4 = (81 : ZMod 81667) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 81667)^9 = (19683 : ZMod 81667) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 81667)^19 = (58390 : ZMod 81667) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 81667)^39 = (37886 : ZMod 81667) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 81667)^79 = (72746 : ZMod 81667) := by
    calc
      _ = (_^39)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 81667)^159 = (40082 : ZMod 81667) := by
    calc
      _ = (_^79)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 81667)^319 = (40500 : ZMod 81667) := by
    calc
      _ = (_^159)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 81667)^638 = (49972 : ZMod 81667) := by
    calc
      _ = (_^319)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 81667)^1276 = (68925 : ZMod 81667) := by
    calc
      _ = (_^638)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 81667)^2552 = (4568 : ZMod 81667) := by
    calc
      _ = (_^1276)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 81667)^5104 = (41539 : ZMod 81667) := by
    calc
      _ = (_^2552)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 81667)^10208 = (28145 : ZMod 81667) := by
    calc
      _ = (_^5104)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 81667)^20416 = (52792 : ZMod 81667) := by
    calc
      _ = (_^10208)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (3 : ZMod 81667)^40833 = (81666 : ZMod 81667) := by
    calc
      _ = (_^20416)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (3 : ZMod 81667)^81666 = (1 : ZMod 81667) := by
    calc
      _ = (_^40833)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_81667_3_40833 : (3 : ZMod 81667)^40833 = (81666 : ZMod 81667) := by
  have h0 : (3 : ZMod 81667)^0 = (1 : ZMod 81667) := by simp
  have h1 : (3 : ZMod 81667)^1 = (3 : ZMod 81667) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 81667)^2 = (9 : ZMod 81667) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 81667)^4 = (81 : ZMod 81667) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 81667)^9 = (19683 : ZMod 81667) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 81667)^19 = (58390 : ZMod 81667) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 81667)^39 = (37886 : ZMod 81667) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 81667)^79 = (72746 : ZMod 81667) := by
    calc
      _ = (_^39)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 81667)^159 = (40082 : ZMod 81667) := by
    calc
      _ = (_^79)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 81667)^319 = (40500 : ZMod 81667) := by
    calc
      _ = (_^159)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 81667)^638 = (49972 : ZMod 81667) := by
    calc
      _ = (_^319)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 81667)^1276 = (68925 : ZMod 81667) := by
    calc
      _ = (_^638)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 81667)^2552 = (4568 : ZMod 81667) := by
    calc
      _ = (_^1276)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 81667)^5104 = (41539 : ZMod 81667) := by
    calc
      _ = (_^2552)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 81667)^10208 = (28145 : ZMod 81667) := by
    calc
      _ = (_^5104)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 81667)^20416 = (52792 : ZMod 81667) := by
    calc
      _ = (_^10208)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (3 : ZMod 81667)^40833 = (81666 : ZMod 81667) := by
    calc
      _ = (_^20416)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  exact h16

private theorem pow_81667_3_27222 : (3 : ZMod 81667)^27222 = (38354 : ZMod 81667) := by
  have h0 : (3 : ZMod 81667)^0 = (1 : ZMod 81667) := by simp
  have h1 : (3 : ZMod 81667)^1 = (3 : ZMod 81667) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 81667)^3 = (27 : ZMod 81667) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 81667)^6 = (729 : ZMod 81667) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 81667)^13 = (42650 : ZMod 81667) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 81667)^26 = (53409 : ZMod 81667) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 81667)^53 = (5581 : ZMod 81667) := by
    calc
      _ = (_^26)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 81667)^106 = (32434 : ZMod 81667) := by
    calc
      _ = (_^53)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 81667)^212 = (11729 : ZMod 81667) := by
    calc
      _ = (_^106)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 81667)^425 = (44972 : ZMod 81667) := by
    calc
      _ = (_^212)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 81667)^850 = (79196 : ZMod 81667) := by
    calc
      _ = (_^425)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 81667)^1701 = (24115 : ZMod 81667) := by
    calc
      _ = (_^850)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 81667)^3402 = (64185 : ZMod 81667) := by
    calc
      _ = (_^1701)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 81667)^6805 = (67230 : ZMod 81667) := by
    calc
      _ = (_^3402)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 81667)^13611 = (38355 : ZMod 81667) := by
    calc
      _ = (_^6805)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 81667)^27222 = (38354 : ZMod 81667) := by
    calc
      _ = (_^13611)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  exact h15

private theorem pow_81667_3_6282 : (3 : ZMod 81667)^6282 = (29309 : ZMod 81667) := by
  have h0 : (3 : ZMod 81667)^0 = (1 : ZMod 81667) := by simp
  have h1 : (3 : ZMod 81667)^1 = (3 : ZMod 81667) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 81667)^3 = (27 : ZMod 81667) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 81667)^6 = (729 : ZMod 81667) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 81667)^12 = (41439 : ZMod 81667) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 81667)^24 = (60379 : ZMod 81667) := by
    calc
      _ = (_^12)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 81667)^49 = (26283 : ZMod 81667) := by
    calc
      _ = (_^24)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 81667)^98 = (56603 : ZMod 81667) := by
    calc
      _ = (_^49)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 81667)^196 = (21532 : ZMod 81667) := by
    calc
      _ = (_^98)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 81667)^392 = (3465 : ZMod 81667) := by
    calc
      _ = (_^196)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 81667)^785 = (3528 : ZMod 81667) := by
    calc
      _ = (_^392)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 81667)^1570 = (33400 : ZMod 81667) := by
    calc
      _ = (_^785)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 81667)^3141 = (48007 : ZMod 81667) := by
    calc
      _ = (_^1570)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 81667)^6282 = (29309 : ZMod 81667) := by
    calc
      _ = (_^3141)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_81667_3_234 : (3 : ZMod 81667)^234 = (78230 : ZMod 81667) := by
  have h0 : (3 : ZMod 81667)^0 = (1 : ZMod 81667) := by simp
  have h1 : (3 : ZMod 81667)^1 = (3 : ZMod 81667) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 81667)^3 = (27 : ZMod 81667) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 81667)^7 = (2187 : ZMod 81667) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 81667)^14 = (46283 : ZMod 81667) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 81667)^29 = (53704 : ZMod 81667) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 81667)^58 = (49511 : ZMod 81667) := by
    calc
      _ = (_^29)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 81667)^117 = (67347 : ZMod 81667) := by
    calc
      _ = (_^58)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 81667)^234 = (78230 : ZMod 81667) := by
    calc
      _ = (_^117)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  exact h8

private theorem prime_81667 : Nat.Prime 81667 := by
  apply lucas_primality 81667 (3 : ZMod 81667)
  · exact pow_81667_3_81666
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^2 : ℕ) * ((13^1 : ℕ) * (349^1 : ℕ)))) := by
      rw [show ((2^1 : ℕ) * ((3^2 : ℕ) * ((13^1 : ℕ) * (349^1 : ℕ)))) = 81667-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL4
      subst q
      change (3 : ZMod 81667)^40833 ≠ 1
      rw [pow_81667_3_40833]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL3
        subst q
        change (3 : ZMod 81667)^27222 ≠ 1
        rw [pow_81667_3_27222]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 13 := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hdL2
          subst q
          change (3 : ZMod 81667)^6282 ≠ 1
          rw [pow_81667_3_6282]
          decide +kernel
        · have heq : q = 349 := Nat.prime_eq_prime_of_dvd_pow hq prime_349 hdR2
          subst q
          change (3 : ZMod 81667)^234 ≠ 1
          rw [pow_81667_3_234]
          decide +kernel

private theorem pow_490003_2_490002 : (2 : ZMod 490003)^490002 = (1 : ZMod 490003) := by
  have h0 : (2 : ZMod 490003)^0 = (1 : ZMod 490003) := by simp
  have h1 : (2 : ZMod 490003)^1 = (2 : ZMod 490003) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 490003)^3 = (8 : ZMod 490003) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 490003)^7 = (128 : ZMod 490003) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 490003)^14 = (16384 : ZMod 490003) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 490003)^29 = (317627 : ZMod 490003) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 490003)^59 = (386918 : ZMod 490003) := by
    calc
      _ = (_^29)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 490003)^119 = (134331 : ZMod 490003) := by
    calc
      _ = (_^59)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 490003)^239 = (424169 : ZMod 490003) := by
    calc
      _ = (_^119)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 490003)^478 = (39021 : ZMod 490003) := by
    calc
      _ = (_^239)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 490003)^957 = (398240 : ZMod 490003) := by
    calc
      _ = (_^478)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 490003)^1914 = (236617 : ZMod 490003) := by
    calc
      _ = (_^957)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 490003)^3828 = (351912 : ZMod 490003) := by
    calc
      _ = (_^1914)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 490003)^7656 = (167533 : ZMod 490003) := by
    calc
      _ = (_^3828)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 490003)^15312 = (424252 : ZMod 490003) := by
    calc
      _ = (_^7656)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 490003)^30625 = (285067 : ZMod 490003) := by
    calc
      _ = (_^15312)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 490003)^61250 = (116963 : ZMod 490003) := by
    calc
      _ = (_^30625)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 490003)^122500 = (439615 : ZMod 490003) := by
    calc
      _ = (_^61250)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 490003)^245001 = (490002 : ZMod 490003) := by
    calc
      _ = (_^122500)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 490003)^490002 = (1 : ZMod 490003) := by
    calc
      _ = (_^245001)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  exact h19

private theorem pow_490003_2_245001 : (2 : ZMod 490003)^245001 = (490002 : ZMod 490003) := by
  have h0 : (2 : ZMod 490003)^0 = (1 : ZMod 490003) := by simp
  have h1 : (2 : ZMod 490003)^1 = (2 : ZMod 490003) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 490003)^3 = (8 : ZMod 490003) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 490003)^7 = (128 : ZMod 490003) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 490003)^14 = (16384 : ZMod 490003) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 490003)^29 = (317627 : ZMod 490003) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 490003)^59 = (386918 : ZMod 490003) := by
    calc
      _ = (_^29)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 490003)^119 = (134331 : ZMod 490003) := by
    calc
      _ = (_^59)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 490003)^239 = (424169 : ZMod 490003) := by
    calc
      _ = (_^119)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 490003)^478 = (39021 : ZMod 490003) := by
    calc
      _ = (_^239)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 490003)^957 = (398240 : ZMod 490003) := by
    calc
      _ = (_^478)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 490003)^1914 = (236617 : ZMod 490003) := by
    calc
      _ = (_^957)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 490003)^3828 = (351912 : ZMod 490003) := by
    calc
      _ = (_^1914)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 490003)^7656 = (167533 : ZMod 490003) := by
    calc
      _ = (_^3828)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 490003)^15312 = (424252 : ZMod 490003) := by
    calc
      _ = (_^7656)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 490003)^30625 = (285067 : ZMod 490003) := by
    calc
      _ = (_^15312)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 490003)^61250 = (116963 : ZMod 490003) := by
    calc
      _ = (_^30625)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 490003)^122500 = (439615 : ZMod 490003) := by
    calc
      _ = (_^61250)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 490003)^245001 = (490002 : ZMod 490003) := by
    calc
      _ = (_^122500)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_490003_2_163334 : (2 : ZMod 490003)^163334 = (244651 : ZMod 490003) := by
  have h0 : (2 : ZMod 490003)^0 = (1 : ZMod 490003) := by simp
  have h1 : (2 : ZMod 490003)^1 = (2 : ZMod 490003) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 490003)^2 = (4 : ZMod 490003) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 490003)^4 = (16 : ZMod 490003) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 490003)^9 = (512 : ZMod 490003) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 490003)^19 = (34285 : ZMod 490003) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 490003)^39 = (378059 : ZMod 490003) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 490003)^79 = (244828 : ZMod 490003) := by
    calc
      _ = (_^39)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 490003)^159 = (305206 : ZMod 490003) := by
    calc
      _ = (_^79)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 490003)^319 = (304260 : ZMod 490003) := by
    calc
      _ = (_^159)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 490003)^638 = (330825 : ZMod 490003) := by
    calc
      _ = (_^319)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 490003)^1276 = (70557 : ZMod 490003) := by
    calc
      _ = (_^638)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 490003)^2552 = (349772 : ZMod 490003) := by
    calc
      _ = (_^1276)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 490003)^5104 = (422968 : ZMod 490003) := by
    calc
      _ = (_^2552)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 490003)^10208 = (363715 : ZMod 490003) := by
    calc
      _ = (_^5104)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 490003)^20416 = (41300 : ZMod 490003) := by
    calc
      _ = (_^10208)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 490003)^40833 = (469117 : ZMod 490003) := by
    calc
      _ = (_^20416)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 490003)^81667 = (244652 : ZMod 490003) := by
    calc
      _ = (_^40833)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 490003)^163334 = (244651 : ZMod 490003) := by
    calc
      _ = (_^81667)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_490003_2_6 : (2 : ZMod 490003)^6 = (64 : ZMod 490003) := by
  have h0 : (2 : ZMod 490003)^0 = (1 : ZMod 490003) := by simp
  have h1 : (2 : ZMod 490003)^1 = (2 : ZMod 490003) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 490003)^3 = (8 : ZMod 490003) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 490003)^6 = (64 : ZMod 490003) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  exact h3

private theorem prime_490003 : Nat.Prime 490003 := by
  apply lucas_primality 490003 (2 : ZMod 490003)
  · exact pow_490003_2_490002
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^1 : ℕ) * (81667^1 : ℕ))) := by
      rw [show ((2^1 : ℕ) * ((3^1 : ℕ) * (81667^1 : ℕ))) = 490003-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (2 : ZMod 490003)^245001 ≠ 1
      rw [pow_490003_2_245001]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL2
        subst q
        change (2 : ZMod 490003)^163334 ≠ 1
        rw [pow_490003_2_163334]
        decide +kernel
      · have heq : q = 81667 := Nat.prime_eq_prime_of_dvd_pow hq prime_81667 hdR2
        subst q
        change (2 : ZMod 490003)^6 ≠ 1
        rw [pow_490003_2_6]
        decide +kernel

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem pow_27551_17_27550 : (17 : ZMod 27551)^27550 = (1 : ZMod 27551) := by
  have h0 : (17 : ZMod 27551)^0 = (1 : ZMod 27551) := by simp
  have h1 : (17 : ZMod 27551)^1 = (17 : ZMod 27551) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (17 : ZMod 27551)^3 = (4913 : ZMod 27551) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (17 : ZMod 27551)^6 = (2893 : ZMod 27551) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (17 : ZMod 27551)^13 = (7269 : ZMod 27551) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (17 : ZMod 27551)^26 = (23094 : ZMod 27551) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (17 : ZMod 27551)^53 = (9826 : ZMod 27551) := by
    calc
      _ = (_^26)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (17 : ZMod 27551)^107 = (3867 : ZMod 27551) := by
    calc
      _ = (_^53)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (17 : ZMod 27551)^215 = (27187 : ZMod 27551) := by
    calc
      _ = (_^107)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (17 : ZMod 27551)^430 = (22292 : ZMod 27551) := by
    calc
      _ = (_^215)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (17 : ZMod 27551)^860 = (23428 : ZMod 27551) := by
    calc
      _ = (_^430)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (17 : ZMod 27551)^1721 = (2754 : ZMod 27551) := by
    calc
      _ = (_^860)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (17 : ZMod 27551)^3443 = (25643 : ZMod 27551) := by
    calc
      _ = (_^1721)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (17 : ZMod 27551)^6887 = (8342 : ZMod 27551) := by
    calc
      _ = (_^3443)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (17 : ZMod 27551)^13775 = (27550 : ZMod 27551) := by
    calc
      _ = (_^6887)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (17 : ZMod 27551)^27550 = (1 : ZMod 27551) := by
    calc
      _ = (_^13775)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  exact h15

private theorem pow_27551_17_13775 : (17 : ZMod 27551)^13775 = (27550 : ZMod 27551) := by
  have h0 : (17 : ZMod 27551)^0 = (1 : ZMod 27551) := by simp
  have h1 : (17 : ZMod 27551)^1 = (17 : ZMod 27551) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (17 : ZMod 27551)^3 = (4913 : ZMod 27551) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (17 : ZMod 27551)^6 = (2893 : ZMod 27551) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (17 : ZMod 27551)^13 = (7269 : ZMod 27551) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (17 : ZMod 27551)^26 = (23094 : ZMod 27551) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (17 : ZMod 27551)^53 = (9826 : ZMod 27551) := by
    calc
      _ = (_^26)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (17 : ZMod 27551)^107 = (3867 : ZMod 27551) := by
    calc
      _ = (_^53)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (17 : ZMod 27551)^215 = (27187 : ZMod 27551) := by
    calc
      _ = (_^107)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (17 : ZMod 27551)^430 = (22292 : ZMod 27551) := by
    calc
      _ = (_^215)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (17 : ZMod 27551)^860 = (23428 : ZMod 27551) := by
    calc
      _ = (_^430)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (17 : ZMod 27551)^1721 = (2754 : ZMod 27551) := by
    calc
      _ = (_^860)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (17 : ZMod 27551)^3443 = (25643 : ZMod 27551) := by
    calc
      _ = (_^1721)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (17 : ZMod 27551)^6887 = (8342 : ZMod 27551) := by
    calc
      _ = (_^3443)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (17 : ZMod 27551)^13775 = (27550 : ZMod 27551) := by
    calc
      _ = (_^6887)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  exact h14

private theorem pow_27551_17_5510 : (17 : ZMod 27551)^5510 = (8232 : ZMod 27551) := by
  have h0 : (17 : ZMod 27551)^0 = (1 : ZMod 27551) := by simp
  have h1 : (17 : ZMod 27551)^1 = (17 : ZMod 27551) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (17 : ZMod 27551)^2 = (289 : ZMod 27551) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (17 : ZMod 27551)^5 = (14756 : ZMod 27551) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (17 : ZMod 27551)^10 = (3983 : ZMod 27551) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (17 : ZMod 27551)^21 = (23725 : ZMod 27551) := by
    calc
      _ = (_^10)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (17 : ZMod 27551)^43 = (10060 : ZMod 27551) := by
    calc
      _ = (_^21)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (17 : ZMod 27551)^86 = (8777 : ZMod 27551) := by
    calc
      _ = (_^43)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (17 : ZMod 27551)^172 = (3133 : ZMod 27551) := by
    calc
      _ = (_^86)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (17 : ZMod 27551)^344 = (7533 : ZMod 27551) := by
    calc
      _ = (_^172)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (17 : ZMod 27551)^688 = (18580 : ZMod 27551) := by
    calc
      _ = (_^344)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (17 : ZMod 27551)^1377 = (12739 : ZMod 27551) := by
    calc
      _ = (_^688)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (17 : ZMod 27551)^2755 = (4223 : ZMod 27551) := by
    calc
      _ = (_^1377)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (17 : ZMod 27551)^5510 = (8232 : ZMod 27551) := by
    calc
      _ = (_^2755)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_27551_17_1450 : (17 : ZMod 27551)^1450 = (12126 : ZMod 27551) := by
  have h0 : (17 : ZMod 27551)^0 = (1 : ZMod 27551) := by simp
  have h1 : (17 : ZMod 27551)^1 = (17 : ZMod 27551) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (17 : ZMod 27551)^2 = (289 : ZMod 27551) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (17 : ZMod 27551)^5 = (14756 : ZMod 27551) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (17 : ZMod 27551)^11 = (12609 : ZMod 27551) := by
    calc
      _ = (_^5)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (17 : ZMod 27551)^22 = (17611 : ZMod 27551) := by
    calc
      _ = (_^11)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (17 : ZMod 27551)^45 = (14485 : ZMod 27551) := by
    calc
      _ = (_^22)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (17 : ZMod 27551)^90 = (14360 : ZMod 27551) := by
    calc
      _ = (_^45)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (17 : ZMod 27551)^181 = (1511 : ZMod 27551) := by
    calc
      _ = (_^90)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (17 : ZMod 27551)^362 = (23939 : ZMod 27551) := by
    calc
      _ = (_^181)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (17 : ZMod 27551)^725 = (5698 : ZMod 27551) := by
    calc
      _ = (_^362)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (17 : ZMod 27551)^1450 = (12126 : ZMod 27551) := by
    calc
      _ = (_^725)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  exact h11

private theorem pow_27551_17_950 : (17 : ZMod 27551)^950 = (819 : ZMod 27551) := by
  have h0 : (17 : ZMod 27551)^0 = (1 : ZMod 27551) := by simp
  have h1 : (17 : ZMod 27551)^1 = (17 : ZMod 27551) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (17 : ZMod 27551)^3 = (4913 : ZMod 27551) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (17 : ZMod 27551)^7 = (21630 : ZMod 27551) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (17 : ZMod 27551)^14 = (13369 : ZMod 27551) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (17 : ZMod 27551)^29 = (5804 : ZMod 27551) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (17 : ZMod 27551)^59 = (21537 : ZMod 27551) := by
    calc
      _ = (_^29)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (17 : ZMod 27551)^118 = (21284 : ZMod 27551) := by
    calc
      _ = (_^59)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (17 : ZMod 27551)^237 = (8979 : ZMod 27551) := by
    calc
      _ = (_^118)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (17 : ZMod 27551)^475 = (1900 : ZMod 27551) := by
    calc
      _ = (_^237)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (17 : ZMod 27551)^950 = (819 : ZMod 27551) := by
    calc
      _ = (_^475)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem prime_27551 : Nat.Prime 27551 := by
  apply lucas_primality 27551 (17 : ZMod 27551)
  · exact pow_27551_17_27550
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((5^2 : ℕ) * ((19^1 : ℕ) * (29^1 : ℕ)))) := by
      rw [show ((2^1 : ℕ) * ((5^2 : ℕ) * ((19^1 : ℕ) * (29^1 : ℕ)))) = 27551-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL4
      subst q
      change (17 : ZMod 27551)^13775 ≠ 1
      rw [pow_27551_17_13775]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL3
        subst q
        change (17 : ZMod 27551)^5510 ≠ 1
        rw [pow_27551_17_5510]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 19 := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hdL2
          subst q
          change (17 : ZMod 27551)^1450 ≠ 1
          rw [pow_27551_17_1450]
          decide +kernel
        · have heq : q = 29 := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hdR2
          subst q
          change (17 : ZMod 27551)^950 ≠ 1
          rw [pow_27551_17_950]
          decide +kernel

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem pow_467651_2_467650 : (2 : ZMod 467651)^467650 = (1 : ZMod 467651) := by
  have h0 : (2 : ZMod 467651)^0 = (1 : ZMod 467651) := by simp
  have h1 : (2 : ZMod 467651)^1 = (2 : ZMod 467651) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 467651)^3 = (8 : ZMod 467651) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 467651)^7 = (128 : ZMod 467651) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 467651)^14 = (16384 : ZMod 467651) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 467651)^28 = (3782 : ZMod 467651) := by
    calc
      _ = (_^14)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 467651)^57 = (80337 : ZMod 467651) := by
    calc
      _ = (_^28)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 467651)^114 = (449769 : ZMod 467651) := by
    calc
      _ = (_^57)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 467651)^228 = (360291 : ZMod 467651) := by
    calc
      _ = (_^114)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 467651)^456 = (443054 : ZMod 467651) := by
    calc
      _ = (_^228)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 467651)^913 = (211681 : ZMod 467651) := by
    calc
      _ = (_^456)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 467651)^1826 = (397545 : ZMod 467651) := by
    calc
      _ = (_^913)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 467651)^3653 = (146103 : ZMod 467651) := by
    calc
      _ = (_^1826)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 467651)^7307 = (313428 : ZMod 467651) := by
    calc
      _ = (_^3653)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 467651)^14614 = (3869 : ZMod 467651) := by
    calc
      _ = (_^7307)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 467651)^29228 = (4329 : ZMod 467651) := by
    calc
      _ = (_^14614)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 467651)^58456 = (34201 : ZMod 467651) := by
    calc
      _ = (_^29228)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 467651)^116912 = (113250 : ZMod 467651) := by
    calc
      _ = (_^58456)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 467651)^233825 = (467650 : ZMod 467651) := by
    calc
      _ = (_^116912)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 467651)^467650 = (1 : ZMod 467651) := by
    calc
      _ = (_^233825)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  exact h19

private theorem pow_467651_2_233825 : (2 : ZMod 467651)^233825 = (467650 : ZMod 467651) := by
  have h0 : (2 : ZMod 467651)^0 = (1 : ZMod 467651) := by simp
  have h1 : (2 : ZMod 467651)^1 = (2 : ZMod 467651) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 467651)^3 = (8 : ZMod 467651) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 467651)^7 = (128 : ZMod 467651) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 467651)^14 = (16384 : ZMod 467651) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 467651)^28 = (3782 : ZMod 467651) := by
    calc
      _ = (_^14)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 467651)^57 = (80337 : ZMod 467651) := by
    calc
      _ = (_^28)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 467651)^114 = (449769 : ZMod 467651) := by
    calc
      _ = (_^57)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 467651)^228 = (360291 : ZMod 467651) := by
    calc
      _ = (_^114)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 467651)^456 = (443054 : ZMod 467651) := by
    calc
      _ = (_^228)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 467651)^913 = (211681 : ZMod 467651) := by
    calc
      _ = (_^456)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 467651)^1826 = (397545 : ZMod 467651) := by
    calc
      _ = (_^913)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 467651)^3653 = (146103 : ZMod 467651) := by
    calc
      _ = (_^1826)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 467651)^7307 = (313428 : ZMod 467651) := by
    calc
      _ = (_^3653)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 467651)^14614 = (3869 : ZMod 467651) := by
    calc
      _ = (_^7307)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 467651)^29228 = (4329 : ZMod 467651) := by
    calc
      _ = (_^14614)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 467651)^58456 = (34201 : ZMod 467651) := by
    calc
      _ = (_^29228)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 467651)^116912 = (113250 : ZMod 467651) := by
    calc
      _ = (_^58456)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 467651)^233825 = (467650 : ZMod 467651) := by
    calc
      _ = (_^116912)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_467651_2_93530 : (2 : ZMod 467651)^93530 = (296543 : ZMod 467651) := by
  have h0 : (2 : ZMod 467651)^0 = (1 : ZMod 467651) := by simp
  have h1 : (2 : ZMod 467651)^1 = (2 : ZMod 467651) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 467651)^2 = (4 : ZMod 467651) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 467651)^5 = (32 : ZMod 467651) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 467651)^11 = (2048 : ZMod 467651) := by
    calc
      _ = (_^5)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 467651)^22 = (453096 : ZMod 467651) := by
    calc
      _ = (_^11)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 467651)^45 = (4244 : ZMod 467651) := by
    calc
      _ = (_^22)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 467651)^91 = (13945 : ZMod 467651) := by
    calc
      _ = (_^45)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 467651)^182 = (387860 : ZMod 467651) := by
    calc
      _ = (_^91)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 467651)^365 = (5934 : ZMod 467651) := by
    calc
      _ = (_^182)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 467651)^730 = (138531 : ZMod 467651) := by
    calc
      _ = (_^365)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 467651)^1461 = (155399 : ZMod 467651) := by
    calc
      _ = (_^730)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 467651)^2922 = (286863 : ZMod 467651) := by
    calc
      _ = (_^1461)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 467651)^5845 = (345108 : ZMod 467651) := by
    calc
      _ = (_^2922)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 467651)^11691 = (91176 : ZMod 467651) := by
    calc
      _ = (_^5845)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 467651)^23382 = (98800 : ZMod 467651) := by
    calc
      _ = (_^11691)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 467651)^46765 = (321354 : ZMod 467651) := by
    calc
      _ = (_^23382)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 467651)^93530 = (296543 : ZMod 467651) := by
    calc
      _ = (_^46765)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_467651_2_9950 : (2 : ZMod 467651)^9950 = (107860 : ZMod 467651) := by
  have h0 : (2 : ZMod 467651)^0 = (1 : ZMod 467651) := by simp
  have h1 : (2 : ZMod 467651)^1 = (2 : ZMod 467651) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 467651)^2 = (4 : ZMod 467651) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 467651)^4 = (16 : ZMod 467651) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 467651)^9 = (512 : ZMod 467651) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 467651)^19 = (56637 : ZMod 467651) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 467651)^38 = (131560 : ZMod 467651) := by
    calc
      _ = (_^19)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 467651)^77 = (72529 : ZMod 467651) := by
    calc
      _ = (_^38)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 467651)^155 = (167135 : ZMod 467651) := by
    calc
      _ = (_^77)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 467651)^310 = (378693 : ZMod 467651) := by
    calc
      _ = (_^155)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 467651)^621 = (338735 : ZMod 467651) := by
    calc
      _ = (_^310)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 467651)^1243 = (375287 : ZMod 467651) := by
    calc
      _ = (_^621)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 467651)^2487 = (437908 : ZMod 467651) := by
    calc
      _ = (_^1243)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 467651)^4975 = (168365 : ZMod 467651) := by
    calc
      _ = (_^2487)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 467651)^9950 = (107860 : ZMod 467651) := by
    calc
      _ = (_^4975)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  exact h14

private theorem pow_467651_2_2350 : (2 : ZMod 467651)^2350 = (247947 : ZMod 467651) := by
  have h0 : (2 : ZMod 467651)^0 = (1 : ZMod 467651) := by simp
  have h1 : (2 : ZMod 467651)^1 = (2 : ZMod 467651) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 467651)^2 = (4 : ZMod 467651) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 467651)^4 = (16 : ZMod 467651) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 467651)^9 = (512 : ZMod 467651) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 467651)^18 = (262144 : ZMod 467651) := by
    calc
      _ = (_^9)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 467651)^36 = (32890 : ZMod 467651) := by
    calc
      _ = (_^18)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 467651)^73 = (150674 : ZMod 467651) := by
    calc
      _ = (_^36)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 467651)^146 = (68830 : ZMod 467651) := by
    calc
      _ = (_^73)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 467651)^293 = (60889 : ZMod 467651) := by
    calc
      _ = (_^146)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 467651)^587 = (334037 : ZMod 467651) := by
    calc
      _ = (_^293)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 467651)^1175 = (248142 : ZMod 467651) := by
    calc
      _ = (_^587)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 467651)^2350 = (247947 : ZMod 467651) := by
    calc
      _ = (_^1175)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem prime_467651 : Nat.Prime 467651 := by
  apply lucas_primality 467651 (2 : ZMod 467651)
  · exact pow_467651_2_467650
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((5^2 : ℕ) * ((47^1 : ℕ) * (199^1 : ℕ)))) := by
      rw [show ((2^1 : ℕ) * ((5^2 : ℕ) * ((47^1 : ℕ) * (199^1 : ℕ)))) = 467651-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL4
      subst q
      change (2 : ZMod 467651)^233825 ≠ 1
      rw [pow_467651_2_233825]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL3
        subst q
        change (2 : ZMod 467651)^93530 ≠ 1
        rw [pow_467651_2_93530]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 47 := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hdL2
          subst q
          change (2 : ZMod 467651)^9950 ≠ 1
          rw [pow_467651_2_9950]
          decide +kernel
        · have heq : q = 199 := Nat.prime_eq_prime_of_dvd_pow hq prime_199 hdR2
          subst q
          change (2 : ZMod 467651)^2350 ≠ 1
          rw [pow_467651_2_2350]
          decide +kernel

private theorem prime_937 : Nat.Prime 937 := by norm_num

private theorem prime_281 : Nat.Prime 281 := by norm_num

private theorem pow_1327_3_1326 : (3 : ZMod 1327)^1326 = (1 : ZMod 1327) := by
  have h0 : (3 : ZMod 1327)^0 = (1 : ZMod 1327) := by simp
  have h1 : (3 : ZMod 1327)^1 = (3 : ZMod 1327) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1327)^2 = (9 : ZMod 1327) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1327)^5 = (243 : ZMod 1327) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1327)^10 = (661 : ZMod 1327) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1327)^20 = (338 : ZMod 1327) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1327)^41 = (366 : ZMod 1327) := by
    calc
      _ = (_^20)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1327)^82 = (1256 : ZMod 1327) := by
    calc
      _ = (_^41)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1327)^165 = (526 : ZMod 1327) := by
    calc
      _ = (_^82)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 1327)^331 = (653 : ZMod 1327) := by
    calc
      _ = (_^165)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 1327)^663 = (1326 : ZMod 1327) := by
    calc
      _ = (_^331)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 1327)^1326 = (1 : ZMod 1327) := by
    calc
      _ = (_^663)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  exact h11

private theorem pow_1327_3_663 : (3 : ZMod 1327)^663 = (1326 : ZMod 1327) := by
  have h0 : (3 : ZMod 1327)^0 = (1 : ZMod 1327) := by simp
  have h1 : (3 : ZMod 1327)^1 = (3 : ZMod 1327) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1327)^2 = (9 : ZMod 1327) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1327)^5 = (243 : ZMod 1327) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1327)^10 = (661 : ZMod 1327) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1327)^20 = (338 : ZMod 1327) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1327)^41 = (366 : ZMod 1327) := by
    calc
      _ = (_^20)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1327)^82 = (1256 : ZMod 1327) := by
    calc
      _ = (_^41)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1327)^165 = (526 : ZMod 1327) := by
    calc
      _ = (_^82)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 1327)^331 = (653 : ZMod 1327) := by
    calc
      _ = (_^165)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 1327)^663 = (1326 : ZMod 1327) := by
    calc
      _ = (_^331)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem pow_1327_3_442 : (3 : ZMod 1327)^442 = (347 : ZMod 1327) := by
  have h0 : (3 : ZMod 1327)^0 = (1 : ZMod 1327) := by simp
  have h1 : (3 : ZMod 1327)^1 = (3 : ZMod 1327) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1327)^3 = (27 : ZMod 1327) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1327)^6 = (729 : ZMod 1327) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1327)^13 = (596 : ZMod 1327) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1327)^27 = (67 : ZMod 1327) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1327)^55 = (197 : ZMod 1327) := by
    calc
      _ = (_^27)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1327)^110 = (326 : ZMod 1327) := by
    calc
      _ = (_^55)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1327)^221 = (348 : ZMod 1327) := by
    calc
      _ = (_^110)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 1327)^442 = (347 : ZMod 1327) := by
    calc
      _ = (_^221)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  exact h9

private theorem pow_1327_3_102 : (3 : ZMod 1327)^102 = (1215 : ZMod 1327) := by
  have h0 : (3 : ZMod 1327)^0 = (1 : ZMod 1327) := by simp
  have h1 : (3 : ZMod 1327)^1 = (3 : ZMod 1327) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1327)^3 = (27 : ZMod 1327) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1327)^6 = (729 : ZMod 1327) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1327)^12 = (641 : ZMod 1327) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1327)^25 = (1187 : ZMod 1327) := by
    calc
      _ = (_^12)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1327)^51 = (412 : ZMod 1327) := by
    calc
      _ = (_^25)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1327)^102 = (1215 : ZMod 1327) := by
    calc
      _ = (_^51)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  exact h7

private theorem pow_1327_3_78 : (3 : ZMod 1327)^78 = (1064 : ZMod 1327) := by
  have h0 : (3 : ZMod 1327)^0 = (1 : ZMod 1327) := by simp
  have h1 : (3 : ZMod 1327)^1 = (3 : ZMod 1327) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1327)^2 = (9 : ZMod 1327) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1327)^4 = (81 : ZMod 1327) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1327)^9 = (1105 : ZMod 1327) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1327)^19 = (555 : ZMod 1327) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1327)^39 = (483 : ZMod 1327) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1327)^78 = (1064 : ZMod 1327) := by
    calc
      _ = (_^39)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  exact h7

private theorem prime_1327 : Nat.Prime 1327 := by
  apply lucas_primality 1327 (3 : ZMod 1327)
  · exact pow_1327_3_1326
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^1 : ℕ) * ((13^1 : ℕ) * (17^1 : ℕ)))) := by
      rw [show ((2^1 : ℕ) * ((3^1 : ℕ) * ((13^1 : ℕ) * (17^1 : ℕ)))) = 1327-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL4
      subst q
      change (3 : ZMod 1327)^663 ≠ 1
      rw [pow_1327_3_663]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL3
        subst q
        change (3 : ZMod 1327)^442 ≠ 1
        rw [pow_1327_3_442]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 13 := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hdL2
          subst q
          change (3 : ZMod 1327)^102 ≠ 1
          rw [pow_1327_3_102]
          decide +kernel
        · have heq : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hdR2
          subst q
          change (3 : ZMod 1327)^78 ≠ 1
          rw [pow_1327_3_78]
          decide +kernel

private theorem pow_7963_5_7962 : (5 : ZMod 7963)^7962 = (1 : ZMod 7963) := by
  have h0 : (5 : ZMod 7963)^0 = (1 : ZMod 7963) := by simp
  have h1 : (5 : ZMod 7963)^1 = (5 : ZMod 7963) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (5 : ZMod 7963)^3 = (125 : ZMod 7963) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (5 : ZMod 7963)^7 = (6458 : ZMod 7963) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (5 : ZMod 7963)^15 = (1739 : ZMod 7963) := by
    calc
      _ = (_^7)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (5 : ZMod 7963)^31 = (6831 : ZMod 7963) := by
    calc
      _ = (_^15)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (5 : ZMod 7963)^62 = (7344 : ZMod 7963) := by
    calc
      _ = (_^31)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (5 : ZMod 7963)^124 = (937 : ZMod 7963) := by
    calc
      _ = (_^62)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (5 : ZMod 7963)^248 = (2039 : ZMod 7963) := by
    calc
      _ = (_^124)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (5 : ZMod 7963)^497 = (4175 : ZMod 7963) := by
    calc
      _ = (_^248)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (5 : ZMod 7963)^995 = (6053 : ZMod 7963) := by
    calc
      _ = (_^497)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (5 : ZMod 7963)^1990 = (1046 : ZMod 7963) := by
    calc
      _ = (_^995)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (5 : ZMod 7963)^3981 = (7962 : ZMod 7963) := by
    calc
      _ = (_^1990)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (5 : ZMod 7963)^7962 = (1 : ZMod 7963) := by
    calc
      _ = (_^3981)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  exact h13

private theorem pow_7963_5_3981 : (5 : ZMod 7963)^3981 = (7962 : ZMod 7963) := by
  have h0 : (5 : ZMod 7963)^0 = (1 : ZMod 7963) := by simp
  have h1 : (5 : ZMod 7963)^1 = (5 : ZMod 7963) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (5 : ZMod 7963)^3 = (125 : ZMod 7963) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (5 : ZMod 7963)^7 = (6458 : ZMod 7963) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (5 : ZMod 7963)^15 = (1739 : ZMod 7963) := by
    calc
      _ = (_^7)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (5 : ZMod 7963)^31 = (6831 : ZMod 7963) := by
    calc
      _ = (_^15)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (5 : ZMod 7963)^62 = (7344 : ZMod 7963) := by
    calc
      _ = (_^31)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (5 : ZMod 7963)^124 = (937 : ZMod 7963) := by
    calc
      _ = (_^62)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (5 : ZMod 7963)^248 = (2039 : ZMod 7963) := by
    calc
      _ = (_^124)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (5 : ZMod 7963)^497 = (4175 : ZMod 7963) := by
    calc
      _ = (_^248)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (5 : ZMod 7963)^995 = (6053 : ZMod 7963) := by
    calc
      _ = (_^497)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (5 : ZMod 7963)^1990 = (1046 : ZMod 7963) := by
    calc
      _ = (_^995)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (5 : ZMod 7963)^3981 = (7962 : ZMod 7963) := by
    calc
      _ = (_^1990)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem pow_7963_5_2654 : (5 : ZMod 7963)^2654 = (1623 : ZMod 7963) := by
  have h0 : (5 : ZMod 7963)^0 = (1 : ZMod 7963) := by simp
  have h1 : (5 : ZMod 7963)^1 = (5 : ZMod 7963) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (5 : ZMod 7963)^2 = (25 : ZMod 7963) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (5 : ZMod 7963)^5 = (3125 : ZMod 7963) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (5 : ZMod 7963)^10 = (2987 : ZMod 7963) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (5 : ZMod 7963)^20 = (3609 : ZMod 7963) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (5 : ZMod 7963)^41 = (2991 : ZMod 7963) := by
    calc
      _ = (_^20)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (5 : ZMod 7963)^82 = (3632 : ZMod 7963) := by
    calc
      _ = (_^41)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (5 : ZMod 7963)^165 = (7554 : ZMod 7963) := by
    calc
      _ = (_^82)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (5 : ZMod 7963)^331 = (290 : ZMod 7963) := by
    calc
      _ = (_^165)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (5 : ZMod 7963)^663 = (6424 : ZMod 7963) := by
    calc
      _ = (_^331)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (5 : ZMod 7963)^1327 = (1624 : ZMod 7963) := by
    calc
      _ = (_^663)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (5 : ZMod 7963)^2654 = (1623 : ZMod 7963) := by
    calc
      _ = (_^1327)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  exact h12

private theorem pow_7963_5_6 : (5 : ZMod 7963)^6 = (7662 : ZMod 7963) := by
  have h0 : (5 : ZMod 7963)^0 = (1 : ZMod 7963) := by simp
  have h1 : (5 : ZMod 7963)^1 = (5 : ZMod 7963) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (5 : ZMod 7963)^3 = (125 : ZMod 7963) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (5 : ZMod 7963)^6 = (7662 : ZMod 7963) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  exact h3

private theorem prime_7963 : Nat.Prime 7963 := by
  apply lucas_primality 7963 (5 : ZMod 7963)
  · exact pow_7963_5_7962
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^1 : ℕ) * (1327^1 : ℕ))) := by
      rw [show ((2^1 : ℕ) * ((3^1 : ℕ) * (1327^1 : ℕ))) = 7963-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (5 : ZMod 7963)^3981 ≠ 1
      rw [pow_7963_5_3981]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL2
        subst q
        change (5 : ZMod 7963)^2654 ≠ 1
        rw [pow_7963_5_2654]
        decide +kernel
      · have heq : q = 1327 := Nat.prime_eq_prime_of_dvd_pow hq prime_1327 hdR2
        subst q
        change (5 : ZMod 7963)^6 ≠ 1
        rw [pow_7963_5_6]
        decide +kernel

private theorem pow_657855283_2_657855282 : (2 : ZMod 657855283)^657855282 = (1 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^2 = (4 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^4 = (16 : ZMod 657855283) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^9 = (512 : ZMod 657855283) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^19 = (524288 : ZMod 657855283) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^39 = (446652583 : ZMod 657855283) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^78 = (434032756 : ZMod 657855283) := by
    calc
      _ = (_^39)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^156 = (421742923 : ZMod 657855283) := by
    calc
      _ = (_^78)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^313 = (408068205 : ZMod 657855283) := by
    calc
      _ = (_^156)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^627 = (613183675 : ZMod 657855283) := by
    calc
      _ = (_^313)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1254 = (530892521 : ZMod 657855283) := by
    calc
      _ = (_^627)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^2509 = (279145521 : ZMod 657855283) := by
    calc
      _ = (_^1254)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^5019 = (184001519 : ZMod 657855283) := by
    calc
      _ = (_^2509)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^10038 = (14816513 : ZMod 657855283) := by
    calc
      _ = (_^5019)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^20076 = (118120937 : ZMod 657855283) := by
    calc
      _ = (_^10038)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^40152 = (435186821 : ZMod 657855283) := by
    calc
      _ = (_^20076)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^80304 = (421748614 : ZMod 657855283) := by
    calc
      _ = (_^40152)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 657855283)^160609 = (288742237 : ZMod 657855283) := by
    calc
      _ = (_^80304)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 657855283)^321218 = (590479889 : ZMod 657855283) := by
    calc
      _ = (_^160609)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 657855283)^642436 = (173211092 : ZMod 657855283) := by
    calc
      _ = (_^321218)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 657855283)^1284873 = (281725528 : ZMod 657855283) := by
    calc
      _ = (_^642436)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 657855283)^2569747 = (560389588 : ZMod 657855283) := by
    calc
      _ = (_^1284873)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  have h23 : (2 : ZMod 657855283)^5139494 = (502111708 : ZMod 657855283) := by
    calc
      _ = (_^2569747)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h22] <;> decide +kernel
  have h24 : (2 : ZMod 657855283)^10278988 = (83647633 : ZMod 657855283) := by
    calc
      _ = (_^5139494)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h23] <;> decide +kernel
  have h25 : (2 : ZMod 657855283)^20557977 = (167188622 : ZMod 657855283) := by
    calc
      _ = (_^10278988)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h24] <;> decide +kernel
  have h26 : (2 : ZMod 657855283)^41115955 = (385415679 : ZMod 657855283) := by
    calc
      _ = (_^20557977)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h25] <;> decide +kernel
  have h27 : (2 : ZMod 657855283)^82231910 = (440506179 : ZMod 657855283) := by
    calc
      _ = (_^41115955)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h26] <;> decide +kernel
  have h28 : (2 : ZMod 657855283)^164463820 = (403213572 : ZMod 657855283) := by
    calc
      _ = (_^82231910)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h27] <;> decide +kernel
  have h29 : (2 : ZMod 657855283)^328927641 = (657855282 : ZMod 657855283) := by
    calc
      _ = (_^164463820)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h28] <;> decide +kernel
  have h30 : (2 : ZMod 657855283)^657855282 = (1 : ZMod 657855283) := by
    calc
      _ = (_^328927641)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h29] <;> decide +kernel
  exact h30

private theorem pow_657855283_2_328927641 : (2 : ZMod 657855283)^328927641 = (657855282 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^2 = (4 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^4 = (16 : ZMod 657855283) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^9 = (512 : ZMod 657855283) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^19 = (524288 : ZMod 657855283) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^39 = (446652583 : ZMod 657855283) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^78 = (434032756 : ZMod 657855283) := by
    calc
      _ = (_^39)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^156 = (421742923 : ZMod 657855283) := by
    calc
      _ = (_^78)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^313 = (408068205 : ZMod 657855283) := by
    calc
      _ = (_^156)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^627 = (613183675 : ZMod 657855283) := by
    calc
      _ = (_^313)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1254 = (530892521 : ZMod 657855283) := by
    calc
      _ = (_^627)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^2509 = (279145521 : ZMod 657855283) := by
    calc
      _ = (_^1254)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^5019 = (184001519 : ZMod 657855283) := by
    calc
      _ = (_^2509)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^10038 = (14816513 : ZMod 657855283) := by
    calc
      _ = (_^5019)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^20076 = (118120937 : ZMod 657855283) := by
    calc
      _ = (_^10038)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^40152 = (435186821 : ZMod 657855283) := by
    calc
      _ = (_^20076)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^80304 = (421748614 : ZMod 657855283) := by
    calc
      _ = (_^40152)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 657855283)^160609 = (288742237 : ZMod 657855283) := by
    calc
      _ = (_^80304)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 657855283)^321218 = (590479889 : ZMod 657855283) := by
    calc
      _ = (_^160609)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 657855283)^642436 = (173211092 : ZMod 657855283) := by
    calc
      _ = (_^321218)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 657855283)^1284873 = (281725528 : ZMod 657855283) := by
    calc
      _ = (_^642436)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 657855283)^2569747 = (560389588 : ZMod 657855283) := by
    calc
      _ = (_^1284873)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  have h23 : (2 : ZMod 657855283)^5139494 = (502111708 : ZMod 657855283) := by
    calc
      _ = (_^2569747)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h22] <;> decide +kernel
  have h24 : (2 : ZMod 657855283)^10278988 = (83647633 : ZMod 657855283) := by
    calc
      _ = (_^5139494)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h23] <;> decide +kernel
  have h25 : (2 : ZMod 657855283)^20557977 = (167188622 : ZMod 657855283) := by
    calc
      _ = (_^10278988)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h24] <;> decide +kernel
  have h26 : (2 : ZMod 657855283)^41115955 = (385415679 : ZMod 657855283) := by
    calc
      _ = (_^20557977)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h25] <;> decide +kernel
  have h27 : (2 : ZMod 657855283)^82231910 = (440506179 : ZMod 657855283) := by
    calc
      _ = (_^41115955)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h26] <;> decide +kernel
  have h28 : (2 : ZMod 657855283)^164463820 = (403213572 : ZMod 657855283) := by
    calc
      _ = (_^82231910)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h27] <;> decide +kernel
  have h29 : (2 : ZMod 657855283)^328927641 = (657855282 : ZMod 657855283) := by
    calc
      _ = (_^164463820)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h28] <;> decide +kernel
  exact h29

private theorem pow_657855283_2_219285094 : (2 : ZMod 657855283)^219285094 = (607571898 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^3 = (8 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^6 = (64 : ZMod 657855283) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^13 = (8192 : ZMod 657855283) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^26 = (67108864 : ZMod 657855283) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^52 = (644731173 : ZMod 657855283) := by
    calc
      _ = (_^26)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^104 = (619531191 : ZMod 657855283) := by
    calc
      _ = (_^52)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^209 = (199215253 : ZMod 657855283) := by
    calc
      _ = (_^104)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^418 = (466107168 : ZMod 657855283) := by
    calc
      _ = (_^209)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^836 = (590781144 : ZMod 657855283) := by
    calc
      _ = (_^418)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1673 = (142132408 : ZMod 657855283) := by
    calc
      _ = (_^836)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^3346 = (69797866 : ZMod 657855283) := by
    calc
      _ = (_^1673)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^6692 = (62739720 : ZMod 657855283) := by
    calc
      _ = (_^3346)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^13384 = (642690164 : ZMod 657855283) := by
    calc
      _ = (_^6692)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^26768 = (548044908 : ZMod 657855283) := by
    calc
      _ = (_^13384)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^53536 = (189058356 : ZMod 657855283) := by
    calc
      _ = (_^26768)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^107072 = (344505240 : ZMod 657855283) := by
    calc
      _ = (_^53536)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 657855283)^214145 = (611778041 : ZMod 657855283) := by
    calc
      _ = (_^107072)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 657855283)^428291 = (173947744 : ZMod 657855283) := by
    calc
      _ = (_^214145)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 657855283)^856582 = (71151133 : ZMod 657855283) := by
    calc
      _ = (_^428291)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 657855283)^1713164 = (499595301 : ZMod 657855283) := by
    calc
      _ = (_^856582)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 657855283)^3426329 = (652823008 : ZMod 657855283) := by
    calc
      _ = (_^1713164)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  have h23 : (2 : ZMod 657855283)^6852659 = (620823646 : ZMod 657855283) := by
    calc
      _ = (_^3426329)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h22] <;> decide +kernel
  have h24 : (2 : ZMod 657855283)^13705318 = (40892874 : ZMod 657855283) := by
    calc
      _ = (_^6852659)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h23] <;> decide +kernel
  have h25 : (2 : ZMod 657855283)^27410636 = (459476705 : ZMod 657855283) := by
    calc
      _ = (_^13705318)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h24] <;> decide +kernel
  have h26 : (2 : ZMod 657855283)^54821273 = (25598574 : ZMod 657855283) := by
    calc
      _ = (_^27410636)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h25] <;> decide +kernel
  have h27 : (2 : ZMod 657855283)^109642547 = (607571899 : ZMod 657855283) := by
    calc
      _ = (_^54821273)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h26] <;> decide +kernel
  have h28 : (2 : ZMod 657855283)^219285094 = (607571898 : ZMod 657855283) := by
    calc
      _ = (_^109642547)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h27] <;> decide +kernel
  exact h28

private theorem pow_657855283_2_93979326 : (2 : ZMod 657855283)^93979326 = (143047461 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^2 = (4 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^5 = (32 : ZMod 657855283) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^11 = (2048 : ZMod 657855283) := by
    calc
      _ = (_^5)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^22 = (4194304 : ZMod 657855283) := by
    calc
      _ = (_^11)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^44 = (477921713 : ZMod 657855283) := by
    calc
      _ = (_^22)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^89 = (136596955 : ZMod 657855283) := by
    calc
      _ = (_^44)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^179 = (207679445 : ZMod 657855283) := by
    calc
      _ = (_^89)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^358 = (417001283 : ZMod 657855283) := by
    calc
      _ = (_^179)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^717 = (249035150 : ZMod 657855283) := by
    calc
      _ = (_^358)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1434 = (398432194 : ZMod 657855283) := by
    calc
      _ = (_^717)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^2868 = (338901971 : ZMod 657855283) := by
    calc
      _ = (_^1434)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^5736 = (616845584 : ZMod 657855283) := by
    calc
      _ = (_^2868)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^11472 = (222476195 : ZMod 657855283) := by
    calc
      _ = (_^5736)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^22944 = (108444212 : ZMod 657855283) := by
    calc
      _ = (_^11472)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^45888 = (439027859 : ZMod 657855283) := by
    calc
      _ = (_^22944)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^91776 = (191058988 : ZMod 657855283) := by
    calc
      _ = (_^45888)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 657855283)^183553 = (302577107 : ZMod 657855283) := by
    calc
      _ = (_^91776)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 657855283)^367106 = (370219803 : ZMod 657855283) := by
    calc
      _ = (_^183553)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 657855283)^734213 = (572441686 : ZMod 657855283) := by
    calc
      _ = (_^367106)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 657855283)^1468426 = (350775575 : ZMod 657855283) := by
    calc
      _ = (_^734213)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 657855283)^2936853 = (269350395 : ZMod 657855283) := by
    calc
      _ = (_^1468426)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  have h23 : (2 : ZMod 657855283)^5873707 = (306776656 : ZMod 657855283) := by
    calc
      _ = (_^2936853)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h22] <;> decide +kernel
  have h24 : (2 : ZMod 657855283)^11747415 = (52689717 : ZMod 657855283) := by
    calc
      _ = (_^5873707)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h23] <;> decide +kernel
  have h25 : (2 : ZMod 657855283)^23494831 = (157596219 : ZMod 657855283) := by
    calc
      _ = (_^11747415)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h24] <;> decide +kernel
  have h26 : (2 : ZMod 657855283)^46989663 = (423289237 : ZMod 657855283) := by
    calc
      _ = (_^23494831)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h25] <;> decide +kernel
  have h27 : (2 : ZMod 657855283)^93979326 = (143047461 : ZMod 657855283) := by
    calc
      _ = (_^46989663)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h26] <;> decide +kernel
  exact h27

private theorem pow_657855283_2_2341122 : (2 : ZMod 657855283)^2341122 = (615325411 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^2 = (4 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^4 = (16 : ZMod 657855283) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^8 = (256 : ZMod 657855283) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^17 = (131072 : ZMod 657855283) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^35 = (151263652 : ZMod 657855283) := by
    calc
      _ = (_^17)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^71 = (352876500 : ZMod 657855283) := by
    calc
      _ = (_^35)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^142 = (148709708 : ZMod 657855283) := by
    calc
      _ = (_^71)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^285 = (502306610 : ZMod 657855283) := by
    calc
      _ = (_^142)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^571 = (584371073 : ZMod 657855283) := by
    calc
      _ = (_^285)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1143 = (22207573 : ZMod 657855283) := by
    calc
      _ = (_^571)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^2286 = (612833153 : ZMod 657855283) := by
    calc
      _ = (_^1143)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^4572 = (597493904 : ZMod 657855283) := by
    calc
      _ = (_^2286)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^9145 = (228142846 : ZMod 657855283) := by
    calc
      _ = (_^4572)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^18290 = (142596121 : ZMod 657855283) := by
    calc
      _ = (_^9145)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^36580 = (177012660 : ZMod 657855283) := by
    calc
      _ = (_^18290)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^73160 = (450516916 : ZMod 657855283) := by
    calc
      _ = (_^36580)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 657855283)^146320 = (324384189 : ZMod 657855283) := by
    calc
      _ = (_^73160)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 657855283)^292640 = (284158320 : ZMod 657855283) := by
    calc
      _ = (_^146320)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 657855283)^585280 = (16331102 : ZMod 657855283) := by
    calc
      _ = (_^292640)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 657855283)^1170561 = (328098635 : ZMod 657855283) := by
    calc
      _ = (_^585280)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 657855283)^2341122 = (615325411 : ZMod 657855283) := by
    calc
      _ = (_^1170561)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  exact h22

private theorem pow_657855283_2_82614 : (2 : ZMod 657855283)^82614 = (76227837 : ZMod 657855283) := by
  have h0 : (2 : ZMod 657855283)^0 = (1 : ZMod 657855283) := by simp
  have h1 : (2 : ZMod 657855283)^1 = (2 : ZMod 657855283) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 657855283)^2 = (4 : ZMod 657855283) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 657855283)^5 = (32 : ZMod 657855283) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 657855283)^10 = (1024 : ZMod 657855283) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 657855283)^20 = (1048576 : ZMod 657855283) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 657855283)^40 = (235449883 : ZMod 657855283) := by
    calc
      _ = (_^20)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 657855283)^80 = (420420458 : ZMod 657855283) := by
    calc
      _ = (_^40)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 657855283)^161 = (338667876 : ZMod 657855283) := by
    calc
      _ = (_^80)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 657855283)^322 = (390796249 : ZMod 657855283) := by
    calc
      _ = (_^161)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 657855283)^645 = (87885131 : ZMod 657855283) := by
    calc
      _ = (_^322)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 657855283)^1290 = (262949819 : ZMod 657855283) := by
    calc
      _ = (_^645)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 657855283)^2581 = (169070166 : ZMod 657855283) := by
    calc
      _ = (_^1290)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 657855283)^5163 = (315688183 : ZMod 657855283) := by
    calc
      _ = (_^2581)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 657855283)^10326 = (517102825 : ZMod 657855283) := by
    calc
      _ = (_^5163)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 657855283)^20653 = (295668053 : ZMod 657855283) := by
    calc
      _ = (_^10326)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 657855283)^41307 = (573813156 : ZMod 657855283) := by
    calc
      _ = (_^20653)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 657855283)^82614 = (76227837 : ZMod 657855283) := by
    calc
      _ = (_^41307)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem prime_657855283 : Nat.Prime 657855283 := by
  apply lucas_primality 657855283 (2 : ZMod 657855283)
  · exact pow_657855283_2_657855282
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^1 : ℕ) * ((7^2 : ℕ) * ((281^1 : ℕ) * (7963^1 : ℕ))))) := by
      rw [show ((2^1 : ℕ) * ((3^1 : ℕ) * ((7^2 : ℕ) * ((281^1 : ℕ) * (7963^1 : ℕ))))) = 657855283-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL5 | hdR5
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL5
      subst q
      change (2 : ZMod 657855283)^328927641 ≠ 1
      rw [pow_657855283_2_328927641]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR5 with hdL4 | hdR4
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL4
        subst q
        change (2 : ZMod 657855283)^219285094 ≠ 1
        rw [pow_657855283_2_219285094]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
        · have heq : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hdL3
          subst q
          change (2 : ZMod 657855283)^93979326 ≠ 1
          rw [pow_657855283_2_93979326]
          decide +kernel
        · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
          · have heq : q = 281 := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hdL2
            subst q
            change (2 : ZMod 657855283)^2341122 ≠ 1
            rw [pow_657855283_2_2341122]
            decide +kernel
          · have heq : q = 7963 := Nat.prime_eq_prime_of_dvd_pow hq prime_7963 hdR2
            subst q
            change (2 : ZMod 657855283)^82614 ≠ 1
            rw [pow_657855283_2_82614]
            decide +kernel

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_167 : Nat.Prime 167 := by norm_num

private theorem prime_337 : Nat.Prime 337 := by norm_num

private theorem pow_112559_13_112558 : (13 : ZMod 112559)^112558 = (1 : ZMod 112559) := by
  have h0 : (13 : ZMod 112559)^0 = (1 : ZMod 112559) := by simp
  have h1 : (13 : ZMod 112559)^1 = (13 : ZMod 112559) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 112559)^3 = (2197 : ZMod 112559) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 112559)^6 = (99331 : ZMod 112559) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 112559)^13 = (34961 : ZMod 112559) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 112559)^27 = (25979 : ZMod 112559) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 112559)^54 = (4677 : ZMod 112559) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 112559)^109 = (42243 : ZMod 112559) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 112559)^219 = (51414 : ZMod 112559) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 112559)^439 = (42007 : ZMod 112559) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 112559)^879 = (7878 : ZMod 112559) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (13 : ZMod 112559)^1758 = (42875 : ZMod 112559) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (13 : ZMod 112559)^3517 = (51835 : ZMod 112559) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (13 : ZMod 112559)^7034 = (83895 : ZMod 112559) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (13 : ZMod 112559)^14069 = (62461 : ZMod 112559) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (13 : ZMod 112559)^28139 = (47522 : ZMod 112559) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (13 : ZMod 112559)^56279 = (112558 : ZMod 112559) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (13 : ZMod 112559)^112558 = (1 : ZMod 112559) := by
    calc
      _ = (_^56279)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_112559_13_56279 : (13 : ZMod 112559)^56279 = (112558 : ZMod 112559) := by
  have h0 : (13 : ZMod 112559)^0 = (1 : ZMod 112559) := by simp
  have h1 : (13 : ZMod 112559)^1 = (13 : ZMod 112559) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 112559)^3 = (2197 : ZMod 112559) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 112559)^6 = (99331 : ZMod 112559) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 112559)^13 = (34961 : ZMod 112559) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 112559)^27 = (25979 : ZMod 112559) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 112559)^54 = (4677 : ZMod 112559) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 112559)^109 = (42243 : ZMod 112559) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 112559)^219 = (51414 : ZMod 112559) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 112559)^439 = (42007 : ZMod 112559) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 112559)^879 = (7878 : ZMod 112559) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (13 : ZMod 112559)^1758 = (42875 : ZMod 112559) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (13 : ZMod 112559)^3517 = (51835 : ZMod 112559) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (13 : ZMod 112559)^7034 = (83895 : ZMod 112559) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (13 : ZMod 112559)^14069 = (62461 : ZMod 112559) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (13 : ZMod 112559)^28139 = (47522 : ZMod 112559) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (13 : ZMod 112559)^56279 = (112558 : ZMod 112559) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  exact h16

private theorem pow_112559_13_674 : (13 : ZMod 112559)^674 = (40243 : ZMod 112559) := by
  have h0 : (13 : ZMod 112559)^0 = (1 : ZMod 112559) := by simp
  have h1 : (13 : ZMod 112559)^1 = (13 : ZMod 112559) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 112559)^2 = (169 : ZMod 112559) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 112559)^5 = (33616 : ZMod 112559) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 112559)^10 = (55655 : ZMod 112559) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 112559)^21 = (32988 : ZMod 112559) := by
    calc
      _ = (_^10)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 112559)^42 = (100291 : ZMod 112559) := by
    calc
      _ = (_^21)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 112559)^84 = (12441 : ZMod 112559) := by
    calc
      _ = (_^42)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 112559)^168 = (9856 : ZMod 112559) := by
    calc
      _ = (_^84)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 112559)^337 = (30147 : ZMod 112559) := by
    calc
      _ = (_^168)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (13 : ZMod 112559)^674 = (40243 : ZMod 112559) := by
    calc
      _ = (_^337)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem pow_112559_13_334 : (13 : ZMod 112559)^334 = (51298 : ZMod 112559) := by
  have h0 : (13 : ZMod 112559)^0 = (1 : ZMod 112559) := by simp
  have h1 : (13 : ZMod 112559)^1 = (13 : ZMod 112559) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (13 : ZMod 112559)^2 = (169 : ZMod 112559) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (13 : ZMod 112559)^5 = (33616 : ZMod 112559) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (13 : ZMod 112559)^10 = (55655 : ZMod 112559) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (13 : ZMod 112559)^20 = (80463 : ZMod 112559) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (13 : ZMod 112559)^41 = (59665 : ZMod 112559) := by
    calc
      _ = (_^20)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (13 : ZMod 112559)^83 = (957 : ZMod 112559) := by
    calc
      _ = (_^41)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (13 : ZMod 112559)^167 = (87342 : ZMod 112559) := by
    calc
      _ = (_^83)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (13 : ZMod 112559)^334 = (51298 : ZMod 112559) := by
    calc
      _ = (_^167)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  exact h9

private theorem prime_112559 : Nat.Prime 112559 := by
  apply lucas_primality 112559 (13 : ZMod 112559)
  · exact pow_112559_13_112558
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((167^1 : ℕ) * (337^1 : ℕ))) := by
      rw [show ((2^1 : ℕ) * ((167^1 : ℕ) * (337^1 : ℕ))) = 112559-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (13 : ZMod 112559)^56279 ≠ 1
      rw [pow_112559_13_56279]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 167 := Nat.prime_eq_prime_of_dvd_pow hq prime_167 hdL2
        subst q
        change (13 : ZMod 112559)^674 ≠ 1
        rw [pow_112559_13_674]
        decide +kernel
      · have heq : q = 337 := Nat.prime_eq_prime_of_dvd_pow hq prime_337 hdR2
        subst q
        change (13 : ZMod 112559)^334 ≠ 1
        rw [pow_112559_13_334]
        decide +kernel

private theorem pow_225119_11_225118 : (11 : ZMod 225119)^225118 = (1 : ZMod 225119) := by
  have h0 : (11 : ZMod 225119)^0 = (1 : ZMod 225119) := by simp
  have h1 : (11 : ZMod 225119)^1 = (11 : ZMod 225119) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 225119)^3 = (1331 : ZMod 225119) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (11 : ZMod 225119)^6 = (195728 : ZMod 225119) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (11 : ZMod 225119)^13 = (91820 : ZMod 225119) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (11 : ZMod 225119)^27 = (13160 : ZMod 225119) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (11 : ZMod 225119)^54 = (69089 : ZMod 225119) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (11 : ZMod 225119)^109 = (108928 : ZMod 225119) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (11 : ZMod 225119)^219 = (32799 : ZMod 225119) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (11 : ZMod 225119)^439 = (138176 : ZMod 225119) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (11 : ZMod 225119)^879 = (209018 : ZMod 225119) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (11 : ZMod 225119)^1758 = (130232 : ZMod 225119) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (11 : ZMod 225119)^3517 = (117599 : ZMod 225119) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (11 : ZMod 225119)^7034 = (14393 : ZMod 225119) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (11 : ZMod 225119)^14069 = (88421 : ZMod 225119) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (11 : ZMod 225119)^28139 = (144795 : ZMod 225119) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (11 : ZMod 225119)^56279 = (153677 : ZMod 225119) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (11 : ZMod 225119)^112559 = (225118 : ZMod 225119) := by
    calc
      _ = (_^56279)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (11 : ZMod 225119)^225118 = (1 : ZMod 225119) := by
    calc
      _ = (_^112559)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_225119_11_112559 : (11 : ZMod 225119)^112559 = (225118 : ZMod 225119) := by
  have h0 : (11 : ZMod 225119)^0 = (1 : ZMod 225119) := by simp
  have h1 : (11 : ZMod 225119)^1 = (11 : ZMod 225119) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 225119)^3 = (1331 : ZMod 225119) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (11 : ZMod 225119)^6 = (195728 : ZMod 225119) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (11 : ZMod 225119)^13 = (91820 : ZMod 225119) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (11 : ZMod 225119)^27 = (13160 : ZMod 225119) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (11 : ZMod 225119)^54 = (69089 : ZMod 225119) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (11 : ZMod 225119)^109 = (108928 : ZMod 225119) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (11 : ZMod 225119)^219 = (32799 : ZMod 225119) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (11 : ZMod 225119)^439 = (138176 : ZMod 225119) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (11 : ZMod 225119)^879 = (209018 : ZMod 225119) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (11 : ZMod 225119)^1758 = (130232 : ZMod 225119) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (11 : ZMod 225119)^3517 = (117599 : ZMod 225119) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (11 : ZMod 225119)^7034 = (14393 : ZMod 225119) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (11 : ZMod 225119)^14069 = (88421 : ZMod 225119) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (11 : ZMod 225119)^28139 = (144795 : ZMod 225119) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (11 : ZMod 225119)^56279 = (153677 : ZMod 225119) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (11 : ZMod 225119)^112559 = (225118 : ZMod 225119) := by
    calc
      _ = (_^56279)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  exact h17

private theorem pow_225119_11_2 : (11 : ZMod 225119)^2 = (121 : ZMod 225119) := by
  have h0 : (11 : ZMod 225119)^0 = (1 : ZMod 225119) := by simp
  have h1 : (11 : ZMod 225119)^1 = (11 : ZMod 225119) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 225119)^2 = (121 : ZMod 225119) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  exact h2

private theorem prime_225119 : Nat.Prime 225119 := by
  apply lucas_primality 225119 (11 : ZMod 225119)
  · exact pow_225119_11_225118
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * (112559^1 : ℕ)) := by
      rw [show ((2^1 : ℕ) * (112559^1 : ℕ)) = 225119-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL2 | hdR2
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL2
      subst q
      change (11 : ZMod 225119)^112559 ≠ 1
      rw [pow_225119_11_112559]
      decide +kernel
    · have heq : q = 112559 := Nat.prime_eq_prime_of_dvd_pow hq prime_112559 hdR2
      subst q
      change (11 : ZMod 225119)^2 ≠ 1
      rw [pow_225119_11_2]
      decide +kernel

private theorem pow_450239_11_450238 : (11 : ZMod 450239)^450238 = (1 : ZMod 450239) := by
  have h0 : (11 : ZMod 450239)^0 = (1 : ZMod 450239) := by simp
  have h1 : (11 : ZMod 450239)^1 = (11 : ZMod 450239) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 450239)^3 = (1331 : ZMod 450239) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (11 : ZMod 450239)^6 = (420844 : ZMod 450239) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (11 : ZMod 450239)^13 = (180985 : ZMod 450239) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (11 : ZMod 450239)^27 = (308901 : ZMod 450239) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (11 : ZMod 450239)^54 = (226292 : ZMod 450239) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (11 : ZMod 450239)^109 = (151872 : ZMod 450239) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (11 : ZMod 450239)^219 = (168378 : ZMod 450239) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (11 : ZMod 450239)^439 = (113984 : ZMod 450239) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (11 : ZMod 450239)^879 = (110958 : ZMod 450239) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (11 : ZMod 450239)^1758 = (342548 : ZMod 450239) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (11 : ZMod 450239)^3517 = (148031 : ZMod 450239) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (11 : ZMod 450239)^7034 = (44831 : ZMod 450239) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (11 : ZMod 450239)^14069 = (368793 : ZMod 450239) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (11 : ZMod 450239)^28139 = (426780 : ZMod 450239) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (11 : ZMod 450239)^56279 = (108136 : ZMod 450239) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (11 : ZMod 450239)^112559 = (360502 : ZMod 450239) := by
    calc
      _ = (_^56279)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (11 : ZMod 450239)^225119 = (450238 : ZMod 450239) := by
    calc
      _ = (_^112559)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (11 : ZMod 450239)^450238 = (1 : ZMod 450239) := by
    calc
      _ = (_^225119)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  exact h19

private theorem pow_450239_11_225119 : (11 : ZMod 450239)^225119 = (450238 : ZMod 450239) := by
  have h0 : (11 : ZMod 450239)^0 = (1 : ZMod 450239) := by simp
  have h1 : (11 : ZMod 450239)^1 = (11 : ZMod 450239) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 450239)^3 = (1331 : ZMod 450239) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (11 : ZMod 450239)^6 = (420844 : ZMod 450239) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (11 : ZMod 450239)^13 = (180985 : ZMod 450239) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (11 : ZMod 450239)^27 = (308901 : ZMod 450239) := by
    calc
      _ = (_^13)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (11 : ZMod 450239)^54 = (226292 : ZMod 450239) := by
    calc
      _ = (_^27)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (11 : ZMod 450239)^109 = (151872 : ZMod 450239) := by
    calc
      _ = (_^54)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (11 : ZMod 450239)^219 = (168378 : ZMod 450239) := by
    calc
      _ = (_^109)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (11 : ZMod 450239)^439 = (113984 : ZMod 450239) := by
    calc
      _ = (_^219)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (11 : ZMod 450239)^879 = (110958 : ZMod 450239) := by
    calc
      _ = (_^439)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (11 : ZMod 450239)^1758 = (342548 : ZMod 450239) := by
    calc
      _ = (_^879)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (11 : ZMod 450239)^3517 = (148031 : ZMod 450239) := by
    calc
      _ = (_^1758)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (11 : ZMod 450239)^7034 = (44831 : ZMod 450239) := by
    calc
      _ = (_^3517)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (11 : ZMod 450239)^14069 = (368793 : ZMod 450239) := by
    calc
      _ = (_^7034)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (11 : ZMod 450239)^28139 = (426780 : ZMod 450239) := by
    calc
      _ = (_^14069)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (11 : ZMod 450239)^56279 = (108136 : ZMod 450239) := by
    calc
      _ = (_^28139)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (11 : ZMod 450239)^112559 = (360502 : ZMod 450239) := by
    calc
      _ = (_^56279)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (11 : ZMod 450239)^225119 = (450238 : ZMod 450239) := by
    calc
      _ = (_^112559)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_450239_11_2 : (11 : ZMod 450239)^2 = (121 : ZMod 450239) := by
  have h0 : (11 : ZMod 450239)^0 = (1 : ZMod 450239) := by simp
  have h1 : (11 : ZMod 450239)^1 = (11 : ZMod 450239) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (11 : ZMod 450239)^2 = (121 : ZMod 450239) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  exact h2

private theorem prime_450239 : Nat.Prime 450239 := by
  apply lucas_primality 450239 (11 : ZMod 450239)
  · exact pow_450239_11_450238
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * (225119^1 : ℕ)) := by
      rw [show ((2^1 : ℕ) * (225119^1 : ℕ)) = 450239-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL2 | hdR2
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL2
      subst q
      change (11 : ZMod 450239)^225119 ≠ 1
      rw [pow_450239_11_225119]
      decide +kernel
    · have heq : q = 225119 := Nat.prime_eq_prime_of_dvd_pow hq prime_225119 hdR2
      subst q
      change (11 : ZMod 450239)^2 ≠ 1
      rw [pow_450239_11_2]
      decide +kernel

private theorem prime_61 : Nat.Prime 61 := by norm_num

private theorem pow_1709_3_1708 : (3 : ZMod 1709)^1708 = (1 : ZMod 1709) := by
  have h0 : (3 : ZMod 1709)^0 = (1 : ZMod 1709) := by simp
  have h1 : (3 : ZMod 1709)^1 = (3 : ZMod 1709) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1709)^3 = (27 : ZMod 1709) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1709)^6 = (729 : ZMod 1709) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1709)^13 = (1535 : ZMod 1709) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1709)^26 = (1223 : ZMod 1709) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1709)^53 = (1062 : ZMod 1709) := by
    calc
      _ = (_^26)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1709)^106 = (1613 : ZMod 1709) := by
    calc
      _ = (_^53)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1709)^213 = (304 : ZMod 1709) := by
    calc
      _ = (_^106)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 1709)^427 = (390 : ZMod 1709) := by
    calc
      _ = (_^213)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 1709)^854 = (1708 : ZMod 1709) := by
    calc
      _ = (_^427)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 1709)^1708 = (1 : ZMod 1709) := by
    calc
      _ = (_^854)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  exact h11

private theorem pow_1709_3_854 : (3 : ZMod 1709)^854 = (1708 : ZMod 1709) := by
  have h0 : (3 : ZMod 1709)^0 = (1 : ZMod 1709) := by simp
  have h1 : (3 : ZMod 1709)^1 = (3 : ZMod 1709) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1709)^3 = (27 : ZMod 1709) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1709)^6 = (729 : ZMod 1709) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1709)^13 = (1535 : ZMod 1709) := by
    calc
      _ = (_^6)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1709)^26 = (1223 : ZMod 1709) := by
    calc
      _ = (_^13)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1709)^53 = (1062 : ZMod 1709) := by
    calc
      _ = (_^26)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1709)^106 = (1613 : ZMod 1709) := by
    calc
      _ = (_^53)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1709)^213 = (304 : ZMod 1709) := by
    calc
      _ = (_^106)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 1709)^427 = (390 : ZMod 1709) := by
    calc
      _ = (_^213)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 1709)^854 = (1708 : ZMod 1709) := by
    calc
      _ = (_^427)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  exact h10

private theorem pow_1709_3_244 : (3 : ZMod 1709)^244 = (880 : ZMod 1709) := by
  have h0 : (3 : ZMod 1709)^0 = (1 : ZMod 1709) := by simp
  have h1 : (3 : ZMod 1709)^1 = (3 : ZMod 1709) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1709)^3 = (27 : ZMod 1709) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1709)^7 = (478 : ZMod 1709) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1709)^15 = (143 : ZMod 1709) := by
    calc
      _ = (_^7)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1709)^30 = (1650 : ZMod 1709) := by
    calc
      _ = (_^15)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 1709)^61 = (189 : ZMod 1709) := by
    calc
      _ = (_^30)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 1709)^122 = (1541 : ZMod 1709) := by
    calc
      _ = (_^61)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 1709)^244 = (880 : ZMod 1709) := by
    calc
      _ = (_^122)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  exact h8

private theorem pow_1709_3_28 : (3 : ZMod 1709)^28 = (753 : ZMod 1709) := by
  have h0 : (3 : ZMod 1709)^0 = (1 : ZMod 1709) := by simp
  have h1 : (3 : ZMod 1709)^1 = (3 : ZMod 1709) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 1709)^3 = (27 : ZMod 1709) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 1709)^7 = (478 : ZMod 1709) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 1709)^14 = (1187 : ZMod 1709) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 1709)^28 = (753 : ZMod 1709) := by
    calc
      _ = (_^14)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  exact h5

private theorem prime_1709 : Nat.Prime 1709 := by
  apply lucas_primality 1709 (3 : ZMod 1709)
  · exact pow_1709_3_1708
  · intro q hq hd
    have hd' : q ∣ ((2^2 : ℕ) * ((7^1 : ℕ) * (61^1 : ℕ))) := by
      rw [show ((2^2 : ℕ) * ((7^1 : ℕ) * (61^1 : ℕ))) = 1709-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (3 : ZMod 1709)^854 ≠ 1
      rw [pow_1709_3_854]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hdL2
        subst q
        change (3 : ZMod 1709)^244 ≠ 1
        rw [pow_1709_3_244]
        decide +kernel
      · have heq : q = 61 := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hdR2
        subst q
        change (3 : ZMod 1709)^28 ≠ 1
        rw [pow_1709_3_28]
        decide +kernel

private theorem pow_481939_3_481938 : (3 : ZMod 481939)^481938 = (1 : ZMod 481939) := by
  have h0 : (3 : ZMod 481939)^0 = (1 : ZMod 481939) := by simp
  have h1 : (3 : ZMod 481939)^1 = (3 : ZMod 481939) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 481939)^3 = (27 : ZMod 481939) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 481939)^7 = (2187 : ZMod 481939) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 481939)^14 = (445518 : ZMod 481939) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 481939)^29 = (97400 : ZMod 481939) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 481939)^58 = (272724 : ZMod 481939) := by
    calc
      _ = (_^29)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 481939)^117 = (275162 : ZMod 481939) := by
    calc
      _ = (_^58)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 481939)^235 = (190581 : ZMod 481939) := by
    calc
      _ = (_^117)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 481939)^470 = (266765 : ZMod 481939) := by
    calc
      _ = (_^235)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 481939)^941 = (393577 : ZMod 481939) := by
    calc
      _ = (_^470)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 481939)^1882 = (431244 : ZMod 481939) := by
    calc
      _ = (_^941)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 481939)^3765 = (370892 : ZMod 481939) := by
    calc
      _ = (_^1882)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 481939)^7530 = (63016 : ZMod 481939) := by
    calc
      _ = (_^3765)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 481939)^15060 = (320835 : ZMod 481939) := by
    calc
      _ = (_^7530)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 481939)^30121 = (467730 : ZMod 481939) := by
    calc
      _ = (_^15060)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (3 : ZMod 481939)^60242 = (445179 : ZMod 481939) := by
    calc
      _ = (_^30121)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (3 : ZMod 481939)^120484 = (422583 : ZMod 481939) := by
    calc
      _ = (_^60242)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (3 : ZMod 481939)^240969 = (481938 : ZMod 481939) := by
    calc
      _ = (_^120484)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (3 : ZMod 481939)^481938 = (1 : ZMod 481939) := by
    calc
      _ = (_^240969)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  exact h19

private theorem pow_481939_3_240969 : (3 : ZMod 481939)^240969 = (481938 : ZMod 481939) := by
  have h0 : (3 : ZMod 481939)^0 = (1 : ZMod 481939) := by simp
  have h1 : (3 : ZMod 481939)^1 = (3 : ZMod 481939) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 481939)^3 = (27 : ZMod 481939) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 481939)^7 = (2187 : ZMod 481939) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 481939)^14 = (445518 : ZMod 481939) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 481939)^29 = (97400 : ZMod 481939) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 481939)^58 = (272724 : ZMod 481939) := by
    calc
      _ = (_^29)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 481939)^117 = (275162 : ZMod 481939) := by
    calc
      _ = (_^58)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 481939)^235 = (190581 : ZMod 481939) := by
    calc
      _ = (_^117)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 481939)^470 = (266765 : ZMod 481939) := by
    calc
      _ = (_^235)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 481939)^941 = (393577 : ZMod 481939) := by
    calc
      _ = (_^470)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 481939)^1882 = (431244 : ZMod 481939) := by
    calc
      _ = (_^941)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 481939)^3765 = (370892 : ZMod 481939) := by
    calc
      _ = (_^1882)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 481939)^7530 = (63016 : ZMod 481939) := by
    calc
      _ = (_^3765)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 481939)^15060 = (320835 : ZMod 481939) := by
    calc
      _ = (_^7530)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 481939)^30121 = (467730 : ZMod 481939) := by
    calc
      _ = (_^15060)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (3 : ZMod 481939)^60242 = (445179 : ZMod 481939) := by
    calc
      _ = (_^30121)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (3 : ZMod 481939)^120484 = (422583 : ZMod 481939) := by
    calc
      _ = (_^60242)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (3 : ZMod 481939)^240969 = (481938 : ZMod 481939) := by
    calc
      _ = (_^120484)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_481939_3_160646 : (3 : ZMod 481939)^160646 = (151935 : ZMod 481939) := by
  have h0 : (3 : ZMod 481939)^0 = (1 : ZMod 481939) := by simp
  have h1 : (3 : ZMod 481939)^1 = (3 : ZMod 481939) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 481939)^2 = (9 : ZMod 481939) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 481939)^4 = (81 : ZMod 481939) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 481939)^9 = (19683 : ZMod 481939) := by
    calc
      _ = (_^4)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 481939)^19 = (306538 : ZMod 481939) := by
    calc
      _ = (_^9)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 481939)^39 = (394513 : ZMod 481939) := by
    calc
      _ = (_^19)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 481939)^78 = (234875 : ZMod 481939) := by
    calc
      _ = (_^39)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 481939)^156 = (154112 : ZMod 481939) := by
    calc
      _ = (_^78)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 481939)^313 = (218055 : ZMod 481939) := by
    calc
      _ = (_^156)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 481939)^627 = (125794 : ZMod 481939) := by
    calc
      _ = (_^313)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 481939)^1255 = (435930 : ZMod 481939) := by
    calc
      _ = (_^627)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 481939)^2510 = (151993 : ZMod 481939) := by
    calc
      _ = (_^1255)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 481939)^5020 = (126084 : ZMod 481939) := by
    calc
      _ = (_^2510)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 481939)^10040 = (417141 : ZMod 481939) := by
    calc
      _ = (_^5020)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (3 : ZMod 481939)^20080 = (128236 : ZMod 481939) := by
    calc
      _ = (_^10040)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (3 : ZMod 481939)^40161 = (211292 : ZMod 481939) := by
    calc
      _ = (_^20080)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (3 : ZMod 481939)^80323 = (151936 : ZMod 481939) := by
    calc
      _ = (_^40161)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (3 : ZMod 481939)^160646 = (151935 : ZMod 481939) := by
    calc
      _ = (_^80323)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  exact h18

private theorem pow_481939_3_10254 : (3 : ZMod 481939)^10254 = (425751 : ZMod 481939) := by
  have h0 : (3 : ZMod 481939)^0 = (1 : ZMod 481939) := by simp
  have h1 : (3 : ZMod 481939)^1 = (3 : ZMod 481939) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 481939)^2 = (9 : ZMod 481939) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 481939)^5 = (243 : ZMod 481939) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 481939)^10 = (59049 : ZMod 481939) := by
    calc
      _ = (_^5)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 481939)^20 = (437675 : ZMod 481939) := by
    calc
      _ = (_^10)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 481939)^40 = (219661 : ZMod 481939) := by
    calc
      _ = (_^20)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 481939)^80 = (186119 : ZMod 481939) := by
    calc
      _ = (_^40)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 481939)^160 = (434597 : ZMod 481939) := by
    calc
      _ = (_^80)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 481939)^320 = (248614 : ZMod 481939) := by
    calc
      _ = (_^160)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (3 : ZMod 481939)^640 = (244246 : ZMod 481939) := by
    calc
      _ = (_^320)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (3 : ZMod 481939)^1281 = (277898 : ZMod 481939) := by
    calc
      _ = (_^640)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (3 : ZMod 481939)^2563 = (323620 : ZMod 481939) := by
    calc
      _ = (_^1281)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (3 : ZMod 481939)^5127 = (184808 : ZMod 481939) := by
    calc
      _ = (_^2563)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (3 : ZMod 481939)^10254 = (425751 : ZMod 481939) := by
    calc
      _ = (_^5127)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  exact h14

private theorem pow_481939_3_282 : (3 : ZMod 481939)^282 = (129944 : ZMod 481939) := by
  have h0 : (3 : ZMod 481939)^0 = (1 : ZMod 481939) := by simp
  have h1 : (3 : ZMod 481939)^1 = (3 : ZMod 481939) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (3 : ZMod 481939)^2 = (9 : ZMod 481939) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (3 : ZMod 481939)^4 = (81 : ZMod 481939) := by
    calc
      _ = (_^2)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (3 : ZMod 481939)^8 = (6561 : ZMod 481939) := by
    calc
      _ = (_^4)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (3 : ZMod 481939)^17 = (462450 : ZMod 481939) := by
    calc
      _ = (_^8)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (3 : ZMod 481939)^35 = (159567 : ZMod 481939) := by
    calc
      _ = (_^17)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (3 : ZMod 481939)^70 = (308180 : ZMod 481939) := by
    calc
      _ = (_^35)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (3 : ZMod 481939)^141 = (472644 : ZMod 481939) := by
    calc
      _ = (_^70)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (3 : ZMod 481939)^282 = (129944 : ZMod 481939) := by
    calc
      _ = (_^141)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  exact h9

private theorem prime_481939 : Nat.Prime 481939 := by
  apply lucas_primality 481939 (3 : ZMod 481939)
  · exact pow_481939_3_481938
  · intro q hq hd
    have hd' : q ∣ ((2^1 : ℕ) * ((3^1 : ℕ) * ((47^1 : ℕ) * (1709^1 : ℕ)))) := by
      rw [show ((2^1 : ℕ) * ((3^1 : ℕ) * ((47^1 : ℕ) * (1709^1 : ℕ)))) = 481939-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL4
      subst q
      change (3 : ZMod 481939)^240969 ≠ 1
      rw [pow_481939_3_240969]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL3
        subst q
        change (3 : ZMod 481939)^160646 ≠ 1
        rw [pow_481939_3_160646]
        decide +kernel
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 47 := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hdL2
          subst q
          change (3 : ZMod 481939)^10254 ≠ 1
          rw [pow_481939_3_10254]
          decide +kernel
        · have heq : q = 1709 := Nat.prime_eq_prime_of_dvd_pow hq prime_1709 hdR2
          subst q
          change (3 : ZMod 481939)^282 ≠ 1
          rw [pow_481939_3_282]
          decide +kernel

private theorem pow_5783269_2_5783268 : (2 : ZMod 5783269)^5783268 = (1 : ZMod 5783269) := by
  have h0 : (2 : ZMod 5783269)^0 = (1 : ZMod 5783269) := by simp
  have h1 : (2 : ZMod 5783269)^1 = (2 : ZMod 5783269) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 5783269)^2 = (4 : ZMod 5783269) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 5783269)^5 = (32 : ZMod 5783269) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 5783269)^11 = (2048 : ZMod 5783269) := by
    calc
      _ = (_^5)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 5783269)^22 = (4194304 : ZMod 5783269) := by
    calc
      _ = (_^11)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 5783269)^44 = (2240626 : ZMod 5783269) := by
    calc
      _ = (_^22)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 5783269)^88 = (1102397 : ZMod 5783269) := by
    calc
      _ = (_^44)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 5783269)^176 = (347756 : ZMod 5783269) := by
    calc
      _ = (_^88)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 5783269)^352 = (297477 : ZMod 5783269) := by
    calc
      _ = (_^176)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 5783269)^705 = (5533120 : ZMod 5783269) := by
    calc
      _ = (_^352)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 5783269)^1411 = (4886511 : ZMod 5783269) := by
    calc
      _ = (_^705)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 5783269)^2823 = (5362421 : ZMod 5783269) := by
    calc
      _ = (_^1411)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 5783269)^5647 = (851958 : ZMod 5783269) := by
    calc
      _ = (_^2823)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 5783269)^11295 = (732569 : ZMod 5783269) := by
    calc
      _ = (_^5647)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 5783269)^22590 = (4676175 : ZMod 5783269) := by
    calc
      _ = (_^11295)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 5783269)^45181 = (501525 : ZMod 5783269) := by
    calc
      _ = (_^22590)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 5783269)^90363 = (2780554 : ZMod 5783269) := by
    calc
      _ = (_^45181)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 5783269)^180727 = (3437772 : ZMod 5783269) := by
    calc
      _ = (_^90363)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 5783269)^361454 = (4190952 : ZMod 5783269) := by
    calc
      _ = (_^180727)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 5783269)^722908 = (1549854 : ZMod 5783269) := by
    calc
      _ = (_^361454)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 5783269)^1445817 = (2683560 : ZMod 5783269) := by
    calc
      _ = (_^722908)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 5783269)^2891634 = (5783268 : ZMod 5783269) := by
    calc
      _ = (_^1445817)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  have h23 : (2 : ZMod 5783269)^5783268 = (1 : ZMod 5783269) := by
    calc
      _ = (_^2891634)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h22] <;> decide +kernel
  exact h23

private theorem pow_5783269_2_2891634 : (2 : ZMod 5783269)^2891634 = (5783268 : ZMod 5783269) := by
  have h0 : (2 : ZMod 5783269)^0 = (1 : ZMod 5783269) := by simp
  have h1 : (2 : ZMod 5783269)^1 = (2 : ZMod 5783269) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 5783269)^2 = (4 : ZMod 5783269) := by
    calc
      _ = (_^1)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 5783269)^5 = (32 : ZMod 5783269) := by
    calc
      _ = (_^2)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 5783269)^11 = (2048 : ZMod 5783269) := by
    calc
      _ = (_^5)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 5783269)^22 = (4194304 : ZMod 5783269) := by
    calc
      _ = (_^11)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 5783269)^44 = (2240626 : ZMod 5783269) := by
    calc
      _ = (_^22)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 5783269)^88 = (1102397 : ZMod 5783269) := by
    calc
      _ = (_^44)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 5783269)^176 = (347756 : ZMod 5783269) := by
    calc
      _ = (_^88)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 5783269)^352 = (297477 : ZMod 5783269) := by
    calc
      _ = (_^176)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 5783269)^705 = (5533120 : ZMod 5783269) := by
    calc
      _ = (_^352)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 5783269)^1411 = (4886511 : ZMod 5783269) := by
    calc
      _ = (_^705)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 5783269)^2823 = (5362421 : ZMod 5783269) := by
    calc
      _ = (_^1411)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 5783269)^5647 = (851958 : ZMod 5783269) := by
    calc
      _ = (_^2823)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 5783269)^11295 = (732569 : ZMod 5783269) := by
    calc
      _ = (_^5647)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 5783269)^22590 = (4676175 : ZMod 5783269) := by
    calc
      _ = (_^11295)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 5783269)^45181 = (501525 : ZMod 5783269) := by
    calc
      _ = (_^22590)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 5783269)^90363 = (2780554 : ZMod 5783269) := by
    calc
      _ = (_^45181)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 5783269)^180727 = (3437772 : ZMod 5783269) := by
    calc
      _ = (_^90363)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 5783269)^361454 = (4190952 : ZMod 5783269) := by
    calc
      _ = (_^180727)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 5783269)^722908 = (1549854 : ZMod 5783269) := by
    calc
      _ = (_^361454)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 5783269)^1445817 = (2683560 : ZMod 5783269) := by
    calc
      _ = (_^722908)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  have h22 : (2 : ZMod 5783269)^2891634 = (5783268 : ZMod 5783269) := by
    calc
      _ = (_^1445817)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h21] <;> decide +kernel
  exact h22

private theorem pow_5783269_2_1927756 : (2 : ZMod 5783269)^1927756 = (531448 : ZMod 5783269) := by
  have h0 : (2 : ZMod 5783269)^0 = (1 : ZMod 5783269) := by simp
  have h1 : (2 : ZMod 5783269)^1 = (2 : ZMod 5783269) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 5783269)^3 = (8 : ZMod 5783269) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 5783269)^7 = (128 : ZMod 5783269) := by
    calc
      _ = (_^3)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 5783269)^14 = (16384 : ZMod 5783269) := by
    calc
      _ = (_^7)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  have h5 : (2 : ZMod 5783269)^29 = (4810164 : ZMod 5783269) := by
    calc
      _ = (_^14)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h4] <;> decide +kernel
  have h6 : (2 : ZMod 5783269)^58 = (4008041 : ZMod 5783269) := by
    calc
      _ = (_^29)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h5] <;> decide +kernel
  have h7 : (2 : ZMod 5783269)^117 = (2100663 : ZMod 5783269) := by
    calc
      _ = (_^58)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h6] <;> decide +kernel
  have h8 : (2 : ZMod 5783269)^235 = (855150 : ZMod 5783269) := by
    calc
      _ = (_^117)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h7] <;> decide +kernel
  have h9 : (2 : ZMod 5783269)^470 = (4507257 : ZMod 5783269) := by
    calc
      _ = (_^235)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h8] <;> decide +kernel
  have h10 : (2 : ZMod 5783269)^941 = (4839382 : ZMod 5783269) := by
    calc
      _ = (_^470)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h9] <;> decide +kernel
  have h11 : (2 : ZMod 5783269)^1882 = (4296050 : ZMod 5783269) := by
    calc
      _ = (_^941)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h10] <;> decide +kernel
  have h12 : (2 : ZMod 5783269)^3765 = (900015 : ZMod 5783269) := by
    calc
      _ = (_^1882)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h11] <;> decide +kernel
  have h13 : (2 : ZMod 5783269)^7530 = (4994278 : ZMod 5783269) := by
    calc
      _ = (_^3765)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h12] <;> decide +kernel
  have h14 : (2 : ZMod 5783269)^15060 = (1506190 : ZMod 5783269) := by
    calc
      _ = (_^7530)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h13] <;> decide +kernel
  have h15 : (2 : ZMod 5783269)^30121 = (4987671 : ZMod 5783269) := by
    calc
      _ = (_^15060)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h14] <;> decide +kernel
  have h16 : (2 : ZMod 5783269)^60242 = (3168823 : ZMod 5783269) := by
    calc
      _ = (_^30121)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h15] <;> decide +kernel
  have h17 : (2 : ZMod 5783269)^120484 = (1290050 : ZMod 5783269) := by
    calc
      _ = (_^60242)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h16] <;> decide +kernel
  have h18 : (2 : ZMod 5783269)^240969 = (1630892 : ZMod 5783269) := by
    calc
      _ = (_^120484)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h17] <;> decide +kernel
  have h19 : (2 : ZMod 5783269)^481939 = (4673596 : ZMod 5783269) := by
    calc
      _ = (_^240969)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h18] <;> decide +kernel
  have h20 : (2 : ZMod 5783269)^963878 = (531449 : ZMod 5783269) := by
    calc
      _ = (_^481939)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h19] <;> decide +kernel
  have h21 : (2 : ZMod 5783269)^1927756 = (531448 : ZMod 5783269) := by
    calc
      _ = (_^963878)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h20] <;> decide +kernel
  exact h21

private theorem pow_5783269_2_12 : (2 : ZMod 5783269)^12 = (4096 : ZMod 5783269) := by
  have h0 : (2 : ZMod 5783269)^0 = (1 : ZMod 5783269) := by simp
  have h1 : (2 : ZMod 5783269)^1 = (2 : ZMod 5783269) := by
    calc
      _ = (_^0)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h0] <;> decide +kernel
  have h2 : (2 : ZMod 5783269)^3 = (8 : ZMod 5783269) := by
    calc
      _ = (_^1)^2 * _^1 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h1] <;> decide +kernel
  have h3 : (2 : ZMod 5783269)^6 = (64 : ZMod 5783269) := by
    calc
      _ = (_^3)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h2] <;> decide +kernel
  have h4 : (2 : ZMod 5783269)^12 = (4096 : ZMod 5783269) := by
    calc
      _ = (_^6)^2 * _^0 := by rw [← pow_mul, ← pow_add]
      _ = _ := by rw [h3] <;> decide +kernel
  exact h4

private theorem prime_5783269 : Nat.Prime 5783269 := by
  apply lucas_primality 5783269 (2 : ZMod 5783269)
  · exact pow_5783269_2_5783268
  · intro q hq hd
    have hd' : q ∣ ((2^2 : ℕ) * ((3^1 : ℕ) * (481939^1 : ℕ))) := by
      rw [show ((2^2 : ℕ) * ((3^1 : ℕ) * (481939^1 : ℕ))) = 5783269-1 by norm_num]
      exact hd
    rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hdL3
      subst q
      change (2 : ZMod 5783269)^2891634 ≠ 1
      rw [pow_5783269_2_2891634]
      decide +kernel
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL2
        subst q
        change (2 : ZMod 5783269)^1927756 ≠ 1
        rw [pow_5783269_2_1927756]
        decide +kernel
      · have heq : q = 481939 := Nat.prime_eq_prime_of_dvd_pow hq prime_481939 hdR2
        subst q
        change (2 : ZMod 5783269)^12 ≠ 1
        rw [pow_5783269_2_12]
        decide +kernel

private theorem w_3 : W 3 = 10 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 5) (k := 2) (by omega)
  rw [show (5 : ℕ) - 2 = 3 by omega,
      show (2 : ℕ).factorial = 2 by norm_num [Nat.factorial],
      show (3 : ℕ).factorial = 6 by norm_num [Nat.factorial],
      show (5 : ℕ).factorial = 120 by norm_num [Nat.factorial],
      mul_assoc, show (2 : ℕ) * 6 = 12 by norm_num] at h
  change Nat.choose 5 2 = 10
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (12 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_3 (q : ℕ) (hq : q.Prime) (hpq : 3 < q) :
    ¬ W 3 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (9 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_3]; norm_num : 1 ≤ W 3)).mp hc.symm
    simpa [w_3] using h
  have hd' : q ∣ (3^2 : ℕ) := by
    rw [show (3^2 : ℕ) = 9 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd'
  subst q <;> (first | omega | norm_num at hd)

private theorem w_5 : W 5 = 126 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 9) (k := 4) (by omega)
  rw [show (9 : ℕ) - 4 = 5 by omega,
      show (4 : ℕ).factorial = 24 by norm_num [Nat.factorial],
      show (5 : ℕ).factorial = 120 by norm_num [Nat.factorial],
      show (9 : ℕ).factorial = 362880 by norm_num [Nat.factorial],
      mul_assoc, show (24 : ℕ) * 120 = 2880 by norm_num] at h
  change Nat.choose 9 4 = 126
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (2880 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_5 (q : ℕ) (hq : q.Prime) (hpq : 5 < q) :
    ¬ W 5 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (125 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_5]; norm_num : 1 ≤ W 5)).mp hc.symm
    simpa [w_5] using h
  have hd' : q ∣ (5^3 : ℕ) := by
    rw [show (5^3 : ℕ) = 125 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd'
  subst q <;> (first | omega | norm_num at hd)

private theorem w_7 : W 7 = 1716 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 13) (k := 6) (by omega)
  rw [show (13 : ℕ) - 6 = 7 by omega,
      show (6 : ℕ).factorial = 720 by norm_num [Nat.factorial],
      show (7 : ℕ).factorial = 5040 by norm_num [Nat.factorial],
      show (13 : ℕ).factorial = 6227020800 by norm_num [Nat.factorial],
      mul_assoc, show (720 : ℕ) * 5040 = 3628800 by norm_num] at h
  change Nat.choose 13 6 = 1716
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (3628800 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_7 (q : ℕ) (hq : q.Prime) (hpq : 7 < q) :
    ¬ W 7 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (1715 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_7]; norm_num : 1 ≤ W 7)).mp hc.symm
    simpa [w_7] using h
  have hd' : q ∣ ((5^1 : ℕ) * (7^3 : ℕ)) := by
    rw [show ((5^1 : ℕ) * (7^3 : ℕ)) = 1715 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL2 | hdR2
  · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL2
    subst q <;> (first | omega | norm_num at hd)
  · have heq : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hdR2
    subst q <;> (first | omega | norm_num at hd)

private theorem w_9 : W 9 = 24310 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 17) (k := 8) (by omega)
  rw [show (17 : ℕ) - 8 = 9 by omega,
      show (8 : ℕ).factorial = 40320 by norm_num [Nat.factorial],
      show (9 : ℕ).factorial = 362880 by norm_num [Nat.factorial],
      show (17 : ℕ).factorial = 355687428096000 by norm_num [Nat.factorial],
      mul_assoc, show (40320 : ℕ) * 362880 = 14631321600 by norm_num] at h
  change Nat.choose 17 8 = 24310
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (14631321600 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_9 (q : ℕ) (hq : q.Prime) (hpq : 3 < q) :
    ¬ W 9 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (24309 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_9]; norm_num : 1 ≤ W 9)).mp hc.symm
    simpa [w_9] using h
  have hd' : q ∣ ((3^2 : ℕ) * ((37^1 : ℕ) * (73^1 : ℕ))) := by
    rw [show ((3^2 : ℕ) * ((37^1 : ℕ) * (73^1 : ℕ))) = 24309 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 37 := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 73 := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_11 : W 11 = 352716 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 21) (k := 10) (by omega)
  rw [show (21 : ℕ) - 10 = 11 by omega,
      show (10 : ℕ).factorial = 3628800 by norm_num [Nat.factorial],
      show (11 : ℕ).factorial = 39916800 by norm_num [Nat.factorial],
      show (21 : ℕ).factorial = 51090942171709440000 by norm_num [Nat.factorial],
      mul_assoc, show (3628800 : ℕ) * 39916800 = 144850083840000 by norm_num] at h
  change Nat.choose 21 10 = 352716
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (144850083840000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_11 (q : ℕ) (hq : q.Prime) (hpq : 11 < q) :
    ¬ W 11 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (352715 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_11]; norm_num : 1 ≤ W 11)).mp hc.symm
    simpa [w_11] using h
  have hd' : q ∣ ((5^1 : ℕ) * ((11^3 : ℕ) * (53^1 : ℕ))) := by
    rw [show ((5^1 : ℕ) * ((11^3 : ℕ) * (53^1 : ℕ))) = 352715 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 11 := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 53 := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_13 : W 13 = 5200300 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 25) (k := 12) (by omega)
  rw [show (25 : ℕ) - 12 = 13 by omega,
      show (12 : ℕ).factorial = 479001600 by norm_num [Nat.factorial],
      show (13 : ℕ).factorial = 6227020800 by norm_num [Nat.factorial],
      show (25 : ℕ).factorial = 15511210043330985984000000 by norm_num [Nat.factorial],
      mul_assoc, show (479001600 : ℕ) * 6227020800 = 2982752926433280000 by norm_num] at h
  change Nat.choose 25 12 = 5200300
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (2982752926433280000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_13 (q : ℕ) (hq : q.Prime) (hpq : 13 < q) :
    ¬ W 13 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (5200299 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_13]; norm_num : 1 ≤ W 13)).mp hc.symm
    simpa [w_13] using h
  have hd' : q ∣ ((3^2 : ℕ) * ((13^3 : ℕ) * (263^1 : ℕ))) := by
    rw [show ((3^2 : ℕ) * ((13^3 : ℕ) * (263^1 : ℕ))) = 5200299 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 13 := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 263 := Nat.prime_eq_prime_of_dvd_pow hq prime_263 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_17 : W 17 = 1166803110 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 33) (k := 16) (by omega)
  rw [show (33 : ℕ) - 16 = 17 by omega,
      show (16 : ℕ).factorial = 20922789888000 by norm_num [Nat.factorial],
      show (17 : ℕ).factorial = 355687428096000 by norm_num [Nat.factorial],
      show (33 : ℕ).factorial = 8683317618811886495518194401280000000 by norm_num [Nat.factorial],
      mul_assoc, show (20922789888000 : ℕ) * 355687428096000 = 7441973323855715893248000000 by norm_num] at h
  change Nat.choose 33 16 = 1166803110
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (7441973323855715893248000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_17 (q : ℕ) (hq : q.Prime) (hpq : 17 < q) :
    ¬ W 17 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (1166803109 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_17]; norm_num : 1 ≤ W 17)).mp hc.symm
    simpa [w_17] using h
  have hd' : q ∣ ((17^3 : ℕ) * ((53^1 : ℕ) * (4481^1 : ℕ))) := by
    rw [show ((17^3 : ℕ) * ((53^1 : ℕ) * (4481^1 : ℕ))) = 1166803109 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 53 := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 4481 := Nat.prime_eq_prime_of_dvd_pow hq prime_4481 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_19 : W 19 = 17672631900 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 37) (k := 18) (by omega)
  rw [show (37 : ℕ) - 18 = 19 by omega,
      show (18 : ℕ).factorial = 6402373705728000 by norm_num [Nat.factorial],
      show (19 : ℕ).factorial = 121645100408832000 by norm_num [Nat.factorial],
      show (37 : ℕ).factorial = 13763753091226345046315979581580902400000000 by norm_num [Nat.factorial],
      mul_assoc, show (6402373705728000 : ℕ) * 121645100408832000 = 778817392288148379660189696000000 by norm_num] at h
  change Nat.choose 37 18 = 17672631900
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (778817392288148379660189696000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_19 (q : ℕ) (hq : q.Prime) (hpq : 19 < q) :
    ¬ W 19 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (17672631899 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_19]; norm_num : 1 ≤ W 19)).mp hc.symm
    simpa [w_19] using h
  have hd' : q ∣ ((13^1 : ℕ) * ((19^3 : ℕ) * (198197^1 : ℕ))) := by
    rw [show ((13^1 : ℕ) * ((19^3 : ℕ) * (198197^1 : ℕ))) = 17672631899 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 13 := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 19 := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 198197 := Nat.prime_eq_prime_of_dvd_pow hq prime_198197 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_23 : W 23 = 4116715363800 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 45) (k := 22) (by omega)
  rw [show (45 : ℕ) - 22 = 23 by omega,
      show (22 : ℕ).factorial = 1124000727777607680000 by norm_num [Nat.factorial],
      show (23 : ℕ).factorial = 25852016738884976640000 by norm_num [Nat.factorial],
      show (45 : ℕ).factorial = 119622220865480194561963161495657715064383733760000000000 by norm_num [Nat.factorial],
      mul_assoc, show (1124000727777607680000 : ℕ) * 25852016738884976640000 = 29057685629025609672383529751884595200000000 by norm_num] at h
  change Nat.choose 45 22 = 4116715363800
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (29057685629025609672383529751884595200000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_23 (q : ℕ) (hq : q.Prime) (hpq : 23 < q) :
    ¬ W 23 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (4116715363799 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_23]; norm_num : 1 ≤ W 23)).mp hc.symm
    simpa [w_23] using h
  have hd' : q ∣ ((23^3 : ℕ) * ((4817^1 : ℕ) * (70241^1 : ℕ))) := by
    rw [show ((23^3 : ℕ) * ((4817^1 : ℕ) * (70241^1 : ℕ))) = 4116715363799 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 23 := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 4817 := Nat.prime_eq_prime_of_dvd_pow hq prime_4817 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 70241 := Nat.prime_eq_prime_of_dvd_pow hq prime_70241 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_25 : W 25 = 63205303218876 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 49) (k := 24) (by omega)
  rw [show (49 : ℕ) - 24 = 25 by omega,
      show (24 : ℕ).factorial = 620448401733239439360000 by norm_num [Nat.factorial],
      show (25 : ℕ).factorial = 15511210043330985984000000 by norm_num [Nat.factorial],
      show (49 : ℕ).factorial = 608281864034267560872252163321295376887552831379210240000000000 by norm_num [Nat.factorial],
      mul_assoc, show (620448401733239439360000 : ℕ) * 15511210043330985984000000 = 9623905480333281923493425053824177930240000000000 by norm_num] at h
  change Nat.choose 49 24 = 63205303218876
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (9623905480333281923493425053824177930240000000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_25 (q : ℕ) (hq : q.Prime) (hpq : 5 < q) :
    ¬ W 25 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (63205303218875 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_25]; norm_num : 1 ≤ W 25)).mp hc.symm
    simpa [w_25] using h
  have hd' : q ∣ ((5^3 : ℕ) * ((17^1 : ℕ) * ((101^1 : ℕ) * ((601^1 : ℕ) * (490003^1 : ℕ))))) := by
    rw [show ((5^3 : ℕ) * ((17^1 : ℕ) * ((101^1 : ℕ) * ((601^1 : ℕ) * (490003^1 : ℕ))))) = 63205303218875 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL5 | hdR5
  · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL5
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR5 with hdL4 | hdR4
    · have heq : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hdL4
      subst q <;> (first | omega | norm_num at hd)
    · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
      · have heq : q = 101 := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hdL3
        subst q <;> (first | omega | norm_num at hd)
      · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
        · have heq : q = 601 := Nat.prime_eq_prime_of_dvd_pow hq prime_601 hdL2
          subst q <;> (first | omega | norm_num at hd)
        · have heq : q = 490003 := Nat.prime_eq_prime_of_dvd_pow hq prime_490003 hdR2
          subst q <;> (first | omega | norm_num at hd)

private theorem w_27 : W 27 = 973469712824056 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 53) (k := 26) (by omega)
  rw [show (53 : ℕ) - 26 = 27 by omega,
      show (26 : ℕ).factorial = 403291461126605635584000000 by norm_num [Nat.factorial],
      show (27 : ℕ).factorial = 10888869450418352160768000000 by norm_num [Nat.factorial],
      show (53 : ℕ).factorial = 4274883284060025564298013753389399649690343788366813724672000000000000 by norm_num [Nat.factorial],
      mul_assoc, show (403291461126605635584000000 : ℕ) * 10888869450418352160768000000 = 4391388070676076541690049852059972389568512000000000000 by norm_num] at h
  change Nat.choose 53 26 = 973469712824056
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (4391388070676076541690049852059972389568512000000000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_27 (q : ℕ) (hq : q.Prime) (hpq : 3 < q) :
    ¬ W 27 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (973469712824055 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_27]; norm_num : 1 ≤ W 27)).mp hc.symm
    simpa [w_27] using h
  have hd' : q ∣ ((3^2 : ℕ) * ((5^1 : ℕ) * ((23^1 : ℕ) * ((73^1 : ℕ) * ((27551^1 : ℕ) * (467651^1 : ℕ)))))) := by
    rw [show ((3^2 : ℕ) * ((5^1 : ℕ) * ((23^1 : ℕ) * ((73^1 : ℕ) * ((27551^1 : ℕ) * (467651^1 : ℕ)))))) = 973469712824055 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL6 | hdR6
  · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL6
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR6 with hdL5 | hdR5
    · have heq : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hdL5
      subst q <;> (first | omega | norm_num at hd)
    · rcases hq.dvd_mul.mp hdR5 with hdL4 | hdR4
      · have heq : q = 23 := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hdL4
        subst q <;> (first | omega | norm_num at hd)
      · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
        · have heq : q = 73 := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hdL3
          subst q <;> (first | omega | norm_num at hd)
        · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
          · have heq : q = 27551 := Nat.prime_eq_prime_of_dvd_pow hq prime_27551 hdL2
            subst q <;> (first | omega | norm_num at hd)
          · have heq : q = 467651 := Nat.prime_eq_prime_of_dvd_pow hq prime_467651 hdR2
            subst q <;> (first | omega | norm_num at hd)

private theorem w_29 : W 29 = 15033633249770520 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 57) (k := 28) (by omega)
  rw [show (57 : ℕ) - 28 = 29 by omega,
      show (28 : ℕ).factorial = 304888344611713860501504000000 by norm_num [Nat.factorial],
      show (29 : ℕ).factorial = 8841761993739701954543616000000 by norm_num [Nat.factorial],
      show (57 : ℕ).factorial = 40526919504877216755680601905432322134980384796226602145184481280000000000000 by norm_num [Nat.factorial],
      mul_assoc, show (304888344611713860501504000000 : ℕ) * 8841761993739701954543616000000 = 2695750177722064458800354282783759370729201598464000000000000 by norm_num] at h
  change Nat.choose 57 28 = 15033633249770520
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (2695750177722064458800354282783759370729201598464000000000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_29 (q : ℕ) (hq : q.Prime) (hpq : 29 < q) :
    ¬ W 29 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (15033633249770519 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_29]; norm_num : 1 ≤ W 29)).mp hc.symm
    simpa [w_29] using h
  have hd' : q ∣ ((29^3 : ℕ) * ((937^1 : ℕ) * (657855283^1 : ℕ))) := by
    rw [show ((29^3 : ℕ) * ((937^1 : ℕ) * (657855283^1 : ℕ))) = 15033633249770519 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL3 | hdR3
  · have heq : q = 29 := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hdL3
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
    · have heq : q = 937 := Nat.prime_eq_prime_of_dvd_pow hq prime_937 hdL2
      subst q <;> (first | omega | norm_num at hd)
    · have heq : q = 657855283 := Nat.prime_eq_prime_of_dvd_pow hq prime_657855283 hdR2
      subst q <;> (first | omega | norm_num at hd)

private theorem w_31 : W 31 = 232714176627630544 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 61) (k := 30) (by omega)
  rw [show (61 : ℕ) - 30 = 31 by omega,
      show (30 : ℕ).factorial = 265252859812191058636308480000000 by norm_num [Nat.factorial],
      show (31 : ℕ).factorial = 8222838654177922817725562880000000 by norm_num [Nat.factorial],
      show (61 : ℕ).factorial = 507580213877224798800856812176625227226004528988036003099405939480985600000000000000 by norm_num [Nat.factorial],
      mul_assoc, show (265252859812191058636308480000000 : ℕ) * 8222838654177922817725562880000000 = 2181131468794922353615366650200339706856997013317222400000000000000 by norm_num] at h
  change Nat.choose 61 30 = 232714176627630544
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < (2181131468794922353615366650200339706856997013317222400000000000000 : ℕ))
  rw [h] <;> norm_num


private theorem noSquare_31 (q : ℕ) (hq : q.Prime) (hpq : 31 < q) :
    ¬ W 31 ≡ 1 [MOD q^2] := by
  intro hc
  have hd : q^2 ∣ (232714176627630543 : ℕ) := by
    have h := (Nat.modEq_iff_dvd' (by rw [w_31]; norm_num : 1 ≤ W 31)).mp hc.symm
    simpa [w_31] using h
  have hd' : q ∣ ((3^1 : ℕ) * ((31^3 : ℕ) * ((450239^1 : ℕ) * (5783269^1 : ℕ)))) := by
    rw [show ((3^1 : ℕ) * ((31^3 : ℕ) * ((450239^1 : ℕ) * (5783269^1 : ℕ)))) = 232714176627630543 by norm_num]
    exact dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp hd' with hdL4 | hdR4
  · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hdL4
    subst q <;> (first | omega | norm_num at hd)
  · rcases hq.dvd_mul.mp hdR4 with hdL3 | hdR3
    · have heq : q = 31 := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hdL3
      subst q <;> (first | omega | norm_num at hd)
    · rcases hq.dvd_mul.mp hdR3 with hdL2 | hdR2
      · have heq : q = 450239 := Nat.prime_eq_prime_of_dvd_pow hq prime_450239 hdL2
        subst q <;> (first | omega | norm_num at hd)
      · have heq : q = 5783269 := Nat.prime_eq_prime_of_dvd_pow hq prime_5783269 hdR2
        subst q <;> (first | omega | norm_num at hd)

theorem excludedSmall {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p < q) (hsmall : p^(a+1) ≤ 31) :
    ¬ (W (p^a*q^(b+1)) ≡ 1 [MOD (p^(a+1))^2] ∧
       W (p^(a+1)*q^b) ≡ 1 [MOD (q^(b+1))^2]) := by
  intro h
  have hc := necessarySq hp hq hpo hqo h.2
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hpo
    have := hp.two_le
    omega
  have hp31 : p ≤ 31 := by
    have hh := Nat.pow_le_pow_right hp.pos (show 1 ≤ a+1 by omega)
    simpa using hh.trans hsmall
  have ha : a ≤ 2 := by
    by_contra! hh
    have h1 : 3^4 ≤ p^4 := Nat.pow_le_pow_left hp3 4
    have h2 : p^4 ≤ p^(a+1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  interval_cases p <;> interval_cases a <;> (try norm_num at hp) <;> (try norm_num at hsmall) <;> (try norm_num at hc) <;> (try norm_num at hpq) <;> first
    | exact noSquare_3 q hq hpq hc
    | exact noSquare_5 q hq hpq hc
    | exact noSquare_7 q hq hpq hc
    | exact noSquare_9 q hq hpq hc
    | exact noSquare_11 q hq hpq hc
    | exact noSquare_13 q hq hpq hc
    | exact noSquare_17 q hq hpq hc
    | exact noSquare_19 q hq hpq hc
    | exact noSquare_23 q hq hpq hc
    | exact noSquare_25 q hq hpq hc
    | exact noSquare_27 q hq hpq hc
    | exact noSquare_29 q hq hpq hc
    | exact noSquare_31 q hq hpq hc




/-- The remaining smaller prime occurs to exponent one, necessarily greater than 31. -/
def H1 : Prop :=
  ∀ p q b : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q → 31 < p →
    let W (n : ℕ) : ℕ := (2*n-1).choose (n-1)
    W p ≡ 1 [MOD q^2] → W (q^(b+1)) ≡ 1 [MOD p^2] →
      ¬ (W (p*q^b) ≡ 1 [MOD (q^(b+1))^2])

/-- The remaining smaller prime occurs to exponent at least two. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    0 < a → 31 < p^(a+1) →
    let W (n : ℕ) : ℕ := (2*n-1).choose (n-1)
    W (p^(a+1)) ≡ 1 [MOD q^2] →
    W (q^(b+1)) ≡ 1 [MOD p^2] →
    ¬ (W (p^a*q^(b+1)) ≡ 1 [MOD (p^(a+1))^2] ∧
       W (p^(a+1)*q^b) ≡ 1 [MOD (q^(b+1))^2])

theorem main : H1 → H2 → OMA.R_oeis_a267824_R1_H3_R1.H1 := by
  intro h1 h2
  have sorted_from_hypotheses {p q a b : ℕ}
      (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hpq : p < q) :
      ¬ (W (p^a*q^(b+1)) ≡ 1 [MOD (p^(a+1))^2] ∧
         W (p^(a+1)*q^b) ≡ 1 [MOD (q^(b+1))^2]) := by
    intro h
    by_cases hsmall : p^(a+1) ≤ 31
    · exact excludedSmall hp hq hpo hqo hpq hsmall h
    · have hc1 := necessarySq hp hq hpo hqo h.2
      have hc2 : W (q^(b+1)) ≡ 1 [MOD p^2] :=
        necessarySq (a := b) (b := a) hq hp hqo hpo (by simpa only [mul_comm] using h.1)
      by_cases ha : a = 0
      · subst a
        have hp31 : 31 < p := by simpa using Nat.lt_of_not_ge hsmall
        have hpure : W p ≡ 1 [MOD q^2] := by simpa using hc1
        have hlast : W (p*q^b) ≡ 1 [MOD (q^(b+1))^2] := by simpa using h.2
        exact h1 p q b hp hq hpo hqo hpq hp31 hpure hc2 hlast
      · exact h2 p q a b hp hq hpo hqo hpq (by omega) (by omega) hc1 hc2 h
  change ∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    ¬ (W (p^a*q^(b+1)) ≡ 1 [MOD (p^(a+1))^2] ∧
       W (p^(a+1)*q^b) ≡ 1 [MOD (q^(b+1))^2])
  intro p q a b hp hq hpo hqo hne h
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · exact sorted_from_hypotheses hp hq hpo hqo hpq h
  · exact sorted_from_hypotheses (a := b) (b := a) hq hp hqo hpo hqp
      (by simpa only [mul_comm] using And.intro h.2 h.1)

end OMA.R_oeis_a267824_R1_H3_R1_H1_R1
