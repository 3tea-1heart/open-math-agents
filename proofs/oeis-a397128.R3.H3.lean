import OMAReductions.R_oeis_a397128_R3
import Mathlib

-- Step oeis-a397128.R3.H3: Existence of a lex least valid sequence by iterated minimal choice over valid extensions; greedy bound by extending the given initial segment with z and fresh large primes p^2 q, pq blocks
-- Credit: @jacobtop-tcg

namespace OMA.JgA397128

open OMA.S_oeis_a397128

theorem ext_valid (a : ℕ → ℕ) (K z : ℕ)
    (hinj : ∀ i j, i < K → j < K → a i = a j → i = j)
    (hS : ∀ i, i < K → S (a i))
    (hrun : ∀ p : ℕ, p.Prime → ∀ n, n + 1 < K → p ∣ a n → (n = 0 ∨ ¬ p ∣ a (n-1)) →
      p ∣ a (n+1) ∧ (n + 2 < K → ¬ p ∣ a (n+2)))
    (hz : S z) (hne : ∀ j, j < K → a j ≠ z)
    (hloc : ∀ p : ℕ, p.Prime → 0 < K → p ∣ a (K-1) → (p ∣ z ↔ K = 1 ∨ ¬ p ∣ a (K-2))) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ j, j < K → b j = a j) ∧ b K = z := by
  let s := {p ∈ z.primeFactors | ¬(0 < K ∧ p ∣ a (K-1))}
  have hs : ∀ q ∈ s, q.Prime := fun q h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 h).1
  have hs0 : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q h => (hs q h).pos
  have hD0 : ∀ p : ℕ, p.Prime → (p ∣ ∏ q ∈ s, q ↔ p ∣ z ∧ ¬(0 < K ∧ p ∣ a (K-1))) := fun p hp => by
    have h := Finset.ext_iff.1 (Nat.primeFactors_prod hs) p
    rw [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primeFactors] at h
    simpa [hp, hs0.ne', hz.1.ne'] using h
  let M := z + ∑ i ∈ Finset.range K, a i
  have haM : ∀ i < K, a i ≤ M := fun i hi =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans (Nat.le_add_left _ _)
  let Q := fun k => Nat.nth Nat.Prime (M+k)
  have hQp : ∀ k, (Q k).Prime := fun k => Nat.prime_nth_prime _
  have hQ : ∀ k j, Q k ∣ Q j ↔ k = j := fun k j => (Nat.prime_dvd_prime_iff_eq (hQp k) (hQp j)).trans
    ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective.comp (add_right_injective M)).eq_iff
  have hsm : ∀ p x : ℕ, p.Prime → p ∣ x → 0 < x → x ≤ M → ∀ k, ¬ p ∣ Q k := fun p x hp h h0 hx k hk => by
    have := (Nat.prime_dvd_prime_iff_eq hp (hQp k)).1 hk
    have := Nat.le_of_dvd h0 h
    have : M+k+2 ≤ Q k := Nat.add_two_le_nth_prime _
    omega
  let D : ℕ → ℕ := fun
    | 0 => ∏ q ∈ s, q
    | m+1 => Q (2*m) * Q (2*m+1)
  let c : ℕ → ℕ := fun
    | 0 => z
    | m+1 => D m * Q (2*m) * Q (2*m) * Q (2*m+1)
  have hz' : ∀ k, ¬ Q k ∣ z := fun k h => hsm _ z (hQp k) h hz.1 (Nat.le_add_right _ _) k dvd_rfl
  have hD : ∀ k m, Q k ∣ D m ↔ m = k/2+1 := by
    rintro k (_ | m)
    · exact iff_of_false (fun h => hz' k ((hD0 _ (hQp k)).1 h).1) (by omega)
    · simp only [D, (hQp k).dvd_mul, hQ]
      omega
  have key : ∀ k n, Q k ∣ c n ↔ n = k/2+1 ∨ n = k/2+2 := by
    rintro k (_ | m)
    · exact iff_of_false (hz' k) (by omega)
    · simp only [c, (hQp k).dvd_mul, hQ, hD]
      omega
  have prm : ∀ p : ℕ, p.Prime → (∀ k, ¬ p ∣ Q k) → ∀ m, p ∣ c (m+1) → m = 0 ∧ p ∣ D 0 := by
    intro p hp h m
    cases m <;> simp [c, D, hp.dvd_mul, h]
  have hcS : ∀ m, S (c m) := by
    rintro (_ | m)
    · exact hz
    have hpos : ∀ j, 0 < D j := by
      rintro (_ | j)
      exacts [hs0, mul_pos (hQp _).pos (hQp _).pos]
    refine ⟨mul_pos (mul_pos (mul_pos (hpos m) (hQp _).pos) (hQp _).pos) (hQp _).pos,
      fun h => (hQp (2*m)).not_isUnit (h _ ((mul_dvd_mul (dvd_mul_left _ _) dvd_rfl).mul_right _)),
      fun h => ?_⟩
    have h2 := h _ (hQp (2*m+1)) ((key (2*m+1) (m+1)).2 (by omega))
    rw [sq] at h2
    have h3 : Q (2*m+1) ∣ D m * Q (2*m) * Q (2*m) := Nat.dvd_of_mul_dvd_mul_right (hQp _).pos h2
    simp only [(hQp _).dvd_mul, hQ, hD] at h3
    omega
  have hmix : ∀ i m, i < K → a i ≠ c m := by
    rintro i (_ | m) hi e
    · exact hne i hi e
    · exact hsm _ (a i) (hQp (2*m)) (e ▸ (key (2*m) (m+1)).2 (by omega)) (hS i hi).1 (haM i hi) _ dvd_rfl
  have hcinj : Function.Injective c := by
    have h : ∀ m n, c (m+1) = c n → n = m+1 ∨ n = m+2 := fun m n e => by
      have := (key (2*m) (m+1)).2 (by omega)
      rw [e, key] at this
      omega
    rintro (_ | m) (_ | n) e
    · rfl
    · have := h n 0 e.symm; omega
    · have := h m 0 e; omega
    · have := h m (n+1) e; have := h n (m+1) e.symm; omega
  let b := fun n => if n < K then a n else c (n-K)
  have hb1 : ∀ n < K, b n = a n := fun n h => if_pos h
  have hb2 : ∀ m, b (K+m) = c m := fun m => by simp [b]
  refine ⟨b, ⟨fun i j h => ?_, fun n => ?_, fun p hp n hd hst => ?_⟩, hb1, hb2 0⟩
  · by_cases hi : i < K <;> by_cases hj : j < K <;> simp only [b, hi, hj, if_true, if_false] at h
    · exact hinj i j hi hj h
    · exact (hmix i _ hi h).elim
    · exact (hmix j _ hj h.symm).elim
    · have := hcinj h; omega
  · dsimp only [b]
    split_ifs with h
    exacts [hS n h, hcS _]
  · rcases lt_trichotomy (n+1) K with h1 | h1 | h1
    · rw [hb1 n (by omega)] at hd
      obtain ⟨h2, h3⟩ := hrun p hp n h1 hd (hst.imp_right fun h => by rwa [hb1 _ (by omega)] at h)
      refine ⟨by rwa [hb1 _ h1], ?_⟩
      by_cases h : n+2 < K
      · rw [hb1 _ h]; exact h3 h
      · rw [show n+2 = K+0 by omega, hb2]
        exact fun h => ((hloc p hp (by omega) (by rwa [show K-1 = n+1 by omega])).1 h).elim
          (by omega) (fun h => h (by rwa [show K-2 = n by omega]))
    · rw [hb1 n (by omega)] at hd
      have hpa : p ∣ a (K-1) := by rwa [show K-1 = n by omega]
      have hpz : p ∣ z := (hloc p hp (by omega) hpa).2 (hst.imp (by omega) fun h => by
        rwa [show K-2 = n-1 by omega, ← hb1 (n-1) (by omega)])
      rw [show n+1 = K+0 by omega, show n+2 = K+1 by omega, hb2, hb2]
      exact ⟨hpz, fun h => ((hD0 p hp).1 (prm p hp (hsm p _ hp hpa (hS _ (by omega)).1
        (haM _ (by omega))) 0 h).2).2 ⟨by omega, hpa⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = K+m := ⟨n-K, by omega⟩
      simp only [add_assoc, hb2] at hd ⊢
      cases m with
      | zero =>
        have hpD := (hD0 p hp).2 ⟨hd, fun ⟨_, h⟩ => hst.resolve_left (by omega)
          (show p ∣ b (K-1) by rwa [hb1 _ (by omega)])⟩
        exact ⟨((hpD.mul_right _).mul_right _).mul_right _,
          fun h => absurd (prm p hp (hsm p z hp hd hz.1 (Nat.le_add_right _ _)) 1 h).1 one_ne_zero⟩
      | succ j =>
        have hprev : ¬ p ∣ b (K+j) := hst.resolve_left (by omega)
        rw [hb2] at hprev
        by_cases h : ∃ k, p ∣ Q k
        · obtain ⟨k, hk⟩ := h
          obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hQp k)).1 hk
          simp only [key] at hd hprev ⊢
          omega
        · obtain ⟨rfl, h0⟩ := prm p hp (not_exists.1 h) j hd
          exact absurd ((hD0 p hp).1 h0).1 hprev

theorem exLex : ∃ a : ℕ → ℕ, IsLexLeast a := by
  have key : ∀ n (x : {b // Valid b}), ∃ y : {b // Valid b}, (∀ j < n, y.1 j = x.1 j) ∧
      ∀ e, Valid e → (∀ j < n, e j = x.1 j) → y.1 n ≤ e n := fun n x => by
    obtain ⟨d, h1, h2, h3⟩ := Nat.sInf_mem (s := {z | ∃ d, Valid d ∧ (∀ j < n, d j = x.1 j) ∧ d n = z})
      ⟨_, x.1, x.2, fun _ _ => rfl, rfl⟩
    exact ⟨⟨d, h1⟩, h2, fun e h4 h5 => h3.trans_le (Nat.sInf_le ⟨e, h4, h5, rfl⟩)⟩
  choose f hf1 hf2 using key
  obtain ⟨v, hv⟩ : ∃ b, Valid b :=
    (ext_valid (fun _ => 0) 0 12 nofun nofun nofun
      ⟨by norm_num, fun h => Nat.prime_two.not_isUnit (h 2 ⟨3, rfl⟩),
        fun h => absurd (h 3 Nat.prime_three ⟨4, rfl⟩) (by decide)⟩ nofun nofun).imp fun _ => And.left
  let B : ℕ → {b // Valid b} := fun n => Nat.rec ⟨v, hv⟩ f n
  have hB : ∀ j m, j+1 ≤ m → (B m).1 j = (B (j+1)).1 j := fun j m h => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hf1 m _ j h).trans ih
  refine ⟨fun n => (B (n+1)).1 n, ⟨fun i j h => ?_, fun n => (B (n+1)).2.2.1 n, fun p hp n hd hst => ?_⟩,
    fun b hb => or_iff_not_imp_left.2 fun h => ?_⟩
  · exact (B (i+j+1)).2.1 ((hB i (i+j+1) (by omega)).trans (h.trans (hB j (i+j+1) (by omega)).symm))
  · have h := (B (n+3)).2.2.2 p hp n
    simp (disch := omega) only [fun j => hB j (n+3)] at h
    exact h hd hst
  · have hne := Function.ne_iff.1 (Ne.symm h)
    exact ⟨Nat.find hne, fun j hj => not_not.1 (Nat.find_min hne hj), lt_of_le_of_ne
      (hf2 _ _ b hb fun j hj => ((hB j _ hj).trans (not_not.1 (Nat.find_min hne hj))).symm)
      (Nat.find_spec hne)⟩

end OMA.JgA397128

theorem OMA.solution : OMA.R_oeis_a397128_R3.H3 := by
  refine ⟨OMA.JgA397128.exLex, fun a ha K z hz hne hloc => ?_⟩
  obtain ⟨b, hb, hb1, hb2⟩ := OMA.JgA397128.ext_valid a K z (fun i j _ _ h => ha.1.1 h)
    (fun i _ => ha.1.2.1 i) (fun p hp n _ hd hst => (ha.1.2.2 p hp n hd hst).imp_right fun h _ => h)
    hz hne hloc
  rcases ha.2 b hb with h | ⟨i, h1, h2⟩
  · rw [← hb2, h]
  · rcases (not_lt.1 fun h => h2.ne (hb1 i h).symm).eq_or_lt with rfl | h
    exacts [hb2 ▸ h2.le, hb2 ▸ (h1 K h).le]
