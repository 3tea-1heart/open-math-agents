import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1

noncomputable def OMA_step (Q x : ℕ) (n p : ℕ) : ℕ :=
  if Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p
  then n / p * (1+p) else n

theorem OMA_sweep_aux (Q x e : ℕ) (hQ : 0 < Q) : ∀ m : ℕ, ∀ (T : Finset ℕ) (n : ℕ), 0 < n →
    (∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ p < m) →
    n * (∏ p ∈ T, (1+p)) = Q * 2^e * ∏ p ∈ T, p →
    (List.range m).foldr (fun p n => OMA_step Q x n p) n = Q * 2^e := by
  intro m
  have h2ne : (2:ℕ)^e ≠ 0 := by positivity
  have hQ2 : Q * 2^e ≠ 0 := by positivity
  induction m with
  | zero =>
    intro T n hn hT hbal
    rcases Finset.eq_empty_or_nonempty T with h | ⟨p, hp⟩
    · subst h
      simpa using hbal
    · have := (hT p hp).2.2.2
      omega
  | succ m ih =>
    intro T n hn hT hbal
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hRne : ∏ p ∈ T, (1+p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
    by_cases hmT : m ∈ T
    · obtain ⟨hmp, hm3, hmx, -⟩ := hT m hmT
      have h2e : (2^e).factorization m = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hmp Nat.prime_two).mp (hmp.dvd_of_dvd_pow h)
        omega)
      have hR : ¬ m ∣ ∏ p ∈ T, (1+p) := by
        intro hd
        obtain ⟨p, hp, hdp⟩ := (hmp.prime.dvd_finsetProd_iff _).mp hd
        obtain ⟨hpp, hp3, -, hpm⟩ := hT p hp
        obtain ⟨i, hi⟩ := hpp.odd_of_ne_two (by omega)
        obtain ⟨j, hj⟩ := hmp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdp
        rcases k with _ | _ | k
        · simp at hk
        · first | omega | (simp at hk; omega)
        · nlinarith
      have hdvdn : m ∣ n := by
        have : m ∣ n * ∏ p ∈ T, (1+p) := by
          rw [hbal]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) hmT) _
        exact (hmp.dvd_mul.mp this).resolve_right hR
      obtain ⟨n', rfl⟩ := hdvdn
      have hn' : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have e1 : (1+m) * ∏ p ∈ T.erase m, (1+p) = ∏ p ∈ T, (1+p) :=
        Finset.mul_prod_erase T (fun p => 1+p) hmT
      have e2 : m * ∏ p ∈ T.erase m, p = ∏ p ∈ T, p :=
        Finset.mul_prod_erase T (fun p => p) hmT
      have hbal2 : n' * ∏ p ∈ T, (1+p) = Q*2^e * ∏ p ∈ T.erase m, p := by
        apply Nat.eq_of_mul_eq_mul_left hmp.pos
        rw [← e2] at hbal
        calc m * (n' * ∏ p ∈ T, (1+p)) = m*n' * ∏ p ∈ T, (1+p) := by ring
          _ = Q*2^e*(m*∏ p ∈ T.erase m, p) := hbal
          _ = m*(Q*2^e*∏ p ∈ T.erase m, p) := by ring
      have hbal' : n' * (1+m) * ∏ p ∈ T.erase m, (1+p) = Q*2^e*∏ p ∈ T.erase m, p := by
        rw [mul_assoc, e1]; exact hbal2
      have hP'ne : ∏ p ∈ T.erase m, p ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun p hp => (hT p (Finset.mem_of_mem_erase hp)).1.ne_zero)
      have hv := congrArg (fun t => t.factorization m) hbal2
      simp only [Nat.factorization_mul hn'.ne' hRne, Nat.factorization_mul hQ2 hP'ne,
        Nat.factorization_mul hQ.ne' h2ne, Finsupp.add_apply, h2e,
        Nat.factorization_eq_zero_of_not_dvd hR] at hv
      have hvn : (m*n').factorization m = n'.factorization m + 1 := by
        rw [Nat.factorization_mul hmp.ne_zero hn'.ne', Finsupp.add_apply, hmp.factorization_self]
        ring
      have hstepeq : OMA_step Q x (m*n') m = n' * (1+m) := by
        unfold OMA_step
        rw [if_pos (show Nat.Prime m ∧ 3 ≤ m ∧ ¬ m ∣ x ∧
            Q.factorization m < (m*n').factorization m from ⟨hmp, hm3, hmx, by omega⟩),
          Nat.mul_div_cancel_left n' hmp.pos]
      rw [hstepeq]
      apply ih (T.erase m) (n'*(1+m)) (by positivity) ?_ hbal'
      intro p hp
      obtain ⟨hpm, hpT⟩ := Finset.mem_erase.mp hp
      obtain ⟨a, b, c, d⟩ := hT p hpT
      exact ⟨a, b, c, by omega⟩
    · have hT' : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ p < m := by
        intro p hp
        obtain ⟨a, b, c, d⟩ := hT p hp
        refine ⟨a, b, c, ?_⟩
        have : p ≠ m := fun h => hmT (h ▸ hp)
        omega
      have hstep : ¬ (Nat.Prime m ∧ 3 ≤ m ∧ ¬ m ∣ x ∧ Q.factorization m < n.factorization m) := by
        rintro ⟨hmp, hm3, -, hlt⟩
        have h2e : (2^e).factorization m = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hmp Nat.prime_two).mp (hmp.dvd_of_dvd_pow h)
          omega)
        have hPnd : ¬ m ∣ ∏ p ∈ T, p := by
          intro hd
          obtain ⟨p, hp, hdp⟩ := (hmp.prime.dvd_finsetProd_iff _).mp hd
          have h1 := (Nat.prime_dvd_prime_iff_eq hmp (hT' p hp).1).mp hdp
          have h2 := (hT' p hp).2.2.2
          omega
        have hPne : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr
          (fun p hp => (hT p hp).1.ne_zero)
        have hv := congrArg (fun t => t.factorization m) hbal
        simp only [Nat.factorization_mul hn.ne' hRne, Nat.factorization_mul hQ2 hPne,
          Nat.factorization_mul hQ.ne' h2ne, Finsupp.add_apply, h2e,
          Nat.factorization_eq_zero_of_not_dvd hPnd] at hv
        omega
      have hstepeq : OMA_step Q x n m = n := by
        unfold OMA_step
        rw [if_neg hstep]
      rw [hstepeq]
      exact ih T n hn hT' hbal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1_H1_R1.H1
  intro A Q x e _ hA hQ T hT hbal
  have hsub := OMA.R_Erdos1052_erdos_1052_R2.support_bound (v := Q*2^e) hA
    (fun q hq => ⟨(hT q hq).1, by have := (hT q hq).2.1; omega⟩) hbal
  rw [List.foldl_reverse]
  exact OMA_sweep_aux Q x e hQ (A+1) T A hA (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1,
    (hT p hp).2.2, by have := (Finset.mem_Icc.mp (hsub hp)).2; omega⟩) hbal
