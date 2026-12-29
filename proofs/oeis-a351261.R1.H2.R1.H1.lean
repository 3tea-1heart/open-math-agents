import OMAReductions.R_oeis_a351261_R1_H2_R1

open OMA.S_oeis_a351261

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def isSqFreeB (n : ℕ) : Bool :=
  0 < n && (List.range (n + 1)).all fun d => d < 2 || n % (d * d) != 0

private lemma isSqFreeB_of_squarefree {n : ℕ} (hn : Squarefree n) : isSqFreeB n = true := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  simp only [isSqFreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨hpos, fun d _ => ?_⟩
  by_cases hd : d < 2
  · exact Or.inl hd
  · right
    intro hmod
    have hdvd : d * d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hu : IsUnit d := hn d hdvd
    rw [Nat.isUnit_iff] at hu
    omega

private def adSqFree (M : ℕ) : ℕ :=
  ((Finset.range (M + 1)).filter fun p => isPrimeB p = true ∧ M % p = 0).sum fun p => M / p

private lemma adSqFree_eq_ad {M : ℕ} (hsq : Squarefree M) : adSqFree M = ad M := by
  have hM0 : M ≠ 0 := hsq.ne_zero
  unfold adSqFree ad
  have hset : (Finset.range (M + 1)).filter (fun p => isPrimeB p = true ∧ M % p = 0) = M.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, isPrimeB_iff, Nat.mem_primeFactors,
      ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨_, hp, hd⟩; exact ⟨hp, hd, hM0⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hd), hp, hd⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hge1 : 1 ≤ M.factorization p := (hpr.dvd_iff_one_le_factorization hM0).mp hd
  have hlt2 : M.factorization p < 2 := by
    by_contra hge2
    have hp2 : p ^ 2 ∣ M := (hpr.pow_dvd_iff_le_factorization hM0).mpr (by omega)
    rw [sq] at hp2
    exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
  have heq : M.factorization p = 1 := by omega
  rw [heq, one_mul]

private def tbl : List (ℕ × ℕ) :=
  [(2, 3), (6, 5), (10, 3), (14, 3), (22, 3), (26, 3), (30, 13), (34, 7), (38, 3), (42, 17),
   (46, 19), (58, 3), (62, 5), (66, 13), (70, 11), (74, 3), (78, 5), (82, 3), (86, 5), (94, 3),
   (102, 5), (106, 3), (110, 7), (114, 5), (118, 13), (122, 3), (130, 3), (134, 5), (138, 5),
   (142, 7), (146, 5), (154, 5), (158, 3), (166, 3), (170, 3), (174, 5), (178, 13), (182, 19),
   (186, 5), (190, 3), (194, 3), (202, 37), (206, 3), (210, 11), (214, 3), (218, 5), (222, 7),
   (226, 3), (230, 3), (238, 3), (246, 5), (254, 3), (258, 11), (262, 3), (266, 3), (274, 3),
   (278, 3), (282, 5), (286, 3), (290, 3), (298, 3)]

private def checkAll : Bool :=
  (List.range 301).all fun M =>
    if M % 2 == 0 && isSqFreeB M then
      tbl.any fun mq =>
        mq.1 == M && isPrimeB mq.2 && M % mq.2 != 0 && isPrimeB (adSqFree M * mq.2 + M)
    else true

private lemma checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a351261_R1_H2_R1.H1 := by
  intro M hle hsq h2
  have hsf : isSqFreeB M = true := isSqFreeB_of_squarefree hsq
  have h2m : M % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
  have h := List.all_eq_true.mp checkAll_ok M (List.mem_range.mpr (by omega))
  simp only [h2m, hsf, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.any_eq_true] at h
  rcases h with ⟨⟨m, q⟩, _, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, isPrimeB_iff] at hcond
  rcases hcond with ⟨⟨⟨_, hq⟩, hnd⟩, hp⟩
  refine ⟨q, hq, ?_, ?_⟩
  · intro hd; exact hnd (Nat.mod_eq_zero_of_dvd hd)
  · rwa [← adSqFree_eq_ad hsq]
