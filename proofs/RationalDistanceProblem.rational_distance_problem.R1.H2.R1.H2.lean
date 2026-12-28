import OMAReductions.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1

-- Step RationalDistanceProblem.rational_distance_problem.R1.H2.R1.H2
-- Credit: @vika527

section Proof

open Finset

/-- Decompose a non-square integer into a square factor times a product of distinct generators
from `{-1, 2}` and odd primes. -/
private lemma sqfree_decomp {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ (s : ℕ) (neg two : Bool) (P : Finset ℕ),
      0 < s ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (neg = true ∨ two = true ∨ P.Nonempty) ∧
      a = (s : ℤ) ^ 2 * (if neg then (-1 : ℤ) else 1) *
        (if two then (2 : ℤ) else 1) * (∏ p ∈ P, (p : ℤ)) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by simp⟩)
  have habs_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  obtain ⟨m, s, hms, hsq_m⟩ := Nat.sq_mul_squarefree a.natAbs
  have hs_pos : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hms
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp only [mul_zero] at hms
    omega
  have hprod_m : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq_m
  let two : Bool := decide (2 ∈ m.primeFactors)
  let P : Finset ℕ := m.primeFactors.erase 2
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have ⟨hne, hmem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  have hm_eq : m = (if two then 2 else 1) * ∏ p ∈ P, p := by
    by_cases h2 : 2 ∈ m.primeFactors
    · simp only [two, decide_eq_true h2, ite_true, P]
      rw [mul_prod_erase m.primeFactors (fun x => x) h2, hprod_m]
    · simp only [two, decide_eq_false h2, Bool.false_eq_true, ite_false, one_mul, P]
      rw [erase_eq_of_notMem h2, hprod_m]
  have hsign : a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) := Int.natAbs_eq a
  rcases hsign with hpos | hneg
  · refine ⟨s, false, two, P, hs_pos, hP_prime, ?_, ?_⟩
    · by_contra hnone
      push Not at hnone
      have ⟨_, htwo, hPe⟩ := hnone
      have htwo_f : two = false := Bool.eq_false_iff.mpr htwo
      have hm1 : m = 1 := by
        simp [hm_eq, htwo_f, hPe]
      apply ha
      refine ⟨(s : ℤ), ?_⟩
      rw [hpos, ← hms, hm1, mul_one]
      push_cast; ring
    · simp only [Bool.false_eq_true, ite_false, mul_one]
      rw [hpos, ← hms, hm_eq]
      push_cast
      ring
  · refine ⟨s, true, two, P, hs_pos, hP_prime, Or.inl rfl, ?_⟩
    simp only [ite_true]
    rw [hneg, ← hms, hm_eq]
    push_cast
    ring

/-- Given two nonempty finite sets of generators, choose a subset of size ≤ 2 hitting each an odd
number of times. -/
private lemma exists_odd_hitting {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ X : Finset ι,
      (∀ x ∈ X, x ∈ A ∨ x ∈ B) ∧
      (∏ x ∈ A, (if x ∈ X then (-1 : ℤ) else 1)) = -1 ∧
      (∏ x ∈ B, (if x ∈ X then (-1 : ℤ) else 1)) = -1 := by
  by_cases hinter : (A ∩ B).Nonempty
  · obtain ⟨x, hx⟩ := hinter
    have ⟨hxA, hxB⟩ := mem_inter.mp hx
    refine ⟨{x}, fun y hy => Or.inl ((mem_singleton.mp hy) ▸ hxA), ?_, ?_⟩
    · simp only [mem_singleton]
      rw [prod_ite_eq' A x (fun _ => (-1 : ℤ))]
      simp [hxA]
    · simp only [mem_singleton]
      rw [prod_ite_eq' B x (fun _ => (-1 : ℤ))]
      simp [hxB]
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    obtain ⟨x, hxA⟩ := hA
    obtain ⟨y, hyB⟩ := hB
    have hxB : x ∉ B := fun h => by
      have : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, h⟩
      rw [hinter] at this; exact notMem_empty x this
    have hyA : y ∉ A := fun h => by
      have : y ∈ A ∩ B := mem_inter.mpr ⟨h, hyB⟩
      rw [hinter] at this; exact notMem_empty y this
    refine ⟨{x, y}, fun z hz => ?_, ?_, ?_⟩
    · rcases mem_insert.mp hz with rfl | hz'
      · exact Or.inl hxA
      · exact Or.inr ((mem_singleton.mp hz') ▸ hyB)
    · have heq : ∀ z ∈ A, (if z ∈ ({x, y} : Finset ι) then (-1 : ℤ) else 1) =
          if z = x then -1 else 1 := by
        intro z hz
        have hzy : z ≠ y := fun h => hyA (h ▸ hz)
        simp [hzy]
      rw [prod_congr rfl heq, prod_ite_eq' A x (fun _ => (-1 : ℤ))]
      simp [hxA]
    · have heq : ∀ z ∈ B, (if z ∈ ({x, y} : Finset ι) then (-1 : ℤ) else 1) =
          if z = y then -1 else 1 := by
        intro z hz
        have hzx : z ≠ x := fun h => hxB (h ▸ hz)
        simp [hzx]
      rw [prod_congr rfl heq, prod_ite_eq' B y (fun _ => (-1 : ℤ))]
      simp [hyB]

/-- For an odd prime `p` and `t ∈ {1, -1}`, there exists `c : ℕ` coprime to `p` with
`legendreSym p c = t`. -/
private lemma exists_nat_legendreSym_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (t : ℤ) (ht : t = 1 ∨ t = -1) :
    ∃ c : ℕ, c.Coprime p ∧ legendreSym p (c : ℤ) = t := by
  rcases ht with rfl | rfl
  · refine ⟨1, Nat.coprime_one_left p, ?_⟩
    simp [legendreSym.at_one]
  · have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hrc
    have hu0 : u ≠ 0 := fun h => hu (h ▸ ⟨0, by simp⟩)
    refine ⟨u.val, ?_, ?_⟩
    · apply (hp.out.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      apply hu0
      have : (u.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff u.val p).mpr hd
      simpa [ZMod.natCast_zmod_val] using this
    · rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu

/-- By CRT over a finite set of distinct odd primes plus 8, construct a coprime residue `r` mod
`8 * ∏ p ∈ S, p` realizing prescribed values modulo 8 and modulo each `p ∈ S`. -/
private lemma crt_family (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (r8 : ℕ) (hr8 : r8.Coprime 8) (c : ℕ → ℕ) (hc : ∀ p ∈ S, (c p).Coprime p) :
    ∃ r : ℕ, r.Coprime (8 * ∏ p ∈ S, p) ∧ r ≡ r8 [MOD 8] ∧ ∀ p ∈ S, r ≡ c p [MOD p] := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨r8, by simpa using hr8, Nat.ModEq.refl r8, by simp⟩
  | @insert p S hpS ih =>
    have ⟨hp_pr, hp2⟩ := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => hS q (mem_insert_of_mem hq)
    have hc' : ∀ q ∈ S, (c q).Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    obtain ⟨r₀, hcop₀, hmod8, hmodS⟩ := ih hS' hc'
    have hcop_p_M : p.Coprime (8 * ∏ q ∈ S, q) := by
      apply Nat.Coprime.mul_right
      · exact hp_pr.coprime_iff_not_dvd.mpr (by
          intro hdvd
          have h2 : p ∣ 2 ^ 3 := by simpa using hdvd
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
            (hp_pr.dvd_of_dvd_pow h2)))
      · apply Nat.Coprime.prod_right
        intro q hq
        have hq_pr := (hS' q hq).1
        exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun h => hpS (h ▸ hq))
    let M := 8 * ∏ q ∈ S, q
    let cr := Nat.chineseRemainder hcop_p_M.symm r₀ (c p)
    have hmodM : cr.1 ≡ r₀ [MOD M] := cr.2.1
    have hmodp : cr.1 ≡ c p [MOD p] := cr.2.2
    have hcop_mod : ∀ {x y m : ℕ}, x ≡ y [MOD m] → y.Coprime m → x.Coprime m := by
      intro x y m hxy hy
      unfold Nat.Coprime at hy ⊢
      rw [Nat.gcd_comm, Nat.gcd_rec m x, hxy, ← Nat.gcd_rec m y, Nat.gcd_comm, hy]
    have hcop_new : cr.1.Coprime (M * p) :=
      Nat.Coprime.mul_right (hcop_mod hmodM hcop₀) (hcop_mod hmodp (hc p (mem_insert_self p S)))
    have hMeq : 8 * ∏ q ∈ insert p S, q = M * p := by
      rw [prod_insert hpS]
      dsimp only [M]
      ring
    refine ⟨cr.1, hMeq ▸ hcop_new, ?_, ?_⟩
    · have h8dvd : 8 ∣ M := dvd_mul_right 8 _
      exact (hmodM.of_dvd h8dvd).trans hmod8
    · intro q hq
      rcases mem_insert.mp hq with rfl | hqS
      · exact hmodp
      · have hqdvd : q ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hqS) 8
        exact (hmodM.of_dvd hqdvd).trans (hmodS q hqS)

end Proof

theorem OMA.solution :
    OMA.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1.H2 := by
  classical
  open Finset in
  intro a b ha hb
  obtain ⟨sa, na, ta, Pa, _, hPa, hneA, hda⟩ := sqfree_decomp ha
  obtain ⟨sb, nb, tb, Pb, _, hPb, hneB, hdb⟩ := sqfree_decomp hb
  let S : Finset ℕ := Pa ∪ Pb
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact hPa p h
    · exact hPb p h
  let A : Finset ℕ := (if na then {0} else ∅) ∪ (if ta then {1} else ∅) ∪ Pa.image (· + 2)
  let B : Finset ℕ := (if nb then {0} else ∅) ∪ (if tb then {1} else ∅) ∪ Pb.image (· + 2)
  have hAne : A.Nonempty := by
    rcases hneA with h | h | ⟨p, hp⟩
    · exact ⟨0, by simp [A, h]⟩
    · exact ⟨1, by simp [A, h]⟩
    · exact ⟨p + 2, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)⟩
  have hBne : B.Nonempty := by
    rcases hneB with h | h | ⟨p, hp⟩
    · exact ⟨0, by simp [B, h]⟩
    · exact ⟨1, by simp [B, h]⟩
    · exact ⟨p + 2, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)⟩
  obtain ⟨X, _, hprodA, hprodB⟩ := exists_odd_hitting A B hAne hBne
  let ε₁ : ℤ := if 0 ∈ X then -1 else 1
  let ε₂ : ℤ := if 1 ∈ X then -1 else 1
  let σ : ℕ → ℤ := fun p => if p + 2 ∈ X then -1 else 1
  let r8 : ℕ := if 0 ∈ X then (if 1 ∈ X then 3 else 7) else (if 1 ∈ X then 5 else 1)
  have hr8_cop : r8.Coprime 8 := by
    dsimp only [r8]
    split_ifs <;> decide
  have hchoose : ∀ p : ℕ, ∃ cp : ℕ,
      p ∈ S → cp.Coprime p ∧
        ∀ [Fact p.Prime], legendreSym p (cp : ℤ) = (if 0 ∈ X ∧ p % 4 = 3 then -σ p else σ p) := by
    intro p
    by_cases hp : p ∈ S
    · have ⟨hp_pr, hp2⟩ := hS p hp
      let : Fact p.Prime := ⟨hp_pr⟩
      have hval : (if 0 ∈ X ∧ p % 4 = 3 then -σ p else σ p) = 1 ∨
          (if 0 ∈ X ∧ p % 4 = 3 then -σ p else σ p) = -1 := by
        dsimp only [σ]
        split_ifs <;> simp
      obtain ⟨cp, hcp1, hcp2⟩ := exists_nat_legendreSym_eq p hp2 _ hval
      exact ⟨cp, fun _ => ⟨hcp1, fun {inst} => by cases Subsingleton.elim inst ⟨hp_pr⟩; exact hcp2⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose c hc using hchoose
  obtain ⟨r, hr_cop, hr8_mod, hrS_mod⟩ := crt_family S hS r8 hr8_cop c (fun p hp => (hc p hp).1)
  let M := 8 * ∏ p ∈ S, p
  have hM_ne : M ≠ 0 := by
    apply mul_ne_zero (by decide)
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).1.ne_zero
  let N := max 2 (max a.natAbs b.natAbs)
  obtain ⟨l, hl_gt, hl_pr, hl_mod⟩ := Nat.forall_exists_prime_gt_and_modEq N hM_ne hr_cop
  have : Fact l.Prime := ⟨hl_pr⟩
  have hl2 : l ≠ 2 := by omega
  have hl_mod8 : l % 8 = r8 := by
    have h8dvd : 8 ∣ M := dvd_mul_right 8 _
    have hm : l ≡ r8 [MOD 8] := (hl_mod.of_dvd h8dvd).trans hr8_mod
    have hr8_lt : r8 < 8 := by dsimp only [r8]; split_ifs <;> omega
    exact hm.trans (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt]) |> fun h => by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] using h
  have hl_neg1 : legendreSym l (-1) = ε₁ := by
    rw [legendreSym.at_neg_one hl2]
    have h4 : (l : ZMod 4) = (r8 : ZMod 4) := (ZMod.natCast_eq_natCast_iff l r8 4).mpr (by
      change l % 4 = r8 % 4; omega)
    rw [h4]
    dsimp only [ε₁, r8]
    split_ifs <;> decide
  have hl_two : legendreSym l 2 = ε₂ := by
    rw [legendreSym.at_two hl2]
    have h8 : (l : ZMod 8) = (r8 : ZMod 8) := (ZMod.natCast_eq_natCast_iff l r8 8).mpr (by
      change l % 8 = r8 % 8; omega)
    rw [h8]
    dsimp only [ε₂, r8]
    split_ifs <;> decide
  have hl_prime : ∀ p ∈ S, legendreSym l (p : ℤ) = σ p := by
    intro p hp
    have ⟨hp_pr, hp2⟩ := hS p hp
    have : Fact p.Prime := ⟨hp_pr⟩
    have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by simp⟩)
    have hb0 : b ≠ 0 := fun h => hb (h ▸ ⟨0, by simp⟩)
    have hpl : p ≠ l := by
      intro heq
      have hdiv_prod : ∀ (s : ℕ) (neg two : Bool) (P : Finset ℕ) (x : ℤ),
          p ∈ P →
          x = (s : ℤ) ^ 2 * (if neg then -1 else 1) * (if two then 2 else 1) * (∏ q ∈ P, (q : ℤ)) →
          p ∣ x.natAbs := by
        intro s neg two P x hpP hx
        apply Int.natCast_dvd.mp
        rw [hx]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hpP) _
      have hle : p ≤ max a.natAbs b.natAbs := by
        rcases mem_union.mp hp with hpa | hpb
        · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0)
            (hdiv_prod sa na ta Pa a hpa hda)).trans (le_max_left _ _)
        · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hb0)
            (hdiv_prod sb nb tb Pb b hpb hdb)).trans (le_max_right _ _)
      omega
    have hpdvd : p ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) 8
    have hl_modp : l ≡ c p [MOD p] := (hl_mod.of_dvd hpdvd).trans (hrS_mod p hp)
    have hleg_lp : legendreSym p (l : ℤ) = legendreSym p (c p : ℤ) := by
      unfold legendreSym quadraticChar
      have hcast : ((l : ℤ) : ZMod p) = ((c p : ℤ) : ZMod p) := by
        exact_mod_cast (ZMod.natCast_eq_natCast_iff l (c p) p).mpr hl_modp
      rw [hcast]
    have hcp_eq := (hc p hp).2
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have := hp_pr.eq_two_or_odd
      omega
    by_cases h0 : 0 ∈ X
    · have hl4_3 : l % 4 = 3 := by
        dsimp only [r8] at hl_mod8
        split_ifs at hl_mod8 <;> omega
      rcases hp4 with hp1 | hp3
      · rw [legendreSym.quadratic_reciprocity_one_mod_four hp1 hl2, hleg_lp, hcp_eq]
        simp [h0, hp1]
      · have qr := legendreSym.quadratic_reciprocity_three_mod_four hl4_3 hp3
        have hsym : legendreSym l (p : ℤ) = -legendreSym p (l : ℤ) := by linarith
        rw [hsym, hleg_lp, hcp_eq]
        simp [h0, hp3]
    · have hl4_1 : l % 4 = 1 := by
        dsimp only [r8] at hl_mod8
        split_ifs at hl_mod8 <;> omega
      rw [← legendreSym.quadratic_reciprocity_one_mod_four hl4_1 hp2, hleg_lp, hcp_eq]
      simp [h0]
  have eval_one : ∀ (s : ℕ) (neg two : Bool) (P : Finset ℕ) (x : ℤ),
      P ⊆ S →
      x = (s : ℤ) ^ 2 * (if neg then -1 else 1) * (if two then 2 else 1) * (∏ p ∈ P, (p : ℤ)) →
      x ≠ 0 → x.natAbs < l →
      (∏ g ∈ ((if neg then ({0} : Finset ℕ) else ∅) ∪ (if two then {1} else ∅) ∪ P.image (· + 2)),
        (if g ∈ X then (-1 : ℤ) else 1)) = -1 →
      ¬ IsSquare (x : ZMod l) := by
    intro s neg two P x hPS hx hx0 hxlt hprod
    have hnot_dvd : ¬ (l : ℤ) ∣ x := by
      intro hd
      have hna : l ∣ x.natAbs := Int.natCast_dvd.mp hd
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hna).not_gt hxlt
    have hs_ndvd : ¬ (l : ℤ) ∣ (s : ℤ) := by
      intro hds
      apply hnot_dvd
      rw [hx]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hds (by decide)) _) _) _
    have hleg : legendreSym l x = -1 := by
      rw [hx, legendreSym.mul, legendreSym.mul, legendreSym.mul]
      have hs_sq : legendreSym l ((s : ℤ) ^ 2) = 1 := by
        apply legendreSym.sq_one'
        intro hz
        exact hs_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (s : ℤ) l).mp hz)
      rw [hs_sq, one_mul]
      have hneg_val : legendreSym l (if neg then (-1 : ℤ) else 1) =
          ∏ g ∈ (if neg then ({0} : Finset ℕ) else ∅), (if g ∈ X then (-1 : ℤ) else 1) := by
        cases neg
        · simp only [Bool.false_eq_true, ite_false, prod_empty, legendreSym.at_one]
        · simp only [ite_true, prod_singleton, hl_neg1, ε₁]
      have htwo_val : legendreSym l (if two then (2 : ℤ) else 1) =
          ∏ g ∈ (if two then ({1} : Finset ℕ) else ∅), (if g ∈ X then (-1 : ℤ) else 1) := by
        cases two
        · simp only [Bool.false_eq_true, ite_false, prod_empty, legendreSym.at_one]
        · simp only [ite_true, prod_singleton, hl_two, ε₂]
      have hP_val : legendreSym l (∏ p ∈ P, (p : ℤ)) =
          ∏ g ∈ P.image (· + 2), (if g ∈ X then (-1 : ℤ) else 1) := by
        rw [show legendreSym l (∏ p ∈ P, (p : ℤ)) = ∏ p ∈ P, legendreSym l (p : ℤ) by
          simp [legendreSym, map_prod], prod_image (fun x _ y _ h => by omega)]
        exact prod_congr rfl (fun p hp => hl_prime p (hPS hp))
      rw [hneg_val, htwo_val, hP_val]
      have hd12 : Disjoint (if neg then ({0} : Finset ℕ) else ∅)
          (if two then ({1} : Finset ℕ) else ∅) := by
        cases neg <;> cases two <;> simp
      have hd123 : Disjoint ((if neg then ({0} : Finset ℕ) else ∅) ∪
          (if two then ({1} : Finset ℕ) else ∅)) (P.image (· + 2)) := by
        rw [disjoint_left]
        intro g hg1 hg2
        obtain ⟨p, _, rfl⟩ := mem_image.mp hg2
        cases neg <;> cases two <;> simp at hg1
      rw [prod_union hd123, prod_union hd12] at hprod
      exact hprod
    exact (legendreSym.eq_neg_one_iff l).mp hleg
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by simp⟩)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ ⟨0, by simp⟩)
  refine ⟨l, hl_pr,
    eval_one sa na ta Pa a subset_union_left hda ha0 (by omega) hprodA,
    eval_one sb nb tb Pb b subset_union_right hdb hb0 (by omega) hprodB⟩
