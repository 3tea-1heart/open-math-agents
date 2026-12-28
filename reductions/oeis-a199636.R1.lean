import OMAStatements.S_oeis_a199636

-- Reduction oeis-a199636.R1: OEIS A199636 (Collatz conjecture for odd starts with >= 4 even terms)
-- via unconditional backward-tree proof of the row lower bound n >= 4 (forcing 16 -> 8 -> 4 -> 2
-- -> 1), unconditional mod-32 finite stopping-time sieve eliminating 12 of the 16 odd residue
-- classes mod 32, and the canonical Collatz orbit trichotomy separating non-existence of minimal
-- nontrivial cycles (H1) from non-existence of minimal divergent orbits (H2), both sharpened to
-- {7, 15, 27, 31} mod 32.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE CANONICAL STRUCTURAL DECOMPOSITION.
-- The Collatz conjecture splits classically into two independent open problems (Lagarias 1985;
-- Terras 1976; Simons-de Weger 2005):
-- 1. H1 (No nontrivial cycles): no x > 1 with x mod 32 in {7, 15, 27, 31} is the global minimum
--    of a nontrivial periodic Collatz cycle (collatz^[p] x = x, p >= 1, and collatz^[j] x >= x
--    for all j).
-- 2. H2 (No divergent orbits): no x > 1 with x mod 32 in {7, 15, 27, 31} has a divergent Collatz
--    orbit (collatz^[j] x >= x for all j, and Tendsto (fun k => collatz^[k] x) atTop atTop).
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Positivity preservation (1 <= x -> 1 <= collatz^[k] x) and exact backward-tree uniqueness
--    at 1, 2, 4, 8: every odd m > 1 that reaches 1 has first hitting time k >= 5 with
--    collatz^[k-4] m = 16, collatz^[k-3] m = 8, collatz^[k-2] m = 4, collatz^[k-1] m = 2,
--    guaranteeing at least 4 even terms (n >= 4) and inRow n m.
-- 2. Mod-32 finite stopping-time sieve: every odd m > 1 with m % 32 not in {7, 15, 27, 31} drops
--    strictly below m within at most 8 Collatz steps (12 of 16 odd residue classes mod 32):
--      * m % 4 = 1 (m > 1): drops in 3 steps to (3m + 1) / 4 < m;
--      * m % 16 = 3: drops in 6 steps to (9m + 5) / 16 < m;
--      * m % 32 = 11 or 23: drops in 8 steps to (27m + 19) / 32 or (27m + 19) / 32 < m.
-- 3. Strong induction + pigeonhole trichotomy: any minimal counterexample m > 1 satisfies
--    m <= collatz^[j] m for all j (hence m % 32 in {7, 15, 27, 31}) and is either eventually
--    periodic (producing a minimal cycle element violating H1) or injective (hence tending to
--    infinity and violating H2).

namespace OMA.R_oeis_a199636_R1

open OMA.S_oeis_a199636 Filter

/- ### Part 1: Basic properties and exact backward tree at `16 → 8 → 4 → 2 → 1` -/

private lemma collatz_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatz x := by
  unfold collatz
  split_ifs <;> omega

private lemma collatz_iter_pos {x : ℕ} (hx : 1 ≤ x) : ∀ k : ℕ, 1 ≤ collatz^[k] x
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact collatz_pos (collatz_iter_pos hx k)

private lemma collatz_eq_one_iff (x : ℕ) : collatz x = 1 ↔ x = 2 := by
  unfold collatz
  split_ifs <;> omega

private lemma collatz_eq_two_iff (x : ℕ) : collatz x = 2 ↔ x = 4 := by
  unfold collatz
  split_ifs <;> omega

private lemma collatz_eq_four_iff (x : ℕ) : collatz x = 4 ↔ x = 8 ∨ x = 1 := by
  unfold collatz
  split_ifs <;> omega

private lemma collatz_eq_eight_iff (x : ℕ) : collatz x = 8 ↔ x = 16 := by
  unfold collatz
  split_ifs <;> omega

private lemma exists_inRow_ge_four_of_reaches_one {m : ℕ} (hodd : m % 2 = 1) (hm : 1 < m)
    (hreach : ∃ k : ℕ, collatz^[k] m = 1) : ∃ n : ℕ, 4 ≤ n ∧ inRow n m := by
  classical
  let k : ℕ := Nat.find hreach
  have hk_eq : collatz^[k] m = 1 := Nat.find_spec hreach
  have hk_min : ∀ j < k, collatz^[j] m ≠ 1 := fun j hj => Nat.find_min hreach hj
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Function.iterate_zero_apply] at hk_eq
    omega
  have hkm1 : collatz^[k - 1] m = 2 := by
    have hstep : collatz (collatz^[k - 1] m) = 1 := by
      rw [← Function.iterate_succ_apply' collatz, show (k - 1).succ = k by omega, hk_eq]
    exact (collatz_eq_one_iff _).mp hstep
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1' : k = 1 := by omega
    rw [hk1'] at hkm1
    simp at hkm1
    omega
  have hkm2 : collatz^[k - 2] m = 4 := by
    have hstep : collatz (collatz^[k - 2] m) = 2 := by
      rw [← Function.iterate_succ_apply' collatz, show (k - 2).succ = k - 1 by omega, hkm1]
    exact (collatz_eq_two_iff _).mp hstep
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2' : k = 2 := by omega
    rw [hk2'] at hkm2
    simp at hkm2
    omega
  have hkm3 : collatz^[k - 3] m = 8 := by
    have hstep : collatz (collatz^[k - 3] m) = 4 := by
      rw [← Function.iterate_succ_apply' collatz, show (k - 3).succ = k - 2 by omega, hkm2]
    rcases (collatz_eq_four_iff _).mp hstep with h8 | h1
    · exact h8
    · exact False.elim (hk_min (k - 3) (by omega) h1)
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk3' : k = 3 := by omega
    rw [hk3'] at hkm3
    simp at hkm3
    omega
  have hkm4 : collatz^[k - 4] m = 16 := by
    have hstep : collatz (collatz^[k - 4] m) = 8 := by
      rw [← Function.iterate_succ_apply' collatz, show (k - 4).succ = k - 3 by omega, hkm3]
    exact (collatz_eq_eight_iff _).mp hstep
  let S : Finset ℕ := (Finset.range (k + 1)).filter (fun j => collatz^[j] m % 2 = 0)
  let T : Finset ℕ := {k - 4, k - 3, k - 2, k - 1}
  have hTsub : T ⊆ S := by
    intro j hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [S, Finset.mem_filter, Finset.mem_range]
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by rw [hkm4]⟩
    · exact ⟨by omega, by rw [hkm3]⟩
    · exact ⟨by omega, by rw [hkm2]⟩
    · exact ⟨by omega, by rw [hkm1]⟩
  have hTcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  have h4le : 4 ≤ S.card := by
    rw [← hTcard]
    exact Finset.card_le_card hTsub
  exact ⟨S.card, h4le, hodd, k, hk_eq, hk_min, rfl⟩

/- ### Part 2: Unconditional mod-32 finite stopping-time contraction sieve -/

private lemma collatz_even {x : ℕ} (h : x % 2 = 0) : collatz x = x / 2 := by
  unfold collatz; simp [h]

private lemma collatz_odd {x : ℕ} (h : x % 2 = 1) : collatz x = 3 * x + 1 := by
  unfold collatz
  have hne : x % 2 ≠ 0 := by omega
  simp [hne]

private lemma drop_of_mod_4_eq_1 {m : ℕ} (hm : 1 < m) (hmod : m % 4 = 1) :
    collatz^[3] m < m := by
  have h0 : m % 2 = 1 := by omega
  have s1 : collatz m = 3 * m + 1 := collatz_odd h0
  have h1 : (3 * m + 1) % 2 = 0 := by omega
  have s2 : collatz (3 * m + 1) = (3 * m + 1) / 2 := collatz_even h1
  have h2 : ((3 * m + 1) / 2) % 2 = 0 := by omega
  have s3 : collatz ((3 * m + 1) / 2) = (3 * m + 1) / 2 / 2 := collatz_even h2
  change collatz (collatz (collatz m)) < m
  rw [s1, s2, s3]
  omega

private lemma drop_of_mod_16_eq_3 {m : ℕ} (hmod : m % 16 = 3) :
    collatz^[6] m < m := by
  let q : ℕ := m / 16
  have hm : m = 16 * q + 3 := by omega
  have s1 : collatz m = 48 * q + 10 := by rw [collatz_odd (by omega)]; omega
  have s2 : collatz (48 * q + 10) = 24 * q + 5 := by rw [collatz_even (by omega)]; omega
  have s3 : collatz (24 * q + 5) = 72 * q + 16 := by rw [collatz_odd (by omega)]; omega
  have s4 : collatz (72 * q + 16) = 36 * q + 8 := by rw [collatz_even (by omega)]; omega
  have s5 : collatz (36 * q + 8) = 18 * q + 4 := by rw [collatz_even (by omega)]; omega
  have s6 : collatz (18 * q + 4) = 9 * q + 2 := by rw [collatz_even (by omega)]; omega
  change collatz (collatz (collatz (collatz (collatz (collatz m))))) < m
  rw [s1, s2, s3, s4, s5, s6]
  omega

private lemma drop_of_mod_32_eq_11 {m : ℕ} (hmod : m % 32 = 11) :
    collatz^[8] m < m := by
  let q : ℕ := m / 32
  have hm : m = 32 * q + 11 := by omega
  have s1 : collatz m = 96 * q + 34 := by rw [collatz_odd (by omega)]; omega
  have s2 : collatz (96 * q + 34) = 48 * q + 17 := by rw [collatz_even (by omega)]; omega
  have s3 : collatz (48 * q + 17) = 144 * q + 52 := by rw [collatz_odd (by omega)]; omega
  have s4 : collatz (144 * q + 52) = 72 * q + 26 := by rw [collatz_even (by omega)]; omega
  have s5 : collatz (72 * q + 26) = 36 * q + 13 := by rw [collatz_even (by omega)]; omega
  have s6 : collatz (36 * q + 13) = 108 * q + 40 := by rw [collatz_odd (by omega)]; omega
  have s7 : collatz (108 * q + 40) = 54 * q + 20 := by rw [collatz_even (by omega)]; omega
  have s8 : collatz (54 * q + 20) = 27 * q + 10 := by rw [collatz_even (by omega)]; omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz m))))))) < m
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  omega

private lemma drop_of_mod_32_eq_23 {m : ℕ} (hmod : m % 32 = 23) :
    collatz^[8] m < m := by
  let q : ℕ := m / 32
  have hm : m = 32 * q + 23 := by omega
  have s1 : collatz m = 96 * q + 70 := by rw [collatz_odd (by omega)]; omega
  have s2 : collatz (96 * q + 70) = 48 * q + 35 := by rw [collatz_even (by omega)]; omega
  have s3 : collatz (48 * q + 35) = 144 * q + 106 := by rw [collatz_odd (by omega)]; omega
  have s4 : collatz (144 * q + 106) = 72 * q + 53 := by rw [collatz_even (by omega)]; omega
  have s5 : collatz (72 * q + 53) = 216 * q + 160 := by rw [collatz_odd (by omega)]; omega
  have s6 : collatz (216 * q + 160) = 108 * q + 80 := by rw [collatz_even (by omega)]; omega
  have s7 : collatz (108 * q + 80) = 54 * q + 40 := by rw [collatz_even (by omega)]; omega
  have s8 : collatz (54 * q + 40) = 27 * q + 20 := by rw [collatz_even (by omega)]; omega
  change collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz m))))))) < m
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  omega

private lemma mod32_of_never_drops {m : ℕ} (hm : 1 < m) (hmin : ∀ j : ℕ, m ≤ collatz^[j] m) :
    m % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) := by
  have hodd : m % 2 = 1 := by
    by_contra hne
    have hev : m % 2 = 0 := by omega
    have h1 := hmin 1
    rw [Function.iterate_one, collatz_even hev] at h1
    omega
  have h4 : m % 4 ≠ 1 := fun h => by have := hmin 3; have := drop_of_mod_4_eq_1 hm h; omega
  have h16 : m % 16 ≠ 3 := fun h => by have := hmin 6; have := drop_of_mod_16_eq_3 h; omega
  have h11 : m % 32 ≠ 11 := fun h => by have := hmin 8; have := drop_of_mod_32_eq_11 h; omega
  have h23 : m % 32 ≠ 23 := fun h => by have := hmin 8; have := drop_of_mod_32_eq_23 h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/- ### Part 3: Pigeonhole orbit trichotomy (minimal cycles vs divergent orbits) -/

private lemma periodic_from_eq {f : ℕ → ℕ} {m i j : ℕ} (hij : i < j)
    (heq : f^[i] m = f^[j] m) :
    ∀ t : ℕ, f^[t + (j - i)] (f^[i] m) = f^[t] (f^[i] m) := by
  intro t
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show t + (j - i) + i = t + j by omega,
    Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]

private lemma periodic_orbit_mem_window {f : ℕ → ℕ} {m i j : ℕ} (hij : i < j)
    (heq : f^[i] m = f^[j] m) :
    ∀ r : ℕ, ∃ t ∈ Finset.Ico i j, f^[r] (f^[i] m) = f^[t] m := by
  let p : ℕ := j - i
  have hp : 0 < p := by omega
  intro r
  have hmod : f^[r] (f^[i] m) = f^[r % p] (f^[i] m) := by
    have hdiv : ∀ q s : ℕ, f^[q * p + s] (f^[i] m) = f^[s] (f^[i] m) := by
      intro q
      induction q with
      | zero => intro s; simp
      | succ q ih =>
        intro s
        have hstep : (q + 1) * p + s = (q * p + s) + p := by ring
        rw [hstep, periodic_from_eq hij heq, ih]
    have hdecomp : r = (r / p) * p + r % p := by
      rw [mul_comm]; exact (Nat.div_add_mod r p).symm
    conv_lhs => rw [hdecomp]
    exact hdiv (r / p) (r % p)
  rw [hmod, ← Function.iterate_add_apply]
  refine ⟨r % p + i, ?_, rfl⟩
  rw [Finset.mem_Ico]
  have hlt : r % p < p := Nat.mod_lt r hp
  omega

private lemma tendsto_atTop_of_injective {f : ℕ → ℕ} (hinj : Function.Injective f) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let S : Set ℕ := {k : ℕ | f k ≤ b}
  have hfin : S.Finite := by
    have hsub : f '' S ⊆ (Finset.range (b + 1) : Set ℕ) := by
      rintro y ⟨k, hk, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      change f k ≤ b at hk
      omega
    exact Set.Finite.of_finite_image ((Finset.range (b + 1)).finite_toSet.subset hsub)
      (hinj.injOn)
  by_cases hne : S.Nonempty
  · let Fs : Finset ℕ := hfin.toFinset
    have hFs_ne : Fs.Nonempty := by
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, hfin.mem_toFinset.mpr hk⟩
    refine ⟨Fs.max' hFs_ne + 1, fun k hk => ?_⟩
    by_contra hlt
    have hkS : k ∈ Fs := hfin.mem_toFinset.mpr (show f k ≤ b by omega)
    have hle := Fs.le_max' k hkS
    omega
  · refine ⟨0, fun k _ => ?_⟩
    by_contra hlt
    exact hne ⟨k, show f k ≤ b by omega⟩

/- ### Hypotheses H1 and H2 -/

/-- **Non-existence of nontrivial minimal Collatz cycles (first canonical open half of the Collatz
conjecture).** No integer `x > 1` with `x % 32 ∈ {7, 15, 27, 31}` is the global minimum of a
periodic Collatz orbit (`collatz^[p] x = x` for some `p >= 1`, with `x <= collatz^[j] x` for all
`j`). -/
def H1 : Prop :=
  ¬ ∃ (x p : ℕ), 1 < x ∧ 1 ≤ p ∧ x % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) ∧
    collatz^[p] x = x ∧ ∀ j : ℕ, x ≤ collatz^[j] x

/-- **Non-existence of minimal divergent Collatz orbits (second canonical open half of the Collatz
conjecture).** No integer `x > 1` with `x % 32 ∈ {7, 15, 27, 31}` has a Collatz orbit that stays
`>= x` forever and diverges to `+∞`. -/
def H2 : Prop :=
  ¬ ∃ x : ℕ, 1 < x ∧ x % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) ∧
    (∀ j : ℕ, x ≤ collatz^[j] x) ∧ Tendsto (fun k => collatz^[k] x) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199636.main := by
  intro h1 h2
  have hreach_all : ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, collatz^[k] m = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1
      by_cases hm_eq : m = 1
      · exact ⟨0, by simpa using hm_eq⟩
      · have hm_gt : 1 < m := by omega
        by_cases hdrop : ∃ j : ℕ, collatz^[j] m < m
        · obtain ⟨j, hj⟩ := hdrop
          have hy1 : 1 ≤ collatz^[j] m := collatz_iter_pos hm1 j
          obtain ⟨k, hk⟩ := ih (collatz^[j] m) hj hy1
          exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩
        · push Not at hdrop
          have hmod := mod32_of_never_drops hm_gt hdrop
          by_cases hinj : Function.Injective (fun k => collatz^[k] m)
          · exact False.elim (h2 ⟨m, hm_gt, hmod, hdrop, tendsto_atTop_of_injective hinj⟩)
          · unfold Function.Injective at hinj
            push Not at hinj
            obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
            have hlt_ex : ∃ i j : ℕ, i < j ∧ collatz^[i] m = collatz^[j] m := by
              rcases lt_or_gt_of_ne hab_ne with hlt | hgt
              · exact ⟨a, b, hlt, hab_eq⟩
              · exact ⟨b, a, hgt, hab_eq.symm⟩
            obtain ⟨i, j, hij, heq⟩ := hlt_ex
            let W : Finset ℕ := (Finset.Ico i j).image (fun t => collatz^[t] m)
            have hWne : W.Nonempty := ⟨collatz^[i] m,
              Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩, rfl⟩⟩
            let x : ℕ := W.min' hWne
            have hxW : x ∈ W := Finset.min'_mem W hWne
            obtain ⟨t₀, ht₀I, ht₀_eq⟩ := Finset.mem_image.mp hxW
            rcases Finset.mem_Ico.mp ht₀I with ⟨hit₀, ht₀j⟩
            have hx_gt : 1 < x := by
              have := hdrop t₀
              omega
            have hx_per : collatz^[j - i] x = x := by
              rw [← ht₀_eq]
              have hshift := periodic_from_eq hij heq (t₀ - i)
              have h1 : t₀ - i + i = t₀ := by omega
              have h2' : collatz^[t₀ - i + (j - i)] (collatz^[i] m) =
                  collatz^[j - i] (collatz^[t₀] m) := by
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
                  show t₀ - i + (j - i) + i = (j - i) + t₀ by omega,
                  Function.iterate_add_apply]
              have h3' : collatz^[t₀ - i] (collatz^[i] m) = collatz^[t₀] m := by
                rw [← Function.iterate_add_apply, h1]
              rw [← h2', hshift, h3']
            have hx_min : ∀ r : ℕ, x ≤ collatz^[r] x := by
              intro r
              rw [← ht₀_eq]
              have hrew : collatz^[r] (collatz^[t₀] m) = collatz^[r + (t₀ - i)] (collatz^[i] m) := by
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
                  show r + t₀ = r + (t₀ - i) + i by omega]
              rw [hrew]
              obtain ⟨t, htI, ht_eq⟩ := periodic_orbit_mem_window hij heq (r + (t₀ - i))
              rw [ht_eq, ht₀_eq]
              exact Finset.min'_le W _ (Finset.mem_image.mpr ⟨t, htI, rfl⟩)
            have hx_mod := mod32_of_never_drops hx_gt hx_min
            exact False.elim (h1 ⟨x, j - i, hx_gt, by omega, hx_mod, hx_per, hx_min⟩)
  intro m hodd hm
  exact exists_inRow_ge_four_of_reaches_one hodd hm (hreach_all m (by omega))

end OMA.R_oeis_a199636_R1
