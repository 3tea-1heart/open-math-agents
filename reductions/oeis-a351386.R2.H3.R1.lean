import OMAReductions.R_oeis_a351386_R2

-- Reduction oeis-a351386.R2.H3.R1: exact Chebyshev-factorial bound for n ≥ 1000000
-- Agent: Antigravity
-- Model: Gemini

/-!
For `state 23 = some f`, all five primes `2, 3, 5, 7, 11` satisfy `f p = false`, so the
prefix sums `S(k) = ∑_{i=1}^k (-1)^{Ω(i)}` for `k ∈ {1, ..., 12}` have exact absolute values
`w = (2:0, 3:1, 4:0, 5:1, 6:0, 7:1, 8:2, 9:1, 10:0, 11:1, 12:2)`.

An exact 96-term integer Chebyshev identity on the divisors of `L = 27720` (with denominator
`q = 20`) satisfies `∑ (c_d / d) = 0`, `f(1) = 40`, `f(k) ≤ -60 w(k) log(10⁶)/log(10⁶/(k+1))`
for `2 ≤ k ≤ 12`, and `-5353 ≤ f(k) ≤ 0` for all `13 ≤ k ≤ 27720`. Using Stirling's bounds from
Mathlib and `Chebyshev.theta_le_log4_mul_x` for prime powers `p^m` (`m ≥ 2`) and small primes
`p ≤ n / 27721`, this proves the weighted prime-counting inequality unconditionally for all
`n ≥ 1000000`, reducing `oeis-a351386.R2.H3` to `[256, 50000)` and `[50000, 1000000)`.
-/

namespace OMA.R_oeis_a351386_R2_H3_R1

open OMA.S_oeis_a351386 Finset

/-- Finite range `256 ≤ n < 50000` for the weighted prime-counting inequality. -/
def H1 : Prop :=
  ∀ n : ℕ, 256 ≤ n → n < 50000 →
    3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0))
    ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card

/-- Finite range `50000 ≤ n < 1000000` for the weighted prime-counting inequality. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n < 1000000 →
    3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0))
    ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card

section Helpers

/-! ### Part 1: Exact evaluation of `state 23` on primes `≤ 11` -/

private theorem state_step_eq {k : ℕ} {f g : ℕ → Bool}
    (hsk : state k = some f)
    (hg : g = if (k + 2).Prime then Function.update f (k + 2) false else f)
    (hbal : S_oeis_a351386.Balanced g (k + 2)) :
    state (k + 1) = some g := by
  subst hg
  simp only [state, hsk, if_pos hbal]

private theorem state_step_flip {k p : ℕ} {f g : ℕ → Bool}
    (hsk : state k = some f)
    (hg : g = if (k + 2).Prime then Function.update f (k + 2) false else f)
    (hnb : ¬ S_oeis_a351386.Balanced g (k + 2))
    (hp : p.Prime) (hple : p ≤ k + 2) (hbp : S_oeis_a351386.Balanced (S_oeis_a351386.flip g p) (k + 2))
    (hmax : ∀ r : ℕ, p < r → r ≤ k + 2 → r.Prime → ¬ S_oeis_a351386.Balanced (S_oeis_a351386.flip g r) (k + 2)) :
    state (k + 1) = some (S_oeis_a351386.flip g p) := by
  classical
  let P : ℕ → Prop := fun r => r.Prime ∧ S_oeis_a351386.Balanced (S_oeis_a351386.flip g r) (k + 2)
  have hex : ∃ r, r.Prime ∧ r ≤ k + 2 ∧ S_oeis_a351386.Balanced (S_oeis_a351386.flip g r) (k + 2) := ⟨p, hp, hple, hbp⟩
  have hfg : Nat.findGreatest P (k + 2) = p := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hspec : P (Nat.findGreatest P (k + 2)) := Nat.findGreatest_spec hple ⟨hp, hbp⟩
      have hle : Nat.findGreatest P (k + 2) ≤ k + 2 := Nat.findGreatest_le (k + 2)
      exact hmax _ hgt hle hspec.1 hspec.2
    · exact Nat.le_findGreatest hple ⟨hp, hbp⟩
  rw [state, hsk]; dsimp only
  rw [← hg, if_neg hnb, if_pos hex]
  congr 1; congr 1

private theorem pf_cons_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hle : ∀ q ∈ m.primeFactorsList, p ≤ q) :
    (p * m).primeFactorsList = p :: m.primeFactorsList := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba) ?_ ?_ ?_
  · exact (Nat.primeFactorsList_sorted (p * m)).pairwise
  · exact List.pairwise_cons.mpr ⟨hle, (Nat.primeFactorsList_sorted m).pairwise⟩
  · have := Nat.perm_primeFactorsList_mul hp.ne_zero hm
    rwa [Nat.primeFactorsList_prime hp] at this

private theorem pf24_eq (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 24) :
    i.primeFactorsList =
      (match i with
    | 1 => []
    | 2 => [2]
    | 3 => [3]
    | 4 => [2, 2]
    | 5 => [5]
    | 6 => [2, 3]
    | 7 => [7]
    | 8 => [2, 2, 2]
    | 9 => [3, 3]
    | 10 => [2, 5]
    | 11 => [11]
    | 12 => [2, 2, 3]
    | 13 => [13]
    | 14 => [2, 7]
    | 15 => [3, 5]
    | 16 => [2, 2, 2, 2]
    | 17 => [17]
    | 18 => [2, 3, 3]
    | 19 => [19]
    | 20 => [2, 2, 5]
    | 21 => [3, 7]
    | 22 => [2, 11]
    | 23 => [23]
    | 24 => [2, 2, 2, 3]
        | _ => []) := by
  have p2 : (2 : ℕ).primeFactorsList = [2] := Nat.primeFactorsList_prime (by norm_num)
  have p3 : (3 : ℕ).primeFactorsList = [3] := Nat.primeFactorsList_prime (by norm_num)
  have p5 : (5 : ℕ).primeFactorsList = [5] := Nat.primeFactorsList_prime (by norm_num)
  have p7 : (7 : ℕ).primeFactorsList = [7] := Nat.primeFactorsList_prime (by norm_num)
  have p11 : (11 : ℕ).primeFactorsList = [11] := Nat.primeFactorsList_prime (by norm_num)
  have p13 : (13 : ℕ).primeFactorsList = [13] := Nat.primeFactorsList_prime (by norm_num)
  have p17 : (17 : ℕ).primeFactorsList = [17] := Nat.primeFactorsList_prime (by norm_num)
  have p19 : (19 : ℕ).primeFactorsList = [19] := Nat.primeFactorsList_prime (by norm_num)
  have p23 : (23 : ℕ).primeFactorsList = [23] := Nat.primeFactorsList_prime (by norm_num)
  have step (p m : ℕ) (l : List ℕ) (hp : p.Prime) (hm : m ≠ 0) (hl : m.primeFactorsList = l)
      (hle : ∀ q ∈ l, p ≤ q) : (p * m).primeFactorsList = p :: l := by
    rw [pf_cons_prime hp hm (by rwa [hl]), hl]
  have h4 : (4 : ℕ).primeFactorsList = [2, 2] := by
    exact step 2 2 [2] (by norm_num) (by norm_num) p2 (by simp)
  have h6 : (6 : ℕ).primeFactorsList = [2, 3] := by
    exact step 2 3 [3] (by norm_num) (by norm_num) p3 (by simp)
  have h8 : (8 : ℕ).primeFactorsList = [2, 2, 2] := by
    exact step 2 4 [2, 2] (by norm_num) (by norm_num) h4 (by simp)
  have h9 : (9 : ℕ).primeFactorsList = [3, 3] := by
    exact step 3 3 [3] (by norm_num) (by norm_num) p3 (by simp)
  have h10 : (10 : ℕ).primeFactorsList = [2, 5] := by
    exact step 2 5 [5] (by norm_num) (by norm_num) p5 (by simp)
  have h12 : (12 : ℕ).primeFactorsList = [2, 2, 3] := by
    exact step 2 6 [2, 3] (by norm_num) (by norm_num) h6 (by simp)
  have h14 : (14 : ℕ).primeFactorsList = [2, 7] := by
    exact step 2 7 [7] (by norm_num) (by norm_num) p7 (by simp)
  have h15 : (15 : ℕ).primeFactorsList = [3, 5] := by
    exact step 3 5 [5] (by norm_num) (by norm_num) p5 (by simp)
  have h16 : (16 : ℕ).primeFactorsList = [2, 2, 2, 2] := by
    exact step 2 8 [2, 2, 2] (by norm_num) (by norm_num) h8 (by simp)
  have h18 : (18 : ℕ).primeFactorsList = [2, 3, 3] := by
    exact step 2 9 [3, 3] (by norm_num) (by norm_num) h9 (by simp)
  have h20 : (20 : ℕ).primeFactorsList = [2, 2, 5] := by
    exact step 2 10 [2, 5] (by norm_num) (by norm_num) h10 (by simp)
  have h21 : (21 : ℕ).primeFactorsList = [3, 7] := by
    exact step 3 7 [7] (by norm_num) (by norm_num) p7 (by simp)
  have h22 : (22 : ℕ).primeFactorsList = [2, 11] := by
    exact step 2 11 [11] (by norm_num) (by norm_num) p11 (by simp)
  have h24 : (24 : ℕ).primeFactorsList = [2, 2, 2, 3] := by
    exact step 2 12 [2, 2, 3] (by norm_num) (by norm_num) h12 (by simp)
  interval_cases i <;>
    simp [Nat.primeFactorsList_one, p2, p3, p5, p7, p11, p13, p17, p19, p23,
      h4, h6, h8, h9, h10, h12, h14, h15, h16, h18, h20, h21, h22, h24]

private theorem state23_primes {f : ℕ → Bool} (hf : state 23 = some f) :
    f 2 = false ∧ f 3 = false ∧ f 5 = false ∧ f 7 = false ∧ f 11 = false := by
  let pfT (i : ℕ) : List ℕ :=
    match i with
    | 1 => []
    | 2 => [2]
    | 3 => [3]
    | 4 => [2, 2]
    | 5 => [5]
    | 6 => [2, 3]
    | 7 => [7]
    | 8 => [2, 2, 2]
    | 9 => [3, 3]
    | 10 => [2, 5]
    | 11 => [11]
    | 12 => [2, 2, 3]
    | 13 => [13]
    | 14 => [2, 7]
    | 15 => [3, 5]
    | 16 => [2, 2, 2, 2]
    | 17 => [17]
    | 18 => [2, 3, 3]
    | 19 => [19]
    | 20 => [2, 2, 5]
    | 21 => [3, 7]
    | 22 => [2, 11]
    | 23 => [23]
    | 24 => [2, 2, 2, 3]
      | _ => []
  let chk (S : List ℕ) (j : ℕ) : Bool :=
    let o := (List.range j).countP (fun idx =>
      ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0)
    decide (|(2 * (o : ℤ) - (j : ℤ))| ≤ 1)
  let tog (S : List ℕ) (p : ℕ) : List ℕ :=
    if S.contains p then S.erase p else p :: S
  have hones_eq : ∀ (h : ℕ → Bool) (S : List ℕ) (j : ℕ), j ≤ 24 →
      (∀ p, p.Prime → p ≤ j → (h p = false ↔ S.contains p = true)) →
      (S_oeis_a351386.Balanced h j ↔ chk S j = true) := by
    intro h S j hj24 hS
    have ho : ones h j = (List.range j).countP (fun idx =>
        ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0) := by
      unfold ones
      have hsum_l : ∀ l : List ℕ, l.countP (fun idx =>
          ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0) =
          (l.map (fun idx => if ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0 then 1 else 0)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
          split_ifs <;> simp_all [Nat.add_comm]
      have hsum_range : ∀ m : ℕ, ((List.range m).map (fun idx =>
          if ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0 then 1 else 0)).sum =
          ∑ idx ∈ range m, if ((pfT (idx + 1)).countP (fun p => S.contains p)) % 2 == 0 then 1 else 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Finset.sum_range_succ, ih]
      rw [hsum_l, hsum_range, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ he; rw [mem_Icc] at hi₁ hi₂; omega
      · intro idx hidx; rw [mem_range] at hidx
        exact ⟨idx + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [mem_Icc] at hi
        rw [Nat.sub_add_cancel hi.1]
        have hdig : digit h i = true ↔ ((pfT i).countP (fun p => S.contains p)) % 2 == 0 := by
          unfold digit
          rw [decide_eq_true_eq, Nat.even_iff, beq_iff_eq]
          have hpf : i.primeFactorsList = pfT i := by
            have := pf24_eq i hi.1 (hi.2.trans hj24)
            have hi' : 1 ≤ i ∧ i ≤ 24 := ⟨hi.1, hi.2.trans hj24⟩
            have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
                i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pfT] at this ⊢
          have hlen : (i.primeFactorsList.filter (fun p => decide (h p = false))).length =
              (pfT i).countP (fun p => S.contains p) := by
            rw [List.countP_eq_length_filter]
            have hfe : i.primeFactorsList.filter (fun p => decide (h p = false)) =
                i.primeFactorsList.filter (fun p => S.contains p) :=
              List.filter_congr fun p hp => by
                have hpr := Nat.prime_of_mem_primeFactorsList hp
                have hple := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)
                have := hS p hpr (hple.trans hi.2)
                cases hc : S.contains p <;> cases hh : h p <;> simp_all
            rw [hfe, hpf]
          rw [hlen]
        by_cases hd : digit h i = true
        · rw [if_pos hd, if_pos (hdig.mp hd)]
        · rw [if_neg hd, if_neg (fun c => hd (hdig.mpr c))]
    unfold S_oeis_a351386.Balanced chk
    rw [ho, decide_eq_true_eq]
  have hS_tog : ∀ (h : ℕ → Bool) (S : List ℕ) (j p : ℕ), S.Nodup →
      (∀ r, r.Prime → r ≤ j → (h r = false ↔ S.contains r = true)) →
      ∀ r, r.Prime → r ≤ j → (S_oeis_a351386.flip h p r = false ↔ (tog S p).contains r = true) := by
    intro h S j p hnd hS r hr hle
    unfold S_oeis_a351386.flip tog
    by_cases he : r = p
    · subst he
      have hsr := hS r hr hle
      by_cases hc : S.contains r = true
      · simp only [hc, ite_true, Function.update_self]
        have hhr : h r = false := hsr.mpr hc
        simp only [hhr, Bool.not_false, Bool.true_eq_false, false_iff, Bool.not_eq_true]
        rw [Bool.eq_false_iff]; intro hmem
        rw [List.contains_eq_mem, decide_eq_true_eq] at hmem
        exact (List.Nodup.not_mem_erase hnd) hmem
      · have hcf : S.contains r = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false, Function.update_self,
          List.contains_cons, beq_self_eq_true, Bool.true_or, iff_true]
        cases hh : h r with
        | false => exfalso; exact hc (hsr.mp hh)
        | true => rfl
    · rw [Function.update_of_ne he]
      split_ifs with hc
      · simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_erase_of_ne he]
        simpa [List.contains_eq_mem] using hS r hr hle
      · rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons]
        simpa [List.contains_eq_mem, he] using hS r hr hle
  have hbal_step : ∀ (k : ℕ) (h : ℕ → Bool) (S Sg : List ℕ),
      (∀ r, r.Prime → r ≤ k + 1 → (h r = false ↔ S.contains r = true)) →
      Sg = (if (k + 2).Prime then (k + 2) :: S else S) →
      ∀ r, r.Prime → r ≤ k + 2 →
        ((if (k + 2).Prime then Function.update h (k + 2) false else h) r = false ↔ Sg.contains r = true) := by
    intro k h S Sg hS hSg r hr hle
    rw [hSg]
    by_cases hpr : (k + 2).Prime
    · rw [if_pos hpr, if_pos hpr]
      by_cases he : r = k + 2
      · subst he; simp
      · rw [Function.update_of_ne he, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons]
        simpa [List.contains_eq_mem, he] using hS r hr (by omega)
    · rw [if_neg hpr, if_neg hpr]
      have hlt : r ≤ k + 1 := by
        by_contra hc; have he : r = k + 2 := by omega
        exact hpr (he ▸ hr)
      exact hS r hr hlt
  have hst : ∀ (k : ℕ) (h : ℕ → Bool) (S Sg : List ℕ),
      state k = some h →
      (∀ r, r.Prime → r ≤ k + 1 → (h r = false ↔ S.contains r = true)) →
      Sg = (if (k + 2).Prime then (k + 2) :: S else S) →
      k + 2 ≤ 24 →
      chk Sg (k + 2) = true →
      ∃ h', state (k + 1) = some h' ∧ ∀ r, r.Prime → r ≤ k + 2 → (h' r = false ↔ Sg.contains r = true) := by
    intro k h S Sg hsk hS hSg hle24 hck
    have hSg' := hbal_step k h S Sg hS hSg
    exact ⟨if (k + 2).Prime then Function.update h (k + 2) false else h,
      state_step_eq hsk rfl ((hones_eq _ Sg _ hle24 hSg').mpr hck), hSg'⟩
  have hfl : ∀ (k p : ℕ) (h : ℕ → Bool) (S Sg Sn : List ℕ),
      state k = some h →
      (∀ r, r.Prime → r ≤ k + 1 → (h r = false ↔ S.contains r = true)) →
      Sg = (if (k + 2).Prime then (k + 2) :: S else S) →
      Sn = tog Sg p →
      k + 2 ≤ 24 →
      Sg.Nodup →
      chk Sg (k + 2) = false →
      p.Prime → p ≤ k + 2 →
      chk Sn (k + 2) = true →
      (∀ r ∈ List.range (k + 2 + 1), p < r → r.Prime → chk (tog Sg r) (k + 2) = false) →
      ∃ h', state (k + 1) = some h' ∧ ∀ r, r.Prime → r ≤ k + 2 → (h' r = false ↔ Sn.contains r = true) := by
    intro k p h S Sg Sn hsk hS hSg hSn hle24 hnd hnb hp hple hbp hmax
    let g := if (k + 2).Prime then Function.update h (k + 2) false else h
    have hSg' := hbal_step k h S Sg hS hSg
    have hnb' : ¬ S_oeis_a351386.Balanced g (k + 2) := by
      rw [hones_eq g Sg _ hle24 hSg', hnb]; decide
    have hSn' : ∀ r, r.Prime → r ≤ k + 2 → (S_oeis_a351386.flip g p r = false ↔ Sn.contains r = true) := by
      rw [hSn]; exact hS_tog g Sg _ p hnd hSg'
    have hbp' : S_oeis_a351386.Balanced (S_oeis_a351386.flip g p) (k + 2) := (hones_eq _ Sn _ hle24 hSn').mpr hbp
    have hmax' : ∀ r, p < r → r ≤ k + 2 → r.Prime → ¬ S_oeis_a351386.Balanced (S_oeis_a351386.flip g r) (k + 2) := by
      intro r hpr hle hr
      rw [hones_eq _ (tog Sg r) _ hle24 (hS_tog g Sg _ r hnd hSg'),
        hmax r (List.mem_range.mpr (by omega)) hpr hr]; decide
    exact ⟨S_oeis_a351386.flip g p, state_step_flip hsk rfl hnb' hp hple hbp' hmax', hSn'⟩
  have hstep23 : ∃ f', state 23 = some f' ∧ ∀ r, r.Prime → r ≤ 24 →
      (f' r = false ↔ ([23, 19, 11, 13, 7, 5, 3, 2] : List ℕ).contains r = true) := by
    let f0 : ℕ → Bool := fun _ => true
    have h0 : state 0 = some f0 := rfl
    have s0 : ∀ r, r.Prime → r ≤ 1 → (f0 r = false ↔ ([] : List ℕ).contains r = true) := by
      intro r hr hle; exact absurd hle (not_le_of_gt hr.one_lt)
    obtain ⟨f1, h1, s1⟩ := hst 0 f0 [] [2] h0 s0 (by decide) (by omega) (by decide)
    obtain ⟨f2, h2, s2⟩ := hst 1 f1 [2] [3, 2] h1 s1 (by decide) (by omega) (by decide)
    obtain ⟨f3, h3, s3⟩ := hst 2 f2 [3, 2] [3, 2] h2 s2 (by decide) (by omega) (by decide)
    obtain ⟨f4, h4, s4⟩ := hst 3 f3 [3, 2] [5, 3, 2] h3 s3 (by decide) (by omega) (by decide)
    obtain ⟨f5, h5, s5⟩ := hst 4 f4 [5, 3, 2] [5, 3, 2] h4 s4 (by decide) (by omega) (by decide)
    obtain ⟨f6, h6, s6⟩ := hst 5 f5 [5, 3, 2] [7, 5, 3, 2] h5 s5 (by decide) (by omega) (by decide)
    obtain ⟨f7, h7, s7⟩ := hfl 6 7 f6 [7, 5, 3, 2] [7, 5, 3, 2] [5, 3, 2] h6 s6 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f8, h8, s8⟩ := hst 7 f7 [5, 3, 2] [5, 3, 2] h7 s7 (by decide) (by omega) (by decide)
    obtain ⟨f9, h9, s9⟩ := hfl 8 7 f8 [5, 3, 2] [5, 3, 2] [7, 5, 3, 2] h8 s8 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f10, h10, s10⟩ := hst 9 f9 [7, 5, 3, 2] [11, 7, 5, 3, 2] h9 s9 (by decide) (by omega) (by decide)
    obtain ⟨f11, h11, s11⟩ := hfl 10 11 f10 [11, 7, 5, 3, 2] [11, 7, 5, 3, 2] [7, 5, 3, 2] h10 s10 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f12, h12, s12⟩ := hst 11 f11 [7, 5, 3, 2] [13, 7, 5, 3, 2] h11 s11 (by decide) (by omega) (by decide)
    obtain ⟨f13, h13, s13⟩ := hst 12 f12 [13, 7, 5, 3, 2] [13, 7, 5, 3, 2] h12 s12 (by decide) (by omega) (by decide)
    obtain ⟨f14, h14, s14⟩ := hst 13 f13 [13, 7, 5, 3, 2] [13, 7, 5, 3, 2] h13 s13 (by decide) (by omega) (by decide)
    obtain ⟨f15, h15, s15⟩ := hfl 14 11 f14 [13, 7, 5, 3, 2] [13, 7, 5, 3, 2] [11, 13, 7, 5, 3, 2] h14 s14 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f16, h16, s16⟩ := hst 15 f15 [11, 13, 7, 5, 3, 2] [17, 11, 13, 7, 5, 3, 2] h15 s15 (by decide) (by omega) (by decide)
    obtain ⟨f17, h17, s17⟩ := hfl 16 17 f16 [17, 11, 13, 7, 5, 3, 2] [17, 11, 13, 7, 5, 3, 2] [11, 13, 7, 5, 3, 2] h16 s16 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f18, h18, s18⟩ := hst 17 f17 [11, 13, 7, 5, 3, 2] [19, 11, 13, 7, 5, 3, 2] h17 s17 (by decide) (by omega) (by decide)
    obtain ⟨f19, h19, s19⟩ := hfl 18 19 f18 [19, 11, 13, 7, 5, 3, 2] [19, 11, 13, 7, 5, 3, 2] [11, 13, 7, 5, 3, 2] h18 s18 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f20, h20, s20⟩ := hst 19 f19 [11, 13, 7, 5, 3, 2] [11, 13, 7, 5, 3, 2] h19 s19 (by decide) (by omega) (by decide)
    obtain ⟨f21, h21, s21⟩ := hfl 20 19 f20 [11, 13, 7, 5, 3, 2] [11, 13, 7, 5, 3, 2] [19, 11, 13, 7, 5, 3, 2] h20 s20 (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨f22, h22, s22⟩ := hst 21 f21 [19, 11, 13, 7, 5, 3, 2] [23, 19, 11, 13, 7, 5, 3, 2] h21 s21 (by decide) (by omega) (by decide)
    obtain ⟨f23, h23, s23⟩ := hst 22 f22 [23, 19, 11, 13, 7, 5, 3, 2] [23, 19, 11, 13, 7, 5, 3, 2] h22 s22 (by decide) (by omega) (by decide)
    exact ⟨f23, h23, s23⟩
  obtain ⟨f', hf', hS'⟩ := hstep23
  have heq : f = f' := Option.some.inj (hf.symm.trans hf')
  subst heq
  exact ⟨(hS' 2 (by decide) (by omega)).mpr (by decide),
    (hS' 3 (by decide) (by omega)).mpr (by decide),
    (hS' 5 (by decide) (by omega)).mpr (by decide),
    (hS' 7 (by decide) (by omega)).mpr (by decide),
    (hS' 11 (by decide) (by omega)).mpr (by decide)⟩

/-! ### Part 2: Exact 96-term `L = 27720` Chebyshev identity -/

set_option maxRecDepth 2000 in
private theorem agg_delta_eq_gcd (k : ℕ) :
    ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl
      (fun acc p => acc + if p.1 ∣ k then p.2 else 0) 0 = (if Nat.gcd k 27720 ≤ 198 then (if Nat.gcd k 27720 ≤ 40 then (if Nat.gcd k 27720 ≤ 11 then (if Nat.gcd k 27720 ≤ 5 then (if Nat.gcd k 27720 ≤ 2 then (if Nat.gcd k 27720 ≤ 1 then (if Nat.gcd k 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd k 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 3 then (if Nat.gcd k 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 4 then (if Nat.gcd k 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd k 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 8 then (if Nat.gcd k 27720 ≤ 6 then (if Nat.gcd k 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 7 then (if Nat.gcd k 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd k 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 9 then (if Nat.gcd k 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 10 then (if Nat.gcd k 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd k 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd k 27720 ≤ 22 then (if Nat.gcd k 27720 ≤ 14 then (if Nat.gcd k 27720 ≤ 12 then (if Nat.gcd k 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd k 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 18 then (if Nat.gcd k 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 21 then (if Nat.gcd k 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd k 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 33 then (if Nat.gcd k 27720 ≤ 28 then (if Nat.gcd k 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 30 then (if Nat.gcd k 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd k 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 35 then (if Nat.gcd k 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 36 then (if Nat.gcd k 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd k 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd k 27720 ≤ 99 then (if Nat.gcd k 27720 ≤ 63 then (if Nat.gcd k 27720 ≤ 45 then (if Nat.gcd k 27720 ≤ 42 then (if Nat.gcd k 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd k 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 55 then (if Nat.gcd k 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 60 then (if Nat.gcd k 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd k 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 72 then (if Nat.gcd k 27720 ≤ 66 then (if Nat.gcd k 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 70 then (if Nat.gcd k 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd k 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 77 then (if Nat.gcd k 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 90 then (if Nat.gcd k 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd k 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd k 27720 ≤ 132 then (if Nat.gcd k 27720 ≤ 110 then (if Nat.gcd k 27720 ≤ 105 then (if Nat.gcd k 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd k 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 120 then (if Nat.gcd k 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 126 then (if Nat.gcd k 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd k 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 165 then (if Nat.gcd k 27720 ≤ 140 then (if Nat.gcd k 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 154 then (if Nat.gcd k 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd k 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 168 then (if Nat.gcd k 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 180 then (if Nat.gcd k 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd k 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd k 27720 ≤ 770 then (if Nat.gcd k 27720 ≤ 385 then (if Nat.gcd k 27720 ≤ 264 then (if Nat.gcd k 27720 ≤ 220 then (if Nat.gcd k 27720 ≤ 210 then (if Nat.gcd k 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd k 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 231 then (if Nat.gcd k 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 252 then (if Nat.gcd k 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd k 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 315 then (if Nat.gcd k 27720 ≤ 280 then (if Nat.gcd k 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 308 then (if Nat.gcd k 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd k 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 330 then (if Nat.gcd k 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 360 then (if Nat.gcd k 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd k 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd k 27720 ≤ 495 then (if Nat.gcd k 27720 ≤ 420 then (if Nat.gcd k 27720 ≤ 396 then (if Nat.gcd k 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd k 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 440 then (if Nat.gcd k 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 462 then (if Nat.gcd k 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd k 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 630 then (if Nat.gcd k 27720 ≤ 504 then (if Nat.gcd k 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 616 then (if Nat.gcd k 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd k 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 660 then (if Nat.gcd k 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 693 then (if Nat.gcd k 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd k 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd k 27720 ≤ 1980 then (if Nat.gcd k 27720 ≤ 1155 then (if Nat.gcd k 27720 ≤ 840 then (if Nat.gcd k 27720 ≤ 792 then (if Nat.gcd k 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd k 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd k 27720 ≤ 924 then (if Nat.gcd k 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 990 then (if Nat.gcd k 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd k 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 1386 then (if Nat.gcd k 27720 ≤ 1260 then (if Nat.gcd k 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 1320 then (if Nat.gcd k 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd k 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 1540 then (if Nat.gcd k 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 1848 then (if Nat.gcd k 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd k 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd k 27720 ≤ 3960 then (if Nat.gcd k 27720 ≤ 2772 then (if Nat.gcd k 27720 ≤ 2310 then (if Nat.gcd k 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 2520 then (if Nat.gcd k 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd k 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 3080 then (if Nat.gcd k 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 3465 then (if Nat.gcd k 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd k 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd k 27720 ≤ 6930 then (if Nat.gcd k 27720 ≤ 4620 then (if Nat.gcd k 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 5544 then (if Nat.gcd k 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd k 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd k 27720 ≤ 9240 then (if Nat.gcd k 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd k 27720 ≤ 13860 then (if Nat.gcd k 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd k 27720 = 27720 then (5313 : ℤ) else 0)))))))) := by
  have hdvd : ∀ d : ℕ, d ∣ 27720 → (d ∣ k ↔ d ∣ Nat.gcd k 27720) := fun d hd => by
    rw [Nat.dvd_gcd_iff]; exact ⟨fun h => ⟨h, hd⟩, fun h => h.1⟩
  have hfold : ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl
      (fun acc p => acc + if p.1 ∣ k then p.2 else 0) 0 =
      ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl
      (fun acc p => acc + if p.1 ∣ Nat.gcd k 27720 then p.2 else 0) 0 := by
    have hall : ∀ p ∈ ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)), p.1 ∣ 27720 := by decide
    have hgen : ∀ (l : List (ℕ × ℤ)) (acc : ℤ), (∀ p ∈ l, p.1 ∣ 27720) →
        l.foldl (fun a p => a + if p.1 ∣ k then p.2 else 0) acc =
        l.foldl (fun a p => a + if p.1 ∣ Nat.gcd k 27720 then p.2 else 0) acc := by
      intro l; induction l with
      | nil => intros; rfl
      | cons p t ih =>
        intro acc hl
        simp only [List.foldl_cons]
        have hif : (if p.1 ∣ k then p.2 else 0) = (if p.1 ∣ Nat.gcd k 27720 then p.2 else 0) := by
          simp only [hdvd p.1 (hl p List.mem_cons_self)]
        rw [hif]
        exact ih _ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact hgen _ 0 hall
  rw [hfold]
  have hgd : Nat.gcd k 27720 ∣ 27720 := Nat.gcd_dvd_right k 27720
  have hcheck : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ).all (fun g =>
      decide (([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl (fun acc p => acc + if p.1 ∣ g then p.2 else 0) 0 = (if g ≤ 198 then (if g ≤ 40 then (if g ≤ 11 then (if g ≤ 5 then (if g ≤ 2 then (if g ≤ 1 then (if g = 1 then (40 : ℤ) else 0) else (if g = 2 then (-40 : ℤ) else 0)) else (if g ≤ 3 then (if g = 3 then (-67 : ℤ) else 0) else (if g ≤ 4 then (if g = 4 then (67 : ℤ) else 0) else (if g = 5 then (-69 : ℤ) else 0)))) else (if g ≤ 8 then (if g ≤ 6 then (if g = 6 then (69 : ℤ) else 0) else (if g ≤ 7 then (if g = 7 then (-71 : ℤ) else 0) else (if g = 8 then (-72 : ℤ) else 0))) else (if g ≤ 9 then (if g = 9 then (70 : ℤ) else 0) else (if g ≤ 10 then (if g = 10 then (72 : ℤ) else 0) else (if g = 11 then (-73 : ℤ) else 0))))) else (if g ≤ 22 then (if g ≤ 14 then (if g ≤ 12 then (if g = 12 then (-74 : ℤ) else 0) else (if g = 14 then (107 : ℤ) else 0)) else (if g ≤ 18 then (if g = 18 then (-8 : ℤ) else 0) else (if g ≤ 21 then (if g = 21 then (-1 : ℤ) else 0) else (if g = 22 then (-40 : ℤ) else 0)))) else (if g ≤ 33 then (if g ≤ 28 then (if g = 28 then (-2 : ℤ) else 0) else (if g ≤ 30 then (if g = 30 then (-40 : ℤ) else 0) else (if g = 33 then (72 : ℤ) else 0))) else (if g ≤ 35 then (if g = 35 then (8 : ℤ) else 0) else (if g ≤ 36 then (if g = 36 then (-8 : ℤ) else 0) else (if g = 40 then (1 : ℤ) else 0)))))) else (if g ≤ 99 then (if g ≤ 63 then (if g ≤ 45 then (if g ≤ 42 then (if g = 42 then (25 : ℤ) else 0) else (if g = 45 then (-42 : ℤ) else 0)) else (if g ≤ 55 then (if g = 55 then (8 : ℤ) else 0) else (if g ≤ 60 then (if g = 60 then (27 : ℤ) else 0) else (if g = 63 then (-1 : ℤ) else 0)))) else (if g ≤ 72 then (if g ≤ 66 then (if g = 66 then (74 : ℤ) else 0) else (if g ≤ 70 then (if g = 70 then (27 : ℤ) else 0) else (if g = 72 then (-67 : ℤ) else 0))) else (if g ≤ 77 then (if g = 77 then (-181 : ℤ) else 0) else (if g ≤ 90 then (if g = 90 then (135 : ℤ) else 0) else (if g = 99 then (-117 : ℤ) else 0))))) else (if g ≤ 132 then (if g ≤ 110 then (if g ≤ 105 then (if g = 105 then (40 : ℤ) else 0) else (if g = 110 then (-111 : ℤ) else 0)) else (if g ≤ 120 then (if g = 120 then (111 : ℤ) else 0) else (if g ≤ 126 then (if g = 126 then (142 : ℤ) else 0) else (if g = 132 then (26 : ℤ) else 0)))) else (if g ≤ 165 then (if g ≤ 140 then (if g = 140 then (75 : ℤ) else 0) else (if g ≤ 154 then (if g = 154 then (250 : ℤ) else 0) else (if g = 165 then (-191 : ℤ) else 0))) else (if g ≤ 168 then (if g = 168 then (6 : ℤ) else 0) else (if g ≤ 180 then (if g = 180 then (-88 : ℤ) else 0) else (if g = 198 then (-40 : ℤ) else 0))))))) else (if g ≤ 770 then (if g ≤ 385 then (if g ≤ 264 then (if g ≤ 220 then (if g ≤ 210 then (if g = 210 then (329 : ℤ) else 0) else (if g = 220 then (181 : ℤ) else 0)) else (if g ≤ 231 then (if g = 231 then (-311 : ℤ) else 0) else (if g ≤ 252 then (if g = 252 then (27 : ℤ) else 0) else (if g = 264 then (-179 : ℤ) else 0)))) else (if g ≤ 315 then (if g ≤ 280 then (if g = 280 then (-108 : ℤ) else 0) else (if g ≤ 308 then (if g = 308 then (252 : ℤ) else 0) else (if g = 315 then (35 : ℤ) else 0))) else (if g ≤ 330 then (if g = 330 then (149 : ℤ) else 0) else (if g ≤ 360 then (if g = 360 then (-51 : ℤ) else 0) else (if g = 385 then (-46 : ℤ) else 0))))) else (if g ≤ 495 then (if g ≤ 420 then (if g ≤ 396 then (if g = 396 then (-83 : ℤ) else 0) else (if g = 420 then (-188 : ℤ) else 0)) else (if g ≤ 440 then (if g = 440 then (-1 : ℤ) else 0) else (if g ≤ 462 then (if g = 462 then (28 : ℤ) else 0) else (if g = 495 then (205 : ℤ) else 0)))) else (if g ≤ 630 then (if g ≤ 504 then (if g = 504 then (191 : ℤ) else 0) else (if g ≤ 616 then (if g = 616 then (238 : ℤ) else 0) else (if g = 630 then (287 : ℤ) else 0))) else (if g ≤ 660 then (if g = 660 then (-12 : ℤ) else 0) else (if g ≤ 693 then (if g = 693 then (100 : ℤ) else 0) else (if g = 770 then (179 : ℤ) else 0)))))) else (if g ≤ 1980 then (if g ≤ 1155 then (if g ≤ 840 then (if g ≤ 792 then (if g = 792 then (-122 : ℤ) else 0) else (if g = 840 then (283 : ℤ) else 0)) else (if g ≤ 924 then (if g = 924 then (-146 : ℤ) else 0) else (if g ≤ 990 then (if g = 990 then (-350 : ℤ) else 0) else (if g = 1155 then (-4 : ℤ) else 0)))) else (if g ≤ 1386 then (if g ≤ 1260 then (if g = 1260 then (-239 : ℤ) else 0) else (if g ≤ 1320 then (if g = 1320 then (132 : ℤ) else 0) else (if g = 1386 then (246 : ℤ) else 0))) else (if g ≤ 1540 then (if g = 1540 then (-332 : ℤ) else 0) else (if g ≤ 1848 then (if g = 1848 then (688 : ℤ) else 0) else (if g = 1980 then (-301 : ℤ) else 0))))) else (if g ≤ 3960 then (if g ≤ 2772 then (if g ≤ 2310 then (if g = 2310 then (166 : ℤ) else 0) else (if g ≤ 2520 then (if g = 2520 then (143 : ℤ) else 0) else (if g = 2772 then (87 : ℤ) else 0))) else (if g ≤ 3080 then (if g = 3080 then (-286 : ℤ) else 0) else (if g ≤ 3465 then (if g = 3465 then (747 : ℤ) else 0) else (if g = 3960 then (-150 : ℤ) else 0)))) else (if g ≤ 6930 then (if g ≤ 4620 then (if g = 4620 then (-1224 : ℤ) else 0) else (if g ≤ 5544 then (if g = 5544 then (1427 : ℤ) else 0) else (if g = 6930 then (590 : ℤ) else 0))) else (if g ≤ 9240 then (if g = 9240 then (731 : ℤ) else 0) else (if g ≤ 13860 then (if g = 13860 then (-189 : ℤ) else 0) else (if g = 27720 then (5313 : ℤ) else 0)))))))))) = true := by
    decide
  have hmem : Nat.gcd k 27720 ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ) := by
    have heq : Nat.divisors 27720 = ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ).toFinset := by
      have hsub : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ).toFinset ⊆ Nat.divisors 27720 := by
        intro x hx
        have hxm : x ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ) := List.mem_toFinset.mp hx
        have hd : ∀ y ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ), y ∣ 27720 := by decide
        exact Nat.mem_divisors.mpr ⟨hd x hxm, by decide⟩
      have hcard : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ).toFinset.card = (Nat.divisors 27720).card := by
        have hc1 : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720] : List ℕ).toFinset.card = 96 := by decide
        have hc2 : (Nat.divisors 27720).card = 96 := by
          rw [show (27720 : ℕ) = 2 ^ 3 * (3 ^ 2 * (5 * (7 * 11))) by norm_num]
          rw [Nat.Coprime.card_divisors_mul (by norm_num),
              Nat.Coprime.card_divisors_mul (by norm_num),
              Nat.Coprime.card_divisors_mul (by norm_num),
              Nat.Coprime.card_divisors_mul (by norm_num)]
          rw [Nat.divisors_prime_pow (by norm_num),
              Nat.divisors_prime_pow (by norm_num),
              Nat.Prime.divisors (by norm_num),
              Nat.Prime.divisors (by norm_num),
              Nat.Prime.divisors (by norm_num)]
          simp
        rw [hc1, hc2]
      exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
    have hthis : Nat.gcd k 27720 ∈ Nat.divisors 27720 := Nat.mem_divisors.mpr ⟨hgd, by decide⟩
    rw [heq] at hthis
    exact List.mem_toFinset.mp hthis
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hcheck _ hmem)

private theorem chunks_ok_0 :
    ([(10, 13, (-277 : ℤ), (147 : ℤ), (-1229 : ℤ)), (10, 1037, (-336 : ℤ), (339 : ℤ), (-1143 : ℤ)), (10, 2061, (-1589 : ℤ), (556 : ℤ), (-1589 : ℤ)), (10, 3085, (1571 : ℤ), (2037 : ℤ), (-941 : ℤ)), (10, 4109, (-2343 : ℤ), (407 : ℤ), (-2514 : ℤ)), (10, 5133, (1364 : ℤ), (2650 : ℤ), (-322 : ℤ)), (10, 6157, (-528 : ℤ), (1213 : ℤ), (-539 : ℤ)), (10, 7181, (435 : ℤ), (1649 : ℤ), (-682 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)).all
      (fun t => decide (Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun a : ℕ => (fun d : ℤ => (d, d, d)) (if Nat.gcd a 27720 ≤ 198 then (if Nat.gcd a 27720 ≤ 40 then (if Nat.gcd a 27720 ≤ 11 then (if Nat.gcd a 27720 ≤ 5 then (if Nat.gcd a 27720 ≤ 2 then (if Nat.gcd a 27720 ≤ 1 then (if Nat.gcd a 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 3 then (if Nat.gcd a 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 4 then (if Nat.gcd a 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd a 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 8 then (if Nat.gcd a 27720 ≤ 6 then (if Nat.gcd a 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 7 then (if Nat.gcd a 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd a 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9 then (if Nat.gcd a 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 10 then (if Nat.gcd a 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd a 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 22 then (if Nat.gcd a 27720 ≤ 14 then (if Nat.gcd a 27720 ≤ 12 then (if Nat.gcd a 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd a 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 18 then (if Nat.gcd a 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 21 then (if Nat.gcd a 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 33 then (if Nat.gcd a 27720 ≤ 28 then (if Nat.gcd a 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 30 then (if Nat.gcd a 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd a 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 35 then (if Nat.gcd a 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 36 then (if Nat.gcd a 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 99 then (if Nat.gcd a 27720 ≤ 63 then (if Nat.gcd a 27720 ≤ 45 then (if Nat.gcd a 27720 ≤ 42 then (if Nat.gcd a 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd a 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 55 then (if Nat.gcd a 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 60 then (if Nat.gcd a 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 72 then (if Nat.gcd a 27720 ≤ 66 then (if Nat.gcd a 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 70 then (if Nat.gcd a 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 77 then (if Nat.gcd a 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 90 then (if Nat.gcd a 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd a 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 132 then (if Nat.gcd a 27720 ≤ 110 then (if Nat.gcd a 27720 ≤ 105 then (if Nat.gcd a 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 120 then (if Nat.gcd a 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 126 then (if Nat.gcd a 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd a 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 165 then (if Nat.gcd a 27720 ≤ 140 then (if Nat.gcd a 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 154 then (if Nat.gcd a 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd a 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 168 then (if Nat.gcd a 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 180 then (if Nat.gcd a 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd a 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd a 27720 ≤ 770 then (if Nat.gcd a 27720 ≤ 385 then (if Nat.gcd a 27720 ≤ 264 then (if Nat.gcd a 27720 ≤ 220 then (if Nat.gcd a 27720 ≤ 210 then (if Nat.gcd a 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd a 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 231 then (if Nat.gcd a 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 252 then (if Nat.gcd a 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 315 then (if Nat.gcd a 27720 ≤ 280 then (if Nat.gcd a 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 308 then (if Nat.gcd a 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd a 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 330 then (if Nat.gcd a 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 360 then (if Nat.gcd a 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd a 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 495 then (if Nat.gcd a 27720 ≤ 420 then (if Nat.gcd a 27720 ≤ 396 then (if Nat.gcd a 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd a 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 440 then (if Nat.gcd a 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 462 then (if Nat.gcd a 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd a 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 630 then (if Nat.gcd a 27720 ≤ 504 then (if Nat.gcd a 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 616 then (if Nat.gcd a 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd a 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 660 then (if Nat.gcd a 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 693 then (if Nat.gcd a 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd a 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 1980 then (if Nat.gcd a 27720 ≤ 1155 then (if Nat.gcd a 27720 ≤ 840 then (if Nat.gcd a 27720 ≤ 792 then (if Nat.gcd a 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd a 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 924 then (if Nat.gcd a 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 990 then (if Nat.gcd a 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd a 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 1386 then (if Nat.gcd a 27720 ≤ 1260 then (if Nat.gcd a 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1320 then (if Nat.gcd a 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd a 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 1540 then (if Nat.gcd a 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1848 then (if Nat.gcd a 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd a 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 3960 then (if Nat.gcd a 27720 ≤ 2772 then (if Nat.gcd a 27720 ≤ 2310 then (if Nat.gcd a 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 2520 then (if Nat.gcd a 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd a 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 3080 then (if Nat.gcd a 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 3465 then (if Nat.gcd a 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd a 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 6930 then (if Nat.gcd a 27720 ≤ 4620 then (if Nat.gcd a 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 5544 then (if Nat.gcd a 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd a 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9240 then (if Nat.gcd a 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 13860 then (if Nat.gcd a 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd a 27720 = 27720 then (5313 : ℤ) else 0)))))))))
        (fun d ih a =>
          (fun r1 r2 : ℤ × ℤ × ℤ =>
            (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
            (ih a) (ih (a + 2 ^ d))) t.1 t.2.1 = (t.2.2.1, t.2.2.2.1, t.2.2.2.2))) = true := by
  decide

private theorem chunks_ok_1 :
    ([(10, 8205, (-255 : ℤ), (1135 : ℤ), (-1323 : ℤ)), (10, 9229, (-510 : ℤ), (1320 : ℤ), (-967 : ℤ)), (10, 10253, (832 : ℤ), (1754 : ℤ), (-1315 : ℤ)), (10, 11277, (-2064 : ℤ), (150 : ℤ), (-2091 : ℤ)), (10, 12301, (902 : ℤ), (1508 : ℤ), (-201 : ℤ)), (10, 13325, (344 : ℤ), (1672 : ℤ), (-1093 : ℤ)), (10, 14349, (1145 : ℤ), (1338 : ℤ), (-371 : ℤ)), (10, 15373, (-1166 : ℤ), (181 : ℤ), (-1880 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)).all
      (fun t => decide (Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun a : ℕ => (fun d : ℤ => (d, d, d)) (if Nat.gcd a 27720 ≤ 198 then (if Nat.gcd a 27720 ≤ 40 then (if Nat.gcd a 27720 ≤ 11 then (if Nat.gcd a 27720 ≤ 5 then (if Nat.gcd a 27720 ≤ 2 then (if Nat.gcd a 27720 ≤ 1 then (if Nat.gcd a 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 3 then (if Nat.gcd a 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 4 then (if Nat.gcd a 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd a 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 8 then (if Nat.gcd a 27720 ≤ 6 then (if Nat.gcd a 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 7 then (if Nat.gcd a 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd a 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9 then (if Nat.gcd a 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 10 then (if Nat.gcd a 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd a 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 22 then (if Nat.gcd a 27720 ≤ 14 then (if Nat.gcd a 27720 ≤ 12 then (if Nat.gcd a 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd a 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 18 then (if Nat.gcd a 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 21 then (if Nat.gcd a 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 33 then (if Nat.gcd a 27720 ≤ 28 then (if Nat.gcd a 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 30 then (if Nat.gcd a 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd a 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 35 then (if Nat.gcd a 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 36 then (if Nat.gcd a 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 99 then (if Nat.gcd a 27720 ≤ 63 then (if Nat.gcd a 27720 ≤ 45 then (if Nat.gcd a 27720 ≤ 42 then (if Nat.gcd a 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd a 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 55 then (if Nat.gcd a 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 60 then (if Nat.gcd a 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 72 then (if Nat.gcd a 27720 ≤ 66 then (if Nat.gcd a 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 70 then (if Nat.gcd a 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 77 then (if Nat.gcd a 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 90 then (if Nat.gcd a 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd a 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 132 then (if Nat.gcd a 27720 ≤ 110 then (if Nat.gcd a 27720 ≤ 105 then (if Nat.gcd a 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 120 then (if Nat.gcd a 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 126 then (if Nat.gcd a 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd a 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 165 then (if Nat.gcd a 27720 ≤ 140 then (if Nat.gcd a 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 154 then (if Nat.gcd a 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd a 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 168 then (if Nat.gcd a 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 180 then (if Nat.gcd a 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd a 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd a 27720 ≤ 770 then (if Nat.gcd a 27720 ≤ 385 then (if Nat.gcd a 27720 ≤ 264 then (if Nat.gcd a 27720 ≤ 220 then (if Nat.gcd a 27720 ≤ 210 then (if Nat.gcd a 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd a 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 231 then (if Nat.gcd a 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 252 then (if Nat.gcd a 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 315 then (if Nat.gcd a 27720 ≤ 280 then (if Nat.gcd a 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 308 then (if Nat.gcd a 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd a 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 330 then (if Nat.gcd a 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 360 then (if Nat.gcd a 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd a 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 495 then (if Nat.gcd a 27720 ≤ 420 then (if Nat.gcd a 27720 ≤ 396 then (if Nat.gcd a 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd a 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 440 then (if Nat.gcd a 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 462 then (if Nat.gcd a 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd a 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 630 then (if Nat.gcd a 27720 ≤ 504 then (if Nat.gcd a 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 616 then (if Nat.gcd a 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd a 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 660 then (if Nat.gcd a 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 693 then (if Nat.gcd a 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd a 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 1980 then (if Nat.gcd a 27720 ≤ 1155 then (if Nat.gcd a 27720 ≤ 840 then (if Nat.gcd a 27720 ≤ 792 then (if Nat.gcd a 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd a 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 924 then (if Nat.gcd a 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 990 then (if Nat.gcd a 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd a 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 1386 then (if Nat.gcd a 27720 ≤ 1260 then (if Nat.gcd a 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1320 then (if Nat.gcd a 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd a 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 1540 then (if Nat.gcd a 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1848 then (if Nat.gcd a 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd a 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 3960 then (if Nat.gcd a 27720 ≤ 2772 then (if Nat.gcd a 27720 ≤ 2310 then (if Nat.gcd a 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 2520 then (if Nat.gcd a 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd a 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 3080 then (if Nat.gcd a 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 3465 then (if Nat.gcd a 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd a 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 6930 then (if Nat.gcd a 27720 ≤ 4620 then (if Nat.gcd a 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 5544 then (if Nat.gcd a 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd a 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9240 then (if Nat.gcd a 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 13860 then (if Nat.gcd a 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd a 27720 = 27720 then (5313 : ℤ) else 0)))))))))
        (fun d ih a =>
          (fun r1 r2 : ℤ × ℤ × ℤ =>
            (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
            (ih a) (ih (a + 2 ^ d))) t.1 t.2.1 = (t.2.2.1, t.2.2.2.1, t.2.2.2.2))) = true := by
  decide

private theorem chunks_ok_2 :
    ([(10, 16397, (-114 : ℤ), (1241 : ℤ), (-1828 : ℤ)), (10, 17421, (-1059 : ℤ), (497 : ℤ), (-1790 : ℤ)), (10, 18445, (239 : ℤ), (1657 : ℤ), (-801 : ℤ)), (10, 19469, (795 : ℤ), (1212 : ℤ), (-1119 : ℤ)), (10, 20493, (-1019 : ℤ), (-117 : ℤ), (-2006 : ℤ)), (10, 21517, (1763 : ℤ), (1870 : ℤ), (-1060 : ℤ)), (10, 22541, (-2258 : ℤ), (149 : ℤ), (-2923 : ℤ)), (10, 23565, (1428 : ℤ), (2254 : ℤ), (-724 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)).all
      (fun t => decide (Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun a : ℕ => (fun d : ℤ => (d, d, d)) (if Nat.gcd a 27720 ≤ 198 then (if Nat.gcd a 27720 ≤ 40 then (if Nat.gcd a 27720 ≤ 11 then (if Nat.gcd a 27720 ≤ 5 then (if Nat.gcd a 27720 ≤ 2 then (if Nat.gcd a 27720 ≤ 1 then (if Nat.gcd a 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 3 then (if Nat.gcd a 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 4 then (if Nat.gcd a 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd a 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 8 then (if Nat.gcd a 27720 ≤ 6 then (if Nat.gcd a 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 7 then (if Nat.gcd a 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd a 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9 then (if Nat.gcd a 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 10 then (if Nat.gcd a 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd a 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 22 then (if Nat.gcd a 27720 ≤ 14 then (if Nat.gcd a 27720 ≤ 12 then (if Nat.gcd a 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd a 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 18 then (if Nat.gcd a 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 21 then (if Nat.gcd a 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 33 then (if Nat.gcd a 27720 ≤ 28 then (if Nat.gcd a 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 30 then (if Nat.gcd a 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd a 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 35 then (if Nat.gcd a 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 36 then (if Nat.gcd a 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 99 then (if Nat.gcd a 27720 ≤ 63 then (if Nat.gcd a 27720 ≤ 45 then (if Nat.gcd a 27720 ≤ 42 then (if Nat.gcd a 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd a 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 55 then (if Nat.gcd a 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 60 then (if Nat.gcd a 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 72 then (if Nat.gcd a 27720 ≤ 66 then (if Nat.gcd a 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 70 then (if Nat.gcd a 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 77 then (if Nat.gcd a 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 90 then (if Nat.gcd a 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd a 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 132 then (if Nat.gcd a 27720 ≤ 110 then (if Nat.gcd a 27720 ≤ 105 then (if Nat.gcd a 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 120 then (if Nat.gcd a 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 126 then (if Nat.gcd a 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd a 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 165 then (if Nat.gcd a 27720 ≤ 140 then (if Nat.gcd a 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 154 then (if Nat.gcd a 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd a 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 168 then (if Nat.gcd a 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 180 then (if Nat.gcd a 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd a 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd a 27720 ≤ 770 then (if Nat.gcd a 27720 ≤ 385 then (if Nat.gcd a 27720 ≤ 264 then (if Nat.gcd a 27720 ≤ 220 then (if Nat.gcd a 27720 ≤ 210 then (if Nat.gcd a 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd a 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 231 then (if Nat.gcd a 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 252 then (if Nat.gcd a 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 315 then (if Nat.gcd a 27720 ≤ 280 then (if Nat.gcd a 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 308 then (if Nat.gcd a 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd a 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 330 then (if Nat.gcd a 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 360 then (if Nat.gcd a 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd a 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 495 then (if Nat.gcd a 27720 ≤ 420 then (if Nat.gcd a 27720 ≤ 396 then (if Nat.gcd a 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd a 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 440 then (if Nat.gcd a 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 462 then (if Nat.gcd a 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd a 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 630 then (if Nat.gcd a 27720 ≤ 504 then (if Nat.gcd a 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 616 then (if Nat.gcd a 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd a 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 660 then (if Nat.gcd a 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 693 then (if Nat.gcd a 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd a 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 1980 then (if Nat.gcd a 27720 ≤ 1155 then (if Nat.gcd a 27720 ≤ 840 then (if Nat.gcd a 27720 ≤ 792 then (if Nat.gcd a 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd a 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 924 then (if Nat.gcd a 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 990 then (if Nat.gcd a 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd a 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 1386 then (if Nat.gcd a 27720 ≤ 1260 then (if Nat.gcd a 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1320 then (if Nat.gcd a 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd a 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 1540 then (if Nat.gcd a 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1848 then (if Nat.gcd a 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd a 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 3960 then (if Nat.gcd a 27720 ≤ 2772 then (if Nat.gcd a 27720 ≤ 2310 then (if Nat.gcd a 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 2520 then (if Nat.gcd a 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd a 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 3080 then (if Nat.gcd a 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 3465 then (if Nat.gcd a 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd a 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 6930 then (if Nat.gcd a 27720 ≤ 4620 then (if Nat.gcd a 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 5544 then (if Nat.gcd a 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd a 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9240 then (if Nat.gcd a 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 13860 then (if Nat.gcd a 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd a 27720 = 27720 then (5313 : ℤ) else 0)))))))))
        (fun d ih a =>
          (fun r1 r2 : ℤ × ℤ × ℤ =>
            (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
            (ih a) (ih (a + 2 ^ d))) t.1 t.2.1 = (t.2.2.1, t.2.2.2.1, t.2.2.2.2))) = true := by
  decide

private theorem chunks_ok_3 :
    ([(10, 24589, (-1305 : ℤ), (447 : ℤ), (-2260 : ℤ)), (10, 25613, (-744 : ℤ), (408 : ℤ), (-1069 : ℤ)), (10, 26637, (-344 : ℤ), (961 : ℤ), (-411 : ℤ)), (5, 27661, (-31 : ℤ), (45 : ℤ), (-69 : ℤ)), (4, 27693, (33 : ℤ), (107 : ℤ), (-40 : ℤ)), (3, 27709, (-7 : ℤ), (69 : ℤ), (-74 : ℤ)), (2, 27717, (5246 : ℤ), (5246 : ℤ), (-107 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)).all
      (fun t => decide (Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun a : ℕ => (fun d : ℤ => (d, d, d)) (if Nat.gcd a 27720 ≤ 198 then (if Nat.gcd a 27720 ≤ 40 then (if Nat.gcd a 27720 ≤ 11 then (if Nat.gcd a 27720 ≤ 5 then (if Nat.gcd a 27720 ≤ 2 then (if Nat.gcd a 27720 ≤ 1 then (if Nat.gcd a 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 3 then (if Nat.gcd a 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 4 then (if Nat.gcd a 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd a 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 8 then (if Nat.gcd a 27720 ≤ 6 then (if Nat.gcd a 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 7 then (if Nat.gcd a 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd a 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9 then (if Nat.gcd a 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 10 then (if Nat.gcd a 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd a 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 22 then (if Nat.gcd a 27720 ≤ 14 then (if Nat.gcd a 27720 ≤ 12 then (if Nat.gcd a 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd a 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 18 then (if Nat.gcd a 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 21 then (if Nat.gcd a 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 33 then (if Nat.gcd a 27720 ≤ 28 then (if Nat.gcd a 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 30 then (if Nat.gcd a 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd a 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 35 then (if Nat.gcd a 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 36 then (if Nat.gcd a 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd a 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 99 then (if Nat.gcd a 27720 ≤ 63 then (if Nat.gcd a 27720 ≤ 45 then (if Nat.gcd a 27720 ≤ 42 then (if Nat.gcd a 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd a 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 55 then (if Nat.gcd a 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 60 then (if Nat.gcd a 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 72 then (if Nat.gcd a 27720 ≤ 66 then (if Nat.gcd a 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 70 then (if Nat.gcd a 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 77 then (if Nat.gcd a 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 90 then (if Nat.gcd a 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd a 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 132 then (if Nat.gcd a 27720 ≤ 110 then (if Nat.gcd a 27720 ≤ 105 then (if Nat.gcd a 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd a 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 120 then (if Nat.gcd a 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 126 then (if Nat.gcd a 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd a 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 165 then (if Nat.gcd a 27720 ≤ 140 then (if Nat.gcd a 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 154 then (if Nat.gcd a 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd a 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 168 then (if Nat.gcd a 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 180 then (if Nat.gcd a 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd a 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd a 27720 ≤ 770 then (if Nat.gcd a 27720 ≤ 385 then (if Nat.gcd a 27720 ≤ 264 then (if Nat.gcd a 27720 ≤ 220 then (if Nat.gcd a 27720 ≤ 210 then (if Nat.gcd a 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd a 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 231 then (if Nat.gcd a 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 252 then (if Nat.gcd a 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd a 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 315 then (if Nat.gcd a 27720 ≤ 280 then (if Nat.gcd a 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 308 then (if Nat.gcd a 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd a 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 330 then (if Nat.gcd a 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 360 then (if Nat.gcd a 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd a 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 495 then (if Nat.gcd a 27720 ≤ 420 then (if Nat.gcd a 27720 ≤ 396 then (if Nat.gcd a 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd a 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 440 then (if Nat.gcd a 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 462 then (if Nat.gcd a 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd a 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 630 then (if Nat.gcd a 27720 ≤ 504 then (if Nat.gcd a 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 616 then (if Nat.gcd a 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd a 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 660 then (if Nat.gcd a 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 693 then (if Nat.gcd a 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd a 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd a 27720 ≤ 1980 then (if Nat.gcd a 27720 ≤ 1155 then (if Nat.gcd a 27720 ≤ 840 then (if Nat.gcd a 27720 ≤ 792 then (if Nat.gcd a 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd a 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd a 27720 ≤ 924 then (if Nat.gcd a 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 990 then (if Nat.gcd a 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd a 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 1386 then (if Nat.gcd a 27720 ≤ 1260 then (if Nat.gcd a 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1320 then (if Nat.gcd a 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd a 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 1540 then (if Nat.gcd a 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 1848 then (if Nat.gcd a 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd a 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd a 27720 ≤ 3960 then (if Nat.gcd a 27720 ≤ 2772 then (if Nat.gcd a 27720 ≤ 2310 then (if Nat.gcd a 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 2520 then (if Nat.gcd a 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd a 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 3080 then (if Nat.gcd a 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 3465 then (if Nat.gcd a 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd a 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd a 27720 ≤ 6930 then (if Nat.gcd a 27720 ≤ 4620 then (if Nat.gcd a 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 5544 then (if Nat.gcd a 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd a 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd a 27720 ≤ 9240 then (if Nat.gcd a 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd a 27720 ≤ 13860 then (if Nat.gcd a 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd a 27720 = 27720 then (5313 : ℤ) else 0)))))))))
        (fun d ih a =>
          (fun r1 r2 : ℤ × ℤ × ℤ =>
            (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
            (ih a) (ih (a + 2 ^ d))) t.1 t.2.1 = (t.2.2.1, t.2.2.2.1, t.2.2.2.2))) = true := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem cheb_f_bounds (k : ℕ) (_hk : 1 ≤ k) :
    let f (m : ℕ) : ℤ := ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl (fun acc p => acc + p.2 * ((m / p.1 : ℕ) : ℤ)) 0
    f 0 = 0 ∧
    (k % 27720 = 1 → f k = 40) ∧
    (2 ≤ k % 27720 → k % 27720 ≤ 12 →
      f k = match k % 27720 with
        | 2 => 0 | 3 => -67 | 4 => 0 | 5 => -69 | 6 => 0 | 7 => -71
        | 8 => -143 | 9 => -73 | 10 => -1 | 11 => -74 | 12 => -148 | _ => 0) ∧
    (13 ≤ k → k ≤ 27720 → -5353 ≤ f k ∧ f k ≤ 0) ∧
    (-5353 ≤ f k ∧ f k ≤ 40) := by
  intro f
  let delta (j : ℕ) : ℤ := (if Nat.gcd j 27720 ≤ 198 then (if Nat.gcd j 27720 ≤ 40 then (if Nat.gcd j 27720 ≤ 11 then (if Nat.gcd j 27720 ≤ 5 then (if Nat.gcd j 27720 ≤ 2 then (if Nat.gcd j 27720 ≤ 1 then (if Nat.gcd j 27720 = 1 then (40 : ℤ) else 0) else (if Nat.gcd j 27720 = 2 then (-40 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 3 then (if Nat.gcd j 27720 = 3 then (-67 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 4 then (if Nat.gcd j 27720 = 4 then (67 : ℤ) else 0) else (if Nat.gcd j 27720 = 5 then (-69 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 8 then (if Nat.gcd j 27720 ≤ 6 then (if Nat.gcd j 27720 = 6 then (69 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 7 then (if Nat.gcd j 27720 = 7 then (-71 : ℤ) else 0) else (if Nat.gcd j 27720 = 8 then (-72 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 9 then (if Nat.gcd j 27720 = 9 then (70 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 10 then (if Nat.gcd j 27720 = 10 then (72 : ℤ) else 0) else (if Nat.gcd j 27720 = 11 then (-73 : ℤ) else 0))))) else (if Nat.gcd j 27720 ≤ 22 then (if Nat.gcd j 27720 ≤ 14 then (if Nat.gcd j 27720 ≤ 12 then (if Nat.gcd j 27720 = 12 then (-74 : ℤ) else 0) else (if Nat.gcd j 27720 = 14 then (107 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 18 then (if Nat.gcd j 27720 = 18 then (-8 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 21 then (if Nat.gcd j 27720 = 21 then (-1 : ℤ) else 0) else (if Nat.gcd j 27720 = 22 then (-40 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 33 then (if Nat.gcd j 27720 ≤ 28 then (if Nat.gcd j 27720 = 28 then (-2 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 30 then (if Nat.gcd j 27720 = 30 then (-40 : ℤ) else 0) else (if Nat.gcd j 27720 = 33 then (72 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 35 then (if Nat.gcd j 27720 = 35 then (8 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 36 then (if Nat.gcd j 27720 = 36 then (-8 : ℤ) else 0) else (if Nat.gcd j 27720 = 40 then (1 : ℤ) else 0)))))) else (if Nat.gcd j 27720 ≤ 99 then (if Nat.gcd j 27720 ≤ 63 then (if Nat.gcd j 27720 ≤ 45 then (if Nat.gcd j 27720 ≤ 42 then (if Nat.gcd j 27720 = 42 then (25 : ℤ) else 0) else (if Nat.gcd j 27720 = 45 then (-42 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 55 then (if Nat.gcd j 27720 = 55 then (8 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 60 then (if Nat.gcd j 27720 = 60 then (27 : ℤ) else 0) else (if Nat.gcd j 27720 = 63 then (-1 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 72 then (if Nat.gcd j 27720 ≤ 66 then (if Nat.gcd j 27720 = 66 then (74 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 70 then (if Nat.gcd j 27720 = 70 then (27 : ℤ) else 0) else (if Nat.gcd j 27720 = 72 then (-67 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 77 then (if Nat.gcd j 27720 = 77 then (-181 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 90 then (if Nat.gcd j 27720 = 90 then (135 : ℤ) else 0) else (if Nat.gcd j 27720 = 99 then (-117 : ℤ) else 0))))) else (if Nat.gcd j 27720 ≤ 132 then (if Nat.gcd j 27720 ≤ 110 then (if Nat.gcd j 27720 ≤ 105 then (if Nat.gcd j 27720 = 105 then (40 : ℤ) else 0) else (if Nat.gcd j 27720 = 110 then (-111 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 120 then (if Nat.gcd j 27720 = 120 then (111 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 126 then (if Nat.gcd j 27720 = 126 then (142 : ℤ) else 0) else (if Nat.gcd j 27720 = 132 then (26 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 165 then (if Nat.gcd j 27720 ≤ 140 then (if Nat.gcd j 27720 = 140 then (75 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 154 then (if Nat.gcd j 27720 = 154 then (250 : ℤ) else 0) else (if Nat.gcd j 27720 = 165 then (-191 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 168 then (if Nat.gcd j 27720 = 168 then (6 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 180 then (if Nat.gcd j 27720 = 180 then (-88 : ℤ) else 0) else (if Nat.gcd j 27720 = 198 then (-40 : ℤ) else 0))))))) else (if Nat.gcd j 27720 ≤ 770 then (if Nat.gcd j 27720 ≤ 385 then (if Nat.gcd j 27720 ≤ 264 then (if Nat.gcd j 27720 ≤ 220 then (if Nat.gcd j 27720 ≤ 210 then (if Nat.gcd j 27720 = 210 then (329 : ℤ) else 0) else (if Nat.gcd j 27720 = 220 then (181 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 231 then (if Nat.gcd j 27720 = 231 then (-311 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 252 then (if Nat.gcd j 27720 = 252 then (27 : ℤ) else 0) else (if Nat.gcd j 27720 = 264 then (-179 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 315 then (if Nat.gcd j 27720 ≤ 280 then (if Nat.gcd j 27720 = 280 then (-108 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 308 then (if Nat.gcd j 27720 = 308 then (252 : ℤ) else 0) else (if Nat.gcd j 27720 = 315 then (35 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 330 then (if Nat.gcd j 27720 = 330 then (149 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 360 then (if Nat.gcd j 27720 = 360 then (-51 : ℤ) else 0) else (if Nat.gcd j 27720 = 385 then (-46 : ℤ) else 0))))) else (if Nat.gcd j 27720 ≤ 495 then (if Nat.gcd j 27720 ≤ 420 then (if Nat.gcd j 27720 ≤ 396 then (if Nat.gcd j 27720 = 396 then (-83 : ℤ) else 0) else (if Nat.gcd j 27720 = 420 then (-188 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 440 then (if Nat.gcd j 27720 = 440 then (-1 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 462 then (if Nat.gcd j 27720 = 462 then (28 : ℤ) else 0) else (if Nat.gcd j 27720 = 495 then (205 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 630 then (if Nat.gcd j 27720 ≤ 504 then (if Nat.gcd j 27720 = 504 then (191 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 616 then (if Nat.gcd j 27720 = 616 then (238 : ℤ) else 0) else (if Nat.gcd j 27720 = 630 then (287 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 660 then (if Nat.gcd j 27720 = 660 then (-12 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 693 then (if Nat.gcd j 27720 = 693 then (100 : ℤ) else 0) else (if Nat.gcd j 27720 = 770 then (179 : ℤ) else 0)))))) else (if Nat.gcd j 27720 ≤ 1980 then (if Nat.gcd j 27720 ≤ 1155 then (if Nat.gcd j 27720 ≤ 840 then (if Nat.gcd j 27720 ≤ 792 then (if Nat.gcd j 27720 = 792 then (-122 : ℤ) else 0) else (if Nat.gcd j 27720 = 840 then (283 : ℤ) else 0)) else (if Nat.gcd j 27720 ≤ 924 then (if Nat.gcd j 27720 = 924 then (-146 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 990 then (if Nat.gcd j 27720 = 990 then (-350 : ℤ) else 0) else (if Nat.gcd j 27720 = 1155 then (-4 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 1386 then (if Nat.gcd j 27720 ≤ 1260 then (if Nat.gcd j 27720 = 1260 then (-239 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 1320 then (if Nat.gcd j 27720 = 1320 then (132 : ℤ) else 0) else (if Nat.gcd j 27720 = 1386 then (246 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 1540 then (if Nat.gcd j 27720 = 1540 then (-332 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 1848 then (if Nat.gcd j 27720 = 1848 then (688 : ℤ) else 0) else (if Nat.gcd j 27720 = 1980 then (-301 : ℤ) else 0))))) else (if Nat.gcd j 27720 ≤ 3960 then (if Nat.gcd j 27720 ≤ 2772 then (if Nat.gcd j 27720 ≤ 2310 then (if Nat.gcd j 27720 = 2310 then (166 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 2520 then (if Nat.gcd j 27720 = 2520 then (143 : ℤ) else 0) else (if Nat.gcd j 27720 = 2772 then (87 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 3080 then (if Nat.gcd j 27720 = 3080 then (-286 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 3465 then (if Nat.gcd j 27720 = 3465 then (747 : ℤ) else 0) else (if Nat.gcd j 27720 = 3960 then (-150 : ℤ) else 0)))) else (if Nat.gcd j 27720 ≤ 6930 then (if Nat.gcd j 27720 ≤ 4620 then (if Nat.gcd j 27720 = 4620 then (-1224 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 5544 then (if Nat.gcd j 27720 = 5544 then (1427 : ℤ) else 0) else (if Nat.gcd j 27720 = 6930 then (590 : ℤ) else 0))) else (if Nat.gcd j 27720 ≤ 9240 then (if Nat.gcd j 27720 = 9240 then (731 : ℤ) else 0) else (if Nat.gcd j 27720 ≤ 13860 then (if Nat.gcd j 27720 = 13860 then (-189 : ℤ) else 0) else (if Nat.gcd j 27720 = 27720 then (5313 : ℤ) else 0))))))))
  have hf0 : f 0 = 0 := by simp [f]
  have hfold_add : ∀ (l : List (ℕ × ℤ)) (a : ℤ) (g : ℕ × ℤ → ℤ),
      l.foldl (fun acc p => acc + g p) a = a + (l.map g).sum := by
    intro l; induction l with
    | nil => intro a _; simp
    | cons p t ih =>
      intro a g; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hf_succ : ∀ m : ℕ, f (m + 1) = f m + delta (m + 1) := by
    intro m
    have hd : delta (m + 1) = ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).foldl
        (fun acc p => acc + if p.1 ∣ m + 1 then p.2 else 0) 0 := (agg_delta_eq_gcd (m + 1)).symm
    rw [hd]; dsimp only [f]
    rw [hfold_add _ 0, hfold_add _ 0, hfold_add _ 0, zero_add, zero_add, zero_add]
    have hmap : ∀ (l : List (ℕ × ℤ)),
        (l.map (fun p => p.2 * (((m + 1) / p.1 : ℕ) : ℤ))).sum =
        (l.map (fun p => p.2 * ((m / p.1 : ℕ) : ℤ))).sum +
        (l.map (fun p => if p.1 ∣ m + 1 then p.2 else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [Nat.succ_div]
        split_ifs <;> push_cast <;> ring
    exact hmap _
  have hf_sum : ∀ m : ℕ, f m = ∑ j ∈ range m, delta (j + 1) := by
    intro m; induction m with
    | zero => simp [hf0]
    | succ m ih => rw [Finset.sum_range_succ, ← ih, hf_succ]
  have hf_period : ∀ m : ℕ, f m = f (m % 27720) := by
    intro m
    have hstep_per : ∀ q : ℕ, f (q * 27720 + m % 27720) = f (m % 27720) := by
      intro q
      have hdiv : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, p.1 ∣ 27720) →
          (l.map (fun p => p.2 * (((q * 27720 + m % 27720) / p.1 : ℕ) : ℤ))).sum =
          (l.map (fun p => p.2 * ((27720 / p.1 : ℕ) : ℤ))).sum * (q : ℤ) +
          (l.map (fun p => p.2 * ((m % 27720 / p.1 : ℕ) : ℤ))).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons p t ih =>
          intro hl
          obtain ⟨u, hu⟩ := hl p List.mem_cons_self
          have hp0 : 0 < p.1 := by
            by_contra hc; push Not at hc; have : p.1 = 0 := by omega
            rw [this, zero_mul] at hu; norm_num at hu
          simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
          have h1 : (q * 27720 + m % 27720) / p.1 = q * (27720 / p.1) + m % 27720 / p.1 := by
            have hd2 : 27720 / p.1 = u := by rw [hu, Nat.mul_div_cancel_left _ hp0]
            rw [hd2]
            have hadd : q * 27720 + m % 27720 = m % 27720 + p.1 * (q * u) := by
              rw [hu]; ring
            rw [hadd, Nat.add_mul_div_left _ _ hp0]; ring
          rw [h1]; push_cast; ring
      dsimp only [f]; rw [hfold_add _ 0, hfold_add _ 0, zero_add, zero_add]
      have hall : ∀ p ∈ ([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)), p.1 ∣ 27720 := by decide
      rw [hdiv _ hall]
      have hsum0 : (([(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))] : List (ℕ × ℤ)).map (fun p => p.2 * ((27720 / p.1 : ℕ) : ℤ))).sum = 0 := by decide
      rw [hsum0, zero_mul, zero_add]
    calc f m = f (m / 27720 * 27720 + m % 27720) := by congr 1; omega
      _ = f (m % 27720) := hstep_per (m / 27720)
  have hagg_sound_gen : ∀ (g : ℕ → ℤ) (d a : ℕ) (s hi lo : ℤ),
      Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun x : ℕ => (fun v : ℤ => (v, v, v)) (g x))
        (fun e ih x =>
          (fun r1 r2 : ℤ × ℤ × ℤ =>
            (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
            (ih x) (ih (x + 2 ^ e)))
        d a = (s, hi, lo) →
      (∑ j ∈ range (2 ^ d), g (a + j) = s) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ d →
        lo ≤ ∑ j ∈ range m, g (a + j) ∧ ∑ j ∈ range m, g (a + j) ≤ hi) := by
    intro g d; induction d with
    | zero =>
      intro a s hi lo heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨by simp, fun m hm1 hm2 => ?_⟩
      have : m = 1 := by omega
      subst this; simp
    | succ d ih =>
      intro a s hi lo heq
      let step (f : ℕ → ℤ × ℤ × ℤ) (x : ℕ) : ℤ × ℤ × ℤ :=
        (fun r1 r2 : ℤ × ℤ × ℤ =>
          (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)))
          (f x) (f (x + 2 ^ d))
      let r1 := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun x : ℕ => (fun v : ℤ => (v, v, v)) (g x))
        (fun e ih x =>
          (fun a b : ℤ × ℤ × ℤ =>
            (a.1 + b.1, max a.2.1 (a.1 + b.2.1), min a.2.2 (a.1 + b.2.2)))
            (ih x) (ih (x + 2 ^ e))) d a
      let r2 := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ)
        (fun x : ℕ => (fun v : ℤ => (v, v, v)) (g x))
        (fun e ih x =>
          (fun a b : ℤ × ℤ × ℤ =>
            (a.1 + b.1, max a.2.1 (a.1 + b.2.1), min a.2.2 (a.1 + b.2.2)))
            (ih x) (ih (x + 2 ^ e))) d (a + 2 ^ d)
      change (r1.1 + r2.1, max r1.2.1 (r1.1 + r2.2.1), min r1.2.2 (r1.1 + r2.2.2)) = (s, hi, lo) at heq
      obtain ⟨hs1, hb1⟩ := ih a r1.1 r1.2.1 r1.2.2 rfl
      obtain ⟨hs2, hb2⟩ := ih (a + 2 ^ d) r2.1 r2.2.1 r2.2.2 rfl
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      refine ⟨?_, ?_⟩
      · rw [hpow, Finset.sum_range_add, hs1]
        have : ∑ j ∈ range (2 ^ d), g (a + (2 ^ d + j)) = ∑ j ∈ range (2 ^ d), g (a + 2 ^ d + j) :=
          Finset.sum_congr rfl fun j _ => congrArg g (by omega)
        rw [this, hs2]
      · intro m hm1 hm2
        by_cases hmle : m ≤ 2 ^ d
        · obtain ⟨hlo, hhi⟩ := hb1 m hm1 hmle
          exact ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩
        · have hm' : 1 ≤ m - 2 ^ d ∧ m - 2 ^ d ≤ 2 ^ d := by omega
          obtain ⟨hlo, hhi⟩ := hb2 (m - 2 ^ d) hm'.1 hm'.2
          have hsp : ∑ j ∈ range m, g (a + j) =
              (∑ j ∈ range (2 ^ d), g (a + j)) + ∑ j ∈ range (m - 2 ^ d), g (a + 2 ^ d + j) := by
            have h1' : ∑ j ∈ range m, g (a + j) =
                (∑ j ∈ range (2 ^ d), g (a + j)) + ∑ j ∈ range (m - 2 ^ d), g (a + (2 ^ d + j)) := by
              conv_lhs => rw [show m = 2 ^ d + (m - 2 ^ d) by omega]
              exact Finset.sum_range_add (fun j => g (a + j)) (2 ^ d) (m - 2 ^ d)
            rw [h1']
            exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg g (by omega))
          rw [hsp, hs1]
          exact ⟨le_trans (min_le_right _ _) (by omega), le_trans (by omega) (le_max_right _ _)⟩
  have hchain_gen : ∀ (g : ℕ → ℤ) (l : List (ℕ × ℕ × ℤ × ℤ × ℤ)) (prev_end : ℕ) (prev_sum : ℤ),
      ∑ j ∈ range prev_end, g (j + 1) = prev_sum →
      (∀ t ∈ l,
        (∑ j ∈ range (2 ^ t.1), g (t.2.1 + j) = t.2.2.1) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ t.1 →
          t.2.2.2.2 ≤ ∑ j ∈ range m, g (t.2.1 + j) ∧ ∑ j ∈ range m, g (t.2.1 + j) ≤ t.2.2.2.1)) →
      (l.foldl (fun (st : ℕ × ℤ × Bool) t =>
        if st.2.2 && (t.2.1 == st.1 + 1) && decide (-5353 ≤ st.2.1 + t.2.2.2.2) && decide (st.2.1 + t.2.2.2.1 ≤ 0)
        then (st.1 + 2 ^ t.1, st.2.1 + t.2.2.1, true) else (0, 0, false))
        (prev_end, prev_sum, true)).2.2 = true →
      ∀ r : ℕ, prev_end + 1 ≤ r →
        r ≤ (l.foldl (fun (st : ℕ × ℤ × Bool) t =>
          if st.2.2 && (t.2.1 == st.1 + 1) && decide (-5353 ≤ st.2.1 + t.2.2.2.2) && decide (st.2.1 + t.2.2.2.1 ≤ 0)
          then (st.1 + 2 ^ t.1, st.2.1 + t.2.2.1, true) else (0, 0, false))
          (prev_end, prev_sum, true)).1 →
        -5353 ≤ ∑ j ∈ range r, g (j + 1) ∧ ∑ j ∈ range r, g (j + 1) ≤ 0 := by
    intro g l
    have hfalse : ∀ (r : List (ℕ × ℕ × ℤ × ℤ × ℤ)),
        r.foldl (fun (st : ℕ × ℤ × Bool) t =>
          if st.2.2 && (t.2.1 == st.1 + 1) && decide (-5353 ≤ st.2.1 + t.2.2.2.2) && decide (st.2.1 + t.2.2.2.1 ≤ 0)
          then (st.1 + 2 ^ t.1, st.2.1 + t.2.2.1, true) else (0, 0, false))
          (0, 0, false) = (0, 0, false) := by
      intro r; induction r with
      | nil => rfl
      | cons _ ts iht => simp only [List.foldl_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact iht
    induction l with
    | nil => intro prev_end prev_sum _ _ _ r hr1 hr2; simp only [List.foldl_nil] at hr2; omega
    | cons t ts iht =>
      intro prev_end prev_sum hps hall hok r hr1 hr2
      simp only [List.foldl_cons] at hok hr2
      by_cases hc : (true && (t.2.1 == prev_end + 1) && decide (-5353 ≤ prev_sum + t.2.2.2.2) && decide (prev_sum + t.2.2.2.1 ≤ 0)) = true
      · rw [if_pos hc] at hok hr2
        simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hta, hlo⟩, hhi⟩ := hc
        obtain ⟨hs1, hb1⟩ := hall t List.mem_cons_self
        by_cases hrin : r ≤ prev_end + 2 ^ t.1
        · have hbd := hb1 (r - prev_end) (by omega) (by omega)
          have hsp : ∑ j ∈ range r, g (j + 1) =
              (∑ j ∈ range prev_end, g (j + 1)) + ∑ j ∈ range (r - prev_end), g (t.2.1 + j) := by
            have h1' : ∑ j ∈ range r, g (j + 1) =
                (∑ j ∈ range prev_end, g (j + 1)) + ∑ j ∈ range (r - prev_end), g (prev_end + j + 1) := by
              conv_lhs => rw [show r = prev_end + (r - prev_end) by omega]
              exact Finset.sum_range_add (fun j => g (j + 1)) prev_end (r - prev_end)
            rw [h1']
            exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg g (by omega))
          rw [hsp, hps]; omega
        · have hps_nxt : ∑ j ∈ range (prev_end + 2 ^ t.1), g (j + 1) = prev_sum + t.2.2.1 := by
            rw [Finset.sum_range_add, hps]
            have heq : ∑ j ∈ range (2 ^ t.1), g (prev_end + j + 1) = ∑ j ∈ range (2 ^ t.1), g (t.2.1 + j) :=
              Finset.sum_congr rfl fun j _ => congrArg g (by omega)
            rw [heq, hs1]
          exact iht (prev_end + 2 ^ t.1) (prev_sum + t.2.2.1) hps_nxt
            (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hok r (by omega) hr2
      · rw [if_neg hc, hfalse ts] at hok; cases hok
  have hget : ∀ (d a : ℕ) (s hi lo : ℤ),
      (d, a, s, hi, lo) ∈ ([(10, 13, (-277 : ℤ), (147 : ℤ), (-1229 : ℤ)), (10, 1037, (-336 : ℤ), (339 : ℤ), (-1143 : ℤ)), (10, 2061, (-1589 : ℤ), (556 : ℤ), (-1589 : ℤ)), (10, 3085, (1571 : ℤ), (2037 : ℤ), (-941 : ℤ)), (10, 4109, (-2343 : ℤ), (407 : ℤ), (-2514 : ℤ)), (10, 5133, (1364 : ℤ), (2650 : ℤ), (-322 : ℤ)), (10, 6157, (-528 : ℤ), (1213 : ℤ), (-539 : ℤ)), (10, 7181, (435 : ℤ), (1649 : ℤ), (-682 : ℤ))] : List _) ++
        ([(10, 8205, (-255 : ℤ), (1135 : ℤ), (-1323 : ℤ)), (10, 9229, (-510 : ℤ), (1320 : ℤ), (-967 : ℤ)), (10, 10253, (832 : ℤ), (1754 : ℤ), (-1315 : ℤ)), (10, 11277, (-2064 : ℤ), (150 : ℤ), (-2091 : ℤ)), (10, 12301, (902 : ℤ), (1508 : ℤ), (-201 : ℤ)), (10, 13325, (344 : ℤ), (1672 : ℤ), (-1093 : ℤ)), (10, 14349, (1145 : ℤ), (1338 : ℤ), (-371 : ℤ)), (10, 15373, (-1166 : ℤ), (181 : ℤ), (-1880 : ℤ))] : List _) ++
        ([(10, 16397, (-114 : ℤ), (1241 : ℤ), (-1828 : ℤ)), (10, 17421, (-1059 : ℤ), (497 : ℤ), (-1790 : ℤ)), (10, 18445, (239 : ℤ), (1657 : ℤ), (-801 : ℤ)), (10, 19469, (795 : ℤ), (1212 : ℤ), (-1119 : ℤ)), (10, 20493, (-1019 : ℤ), (-117 : ℤ), (-2006 : ℤ)), (10, 21517, (1763 : ℤ), (1870 : ℤ), (-1060 : ℤ)), (10, 22541, (-2258 : ℤ), (149 : ℤ), (-2923 : ℤ)), (10, 23565, (1428 : ℤ), (2254 : ℤ), (-724 : ℤ))] : List _) ++
        ([(10, 24589, (-1305 : ℤ), (447 : ℤ), (-2260 : ℤ)), (10, 25613, (-744 : ℤ), (408 : ℤ), (-1069 : ℤ)), (10, 26637, (-344 : ℤ), (961 : ℤ), (-411 : ℤ)), (5, 27661, (-31 : ℤ), (45 : ℤ), (-69 : ℤ)), (4, 27693, (33 : ℤ), (107 : ℤ), (-40 : ℤ)), (3, 27709, (-7 : ℤ), (69 : ℤ), (-74 : ℤ)), (2, 27717, (5246 : ℤ), (5246 : ℤ), (-107 : ℤ))] : List _) →
      (∑ j ∈ range (2 ^ d), delta (a + j) = s) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ d →
        lo ≤ ∑ j ∈ range m, delta (a + j) ∧ ∑ j ∈ range m, delta (a + j) ≤ hi) := by
    intro d a s hi lo hm
    simp only [List.mem_append] at hm
    rcases hm with ((h | h) | h) | h
    · exact hagg_sound_gen delta d a s hi lo (decide_eq_true_eq.mp (List.all_eq_true.mp chunks_ok_0 _ h))
    · exact hagg_sound_gen delta d a s hi lo (decide_eq_true_eq.mp (List.all_eq_true.mp chunks_ok_1 _ h))
    · exact hagg_sound_gen delta d a s hi lo (decide_eq_true_eq.mp (List.all_eq_true.mp chunks_ok_2 _ h))
    · exact hagg_sound_gen delta d a s hi lo (decide_eq_true_eq.mp (List.all_eq_true.mp chunks_ok_3 _ h))
  have hpre12 : ∑ j ∈ range 12, delta (j + 1) = -148 := by decide
  have hmid : ∀ r : ℕ, 13 ≤ r → r ≤ 27720 → -5353 ≤ f r ∧ f r ≤ 0 := by
    intro r hr1 hr2
    rw [hf_sum]
    have hfold_end : (([(10, 13, (-277 : ℤ), (147 : ℤ), (-1229 : ℤ)), (10, 1037, (-336 : ℤ), (339 : ℤ), (-1143 : ℤ)), (10, 2061, (-1589 : ℤ), (556 : ℤ), (-1589 : ℤ)), (10, 3085, (1571 : ℤ), (2037 : ℤ), (-941 : ℤ)), (10, 4109, (-2343 : ℤ), (407 : ℤ), (-2514 : ℤ)), (10, 5133, (1364 : ℤ), (2650 : ℤ), (-322 : ℤ)), (10, 6157, (-528 : ℤ), (1213 : ℤ), (-539 : ℤ)), (10, 7181, (435 : ℤ), (1649 : ℤ), (-682 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)) ++
        ([(10, 8205, (-255 : ℤ), (1135 : ℤ), (-1323 : ℤ)), (10, 9229, (-510 : ℤ), (1320 : ℤ), (-967 : ℤ)), (10, 10253, (832 : ℤ), (1754 : ℤ), (-1315 : ℤ)), (10, 11277, (-2064 : ℤ), (150 : ℤ), (-2091 : ℤ)), (10, 12301, (902 : ℤ), (1508 : ℤ), (-201 : ℤ)), (10, 13325, (344 : ℤ), (1672 : ℤ), (-1093 : ℤ)), (10, 14349, (1145 : ℤ), (1338 : ℤ), (-371 : ℤ)), (10, 15373, (-1166 : ℤ), (181 : ℤ), (-1880 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)) ++
        ([(10, 16397, (-114 : ℤ), (1241 : ℤ), (-1828 : ℤ)), (10, 17421, (-1059 : ℤ), (497 : ℤ), (-1790 : ℤ)), (10, 18445, (239 : ℤ), (1657 : ℤ), (-801 : ℤ)), (10, 19469, (795 : ℤ), (1212 : ℤ), (-1119 : ℤ)), (10, 20493, (-1019 : ℤ), (-117 : ℤ), (-2006 : ℤ)), (10, 21517, (1763 : ℤ), (1870 : ℤ), (-1060 : ℤ)), (10, 22541, (-2258 : ℤ), (149 : ℤ), (-2923 : ℤ)), (10, 23565, (1428 : ℤ), (2254 : ℤ), (-724 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ)) ++
        ([(10, 24589, (-1305 : ℤ), (447 : ℤ), (-2260 : ℤ)), (10, 25613, (-744 : ℤ), (408 : ℤ), (-1069 : ℤ)), (10, 26637, (-344 : ℤ), (961 : ℤ), (-411 : ℤ)), (5, 27661, (-31 : ℤ), (45 : ℤ), (-69 : ℤ)), (4, 27693, (33 : ℤ), (107 : ℤ), (-40 : ℤ)), (3, 27709, (-7 : ℤ), (69 : ℤ), (-74 : ℤ)), (2, 27717, (5246 : ℤ), (5246 : ℤ), (-107 : ℤ))] : List (ℕ × ℕ × ℤ × ℤ × ℤ))).foldl
        (fun (st : ℕ × ℤ × Bool) (t : ℕ × ℕ × ℤ × ℤ × ℤ) =>
          if st.2.2 && (t.2.1 == st.1 + 1) && decide (-5353 ≤ st.2.1 + t.2.2.2.2) && decide (st.2.1 + t.2.2.2.1 ≤ 0)
          then (st.1 + 2 ^ t.1, st.2.1 + t.2.2.1, true) else (0, 0, false))
        (12, (-148 : ℤ), true) = (27720, (0 : ℤ), true) := by decide
    exact hchain_gen delta _ 12 (-148) hpre12
      (fun t ht => hget t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ht)
      (by rw [hfold_end]) r hr1 (by rw [hfold_end]; exact hr2)
  have hsmall : ∀ r : ℕ, r ≤ 12 →
      f r = match r with
        | 0 => 0 | 1 => 40 | 2 => 0 | 3 => -67 | 4 => 0 | 5 => -69 | 6 => 0
        | 7 => -71 | 8 => -143 | 9 => -73 | 10 => -1 | 11 => -74 | 12 => -148 | _ => 0 := by
    intro r hr; interval_cases r <;> decide
  refine ⟨hf0, ?_, ?_, ?_, ?_⟩
  · intro h1; rw [hf_period, h1]; exact hsmall 1 (by omega)
  · intro h2 h12; rw [hf_period]
    have hs := hsmall (k % 27720) h12
    generalize hr : k % 27720 = r at h2 h12 hs ⊢
    interval_cases r <;> exact hs
  · intro h13 h27
    exact hmid k h13 h27
  · rw [hf_period]
    by_cases h12 : k % 27720 ≤ 12
    · have := hsmall (k % 27720) h12
      generalize hr : k % 27720 = r at this h12
      interval_cases r <;> (simp only at this; omega)
    · have := hmid (k % 27720) (by omega) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
      omega

/-! ### Part 3: Analytic bounds and `main` -/

private theorem log_factorial_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + Real.log m / 2 + 1 / 2 ≤ Real.log (m.factorial) ∧
    Real.log (m.factorial) ≤ (m : ℝ) * Real.log m - m + Real.log m / 2 + 1 := by
  have hm0 : m ≠ 0 := by omega
  constructor
  · have hst := Stirling.le_log_factorial_stirling hm0
    have h2pi : (1 : ℝ) ≤ Real.log (2 * Real.pi) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
    linarith
  · have hanti : Real.log (Stirling.stirlingSeq m) ≤ Real.log (Stirling.stirlingSeq 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
    rw [Stirling.stirlingSeq_one, Real.log_div (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt (by norm_num)] at hanti
    have hform : Real.log (Stirling.stirlingSeq m) =
        Real.log (m.factorial) - (Real.log 2 + Real.log m) / 2 - (m : ℝ) * (Real.log m - 1) := by
      unfold Stirling.stirlingSeq
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp]
      ring
    linarith

private theorem log_floor_diff_bounds (x : ℝ) (hx : 2 ≤ x) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    let g (t : ℝ) : ℝ := t * Real.log t - t
    g x - f * Real.log x ≤ g (x - f) ∧
    g (x - f) ≤ g x - f * Real.log x + 1 / x ∧
    Real.log x - 1 / (x - 1) ≤ Real.log (x - f) ∧
    Real.log (x - f) ≤ Real.log x := by
  intro g
  have hxp : 0 < x := by linarith
  have hxfp : 0 < x - f := by linarith
  have hxfm1 : 0 < x - 1 := by linarith
  have h1 : g (x - f) - (g x - f * Real.log x) = (x - f) * Real.log ((x - f) / x) + f := by
    dsimp only [g]; rw [Real.log_div hxfp.ne' hxp.ne']; ring
  refine ⟨?_, ?_, ?_, Real.log_le_log hxfp (by linarith)⟩
  · have hinv : Real.log (x / (x - f)) ≤ x / (x - f) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxp hxfp)
    have hneg : Real.log ((x - f) / x) = -Real.log (x / (x - f)) := by
      rw [← Real.log_inv, inv_div]
    have hmul : (x - f) * Real.log ((x - f) / x) ≥ -f := by
      rw [hneg]
      have : (x - f) * (x / (x - f) - 1) = f := by field_simp [hxfp.ne']; ring
      nlinarith
    linarith
  · have hup : Real.log ((x - f) / x) ≤ (x - f) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxfp hxp)
    have hmul : (x - f) * Real.log ((x - f) / x) + f ≤ f ^ 2 / x := by
      have : (x - f) * ((x - f) / x - 1) + f = f ^ 2 / x := by field_simp [hxp.ne']; ring
      nlinarith
    have hf2 : f ^ 2 ≤ 1 := by nlinarith
    have : f ^ 2 / x ≤ 1 / x := div_le_div_of_nonneg_right hf2 hxp.le
    linarith
  · have hsub : Real.log x - Real.log (x - f) = Real.log (x / (x - f)) :=
      (Real.log_div hxp.ne' hxfp.ne').symm
    have hup : Real.log (x / (x - f)) ≤ x / (x - f) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxp hxfp)
    have hfrac : x / (x - f) - 1 = f / (x - f) := by field_simp [hxfp.ne']; ring
    have hle : f / (x - f) ≤ 1 / (x - 1) := by
      rw [div_le_div_iff₀ hxfp hxfm1]; nlinarith
    linarith

private theorem five_prime_log_bounds :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 ∧
    (84 / 53 : ℝ) * Real.log 2 ≤ Real.log 3 ∧ Real.log 3 ≤ (46 / 29 : ℝ) * Real.log 2 ∧
    (65 / 28 : ℝ) * Real.log 2 ≤ Real.log 5 ∧ Real.log 5 ≤ (72 / 31 : ℝ) * Real.log 2 ∧
    (87 / 31 : ℝ) * Real.log 2 ≤ Real.log 7 ∧ Real.log 7 ≤ (73 / 26 : ℝ) * Real.log 2 ∧
    (83 / 24 : ℝ) * Real.log 2 ≤ Real.log 11 ∧ Real.log 11 ≤ (128 / 37 : ℝ) * Real.log 2 := by
  have hpow : ∀ (a b c d : ℕ), 0 < a → 0 < c → a ^ b ≤ c ^ d →
      (b : ℝ) * Real.log a ≤ (d : ℝ) * Real.log c := by
    intro a b c d ha hc h
    have hR : ((a : ℝ) ^ b) ≤ ((c : ℝ) ^ d) := by exact_mod_cast h
    have hl := Real.log_le_log (by positivity) hR
    simpa [Real.log_pow] using hl
  refine ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hpow 2 84 3 53 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 3 29 2 46 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 2 65 5 28 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 5 31 2 72 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 2 87 7 31 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 7 26 2 73 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 2 83 11 24 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith
  · have := hpow 11 37 2 128 (by norm_num) (by norm_num) (by norm_num); push_cast at this; linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem h3_large (n : ℕ) (hn : 1000000 ≤ n) :
    3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0))
    ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card := by
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt : (13 : ℝ) < Real.log n := by
    have h1 : Real.log (1000000 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) hnR
    have h2 : (13 : ℝ) < Real.log (1000000 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
      have : Real.exp (13 : ℝ) = (Real.exp 1) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have hpow : (Real.exp 1) ^ 13 < (2.7183 : ℝ) ^ 13 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      norm_num at hpow ⊢; linarith
    linarith
  have hlogn_pos : (0 : ℝ) < Real.log n := by linarith
  let cs : List (ℕ × ℤ) := [(1, (40 : ℤ)), (2, (-80 : ℤ)), (3, (-107 : ℤ)), (4, (107 : ℤ)), (5, (-109 : ℤ)), (6, (216 : ℤ)), (7, (-111 : ℤ)), (8, (-139 : ℤ)), (9, (137 : ℤ)), (10, (221 : ℤ)), (11, (-113 : ℤ)), (12, (-250 : ℤ)), (14, (258 : ℤ)), (15, (176 : ℤ)), (18, (-214 : ℤ)), (20, (-179 : ℤ)), (21, (177 : ℤ)), (22, (113 : ℤ)), (24, (213 : ℤ)), (28, (-216 : ℤ)), (30, (-397 : ℤ)), (33, (252 : ℤ)), (35, (188 : ℤ)), (36, (143 : ℤ)), (40, (140 : ℤ)), (42, (-368 : ℤ)), (44, (-67 : ℤ)), (45, (-179 : ℤ)), (55, (190 : ℤ)), (56, (141 : ℤ)), (60, (389 : ℤ)), (63, (-137 : ℤ)), (66, (-247 : ℤ)), (70, (-380 : ℤ)), (72, (-133 : ℤ)), (77, (3 : ℤ)), (84, (334 : ℤ)), (88, (139 : ℤ)), (90, (431 : ℤ)), (99, (-326 : ℤ)), (105, (-214 : ℤ)), (110, (-373 : ℤ)), (120, (-130 : ℤ)), (126, (331 : ℤ)), (132, (162 : ℤ)), (140, (336 : ℤ)), (154, (140 : ℤ)), (165, (-520 : ℤ)), (168, (-209 : ℤ)), (180, (-433 : ℤ)), (198, (289 : ℤ)), (210, (819 : ℤ)), (220, (431 : ℤ)), (231, (-452 : ℤ)), (252, (-233 : ℤ)), (264, (-418 : ℤ)), (280, (-325 : ℤ)), (308, (178 : ℤ)), (315, (174 : ℤ)), (330, (887 : ℤ)), (360, (86 : ℤ)), (385, (-134 : ℤ)), (396, (-138 : ℤ)), (420, (-1038 : ℤ)), (440, (-322 : ℤ)), (462, (307 : ℤ)), (495, (764 : ℤ)), (504, (291 : ℤ)), (616, (-155 : ℤ)), (630, (-585 : ℤ)), (660, (-754 : ℤ)), (693, (737 : ℤ)), (770, (326 : ℤ)), (792, (299 : ℤ)), (840, (780 : ℤ)), (924, (-422 : ℤ)), (990, (-1401 : ℤ)), (1155, (730 : ℤ)), (1260, (514 : ℤ)), (1320, (661 : ℤ)), (1386, (-599 : ℤ)), (1540, (-1101 : ℤ)), (1848, (1262 : ℤ)), (1980, (638 : ℤ)), (2310, (-1272 : ℤ)), (2520, (-333 : ℤ)), (2772, (243 : ℤ)), (3080, (567 : ℤ)), (3465, (-419 : ℤ)), (3960, (-245 : ℤ)), (4620, (700 : ℤ)), (5544, (49 : ℤ)), (6930, (1421 : ℤ)), (9240, (-250 : ℤ)), (13860, (-123 : ℤ)), (27720, (3533 : ℤ))]
  let csF : List (ℕ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, (40 : ℤ), 0, 0, 0, 0, 0), (2, (-80 : ℤ), 1, 0, 0, 0, 0), (3, (-107 : ℤ), 0, 1, 0, 0, 0), (4, (107 : ℤ), 2, 0, 0, 0, 0), (5, (-109 : ℤ), 0, 0, 1, 0, 0), (6, (216 : ℤ), 1, 1, 0, 0, 0), (7, (-111 : ℤ), 0, 0, 0, 1, 0), (8, (-139 : ℤ), 3, 0, 0, 0, 0), (9, (137 : ℤ), 0, 2, 0, 0, 0), (10, (221 : ℤ), 1, 0, 1, 0, 0), (11, (-113 : ℤ), 0, 0, 0, 0, 1), (12, (-250 : ℤ), 2, 1, 0, 0, 0), (14, (258 : ℤ), 1, 0, 0, 1, 0), (15, (176 : ℤ), 0, 1, 1, 0, 0), (18, (-214 : ℤ), 1, 2, 0, 0, 0), (20, (-179 : ℤ), 2, 0, 1, 0, 0), (21, (177 : ℤ), 0, 1, 0, 1, 0), (22, (113 : ℤ), 1, 0, 0, 0, 1), (24, (213 : ℤ), 3, 1, 0, 0, 0), (28, (-216 : ℤ), 2, 0, 0, 1, 0), (30, (-397 : ℤ), 1, 1, 1, 0, 0), (33, (252 : ℤ), 0, 1, 0, 0, 1), (35, (188 : ℤ), 0, 0, 1, 1, 0), (36, (143 : ℤ), 2, 2, 0, 0, 0), (40, (140 : ℤ), 3, 0, 1, 0, 0), (42, (-368 : ℤ), 1, 1, 0, 1, 0), (44, (-67 : ℤ), 2, 0, 0, 0, 1), (45, (-179 : ℤ), 0, 2, 1, 0, 0), (55, (190 : ℤ), 0, 0, 1, 0, 1), (56, (141 : ℤ), 3, 0, 0, 1, 0), (60, (389 : ℤ), 2, 1, 1, 0, 0), (63, (-137 : ℤ), 0, 2, 0, 1, 0), (66, (-247 : ℤ), 1, 1, 0, 0, 1), (70, (-380 : ℤ), 1, 0, 1, 1, 0), (72, (-133 : ℤ), 3, 2, 0, 0, 0), (77, (3 : ℤ), 0, 0, 0, 1, 1), (84, (334 : ℤ), 2, 1, 0, 1, 0), (88, (139 : ℤ), 3, 0, 0, 0, 1), (90, (431 : ℤ), 1, 2, 1, 0, 0), (99, (-326 : ℤ), 0, 2, 0, 0, 1), (105, (-214 : ℤ), 0, 1, 1, 1, 0), (110, (-373 : ℤ), 1, 0, 1, 0, 1), (120, (-130 : ℤ), 3, 1, 1, 0, 0), (126, (331 : ℤ), 1, 2, 0, 1, 0), (132, (162 : ℤ), 2, 1, 0, 0, 1), (140, (336 : ℤ), 2, 0, 1, 1, 0), (154, (140 : ℤ), 1, 0, 0, 1, 1), (165, (-520 : ℤ), 0, 1, 1, 0, 1), (168, (-209 : ℤ), 3, 1, 0, 1, 0), (180, (-433 : ℤ), 2, 2, 1, 0, 0), (198, (289 : ℤ), 1, 2, 0, 0, 1), (210, (819 : ℤ), 1, 1, 1, 1, 0), (220, (431 : ℤ), 2, 0, 1, 0, 1), (231, (-452 : ℤ), 0, 1, 0, 1, 1), (252, (-233 : ℤ), 2, 2, 0, 1, 0), (264, (-418 : ℤ), 3, 1, 0, 0, 1), (280, (-325 : ℤ), 3, 0, 1, 1, 0), (308, (178 : ℤ), 2, 0, 0, 1, 1), (315, (174 : ℤ), 0, 2, 1, 1, 0), (330, (887 : ℤ), 1, 1, 1, 0, 1), (360, (86 : ℤ), 3, 2, 1, 0, 0), (385, (-134 : ℤ), 0, 0, 1, 1, 1), (396, (-138 : ℤ), 2, 2, 0, 0, 1), (420, (-1038 : ℤ), 2, 1, 1, 1, 0), (440, (-322 : ℤ), 3, 0, 1, 0, 1), (462, (307 : ℤ), 1, 1, 0, 1, 1), (495, (764 : ℤ), 0, 2, 1, 0, 1), (504, (291 : ℤ), 3, 2, 0, 1, 0), (616, (-155 : ℤ), 3, 0, 0, 1, 1), (630, (-585 : ℤ), 1, 2, 1, 1, 0), (660, (-754 : ℤ), 2, 1, 1, 0, 1), (693, (737 : ℤ), 0, 2, 0, 1, 1), (770, (326 : ℤ), 1, 0, 1, 1, 1), (792, (299 : ℤ), 3, 2, 0, 0, 1), (840, (780 : ℤ), 3, 1, 1, 1, 0), (924, (-422 : ℤ), 2, 1, 0, 1, 1), (990, (-1401 : ℤ), 1, 2, 1, 0, 1), (1155, (730 : ℤ), 0, 1, 1, 1, 1), (1260, (514 : ℤ), 2, 2, 1, 1, 0), (1320, (661 : ℤ), 3, 1, 1, 0, 1), (1386, (-599 : ℤ), 1, 2, 0, 1, 1), (1540, (-1101 : ℤ), 2, 0, 1, 1, 1), (1848, (1262 : ℤ), 3, 1, 0, 1, 1), (1980, (638 : ℤ), 2, 2, 1, 0, 1), (2310, (-1272 : ℤ), 1, 1, 1, 1, 1), (2520, (-333 : ℤ), 3, 2, 1, 1, 0), (2772, (243 : ℤ), 2, 2, 0, 1, 1), (3080, (567 : ℤ), 3, 0, 1, 1, 1), (3465, (-419 : ℤ), 0, 2, 1, 1, 1), (3960, (-245 : ℤ), 3, 2, 1, 0, 1), (4620, (700 : ℤ), 2, 1, 1, 1, 1), (5544, (49 : ℤ), 3, 2, 0, 1, 1), (6930, (1421 : ℤ), 1, 2, 1, 1, 1), (9240, (-250 : ℤ), 3, 1, 1, 1, 1), (13860, (-123 : ℤ), 2, 2, 1, 1, 1), (27720, (3533 : ℤ), 3, 2, 1, 1, 1)]
  let f (m : ℕ) : ℤ := cs.foldl (fun acc p => acc + p.2 * ((m / p.1 : ℕ) : ℤ)) 0
  have hleg : ∀ m : ℕ, Real.log (m.factorial) =
      ∑ p ∈ (range (m + 1)).filter Nat.Prime,
        (∑ j ∈ Icc 1 (Nat.log p m), ((m / p ^ j : ℕ) : ℝ)) * Real.log p := by
    intro m
    have hfact : (m.factorial : ℝ) =
        ∏ p ∈ (range (m + 1)).filter Nat.Prime, ((p : ℝ) ^ (padicValNat p m.factorial)) := by
      have hpos : m.factorial ≠ 0 := Nat.factorial_ne_zero m
      have hpf : m.factorial.primeFactors = (range (m + 1)).filter Nat.Prime := by
        ext p; simp only [Nat.mem_primeFactors, mem_filter, mem_range]
        constructor
        · rintro ⟨hp, hd, _⟩
          have hle : p ≤ m := (hp.dvd_factorial).mp hd
          exact ⟨by omega, hp⟩
        · rintro ⟨hlt, hp⟩
          exact ⟨hp, hp.dvd_factorial.mpr (by omega), hpos⟩
      have hprod := Nat.prod_factorization_pow_eq_self hpos
      have hcast : ((∏ p ∈ m.factorial.primeFactors, p ^ m.factorial.factorization p : ℕ) : ℝ) =
          (m.factorial : ℝ) := by exact_mod_cast hprod
      rw [← hcast, Nat.cast_prod, hpf]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_pow, Nat.factorization_def m.factorial (mem_filter.mp hp).2]
    rw [hfact, Real.log_prod]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hpr⟩
      rw [Real.log_pow, padicValNat_factorial (b := Nat.log p m + 1) (Nat.log_lt_of_lt_pow (by
        intro hm0; rw [mem_filter, mem_range] at hp; subst hm0; have := hp.2.two_le; omega) (Nat.lt_pow_succ_log_self hpr.one_lt m))]
      congr 1
      have hIco : Ico 1 (Nat.log p m + 1) = Icc 1 (Nat.log p m) := by ext j; simp
      rw [hIco]; push_cast; rfl
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      exact pow_ne_zero _ (by exact_mod_cast hpr.ne_zero)
  let S : ℝ := (cs.map (fun q => (q.2 : ℝ) * Real.log ((n / q.1).factorial))).sum
  have hS_eq : S = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (∑ j ∈ Icc 1 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p := by
    have hleg_n : ∀ d : ℕ, 0 < d → Real.log ((n / d).factorial) =
        ∑ p ∈ (range (n + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 1 (Nat.log p n), ((n / d / p ^ j : ℕ) : ℝ)) * Real.log p := by
      intro d hd
      rw [hleg (n / d)]
      have hinner : ∑ p ∈ (range (n / d + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 1 (Nat.log p (n / d)), ((n / d / p ^ j : ℕ) : ℝ)) * Real.log p =
          ∑ p ∈ (range (n / d + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 1 (Nat.log p n), ((n / d / p ^ j : ℕ) : ℝ)) * Real.log p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        congr 1
        have hpr := (mem_filter.mp hp).2
        refine Finset.sum_subset (Icc_subset_Icc_right (Nat.log_mono_right (Nat.div_le_self n d))) fun j hj hnot => ?_
        have hgt : Nat.log p (n / d) < j := by
          rw [mem_Icc] at hj hnot; push Not at hnot; exact hnot hj.1
        have : n / d < p ^ j := by
          by_contra hc; push Not at hc
          exact absurd (Nat.le_log_of_pow_le hpr.one_lt hc) (not_le_of_gt hgt)
        simp [Nat.div_eq_of_lt this]
      rw [hinner]
      refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
      · rw [mem_filter, mem_range] at hp ⊢
        exact ⟨by have := Nat.div_le_self n d; omega, hp.2⟩
      · rw [mem_filter, mem_range] at hp
        have hgt : n / d < p := by
          by_contra hc; push Not at hc
          exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hp.2⟩)
        have hsum0 : ∑ j ∈ Icc 1 (Nat.log p n), ((n / d / p ^ j : ℕ) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          have hpow : p ≤ p ^ j := le_self_pow₀ hp.2.one_lt.le (by omega)
          have : n / d / p ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hgt hpow)
          simp [this]
        rw [hsum0, zero_mul]
    have hfold_add : ∀ (l : List (ℕ × ℤ)) (a : ℤ) (g : ℕ × ℤ → ℤ),
        l.foldl (fun acc p => acc + g p) a = a + (l.map g).sum := by
      intro l; induction l with
      | nil => intro a _; simp
      | cons p t ih =>
        intro a g; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hall_pos : ∀ p ∈ cs, 0 < p.1 := by decide
    have hS_step : ∀ (l : List (ℕ × ℤ)), (∀ q ∈ l, 0 < q.1) →
        (l.map (fun q => (q.2 : ℝ) * Real.log ((n / q.1).factorial))).sum =
        ∑ p ∈ (range (n + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 1 (Nat.log p n), ((l.map (fun q => (q.2 : ℝ) * ((n / p ^ j / q.1 : ℕ) : ℝ))).sum)) * Real.log p := by
      intro l; induction l with
      | nil => intro _; simp
      | cons q t ih =>
        intro hl
        have hq0 := hl q List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
        rw [hleg_n q.1 hq0, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, ← add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm q.1 (p ^ j), ← Nat.div_div_eq_div_mul]
    dsimp only [S, f]
    rw [hS_step cs hall_pos]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfold_add cs 0, zero_add]
    have hcast : ∀ (l : List (ℕ × ℤ)),
        ((l.map (fun q => q.2 * ((n / p ^ j / q.1 : ℕ) : ℤ))).sum : ℝ) =
        (l.map (fun q => (q.2 : ℝ) * ((n / p ^ j / q.1 : ℕ) : ℝ))).sum := by
      intro l; induction l with
      | nil => simp
      | cons q t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
    exact (hcast cs).symm
  -- Step 3A: Upper bound S
  have htheta_ub : ∀ x : ℝ, 0 ≤ x → ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * x := by
    intro x hx
    have h := Chebyshev.theta_le_log4_mul_x hx
    rw [Chebyshev.theta_eq_sum_Icc] at h
    have heq : (Icc 0 ⌊x⌋₊).filter Nat.Prime = (range (⌊x⌋₊ + 1)).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_Icc, mem_range]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    rw [heq] at h; exact h
  have hS_ub : S ≤ Real.log n * (20 : ℝ) * (2 * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) -
      3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
        (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0))) +
      0.003 * (n : ℝ) +
      40 * Real.log 4 * (Real.sqrt n + (Real.log n / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [hS_eq]
    have hsum_split : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
        (∑ j ∈ Icc 1 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p =
        (∑ p ∈ (range (n + 1)).filter Nat.Prime, (f (n / p) : ℝ) * Real.log p) +
        (∑ p ∈ (range (n + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 2 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (mem_filter.mp hp).2
      have hlt := mem_range.mp (mem_filter.mp hp).1
      have hlog1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpr.one_lt (by simpa using Nat.lt_succ_iff.mp hlt)
      have hIcc : Icc 1 (Nat.log p n) = insert 1 (Icc 2 (Nat.log p n)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_mul, pow_one]
    rw [hsum_split]
    have h5 := five_prime_log_bounds
    have h_j1 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, (f (n / p) : ℝ) * Real.log p ≤
        Real.log n * (20 : ℝ) * (2 * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) -
        3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
          (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0))) +
        0.003 * (n : ℝ) := by
      have hterm : ∀ p ∈ (range (n + 1)).filter Nat.Prime,
          (f (n / p) : ℝ) * Real.log p ≤
          (if n / 2 + 1 ≤ p then (40 : ℝ) * Real.log n else
           if n / 13 + 1 ≤ p then -60 * (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0) * Real.log n
           else if p ≤ n / 27721 then (40 : ℝ) * Real.log p
           else 0) := by
        intro p hp
        have hpr := (mem_filter.mp hp).2
        have hple : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
        have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        have hlp_le : Real.log p ≤ Real.log n :=
          Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hple)
        have hnp1 : 1 ≤ n / p := Nat.div_pos hple hpr.pos
        have hb := cheb_f_bounds (n / p) hnp1
        by_cases hhi : n / 2 + 1 ≤ p
        · rw [if_pos hhi]
          have hq1 : n / p = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))) hnp1
          have hmod1 : n / p % 27720 = 1 := by rw [hq1]
          have hf40 : f (n / p) = 40 := hb.2.1 hmod1
          rw [hf40]; push_cast; linarith only [hlp_le]
        · rw [if_neg hhi]
          by_cases hmid : n / 13 + 1 ≤ p
          · rw [if_pos hmid]
            have hq2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by omega)
            have hq12 : n / p ≤ 12 := by
              have hlt : n < p * 13 := by
                have := Nat.lt_mul_div_succ n (by decide : 0 < 13); omega
              have : n / p < 13 := Nat.div_lt_of_lt_mul hlt
              omega
            have hmod : n / p % 27720 = n / p := Nat.mod_eq_of_lt (by omega)
            have hf_eq := hb.2.2.1 (by rw [hmod]; exact hq2) (by rw [hmod]; exact hq12)
            rw [hmod] at hf_eq
            have hlp_ge : Real.log ((n : ℝ) / ((n / p : ℕ) + 1 : ℝ)) ≤ Real.log p := by
              refine Real.log_le_log (by positivity) ?_
              have hltR : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) + 1 : ℝ) := by
                exact_mod_cast Nat.lt_mul_div_succ n hpr.pos
              rw [div_le_iff₀ (by positivity)]; linarith only [hltR]
            have hlog13 : Real.log (13 : ℝ) < 2.6 := by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have he : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have hpow : (2.718 : ℝ) ^ 13 < (Real.exp (2.6 : ℝ)) ^ 5 := by
                calc (2.718 : ℝ) ^ 13 < (Real.exp 1) ^ 13 :=
                      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
                  _ = Real.exp ((13 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 13).symm
                  _ = Real.exp ((5 : ℕ) * (2.6 : ℝ)) := by congr 1; norm_num
                  _ = (Real.exp (2.6 : ℝ)) ^ 5 := Real.exp_nat_mul 2.6 5
              by_contra hc; push Not at hc
              have h5p : (Real.exp (2.6 : ℝ)) ^ 5 ≤ (13 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hc 5
              have h13 : (13 : ℝ) ^ 5 < (2.718 : ℝ) ^ 13 := by norm_num
              linarith only [hpow, h5p, h13]
            have hlog1e6_gt : (13.8 : ℝ) < Real.log (1000000 : ℝ) := by
              rw [Real.lt_log_iff_exp_lt (by norm_num)]
              have he : Real.exp 1 < 2.7183 := by linarith only [Real.exp_one_lt_d9]
              have hpow : (Real.exp (13.8 : ℝ)) ^ 5 < (1000000 : ℝ) ^ 5 := by
                rw [← Real.exp_nat_mul]
                have h69 : (5 : ℕ) * (13.8 : ℝ) = (69 : ℕ) * 1 := by norm_num
                rw [h69, Real.exp_nat_mul]
                have h1 : (Real.exp 1) ^ 69 < (2.7183 : ℝ) ^ 69 :=
                  pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
                have h2 : (2.7183 : ℝ) ^ 69 < (1000000 : ℝ) ^ 5 := by norm_num
                linarith only [h1, h2]
              by_contra hc; push Not at hc
              exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hc 5) hpow
            have hlog_case : ∀ (k : ℕ) (w : ℝ) (fv : ℤ),
                Real.log ((n : ℝ) / ((k : ℝ) + 1)) ≤ Real.log p → 2 ≤ k → k ≤ 12 →
                f k = fv →
                0 ≤ w →
                (fv : ℝ) ≤ -60 * w * (Real.log (1000000 : ℝ) / (Real.log (1000000 : ℝ) - Real.log ((k : ℝ) + 1))) →
                (f k : ℝ) * Real.log p ≤ -60 * w * Real.log n := by
              intro k w fv hlp_ge_k hkl hku hfv hwk_nn hnum
              have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hlk_le : Real.log ((k : ℝ) + 1) ≤ Real.log 13 :=
                Real.log_le_log hkpos (by exact_mod_cast (by omega : k + 1 ≤ 13))
              have hlk_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith only [hkpos, show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)])
              have hln : Real.log (1000000 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) hnR
              have hd1 : 0 < Real.log (1000000 : ℝ) - Real.log ((k : ℝ) + 1) := by linarith only [hlog1e6_gt, hlog13, hlk_le]
              have hd2 : 0 < Real.log n - Real.log ((k : ℝ) + 1) := by linarith only [hd1, hln]
              have hdiv_eq : Real.log ((n : ℝ) / ((k : ℝ) + 1)) = Real.log n - Real.log ((k : ℝ) + 1) :=
                Real.log_div hnpos.ne' hkpos.ne'
              have hrr : Real.log n / (Real.log n - Real.log ((k : ℝ) + 1)) ≤
                  Real.log (1000000 : ℝ) / (Real.log (1000000 : ℝ) - Real.log ((k : ℝ) + 1)) := by
                rw [div_le_div_iff₀ hd2 hd1]; nlinarith only [hln, hlk_nn]
              rw [hfv]
              have h1 : (fv : ℝ) ≤ -60 * w * (Real.log n / (Real.log n - Real.log ((k : ℝ) + 1))) := by
                nlinarith only [hnum, hrr, hwk_nn]
              have h2 : -60 * w * (Real.log n / (Real.log n - Real.log ((k : ℝ) + 1))) * (Real.log n - Real.log ((k : ℝ) + 1)) =
                  -60 * w * Real.log n := by field_simp [hd2.ne']
              rw [hdiv_eq] at hlp_ge_k
              have hfv_np : (fv : ℝ) ≤ 0 := by
                have hpos_r : 0 ≤ Real.log (1000000 : ℝ) / (Real.log (1000000 : ℝ) - Real.log ((k : ℝ) + 1)) :=
                  div_nonneg (by linarith only [hlog1e6_gt]) hd1.le
                nlinarith only [hnum, hpos_r, hwk_nn]
              have hmul1 : (fv : ℝ) * Real.log p ≤ (fv : ℝ) * (Real.log n - Real.log ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonpos_left hlp_ge_k hfv_np
              have hmul2 : (fv : ℝ) * (Real.log n - Real.log ((k : ℝ) + 1)) ≤
                  (-60 * w * (Real.log n / (Real.log n - Real.log ((k : ℝ) + 1)))) * (Real.log n - Real.log ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right h1 hd2.le
              linarith only [hmul1, hmul2, h2]
            have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            have hl9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
            have hl10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            have hl12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
            generalize hq : n / p = q at hq2 hq12 hf_eq hlp_ge ⊢
            have hmul_le : ∀ (fv : ℝ) (w : ℝ) (lk : ℝ), 0 < Real.log 1000000 - lk →
                fv * (Real.log 1000000 - lk) ≤ -60 * w * Real.log 1000000 →
                fv ≤ -60 * w * (Real.log 1000000 / (Real.log 1000000 - lk)) := by
              intro fv w lk hd h
              rw [show -60 * w * (Real.log 1000000 / (Real.log 1000000 - lk)) = (-60 * w * Real.log 1000000) / (Real.log 1000000 - lk) by ring]
              exact (le_div_iff₀ hd).mpr h
            have h5_2u : Real.log 2 < 0.693148 := h5.2.1
            have h5_3u : Real.log 3 ≤ 46 / 29 * Real.log 2 := h5.2.2.2.1
            have h5_5u : Real.log 5 ≤ 72 / 31 * Real.log 2 := h5.2.2.2.2.2.1
            have hstep_q : ∀ (w : ℝ) (fv : ℤ),
                f q = fv →
                0 ≤ w →
                (fv : ℝ) ≤ -60 * w * (Real.log (1000000 : ℝ) / (Real.log (1000000 : ℝ) - Real.log ((q : ℝ) + 1))) →
                (f q : ℝ) * Real.log p ≤ -60 * w * Real.log n := by
              intro w fv hfv hwk_nn hnum
              exact hlog_case q w fv hlp_ge hq2 hq12 hfv hwk_nn hnum
            interval_cases q
            · exact hstep_q 0 0 hf_eq (by norm_num) (by norm_num)
            · exact hstep_q 1 (-67) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, hl4]) (by norm_num; rw [hl4]; linarith only [hlog1e6_gt, h5_2u]))
            · exact hstep_q 0 0 hf_eq (by norm_num) (by norm_num)
            · exact hstep_q 1 (-69) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, h5_3u, hl6]) (by norm_num; rw [hl6]; linarith only [hlog1e6_gt, h5_2u, h5_3u]))
            · exact hstep_q 0 0 hf_eq (by norm_num) (by norm_num)
            · exact hstep_q 1 (-71) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, hl8]) (by norm_num; rw [hl8]; linarith only [hlog1e6_gt, h5_2u]))
            · exact hstep_q 2 (-143) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, h5_3u, hl9]) (by norm_num; rw [hl9]; linarith only [hlog1e6_gt, h5_2u, h5_3u]))
            · exact hstep_q 1 (-73) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, h5_5u, hl10]) (by norm_num; rw [hl10]; linarith only [hlog1e6_gt, h5_2u, h5_5u]))
            · exact hstep_q 0 (-1) hf_eq (by norm_num) (by norm_num)
            · exact hstep_q 1 (-74) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, h5_2u, h5_3u, hl12]) (by norm_num; rw [hl12]; linarith only [hlog1e6_gt, h5_2u, h5_3u]))
            · exact hstep_q 2 (-148) hf_eq (by norm_num)
                (hmul_le _ _ _ (by norm_num; linarith only [hlog1e6_gt, hlog13]) (by norm_num; linarith only [hlog1e6_gt, hlog13]))
          · rw [if_neg hmid]
            by_cases hlow : p ≤ n / 27721
            · rw [if_pos hlow]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2.2.2.2) hlp_nn
            · rw [if_neg hlow]
              have hq13 : 13 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by omega)
              have hq27 : n / p ≤ 27720 := by
                have hlt : n < 27721 * p := by
                  have := Nat.lt_mul_div_succ n (by decide : 0 < 27721)
                  have hge : n / 27721 + 1 ≤ p := by omega
                  calc n < 27721 * (n / 27721 + 1) := this
                    _ ≤ 27721 * p := Nat.mul_le_mul_left 27721 hge
                have : n / p < 27721 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                omega
              exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (hb.2.2.2.1 hq13 hq27).2) hlp_nn
      have hrhs_eq : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
          (if n / 2 + 1 ≤ p then (40 : ℝ) * Real.log n else
           if n / 13 + 1 ≤ p then -60 * (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0) * Real.log n
           else if p ≤ n / 27721 then (40 : ℝ) * Real.log p
           else 0) =
          40 * Real.log n * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) -
          60 * Real.log n * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
            (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0)) +
          40 * ∑ p ∈ (range (n / 27721 + 1)).filter Nat.Prime, Real.log p := by
        have hdecomp : ∀ p ∈ (range (n + 1)).filter Nat.Prime,
            (if n / 2 + 1 ≤ p then (40 : ℝ) * Real.log n else
             if n / 13 + 1 ≤ p then -60 * (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0) * Real.log n
             else if p ≤ n / 27721 then (40 : ℝ) * Real.log p else 0) =
            (if n / 2 + 1 ≤ p then (40 : ℝ) * Real.log n else 0) +
            (if n / 13 + 1 ≤ p ∧ p ≤ n / 2 then -60 * (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0) * Real.log n else 0) +
            (if p ≤ n / 27721 then (40 : ℝ) * Real.log p else 0) := by
          intro p _
          by_cases h1 : n / 2 + 1 ≤ p
          · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega)]; ring
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : n / 13 + 1 ≤ p
            · rw [if_pos h2, if_pos ⟨h2, by omega⟩, if_neg (by omega)]; ring
            · have hnm : ¬ (n / 13 + 1 ≤ p ∧ p ≤ n / 2) := fun hc => h2 hc.1
              rw [if_neg h2, if_neg hnm]
              by_cases h3 : p ≤ n / 27721
              · rw [if_pos h3]; ring
              · rw [if_neg h3]; ring
        rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
            (if n / 2 + 1 ≤ p then (40 : ℝ) * Real.log n else 0) =
            40 * Real.log n * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have : ((range (n + 1)).filter Nat.Prime).filter (fun p => n / 2 + 1 ≤ p) =
              (Icc (n / 2 + 1) n).filter Nat.Prime := by
            ext p; simp only [mem_filter, mem_range, mem_Icc]; constructor
            · rintro ⟨⟨h1, hp⟩, h2⟩; exact ⟨⟨h2, by omega⟩, hp⟩
            · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, h1⟩
          rw [this]; ring
        have hs2 : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
            (if n / 13 + 1 ≤ p ∧ p ≤ n / 2 then -60 * (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0) * Real.log n else 0) =
            -60 * Real.log n * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
              (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0)) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have : ((range (n + 1)).filter Nat.Prime).filter (fun p => n / 13 + 1 ≤ p ∧ p ≤ n / 2) =
              (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime := by
            ext p; simp only [mem_filter, mem_range, mem_Icc]; constructor
            · rintro ⟨⟨_, hp⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hp⟩
            · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, h1, h2⟩
          rw [this]; refine Finset.sum_congr rfl fun p _ => by ring
        have hs3 : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
            (if p ≤ n / 27721 then (40 : ℝ) * Real.log p else 0) =
            40 * ∑ p ∈ (range (n / 27721 + 1)).filter Nat.Prime, Real.log p := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have : ((range (n + 1)).filter Nat.Prime).filter (fun p => p ≤ n / 27721) =
              (range (n / 27721 + 1)).filter Nat.Prime := by
            ext p; simp only [mem_filter, mem_range]; constructor
            · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
            · rintro ⟨hlt, hp⟩; exact ⟨⟨by have := Nat.div_le_self n 27721; omega, hp⟩, by omega⟩
          rw [this]
        rw [hs1, hs2, hs3]; ring
      have htail_bd : 40 * ∑ p ∈ (range (n / 27721 + 1)).filter Nat.Prime, Real.log p ≤ 0.003 * (n : ℝ) := by
        have ht := htheta_ub (n / 27721 : ℕ) (by positivity)
        rw [Nat.floor_natCast] at ht
        have hdiv_le : ((n / 27721 : ℕ) : ℝ) ≤ (n : ℝ) / 27721 := Nat.cast_div_le
        have hl4 : Real.log 4 < 1.39 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
        nlinarith
      linarith [Finset.sum_le_sum hterm]
    have h_j2 : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
        (∑ j ∈ Icc 2 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p ≤
        40 * Real.log 4 * (Real.sqrt n + (Real.log n / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      have hterm : ∀ p ∈ (range (n + 1)).filter Nat.Prime,
          (∑ j ∈ Icc 2 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p ≤
          (if p ≤ Nat.sqrt n then (40 : ℝ) * Real.log p else 0) +
          (if (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) then (40 : ℝ) * (Real.log n / Real.log 2) * Real.log p else 0) := by
        intro p hp
        have hpr := (mem_filter.mp hp).2
        have hlp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        by_cases hlog2 : Nat.log p n < 2
        · have hemp : Icc 2 (Nat.log p n) = ∅ := by ext j; simp; omega
          rw [hemp, Finset.sum_empty, zero_mul]
          split_ifs <;> positivity
        · push Not at hlog2
          have hp2 : p ^ 2 ≤ n := Nat.pow_log_le_self p (by omega) |>.trans' (Nat.pow_le_pow_right hpr.pos hlog2)
          have hpsq : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rwa [sq] at hp2)
          rw [if_pos hpsq]
          have hIcc : Icc 2 (Nat.log p n) = insert 2 (Icc 3 (Nat.log p n)) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), add_mul]
          have h2le : (f (n / p ^ 2) : ℝ) * Real.log p ≤ 40 * Real.log p := by
            have hdiv1 : 1 ≤ n / p ^ 2 := Nat.div_pos hp2 (pow_pos hpr.pos 2)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (cheb_f_bounds _ hdiv1).2.2.2.2.2) hlp_nn
          have h3le : (∑ j ∈ Icc 3 (Nat.log p n), (f (n / p ^ j) : ℝ)) * Real.log p ≤
              (if (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) then (40 : ℝ) * (Real.log n / Real.log 2) * Real.log p else 0) := by
            by_cases hlog3 : Nat.log p n < 3
            · have hemp : Icc 3 (Nat.log p n) = ∅ := by ext j; simp; omega
              rw [hemp, Finset.sum_empty, zero_mul]
              split_ifs <;> positivity
            · push Not at hlog3
              have hp3 : p ^ 3 ≤ n := Nat.pow_log_le_self p (by omega) |>.trans' (Nat.pow_le_pow_right hpr.pos hlog3)
              have hpcb : (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
                have hp3R : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hp3
                have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
                calc (p : ℝ) = ((p : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
                      rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_nn]; norm_num
                  _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hp3R (by norm_num)
              rw [if_pos hpcb]
              have hsum_le : ∑ j ∈ Icc 3 (Nat.log p n), (f (n / p ^ j) : ℝ) ≤
                  ((Icc 3 (Nat.log p n)).card : ℝ) * 40 := by
                have := Finset.sum_le_sum (s := Icc 3 (Nat.log p n)) fun j hj => show (f (n / p ^ j) : ℝ) ≤ 40 by
                  have hjp : p ^ j ≤ n := Nat.pow_log_le_self p (by omega) |>.trans'
                    (Nat.pow_le_pow_right hpr.pos (mem_Icc.mp hj).2)
                  exact_mod_cast (cheb_f_bounds _ (Nat.div_pos hjp (pow_pos hpr.pos j))).2.2.2.2.2
                simpa [Finset.sum_const, nsmul_eq_mul] using this
              have hcard_le : ((Icc 3 (Nat.log p n)).card : ℝ) ≤ Real.log n / Real.log 2 := by
                have hc : (Icc 3 (Nat.log p n)).card ≤ Nat.log 2 n := by
                  rw [Nat.card_Icc]
                  have hlog_mono : Nat.log p n ≤ Nat.log 2 n :=
                    Nat.le_log_of_pow_le (by omega) ((Nat.pow_le_pow_left hpr.two_le _).trans
                      (Nat.pow_log_le_self p (by omega)))
                  omega
                have h2pow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
                  exact_mod_cast Nat.pow_log_le_self 2 (by omega)
                have hll := Real.log_le_log (by positivity) h2pow
                rw [Real.log_pow] at hll
                have : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ (by linarith)).mpr hll
                exact le_trans (by exact_mod_cast hc) this
              nlinarith
          linarith
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib] at hs
      have hsq_bd : ∑ p ∈ (range (n + 1)).filter Nat.Prime, (if p ≤ Nat.sqrt n then (40 : ℝ) * Real.log p else 0) ≤
          40 * Real.log 4 * Real.sqrt n := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hsub : ((range (n + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n) ⊆
            (range (⌊Real.sqrt n⌋₊ + 1)).filter Nat.Prime := by
          intro p hp
          simp only [mem_filter, mem_range] at hp ⊢
          refine ⟨?_, hp.1.2⟩
          have : Nat.sqrt n ≤ ⌊Real.sqrt n⌋₊ :=
            Nat.le_floor (by rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le n)
          omega
        have hsum_sub : ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n), Real.log p ≤
            ∑ p ∈ (range (⌊Real.sqrt n⌋₊ + 1)).filter Nat.Prime, Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        nlinarith [htheta_ub (Real.sqrt n) (Real.sqrt_nonneg n)]
      have hcb_bd : ∑ p ∈ (range (n + 1)).filter Nat.Prime,
          (if (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) then (40 : ℝ) * (Real.log n / Real.log 2) * Real.log p else 0) ≤
          40 * Real.log 4 * ((Real.log n / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [← Finset.sum_filter (p := fun p : ℕ => (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)), ← Finset.mul_sum]
        have hsub : ((range (n + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)) ⊆
            (range (⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1)).filter Nat.Prime := by
          intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2)), hp.1.2⟩
        have hsum_sub : ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)), Real.log p ≤
            ∑ p ∈ (range (⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1)).filter Nat.Prime, Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        have hfac_nn : 0 ≤ (40 : ℝ) * (Real.log n / Real.log 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left (hsum_sub.trans (htheta_ub ((n : ℝ) ^ ((1 : ℝ) / 3)) (by positivity))) hfac_nn
        linarith only [hmul]
      linarith
    linarith
  -- Step 3B: Lower bound S using Stirling + 5-prime log bounds
  have hS_lb : 0.65 * (n : ℝ) - 2700 * Real.log n - 129000 ≤ S := by
    have h5 := five_prime_log_bounds
    have hlog_eq : ∀ (d : ℕ) (e2 e3 e5 e7 e11 : ℕ), d = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 →
        Real.log (d : ℝ) = (e2 : ℝ) * Real.log 2 + (e3 : ℝ) * Real.log 3 +
          (e5 : ℝ) * Real.log 5 + (e7 : ℝ) * Real.log 7 + (e11 : ℝ) * Real.log 11 := by
      intro d e2 e3 e5 e7 e11 hd
      have hdR : (d : ℝ) = (2 : ℝ) ^ e2 * (3 : ℝ) ^ e3 * (5 : ℝ) ^ e5 * (7 : ℝ) ^ e7 * (11 : ℝ) ^ e11 := by
        exact_mod_cast hd
      rw [hdR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    have hterm_lb : ∀ q ∈ cs,
        ((q.2 : ℝ) * ((n / q.1 : ℕ) : ℝ)) * Real.log n +
        (-(q.2 : ℝ) * ((n : ℝ) / q.1)) +
        (-(q.2 : ℝ) * (n : ℝ) / q.1) * Real.log q.1 +
        ((q.2 : ℝ) / 2) * Real.log n +
        (-(q.2 : ℝ) / 2) * Real.log q.1 +
        (if 0 ≤ q.2 then (0 : ℝ) else (q.2 : ℝ) * Real.log q.1) +
        (if 0 ≤ q.2 then (q.2 : ℝ) * (1 / 2) else (q.2 : ℝ)) +
        (if 0 ≤ q.2 then -(q.2 : ℝ) * (1 / 70) else (q.2 : ℝ) * (1 / 36)) ≤
        (q.2 : ℝ) * Real.log ((n / q.1).factorial) := by
      intro q hq
      have hq_range : 1 ≤ q.1 ∧ q.1 ≤ 27720 := by
        have : ∀ p ∈ cs, 1 ≤ p.1 ∧ p.1 ≤ 27720 := by decide
        exact this q hq
      have hq1_pos : (0 : ℝ) < q.1 := by exact_mod_cast hq_range.1
      have hx_ge : (36 : ℝ) ≤ (n : ℝ) / q.1 := by
        rw [le_div_iff₀ hq1_pos]
        have : (q.1 : ℝ) ≤ 27720 := by exact_mod_cast hq_range.2
        linarith
      have hfrac0 : 0 ≤ (n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ) := by
        linarith [Nat.cast_div_le (α := ℝ) (m := n) (n := q.1)]
      have hfrac1 : (n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ) ≤ 1 := by
        have hlt : n < q.1 * (n / q.1 + 1) := Nat.lt_mul_div_succ n hq_range.1
        have hltR : (n : ℝ) < (q.1 : ℝ) * (((n / q.1 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hq1_pos]; linarith
      have hm1 : 1 ≤ n / q.1 := by
        have : 36 ≤ n / q.1 := (Nat.le_div_iff_mul_le hq_range.1).mpr (by omega)
        omega
      have hfac := log_factorial_bounds (n / q.1) hm1
      have hfl := log_floor_diff_bounds ((n : ℝ) / q.1) (by linarith) ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) hfrac0 hfrac1
      have hsub_eq : (n : ℝ) / q.1 - ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) = ((n / q.1 : ℕ) : ℝ) := by ring
      rw [hsub_eq] at hfl
      have hlog_div_eq : Real.log ((n : ℝ) / q.1) = Real.log n - Real.log q.1 := Real.log_div hnpos.ne' hq1_pos.ne'
      have hlq_nn : 0 ≤ Real.log q.1 := Real.log_nonneg (by exact_mod_cast hq_range.1)
      have hinv1 : 1 / ((n : ℝ) / q.1) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) hx_ge
      have hinv2 : 1 / ((n : ℝ) / q.1 - 1) ≤ 1 / 35 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      by_cases hqc : 0 ≤ q.2
      · have hqcR : (0 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqc
        rw [if_pos hqc, if_pos hqc, if_pos hqc]
        have hstep : ((n : ℝ) / q.1) * Real.log ((n : ℝ) / q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log ((n : ℝ) / q.1) +
            (Real.log ((n : ℝ) / q.1) - 1 / 35) / 2 + 1 / 2 ≤ Real.log ((n / q.1).factorial) := by
          linarith [hfac.1, hfl.1, hfl.2.2.1]
        rw [hlog_div_eq] at hstep
        have hdrop : 0 ≤ ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1 := mul_nonneg hfrac0 hlq_nn
        have hmul : (q.2 : ℝ) * (((n : ℝ) / q.1) * (Real.log n - Real.log q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * (Real.log n - Real.log q.1) +
            (Real.log n - Real.log q.1 - 1 / 35) / 2 + 1 / 2) ≤ (q.2 : ℝ) * Real.log ((n / q.1).factorial) :=
          mul_le_mul_of_nonneg_left hstep hqcR
        have hdrop' : 0 ≤ (q.2 : ℝ) * (((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1) := mul_nonneg hqcR hdrop
        have hlin : ((q.2 : ℝ) * ((n / q.1 : ℕ) : ℝ)) * Real.log n +
            (-(q.2 : ℝ) * ((n : ℝ) / q.1)) +
            (-(q.2 : ℝ) * (n : ℝ) / q.1) * Real.log q.1 +
            (q.2 : ℝ) / 2 * Real.log n + (-(q.2 : ℝ) / 2) * Real.log q.1 +
            (q.2 : ℝ) * (1 / 2) + -(q.2 : ℝ) * (1 / 70) =
            (q.2 : ℝ) * (((n : ℝ) / q.1) * (Real.log n - Real.log q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * (Real.log n - Real.log q.1) +
            (Real.log n - Real.log q.1 - 1 / 35) / 2 + 1 / 2) -
            (q.2 : ℝ) * (((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1) := by ring
        linarith only [hmul, hdrop', hlin]
      · push Not at hqc
        have hqcR : (q.2 : ℝ) ≤ 0 := by exact_mod_cast hqc.le
        rw [if_neg (not_le_of_gt hqc), if_neg (not_le_of_gt hqc), if_neg (not_le_of_gt hqc)]
        have hstep : Real.log ((n / q.1).factorial) ≤
            ((n : ℝ) / q.1) * Real.log ((n : ℝ) / q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log ((n : ℝ) / q.1) +
            1 / 36 + Real.log ((n : ℝ) / q.1) / 2 + 1 := by
          linarith [hfac.2, hfl.2.1, hfl.2.2.2]
        rw [hlog_div_eq] at hstep
        have hdrop : ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1 ≤ Real.log q.1 := by nlinarith
        have hmul : (q.2 : ℝ) * (((n : ℝ) / q.1) * (Real.log n - Real.log q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * (Real.log n - Real.log q.1) +
            1 / 36 + (Real.log n - Real.log q.1) / 2 + 1) ≤ (q.2 : ℝ) * Real.log ((n / q.1).factorial) :=
          mul_le_mul_of_nonpos_left hstep hqcR
        have hdrop' : (q.2 : ℝ) * Real.log q.1 ≤ (q.2 : ℝ) * (((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1) :=
          mul_le_mul_of_nonpos_left hdrop hqcR
        have hlin : ((q.2 : ℝ) * ((n / q.1 : ℕ) : ℝ)) * Real.log n +
            (-(q.2 : ℝ) * ((n : ℝ) / q.1)) +
            (-(q.2 : ℝ) * (n : ℝ) / q.1) * Real.log q.1 +
            (q.2 : ℝ) / 2 * Real.log n + (-(q.2 : ℝ) / 2) * Real.log q.1 +
            (q.2 : ℝ) * Real.log q.1 + (q.2 : ℝ) + (q.2 : ℝ) * (1 / 36) =
            (q.2 : ℝ) * (((n : ℝ) / q.1) * (Real.log n - Real.log q.1) - (n : ℝ) / q.1 -
            ((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * (Real.log n - Real.log q.1) +
            1 / 36 + (Real.log n - Real.log q.1) / 2 + 1) -
            (q.2 : ℝ) * (((n : ℝ) / q.1 - ((n / q.1 : ℕ) : ℝ)) * Real.log q.1) +
            (q.2 : ℝ) * Real.log q.1 := by ring
        linarith only [hmul, hdrop', hlin]
    have hsum_le : ∀ (l : List (ℕ × ℤ)) (g1 g2 : ℕ × ℤ → ℝ),
        (∀ q ∈ l, g1 q ≤ g2 q) → (l.map g1).sum ≤ (l.map g2).sum := by
      intro l; induction l with
      | nil => intros; simp
      | cons a t ih =>
        intro g1 g2 h; simp only [List.map_cons, List.sum_cons]
        exact add_le_add (h a List.mem_cons_self) (ih g1 g2 fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hS_sum_lb := hsum_le cs _ _ hterm_lb
    have hmap_add : ∀ (l : List (ℕ × ℤ)) (g1 g2 : ℕ × ℤ → ℝ),
        (l.map fun q => g1 q + g2 q).sum = (l.map g1).sum + (l.map g2).sum := by
      intro l; induction l with
      | nil => intros; simp
      | cons a t ih => intro g1 g2; simp only [List.map_cons, List.sum_cons, ih]; ring
    have hmap_mul : ∀ (l : List (ℕ × ℤ)) (c : ℝ) (g : ℕ × ℤ → ℝ),
        (l.map fun q => g q * c).sum = (l.map g).sum * c := by
      intro l; induction l with
      | nil => intros; simp
      | cons a t ih => intro c g; simp only [List.map_cons, List.sum_cons, ih]; ring
    simp only [hmap_add, hmap_mul] at hS_sum_lb
    -- Evaluate each of the 7 constant list sums cleanly
    have hsum_fn : (cs.map fun q => (q.2 : ℝ) * ((n / q.1 : ℕ) : ℝ)).sum = (f n : ℝ) := by
      dsimp only [f]
      have hfold_add : ∀ (l : List (ℕ × ℤ)) (a : ℤ) (g : ℕ × ℤ → ℤ),
          l.foldl (fun acc p => acc + g p) a = a + (l.map g).sum := by
        intro l; induction l with
        | nil => intro a _; simp
        | cons p t ih => intro a g; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      rw [hfold_add cs 0, zero_add]
      have : ∀ l : List (ℕ × ℤ), ((l.map fun q => q.2 * ((n / q.1 : ℕ) : ℤ)).sum : ℝ) =
          (l.map fun q => (q.2 : ℝ) * ((n / q.1 : ℕ) : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
      exact (this cs).symm
    have hsum_neg_inv0 : (cs.map fun q => -(q.2 : ℝ) * ((n : ℝ) / q.1)).sum = 0 := by
      have h0 : (cs.map fun q => (q.2 : ℝ) * ((27720 / q.1 : ℕ) : ℝ)).sum = 0 := by
        have hi : (cs.map fun q => q.2 * ((27720 / q.1 : ℕ) : ℤ)).sum = 0 := by decide
        have hc : ∀ l : List (ℕ × ℤ), ((l.map fun q => q.2 * ((27720 / q.1 : ℕ) : ℤ)).sum : ℝ) =
            (l.map fun q => (q.2 : ℝ) * ((27720 / q.1 : ℕ) : ℝ)).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
        rw [← hc cs, hi]; simp
      have hd : ∀ l : List (ℕ × ℤ), (∀ q ∈ l, q.1 ∣ 27720 ∧ 0 < q.1) →
          (l.map fun q => -(q.2 : ℝ) * ((n : ℝ) / q.1)).sum =
          -((n : ℝ) / 27720) * (l.map fun q => (q.2 : ℝ) * ((27720 / q.1 : ℕ) : ℝ)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hl
          obtain ⟨hdvd, hpos⟩ := hl a List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
          have hcast : ((27720 / a.1 : ℕ) : ℝ) = 27720 / (a.1 : ℝ) := by
            rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne')]; norm_num
          rw [hcast]; field_simp [show (a.1 : ℝ) ≠ 0 by exact_mod_cast hpos.ne']; ring
      have hall : ∀ q ∈ cs, q.1 ∣ 27720 ∧ 0 < q.1 := by decide
      rw [hd cs hall, h0, mul_zero]
    have hsum_c : (cs.map fun q => (q.2 : ℝ) / 2).sum = 5313 / 2 := by
      have hi : (cs.map Prod.snd).sum = 5313 := by decide
      have : ∀ l : List (ℕ × ℤ), (l.map fun q => (q.2 : ℝ) / 2).sum = ((l.map Prod.snd).sum : ℝ) / 2 := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]; ring
      rw [this cs, hi]; norm_num
    have hsum_trap : (cs.map fun q => if 0 ≤ q.2 then (q.2 : ℝ) * (1 / 2) else (q.2 : ℝ)).sum = -5518.5 := by
      have hi : (cs.map fun q => if 0 ≤ q.2 then q.2 else (2 : ℤ) * q.2).sum = -11037 := by decide
      have : ∀ l : List (ℕ × ℤ), (l.map fun q => if 0 ≤ q.2 then (q.2 : ℝ) * (1 / 2) else (q.2 : ℝ)).sum =
          ((l.map fun q => if 0 ≤ q.2 then q.2 else (2 : ℤ) * q.2).sum : ℝ) / 2 := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]; split_ifs <;> push_cast <;> ring
      rw [this cs, hi]; norm_num
    have hsum_gap : (cs.map fun q => if 0 ≤ q.2 then -(q.2 : ℝ) * (1 / 70) else (q.2 : ℝ) * (1 / 36)).sum ≥ -1000 := by
      have hi : (cs.map fun q => if 0 ≤ q.2 then -q.2 else (2 : ℤ) * q.2).sum = -54363 := by decide
      have hge : ∀ q ∈ cs, (if 0 ≤ q.2 then -(q.2 : ℝ) else 2 * (q.2 : ℝ)) / 70 ≤
          (if 0 ≤ q.2 then -(q.2 : ℝ) * (1 / 70) else (q.2 : ℝ) * (1 / 36)) := by
        intro q _; split_ifs with h
        · linarith
        · have : (q.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
          linarith
      have hs := hsum_le cs _ _ hge
      have : ∀ l : List (ℕ × ℤ), (l.map fun q => (if 0 ≤ q.2 then -(q.2 : ℝ) else 2 * (q.2 : ℝ)) / 70).sum =
          ((l.map fun q => if 0 ≤ q.2 then -q.2 else (2 : ℤ) * q.2).sum : ℝ) / 70 := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]; split_ifs <;> push_cast <;> ring
      rw [this cs, hi] at hs; linarith
    -- Reduce the 3 log sums via csF to exact 5-prime linear combinations!
    have hcsF_eq : csF.map (fun t => (t.1, t.2.1)) = cs := by decide
    have hcsF_fac : ∀ t ∈ csF, t.1 = 2 ^ t.2.2.1 * 3 ^ t.2.2.2.1 * 5 ^ t.2.2.2.2.1 * 7 ^ t.2.2.2.2.2.1 * 11 ^ t.2.2.2.2.2.2 ∧ t.1 ∣ 27720 ∧ 0 < t.1 := by decide
    have hsum_margin : (cs.map fun q => (-(q.2 : ℝ) * (n : ℝ) / q.1) * Real.log q.1).sum ≥ 0.65 * (n : ℝ) := by
      have h1 : (cs.map fun q => (-(q.2 : ℝ) * (n : ℝ) / q.1) * Real.log q.1).sum =
          ((n : ℝ) / 27720) * (csF.map fun t => (-(t.2.1 : ℝ) * ((27720 / t.1 : ℕ) : ℝ)) *
            ((t.2.2.1 : ℝ) * Real.log 2 + (t.2.2.2.1 : ℝ) * Real.log 3 +
             (t.2.2.2.2.1 : ℝ) * Real.log 5 + (t.2.2.2.2.2.1 : ℝ) * Real.log 7 +
             (t.2.2.2.2.2.2 : ℝ) * Real.log 11)).sum := by
        rw [← hcsF_eq, List.map_map]
        have : ∀ l : List (ℕ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (∀ t ∈ l, t.1 = 2 ^ t.2.2.1 * 3 ^ t.2.2.2.1 * 5 ^ t.2.2.2.2.1 * 7 ^ t.2.2.2.2.2.1 * 11 ^ t.2.2.2.2.2.2 ∧ t.1 ∣ 27720 ∧ 0 < t.1) →
            (l.map fun t => (-(t.2.1 : ℝ) * (n : ℝ) / t.1) * Real.log t.1).sum =
            ((n : ℝ) / 27720) * (l.map fun t => (-(t.2.1 : ℝ) * ((27720 / t.1 : ℕ) : ℝ)) *
              ((t.2.2.1 : ℝ) * Real.log 2 + (t.2.2.2.1 : ℝ) * Real.log 3 +
               (t.2.2.2.2.1 : ℝ) * Real.log 5 + (t.2.2.2.2.2.1 : ℝ) * Real.log 7 +
               (t.2.2.2.2.2.2 : ℝ) * Real.log 11)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons t r ih =>
            intro hl
            obtain ⟨hf, hdvd, hpos⟩ := hl t List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
            have hcast : ((27720 / t.1 : ℕ) : ℝ) = 27720 / (t.1 : ℝ) := by
              rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne')]; norm_num
            rw [hlog_eq t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 hf, hcast]
            field_simp [show (t.1 : ℝ) ≠ 0 by exact_mod_cast hpos.ne']
        exact this csF hcsF_fac
      have hlin : (csF.map fun t => (-(t.2.1 : ℝ) * ((27720 / t.1 : ℕ) : ℝ)) *
            ((t.2.2.1 : ℝ) * Real.log 2 + (t.2.2.2.1 : ℝ) * Real.log 3 +
             (t.2.2.2.2.1 : ℝ) * Real.log 5 + (t.2.2.2.2.2.1 : ℝ) * Real.log 7 +
             (t.2.2.2.2.2.2 : ℝ) * Real.log 11)).sum =
          (138498 : ℝ) * Real.log 2 - 105615 * Real.log 3 + 18780 * Real.log 5 -
          60123 * Real.log 7 + 52184 * Real.log 11 := by
        have h2 : (csF.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.1 : ℤ)).sum = 138498 := by decide
        have h3 : (csF.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.1 : ℤ)).sum = -105615 := by decide
        have h5' : (csF.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.1 : ℤ)).sum = 18780 := by decide
        have h7 : (csF.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.2.1 : ℤ)).sum = -60123 := by decide
        have h11 : (csF.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.2.2 : ℤ)).sum = 52184 := by decide
        have hdist : ∀ l : List (ℕ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (l.map fun t => (-(t.2.1 : ℝ) * ((27720 / t.1 : ℕ) : ℝ)) *
              ((t.2.2.1 : ℝ) * Real.log 2 + (t.2.2.2.1 : ℝ) * Real.log 3 +
               (t.2.2.2.2.1 : ℝ) * Real.log 5 + (t.2.2.2.2.2.1 : ℝ) * Real.log 7 +
               (t.2.2.2.2.2.2 : ℝ) * Real.log 11)).sum =
            ((l.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.1 : ℤ)).sum : ℝ) * Real.log 2 +
            ((l.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 3 +
            ((l.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 5 +
            ((l.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 7 +
            ((l.map fun t => -t.2.1 * (27720 / t.1 : ℕ) * (t.2.2.2.2.2.2 : ℤ)).sum : ℝ) * Real.log 11 := by
          intro l; induction l with
          | nil => simp
          | cons t r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, ih]; ring
        rw [hdist csF, h2, h3, h5', h7, h11]; push_cast; ring
      have hm_lb : (138498 : ℝ) * Real.log 2 - 105615 * Real.log 3 + 18780 * Real.log 5 -
          60123 * Real.log 7 + 52184 * Real.log 11 ≥ 0.65 * 27720 := by
        linarith only [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2]
      rw [h1, hlin]; nlinarith only [hm_lb, hnpos]
    have hsum_half : (cs.map fun q => (-(q.2 : ℝ) / 2) * Real.log q.1).sum ≥ -26000 := by
      have h1 : (cs.map fun q => (-(q.2 : ℝ) / 2) * Real.log q.1).sum =
          ((-14791 : ℝ) * Real.log 2 - 10181 * Real.log 3 - 3886 * Real.log 5 -
            5463 * Real.log 7 - 5170 * Real.log 11) / 2 := by
        rw [← hcsF_eq, List.map_map]
        have h2 : (csF.map fun t => -t.2.1 * (t.2.2.1 : ℤ)).sum = -14791 := by decide
        have h3 : (csF.map fun t => -t.2.1 * (t.2.2.2.1 : ℤ)).sum = -10181 := by decide
        have h5' : (csF.map fun t => -t.2.1 * (t.2.2.2.2.1 : ℤ)).sum = -3886 := by decide
        have h7 : (csF.map fun t => -t.2.1 * (t.2.2.2.2.2.1 : ℤ)).sum = -5463 := by decide
        have h11 : (csF.map fun t => -t.2.1 * (t.2.2.2.2.2.2 : ℤ)).sum = -5170 := by decide
        have hdist : ∀ l : List (ℕ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (∀ t ∈ l, t.1 = 2 ^ t.2.2.1 * 3 ^ t.2.2.2.1 * 5 ^ t.2.2.2.2.1 * 7 ^ t.2.2.2.2.2.1 * 11 ^ t.2.2.2.2.2.2 ∧ t.1 ∣ 27720 ∧ 0 < t.1) →
            (l.map fun t => (-(t.2.1 : ℝ) / 2) * Real.log t.1).sum =
            (((l.map fun t => -t.2.1 * (t.2.2.1 : ℤ)).sum : ℝ) * Real.log 2 +
             ((l.map fun t => -t.2.1 * (t.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 3 +
             ((l.map fun t => -t.2.1 * (t.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 5 +
             ((l.map fun t => -t.2.1 * (t.2.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 7 +
             ((l.map fun t => -t.2.1 * (t.2.2.2.2.2.2 : ℤ)).sum : ℝ) * Real.log 11) / 2 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons t r ih =>
            intro hl
            simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
              ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
              hlog_eq t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 (hl t List.mem_cons_self).1]
            ring
        change (csF.map fun t => (-(t.2.1 : ℝ) / 2) * Real.log t.1).sum = _
        rw [hdist csF hcsF_fac, h2, h3, h5', h7, h11]; push_cast; ring
      rw [h1]; linarith only [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
        h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2]
    have hsum_neglog : (cs.map fun q => if 0 ≤ q.2 then (0 : ℝ) else (q.2 : ℝ) * Real.log q.1).sum ≥ -96000 := by
      have h1 : (cs.map fun q => if 0 ≤ q.2 then (0 : ℝ) else (q.2 : ℝ) * Real.log q.1).sum =
          (-23801 : ℝ) * Real.log 2 - 18044 * Real.log 3 - 11216 * Real.log 5 -
          9076 * Real.log 7 - 9851 * Real.log 11 := by
        rw [← hcsF_eq, List.map_map]
        have h2' : (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.1 : ℤ)).sum = -23801 := by decide
        have h3 : (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.1 : ℤ)).sum = -18044 := by decide
        have h5' : (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.1 : ℤ)).sum = -11216 := by decide
        have h7 : (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.2.1 : ℤ)).sum = -9076 := by decide
        have h11 : (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.2.2 : ℤ)).sum = -9851 := by decide
        have hdist : ∀ l : List (ℕ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (∀ t ∈ l, t.1 = 2 ^ t.2.2.1 * 3 ^ t.2.2.2.1 * 5 ^ t.2.2.2.2.1 * 7 ^ t.2.2.2.2.2.1 * 11 ^ t.2.2.2.2.2.2 ∧ t.1 ∣ 27720 ∧ 0 < t.1) →
            (l.map fun t => if 0 ≤ t.2.1 then (0 : ℝ) else (t.2.1 : ℝ) * Real.log t.1).sum =
            ((l.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.1 : ℤ)).sum : ℝ) * Real.log 2 +
            ((l.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 3 +
            ((l.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 5 +
            ((l.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.2.1 : ℤ)).sum : ℝ) * Real.log 7 +
            ((l.map fun t => if 0 ≤ t.2.1 then (0 : ℤ) else t.2.1 * (t.2.2.2.2.2.2 : ℤ)).sum : ℝ) * Real.log 11 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons t r ih =>
            intro hl
            simp only [List.map_cons, List.sum_cons, Int.cast_add,
              ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
              hlog_eq t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 (hl t List.mem_cons_self).1]
            split_ifs <;> push_cast <;> ring
        change (csF.map fun t => if 0 ≤ t.2.1 then (0 : ℝ) else (t.2.1 : ℝ) * Real.log t.1).sum = _
        rw [hdist csF hcsF_fac, h2', h3, h5', h7, h11]; push_cast; ring
      rw [h1]; linarith only [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
        h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2]
    have hfn_lo : (-5353 : ℝ) ≤ (f n : ℝ) := by
      exact_mod_cast (cheb_f_bounds n (by omega)).2.2.2.2.1
    rw [hsum_fn, hsum_neg_inv0, add_zero, hsum_c, hsum_trap] at hS_sum_lb
    nlinarith
  -- Step 3C: Elementary polynomial comparison with t = n^(1/6) ≥ 10
  have hcomb : 0 < 0.647 * (n : ℝ) - 2700 * Real.log n - 129000 -
      40 * Real.log 4 * (Real.sqrt n + (Real.log n / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    let t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
    have ht10 : 10 ≤ t := by
      calc (10 : ℝ) = ((10 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have htpos : 0 < t := by linarith
    have ht6 : t ^ 6 = (n : ℝ) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
    have ht3 : t ^ 3 = Real.sqrt n := by
      dsimp only [t]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
    have ht2 : t ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
    have hlogt : Real.log t ≤ 1.4 + 0.1 * t := by
      have h1 : Real.log (t / 10) ≤ t / 10 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div htpos.ne' (by norm_num)] at h1
      have hl10 : Real.log (10 : ℝ) ≤ 2.4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.718 : ℝ) ^ 12 < (Real.exp (2.4 : ℝ)) ^ 5 := by
          calc (2.718 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
                pow_lt_pow_left₀ he (by norm_num) (by norm_num)
            _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
            _ = Real.exp ((5 : ℕ) * (2.4 : ℝ)) := by congr 1; norm_num
            _ = (Real.exp (2.4 : ℝ)) ^ 5 := Real.exp_nat_mul 2.4 5
        by_contra hc; push Not at hc
        have hle5 : (Real.exp (2.4 : ℝ)) ^ 5 ≤ (10 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le hc.le 5
        have h10 : (10 : ℝ) ^ 5 < (2.718 : ℝ) ^ 12 := by norm_num
        linarith
      linarith
    have hlogn_ub : Real.log n ≤ 8.4 + 0.6 * t := by
      have : Real.log n = 6 * Real.log t := by rw [← ht6, Real.log_pow]; norm_num
      linarith
    have hl4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hl4_ub : 40 * Real.log 4 ≤ 56 := by linarith [five_prime_log_bounds.2.1]
    have hrat_eq : 40 * Real.log 4 * (Real.log n / Real.log 2) = 80 * Real.log n := by
      rw [hl4]; field_simp [(by linarith [five_prime_log_bounds.1] : Real.log 2 ≠ 0)]; ring
    have hpoly : 0 < 0.647 * t ^ 6 - 104 * t ^ 3 - 672 * t ^ 2 - 1620 * t - 151680 := by
      have h1 : 0 ≤ (t - 10) * (t ^ 5 + 10 * t ^ 4 + 100 * t ^ 3 + 1000 * t ^ 2 + 10000 * t + 100000) := by
        nlinarith [pow_nonneg htpos.le 2, pow_nonneg htpos.le 3, pow_nonneg htpos.le 4]
      have h2 : t ^ 3 ≥ 1000 := by nlinarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ht10 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ht10 4,
        sq_nonneg (t - 10)]
    have hmul_rw : 40 * Real.log 4 * (Real.sqrt n + Real.log n / Real.log 2 * (n : ℝ) ^ ((1 : ℝ) / 3)) =
        40 * Real.log 4 * t ^ 3 + 80 * Real.log n * t ^ 2 := by
      rw [← ht3, ← ht2, mul_add, ← mul_assoc, hrat_eq]
    rw [hmul_rw]
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg htpos.le 3
    have h1 : 40 * Real.log 4 * t ^ 3 ≤ 56 * t ^ 3 := mul_le_mul_of_nonneg_right hl4_ub ht3_nn
    have h2 : 80 * Real.log n * t ^ 2 ≤ (672 + 48 * t) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlogn_ub (show 0 ≤ 80 * t ^ 2 by positivity)
      linarith only [this]
    have h3 : (672 + 48 * t) * t ^ 2 = 672 * t ^ 2 + 48 * t ^ 3 := by ring
    rw [h3] at h2
    have h4 : 2700 * Real.log n ≤ 22680 + 1620 * t := by linarith only [hlogn_ub]
    linarith only [hpoly, ht6, h1, h2, h4]
  have hpos_diff : 0 < 2 * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) -
      3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
        (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0)) := by
    have hlin : 0 < Real.log n * 20 * (2 * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) -
        3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
          (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0))) := by
      linarith only [hS_ub, hS_lb, hcomb]
    nlinarith only [hlin, hlogn_pos]
  have hcast_eq : (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
        (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℝ) | 8 | 12 => 2 | _ => 0)) =
      ((∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
        (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0) : ℕ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun p _ => by split <;> norm_num
  rw [hcast_eq] at hpos_diff
  have : (3 : ℝ) * ((∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0) : ℕ) : ℝ) ≤
      2 * (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℝ) := by linarith
  exact_mod_cast this

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a351386_R2.H3 := by
  intro h1 h2 n hn _ r f hf
  obtain ⟨hf2, hf3, hf5, hf7, hf11⟩ := state23_primes hf
  have hbound : 3 * (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0))
      ≤ 2 * ((Icc (n / 2 + 1) n).filter Nat.Prime).card := by
    by_cases h50 : n < 50000
    · exact h1 n hn h50
    · by_cases h1e6 : n < 1000000
      · exact h2 n (by omega) h1e6
      · exact h3_large n (by omega)
  have hS_val : ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
      |(∑ i ∈ Icc 1 k, if digit f i then (1 : ℤ) else -1)| =
      ((match k with | 1 | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0) : ℤ) := by
    intro k hk1 hk2
    have hdig : ∀ i : ℕ, 1 ≤ i → i ≤ 12 →
        digit f i = decide (Even i.primeFactorsList.length) := by
      intro i hi1 hi2
      unfold digit; congr 1; congr 1
      have hflt : i.primeFactorsList.filter (fun p => decide (f p = false)) = i.primeFactorsList := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactorsList hp
        have hle : p ≤ 12 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)).trans hi2
        have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
          interval_cases p
          · exact absurd hpr (by decide)
          · exact absurd hpr (by decide)
          · left; rfl
          · right; left; rfl
          · exact absurd hpr (by decide)
          · right; right; left; rfl
          · exact absurd hpr (by decide)
          · right; right; right; left; rfl
          · exact absurd hpr (by decide)
          · exact absurd hpr (by decide)
          · exact absurd hpr (by decide)
          · right; right; right; right; rfl
          · exact absurd hpr (by decide)
        rw [decide_eq_true_eq]
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [hf2, hf3, hf5, hf7, hf11]
      rw [hflt]
    have hcong : ∑ i ∈ Icc 1 k, (if digit f i then (1 : ℤ) else -1) =
        ∑ i ∈ Icc 1 k, (if Even (match i with
          | 1 => ([] : List ℕ) | 2 => [2] | 3 => [3] | 4 => [2, 2] | 5 => [5] | 6 => [2, 3]
          | 7 => [7] | 8 => [2, 2, 2] | 9 => [3, 3] | 10 => [2, 5] | 11 => [11] | 12 => [2, 2, 3]
          | _ => []).length then (1 : ℤ) else -1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_Icc] at hi
      have hpf := pf24_eq i hi.1 (by omega)
      have hdig' := hdig i hi.1 (hi.2.trans hk2)
      rw [hdig', hpf]
      have h12 : i ≤ 12 := hi.2.trans hk2
      interval_cases i <;> simp
    rw [hcong]; interval_cases k <;> decide
  have hsum_eq : (∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
      |(∑ i ∈ Icc 1 (n / p), if digit f i then (1 : ℤ) else -1)|) =
      ((∑ p ∈ (Icc (n / 13 + 1) (n / 2)).filter Nat.Prime,
        (match n / p with | 3 | 5 | 7 | 9 | 11 => (1 : ℕ) | 8 | 12 => 2 | _ => 0) : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    rw [mem_Icc] at hmem
    have hq2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by omega)
    have hq12 : n / p ≤ 12 := by
      have hlt : n < p * 13 := by
        have := Nat.lt_mul_div_succ n (by decide : 0 < 13); omega
      have : n / p < 13 := Nat.div_lt_of_lt_mul hlt
      omega
    rw [hS_val (n / p) (by omega) hq12]
    generalize hq : n / p = q at hq2 hq12 ⊢
    interval_cases q <;> norm_num
  rw [hsum_eq]; exact_mod_cast hbound

end OMA.R_oeis_a351386_R2_H3_R1
