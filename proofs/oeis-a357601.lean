import OMAStatements.S_oeis_a357601

namespace OMA.A357601Proof

open OMA.S_oeis_a357601

private def S (l : List ℕ) (t : ℕ) : Set ℕ := {v | v.divisors.card = t ∧ v ∉ l}

private def kk (N : ℕ) : ℕ := N - 2 ^ Nat.log 2 N

private noncomputable def D (N : ℕ) : ℕ := (a N).divisors.card

private theorem pre_eq_map (n : ℕ) : pre n = (List.range n).map (fun i => a (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre, List.range_succ, List.map_append, ← ih]
    simp only [List.map_cons, List.map_nil]
    have : a (n + 1) = (pre (n + 1)).getLastD 0 := rfl
    rw [this, pre, List.getLastD_concat]

private theorem mem_pre (n k : ℕ) : k ∈ pre n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = k := by
  rw [pre_eq_map, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    exact ⟨j - 1, List.mem_range.mpr (by omega), by show a (j - 1 + 1) = a j; rw [Nat.sub_add_cancel hj1]⟩

private theorem getD_pre (n i : ℕ) (hi : i < n) : (pre n).getD i 0 = a (i + 1) := by
  rw [pre_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem kk_spec {N : ℕ} (hN : 1 ≤ N) (hnf : N ≠ 2 ^ Nat.log 2 N) :
    1 ≤ kk N ∧ kk N < N ∧ Nat.log 2 (kk N) < Nat.log 2 N := by
  have h1 := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have h3 : 0 < 2 ^ Nat.log 2 N := Nat.two_pow_pos _
  rw [pow_succ] at h2
  refine ⟨by unfold kk; omega, by unfold kk; omega, Nat.log_lt_of_lt_pow (by unfold kk; omega) (by unfold kk; omega)⟩

private theorem a_forced (N : ℕ) (hN : 1 ≤ N) (hf : N = 2 ^ Nat.log 2 N) : a N = N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  change (pre (n + 1)).getLastD 0 = n + 1
  rw [pre, List.getLastD_concat, if_pos hf]

private theorem a_nonforced {N : ℕ} (hN : 1 ≤ N) (hnf : N ≠ 2 ^ Nat.log 2 N) :
    a N = sInf (S (pre (N - 1)) (D (kk N) + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hk1, hk2, _⟩ := kk_spec hN hnf
  change (pre (n + 1)).getLastD 0 = sInf (S (pre n) (D (kk (n + 1)) + 1))
  rw [pre, List.getLastD_concat, if_neg hnf]
  have hg := getD_pre n (kk (n + 1) - 1) (by omega)
  rw [Nat.sub_add_cancel hk1] at hg
  change sInf (S (pre n) (((pre n).getD (kk (n + 1) - 1) 0).divisors.card + 1)) = _
  rw [hg]; rfl

private theorem a_mem {N : ℕ} (hN : 1 ≤ N) (hnf : N ≠ 2 ^ Nat.log 2 N) (hk : 1 ≤ D (kk N)) :
    a N ∈ S (pre (N - 1)) (D (kk N) + 1) := by
  rw [a_nonforced hN hnf]
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes ((pre (N - 1)).sum + 1)
  refine Nat.sInf_mem ⟨q ^ D (kk N), ?_, fun hmem => ?_⟩
  · rw [Nat.divisors_prime_pow hq2, Finset.card_map, Finset.card_range]
  · have := List.le_sum_of_mem hmem
    have := Nat.le_self_pow (by omega : D (kk N) ≠ 0) q
    omega

private theorem a_le_of_mem {N v : ℕ} (hN : 1 ≤ N) (hnf : N ≠ 2 ^ Nat.log 2 N)
    (hv : v ∈ S (pre (N - 1)) (D (kk N) + 1)) : a N ≤ v := by
  rw [a_nonforced hN hnf]; exact Nat.sInf_le hv

private theorem D_forced {N : ℕ} (hN : 1 ≤ N) (hf : N = 2 ^ Nat.log 2 N) : D N = Nat.log 2 N + 1 := by
  have h : (2 ^ Nat.log 2 N).divisors.card = Nat.log 2 N + 1 := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  rw [D, a_forced N hN hf]
  simpa only [← hf] using h

private theorem D_bounds (N : ℕ) : 1 ≤ N → 1 ≤ D N ∧ D N ≤ Nat.log 2 N + 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hf : N = 2 ^ Nat.log 2 N
    · rw [D_forced hN hf]; omega
    · obtain ⟨hk1, hk2, hlog⟩ := kk_spec hN hf
      obtain ⟨h1, h2⟩ := ih (kk N) hk2 hk1
      have hD : D N = D (kk N) + 1 := (a_mem hN hf h1).1
      omega

private theorem a_pos (N : ℕ) (hN : 1 ≤ N) : 1 ≤ a N := by
  have h := (D_bounds N hN).1
  by_contra hc
  have h0 : a N = 0 := by omega
  simp [D, h0] at h

private theorem a_ne {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  by_cases hf : j = 2 ^ Nat.log 2 j
  · have hD : D i = Nat.log 2 j + 1 := by
      have := D_forced (by omega) hf
      simpa [D, h] using this
    have := (D_bounds i hi).2
    have := Nat.pow_le_of_le_log (by omega : i ≠ 0) (show Nat.log 2 j ≤ Nat.log 2 i by omega)
    omega
  · have hpos := (D_bounds (kk j) (kk_spec (by omega) hf).1).1
    exact (a_mem (by omega) hf hpos).2 ((mem_pre _ _).mpr ⟨i, hi, by omega, h⟩)

private theorem a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (a_ne hi hlt)
  · exact heq
  · exact absurd h.symm (a_ne hj hgt)

private theorem surj (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hcon
  have hmiss : ∀ n, 1 ≤ n → a n ≠ m := fun n hn h => hcon ⟨n, hn, h⟩
  by_cases hc : m.divisors.card ≤ 1
  · have hm1 : m = 1 := Finset.card_le_one.mp hc m (Nat.mem_divisors_self m (by omega)) 1
      (Nat.one_mem_divisors.mpr (by omega))
    exact hmiss 1 le_rfl (by rw [a_forced 1 le_rfl (by simp), hm1])
  · obtain ⟨s, hs⟩ : ∃ s, m.divisors.card = s + 2 := ⟨m.divisors.card - 2, by omega⟩
    let idx (M : ℕ) := 2 ^ (s + 1 + M) + 2 ^ s
    have h0 : 0 < 2 ^ s := Nat.two_pow_pos s
    have hkey : ∀ M, a (idx M) < m := fun M => by
      have hlt : 2 ^ s < 2 ^ (s + 1 + M) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      have hlog : Nat.log 2 (idx M) = s + 1 + M :=
        Nat.log_eq_of_pow_le_of_lt_pow (by dsimp [idx]; omega) (by dsimp [idx]; rw [pow_succ]; omega)
      have hnf : idx M ≠ 2 ^ Nat.log 2 (idx M) := by rw [hlog]; dsimp [idx]; omega
      have hkk : kk (idx M) = 2 ^ s := by unfold kk; rw [hlog]; dsimp [idx]; omega
      have hmem : m ∈ S (pre (idx M - 1)) (D (kk (idx M)) + 1) := by
        rw [hkk, D_forced Nat.one_le_two_pow (by rw [Nat.log_pow Nat.one_lt_two]),
          Nat.log_pow Nat.one_lt_two]
        exact ⟨by omega, fun h => by obtain ⟨j, hj1, _, hj3⟩ := (mem_pre _ m).mp h; exact hmiss j hj1 hj3⟩
      have := a_le_of_mem (by dsimp [idx]; omega) hnf hmem
      have := hmiss (idx M) (by dsimp [idx]; omega)
      omega
    have hc2 := Finset.card_le_card_of_injOn (s := Finset.range (m + 1)) (t := Finset.range m)
      (fun M => a (idx M))
      (fun M _ => Finset.mem_range.mpr (hkey M))
      (fun M1 _ M2 _ h => by
        have p1 := Nat.two_pow_pos (s + 1 + M1)
        have p2 := Nat.two_pow_pos (s + 1 + M2)
        have heq := a_inj _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega) h
        have := Nat.pow_right_injective (le_refl 2) (show 2 ^ (s + 1 + M1) = 2 ^ (s + 1 + M2) by dsimp [idx] at heq; omega)
        omega)
    rw [Finset.card_range, Finset.card_range] at hc2
    omega

private theorem eq_two_of_forced_prime {x : ℕ} (hx : 1 ≤ x) (hf : x = 2 ^ Nat.log 2 x)
    (hp : (a x).Prime) : x = 2 := by
  have h1 := D_forced hx hf
  have h2 : D x = 2 := by rw [D, Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
  rw [show Nat.log 2 x = 1 by omega, pow_one] at hf
  exact hf

private theorem primes_order (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hpi : (a i).Prime)
    (hpj : (a j).Prime) : a i < a j := by
  by_cases hfj : j = 2 ^ Nat.log 2 j
  · have := eq_two_of_forced_prime (by omega) hfj hpj
    rw [show i = 1 by omega, a_forced 1 le_rfl (by simp)] at hpi
    exact absurd hpi Nat.not_prime_one
  · by_cases hfi : i = 2 ^ Nat.log 2 i
    · have h2 := eq_two_of_forced_prime hi hfi hpi
      have hne := a_ne hi hij
      have := hpj.two_le
      rw [a_forced i hi hfi, h2] at hne ⊢; omega
    · have hmem : a j ∈ S (pre (i - 1)) (D (kk i) + 1) := by
        refine ⟨?_, fun hm => by obtain ⟨j', hj1, hj2, hj3⟩ := (mem_pre _ _).mp hm; exact a_ne hj1 (by omega) hj3⟩
        have hDi : D i = D (kk i) + 1 := (a_mem hi hfi (D_bounds _ (kk_spec hi hfi).1).1).1
        show (a j).divisors.card = D (kk i) + 1
        rw [← hDi, D, Nat.Prime.divisors hpi, Nat.Prime.divisors hpj,
          Finset.card_pair hpi.one_lt.ne, Finset.card_pair hpj.one_lt.ne]
      have := a_le_of_mem hi hfi hmem
      have := a_ne hi hij
      omega

end OMA.A357601Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357601.main :=
  ⟨OMA.A357601Proof.a_pos, OMA.A357601Proof.a_inj, OMA.A357601Proof.surj,
    OMA.A357601Proof.primes_order⟩
