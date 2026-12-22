import OMAReductions.R_oeis_a174162_R1

open OMA.S_oeis_a174162

private lemma sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hmin : ∀ d ∈ S, v ≤ d) :
    sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hmin)

private lemma kmin_one {l : List ℕ} {q : ℕ} (hq : q.Prime)
    (hd : q ∣ 2 * 1 * l.headD 0 + 1) (hnot : q ∉ l) : kmin l = 1 :=
  sInf_eq_of ⟨by omega, q, hq, hd, hnot⟩ (fun d hd => hd.1)

private lemma next_prime_eq {l : List ℕ} {q : ℕ} (hk1 : kmin l = 1) (hq : q.Prime)
    (heq : 2 * 1 * l.headD 0 + 1 = q) (hnot : q ∉ l) : next l = q := by
  unfold next
  rw [hk1, heq]
  refine sInf_eq_of ⟨hq, dvd_refl q, hnot⟩ (fun p ⟨hp, hpd, _⟩ => ?_)
  rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpd]

theorem OMA.solution : OMA.R_oeis_a174162_R1.H1 := by
  have hk0 : kmin [2] = 1 := kmin_one (q := 5) (by norm_num) (by decide) (by decide)
  have ht1 : terms 1 = [5, 2] := by
    change next [2] :: [2] = [5, 2]
    rw [next_prime_eq hk0 (q := 5) (by norm_num) rfl (by decide)]
  have hk1 : kmin [5, 2] = 1 := kmin_one (q := 11) (by norm_num) (by decide) (by decide)
  have ht2 : terms 2 = [11, 5, 2] := by
    change next (terms 1) :: terms 1 = [11, 5, 2]
    rw [ht1, next_prime_eq hk1 (q := 11) (by norm_num) rfl (by decide)]
  have hk2 : kmin [11, 5, 2] = 1 := kmin_one (q := 23) (by norm_num) (by decide) (by decide)
  have ht3 : terms 3 = [23, 11, 5, 2] := by
    change next (terms 2) :: terms 2 = [23, 11, 5, 2]
    rw [ht2, next_prime_eq hk2 (q := 23) (by norm_num) rfl (by decide)]
  have hk3 : kmin [23, 11, 5, 2] = 1 := kmin_one (q := 47) (by norm_num) (by decide) (by decide)
  have ht4 : terms 4 = [47, 23, 11, 5, 2] := by
    change next (terms 3) :: terms 3 = [47, 23, 11, 5, 2]
    rw [ht3, next_prime_eq hk3 (q := 47) (by norm_num) rfl (by decide)]
  exact ⟨rfl, by unfold a; rw [show 2 - 1 = 1 from rfl, ht1]; rfl,
    by unfold a; rw [show 3 - 1 = 2 from rfl, ht2]; rfl,
    by unfold a; rw [show 4 - 1 = 3 from rfl, ht3]; rfl,
    by unfold a; rw [show 5 - 1 = 4 from rfl, ht4]; rfl,
    by unfold k; exact hk0⟩
