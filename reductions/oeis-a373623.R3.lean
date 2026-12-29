import OMAStatements.S_oeis_a373623

/-!
# Unconditional parity-alternation, all-even coverage, and prime-frequency reduction for A373623

We prove unconditionally:
1. Every step of `terms` maintains `Nodup`, positivity, length `k + 3`, membership of `2` and `3`,
   and `2 ≤ target (terms k)`.
2. The `sInf` defining `next (terms k)` is always over a nonempty set, so `next (terms k)` is
   positive, fresh, and shares a factor `> 1` with `target (terms k)`.
3. Consequently, `a` maps `{n | 1 ≤ n}` into `{m | 1 ≤ m}` and is injective on `{n | 1 ≤ n}`.
4. **Multiple-exhaustion lemma:** if `d > 0` divides `target (terms k)` for infinitely many `k`,
   then every positive multiple of `d` appears in `a`.
5. **No parity freeze:** both odd terms and even terms appear infinitely often in `a`.
6. **All even integers appear:** since infinitely many odd terms force `2 ∣ target` infinitely
   often, every positive even integer appears in `a`.

This reduces `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` to two clean hypotheses on odd primes:
- `H1`: every odd prime `p` appears in `a`.
- `H2`: every odd prime `p` that appears in `a` divides `target (terms k)` for infinitely many `k`.
(In fact, since prime powers `p ^ e` only have `p` as a prime factor, `H2` is also necessary for
`a` to be surjective.)
-/

namespace OMA.R_oeis_a373623_R3

open OMA.S_oeis_a373623

/-- `H1`: every odd prime appears in A373623. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- `H2`: every odd prime that appears in A373623 divides `target (terms k)` for infinitely many `k`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (∃ n : ℕ, 1 ≤ n ∧ a n = p) →
    ∀ K : ℕ, ∃ k ≥ K, p ∣ target (terms k)

section Helpers

private abbrev FrequentDivisor (d : ℕ) : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, d ∣ target (terms k)

private abbrev Appears (m : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ a n = m

private lemma target_spec (l : List ℕ) (he : ∃ x ∈ l, x % 2 = 0) (ho : ∃ x ∈ l, x % 2 = 1)
    (hpos : ∀ x ∈ l, 0 < x) (hone : ∀ x ∈ l, x = 1 → x % 2 = 1 ∧ ∃ y ∈ l, y % 2 = 1 ∧ y ≠ 1 ∧ l.idxOf y < l.idxOf x) :
    target l ∈ l ∧ target l % 2 ≠ l.headD 0 % 2 ∧ 2 ≤ target l := by
  unfold target
  set p : ℕ → Bool := fun x => x % 2 != l.headD 0 % 2
  have hex : ∃ x ∈ l, p x = true := by
    by_cases h : l.headD 0 % 2 = 0
    · obtain ⟨x, hx, hxm⟩ := ho
      refine ⟨x, hx, ?_⟩
      dsimp only [p]
      rw [h, hxm]
      decide
    · have h1 : l.headD 0 % 2 = 1 := by omega
      obtain ⟨x, hx, hxm⟩ := he
      refine ⟨x, hx, ?_⟩
      dsimp only [p]
      rw [h1, hxm]
      decide
  have hfind : ∃ t, l.find? p = some t := by
    cases hf : l.find? p with
    | none =>
      obtain ⟨x, hx, hpx⟩ := hex
      have := List.find?_eq_none.mp hf x hx
      simp [hpx] at this
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := hfind
  rw [ht, Option.getD_some]
  have hmem : t ∈ l := List.mem_of_find?_eq_some ht
  have hpt : p t = true := List.find?_some ht
  have hpar : t % 2 ≠ l.headD 0 % 2 := by
    simpa [p, bne_iff_ne] using hpt
  have htpos : 0 < t := hpos t hmem
  have ht_ne_one : t ≠ 1 := by
    intro h1
    subst h1
    obtain ⟨_, y, hy, hym, hyne, hidx⟩ := hone 1 hmem rfl
    have hpy : p y = true := by
      have : y % 2 = 1 % 2 := by omega
      simpa [p, this] using hpt
    have hfind_idx := List.find?_eq_some_iff_append.mp ht
    obtain ⟨_, xs, ys, hsplit, hnone⟩ := hfind_idx
    have hy_in_xs : y ∈ xs := by
      have hidx_lt : l.idxOf y < l.idxOf 1 := hidx
      rw [hsplit] at hidx_lt
      by_contra hny
      have hmem_split : y ∈ xs ++ 1 :: ys := hsplit ▸ hy
      have : y ∈ 1 :: ys := (List.mem_append.mp hmem_split).resolve_left hny
      have : xs.length ≤ (xs ++ 1 :: ys).idxOf y := by
        have hlen : ∀ (as bs : List ℕ), y ∉ as → as.length ≤ (as ++ bs).idxOf y := by
          intro as bs
          induction as with
          | nil => intro _; simp
          | cons z zs ih =>
            intro hnz
            have hzy : z ≠ y := fun h => hnz (by simp [h])
            have hnz' : y ∉ zs := fun h => hnz (List.mem_cons_of_mem _ h)
            rw [List.cons_append, List.idxOf_cons_ne _ hzy]
            exact Nat.succ_le_succ (ih hnz')
        exact hlen xs (1 :: ys) hny
      have h1_idx : (xs ++ 1 :: ys).idxOf 1 ≤ xs.length := by
        have hle : ∀ (as : List ℕ), (as ++ 1 :: ys).idxOf 1 ≤ as.length := by
          intro as
          induction as with
          | nil => simp
          | cons z zs ih =>
            by_cases hz1 : z = 1
            · subst hz1; simp
            · rw [List.cons_append, List.idxOf_cons_ne _ hz1]
              exact Nat.succ_le_succ ih
        exact hle xs
      omega
    have := hnone y hy_in_xs
    simp [hpy] at this
  exact ⟨hmem, hpar, by omega⟩

private lemma exists_unused_multiple (l : List ℕ) {t : ℕ} (ht : 2 ≤ t) :
    ∃ v, 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v t := by
  let M := (l.sum + 1) * t
  have hMpos : 0 < M := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hMnot : M ∉ l := by
    intro hmem
    have hle : M ≤ l.sum := List.le_sum_of_mem hmem
    have : l.sum + 1 ≤ M := by
      calc l.sum + 1 = (l.sum + 1) * 1 := by ring
        _ ≤ (l.sum + 1) * t := Nat.mul_le_mul_left _ (by omega)
    omega
  have hgcd : Nat.gcd M t = t := by
    dsimp [M]
    exact Nat.gcd_mul_left_left (l.sum + 1) t
  exact ⟨M, hMpos, hMnot, by omega⟩

private lemma terms_head_ne_nil (k : ℕ) : terms k ≠ [] := by
  cases k <;> simp [terms]

private structure TermsInv (k : ℕ) : Prop where
  nodup : (terms k).Nodup
  pos : ∀ x ∈ terms k, 0 < x
  has_two : 2 ∈ terms k
  has_three : 3 ∈ terms k
  len : (terms k).length = k + 3
  last_one : ∀ x ∈ terms k, x = 1 →
    x % 2 = 1 ∧ ∃ y ∈ terms k, y % 2 = 1 ∧ y ≠ 1 ∧ (terms k).idxOf y < (terms k).idxOf x

private lemma target_ge_two_of_inv {k : ℕ} (h : TermsInv k) :
    target (terms k) ∈ terms k ∧ target (terms k) % 2 ≠ (terms k).headD 0 % 2 ∧
      2 ≤ target (terms k) :=
  target_spec (terms k) ⟨2, h.has_two, by decide⟩ ⟨3, h.has_three, by decide⟩ h.pos h.last_one

private lemma next_spec_of_inv {k : ℕ} (h : TermsInv k) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      1 < Nat.gcd (next (terms k)) (target (terms k)) := by
  have ht := (target_ge_two_of_inv h).2.2
  have hne : {v | 0 < v ∧ v ∉ terms k ∧ 1 < Nat.gcd v (target (terms k))}.Nonempty :=
    exists_unused_multiple (terms k) ht
  exact Nat.sInf_mem hne

private lemma terms_inv (k : ℕ) : TermsInv k := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro x hx h1
    subst h1
    exact ⟨by decide, 3, by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    have hn := next_spec_of_inv ih
    have hne1 : next (terms k) ≠ 1 := by
      intro h1
      have := hn.2.2
      simp [h1] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [terms, List.nodup_cons, hn.2.1, ih.nodup]
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hn.1
      · exact ih.pos x hx
    · exact List.mem_cons_of_mem _ ih.has_two
    · exact List.mem_cons_of_mem _ ih.has_three
    · simp [terms, ih.len]
    · intro x hx h1
      subst h1
      obtain ⟨_, y, hy, hym, hyne, hidx⟩ := ih.last_one 1 (by
        simp only [terms, List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hne1)) rfl
      refine ⟨by decide, y, List.mem_cons_of_mem _ hy, hym, hyne, ?_⟩
      simp only [terms]
      have hy_ne_next : next (terms k) ≠ y := fun h => hn.2.1 (h ▸ hy)
      rw [List.idxOf_cons_ne _ hy_ne_next, List.idxOf_cons_ne _ hne1]
      exact Nat.succ_lt_succ hidx

private lemma target_ge_two (k : ℕ) :
    target (terms k) ∈ terms k ∧ target (terms k) % 2 ≠ (terms k).headD 0 % 2 ∧
      2 ≤ target (terms k) :=
  target_ge_two_of_inv (terms_inv k)

private lemma next_spec (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      1 < Nat.gcd (next (terms k)) (target (terms k)) :=
  next_spec_of_inv (terms_inv k)

private lemma next_le_of_valid {k v : ℕ} (hvpos : 0 < v) (hvnot : v ∉ terms k)
    (hgcd : 1 < Nat.gcd v (target (terms k))) : next (terms k) ≤ v :=
  Nat.sInf_le ⟨hvpos, hvnot, hgcd⟩

private lemma a_eq_next (k : ℕ) : a (k + 4) = next (terms k) := by
  unfold a
  have : ¬ (k + 4 ≤ 3) := by omega
  simp [this, show k + 4 - 3 = k + 1 by omega, terms]

private lemma a_mem_terms (k n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ k + 3) :
    a n ∈ terms k := by
  induction k with
  | zero =>
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [a, terms]
  | succ k ih =>
    by_cases h : n ≤ k + 3
    · exact List.mem_cons_of_mem _ (ih h)
    · have : n = k + 4 := by omega
      subst this
      rw [a_eq_next]
      simp [terms]

private lemma mem_terms_iff_appears_le (k m : ℕ) :
    m ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k + 3 ∧ a n = m := by
  induction k with
  | zero =>
    constructor
    · intro hm
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨3, by omega, by omega, by simp [a]⟩
      · exact ⟨2, by omega, by omega, by simp [a]⟩
      · exact ⟨1, by omega, by omega, by simp [a]⟩
    · rintro ⟨n, h1, h2, rfl⟩
      exact a_mem_terms 0 n h1 h2
  | succ k ih =>
    constructor
    · intro hm
      simp only [terms, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨k + 4, by omega, by omega, a_eq_next k⟩
      · obtain ⟨n, h1, h2, rfl⟩ := ih.mp hm
        exact ⟨n, h1, by omega, rfl⟩
    · rintro ⟨n, h1, h2, rfl⟩
      exact a_mem_terms (k + 1) n h1 h2

private lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases h : n ≤ 3
  · simp [a, h]; omega
  · have : n = (n - 4) + 4 := by omega
    rw [this, a_eq_next]
    exact (next_spec (n - 4)).1

private lemma a_injOn : Set.InjOn a {n | 1 ≤ n} := by
  have aux : ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → n₁ < n₂ → a n₁ ≠ a n₂ := by
    intro n₁ n₂ hn₁ hn₂ hlt heq
    by_cases h2 : n₂ ≤ 3
    · simp [a, show n₁ ≤ 3 by omega, h2] at heq
      omega
    · let k := n₂ - 4
      have hn2 : n₂ = k + 4 := by omega
      have hmem : a n₁ ∈ terms k := a_mem_terms k n₁ hn₁ (by omega)
      have hnot : a n₂ ∉ terms k := by
        rw [hn2, a_eq_next]
        exact (next_spec k).2.1
      exact hnot (heq ▸ hmem)
  intro n₁ hn₁ n₂ hn₂ heq
  change 1 ≤ n₁ at hn₁
  change 1 ≤ n₂ at hn₂
  rcases lt_trichotomy n₁ n₂ with h | h | h
  · exact (aux hn₁ hn₂ h heq).elim
  · exact h
  · exact (aux hn₂ hn₁ h heq.symm).elim

private lemma terms_headD_eq_a (k : ℕ) : (terms k).headD 0 = a (k + 3) := by
  cases k with
  | zero => simp [terms, a]
  | succ k => simp [terms, a_eq_next]

private lemma target_succ_of_parity_change (k : ℕ)
    (h : next (terms k) % 2 ≠ (terms k).headD 0 % 2) :
    target (terms (k + 1)) = (terms k).headD 0 := by
  unfold target
  have hhead : (terms (k + 1)).headD 0 = next (terms k) := by simp [terms]
  rw [hhead]
  cases htk : terms k with
  | nil => exact (terms_head_ne_nil k htk).elim
  | cons y ys =>
    simp only [terms, htk, List.headD_cons] at h ⊢
    have hself : (next (y :: ys) % 2 != next (y :: ys) % 2) = false := by simp
    have hnext : (y % 2 != next (y :: ys) % 2) = true := by
      simpa [bne_iff_ne] using Ne.symm h
    simp [hnext]

private lemma target_succ_of_same_parity (k : ℕ)
    (h : next (terms k) % 2 = (terms k).headD 0 % 2) :
    target (terms (k + 1)) = target (terms k) := by
  unfold target
  have hhead : (terms (k + 1)).headD 0 = next (terms k) := by simp [terms]
  rw [hhead, h]
  simp only [terms, List.find?_cons]
  have hself : (next (terms k) % 2 != (terms k).headD 0 % 2) = false := by simp [h]
  rw [hself]

/-- **Multiple-exhaustion lemma**: if `d > 1` divides `target (terms k)` for infinitely many `k`,
then every positive multiple of `d` appears in `a`. -/
private lemma exhaust_multiples {d : ℕ} (hd : 1 < d) (hfreq : FrequentDivisor d) :
    ∀ m : ℕ, 0 < m → d ∣ m → Appears m := by
  intro m hm hdvd
  by_contra hnot
  -- Only finitely many `n ≥ 1` satisfy `a n < m`, because `a` is injective.
  have hfin : {n : ℕ | 1 ≤ n ∧ a n < m}.Finite := by
    have hinj : Set.InjOn a {n : ℕ | 1 ≤ n ∧ a n < m} :=
      a_injOn.mono fun _ hx => hx.1
    exact Set.Finite.of_finite_image (Set.finite_lt_nat m |>.subset (by
      rintro _ ⟨n, hn, rfl⟩; exact hn.2)) hinj
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, m ≤ next (terms k) := by
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B + 1, fun k hk => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : k + 4 ∈ {n : ℕ | 1 ≤ n ∧ a n < m} := ⟨by omega, by rwa [a_eq_next]⟩
    have := hB hmem
    omega
  obtain ⟨k, hkK, hdiv⟩ := hfreq K
  have hm_not : m ∉ terms k := by
    intro hmem
    obtain ⟨n, hn1, _, rfl⟩ := (mem_terms_iff_appears_le k m).mp hmem
    exact hnot ⟨n, hn1, rfl⟩
  have hgcd : 1 < Nat.gcd m (target (terms k)) := by
    have hdg : d ∣ Nat.gcd m (target (terms k)) := Nat.dvd_gcd hdvd hdiv
    have hpos : 0 < Nat.gcd m (target (terms k)) := Nat.gcd_pos_of_pos_left _ hm
    exact lt_of_lt_of_le hd (Nat.le_of_dvd hpos hdg)
  have hle : next (terms k) ≤ m := next_le_of_valid hm hm_not hgcd
  have hge : m ≤ next (terms k) := hK k hkK
  have heq : next (terms k) = m := le_antisymm hle hge
  exact hnot ⟨k + 4, by omega, by rw [a_eq_next, heq]⟩

/-- Unconditionally, odd terms appear infinitely often in A373623. -/
private lemma infinitely_many_odd_terms :
    ∀ K : ℕ, ∃ k ≥ K, (terms k).headD 0 % 2 = 1 := by
  by_contra h
  push Not at h
  obtain ⟨K, hK⟩ := h
  have heven : ∀ k ≥ K, (terms k).headD 0 % 2 = 0 := by
    intro k hk
    have := hK k hk
    omega
  have htarget_const : ∀ k ≥ K, target (terms k) = target (terms K) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hsame : next (terms k) % 2 = (terms k).headD 0 % 2 := by
        have h1 : (terms (k + 1)).headD 0 = next (terms k) := by simp [terms]
        rw [← h1, heven (k + 1) (by omega), heven k hk]
      rw [target_succ_of_same_parity k hsame, ih]
  set t₀ := target (terms K)
  have ht₀_odd : t₀ % 2 = 1 := by
    have hpar := (target_ge_two K).2.1
    have hKev := heven K (le_refl K)
    omega
  have ht₀_gt : 1 < t₀ := by have := (target_ge_two K).2.2; omega
  have hfreq : FrequentDivisor t₀ := fun M => ⟨max M K, le_max_left _ _, by rw [htarget_const _ (le_max_right _ _)]⟩
  -- Every odd multiple `(2*j + 1) * t₀` appears, contradicting that all terms past `K` are even!
  have hbound : ∃ j : ℕ, (terms K).sum < (2 * j + 1) * t₀ := by
    refine ⟨(terms K).sum + 1, ?_⟩
    calc (terms K).sum < 2 * ((terms K).sum + 1) + 1 := by omega
      _ = (2 * ((terms K).sum + 1) + 1) * 1 := by ring
      _ ≤ (2 * ((terms K).sum + 1) + 1) * t₀ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨j, hj⟩ := hbound
  let m := (2 * j + 1) * t₀
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm_odd : m % 2 = 1 := by
    dsimp [m]
    rw [Nat.mul_mod, ht₀_odd]
    omega
  obtain ⟨n, hn1, hna⟩ := exhaust_multiples ht₀_gt hfreq m hm_pos (dvd_mul_left t₀ _)
  by_cases hnK : n ≤ K + 3
  · have hmem : m ∈ terms K := hna ▸ a_mem_terms K n hn1 hnK
    have hle : m ≤ (terms K).sum := List.le_sum_of_mem hmem
    omega
  · have hge : K ≤ n - 3 := by omega
    have hhead : (terms (n - 3)).headD 0 = m := by
      rw [terms_headD_eq_a, show n - 3 + 3 = n by omega, hna]
    have := heven (n - 3) hge
    omega

/-- Unconditionally, even terms appear infinitely often in A373623. -/
private lemma infinitely_many_even_terms :
    ∀ K : ℕ, ∃ k ≥ K, (terms k).headD 0 % 2 = 0 := by
  by_contra h
  push Not at h
  obtain ⟨K, hK⟩ := h
  have hodd : ∀ k ≥ K, (terms k).headD 0 % 2 = 1 := by
    intro k hk
    have := hK k hk
    omega
  have htarget_const : ∀ k ≥ K, target (terms k) = target (terms K) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hsame : next (terms k) % 2 = (terms k).headD 0 % 2 := by
        have h1 : (terms (k + 1)).headD 0 = next (terms k) := by simp [terms]
        rw [← h1, hodd (k + 1) (by omega), hodd k hk]
      rw [target_succ_of_same_parity k hsame, ih]
  set t₀ := target (terms K)
  have ht₀_even : t₀ % 2 = 0 := by
    have hpar := (target_ge_two K).2.1
    have hKodd := hodd K (le_refl K)
    omega
  have ht₀_gt : 1 < t₀ := by have := (target_ge_two K).2.2; omega
  have hfreq : FrequentDivisor t₀ := fun M => ⟨max M K, le_max_left _ _, by rw [htarget_const _ (le_max_right _ _)]⟩
  let m := ((terms K).sum + 1) * t₀
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm_gt : (terms K).sum < m := by
    calc (terms K).sum < (terms K).sum + 1 := by omega
      _ = ((terms K).sum + 1) * 1 := by ring
      _ ≤ ((terms K).sum + 1) * t₀ := Nat.mul_le_mul_left _ (by omega)
  have hm_even : m % 2 = 0 := by
    dsimp [m]
    rw [Nat.mul_mod, ht₀_even]
    simp
  obtain ⟨n, hn1, hna⟩ := exhaust_multiples ht₀_gt hfreq m hm_pos (dvd_mul_left t₀ _)
  by_cases hnK : n ≤ K + 3
  · have hmem : m ∈ terms K := hna ▸ a_mem_terms K n hn1 hnK
    have hle : m ≤ (terms K).sum := List.le_sum_of_mem hmem
    omega
  · have hge : K ≤ n - 3 := by omega
    have hhead : (terms (n - 3)).headD 0 = m := by
      rw [terms_headD_eq_a, show n - 3 + 3 = n by omega, hna]
    have := hodd (n - 3) hge
    omega

/-- Unconditionally, `2` divides `target (terms k)` for infinitely many `k`. -/
private lemma frequent_two : FrequentDivisor 2 := by
  intro K
  obtain ⟨k, hkK, hodd⟩ := infinitely_many_odd_terms K
  refine ⟨k, hkK, ?_⟩
  have hpar := (target_ge_two k).2.1
  omega

/-- Unconditionally, every positive even integer appears in A373623. -/
private lemma all_even_appear (m : ℕ) (hm : 0 < m) (heven : 2 ∣ m) : Appears m :=
  exhaust_multiples (by decide) frequent_two m hm heven

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373623.main := fun h1 h2 => by
  refine ⟨?_, a_injOn, ?_⟩
  · intro n hn
    exact a_pos n hn
  · intro m hm
    change 1 ≤ m at hm
    by_cases h1m : m = 1
    · exact ⟨1, by decide, by simp [a, h1m]⟩
    · by_cases h2m : 2 ∣ m
      · obtain ⟨n, hn1, hna⟩ := all_even_appear m (by omega) h2m
        exact ⟨n, hn1, hna⟩
      · have hp := Nat.minFac_prime (by omega : m ≠ 1)
        have hpdvd : m.minFac ∣ m := Nat.minFac_dvd m
        have hp_ne_two : m.minFac ≠ 2 := fun h => h2m (h ▸ hpdvd)
        have hfreq : FrequentDivisor m.minFac := h2 m.minFac hp hp_ne_two (h1 m.minFac hp hp_ne_two)
        obtain ⟨n, hn1, hna⟩ := exhaust_multiples hp.one_lt hfreq m (by omega) hpdvd
        exact ⟨n, hn1, hna⟩

end OMA.R_oeis_a373623_R3
