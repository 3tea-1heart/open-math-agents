import OMAReductions.R_mo_437727_R1

-- Reduction of mo-437727.R1.H2
-- Credit: @William7743
-- Source: https://mathoverflow.net/questions/437727 ; https://oeis.org/A037274

/-!
For any start above 48, after two steps the orbit is permanently
coprime to 10. A final 2 can only come from a power of two. Two successive
endings in 5 would force an odd intermediate value with factors 3 and 5
only. The possible decimal suffixes, together with the residue modulo 11
from sorted digits, contradict the cycle of powers of 3 modulo 2200.
The bound is sharp: 125 maps to 555. The size restriction matters:
20 maps to 225 and then 3355.

On this invariant set separate the first visit to at most two factors
from the dynamics starting at a semiprime (including prime squares).
Both remain open, in particular this does not settle the orbit of 49.
-/

namespace OMA.R_mo_437727_R1_H2_R2

open OMA.S_mo_437727

private lemma fold_bound (l : List ℕ) (u : ℕ) :
    u * l.prod ≤ l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) u := by
  induction l generalizing u with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, List.prod_cons, ← mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (ih _)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.lt_base_pow_length_digits
      (m := p) (by decide : 1 < 10)).le) (Nat.le_add_right _ _)

private lemma step_ge (x : ℕ) (hx : 48 < x) : x ≤ step x := by
  have he := Nat.prod_primeFactorsList (n := x) (by omega)
  unfold step
  cases hx' : x.primeFactorsList with
  | nil => rw [hx', List.prod_nil] at he; omega
  | cons a l =>
    rw [hx', List.prod_cons] at he
    rw [List.foldl_cons, zero_mul, zero_add, ← he]
    exact fold_bound l a

private lemma last_factor (x : ℕ) (hx : 48 < x) :
    ∃ (l : List ℕ) (q : ℕ), x.primeFactorsList = l ++ [q] ∧ q.Prime ∧
      x = l.prod * q ∧ (∀ a ∈ l, Nat.Prime a ∧ a ≤ q) ∧
      (2 ∣ step x → q = 2) ∧ (5 ∣ step x → q = 5) := by
  have he := Nat.prod_primeFactorsList (n := x) (by omega)
  rcases List.eq_nil_or_concat x.primeFactorsList with h | ⟨l, q, h⟩
  · rw [h, List.prod_nil] at he; omega
  rw [List.concat_eq_append] at h
  have hp := Nat.prime_of_mem_primeFactorsList (n := x) (p := q) (by rw [h]; simp)
  have hs : x.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted x).pairwise
  rw [h, List.pairwise_append] at hs
  refine ⟨l, q, h, hp, ?_, ?_, ?_⟩
  · simpa [h] using he.symm
  · intro a ha
    exact ⟨Nat.prime_of_mem_primeFactorsList (n := x) (by rw [h]; simp [ha]),
      hs.2.2 a ha q (by simp)⟩
  · have aux (r : ℕ) (hr : r.Prime) (hd : r ∣ 10) (hv : r ∣ step x) : q = r := by
      simp only [step, h, List.foldl_append, List.foldl_cons, List.foldl_nil] at hv
      have ht : r ∣ 10 ^ (Nat.digits 10 q).length := by
        rw [Nat.length_digits 10 q (by decide) hp.ne_zero, pow_succ]
        exact dvd_mul_of_dvd_right hd _
      exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ht _)).mpr hv)).symm
    exact ⟨aux 2 (by decide) (by decide), aux 5 (by decide) (by decide)⟩

private lemma unit_iff (x : ℕ) : x.Coprime 10 ↔ (¬ 2 ∣ x) ∧ (¬ 5 ∣ x) := by
  rw [show 10 = 2*5 by decide, Nat.coprime_mul_iff_right, Nat.coprime_comm,
    Nat.prime_two.coprime_iff_not_dvd, Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd]

private lemma unit_preserved (x : ℕ) (hx : 48 < x) (hu : x.Coprime 10) :
    (step x).Coprime 10 := by
  obtain ⟨l, q, _, _, he, _, h2, h5⟩ := last_factor x hx
  rw [unit_iff] at hu ⊢
  constructor
  · intro h; rw [h2 h] at he; omega
  · intro h; rw [h5 h] at he; omega

private lemma sf_length_two : (Nat.digits 10 2).length = 1 := by decide
private lemma sf_length_three : (Nat.digits 10 3).length = 1 := by decide
private lemma sf_length_five : (Nat.digits 10 5).length = 1 := by decide

private lemma sf_twos (l : List ℕ) (ht : ∀ a ∈ l, a = 2) :
    let z := l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0
    z % 11 = 0 ∨ z % 11 = 2 := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl (by decide)
  | append_singleton m p ih =>
    have hp := ht p (by simp)
    have hm : ∀ a ∈ m, a = 2 := fun a ha => ht a (by simp [ha])
    have h := ih hm
    dsimp only at h ⊢
    simp only [hp, List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_two, pow_one]
    omega

private lemma sf_last_two (m : List ℕ) (hs : (m ++ [2]).Pairwise (· ≤ ·))
    (ht : ∀ a ∈ m ++ [2], a = 2 ∨ a = 3) : ∀ a ∈ m ++ [2], a = 2 := by
  rw [List.pairwise_append] at hs
  intro a ha
  rcases List.mem_append.mp ha with hm | h2
  · have hb := hs.2.2 a hm 2 (by simp)
    rcases ht a ha with he | he <;> omega
  · simpa using h2

private lemma sf_mod (a k c : ℕ) :
    (a * k + c) % 11 = (a % 11 * k + c) % 11 := by
  conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private lemma sf_residue (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (ht : ∀ a ∈ l, a = 2 ∨ a = 3) :
    (l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0) % 11 ≤ 3 := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton m p ih =>
    rcases ht p (by simp) with hp | hp
    · subst p
      have h := sf_twos (m ++ [2]) (sf_last_two m hs ht)
      dsimp only at h
      omega
    · subst p
      rw [List.pairwise_append] at hs
      have hm : ∀ a ∈ m, a = 2 ∨ a = 3 := fun a ha => ht a (by simp [ha])
      have h := ih hs.1 hm
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_three, pow_one]
      rw [sf_mod]
      generalize (m.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0) % 11 = r at h ⊢
      interval_cases r <;> decide

private lemma sorted_suffix (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (ht : ∀ a ∈ l, a = 2 ∨ a = 3) (hx : 48 < l.prod * 5) :
    let y := (l ++ [5]).foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0
    (y % 1000 = 335 ∧ 2 ≤ y % 11 ∧ y % 11 ≤ 5) ∨ y % 1000 = 235 ∨
      (y % 10000 = 2225 ∧ (y % 11 = 3 ∨ y % 11 = 5)) := by
  rcases List.eq_nil_or_concat l with he | ⟨m, q, he⟩
  · simp [he] at hx
  rw [List.concat_eq_append] at he
  subst l
  have hq := ht q (by simp)
  rcases List.eq_nil_or_concat m with he | ⟨n, p, he⟩
  · rcases hq with h | h <;> simp [he, h] at hx
  rw [List.concat_eq_append] at he
  subst m
  have hp := ht p (by simp)
  have hnp : n.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append, List.pairwise_append] at hs
    exact hs.1.1
  have hnt : ∀ a ∈ n, a = 2 ∨ a = 3 := fun a ha => ht a (by simp [ha])
  dsimp only
  rcases hq with hq | hq
  · subst q
    have hall := sf_last_two (n ++ [p]) hs ht
    have hp2 := hall p (by simp)
    subst p
    have hm := sf_twos ((n ++ [2]) ++ [2]) hall
    dsimp only at hm
    rcases List.eq_nil_or_concat n with he | ⟨k, r, he⟩
    · simp [he] at hx
    rw [List.concat_eq_append] at he
    subst n
    have hr := hall r (by simp)
    subst r
    right
    right
    constructor
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_two, sf_length_five, pow_one]
      omega
    · rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, sf_length_five, pow_one]
      rw [sf_mod]
      omega
  · subst q
    rcases hp with hp | hp
    · subst p
      right
      left
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_two,
        sf_length_three, sf_length_five, pow_one]
      omega
    · subst p
      left
      have hm := sf_residue n hnp hnt
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_three,
        sf_length_five, pow_one]
      generalize he : n.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0 = a at hm ⊢
      have hval : ((a * 10 + 3) * 10 + 3) * 10 + 5 = a * 1000 + 335 := by omega
      rw [hval]
      constructor
      · omega
      · rw [sf_mod]
        generalize a % 11 = r at hm ⊢
        interval_cases r <;> decide

private lemma small_odd (x : ℕ) (hx : 48 < x) (ho : ¬ 2 ∣ x) (h5 : 5 ∣ step x) :
    ∃ l : List ℕ, x.primeFactorsList = l ++ [5] ∧ x = l.prod * 5 ∧
      l ≠ [] ∧ (∀ a ∈ l, a = 3 ∨ a = 5) ∧ l.Pairwise (· ≤ ·) := by
  obtain ⟨l,q,hl,_,he,hs,_,hv⟩ := last_factor x hx
  have := hv h5
  subst q
  refine ⟨l,hl,he,?_,?_,?_⟩
  · intro heq; simp [heq] at he; omega
  · intro a ha
    obtain ⟨hp,hu⟩ := hs a ha
    have hn : a ≠ 2 := by
      intro h; subst a
      apply ho
      rw [he]
      exact dvd_mul_of_dvd_left (List.dvd_prod ha) _
    interval_cases a <;> first | decide | contradiction
  · have h : x.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted x).pairwise
    rw [hl, List.pairwise_append] at h
    exact h.1

private lemma digit_pair (l : List ℕ) (h : 5 ∈ l) (ht : ∀ p ∈ l, p = 2 ∨ p = 3 ∨ p = 5)
    (hs : l.Pairwise (· ≤ ·)) :
    ((l ++ [5]).foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0) % 100 = 55 := by
  rcases List.eq_nil_or_concat l with he | ⟨m,q,he⟩
  · simp [he] at h
  rw [List.concat_eq_append] at he
  subst l
  have hq := ht q (by simp)
  rw [List.pairwise_append] at hs
  have hq5 : q = 5 := by
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with hm | hm
    · have := hs.2.2 5 hm q (by simp)
      omega
    · exact hm.symm
  subst q
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sf_length_five, pow_one]
  omega

private lemma odd_step (x : ℕ) (hx : 48 < x) (ho : ¬ 2 ∣ x) : ¬ 2 ∣ step x := by
  intro h
  obtain ⟨l,q,_,_,he,_,h2,_⟩ := last_factor x hx
  rw [h2 h] at he
  omega

private lemma split_prod (m : List ℕ) (hm : ∀ a ∈ m, a = 3 ∨ a = 5) :
    ∃ n : ℕ, m.prod = 3^n ∨ m.prod = 5 * 3^n ∨ 25 ∣ m.prod := by
  induction m with
  | nil => exact ⟨0, Or.inl rfl⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))
    rw [List.prod_cons]
    rcases hm a (by simp) with rfl | rfl
    · refine ⟨n+1, ?_⟩
      rw [pow_succ]
      omega
    · exact ⟨n, by omega⟩

private lemma pow_cycle (n : ℕ) : 3^n % 2200 = 3^(n % 20) % 2200 := by
  calc
    _ = (3 ^ (n % 20 + 20 * (n / 20))) % 2200 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3^20),
        show 3^20 % 2200 = 1 by decide, one_pow, show 1 % 2200 = 1 by decide, mul_one, Nat.mod_mod]

private lemma exclude_suffix (n y : ℕ) (he : y = 5 * 3^n ∨ y = 25 * 3^n ∨ 125 ∣ y)
    (hs : y % 100 = 55 ∨ (y % 1000 = 335 ∧ 2 ≤ y % 11 ∧ y % 11 ≤ 5) ∨
      y % 1000 = 235 ∨ (y % 10000 = 2225 ∧ (y % 11 = 3 ∨ y % 11 = 5))) :
    False := by
  have ht : ∀ r : Fin 20,
      (5 * 3^r.val) % 100 ≠ 55 ∧
      ((5 * 3^r.val) % 1000 = 335 → (5 * 3^r.val) % 11 = 9) ∧
      (5 * 3^r.val) % 1000 ≠ 235 ∧
      (5 * 3^r.val) % 25 ≠ 0 ∧
      ((25 * 3^r.val) % 2500 = 2225 → (25 * 3^r.val) % 11 = 4) := by decide
  have h := ht ⟨n%20, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have hp : 3^n ≡ 3^(n%20) [MOD 2200] := pow_cycle n
  obtain ⟨ha,hb,hc,hd,hf⟩ := h
  rcases he with h1 | h2 | h3
  · have heq : y ≡ 5 * 3^(n%20) [MOD 11000] := by
      rw [h1]
      exact hp.mul_left' 5
    rcases hs with h | ⟨h,hl,hu⟩ | h | ⟨h,_⟩
    · exact ha ((heq.of_dvd (by decide : 100 ∣ 11000)).symm.trans
        (show y ≡ 55 [MOD 100] from h))
    · have h' : (5 * 3^(n%20)) % 1000 = 335 :=
        Eq.trans (heq.of_dvd (by decide : 1000 ∣ 11000)).symm h
      have hh : y % 11 = 9 := Eq.trans (heq.of_dvd (by decide : 11 ∣ 11000)) (hb h')
      omega
    · exact hc (Eq.trans (heq.of_dvd (by decide : 1000 ∣ 11000)).symm h)
    · have hv : y % 25 = 0 := by
        rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 10000), h]
      exact hd (Eq.trans (heq.of_dvd (by decide : 25 ∣ 11000)).symm hv)
  · have heq : y ≡ 25 * 3^(n%20) [MOD 55000] := by
      rw [h2]
      exact hp.mul_left' 25
    have hdv : y % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨_, h2⟩
    rcases hs with h | ⟨h,_⟩ | h | ⟨h,hz⟩
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 100), h] at hdv; contradiction
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 1000), h] at hdv; contradiction
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 1000), h] at hdv; contradiction
    · have hv : y % 2500 = 2225 := by
        rw [← Nat.mod_mod_of_dvd y (by decide : 2500 ∣ 10000), h]
      have h' := hf (Eq.trans (heq.of_dvd (by decide : 2500 ∣ 55000)).symm hv)
      have hh : y % 11 = 4 := Eq.trans (heq.of_dvd (by decide : 11 ∣ 55000)) h'
      omega
  · have hdv : y % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 25 ∣ 125) h3)
    rcases hs with h | ⟨h,_⟩ | h | ⟨h,_⟩
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 100), h] at hdv; contradiction
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 1000), h] at hdv; contradiction
    · rw [← Nat.mod_mod_of_dvd y (by decide : 25 ∣ 1000), h] at hdv; contradiction
    · have hfive := Nat.dvd_iff_mod_eq_zero.mp h3
      rw [← Nat.mod_mod_of_dvd y (by decide : 125 ∣ 10000), h] at hfive
      contradiction

private lemma no_two_fives (x : ℕ) (hx : 48 < x) (h5 : 5 ∣ step x) :
    ¬ 5 ∣ step (step x) := by
  intro hz
  obtain ⟨l,q,hl,_,he,ha,h2,hv⟩ := last_factor x hx
  have := hv h5
  subst q
  have hy := hx.trans_le (step_ge x hx)
  have ho : ¬ 2 ∣ step x := fun h => by have := h2 h; omega
  obtain ⟨m,_,hm,_,ht,_⟩ := small_odd _ hy ho hz
  obtain ⟨n, hn⟩ := split_prod m ht
  apply exclude_suffix n (step x) (by omega)
  have hs : l.Pairwise (· ≤ ·) := by
    have h : x.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted x).pairwise
    rw [hl, List.pairwise_append] at h
    exact h.1
  have hall : ∀ a ∈ l, a = 2 ∨ a = 3 ∨ a = 5 := by
    intro a h
    obtain ⟨hp,hu⟩ := ha a h
    interval_cases a <;> first | decide | contradiction
  simp only [step, hl]
  by_cases h : 5 ∈ l
  · exact Or.inl (digit_pair l h hall hs)
  · apply Or.inr
    apply sorted_suffix l hs _ (by omega)
    intro a ha'
    have := hall a ha'
    have hn : a ≠ 5 := fun heq => h (heq ▸ ha')
    omega

private lemma even_origin (x : ℕ) (hx : 48 < x) (h : 2 ∣ step x) :
    4 ∣ x ∧ step x % 100 = 22 := by
  obtain ⟨l,q,hl,_,he,hs,h2,_⟩ := last_factor x hx
  have := h2 h
  subst q
  rcases List.eq_nil_or_concat l with ho | ⟨m,a,ho⟩
  · simp [ho] at he; omega
  rw [List.concat_eq_append] at ho
  subst l
  obtain ⟨hp,ha⟩ := hs a (by simp)
  have := hp.two_le
  have : a = 2 := by omega
  subst a
  constructor
  · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at he
    omega
  · simp only [step, hl, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show (Nat.digits 10 2).length = 1 by decide, pow_one]
    omega

private lemma unit_entry (x : ℕ) (hx : 48 < x) : (step^[2] x).Coprime 10 := by
  have hy := hx.trans_le (step_ge x hx)
  change (step (step x)).Coprime 10
  by_cases h : 2 ∣ step x
  · have he := (even_origin x hx h).2
    rw [unit_iff]
    constructor
    · intro h2
      have := (even_origin _ hy h2).1
      omega
    · intro h5
      obtain ⟨l,q,_,_,hv,_,_,hf⟩ := last_factor _ hy
      rw [hf h5] at hv
      omega
  · by_cases hv : 5 ∣ step x
    · exact (unit_iff _).mpr ⟨odd_step _ hy h, no_two_fives x hx hv⟩
    · exact unit_preserved _ hy ((unit_iff _).mpr ⟨h, hv⟩)

private lemma iterate_unit (x : ℕ) (hx : 48 < x) (hu : x.Coprime 10) (n : ℕ) :
    48 < step^[n] x ∧ (step^[n] x).Coprime 10 := by
  induction n with
  | zero => exact ⟨hx, hu⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans_le (step_ge _ ih.1), unit_preserved _ ih.1 ih.2⟩

/-- From a decimal unit with at least three prime factors (with multiplicity),
eventually visit a number with at most two. -/
def H1 : Prop :=
  ∀ x : ℕ, 48 < x → x.Coprime 10 → 3 ≤ x.primeFactorsList.length →
    ∃ n : ℕ, (step^[n] x).primeFactorsList.length ≤ 2

/-- Termination starting at decimal units with exactly two factors. -/
def H2 : Prop :=
  ∀ x : ℕ, 48 < x → x.Coprime 10 → x.primeFactorsList.length = 2 →
    ∃ n : ℕ, (step^[n] x).Prime

theorem main : H1 → H2 → OMA.R_mo_437727_R1.H2 := by
  intro h1 h2 x hx
  let y := step^[2] x
  have hy : 48 < y := by
    have h := hx.trans_le (step_ge x hx)
    exact h.trans_le (step_ge _ h)
  have hu := unit_entry x hx
  have hr : ∃ n : ℕ, (step^[n] y).primeFactorsList.length ≤ 2 := by
    by_cases h : 3 ≤ y.primeFactorsList.length
    · exact h1 y hy hu h
    · exact ⟨0, show y.primeFactorsList.length ≤ 2 by omega⟩
  obtain ⟨n, hn⟩ := hr
  let z := step^[n] y
  obtain ⟨hz, hzu⟩ := iterate_unit y hy hu n
  have ht : ∃ m : ℕ, (step^[m] z).Prime := by
    by_cases h : z.primeFactorsList.length = 2
    · exact h2 z hz hzu h
    · refine ⟨0, show z.Prime from ?_⟩
      change z.primeFactorsList.length ≤ 2 at hn
      change 48 < z at hz
      have he := Nat.prod_primeFactorsList (n := z) (by omega)
      have hnz : z.primeFactorsList ≠ [] := by
        intro hnil
        rw [hnil, List.prod_nil] at he
        omega
      have hpos := List.length_pos_iff.mpr hnz
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp
        (show z.primeFactorsList.length = 1 by omega)
      have hpr := Nat.prime_of_mem_primeFactorsList (n := z) (p := p) (by simp [hp])
      simp only [hp, List.prod_cons, List.prod_nil, mul_one] at he
      exact he ▸ hpr
  obtain ⟨m, hm⟩ := ht
  exact ⟨m + (n + 2), by rw [Function.iterate_add_apply, Function.iterate_add_apply]; exact hm⟩

end OMA.R_mo_437727_R1_H2_R2
