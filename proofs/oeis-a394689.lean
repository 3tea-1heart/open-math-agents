import OMAStatements.S_oeis_a394689

open OMA.S_oeis_a394689

noncomputable section

private def u (i : ℕ) : ℕ := (terms i).headD 0
private def v (i : ℕ) : ℕ := (terms i).getD 1 0

private def Elig (i k : ℕ) : Prop :=
  0 < k ∧ k ∉ terms i ∧ ¬ IsPrimePow k ∧ 1 < Nat.gcd k (u i) ∧
    shared k (u i) ≠ shared (u i) (v i)

private lemma v_succ (i : ℕ) : v (i + 1) = u i := by cases i <;> rfl

private lemma mem_sh {x y p : ℕ} (hx : 0 < x) :
    p ∈ shared x y ↔ p.Prime ∧ p ∣ x ∧ p ∣ y := by
  rw [shared, Nat.mem_primeFactors_of_ne_zero (Nat.gcd_pos_of_pos_left y hx).ne', Nat.dvd_gcd_iff]

private lemma gcd_gt {x y p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd hpx hpy))

private lemma noPP {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hn : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) : ¬ IsPrimePow m := fun h =>
  hn (Finset.card_le_one.mp (isPrimePow_iff_card_primeFactors_eq_one.mp h).le
    p (hp.mem_primeFactors hpm hm.ne') q (hq.mem_primeFactors hqm hm.ne'))

private lemma sh_mul {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpx : p ∣ x) (hqx : ¬ q ∣ x) : shared (p * q) x = {p} := by
  ext t; rw [mem_sh (Nat.mul_pos hp.pos hq.pos), Finset.mem_singleton]
  refine ⟨fun ⟨ht, hd, htx⟩ => (ht.dvd_mul.mp hd).elim
    (Nat.prime_dvd_prime_iff_eq ht hp).mp
    (fun h => False.elim (hqx ((Nat.prime_dvd_prime_iff_eq ht hq).mp h ▸ htx))),
    fun h => by subst h; exact ⟨hp, dvd_mul_right _ _, hpx⟩⟩

private lemma ex_elig {i p : ℕ} (hu : 0 < u i) (hp : p.Prime)
    (hd : p ∣ u i) (hne : ({p} : Finset ℕ) ≠ shared (u i) (v i)) : ∃ k, Elig i k := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max (u i) (terms i).sum + 1)
  have hrn : ¬ r ∣ u i := fun h => by have := Nat.le_of_dvd hu h; omega
  have hpos := Nat.mul_pos hp.pos hrp.pos
  refine ⟨p * r, hpos, fun h => by have := List.le_sum_of_mem h; have := Nat.le_of_dvd hpos (dvd_mul_left r p); omega,
    noPP hpos hp hrp (fun h => hrn (h ▸ hd)) (dvd_mul_right _ _) (dvd_mul_left _ _),
    gcd_gt hpos hp (dvd_mul_right _ _) hd, ?_⟩
  rw [sh_mul hp hrp hd hrn]; exact hne

private lemma adv {i : ℕ} (h : ∃ k, Elig i k) :
    Elig i (u (i + 1)) ∧ ∀ k, Elig i k → u (i + 1) ≤ k := by
  have he : u (i + 1) = sInf {k | Elig i k} := by
    change next (terms i) = _; rw [next]; cases i <;> rfl
  rw [he]; exact ⟨Nat.sInf_mem h, fun _ hk => Nat.sInf_le hk⟩

private lemma elig (i : ℕ) : Elig i (u (i + 1)) := by
  induction i with
  | zero => exact (adv (ex_elig (p := 2) (by decide) Nat.prime_two (by decide) (by change _ ≠ (Nat.gcd 2 1).primeFactors; simp))).1
  | succ i ih =>
    refine (adv ?_).1
    have hgt : 2 ≤ u (i + 1) := by have := ih.2.2.2.1; have := Nat.gcd_le_left (u i) ih.1; omega
    obtain ⟨p, hp, q, hq, hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hgt).mp ih.2.2.1
    by_cases hs : ({p} : Finset ℕ) = shared (u (i + 1)) (v (i + 1))
    · exact ex_elig ih.1 (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
        (by rw [← hs]; simpa using hne.symm)
    · exact ex_elig ih.1 (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hs

private lemma u_gt (i : ℕ) : 1 < u i := by
  cases i with
  | zero => decide
  | succ i => exact (elig i).2.2.2.1.trans_le (Nat.gcd_le_left _ (elig i).1)

private lemma mem_terms {i x : ℕ} : x ∈ terms i ↔ x = 1 ∨ ∃ j ≤ i, u j = x := by
  induction i with
  | zero => simp [terms, u, eq_comm, or_comm]
  | succ i ih =>
    change x ∈ next (terms i) :: terms i ↔ _
    rw [List.mem_cons, ih]
    refine ⟨fun h => h.elim (fun e => .inr ⟨i + 1, le_rfl, e.symm⟩)
      (fun h => h.elim .inl fun ⟨j, hj, e⟩ => .inr ⟨j, by omega, e⟩),
      fun h => h.elim (fun e => .inr (.inl e)) fun ⟨j, hj, e⟩ => ?_⟩
    exact (eq_or_lt_of_le hj).elim (fun h => .inl (e.symm.trans (h ▸ rfl)))
      (fun h => .inr (.inr ⟨j, by omega, e⟩))

private lemma u_inj : Function.Injective u := fun i j he => by
  by_contra hne
  wlog h : i < j generalizing i j
  · exact this j i he.symm (Ne.symm hne) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (elig j).2.1 (he ▸ mem_terms.2 (.inr ⟨i, by omega, rfl⟩))

private lemma avoid_fin {α : Type} [DecidableEq α] (s : Finset α) (R : α → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ N, ∀ i ≥ N, ¬ R x i) : ∃ N, ∀ i ≥ N, ∀ x ∈ s, ¬ R x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    obtain ⟨A, hA⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨B, hB⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    exact ⟨max A B, fun i hi y hy => (Finset.mem_insert.mp hy).elim
      (fun e => e ▸ hA i (by omega)) (hB i (by omega) y)⟩

private def Recs (p : ℕ) : Prop := ∀ N, ∃ i ≥ N, p ∣ u i

private lemma occ {m p : ℕ} (hm : 1 < m) (hnp : ¬ IsPrimePow m)
    (hp : p.Prime) (hpm : p ∣ m) (hr : Recs p) : ∃ i, u i = m := by
  classical
  by_contra! hmnone
  let P := fun i => shared m (u i)
  let inc := fun i => shared (u i) (v i)
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ≥ N, m < u i := by
    obtain ⟨N, hN⟩ := avoid_fin (Finset.range (m + 1)) (fun x i => u i = x) fun x _ =>
      if hx : ∃ j, u j = x then let ⟨j, hj⟩ := hx; ⟨j + 1, fun i hi e => by have := u_inj (e.trans hj.symm); omega⟩
      else ⟨0, fun i _ e => hx ⟨i, e⟩⟩
    exact ⟨N, fun i hi => by by_contra! h; exact hN i hi (u i) (Finset.mem_range.mpr (by omega)) rfl⟩
  have forced (i : ℕ) (hi : N ≤ i) (hn : (P i).Nonempty) : P i = inc i := by
    by_contra hne
    obtain ⟨t, ht⟩ := hn
    obtain ⟨htp, htm, hti⟩ := (mem_sh hm.pos).mp ht
    have hun : m ∉ terms i := fun h => by
      rcases mem_terms.mp h with e | ⟨j, _, e⟩ <;> [omega; exact hmnone j e]
    have hle := (adv ⟨_, elig i⟩).2 m ⟨hm.pos, hun, hnp, gcd_gt hm.pos htp htm hti, hne⟩
    have := hN (i + 1) (by omega); omega
  have descent (i : ℕ) (hi : N ≤ i) (hn : (P (i + 1)).Nonempty) : P (i + 1) ⊂ P i := by
    have he := forced (i + 1) (by omega) hn
    have hsub : P (i + 1) ⊆ P i := fun t ht => by
      obtain ⟨htp, htm, _⟩ := (mem_sh hm.pos).mp ht
      have ht' : t ∈ shared (u (i + 1)) (u i) := by
        rw [← v_succ i]; change t ∈ inc (i + 1); rwa [← he]
      exact (mem_sh hm.pos).mpr ⟨htp, htm, ((mem_sh (u_gt (i + 1)).pos).mp ht').2.2⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => (elig i).2.2.2.2 ?_⟩
    exact (by simp only [inc, v_succ] : inc (i + 1) = shared (u (i + 1)) (u i)).symm.trans
      (he.symm.trans (heq.trans (forced i hi (hn.mono hsub))))
  have bound (k : ℕ) : (P (N + k)).Nonempty → (P (N + k)).card + k ≤ (P N).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]; intro hn
      have hd := descent (N + k) (by omega) hn
      have := ih (hn.mono hd.subset); have := Finset.card_lt_card hd; omega
  obtain ⟨i, hi, hd⟩ := hr (N + (P N).card + 1)
  have he : N + (i - N) = i := by omega
  have := bound (i - N) (he.symm ▸ ⟨p, (mem_sh hm.pos).mpr ⟨hp, hpm, hd⟩⟩)
  omega

private lemma ex_rec : ∃ p, p.Prime ∧ Recs p := by
  classical
  by_contra h
  have van (p : ℕ) (hp : p.Prime) : ∃ I, ∀ i ≥ I, ¬ p ∣ u i := by
    have hh : ¬ Recs p := fun hr => h ⟨p, hp, hr⟩
    simpa only [Recs, not_forall, not_exists, not_and] using hh
  obtain ⟨I, hI⟩ := van 2 Nat.prime_two
  let B := max 2 (terms I).sum
  obtain ⟨J, hJ⟩ := avoid_fin (Finset.range (B + 1)) (fun p i => p.Prime ∧ p ∣ u i) fun p _ =>
    if hp : p.Prime then let ⟨K, hK⟩ := van p hp; ⟨K, fun i hi hh => hK i hi hh.2⟩
    else ⟨0, fun _ _ hh => hp hh.1⟩
  have large {i p : ℕ} (hi : J ≤ i) (hp : p.Prime) (hd : p ∣ u i) : B < p := by
    by_contra! hl; exact hJ i hi p (Finset.mem_range.mpr (by omega)) ⟨hp, hd⟩
  have odd_u {i : ℕ} (hi : J ≤ i) : ¬ 2 ∣ u i := fun hd => by
    have := large hi Nat.prime_two hd; omega
  have cand {i p : ℕ} (hi : J ≤ i) (hp : p.Prime) (hd : p ∣ u i)
      (hne : ({p} : Finset ℕ) ≠ shared (u i) (v i)) : Elig i (2 * p) := by
    have hpl := large hi hp hd
    have hpos : 0 < 2 * p := by have := hp.pos; omega
    have hun : 2 * p ∉ terms i := fun hh => by
      rcases mem_terms.mp hh with e | ⟨j, _, e⟩
      · omega
      · by_cases hji : I ≤ j
        · exact hI j hji (e.symm ▸ dvd_mul_right 2 p)
        · have hji' : j ≤ I := by omega
          have := List.le_sum_of_mem (mem_terms.2 (.inr ⟨j, hji', e⟩)); omega
    refine ⟨hpos, hun, noPP hpos hp Nat.prime_two (by omega) (dvd_mul_left _ _) (dvd_mul_right _ _),
      gcd_gt hpos hp (dvd_mul_left _ _) hd, ?_⟩
    rw [Nat.mul_comm 2 p, sh_mul hp Nat.prime_two hd (odd_u hi)]; exact hne
  have gt2 {i p : ℕ} (hi : J ≤ i) (hp : p.Prime) (hd : p ∣ u (i + 1)) : 2 * p < u (i + 1) := by
    obtain ⟨d, hde⟩ := hd
    have hpos := (u_gt (i + 1)).pos
    have : d ≠ 0 := fun e => by simp [e] at hde; omega
    have : d ≠ 1 := fun e => (elig i).2.2.1 (by rw [hde, e, mul_one]; exact hp.isPrimePow)
    have : d ≠ 2 := fun e => odd_u (by omega : J ≤ i + 1) (hde.symm ▸ by simp [e])
    rw [hde, Nat.mul_comm 2 p]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have forced (i : ℕ) (hi : J ≤ i) : shared (u i) (v i) = {(u i).minFac} := by
    let p := (u i).minFac
    have hp := Nat.minFac_prime (by have := u_gt i; omega : u i ≠ 1)
    have hg := (elig i).2.2.2.1
    let t := (Nat.gcd (u (i + 1)) (u i)).minFac
    have ht := Nat.minFac_prime (by omega : Nat.gcd (u (i + 1)) (u i) ≠ 1)
    have htv := (Nat.minFac_dvd (Nat.gcd (u (i + 1)) (u i))).trans (Nat.gcd_dvd_left _ _)
    have htu := (Nat.minFac_dvd (Nat.gcd (u (i + 1)) (u i))).trans (Nat.gcd_dvd_right _ _)
    have hlt := (Nat.mul_le_mul_left 2 (Nat.minFac_le_of_dvd ht.two_le htu)).trans_lt (gt2 hi ht htv)
    by_contra hne
    exact (not_le_of_gt hlt) ((adv ⟨_, elig i⟩).2 _ (cand hi hp (Nat.minFac_dvd _) (fun e => hne e.symm)))
  let q := (u (J + 1)).minFac
  have hq := Nat.minFac_prime (by have := u_gt (J + 1); omega : u (J + 1) ≠ 1)
  have hh : shared (u (J + 1)) (u J) = {q} := by simpa only [v_succ] using forced (J + 1) (by omega)
  have hdiv := ((mem_sh (u_gt (J + 1)).pos).mp (show q ∈ shared (u (J + 1)) (u J) by simp [hh])).2.2
  have hle := (adv ⟨_, elig J⟩).2 _ (cand le_rfl hq hdiv fun e => (elig J).2.2.2.2 (hh.trans e))
  exact (not_le_of_gt (gt2 le_rfl hq (Nat.minFac_dvd _))) hle

end

theorem OMA.solution : type_of% @OMA.S_oeis_a394689.main := by
  intro m hm hnp
  rcases eq_or_ne m 1 with rfl | h1
  · exact ⟨1, le_rfl, by simp [a]⟩
  obtain ⟨p, hp, hr⟩ := ex_rec
  have hq := Nat.minFac_prime h1
  have hqr : Recs m.minFac := if he : m.minFac = p then he ▸ hr else fun N => by
    let k := (terms N).sum + 1
    let x := p * m.minFac ^ k
    have hx : (terms N).sum < x := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ m.minFac ^ k := Nat.pow_le_pow_left hq.two_le k
      have h3 : m.minFac ^ k ≤ x := by simpa [x] using Nat.mul_le_mul_right (m.minFac ^ k) hp.one_lt.le
      omega
    have hxp : p ∣ x := dvd_mul_right _ _
    have hxq : m.minFac ∣ x := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hpos := Nat.mul_pos hp.pos (pow_pos hq.pos k)
    obtain ⟨i, hi⟩ := occ (hp.one_lt.trans_le (Nat.le_of_dvd hpos hxp))
      (noPP hpos hp hq (Ne.symm he) hxp hxq) hp hxp hr
    exact ⟨i, by by_contra! h; have := List.le_sum_of_mem (mem_terms.2 (.inr ⟨i, h.le, hi⟩)); omega,
      hi.symm ▸ hxq⟩
  obtain ⟨i, hi⟩ := occ (by omega) hnp hq (Nat.minFac_dvd m) hqr
  exact ⟨i + 2, by omega, by simpa only [a, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
    if_false, Nat.add_sub_cancel, u] using hi⟩
