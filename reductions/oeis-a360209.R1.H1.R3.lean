import OMAReductions.R_oeis_a360209_R1

/-!
# A finite obstruction to omitting a value in A360209

Reduction of the direct surjectivity step. Credit to @bjquinn.
Uses the parent of @perturbedmuffin and results of @Oceanswave and
@MonMothma1ABY (#374623). Growth, sparsity and logarithmic accounting
through budget are from #383134 by @bjquinn, with their original credits.

The new argument removes the independent path hypothesis of #383134.
A single short path could have widely separated prime exponents at its
two ends. Instead, take a small collection of short returns whose *total*
change of prime exponents is small. Repetitions are allowed. The product
of the shifted smooth ratios then has a small denominator. Each factor
exceeds a rational with a small denominator by a strictly positive tiny
amount. Their products cannot be so close.

The two remaining conditions are about occurrence of individual terms
coprime to a fixed product and a relative collision bound on adjacent
directions. Neither condition refers to the continuation test.
-/

open Finset OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1
namespace OMA.R_oeis_a360209_R1_H1_R3

/- The invariant, shift lemmas, and blocked sums follow @Oceanswave (R1.H2)
and @MonMothma1ABY (#374623, notes #3178616 and #3178883).
The greedy cofactor estimate below is new. -/

lemma chooseStep (L : List ℕ) {p : ℕ} (hp : p.Prime)
    (hs : p ∣ L.getD 0 0 + L.getD 1 0) (hx : ¬p ∣ L.getD 1 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd (L.getD 1 0 + L.getD 0 0) ∧
    (next L).gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ next L + L.getD 0 0 ∧
      ¬q ∣ L.getD 0 0 := by
  have := Nat.lt_pow_self (n := L.sum + 1) hp.one_lt
  have hy := (hp.coprime_iff_not_dvd.2 fun h => hx ((Nat.dvd_add_right h).1 hs)).pow_left (L.sum + 1)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (show p ^ (L.sum + 1) + L.getD 0 0 ≠ 1 by omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (L.getD 1 0 + L.getD 0 0) ∧
      m.gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0})
    ⟨_, by omega, fun h => by have := L.le_sum_of_mem h; omega,
      hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd (dvd_pow_self p (by omega)) (by rwa [add_comm]))),
      (hp.coprime_iff_not_dvd.2 hx).pow_left _, q, hq, hqs,
      fun d => hq.not_dvd_one (Nat.coprime_add_self_left.2 hy ▸ Nat.dvd_gcd hqs d)⟩

lemma validStep (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < (next (terms k)).gcd ((terms k).getD 1 0 + (terms k).getD 0 0) ∧
    (next (terms k)).gcd ((terms k).getD 1 0) = 1 ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ next (terms k) + (terms k).getD 0 0 ∧ ¬q ∣ (terms k).getD 0 0 := by
  induction k with
  | zero => exact chooseStep _ Nat.prime_three (by decide) (by decide)
  | succ k ih =>
    obtain ⟨_, hq, hs, hn⟩ := ih.2.2.2.2
    exact chooseStep _ hq hs hn

lemma fresh : OMA.R_oeis_a360209_R1.H2 := by
  exact fun k => ⟨(validStep k).1, (validStep k).2.1⟩

lemma pos (n : ℕ) : 0 < a n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [a, terms]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_add_three]
    exact (fresh k).1

lemma newest (n : ℕ) : (terms n).getD 0 0 = a (n+2) := by
  cases n with
  | zero => exact a_two.symm
  | succ n => exact (a_add_three n).symm

lemma previous (n : ℕ) : (terms n).getD 1 0 = a (n+1) := by
  cases n with
  | zero => exact a_one.symm
  | succ n => exact newest n

lemma skip (n : ℕ) : (a (n+1)).Coprime (a (n+3)) := by
  rw [a_add_three, ← previous, Nat.coprime_comm]
  exact (validStep n).2.2.2.1

lemma force (m n : ℕ) (hm : 0 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hs : 1 < Nat.gcd m (a (n+1) + a (n+2))) (hx : m.Coprime (a (n+1)))
    (hw : ∃ p : ℕ, p.Prime ∧ p ∣ m + a (n+2) ∧ ¬ p ∣ a (n+2)) : a (n+3) < m := by
  have hmem : m ∉ terms n := by
    clear hs hx hw
    induction n with
    | zero =>
      have h1 := hmiss 1 (by decide)
      have h2 := hmiss 2 (by decide)
      rw [a_one] at h1
      rw [a_two] at h2
      simp [terms, h1.symm, h2.symm]
    | succ n ih =>
      rw [terms, ← a_add_three]
      intro h
      exact (List.mem_cons.mp h).elim (hmiss (n+3) (by omega)).symm ih
  refine lt_of_le_of_ne ?_ (hmiss _ (by omega))
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [← previous n] at hs hx
  rw [← newest n] at hs hw
  exact ⟨hm, hmem, hs, hx, hw⟩

lemma plentiful (u : ℕ) (hu : 64 ≤ u) :
    4*u^3 < (u^6).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hu' : (64 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (1 : ℝ) < u := by linarith
  have h6 : (1 : ℝ) < (u:ℝ)^6 := one_lt_pow₀ h1 (by decide)
  have hl : Real.log ((u:ℝ)^6) ≤ 6*u := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith)]
  have ha : Real.log ((u:ℝ)^6+1) ≤ 7*u := by
    have he : (u:ℝ)^6+1 ≤ (u:ℝ)^7 := by
      rw [pow_succ]
      nlinarith
    apply (Real.log_le_log (by positivity) he).trans
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith)]
  have hb := Chebyshev.pi_ge (u^6)
  push_cast at hb
  suffices (4:ℝ)*u^3 < ((u^6).primeCounting:ℝ) by exact_mod_cast this
  apply lt_of_lt_of_le _ hb
  apply (lt_div_iff₀ (Real.log_pos h6)).mpr
  have h2 : (64:ℝ) < (u:ℝ)^2 := by nlinarith
  have h3 : (1:ℝ) < (u:ℝ)^3 := one_lt_pow₀ h1 (by decide)
  linarith only [ha, mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(u:ℝ)^3 by positivity),
    mul_lt_mul_of_pos_right Real.log_two_gt_d9 (show 0 < (u:ℝ)^6 by positivity),
    mul_lt_mul_of_pos_right h2 (show 0 < (u:ℝ)^4 by positivity),
    mul_lt_mul_of_pos_right h3 (show 0 < (u:ℝ) by linarith)]

lemma spare (u P : ℕ) (hu : 64 ≤ u) (hp : 0 < P) (hP : P ≤ 2^(4*u^3)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ u^6 ∧ ¬ t ∣ P := by
  by_contra! hh
  have hs : (u^6).primesLE ⊆ P.primeFactors := by
    intro t ht
    obtain ⟨hle,htp⟩ := Nat.mem_primesLE.mp ht
    exact Nat.mem_primeFactors.mpr ⟨htp,hh t htp hle,hp.ne'⟩
  have he : 2 ^ P.primeFactors.card ≤ P := calc
    _ = ∏ _ ∈ P.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ P.primeFactors, p := Finset.prod_le_prod (fun _ _ => by decide)
      (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ P := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd P)
  exact (plentiful u hu).not_ge ((Finset.card_le_card hs).trans
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans hP)))

lemma competitor (n p t : ℕ) (hp : p.Prime)
    (hs : p ∣ a (n+1) + a (n+2)) (hx : ¬p ∣ a (n+1))
    (ht : t.Prime) (hf : ¬t ∣ (terms n).prod) : a (n+3) ≤ p*t := by
  have hnew : p*t ∉ terms n := fun h => hf (dvd_trans (dvd_mul_left _ _) (List.dvd_prod h))
  have ht' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n+2) : t.Coprime (a i) :=
    ht.coprime_iff_not_dvd.mpr fun h =>
      hf (dvd_trans h (List.dvd_prod (mem_terms n i hi hi')))
  have hcy : (p*t).Coprime (a (n+2)) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hx ((Nat.dvd_add_left h).mp hs))).mul_left
      (ht' _ (by omega) le_rfl)
  have hcx := (hp.coprime_iff_not_dvd.mpr hx).mul_left (ht' (n+1) (by omega) (by omega))
  have hpt := Nat.mul_pos hp.pos ht.pos
  have hgt := pos (n+2)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show p*t+a (n+2) ≠ 1 by omega)
  have hqn : ¬q ∣ a (n+2) := fun h =>
    hq.not_dvd_one ((Nat.coprime_add_self_left.mpr hcy).gcd_eq_one ▸ Nat.dvd_gcd hqd h)
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [previous, newest]
  exact ⟨hpt, hnew, hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpt)
    (Nat.dvd_gcd (dvd_mul_right _ _) hs)), hcx, q, hq, hqd, hqn⟩
lemma driver (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ a (n+1) + a (n+2) ∧
    ¬p ∣ a (n+1) ∧ p ∣ a (n+3) := by
  have hv := validStep n
  rw [previous, newest, ← a_add_three] at hv
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hv.2.2.1.ne'
  obtain ⟨hz,hs⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨p,hp,hs,fun hx => hp.not_dvd_one (hv.2.2.2.1 ▸ Nat.dvd_gcd hz hx),hz⟩

lemma prefixEstimate (n : ℕ) :
    a (n+1) ≤ 2^(4*(n+64)^2) ∧ a (n+2) ≤ 2^(4*(n+64)^2) ∧
    0 < (terms n).prod ∧ (terms n).prod ≤ 2^(4*(n+64)^3) := by
  induction n with
  | zero =>
    rw [a_one,a_two]
    have h (j : ℕ) (hj : 1 ≤ j) : 2 ≤ 2^j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    exact ⟨one_le_pow₀ (by decide), h _ (by norm_num), by simp [terms],
      by simpa only [terms, List.prod_cons, List.prod_nil, mul_one] using h (4*(0+64)^3) (by norm_num)⟩
  | succ n ih =>
    let u := n+64
    obtain ⟨p,hp,hs,hx,_⟩ := driver n
    obtain ⟨t,ht,htb,hf⟩ := spare u _ (by unfold u; omega) ih.2.2.1 ih.2.2.2
    have hs' := Nat.le_of_dvd (Nat.add_pos_left (pos (n+1)) _) hs
    have hpb : p ≤ 2^(4*u^2+1) := by
      rw [pow_succ]
      exact hs'.trans (by rw [mul_two]; exact Nat.add_le_add ih.1 ih.2.1)
    have htb' : t ≤ 2^(u*6) := by
      rw [pow_mul]
      exact htb.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 6)
    have hz : a (n+3) ≤ 2^(4*(u+1)^2) := calc
      _ ≤ p*t := competitor n p t hp hs hx ht hf
      _ ≤ 2^(4*u^2+1) * 2^(u*6) := Nat.mul_le_mul hpb htb'
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [show n+1+64=u+1 by unfold u; omega]
    refine ⟨ih.2.1.trans (Nat.pow_le_pow_right (by decide) ?_), hz, ?_, ?_⟩
    · change 4*u^2 ≤ 4*(u+1)^2
      gcongr <;> omega
    · rw [terms, List.prod_cons, ← a_add_three]
      exact Nat.mul_pos (pos _) ih.2.2.1
    · rw [terms, List.prod_cons, ← a_add_three]
      apply (Nat.mul_le_mul hz ih.2.2.2).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change 4*(u+1)^2+4*u^3 ≤ 4*(u+1)^3
      ring_nf
      omega

lemma cofactor (n p : ℕ) (hp : p.Prime) (hs : p ∣ a (n+1) + a (n+2))
    (hx : ¬p ∣ a (n+1)) : a (n+3) ≤ p*(n+64)^6 := by
  obtain ⟨t,ht,htb,hf⟩ := spare (n+64) _ (by omega) (prefixEstimate n).2.2.1 (prefixEstimate n).2.2.2
  exact (competitor n p t hp hs hx ht hf).trans (Nat.mul_le_mul_left _ htb)

lemma smooth_bound (S : Finset ℕ) (m L : ℕ) (hm : 1 < m)
    (hs : ∀ y ∈ S, y + m < 2^L ∧ (y+m).primeFactors ⊂ m.primeFactors) :
    S.card ≤ m.primeFactors.card * L^(m.primeFactors.card-1) := by
  classical
  let T (p : ℕ) := S.filter (fun y => p ∉ (y+m).primeFactors)
  have cover : S ⊆ m.primeFactors.biUnion T := by
    intro y hy
    have h := (hs y hy).2
    obtain ⟨p, hp, hp'⟩ := (ssubset_iff_of_subset h.1).mp h
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, hp'⟩⟩
  have bound (p : ℕ) (hp : p ∈ m.primeFactors) :
      (T p).card ≤ L^(m.primeFactors.card-1) := by
    let P := m.primeFactors.erase p
    have digits (y : ↥(T p)) (q : ↥P) : (y.val+m).factorization q.val < L := by
      have hq := Nat.prime_of_mem_primeFactors (mem_erase.mp q.property).2
      have hlt := (hs y.val (mem_filter.mp y.property).1).1
      by_contra! h
      have hd : q.val ^ L ∣ y.val + m :=
        (hq.pow_dvd_iff_le_factorization (by omega)).mpr h
      exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hq.two_le L).trans
        (Nat.le_of_dvd (by omega) hd))
    let f : ↥(T p) → ↥P → Fin L := fun y q =>
      ⟨(y.val+m).factorization q.val, digits y q⟩
    have zero_out (y : ↥(T p)) (q : ℕ) (hq : q ∉ P) :
        (y.val+m).factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      intro h
      have hy := mem_filter.mp y.property
      apply hq
      exact mem_erase.mpr ⟨fun he => hy.2 (he ▸ h), (hs y.val hy.1).2.1 h⟩
    have inj : Function.Injective f := by
      intro y z he
      apply Subtype.ext
      apply Nat.add_right_cancel (m := m)
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ P
      · exact congrArg Fin.val (congrFun he ⟨q,hq⟩)
      · rw [zero_out y q hq, zero_out z q hq]
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, P,
      card_erase_of_mem hp] using Fintype.card_le_of_injective f inj
  calc
    S.card ≤ (m.primeFactors.biUnion T).card := card_le_card cover
    _ ≤ ∑ p ∈ m.primeFactors, (T p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ m.primeFactors, L^(m.primeFactors.card-1) := sum_le_sum bound
    _ = _ := by simp

lemma blocked (m n p : ℕ) (hm : 1 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hx : ∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1))
    (hp : p ∈ m.primeFactors) (hs : p ∣ a (n+1) + a (n+2))
    (hz : m ≤ a (n+3)) :
    (a (n+2)+m).primeFactors ⊆ m.primeFactors.erase p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have co : m.Coprime (a (n+1)) :=
    Nat.coprime_of_dvd (fun q hq hqm => hx q (Nat.mem_primeFactors.mpr ⟨hq,hqm,hn⟩))
  have hg : 1 < Nat.gcd m (a (n+1)+a (n+2)) :=
    hpr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd hd hs))
  intro q hq
  obtain ⟨hprime,hsum,_⟩ := Nat.mem_primeFactors.mp hq
  have hy : q ∣ a (n+2) := by
    by_contra h
    exact hz.not_gt (force m n (by omega) hmiss hg co
      ⟨q,hprime,by rwa [Nat.add_comm],h⟩)
  have hqm := (Nat.dvd_add_right hy).mp hsum
  have hne : q ≠ p := by
    rintro rfl
    exact hx _ hp ((Nat.dvd_add_left hy).mp hs)
  exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hprime,hqm,hn⟩⟩

lemma inject_shift (d : ℕ) (hd : 0 < d) : Function.Injective (fun n => a (n+d)) := by
  intro i j heq
  change a (i+d) = a (j+d) at heq
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt fresh (i+d) (j+d) (by omega) (by omega) heq).elim
  · exact h
  · exact (ne_of_lt fresh (j+d) (i+d) (by omega) (by omega) heq.symm).elim

/-- If m is omitted, the number of relevant pairs with second term
    below 2^L is bounded by a polynomial in L. -/
lemma sparse (m L : ℕ) (hm : 1 < m) (hl : m ≤ 2^L)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (S : Finset ℕ) (hs : ∀ n ∈ S, a (n+2) < 2^L ∧
      (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
      ∃ p ∈ m.primeFactors, p ∣ a (n+1) + a (n+2)) :
    S.card ≤ m + m.primeFactors.card * (L+1)^(m.primeFactors.card-1) := by
  let T := S.filter (fun n => a (n+3) < m)
  let U := S.filter (fun n => ¬ a (n+3) < m)
  have ht : T.card ≤ m := by
    have sub : T.image (fun n => a (n+3)) ⊆ Finset.range m := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa only [Finset.card_image_of_injective T (inject_shift 3 (by decide)),
      Finset.card_range] using Finset.card_le_card sub
  have hu := smooth_bound (U.image (fun n => a (n+2))) m (L+1) hm (by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hh,hz⟩ := Finset.mem_filter.mp hn
    obtain ⟨hy,hx,p,hp,hps⟩ := hs n hh
    have sub := blocked m n p hm hmiss hx hp hps (by omega)
    refine ⟨by rw [pow_succ]; omega, sub.trans (Finset.erase_subset _ _), ?_⟩
    intro rev
    exact Finset.notMem_erase p _ (sub (rev hp)))
  rw [Finset.card_image_of_injective U (inject_shift 2 (by decide))] at hu
  have he : T.card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun n => a (n+3) < m)
  exact he ▸ Nat.add_le_add ht hu

lemma shortReturns (H : ℕ → ℕ) (N h : ℕ)
    (up : ∀ i < N, H (i+1) ≤ H i + 1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < N)
    (down : ∀ i ∈ S, ∀ j ∈ S, i < j → j ≤ i+h → H j + h ≤ H i) :
    h*S.card ≤ H 0 + 2*N + h := by
  have grow (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : H j + i ≤ H i + j := by
    induction j, hij using Nat.le_induction with
    | base => omega
    | succ j h ih =>
      have := up j (by omega)
      have := ih (by omega)
      omega
  suffices S.Nonempty → ∃ j ∈ S, h*S.card + H j ≤ H 0 + 2*j + h by
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨j,hj,hb⟩ := this hn
    have := hs j hj
    omega
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hj ih =>
    intro _
    have hsj : j < N := hs _ (mem_insert_self _ _)
    have hsub : S ⊆ insert j S := subset_insert _ _
    have hnj : j ∉ S := fun he => (hj _ he).false
    refine ⟨j, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem hnj, Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have := grow 0 j (by omega) (by omega)
      simp only [card_empty,mul_zero]
      omega
    obtain ⟨i,hi,hb⟩ := ih (fun k hk => hs k (hsub hk))
      (fun k hk l hl => down k (hsub hk) l (hsub hl)) hne
    have hij := hj i hi
    by_cases hclose : j ≤ i+h
    · have := down i (hsub hi) j (mem_insert_self _ _) hij hclose
      omega
    · have := grow i j hij.le hsj.le
      omega

lemma logDrop (K x h : ℕ) (hk : 1 < K) (hx : 0 < x) :
    Nat.log K (x*K^h) = Nat.log K x + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base hk (by positivity), ih, Nat.add_assoc]

lemma growthStep (K i : ℕ) (hk : 1 < K) (hb : 2*(i+1+64)^6 ≤ K) :
    Nat.log K (max (a (i+3)) (a (i+4))) ≤ Nat.log K (max (a (i+2)) (a (i+3))) + 1 := by
  let M := max (a (i+2)) (a (i+3))
  have hm : 0 < M := (pos _).trans_le (le_max_left _ _)
  rw [← Nat.log_mul_base hk hm.ne']
  apply Nat.log_mono_right
  apply max_le ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨p,hp,hs,hx,_⟩ := driver (i+1)
  have hb' : p ≤ M*2 := by
    apply (Nat.le_of_dvd (Nat.add_pos_left (pos _) _) hs).trans
    rw [mul_two]
    exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
  exact (cofactor (i+1) p hp hs hx).trans
    ((Nat.mul_le_mul_right _ hb').trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb))

open Filter Topology in
lemma smallPoly (A B d : ℕ) :
    ∃ U : ℕ, ∀ L ≥ U, A*(B*L)^d < 2^L := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).const_mul
      ((A:ℝ)*B^d)
    rw [mul_zero] at ht
    obtain ⟨U,hU⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    refine ⟨U,fun L hL => ?_⟩
    have this := hU L hL
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc, ← mul_pow] at this
    exact_mod_cast this

lemma scale (m L : ℕ) (hl : 64 ≤ L) (hm : m ≤ L) :
    m * (2^L+64)^6 ≤ 2^(16*L) := by
  have hn : L ≤ 2^L := Nat.lt_two_pow_self.le
  have h : 2^L+64 ≤ 2^(L+1) := by rw [pow_succ]; omega
  apply (Nat.mul_le_mul (hm.trans hn) (Nat.pow_le_pow_left h 6)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma budget (c m s C : ℕ) : ∃ U : ℕ, ∀ L ≥ U,
    4*c*(m + s*(16*L*(C+1)+2)^(s-1)) + 4*c+3 < 2^L := by
  obtain ⟨U,hU⟩ := smallPoly (4*c*(m+s)+4*c+3) (16*(C+1)+2) (s-1)
  refine ⟨U+1,fun L hL => ?_⟩
  have hh : 16*L*(C+1)+2 ≤ (16*(C+1)+2)*L := by nlinarith
  have he := Nat.pow_le_pow_left hh (s-1)
  have hp : 1 ≤ ((16*(C+1)+2)*L)^(s-1) := one_le_pow₀ (by nlinarith)
  apply lt_of_le_of_lt _ (hU L (by omega))
  linarith only [Nat.mul_le_mul_left (4*c*s) he, Nat.mul_le_mul_left (4*c*m+4*c+3) hp]

/- Finite balancing. Walk in the direction of negative scalar product until
two partial sums nearly agree. If some direction is unavailable, charge its
small absolute scalar products to the costs and eliminate a coordinate. -/

lemma finiteBox (S : Finset ℕ) (R e : ℝ) (he : 0 < e) :
    ∃ K : ℕ, ∀ u : ℕ → ℕ → ℝ, (∀ i, ∀ p ∈ S, |u i p| ≤ R) →
      ∃ i j : ℕ, i < j ∧ j ≤ K ∧ ∀ p ∈ S, |u j p - u i p| ≤ e := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*R/e)
  let cell := fun (u : ℕ → ℝ) (p : ℕ) => ⌊(u p + R)/e⌋₊
  refine ⟨Fintype.card (↥S → Fin L), fun u hu => ?_⟩
  let f : ℕ → (↥S → Fin L) := fun i p => ⟨cell (u i) p, by
    have h := (abs_le.mp (hu i p p.2)).2
    unfold cell
    apply (Nat.floor_lt (div_nonneg (by linarith [(abs_le.mp (hu i p p.2)).1]) he.le)).mpr
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) he.le) hL⟩
  have hex : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card (↥S → Fin L) ∧ f i = f j := by
    by_contra! h
    have hinj : Function.Injective (fun i : Fin (Fintype.card (↥S → Fin L) + 1) => f i) := by
      intro i j hij
      ext
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (h i j hlt (by omega) hij).elim
      · exact heq
      · exact (h j i hgt (by omega) hij.symm).elim
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨i,j,hij,hj,hf⟩ := hex
  refine ⟨i,j,hij,hj,?_⟩
  intro p hp
  have hc : cell (u i) p = cell (u j) p := congrArg Fin.val (congrFun hf ⟨p,hp⟩)
  have bd (k : ℕ) :
      (cell (u k) p : ℝ)*e ≤ u k p + R ∧ u k p + R < ((cell (u k) p : ℝ)+1)*e := by
    have hn : 0 ≤ u k p + R := by linarith [(abs_le.mp (hu k p hp)).1]
    exact ⟨(le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hn he.le)),
      (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)⟩
  have bi := bd i
  have bj := bd j
  rw [hc] at bi
  rw [abs_le]
  constructor <;> linarith

lemma walkStep (S : Finset ℕ) (hs : S.Nonempty) (h : ℝ) (hh : 0 < h)
    (v : ℕ → ℕ → ℝ) (G : ℕ → Prop) (g0 : ∃ i, G i)
    (hb : ∀ i, G i → ∀ p ∈ S, |v i p| ≤ 1)
    (hg : ∀ w : ℕ → ℝ, (∀ p ∈ S, |w p| ≤ 1) → (∃ p ∈ S, |w p| = 1) →
      ∃ i, G i ∧ (∑ p ∈ S, w p * v i p) ≤ -1 / h)
    (w : ℕ → ℝ) :
    ∃ i, G i ∧ (∑ p ∈ S, (w p + v i p)^2) ≤
      max (∑ p ∈ S, (w p)^2) (S.card * ((S.card : ℝ)*h+1)^2) := by
  obtain ⟨p,hp,hm⟩ := exists_max_image S (fun p => |w p|) hs
  by_cases hq : |w p| ≤ (S.card:ℝ)*h
  · obtain ⟨i,hi⟩ := g0
    refine ⟨i,hi,le_trans ?_ (le_max_right _ _)⟩
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    have hu := (abs_add_le (w r) (v i r)).trans (add_le_add ((hm r hr).trans hq) (hb i hi r hr))
    exact sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hw : 0 < |w p| := (show 0 ≤ (S.card : ℝ)*h by positivity).trans_lt (lt_of_not_ge hq)
  obtain ⟨i,hi,hneg⟩ := hg (fun r => w r / |w p|) (by
    intro r hr
    rw [abs_div, abs_abs, div_le_iff₀ hw, one_mul]
    exact hm r hr) ⟨p,hp,by rw [abs_div,abs_abs,div_self hw.ne']⟩
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hneg
  have hn : (∑ r ∈ S, w r * v i r) ≤ -(S.card:ℝ) := by
    apply le_trans ((div_le_iff₀ hw).mp hneg)
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    linarith
  refine ⟨i,hi,le_trans ?_ (le_max_left _ _)⟩
  have h1 := sum_le_sum (s := S) (f := fun r => (w r + v i r)^2)
    (g := fun r => (w r)^2 + 2*(w r*v i r) + 1) (fun r hr => by
      have ha : (v i r)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using hb i hi r hr)
      nlinarith)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
  linarith [show (0:ℝ) ≤ S.card by positivity]

lemma walk (S : Finset ℕ) (hs : S.Nonempty) (h e : ℝ) (hh : 0 < h) (he : 0 < e) :
    ∃ K : ℕ, ∀ (v : ℕ → ℕ → ℝ) (G : ℕ → Prop), (∃ i, G i) →
    (∀ i, G i → ∀ p ∈ S, |v i p| ≤ 1) →
    (∀ w : ℕ → ℝ, (∀ p ∈ S, |w p| ≤ 1) → (∃ p ∈ S, |w p| = 1) →
      ∃ i, G i ∧ (∑ p ∈ S, w p * v i p) ≤ -1 / h) →
    ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ ∃ f : ℕ → ℕ, (∀ j < k, G (f j)) ∧
      ∀ p ∈ S, |∑ j ∈ range k, v (f j) p| ≤ e := by
  let A := (S.card : ℝ) * ((S.card:ℝ)*h + 1)^2
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨K,hK⟩ := finiteBox S (A+1) e he
  refine ⟨K,fun v G g0 hb hg => ?_⟩
  choose t ht0 ht using walkStep S hs h hh v G g0 hb hg
  let u : ℕ → ℕ → ℝ := Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun _ => 0) (fun _ w p => w p + v (t w) p)
  have hu (i : ℕ) : ∑ p ∈ S, (u i p)^2 ≤ A := by
    induction i with
    | zero =>
      change ∑ _ ∈ S, (0:ℝ)^2 ≤ A
      simpa [zero_pow] using ha
    | succ i hi => exact (ht (u i)).trans (max_le hi le_rfl)
  obtain ⟨i,j,hij,hj,hclose⟩ := hK u (by
    intro i p hp
    have hw := (single_le_sum (s := S) (f := fun q => (u i q)^2)
      (fun q _ => sq_nonneg _) hp).trans (hu i)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u i p + 1),sq_nonneg (u i p - 1)])
  obtain ⟨k,rfl⟩ : ∃ k, j=i+k := ⟨j-i,by omega⟩
  refine ⟨k,by omega,by omega,fun a => t (u (i+a)),fun _ _ => ht0 _,?_⟩
  intro p hp
  have hu' (a : ℕ) : v (t (u (i+a))) p = u (i+(a+1)) p - u (i+a) p := by
    change _ = u (i+a) p + v (t (u (i+a))) p - u (i+a) p
    ring
  simp_rw [hu']
  rw [sum_range_sub (fun j => u (i+j) p)]
  exact hclose p hp

lemma hasLight (I : Finset ℕ) (ne : I.Nonempty) (d : ℕ → ℝ) (A : ℝ)
    (ha : 1 < A) (hd : (∑ i ∈ I, d i) ≤ (I.card:ℝ)/A) :
    ∃ i ∈ I, d i < 1 := by
  by_contra! bad
  have ht := sum_le_sum (s := I) (f := fun _ => (1:ℝ)) bad
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  have hh : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  exact not_lt_of_ge (ht.trans hd) (div_lt_self hh ha)

lemma plane (I S : Finset ℕ) (d : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (A h : ℝ) (ha : 1 < A) (hh : A ≤ h)
    (hd : (∑ i ∈ I, d i) ≤ (I.card:ℝ)/A) (hn : ∀ i ∈ I, 0 ≤ d i)
    (hb : ∀ i ∈ I, ∀ p ∈ S, |v i p| ≤ 1)
    (hm : ∀ p ∈ S, |∑ i ∈ I, v i p| ≤ (I.card:ℝ)/A)
    (w : ℕ → ℝ) (hw : ∀ p ∈ S, |w p| ≤ 1)
    (hg : ∀ i ∈ I, d i < 1 → -1 / h < ∑ p ∈ S, w p * v i p) :
    (∑ i ∈ I, |∑ p ∈ S, w p * v i p|) ≤ (3*S.card+2)*((I.card:ℝ)/A) := by
  let f := fun i => ∑ p ∈ S, w p * v i p
  have hp : 0 < A := by linarith
  have hm' : (∑ i ∈ I, f i) ≤ S.card*((I.card:ℝ)/A) := by
    unfold f
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hps
    rw [← mul_sum]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    simpa using mul_le_mul (hw p hps) (hm p hps) (abs_nonneg _) zero_le_one
  have ht (i : ℕ) (hi : i ∈ I) : |f i| ≤ f i + 2*(1/A) + 2*S.card*d i := by
    have hi' : -1/A - S.card*d i ≤ f i := by
      by_cases hl : d i < 1
      · have hs : 0 ≤ (S.card:ℝ)*d i := mul_nonneg (by positivity) (hn i hi)
        have hi'' : -1 / h < f i := hg i hi hl
        have hn' := one_div_le_one_div_of_le hp hh
        rw [neg_div] at hi'' ⊢
        linarith
      · have he : -(S.card:ℝ) ≤ f i := by
          change _ ≤ ∑ p ∈ S, w p * v i p
          have hl' : (∑ _p ∈ S, (-1:ℝ)) ≤ ∑ p ∈ S, w p * v i p := by
            apply sum_le_sum
            intro p hps
            apply (abs_le.mp ?_).1
            rw [abs_mul]
            simpa using mul_le_mul (hw p hps) (hb i hi p hps) (abs_nonneg _) zero_le_one
          simpa using hl'
        have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hl) (show (0:ℝ) ≤ S.card by positivity)
        rw [neg_div]
        linarith [show 0 < 1/A by positivity]
    rw [neg_div] at hi'
    rw [abs_le]
    have hdn := mul_nonneg (show 0 ≤ 2*(S.card:ℝ) by positivity) (hn i hi)
    constructor <;> linarith [show 0 < 1/A by positivity]
  have hs := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hs
  change (∑ i ∈ I, |f i|) ≤ _
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(S.card:ℝ) by positivity)
  have heq : (I.card:ℝ)*(2*(1/A)) = 2*(I.card/A) := by ring
  linarith only [hs,hm',he,heq]

lemma recover (S : Finset ℕ) (v : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (p : ℕ) (hp : p ∈ S)
    (hw : ∀ i ∈ S, |w i| ≤ 1) (hw' : |w p| = 1)
    (f : ℕ → ℕ) (k : ℕ) (τ e : ℝ) (he : 0 < e) (ht : k*τ ≤ e/2)
    (hv : ∀ j < k, |∑ r ∈ S, w r * v (f j) r| ≤ τ)
    (hs : ∀ q ∈ S.erase p, |∑ j ∈ range k, v (f j) q| ≤ e/(2*S.card)) :
    ∀ q ∈ S, |∑ j ∈ range k, v (f j) q| ≤ e := by
  have hc : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
  have he' : 0 ≤ e/(2*S.card) := by positivity
  intro q hq
  by_cases heq : q = p
  · subst q
    have hb := (abs_sum_le_sum_abs (fun j => ∑ r ∈ S, w r * v (f j) r) (range k)).trans
      (sum_le_sum (g := fun _ => τ) (fun j hj => hv j (mem_range.mp hj)))
    rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at hb
    simp_rw [← mul_sum] at hb
    let u := fun r => w r * ∑ j ∈ range k, v (f j) r
    have hh : |∑ r ∈ S.erase p, u r| ≤ e/2 := by
      have ht' := (abs_sum_le_sum_abs u (S.erase p)).trans
        (sum_le_sum (g := fun _ => e/(2*S.card)) (by
          intro r hr
          unfold u
          rw [abs_mul]
          simpa using mul_le_mul (hw r (mem_of_mem_erase hr)) (hs r hr) (abs_nonneg _) zero_le_one))
      rw [sum_const,nsmul_eq_mul] at ht'
      apply le_trans ht'
      have hle : ((S.erase p).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (erase_subset p S)
      apply le_trans (mul_le_mul_of_nonneg_right hle he')
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
      exact le_of_eq (by ring)
    have hs' := add_le_add (hb.trans ht) hh
    have hd : (∑ r ∈ S, u r) - (∑ r ∈ S.erase p, u r) = u p := by
      exact sub_eq_of_eq_add (add_sum_erase S u hp).symm
    have hn := (abs_sub (∑ r ∈ S, u r) (∑ r ∈ S.erase p, u r)).trans hs'
    rw [hd] at hn
    unfold u at hn
    rw [abs_mul,hw',one_mul] at hn
    linarith
  · apply le_trans (hs q (mem_erase.mpr ⟨heq,hq⟩))
    exact div_le_self he.le (by linarith)

lemma tolerance (H : ℕ) (e : ℕ → ℝ) (he : ∀ h, 0 < e h) (K : ℕ → ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ h ≤ H, ∀ k ≤ K h, k*(1/(R:ℝ)) ≤ e h/2 := by
  choose n hn using fun h => exists_nat_gt (2*(K h:ℝ)/e h)
  let R := (range (H+1)).sup n + 1
  refine ⟨R,by unfold R; omega,?_⟩
  have hr : (0:ℝ) < R := by unfold R; positivity
  intro h hh k hk
  have hn' : n h ≤ R := le_trans (le_sup (f := n) (mem_range.mpr (by omega : h < H+1)))
    (Nat.le_succ _)
  have hcast : (n h:ℝ) ≤ R := by exact_mod_cast hn'
  have h1 := (div_lt_iff₀ (he h)).mp ((hn h).trans_le hcast)
  rw [← mul_div_assoc, mul_one,div_le_iff₀ hr]
  linarith [show (k:ℝ) ≤ K h by exact_mod_cast hk]

lemma addCost (I : Finset ℕ) (d u : ℕ → ℝ) (A B R M : ℝ)
    (ha : 0 < A) (hb : 0 < B) (hr : 0 < R) (hle : M*R*(2*B) ≤ A)
    (hd : (∑ i ∈ I, d i) ≤ (I.card:ℝ)/(2*B))
    (hu : (∑ i ∈ I, u i) ≤ M*(I.card/A)) :
    (∑ i ∈ I, (d i + R*u i)) ≤ I.card/B := by
  have hs : R*(M*(I.card/A)) ≤ I.card/(2*B) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ ha (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hle (show (0:ℝ) ≤ I.card by positivity)]
  rw [sum_add_distrib,← mul_sum]
  apply le_trans (add_le_add hd ((mul_le_mul_of_nonneg_left hu hr.le).trans hs))
  exact le_of_eq (by ring)

lemma balance (S : Finset ℕ) (e : ℕ → ℝ) (he : ∀ h, 0 < e h) :
    ∃ K : ℕ → ℕ, ∀ F : ℕ → ℕ, ∃ A : ℕ, 2 ≤ A ∧
    ∀ (I : Finset ℕ), I.Nonempty → ∀ (v : ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ),
    (∀ i ∈ I, ∀ p ∈ S, |v i p| ≤ 1) →
    (∀ p ∈ S, |∑ i ∈ I, v i p| ≤ I.card/(A:ℝ)) →
    (∀ i ∈ I, ∀ h, 0 ≤ d i h) →
    (∀ B : ℕ, 2 ≤ B → B ≤ A → ∃ h : ℕ, B ≤ h ∧ h ≤ F B ∧
      (∑ i ∈ I, d i h) ≤ (I.card:ℝ)/B) →
    ∃ h : ℕ, 2 ≤ h ∧ h ≤ (range (A+1)).sup F ∧
    ∃ k : ℕ, 0 < k ∧ k ≤ K h ∧ ∃ f : ℕ → ℕ,
      (∀ j < k, f j ∈ I ∧ d (f j) h < 1) ∧ ∀ p ∈ S, |∑ j ∈ range k, v (f j) p| ≤ e h := by
  induction S using Finset.strongInductionOn generalizing e with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨fun _ => 1, fun F => ⟨2,le_rfl,?_⟩⟩
      intro I ne v d _ _ _ hg
      obtain ⟨h,hh,hf,hd⟩ := hg 2 le_rfl le_rfl
      obtain ⟨i,hi,hl⟩ := hasLight I ne (fun i => d i h) 2 (by norm_num) (by simpa using hd)
      exact ⟨h,hh,hf.trans (le_sup (f := F) (mem_range.mpr (by decide : 2 < 2+1))),
        1,by decide,le_rfl,fun _ => i,fun _ _ => ⟨hi,hl⟩,by simp⟩
    have hc := card_pos.mpr hs
    let e' := fun h => e h / (2 * S.card)
    have he' (h : ℕ) : 0 < e' h := div_pos (he h) (by positivity)
    choose! L hL using fun p (hp : p ∈ S) => ih _ (erase_ssubset hp) e' he'
    choose! J hJ using fun (h : ℕ) (hh : 2 ≤ h) =>
      walk S hs h (e h) (by exact_mod_cast (by omega : 0 < h)) (he h)
    let K := fun h => max (J h) (S.sup (fun p => L p h))
    refine ⟨K,fun F => ?_⟩
    let F' := fun b => F (2*b)
    choose! D hD hrec using fun p (hp : p ∈ S) => hL p hp F'
    let U := S.sup D
    let H := (range (U+1)).sup F'
    obtain ⟨R,hr,hR⟩ := tolerance H e he K
    let M := 3*S.card+2
    let A := M*R*(2*U) + 2*U + 2
    have ha : 2 ≤ A := by unfold A; omega
    have hu : 2*U ≤ A := by unfold A; omega
    refine ⟨A,ha,?_⟩
    intro I ne v d hb hm hn hg
    obtain ⟨h,hh,hf,hd⟩ := hg A ha le_rfl
    have ha' : 1 < (A:ℝ) := by exact_mod_cast (by omega : 1 < A)
    let G := fun i => i ∈ I ∧ d i h < 1
    have g0 : ∃ i, G i := hasLight I ne (fun i => d i h) A ha' hd
    by_cases hall : ∀ w : ℕ → ℝ, (∀ p ∈ S, |w p| ≤ 1) → (∃ p ∈ S, |w p| = 1) →
        ∃ i, G i ∧ (∑ p ∈ S, w p * v i p) ≤ -1 / (h:ℝ)
    · obtain ⟨k,hk,hk',f,hg',hs'⟩ := hJ h (ha.trans hh) v G g0 (fun i hi => hb i hi.1) hall
      exact ⟨h,ha.trans hh,hf.trans (le_sup (f := F) (mem_range.mpr (by omega : A < A+1))),
        k,hk,hk'.trans (le_max_left _ _),f,hg',hs'⟩
    push Not at hall
    obtain ⟨w,hw,⟨p,hp,hw'⟩,hpos⟩ := hall
    let u := fun i => |∑ r ∈ S, w r * v i r|
    have hsmall : (∑ i ∈ I, u i) ≤ (M:ℝ)*(I.card/A) := by
      unfold M u
      push_cast
      exact plane I S (fun i => d i h) v A h ha' (by exact_mod_cast hh) hd
        (fun i hi => hn i hi h) hb hm w hw (fun i hi hl => hpos i ⟨hi,hl⟩)
    have hdu : D p ≤ U := le_sup (f := D) hp
    have hdp := hD p hp
    have hrec' := hrec p hp I ne v (fun i b => d i b + R*u i)
      (fun i hi q hq => hb i hi q (mem_of_mem_erase hq))
      (fun q hq => (hm q (mem_of_mem_erase hq)).trans (div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (by omega : 0 < D p)) (by exact_mod_cast (by omega : D p ≤ A))))
      (fun i hi b => add_nonneg (hn i hi b) (mul_nonneg (by positivity) (abs_nonneg _)))
    have ha0 : 0 < (A:ℝ) := by linarith
    obtain ⟨b,hb',hb'',k,hk,hk',f,hf',hs'⟩ := hrec' (by
      intro B hB hB'
      obtain ⟨b,hb1,hb2,hb3⟩ := hg (2*B) (by omega) (by omega)
      refine ⟨b,by omega,hb2,?_⟩
      apply addCost I (fun i => d i b) u A B R M ha0 (by positivity) (by positivity) _ _ hsmall
      · have hle : M*R*(2*B) ≤ A :=
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (hB'.trans hdu))).trans (by unfold A; omega)
        exact_mod_cast hle
      · simpa using hb3)
    have hbound : b ≤ H := hb''.trans (Finset.sup_le (fun i hi =>
      le_sup (f := F') (mem_range.mpr ((mem_range.mp hi).trans_le (Nat.add_le_add_right hdu 1)))))
    have hfa : b ≤ (range (A+1)).sup F := hb''.trans (Finset.sup_le (fun i hi => by
      have := mem_range.mp hi
      exact le_sup (f := F) (mem_range.mpr (by omega : 2*i < A+1))))
    have hK : k ≤ K b := hk'.trans ((le_sup (s := S) (f := fun q => L q b) hp).trans (le_max_right _ _))
    refine ⟨b,hb',hfa,k,hk,hK,f,?_,?_⟩
    · intro j hj
      obtain ⟨hi,hl⟩ := hf' j hj
      exact ⟨hi,lt_of_le_of_lt (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (show 0 ≤ u (f j) from abs_nonneg _))) hl⟩
    · apply recover S v w p hp hw hw' f k (1/R) _ (he b) (hR b hbound k hK) _ hs'
      intro j hj
      obtain ⟨hi,hl⟩ := hf' j hj
      change u (f j) ≤ _
      rw [le_div_iff₀ (by positivity : 0 < (R:ℝ)), mul_comm]
      exact le_trans (le_add_of_nonneg_left (hn _ hi b)) hl.le

/- Expand the second entry and the sum with one common denominator.
All remainders start nonnegative since the first reset is at least m.
Adding m at the far endpoint makes the final remainder strictly positive. -/

lemma affinePair (b : ℕ → ℕ) (m L U : ℕ) (hu : 1 ≤ U) (hm : m ≤ b 1) (hb : b 1 ≤ L)
    (t : ℕ) (hp : ∀ j < t, b (j+2) ≤ L ∨
    ∃ d r : ℕ, 0 < d ∧ d ≤ U ∧ r ≤ U ∧ d*b (j+2) = r*(b j + b (j+1))) :
    ∃ D A B E F : ℕ, 0 < D ∧ D ≤ (2*U)^t ∧ E ≤ L*(2*U)^t ∧ F ≤ L*(2*U)^t ∧
      D*b (t+1) = A*(b 0+m)+E ∧ D*(b t + b (t+1)) = B*(b 0+m)+F := by
  induction t with
  | zero =>
    refine ⟨1,0,1,b 1,b 1-m,?_⟩
    simp
    omega
  | succ t ih =>
    obtain ⟨D,A,B,E,F,hd,hd',he,hf,heq,hfq⟩ := ih (fun j hj => hp j (by omega))
    have compute : ∃ d C G : ℕ, 0 < d ∧ d ≤ U ∧ G ≤ U*(L*(2*U)^t) ∧
        d*D*b (t+2) = C*(b 0+m)+G := by
      rcases hp t (by omega) with hs|⟨d,r,hd1,hd2,hr,hmul⟩
      · refine ⟨1,0,D*b (t+2),by omega,hu,?_,by simp⟩
        calc
          _ ≤ (2*U)^t * L := Nat.mul_le_mul hd' hs
          _ = 1*(L*(2*U)^t) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hu
      · refine ⟨d,r*B,r*F,hd1,hd2,Nat.mul_le_mul hr hf,?_⟩
        calc
          _ = D*(d*b (t+2)) := by ring
          _ = r*(D*(b t+b (t+1))) := by rw [hmul]; ring
          _ = _ := by rw [hfq]; ring
    obtain ⟨d,C,G,hd1,hd2,hg,heq'⟩ := compute
    refine ⟨d*D,C,d*A+C,G,d*E+G,Nat.mul_pos hd1 hd,?_,?_,?_,heq',?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul (by omega) hd'
    · rw [pow_succ']
      linarith only [hg,Nat.zero_le (U*(L*(2*U)^t))]
    · rw [pow_succ']
      linarith only [Nat.mul_le_mul hd2 he,hg]
    · calc
        _ = d*(D*b (t+1)) + d*D*b (t+2) := by ring
        _ = _ := by rw [heq,heq']; ring

lemma affine (b : ℕ → ℕ) (m L U k h : ℕ) (hu : 1 ≤ U) (hm : 0 < m)
    (hm' : m ≤ b 1) (hb : b 1 ≤ L) (hk : 0 < k) (hk' : k ≤ h)
    (hp : ∀ j, j+2 ≤ k → b (j+2) ≤ L ∨
    ∃ d r : ℕ, 0 < d ∧ d ≤ U ∧ r ≤ U ∧ d*b (j+2) = r*(b j + b (j+1))) :
    ∃ D A E : ℕ, 0 < D ∧ D ≤ (2*U)^h ∧ 0 < E ∧ E ≤ 2*L*(2*U)^h ∧
      D*(b k+m) = A*(b 0+m)+E := by
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1,by omega⟩
  obtain ⟨D,A,B,E,F,hd,hD,hE,_,he,_⟩ :=
    affinePair b m L U hu hm' hb t (fun j hj => hp j (by omega))
  have hl := Nat.pow_le_pow_right (by omega : 0 < 2*U) (by omega : t ≤ h)
  refine ⟨D,A,E+D*m,hd,hD.trans hl,by have := Nat.mul_pos hd hm; omega,?_,?_⟩
  · linarith only [hE.trans (Nat.mul_le_mul_left L hl),
      Nat.mul_le_mul (hD.trans hl) (hm'.trans hb)]
  · rw [mul_add, he, add_assoc]

/- Quantitative separation by divisibility of products. -/

lemma expandProduct (V W : ℕ) (hv : 1 ≤ V) (P X Y : ℕ → ℕ) (k : ℕ)
    (hp : ∀ i < k, 0 < X i ∧ Y i ≤ V ∧ Y i * X i < P i ∧ P i ≤ V*X i ∧
      (P i - Y i*X i)*W ≤ X i) :
    ∃ E : ℕ, (0 < k → 0 < E) ∧
      (∏ i ∈ range k, P i) = (∏ i ∈ range k, Y i)*(∏ i ∈ range k, X i) + E ∧
      E*W ≤ k*V^k*(∏ i ∈ range k, X i) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨E,_,he,hew⟩ := ih (fun i hi => hp i (by omega))
    obtain ⟨hx,hy,hle,hp',hw⟩ := hp k (by omega)
    let A := ∏ i ∈ range k, X i
    have ha : 0 < A := Finset.prod_pos (fun i hi => (hp i (by have := mem_range.mp hi;omega)).1)
    let G := P k - Y k * X k
    have hg : 0 < G := Nat.sub_pos_of_lt hle
    have hpg : P k = Y k*X k+G := by unfold G; omega
    refine ⟨E*(Y k*X k) + (∏ i ∈ range k, P i)*G,?_,?_,?_⟩
    · intro _
      have hpos : 0 < ∏ i ∈ range k, P i := Finset.prod_pos
        (fun i hi => lt_of_le_of_lt (Nat.zero_le _) (hp i (by have := mem_range.mp hi;omega)).2.2.1)
      have := Nat.mul_pos hpos hg
      omega
    · simp only [prod_range_succ,he]
      rw [hpg]
      ring
    · have hpa : (∏ i ∈ range k, P i) ≤ V^k*A := by
        apply le_trans (Finset.prod_le_prod' (s := range k) (g := fun i => V*X i)
          (fun i hi => (hp i (by have := mem_range.mp hi;omega)).2.2.2.1))
        simp [prod_mul_distrib,A]
      change E*W ≤ k*V^k*A at hew
      change G*W ≤ X k at hw
      rw [prod_range_succ]
      change _ ≤ (k+1)*V^(k+1)*(A*X k)
      calc
        _ = E*W*(Y k*X k) + (∏ i ∈ range k, P i)*(G*W) := by ring
        _ ≤ k*V^k*A*(V*X k) + V^k*A*X k := Nat.add_le_add
          (Nat.mul_le_mul hew (Nat.mul_le_mul_right _ hy)) (Nat.mul_le_mul hpa hw)
        _ ≤ _ := by
          rw [pow_succ]
          linarith only [Nat.mul_le_mul_left (V^k*A*X k) hv]

lemma noProduct (V W T : ℕ) (hv : 1 ≤ V) (P X Y : ℕ → ℕ) (k : ℕ) (hk : 0 < k)
    (hp : ∀ i < k, 0 < X i ∧ Y i ≤ V ∧ Y i * X i < P i ∧ P i ≤ V*X i ∧
      (P i - Y i*X i)*W ≤ X i)
    (hdiv : (∏ i ∈ range k, X i) ∣ T*(∏ i ∈ range k, P i))
    (ht : 0 < T) (hw : T*(k*V^k) < W) : False := by
  obtain ⟨E,hE,he,hew⟩ := expandProduct V W hv P X Y k hp
  let A := ∏ i ∈ range k, X i
  have ha : 0 < A := Finset.prod_pos (fun i hi => (hp i (mem_range.mp hi)).1)
  rw [he,mul_add,Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)] at hdiv
  have hle := Nat.le_of_dvd (Nat.mul_pos ht (hE hk)) hdiv
  have hlt := Nat.mul_lt_mul_of_pos_right hw ha
  unfold A at hlt
  linarith only [hlt,Nat.mul_le_mul_left T hew,Nat.mul_le_mul_right W hle]

lemma smoothProd (m t k : ℕ) (hm : m ≠ 0) (X Y : ℕ → ℕ)
    (hx : ∀ i < k, X i ≠ 0) (hy : ∀ i < k, Y i ≠ 0)
    (hs : ∀ i < k, (X i).primeFactors ⊆ m.primeFactors)
    (hb : ∀ p ∈ m.primeFactors,
      (∑ i ∈ range k, (X i).factorization p) ≤ t + ∑ i ∈ range k, (Y i).factorization p) :
    (∏ i ∈ range k, X i) ∣ m^t * ∏ i ∈ range k, Y i := by
  have hX : ∀ i ∈ range k, X i ≠ 0 := fun i hi => hx i (mem_range.mp hi)
  have hY : ∀ i ∈ range k, Y i ≠ 0 := fun i hi => hy i (mem_range.mp hi)
  have hpx := Finset.prod_ne_zero_iff.mpr hX
  have hpy := Finset.prod_ne_zero_iff.mpr hY
  rw [← Nat.factorization_le_iff_dvd hpx (mul_ne_zero (pow_ne_zero _ hm) hpy),
    Nat.factorization_mul (pow_ne_zero _ hm) hpy, Nat.factorization_pow]
  intro p
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_prod_apply hX,
    Nat.factorization_prod_apply hY]
  by_cases hp : p ∈ m.primeFactors
  · obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    apply (hb p hp).trans
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (hpr.factorization_pos_of_dvd hm hd)) _
  · have hz : ∀ i ∈ range k, (X i).factorization p = 0 := by
      intro i hi
      by_contra h
      apply hp
      apply hs i (mem_range.mp hi)
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h
    rw [Finset.sum_eq_zero hz]
    omega

lemma normToNat (X Y : ℕ → ℕ) (L t k : ℕ) (e : ℝ) (hl : 0 < L)
    (ht : e*(L:ℝ) ≤ t) (p : ℕ)
    (hb : |∑ j ∈ range k, (((X j).factorization p:ℝ) - (Y j).factorization p)/L| ≤ e) :
    (∑ i ∈ range k, (X i).factorization p) ≤ t + ∑ i ∈ range k, (Y i).factorization p := by
  rw [← sum_div, sum_sub_distrib] at hb
  have hu := ((div_le_iff₀ (by positivity : 0 < (L:ℝ))).mp (abs_le.mp hb).2).trans ht
  exact_mod_cast sub_le_iff_le_add.mp hu

lemma clearStep (Z A C β : ℕ) (_hz : 2 ≤ Z) (x y : ℕ) (hx0 : 0 < x) (hx : x ≤ Z^(A+2)) (hy : 0 < y)
    (hp : ∃ q : ℕ, q ∣ x ∧ y ≤ q*Z ∧ q ∣ y)
    (hg : y ≤ Z^(A-12*C) ∨ Z^A ≤ Z^β*y) :
    y ≤ Z^(A-12*C) ∨ ∃ d r : ℕ, 0 < d ∧ d ≤ Z^(β+3) ∧ r ≤ Z^(β+3) ∧ d*y=r*x := by
  rcases hg with h|h
  · exact Or.inl h
  right
  obtain ⟨q,⟨d,rfl⟩,hqr,⟨r,rfl⟩⟩ := hp
  have hq : 0 < q := Nat.pos_of_mul_pos_right hy
  have hr : r ≤ Z := Nat.le_of_mul_le_mul_left hqr hq
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := by omega
    subst d
    simp at hx0
  refine ⟨d,r,hd,?_,hr.trans (Nat.le_self_pow (by omega) _),by ring⟩
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    _ ≤ Z^(A+2) := hx
    _ = Z^A*Z^2 := pow_add _ _ _
    _ ≤ Z^β*(q*Z)*Z^2 := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hqr))
    _ = q*Z^(β+3) := by rw [pow_add];ring

lemma clearBand (b : ℕ → ℕ) (m Z A C β k h : ℕ) (hz : 2 ≤ Z) (hm : 0 < m)
    (hc : 1 ≤ C) (ha : 16*C ≤ A) (hcost : (β+6)*(h+1) ≤ C)
    (hk : 0 < k) (hk' : k ≤ h)
    (h0 : Z^A ≤ b 0+m) (h1 : m ≤ b 1) (h1' : b 1 ≤ Z)
    (hp : ∀ j, j+2 ≤ k → 0 < b j + b (j+1) ∧ b j + b (j+1) ≤ Z^(A+2) ∧
      0 < b (j+2) ∧ (∃ q : ℕ, q ∣ b j + b (j+1) ∧ b (j+2) ≤ q*Z ∧ q ∣ b (j+2)))
    (hend : b k + m ≤ Z^(A+2))
    (hg : ∀ j, j+2 ≤ k → b (j+2) ≤ Z^(A-12*C) ∨ Z^A ≤ Z^β*b (j+2)) :
    ∃ D Y : ℕ, 0 < D ∧ Y ≤ Z^((β+6)*(h+1)) ∧ Y*(b 0+m) < D*(b k+m) ∧
      D*(b k+m) ≤ Z^((β+6)*(h+1))*(b 0+m) ∧
      (D*(b k+m) - Y*(b 0+m))*Z^(4*C) ≤ b 0+m := by
  have hz0 : 0 < Z := by omega
  have hb : 2*Z^(β+3) ≤ Z^(β+4) := by
    rw [pow_succ' Z (β+3)]
    exact Nat.mul_le_mul_right _ hz
  have hu : 1 ≤ Z^(β+3) := Nat.one_le_pow _ _ hz0
  obtain ⟨D,Y,E,hD,hD',hE,hE',he⟩ :=
    affine b m (Z^(A-12*C)) (Z^(β+3)) k h hu hm h1
      (h1'.trans (Nat.le_self_pow (by omega) _)) hk hk' (by
        intro j hj
        obtain ⟨hpos,hx,hy,hr⟩ := hp j hj
        exact clearStep Z A C β hz _ _ hpos hx hy hr (hg _ hj))
  have hbound : D ≤ Z^((β+4)*h) := by
    rw [pow_mul]
    exact hD'.trans (Nat.pow_le_pow_left hb _)
  have hmain : D*(b k+m) ≤ Z^((β+6)*(h+1))*(b 0+m) := by
    apply le_trans (Nat.mul_le_mul hbound hend)
    apply le_trans _ (Nat.mul_le_mul_left _ h0)
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right hz0
    nlinarith
  refine ⟨D,Y,hD,?_,by omega,hmain,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b 0+m by omega)
    omega
  · rw [he, Nat.add_sub_cancel_left]
    apply le_trans (Nat.mul_le_mul_right _ hE')
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ hz) (Nat.pow_le_pow_left hb _)))
    apply le_trans _ h0
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    apply Nat.pow_le_pow_right hz0
    have : (β+4)*h ≤ C := by nlinarith
    omega

lemma barrier (m Z l C β h k t : ℕ)
    (hz : 2 ≤ Z) (he : Z=2^l) (hm : 0 < m) (hc : 0 < C) (hmt : t*m ≤ l*C)
    (hk : 0 < k) (hk' : k ≤ Z) (hsize : (β+6)*(h+1)*k ≤ C)
    (X Y : ℕ → ℕ)
    (hx : ∀ i < k, 0 < X i) (hy : ∀ i < k, 0 < Y i)
    (hs : ∀ i < k, (X i).primeFactors ⊆ m.primeFactors)
    (hb : ∀ p ∈ m.primeFactors,
      (∑ i ∈ range k, (X i).factorization p) ≤ t + ∑ i ∈ range k, (Y i).factorization p)
    (ha : ∀ i < k, ∃ D Q : ℕ, 0 < D ∧ Q ≤ Z^((β+6)*(h+1)) ∧ Q*X i < D*Y i ∧
      D*Y i ≤ Z^((β+6)*(h+1))*X i ∧ (D*Y i - Q*X i)*Z^(4*C) ≤ X i) : False := by
  choose! D Q hd hq hlt hle hdiff using ha
  let V := Z^((β+6)*(h+1))
  have hz' : 0 < Z := by omega
  have hv : 1 ≤ V := Nat.one_le_pow _ _ hz'
  apply noProduct V (Z^(4*C)) (m^t) hv (fun i => D i * Y i) X Q k hk
    (fun i hi => ⟨hx i hi,hq i hi,hlt i hi,hle i hi,hdiff i hi⟩) _ (by positivity)
  · have h1 : m^t ≤ Z^C := by
      rw [he,← pow_mul]
      apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le t)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by rwa [mul_comm] at hmt)
    have h2 : V^k ≤ Z^C := by
      unfold V
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hz' hsize
    have h3 : k ≤ Z^C := hk'.trans (Nat.le_self_pow (by omega) _)
    apply lt_of_le_of_lt (Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h2))
    rw [← pow_add,← pow_add]
    exact pow_lt_pow_right₀ (by omega : 1 < Z) (by omega)
  · have hh := smoothProd m t k hm.ne' X Y (fun i hi => (hx i hi).ne')
      (fun i hi => (hy i hi).ne') hs hb
    rw [prod_mul_distrib,← mul_assoc, mul_comm (m^t),mul_assoc]
    exact dvd_mul_of_dvd_right hh _

/- Choose a gap in the intermediate heights. A path of length g can
contaminate at most g disjoint bands, so one common band works for most
paths. Choose all scales before fixing the required height threshold. -/

lemma scaleSet (H : ℕ → ℕ) (B M : ℕ) :
    ∃ J : Finset ℕ, J.card=M ∧ (∀ a ∈ J, B ≤ a) ∧
      ∀ a ∈ J, ∀ b ∈ J, a < b → H a ≤ b := by
  induction M with
  | zero => exact ⟨∅, by simp⟩
  | succ M ih =>
    obtain ⟨J,hj,hb,hh⟩ := ih
    let t := J.sup H + J.sup id + B + 1
    have hle (a : ℕ) (ha : a ∈ J) : a < t := by
      have : a ≤ J.sup id := le_sup (f := id) ha
      unfold t; omega
    have ht : t ∉ J := fun h => lt_irrefl _ (hle _ h)
    refine ⟨insert t J,by rw [card_insert_of_notMem ht,hj],?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|h
      · unfold t;omega
      · exact hb a h
    · intro a ha b ha' hab
      rcases mem_insert.mp ha with rfl|h <;> rcases mem_insert.mp ha' with rfl|h'
      · omega
      · have := hle b h'
        omega
      · have := le_sup (f := H) h
        unfold t;omega
      · exact hh a h b h' hab

lemma fewBad (J : Finset ℕ) (g : ℕ) (G : ℕ → Prop) [DecidablePred G]
    (P : ℕ → ℕ → Prop)
    (hw : ∀ h ∈ J, ¬ G h → h < g ∨ ∃ t < g, P h t)
    (he : ∀ a ∈ J, ∀ b ∈ J, a < b → ∀ t, P a t → ¬ P b t) :
    (∑ h ∈ J, if G h then (0:ℝ) else 1) ≤ ((2*g:ℕ):ℝ) := by
  classical
  let S := J.filter (fun h => ¬ G h)
  have hu : ∀ a ∈ S, ∃ r < 2*g, (r=a ∧ a<g) ∨ (g ≤ r ∧ P a (r-g)) := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    rcases hw a h1 h2 with h|⟨t,ht,hp⟩
    · exact ⟨a,by omega,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨g+t,by omega,Or.inr ⟨by omega,by simpa using hp⟩⟩
  choose! f hf hf' using hu
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb heq
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    rcases hf' a ha with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hf' b hb with ⟨h3,h4⟩|⟨h3,h4⟩
    · omega
    · omega
    · omega
    · rw [heq] at h2
      rcases lt_trichotomy a b with h|h|h
      · exact (he a ha' b hb' h _ h2 h4).elim
      · exact h
      · exact (he b hb' a ha' h _ h4 h2).elim
  have hc := card_le_card_of_injOn (s := S) (t := range (2*g)) f
    (fun i hi => mem_range.mpr (hf i hi)) inj
  rw [card_range] at hc
  have heq : (∑ h ∈ J, if G h then (0:ℝ) else 1) = S.card := by
    change _ = ((J.filter (fun h => ¬G h)).card : ℝ)
    have hz := Finset.sum_filter (s := J) (p := fun h => ¬G h) (f := fun _ => (1:ℝ))
    simpa [ite_not] using hz.symm
  rw [heq]
  exact_mod_cast hc

lemma findScale (I J : Finset ℕ) (g : ℕ → ℕ) (d : ℕ → ℕ → ℝ)
    (B c : ℕ) (hb : 0 < B) (hj : J.card=2*c*B+1)
    (hg : (∑ i ∈ I, g i) ≤ c*I.card)
    (hd : ∀ i ∈ I, ∑ h ∈ J, d i h ≤ ((2*g i:ℕ):ℝ)) :
    ∃ h ∈ J, ∑ i ∈ I, d i h ≤ I.card/(B:ℝ) := by
  by_contra! bad
  have hne : J.Nonempty := card_pos.mp (by omega)
  have hlt := sum_lt_sum_of_nonempty hne bad
  rw [sum_const,nsmul_eq_mul,hj,sum_comm] at hlt
  have hh := hlt.trans_le (sum_le_sum hd)
  push_cast at hh
  rw [← mul_sum] at hh
  have hg' : (∑ i ∈ I, (g i:ℝ)) ≤ c*I.card := by exact_mod_cast hg
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (B:ℝ))] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hg' (show 0 ≤ (B:ℝ) by positivity),
    show 0 ≤ (I.card:ℝ) by positivity]

lemma avoidBands (I J : Finset ℕ) (g H : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (A B c Z : ℕ) (hz : 0 < Z) (hb : 0 < B) (hj : J.card=2*c*B+1)
    (hh : ∀ a ∈ J, 0 < H a) (hle : ∀ a ∈ J, ∀ r ∈ J, a < r → H a ≤ r)
    (hg : (∑ i ∈ I, g i) ≤ c*I.card)
    (G : ℕ → ℕ → Prop) [∀ i, DecidablePred (G i)]
    (hG : ∀ i h, G i h ↔ g i ≤ h ∧ ∀ t, t+2 ≤ g i →
      b i (t+2) ≤ Z^(A-A/h) ∨ Z^A ≤ Z^(A/H h)*b i (t+2)) :
    ∃ h ∈ J, ∑ i ∈ I, (if G i h then (0:ℝ) else 1) ≤ I.card/(B:ℝ) := by
  apply findScale I J g (fun i h => if G i h then (0:ℝ) else 1) B c hb hj hg
  intro i _
  apply fewBad J (g i) (G i) (fun h t =>
    Z^(A-A/h) < b i (t+2) ∧ Z^(A/H h)*b i (t+2) < Z^A)
  · intro h _ hng
    rw [hG] at hng
    push Not at hng
    by_cases hlt : h < g i
    · exact Or.inl hlt
    obtain ⟨t,ht,h1,h2⟩ := hng (by omega)
    exact Or.inr ⟨t,by omega,h1,h2⟩
  · intro a ha r hr har t hba hbr
    have hdiv : A/r ≤ A/H a := Nat.div_le_div_left (hle a ha r hr har) (hh a ha)
    have hu : Z^A ≤ Z^(A/H a) * b i (t+2) := by
      apply le_trans _ (Nat.mul_le_mul_left _ hbr.1.le)
      rw [← pow_add]
      apply Nat.pow_le_pow_right hz
      omega
    exact not_lt_of_ge hu hba.2

lemma convertScale (m A l h K H : ℕ) (hm : 1 ≤ m) (_hl : 0 < l) (hh : 2 ≤ h)
    (hd : ∃ d : ℕ, 0 < d ∧ A=16*m*H*d) (hH : H=h*100*(h+1)*(K+1)) :
    ∃ C t : ℕ, 0 < C ∧ 16*C ≤ A ∧ 12*C ≤ A/h ∧
      (A/H+6)*(h+1)*(K+1) ≤ C ∧ t*m ≤ l*C ∧
      (1 / (32*(m:ℝ)*h))*(↑(2*A*l):ℝ) ≤ t := by
  obtain ⟨d,hp,ha⟩ := hd
  let D := 100*(h+1)*(K+1)*d
  let C := m*D
  have hd' : 0 < D := by unfold D; positivity
  have hc : 0 < C := Nat.mul_pos hm hd'
  have he : A = h*(16*C) := by rw [ha,hH]; unfold C D;ring
  have hq : A/h = 16*C := by rw [he]; exact Nat.mul_div_cancel_left _ (by omega)
  have hH' : 0 < H := by rw [hH]; positivity
  have hq' : A/H = 16*m*d := by
    rw [show A=H*(16*m*d) by rw [ha];ring]
    exact Nat.mul_div_cancel_left _ hH'
  refine ⟨C,l*D,hc,by rw [he];nlinarith,by omega,?_,?_,?_⟩
  · rw [hq']
    have ht : 16*m*d+6 ≤ 100*m*d := by have := Nat.mul_pos hm hp;nlinarith
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))
    exact le_of_eq (by unfold C D;ring)
  · exact le_of_eq (by unfold C;ring)
  · push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 32*(m:ℝ)*h)]
    exact le_of_eq (by rw [he];unfold C;push_cast;ring)

lemma factorBound (Z l A m p x : ℕ) (hp : p ∈ m.primeFactors) (he : Z = 2^l) (ha : 2 ≤ A)
    (hx : x ≤ Z^(A+2)) : x.factorization p ≤ 2*A*l := by
  apply Nat.factorization_le_of_le_pow
  apply hx.trans
  rw [he,← pow_mul]
  apply (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
  nlinarith

lemma normalized (Z A l m R : ℕ) (ha : 2 ≤ A) (hl : 0 < l) (he : Z=2^l)
    (X : ℕ → ℕ) (hx : ∀ i ≤ R, X i ≤ Z^(A+2))
    (p : ℕ) (hp : p ∈ m.primeFactors) :
    (∀ i < R, |((X i).factorization p - ((X (i+1)).factorization p:ℝ))/(↑(2*A*l):ℝ)| ≤ 1) ∧
    |∑ i ∈ range R, ((X i).factorization p - ((X (i+1)).factorization p:ℝ))/(↑(2*A*l):ℝ)| ≤ 1 := by
  let f := fun i => ((X i).factorization p:ℝ)
  have hb (i : ℕ) (hi : i ≤ R) : f i ≤ (↑(2*A*l):ℝ) := by
    unfold f
    exact_mod_cast factorBound Z l A m p _ hp he ha (hx _ hi)
  have hn (i : ℕ) : 0 ≤ f i := by unfold f;positivity
  have hk (i j : ℕ) (hi : i ≤ R) (hj : j ≤ R) :
      |(f i - f j)/(↑(2*A*l):ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ)< ↑(2*A*l)),div_le_iff₀ (by positivity : (0:ℝ)< ↑(2*A*l)),
      one_mul,abs_le]
    constructor <;> linarith [hb i hi,hb j hj, hn i,hn j]
  refine ⟨fun i hi => hk i (i+1) hi.le hi,?_⟩
  change |∑ i ∈ range R, (f i - f (i+1))/(↑(2*A*l):ℝ)| ≤ 1
  rw [← sum_div, sum_range_sub' f]
  exact hk 0 R (by omega) le_rfl

lemma blockedChain (m c : ℕ) (hm : 0 < m) :
    ∃ A R₀ : ℕ, 2 ≤ A ∧ 2 ≤ R₀ ∧
    ∀ (Z l R : ℕ), 0 < l → Z=2^l → R₀ ≤ Z → R₀ ≤ R →
    ∀ (X g : ℕ → ℕ) (b : ℕ → ℕ → ℕ),
    (∀ i ≤ R, Z^A ≤ X i ∧ X i ≤ Z^(A+2) ∧ (X i).primeFactors ⊆ m.primeFactors) →
    (∑ i ∈ range R, g i) ≤ c*R →
    (∀ i < R, 0 < g i ∧ X i = b i 0+m ∧ X (i+1) = b i (g i)+m ∧
      m ≤ b i 1 ∧ b i 1 ≤ Z ∧ ∀ j, j+2 ≤ g i →
      0 < b i j + b i (j+1) ∧ b i j + b i (j+1) ≤ Z^(A+2) ∧
      0 < b i (j+2) ∧ (∃ q : ℕ, q ∣ b i j + b i (j+1) ∧ b i (j+2) ≤ q*Z ∧ q ∣ b i (j+2))) →
    False := by
  classical
  let e := fun h : ℕ => 1/(32*(m:ℝ)*(max h 1))
  have he (h : ℕ) : 0 < e h := by
    have hp : 0 < max h 1 := by omega
    unfold e
    positivity
  obtain ⟨K,hK⟩ := balance m.primeFactors e he
  let H := fun h => h*100*(h+1)*(K h+1)
  choose J hc hJ hsep using fun B => scaleSet H B (2*c*B+1)
  let F := fun B => (J B).sup id
  obtain ⟨B₀,hB,hgo⟩ := hK F
  let T := (range (B₀+1)).sup F
  let M := ((range (T+1)).sup H).factorial
  let A := 16*m*M
  let R₀ := 2+B₀+(range (T+1)).sup K
  have hm' : 0 < M := Nat.factorial_pos _
  have ha : 2 ≤ A := by
    have hle := Nat.mul_le_mul_left 16 (Nat.mul_pos hm hm')
    unfold A
    nlinarith
  have hr : 2 ≤ R₀ := by unfold R₀;omega
  refine ⟨A,R₀,ha,hr,?_⟩
  intro Z l R hl hz hz' hr' X g b hx hsum hrow
  have hz2 : 2 ≤ Z := hr.trans hz'
  have hp : B₀ ≤ R := by unfold R₀ at hr';omega
  let L := 2*A*l
  let v := fun i p => (((X i).factorization p:ℝ) - (X (i+1)).factorization p)/L
  let G := fun i h => g i ≤ h ∧ ∀ j, j+2 ≤ g i →
    b i (j+2) ≤ Z^(A-A/h) ∨ Z^A ≤ Z^(A/H h)*b i (j+2)
  let d := fun i h => if G i h then (0:ℝ) else 1
  have hn := fun p ph => normalized Z A l m R ha hl hz X (fun i hi => (hx i hi).2.1) p ph
  have hne : (range R).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨h,hh,ht,k,hk,hk',f,hf,hbal⟩ := hgo (range R) hne v d
    (fun i hi p ph => (hn p ph).1 i (mem_range.mp hi)) (by
      intro p ph
      apply ((hn p ph).2).trans
      rw [card_range,le_div_iff₀ (by positivity : (0:ℝ)<B₀),one_mul]
      exact_mod_cast hp) (by
      intro i _ h
      unfold d;split <;> norm_num) (by
      intro B hb _
      obtain ⟨h,hj,hd⟩ := avoidBands (range R) (J B) g H b A B c Z (by omega)
        (by omega) (hc B) (fun a hu => by have : 0 < a := lt_of_lt_of_le (by omega : 0 < B) (hJ B a hu);unfold H;positivity)
        (hsep B) (by simpa using hsum) G (fun _ _ => Iff.rfl)
      exact ⟨h,hJ B h hj,le_sup (f := id) hj,hd⟩)
  change h ≤ T at ht
  have hH : 0 < H h := by unfold H;positivity
  have had : ∃ d' : ℕ, 0 < d' ∧ A=16*m*H h*d' := by
    obtain ⟨s,hs⟩ := Nat.dvd_factorial hH (le_sup (s := range (T+1)) (f := H)
      (mem_range.mpr (by omega : h<T+1)))
    change M=H h*s at hs
    refine ⟨s,Nat.pos_of_mul_pos_left (by rw [← hs];exact hm'),?_⟩
    unfold A
    rw [hs,mul_assoc]
    ring
  obtain ⟨C,t,hc0,hca,hcq,hcost,hmt,het⟩ := convertScale m A l h (K h) (H h)
    hm hl hh had rfl
  have hkc := (Nat.mul_le_mul_left ((A/H h+6)*(h+1)) (Nat.le_succ _)).trans hcost
  have hkz : K h ≤ Z := (le_sup (s := range (T+1)) (f := K)
    (mem_range.mpr (by omega : h < T+1))).trans (by unfold R₀ at hz';omega)
  let U := fun i => X (f i)
  let V := fun i => X (f i+1)
  have hfi (i : ℕ) (hi : i < k) : f i < R := mem_range.mp (hf i hi).1
  have hxpos (i : ℕ) (hi : i ≤ R) : 0 < X i :=
    lt_of_lt_of_le (by positivity) (hx i hi).1
  apply barrier m Z l C (A/H h) h k t hz2 hz hm hc0 hmt hk (hk'.trans hkz)
    ((Nat.mul_le_mul_left _ hk').trans hkc) U V
    (fun i hi => hxpos _ (hfi i hi).le) (fun i hi => hxpos _ (hfi i hi))
    (fun i hi => (hx _ (hfi i hi).le).2.2)
  · intro p ph
    apply normToNat U V L t k (e h) (by unfold L;positivity) _ p (hbal p ph)
    unfold e L
    rw [max_eq_left (by omega : 1 ≤ h)]
    exact het
  · intro i hi
    have hgood : G (f i) h := by
      by_contra hbad
      have := (hf i hi).2
      simp [d,hbad] at this
    obtain ⟨ig,he₁,he₂,hb,hb',hw⟩ := hrow _ (hfi i hi)
    have hx0 := (hx _ (hfi i hi).le).1
    have hx1 := (hx _ (hfi i hi)).2.1
    unfold U V
    rw [he₁,he₂]
    rw [he₁] at hx0
    rw [he₂] at hx1
    apply clearBand (b (f i)) m Z A C (A/H h) (g (f i)) h hz2 hm hc0 hca ((Nat.le_mul_of_pos_right _ hk).trans ((Nat.mul_le_mul_left _ hk').trans hkc))
      ig hgood.1 hx0 hb hb' hw hx1
    intro j hj
    exact (hgood.2 j hj).imp_left (fun hw => hw.trans (Nat.pow_le_pow_right
      (by omega : 0 < Z) (by omega)))

/- Apply the short-return accounting to every R-th marked position.
A short return without a large loss of height would contain a forbidden
chain of R transitions, with bounded average index gap. -/

lemma rankedReturns (H : ℕ → ℕ) (N h R : ℕ) (hr : 0 < R)
    (up : ∀ i < N, H (i+1) ≤ H i + 1) (S : Finset ℕ) (hs : ∀ i ∈ S, i<N)
    (down : ∀ i ∈ S, ∀ j ∈ S, i < j → j ≤ i+h →
      ∀ f : ℕ → ℕ, (∀ t ≤ R, f t ∈ S ∧ i ≤ f t ∧ f t ≤ j) →
      (∀ t < R, f t < f (t+1)) → H j + h ≤ H i) :
    h*S.card ≤ R*(H 0+2*N+h) := by
  classical
  let e := S.orderEmbOfFin rfl
  let f := fun k => if hk : k < S.card then e ⟨k,hk⟩ else 0
  have mem (k : ℕ) (hk : k < S.card) : f k ∈ S := by
    unfold f
    rw [dif_pos hk]
    exact orderEmbOfFin_mem S _ _
  have mono (a b : ℕ) (hab : a < b) (hb : b < S.card) : f a < f b := by
    unfold f
    rw [dif_pos hb,dif_pos (hab.trans hb)]
    exact e.strictMono (Fin.mk_lt_mk.mpr hab)
  have weak (a b : ℕ) (hab : a ≤ b) (hb : b < S.card) : f a ≤ f b := by
    rcases hab.eq_or_lt with rfl|ha
    · exact le_rfl
    exact (mono a b ha hb).le
  let T := fun r => ((range S.card).filter fun k => k%R=r).image f
  have ts (r : ℕ) : T r ⊆ S := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem k (mem_range.mp (mem_filter.mp hk).1)
  have cov : S ⊆ (range R).biUnion T := by
    intro i hi
    obtain ⟨u,rfl⟩ := (show i ∈ Set.range e by rw [show e = _ from rfl, range_orderEmbOfFin]; exact hi)
    exact mem_biUnion.mpr ⟨u.val%R,mem_range.mpr (Nat.mod_lt _ hr),mem_image.mpr
      ⟨u.val,mem_filter.mpr ⟨mem_range.mpr u.2,rfl⟩,by simp [f,u.2]⟩⟩
  have bound (r : ℕ) : h*(T r).card ≤ H 0+2*N+h := by
    apply shortReturns H N h up (T r) (fun i hi => hs i (ts r hi))
    intro i hi j hj hij hd
    have hsi := ts r hi
    have hsj := ts r hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    rw [mem_range] at ha hb
    have hab : a < b := lt_of_not_ge (fun h => (not_le_of_gt hij) (weak _ _ h ha))
    have hgap : a+R ≤ b := by
      have h1 := Nat.mod_add_div a R
      have h2 := Nat.mod_add_div b R
      have hlt : a/R < b/R := by
        by_contra! h
        have := Nat.mul_le_mul_left R h
        omega
      have h3 := Nat.mul_le_mul_left R (show a/R+1 ≤ b/R from hlt)
      rw [mul_add,mul_one] at h3
      omega
    refine down _ hsi _ hsj hij hd (fun t => f (a+t)) ?_ ?_
    · intro t ht
      exact ⟨mem _ (by omega),weak _ _ (by omega) (by omega),weak _ _ (by omega) hb⟩
    · intro t ht
      exact mono _ _ (by omega) (by omega)
  calc
    _ ≤ h*(∑ r ∈ range R, (T r).card) :=
      Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)
    _ = ∑ r ∈ range R, h*(T r).card := mul_sum _ _ _
    _ ≤ ∑ _r ∈ range R, (H 0+2*N+h) := sum_le_sum (fun r _ => bound r)
    _ = _ := by simp

lemma logSegment (N : ℕ) (H : ℕ → ℕ) (up : ∀ i < N, H (i+1) ≤ H i + 1)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : H j + i ≤ H i + j := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j h ih =>
    have := up j (by omega)
    specialize ih (by omega)
    omega

lemma segmentUnit (N A R₀ h s K : ℕ) (hs : 0 < s) (hk : K=2^s)
    (ha : 2 ≤ A) (M : ℕ → ℕ) (hm : ∀ i, 0 < M i)
    (up : ∀ i < N, Nat.log K (M (i+1)) ≤ Nat.log K (M i)+1)
    (i j : ℕ) (hj : j < N) (hd : j ≤ i+h)
    (hh : 2*h+A*(A+3*h+1+R₀) ≤ Nat.log K (M i))
    (hl : Nat.log K (M i) < Nat.log K (M j)+h) :
    ∃ l Z : ℕ, 0 < l ∧ Z=2^l ∧ K ≤ Z ∧ R₀ ≤ Z ∧
      ∀ r : ℕ, i ≤ r → r ≤ j → Z^A ≤ M r ∧ M r ≤ Z^(A+1) := by
  let H := fun r => Nat.log K (M r)
  have hk' : 1 < K := hk ▸ one_lt_pow₀ (by decide : (1:ℕ)<2) hs.ne'
  let u := (H i-2*h)/A
  have hu : A+3*h+1+R₀ ≤ u := by
    unfold u H
    rw [Nat.le_div_iff_mul_le (by omega : 0 < A),mul_comm]
    omega
  have hu0 : 0 < u := by omega
  have hi : u*A+2*h ≤ H i := by
    have hle := Nat.div_mul_le_self (H i-2*h) A
    change u*A ≤ _ at hle
    change _ ≤ H i at hh
    omega
  have hj' : H i+h+1 ≤ u*(A+1) := by
    have hu' : H i-2*h < (u+1)*A := by
      rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < A)]
      exact Nat.lt_succ_self _
    rw [add_mul,one_mul] at hu'
    rw [mul_add,mul_one]
    omega
  refine ⟨s*u,K^u,Nat.mul_pos hs hu0,by rw [hk,pow_mul],
    Nat.le_self_pow (by omega) _,(show R₀ ≤ u by omega).trans (Nat.lt_pow_self hk').le,?_⟩
  intro r hr hr'
  have h1 := logSegment N H up i r hr (by omega)
  have h2 := logSegment N H up r j hr' (by omega)
  change H i < H j+h at hl
  constructor
  · rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega : 0<K) (by omega : u*A ≤ H r))
      (Nat.pow_log_le_self K (hm r).ne')
  · rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self hk' (M r)).le.trans
      (Nat.pow_le_pow_right (by omega : 0<K) (by omega : H r+1 ≤ u*(A+1)))

lemma spanSum (f : ℕ → ℕ) (R : ℕ) (hm : ∀ i < R, f i < f (i+1)) :
    (∑ i ∈ range R, (f (i+1)-f i)) + f 0 = f R := by
  induction R with
  | zero => simp
  | succ r ih =>
    specialize ih (fun i hi => hm i (by omega))
    have := hm r (by omega)
    rw [sum_range_succ]
    omega

lemma manyLarge (m c : ℕ) (hm : 1 < m) :
    ∃ C R : ℕ, 1 ≤ R ∧ ∀ N K s : ℕ, 0 < s → K=2^s → 2*(N+64)^6 ≤ K →
    ∀ S : Finset ℕ, (∀ i ∈ S, i < N ∧ K^C < a (i+2) ∧ m < a (i+3) ∧
      a (i+3) ≤ K ∧ (a (i+2)+m).primeFactors ⊆ m.primeFactors) →
    c*S.card ≤ 3 + 2*N + c*R := by
  obtain ⟨A,R,hA,hR,hchain⟩ := blockedChain m c (by omega)
  let h := c*R
  let C := 2*h+A*(A+3*h+1+R)
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C,R,by omega,?_⟩
  intro N K s hs' hK hb S hs
  have hk : 1 < K := by rw [hK];exact one_lt_pow₀ (by decide) hs'.ne'
  let M := fun i => max (a (i+2)) (a (i+3))
  let H := fun i => Nat.log K (M i)
  have hup (i : ℕ) (hi : i < N) : H (i+1) ≤ H i + 1 :=
    growthStep K i hk ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 6)).trans hb)
  have h0 : H 0 ≤ 3 := by
    change Nat.log K (max (a 2) (a 3)) ≤ 3
    have h3 : a 3 = 3 := by
      have hl := (pos 3)
      have h1 := ne_of_lt fresh 1 3 (by decide) (by decide)
      have h2 := ne_of_lt fresh 2 3 (by decide) (by decide)
      rw [a_one] at h1
      rw [a_two] at h2
      have hle : a 3 ≤ 3 := by
        rw [a_add_three 0, next]
        apply Nat.sInf_le
        exact ⟨by decide, by decide, by decide, by decide, 5, by decide, by decide, by decide⟩
      omega
    rw [a_two,h3]
    exact Nat.log_le_self K 3
  have heq (i : ℕ) (hi : i ∈ S) : M i = a (i+2) := by
    obtain ⟨_,hy,_,hz,_⟩ := hs i hi
    have ht : K ≤ K^C := Nat.le_self_pow hc.ne' _
    exact max_eq_left (hz.trans (ht.trans hy.le))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<R)
  rw [← mul_assoc,mul_comm R c]
  refine (rankedReturns H N h R (by omega) hup S (fun i hi => (hs i hi).1) ?_).trans
    (Nat.mul_le_mul_left R (by unfold h;omega))
  intro i hi j hj hij hd f hf hf'
  by_contra! hdrop
  have hmi : C ≤ Nat.log K (M i) := by
    rw [heq i hi]
    exact (Nat.le_log_iff_pow_le hk (pos _).ne').mpr (hs i hi).2.1.le
  obtain ⟨l,Z,hl,hz,hkz,hrz,hsz⟩ :=
    segmentUnit N A R h s K hs' hK hA M (fun i => (pos _).trans_le (le_max_left _ _))
      hup i j (hs j hj).1 hd hmi hdrop
  let b := fun t u => a (f t+u+2)
  let g := fun t => f (t+1) - f t
  let X := fun t => a (f t+2)+m
  have hh (t : ℕ) (ht : t ≤ R) :
      Z^A ≤ a (f t+2) ∧ a (f t+2) ≤ Z^(A+1) := by
    obtain ⟨hts,ht1,ht2⟩ := hf t ht
    have htmp := hsz _ ht1 ht2
    rwa [heq _ hts] at htmp
  have hdouble : Z^(A+1)+Z^(A+1) ≤ Z^(A+2) := by
    rw [pow_succ' Z (A+1), ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hx (t : ℕ) (ht : t ≤ R) :
      Z^A ≤ X t ∧ X t ≤ Z^(A+2) ∧ (X t).primeFactors ⊆ m.primeFactors := by
    obtain ⟨_,_,hm',hkm,hsu⟩ := hs _ (hf t ht).1
    have hml : m ≤ Z^(A+1) := (hm'.le.trans (hkm.trans hkz)).trans
      (Nat.le_self_pow (by omega) _)
    exact ⟨(hh t ht).1.trans (Nat.le_add_right _ _),
      (Nat.add_le_add (hh t ht).2 hml).trans hdouble,hsu⟩
  apply hchain Z l R hl hz hrz le_rfl X g b hx
  · have he := spanSum f R hf'
    have := (hf 0 (by omega)).2.1
    have := (hf R le_rfl).2.2
    unfold h at hd
    unfold g
    omega
  intro t ht
  obtain ⟨_,_,hm',hkm,_⟩ := hs _ (hf t ht.le).1
  have hft := hf' t ht
  have ht1 := (hf t ht.le).2.1
  have ht2 := (hf (t+1) ht).2.2
  have hg : f t+g t = f (t+1) := by unfold g;omega
  refine ⟨Nat.sub_pos_of_lt hft,rfl,by unfold X b;rw [hg],hm'.le,hkm.trans hkz,?_⟩
  intro u hu
  have hsu := hsz (f t+u) (by omega) (by omega)
  have hbound : b t u + b t (u+1) ≤ Z^(A+2) :=
    (Nat.add_le_add ((le_max_left _ _).trans hsu.2) ((le_max_right _ _).trans hsu.2)).trans hdouble
  refine ⟨add_pos (pos _) (pos _),hbound,pos _,?_⟩
  obtain ⟨p,hp,hps,hpx,hpd⟩ := driver (f t+u+1)
  refine ⟨p,hps,?_,hpd⟩
  apply (cofactor _ p hp hps hpx).trans
  apply Nat.mul_le_mul_left
  have hjN := (hs j hj).1
  exact (Nat.pow_le_pow_left (by omega : f t+u+1+64 ≤ N+64) 6).trans (by omega)

lemma enough : (∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
  ∃ c : ℕ, 0 < c ∧ ∀ U : ℕ, ∃ L ≥ U, ∃ S : Finset ℕ, 2^L ≤ c*S.card ∧
    ∀ i ∈ S, U ≤ i ∧ i < 2^L ∧ (∀ p ∈ P, ¬p ∣ a (i+1)) ∧
      ∃ p ∈ P, p ∣ a (i+1) + a (i+2)) → OMA.R_oeis_a360209_R1.H1 := by
  intro density m hm1
  by_contra! miss
  have hm : 1 < m := by
    have := miss 1 (by decide)
    rw [a_one] at this
    omega
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  obtain ⟨c,hc,hd⟩ := density m.primeFactors hne (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  obtain ⟨C,W,hW,hC⟩ := manyLarge m (4*c) hm
  obtain ⟨U,hU⟩ := budget (c*W) m m.primeFactors.card C
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (inject_shift 3 (by decide)).nat_tendsto_atTop (m+1))
  obtain ⟨L,hl,S,hsize,hs⟩ := hd (U+V+m+64)
  let K := 2^(16*L)
  have hk : 1 < K := one_lt_pow₀ (by decide) (by omega)
  let T := S.filter (fun i => a (i+2) ≤ K^C)
  let R := S.filter (fun i => ¬a (i+2) ≤ K^C)
  have he : T.card + R.card = S.card := card_filter_add_card_filter_not (fun i => a (i+2) ≤ K^C)
  have hsmall : T.card ≤ m + m.primeFactors.card*(16*L*(C+1)+2)^(m.primeFactors.card-1) := by
    have hml : m ≤ 2^(16*L*(C+1)+1) := by
      exact le_trans (by nlinarith) Nat.lt_two_pow_self.le
    apply sparse m (16*L*(C+1)+1) hm hml miss
    intro i hi
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    refine ⟨?_, (hs i hi).2.2⟩
    rw [pow_succ, pow_mul]
    have ht : a (i+2) ≤ K^(C+1) := hy.trans (Nat.pow_le_pow_right (by omega : 0 < K) (Nat.le_succ C))
    have ht' : 0 < K^(C+1) := by positivity
    change a (i+2) < K^(C+1)*2
    omega
  have hlarge : 4*c*R.card ≤ 3 + 2*2^L + 4*c*W := by
    apply hC _ K (16*L) (by omega) rfl (scale 2 L (by omega) (by omega))
    intro i hi
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    obtain ⟨hlo,hhi,hx,p,hp,hps⟩ := hs i hi
    have hz : m < a (i+3) := hV i (by omega)
    refine ⟨hhi,lt_of_not_ge hy,hz,?_,(blocked m i p hm miss hx hp hps hz.le).trans
      (erase_subset _ _)⟩
    have pp := Nat.prime_of_mem_primeFactors hp
    apply (cofactor i p pp hps (hx _ hp)).trans
    apply le_trans _ (scale m L (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.pow_le_pow_left (by omega) _)
  have hmore := Nat.mul_le_mul_right T.card (Nat.mul_le_mul_left (4*c) hW)
  linarith only [hmore, hU L (by omega), Nat.mul_le_mul_left (4*(c*W)) hsmall, hlarge,
    congrArg (fun t => 4*c*t) he, hsize, Nat.zero_le (2^L)]

/- Use Cauchy-Schwarz on all but one of the nonzero directions.
The collision deficit forces linear mass in that direction. -/

lemma collision (p N d : ℕ) (hp : 2 ≤ p) (u : ℕ → ℕ)
    (hu : ∀ r ∈ range (p-1), u r ≤ N)
    (hg : N^2 + d*((p-2)*∑ r ∈ range (p-1), (u r)^2) ≤
      d*(∑ r ∈ range (p-1), u r)^2) :
    N ≤ 2*d*p*u 0 := by
  by_cases hn : N=0
  · omega
  let J := (range (p-1)).erase 0
  have h0 : 0 ∈ range (p-1) := mem_range.mpr (by omega)
  have hj : J.card=p-2 := by
    unfold J
    rw [card_erase_of_mem h0,card_range]
    omega
  have hc : (∑ r ∈ J, u r)^2 ≤ (p-2)*∑ r ∈ J, (u r)^2 := by
    rw [← hj]
    exact sq_sum_le_card_mul_sum_sq
  have hm : u 0 + ∑ r ∈ J, u r ≤ p*N := by
    rw [show J=(range (p-1)).erase 0 from rfl,add_sum_erase _ _ h0]
    apply le_trans (sum_le_sum hu)
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : ∑ r ∈ J, (u r)^2 ≤ ∑ r ∈ range (p-1), (u r)^2 :=
    sum_le_sum_of_subset (erase_subset _ _)
  rw [← add_sum_erase _ u h0] at hg
  change _ ≤ d*(u 0 + ∑ r ∈ J, u r)^2 at hg
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
  have hk := hc.trans (Nat.mul_le_mul_left _ he)
  linarith only [hg, Nat.mul_le_mul_left d hk,
    Nat.mul_le_mul_left (2*d*u 0) hm,Nat.zero_le (d*(u 0)^2)]

/-- Positive lower density of terms avoiding a finite set of primes.
    This condition involves single terms only. -/
def H1 : Prop := ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
  ∃ c : ℕ, 0 < c ∧ ∀ U : ℕ, ∃ V : ℕ, ∀ L ≥ V,
    2^L ≤ c*((range (2^L)).filter fun i => U ≤ i ∧
      ∀ p ∈ P, ¬p ∣ a (i+1)).card

/-- A relative second-moment bound for adjacent residues.
    S contains all starts beyond a cutoff whose older term avoids P.
    For one prime p in P, count each nonzero direction in the plane mod p,
    meaning y = -(r+1)x, r from 0 to p-2. The sum of squares counts ordered
    pairs of starts in the same direction. No direction is singled out.
    The margin is relative to S, with no lower bound on its size. -/
def H2 : Prop := ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
  ∃ d : ℕ, 0 < d ∧ ∀ U V : ℕ, ∃ L ≥ V, ∃ p ∈ P,
    let S := (range (2^L)).filter fun i => U ≤ i ∧ ∀ q ∈ P, ¬q ∣ a (i+1)
    let u := fun r : ℕ => (S.filter fun i => p ∣ (r+1)*a (i+1) + a (i+2)).card
    S.card^2 + d*((p-2)*∑ r ∈ range (p-1), (u r)^2) ≤
      d*(∑ r ∈ range (p-1), u r)^2

theorem main : H1 → H2 → OMA.R_oeis_a360209_R1.H1 := by
  intro free disperse
  apply enough
  intro P hne hpr
  obtain ⟨c,hc,hc'⟩ := free P hne hpr
  obtain ⟨d,hd,hd'⟩ := disperse P hne hpr
  refine ⟨c*(2*d*(P.sup id+1)),by positivity,?_⟩
  intro U
  obtain ⟨V,hV⟩ := hc' U
  obtain ⟨L,hL,p,hp,hg⟩ := hd' U (U+V)
  let S := (range (2^L)).filter fun i => U ≤ i ∧ ∀ q ∈ P, ¬q ∣ a (i+1)
  let u := fun r : ℕ => (S.filter fun i => p ∣ (r+1)*a (i+1) + a (i+2)).card
  have hu := collision p S.card d (hpr p hp).two_le u
    (fun _ _ => card_filter_le _ _) hg
  refine ⟨L,by omega,S.filter (fun i => p ∣ (0+1)*a (i+1)+a (i+2)),?_,?_⟩
  · have hle : p ≤ P.sup id := le_sup (f := id) hp
    rw [mul_assoc c]
    apply (hV L (by omega)).trans
    exact Nat.mul_le_mul_left c (hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  · intro i hi
    obtain ⟨hs,ha⟩ := mem_filter.mp hi
    obtain ⟨hi,hlo,hx⟩ := mem_filter.mp hs
    exact ⟨hlo,mem_range.mp hi,hx,p,hp,by simpa using ha⟩

end OMA.R_oeis_a360209_R1_H1_R3
