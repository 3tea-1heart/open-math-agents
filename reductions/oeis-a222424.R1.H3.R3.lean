import OMAReductions.R_oeis_a222424_R1

-- Reduction oeis-a222424.R1.H3.R3 of step oeis-a222424.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a222424_R1_H3_R3

/-!
## A quadratic sieve bound for the exponents in the offset-nine case

Through k = 1500 the only possible exponents are 5, 11 and 141. This is a
one-way exclusion. The kernel checks gcd obstructions followed by two
necessary Fermat congruences, using k squarings per remaining endpoint.

For the tail, consider the exponents N ≤ k < 2N. On an admissible residue
class sum the weights w(d) over odd divisors d ≤ 2^(N−1) of the product
(2^k−9)(2^k+5). A prime pair gives exactly 1, since each prime exceeds the
cutoff. The sum of squares over the block bounds the number of prime pairs.

Expanding the square gives joint counts for each d,e. Their indicators have
period T = 12 φ(d) φ(e). The complete-period density gives the first term,
and only the last N mod T entries contribute to the centered error. The
identity works for arbitrary real weights. The two estimates below use
quadratic logarithmic Möbius weights. They involve finite congruence counts
and no primality predicate. Both estimates remain open. Only the upper side
of the signed error is needed.
-/

open Filter Finset

lemma pow_iter (m k : ℕ) :
    ((fun x : ℕ => x^2 % m)^[k] 2) ≡ 2^(2^k) [MOD m] := by
  induction k with
  | zero => simp only [pow_zero, Function.iterate_zero_apply, pow_one]; exact Nat.ModEq.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow _)

/-- Fermat at the two endpoints, rewritten to use the same exponent 2^k. -/
lemma tests_of_pair {k : ℕ} (hk : 5 ≤ k)
    (hp : (2^k - 9).Prime) (hq : (2^k + 5).Prime) :
    (fun x : ℕ => x^2 % (2^k - 9))^[k] 2 % (2^k - 9) = 1024 % (2^k - 9) ∧
    ((fun x : ℕ => x^2 % (2^k + 5))^[k] 2 * 16) % (2^k + 5) = 1 := by
  have hl : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have cp : Nat.Coprime 2 (2^k - 9) :=
    Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide) h; omega))
  have cq : Nat.Coprime 2 (2^k + 5) :=
    Nat.coprime_comm.mpr (hq.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide) h; omega))
  constructor
  · have h := Nat.ModEq.pow_card_sub_one_eq_one hp cp
    have h' : 2^(2^k) ≡ 1024 [MOD 2^k - 9] := by
      calc
        _ = 2^(2^k - 9 - 1) * 2^10 := by rw [← pow_add, show 2^k-9-1+10 = 2^k by omega]
        _ ≡ 1 * 2^10 [MOD 2^k - 9] := h.mul_right _
        _ = 1024 := by norm_num
    exact (pow_iter _ _).trans h'
  · have h := Nat.ModEq.pow_card_sub_one_eq_one hq cq
    rw [show 2^k + 5 - 1 = 2^k + 4 by omega, pow_add] at h
    have ht := ((pow_iter (2^k + 5) k).mul_right (2^4)).trans h
    simpa only [show (2:ℕ)^4 = 16 by decide, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < 2^k + 5 by omega)] using ht

/-- A is the product of the odd primes below 1600. The proof only needs it as a gcd test. -/
lemma cutoff_test : let A : ℕ :=
    10018639696817202984113636679681473647836644708648929871541157153395708300384787374155382213396669753625793697237765661107207508750403526930662666870247730378290993487077128970400423698776078837780611520513822297138858308251563688350476540009870118500752178487938298562404869133831458547470719537047752570438551450493542148922335196217998485076520267227691299924645542460481036686937546350682921797309000220190211191521091200800307278988664337772571614765999303356376177949227846027999900197009791219517881830532382428026635778269409129835600658428583576740315652215777859831021725987945024947825729048170872871908645129722457158287969100209109788998008809635832809322456715
    ∀ i : Fin 1501, let k := i.val
    (k%12=5 ∨ k%12=9 ∨ k%12=11) → k ≠ 5 → k ≠ 11 → k ≠ 141 →
    (Nat.gcd (2^k-9) A = 1 ∨ Nat.gcd (2^k-9) A = 2^k-9) →
    (Nat.gcd (2^k+5) A = 1 ∨ Nat.gcd (2^k+5) A = 2^k+5) →
    (fun x : ℕ => x^2 % (2^k - 9))^[k] 2 % (2^k - 9) = 1024 % (2^k - 9) →
    ((fun x : ℕ => x^2 % (2^k + 5))^[k] 2 * 16) % (2^k + 5) ≠ 1 := by
  decide +kernel

/-- Exclusion of all other exponents through the search limit reported for OEIS A222424. -/
lemma small_pairs {k : ℕ} (hk : k ≤ 1500)
    (hr : k%12=5 ∨ k%12=9 ∨ k%12=11)
    (hp : (2^k - 9).Prime) (hq : (2^k + 5).Prime) :
    k = 5 ∨ k = 11 ∨ k = 141 := by
  by_contra! h
  obtain ⟨h1,h2⟩ := tests_of_pair (by omega : 5 ≤ k) hp hq
  exact cutoff_test ⟨k,by omega⟩ hr h.1 h.2.1 h.2.2
    ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left _ _))
    ((Nat.dvd_prime hq).mp (Nat.gcd_dvd_left _ _)) h1 h2


lemma complete_periods {g : ℕ → ℝ} {T : ℕ} (hg : Function.Periodic g T) (q : ℕ) :
    ∑ j ∈ range (T*q), g j = q * ∑ j ∈ range T, g j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, sum_range_add]
    simp_rw [show ∀ x, g (T+x) = g x from fun x => by rw [add_comm]; exact hg x]
    rw [ih, Nat.cast_succ]
    ring

/-- Center the final incomplete period by subtracting its expected share. -/
lemma remainder_formula {g : ℕ → ℝ} {T : ℕ} (ht : 0 < T)
    (hg : Function.Periodic g T) (N : ℕ) :
    let S := fun u => ∑ j ∈ range u, g j
    S N = N * (S T / T) + (S (N%T) - (N%T : ℕ) * (S T / T)) := by
  intro S
  have eq : S N = S (N%T) + ((N/T : ℕ) : ℝ) * S T := by
    have f : ∀ j : ℕ, g (j + T*(N/T)) = g j := fun j => by
      simpa only [Nat.cast_id, mul_comm] using hg.nat_mul (N/T) j
    change ∑ j ∈ range N, g j = _
    conv_lhs => rw [← Nat.div_add_mod N T]
    rw [sum_range_add, complete_periods hg]
    simp_rw [show ∀ x, g (T * (N / T) + x) = g x by intro x; rw [add_comm]; exact f x]
    exact add_comm _ _
  have split : (N : ℝ) = T * ((N / T : ℕ) : ℝ) + ((N%T : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N T).symm
  have ht' : (T : ℝ) ≠ 0 := by positivity
  rw [eq,split]
  field_simp
  ring

lemma repeat_test {d T k : ℕ} (hd : Nat.Coprime 2 d) (ht : d.totient ∣ T)
    (hk : 4 ≤ k) :
    d ∣ (2^(k+T)-9)*(2^(k+T)+5) ↔ d ∣ (2^k-9)*(2^k+5) := by
  obtain ⟨q,rfl⟩ := ht
  have h : 2^(k+d.totient*q) ≡ 2^k [MOD d] := by
    rw [pow_add, pow_mul]
    simpa using ((Nat.ModEq.pow_totient hd).pow q).mul_left (2^k)
  have h1 : 9 ≤ 2^k := le_trans (by decide : 9 ≤ (2:ℕ)^4)
    (Nat.pow_le_pow_right (by decide) hk)
  have h2 := h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (d.totient*q)))
  exact ((h.sub_right h2 h1).mul (h.add_right 5)).dvd_iff (dvd_refl d)

/-- Euler’s theorem suffices even when the two trial divisors have a common factor. -/
lemma joint_period (N d e : ℕ) (hN : 4 ≤ N)
    (hd : Nat.Coprime 2 d) (he : Nat.Coprime 2 e) :
    let P := fun k : ℕ => (2^k-9)*(2^k+5)
    let R := fun k : ℕ => k%12=5 ∨ k%12=9 ∨ k%12=11
    Function.Periodic (fun j : ℕ =>
      if R (N+j) ∧ d ∣ P (N+j) ∧ e ∣ P (N+j) then (1:ℝ) else 0)
      (12 * d.totient * e.totient) := by
  intro P R j
  let T := 12 * d.totient * e.totient
  have h : 4 ≤ N+j := by omega
  have ht : (N+j+T)%12 = (N+j)%12 := by
    dsimp [T]
    rw [mul_assoc, Nat.add_mul_mod_self_left]
  have hd' : d ∣ P (N+j+T) ↔ d ∣ P (N+j) :=
    repeat_test hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h
  have he' : e ∣ P (N+j+T) ↔ e ∣ P (N+j) := repeat_test he (dvd_mul_left _ _) h
  have hr : R (N+j+T) ↔ R (N+j) := by dsimp [R]; rw [ht]
  dsimp only
  rw [← add_assoc]
  exact if_congr (and_congr hr (and_congr hd' he')) rfl rfl

lemma square_expand (D : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) (r : Prop) [Decidable r] :
    (∑ d ∈ D, if r ∧ d ∣ a then w d else 0)^2 =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * (if r ∧ d ∣ a ∧ e ∣ a then (1:ℝ) else 0) := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases hr : r
  · by_cases hd : d ∣ a <;> by_cases he : e ∣ a <;> simp [hr,hd,he]
  · simp [hr]

/-- Exact decomposition of the square sum, valid for any real weight function. -/
lemma energy_formula (D : Finset ℕ) (w : ℕ → ℝ) (N : ℕ) (hN : 4 ≤ N)
    (hd : ∀ d ∈ D, 0 < d ∧ Nat.Coprime 2 d) :
    let P := fun k : ℕ => (2^k-9)*(2^k+5)
    let R := fun k : ℕ => k%12=5 ∨ k%12=9 ∨ k%12=11
    let T := fun d e : ℕ => 12 * d.totient * e.totient
    let C := fun d e m : ℕ => ∑ j ∈ range m,
      if R (N+j) ∧ d ∣ P (N+j) ∧ e ∣ P (N+j) then (1:ℝ) else 0
    let ρ := fun d e => C d e (T d e) / T d e
    (∑ j ∈ range N, (∑ d ∈ D, if R (N+j) ∧ d ∣ P (N+j) then w d else 0)^2) =
      (∑ d ∈ D, ∑ e ∈ D, w d * w e * (N * ρ d e)) +
      (∑ d ∈ D, ∑ e ∈ D, w d * w e * (C d e (N % T d e) - ((N % T d e : ℕ) : ℝ) * ρ d e)) := by
  intro P R T C ρ
  simp_rw [square_expand]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun d hD => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun e hE => ?_
  obtain ⟨dpos,dc⟩ := hd d hD
  obtain ⟨epos,ec⟩ := hd e hE
  have hp : 0 < T d e := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.totient_pos.mpr dpos))
    (Nat.totient_pos.mpr epos)
  rw [← mul_sum, ← mul_add]
  exact congrArg (fun x => w d * w e * x)
    (remainder_formula hp (joint_period N d e hN dc ec) N)

lemma isolated_weight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {D : Finset ℕ} {w : ℕ → ℝ} (ho : 1 ∈ D) (hw : w 1 = 1)
    (hlt : ∀ d ∈ D, d < p ∧ d < q)
    (r : Prop) [Decidable r] (hr : r) :
    (∑ d ∈ D, if r ∧ d ∣ p*q then w d else 0) = 1 := by
  rw [sum_eq_single_of_mem 1 ho]
  · simp [hr,hw]
  · intro d hd hne
    refine if_neg fun h => hne ?_
    obtain ⟨h1,h2⟩ := hlt d hd
    by_cases h0 : d = 0
    · have hx := h.2
      rw [h0, zero_dvd_iff] at hx
      exact (Nat.mul_ne_zero hp.ne_zero hq.ne_zero hx).elim
    have cop : d.Coprime p := Nat.coprime_comm.mpr
      (hp.coprime_iff_not_dvd.mpr fun h' => (not_le.mpr h1) (Nat.le_of_dvd (by omega) h'))
    exact (Nat.prime_def_lt.mp hq).2 d h2 (cop.dvd_of_dvd_mul_left h.2)

/-- Unconditional upper bound for the number of qualifying exponents in a dyadic interval. -/
lemma block_count (N : ℕ) (hN : 5 ≤ N) :
  let P := fun k : ℕ => (2^k-9)*(2^k+5)
  let R := fun k : ℕ => k%12=5 ∨ k%12=9 ∨ k%12=11
  let D := ((Icc 1 (2^(N-1))).filter fun d : ℕ => Nat.Coprime 2 d)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    (1 - Real.log d / ((N-1 : ℕ) * Real.log 2))^2
  let T := fun d e : ℕ => 12 * d.totient * e.totient
  let C := fun d e m : ℕ => ∑ j ∈ range m,
    if R (N+j) ∧ d ∣ P (N+j) ∧ e ∣ P (N+j) then (1:ℝ) else 0
  let ρ := fun d e => C d e (T d e) / T d e
  let S := (range N).filter fun j =>
    R (N+j) ∧ (2^(N+j)-9).Prime ∧ (2^(N+j)+5).Prime
  (S.card : ℝ) ≤ (∑ d ∈ D, ∑ e ∈ D, w d * w e * (N * ρ d e)) +
    (∑ d ∈ D, ∑ e ∈ D, w d * w e * (C d e (N % T d e) - ((N % T d e : ℕ) : ℝ) * ρ d e)) := by
  intro P R D w T C ρ S
  have hd : ∀ d ∈ D, 0 < d ∧ Nat.Coprime 2 d := by
    intro d h
    obtain ⟨hc,ho⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp hc).1,ho⟩
  let U := fun j : ℕ => (∑ d ∈ D, if R (N+j) ∧ d ∣ P (N+j) then w d else 0)^2
  have hu : ∀ j ∈ S, U j = 1 := by
    intro j hj
    obtain ⟨_,hr,hp,hq⟩ := mem_filter.mp hj
    have h1 : 1 ∈ D := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow _ _ (by decide)⟩,Nat.coprime_one_right _⟩
    have hw : w 1 = 1 := by simp [w]
    have hl : ∀ d ∈ D, d < 2^(N+j)-9 ∧ d < 2^(N+j)+5 := by
      intro d h
      have hh := (mem_Icc.mp (mem_filter.mp h).1).2
      have h0 : 16 ≤ 2^(N-1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : 4 ≤ N-1)
      have hq' : 2^(N-1)*2 ≤ (2:ℕ)^(N+j) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    change (∑ d ∈ D, if R (N+j) ∧ d ∣ ((2^(N+j)-9)*(2^(N+j)+5)) then w d else 0)^2 = 1
    rw [isolated_weight hp hq h1 hw hl _ hr, one_pow]
  calc
    (S.card : ℝ) = ∑ j ∈ S, U j := by rw [sum_congr rfl hu]; simp
    _ ≤ ∑ j ∈ range N, U j := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun j _ _ => sq_nonneg _)
    _ = _ := energy_formula D w N (by omega) hd

/-- The complete-period contribution becomes at most half a unit. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
  let N : ℕ := 2^m
  let P := fun k : ℕ => (2^k-9)*(2^k+5)
  let R := fun k : ℕ => k%12=5 ∨ k%12=9 ∨ k%12=11
  let D := ((Icc 1 (2^(N-1))).filter fun d : ℕ => Nat.Coprime 2 d)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    (1 - Real.log d / ((N-1 : ℕ) * Real.log 2))^2
  let T := fun d e : ℕ => 12 * d.totient * e.totient
  let C := fun d e m : ℕ => ∑ j ∈ range m,
    if R (N+j) ∧ d ∣ P (N+j) ∧ e ∣ P (N+j) then (1:ℝ) else 0
  let ρ := fun d e => C d e (T d e) / T d e
  (∑ d ∈ D, ∑ e ∈ D, w d * w e * (N * ρ d e)) ≤ 1/2

/-- The signed error from the final incomplete periods is eventually less than half a unit. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
  let N : ℕ := 2^m
  let P := fun k : ℕ => (2^k-9)*(2^k+5)
  let R := fun k : ℕ => k%12=5 ∨ k%12=9 ∨ k%12=11
  let D := ((Icc 1 (2^(N-1))).filter fun d : ℕ => Nat.Coprime 2 d)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    (1 - Real.log d / ((N-1 : ℕ) * Real.log 2))^2
  let T := fun d e : ℕ => 12 * d.totient * e.totient
  let C := fun d e m : ℕ => ∑ j ∈ range m,
    if R (N+j) ∧ d ∣ P (N+j) ∧ e ∣ P (N+j) then (1:ℝ) else 0
  let ρ := fun d e => C d e (T d e) / T d e
  (∑ d ∈ D, ∑ e ∈ D, w d * w e * (C d e (N % T d e) - ((N % T d e : ℕ) : ℝ) * ρ d e)) < 1/2

theorem main : H1 → H2 → OMA.R_oeis_a222424_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp (h1.and h2)
  have hf : ({5,11,141} ∪ Set.Ico 1501 (2^m₀) : Set ℕ).Finite :=
    (Set.finite_singleton 141 |>.insert 11 |>.insert 5).union (Set.finite_Ico _ _)
  refine hf.subset ?_
  rintro k ⟨hr,hp,hq⟩
  by_cases hsmall : k ≤ 1500
  · left
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using small_pairs hsmall hr hp hq
  right
  refine ⟨by omega, ?_⟩
  by_contra! hbig
  let m := Nat.log 2 k
  have hm' : m₀ ≤ m := Nat.le_log_of_pow_le (by decide) hbig
  let N := 2^m
  have hNk : N ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkN : k < N*2 := by
    simpa only [N,m,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hN : 5 ≤ N := by omega
  let S := (range N).filter fun j =>
    ((N+j)%12=5 ∨ (N+j)%12=9 ∨ (N+j)%12=11) ∧ (2^(N+j)-9).Prime ∧ (2^(N+j)+5).Prime
  have hmem : k-N ∈ S := by
    apply mem_filter.mpr
    rw [Nat.add_sub_of_le hNk]
    exact ⟨mem_range.mpr (by omega), hr, hp, hq⟩
  have hlo : (1:ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr ⟨_,hmem⟩ : 1 ≤ S.card)
  obtain ⟨hu,hv⟩ := hm m hm'
  have hsum := add_lt_add_of_le_of_lt hu hv
  have hup : (S.card : ℝ) < 1/2 + 1/2 := lt_of_le_of_lt (block_count N hN) hsum
  linarith

end OMA.R_oeis_a222424_R1_H3_R3
