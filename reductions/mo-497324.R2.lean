import OMAStatements.S_mo_497324

/-!
A divisor search for MO 497324. At index n ≥ 2 enumerate the divisors
d > n of n(n-1). Retain those for which d+1 is prime and divides 6^n-3.
There is just one modular exponentiation test and no order computation.

H1 is open. H2 is proved below for arbitrary nonzero field elements.
The converse shows the search loses no primes: lift a CRT separator to
an idempotent by taking a positive power in the finite exponent monoid.
The bound d ≤ n(n-1) then forces unbounded indices for unbounded primes.
-/

namespace OMA.R_mo_497324_R2

def H1 : Prop :=
  ∀ B : ℕ, ∃ n d : ℕ, B < n ∧ n < d ∧ d ∣ n*(n-1) ∧
    (d+1).Prime ∧ 6^n ≡ 3 [MOD d+1]

def H2 : Prop :=
  ∀ (K : Type) [Field K] (x y : K) (n d : ℕ), y ≠ 0 → 1 ≤ n →
    (x*y)^d = 1 → d ∣ n*(n-1) → (x*y)^n = y →
    Nat.Coprime (orderOf x) (orderOf y)

theorem H2_holds : H2 := by
  intro K _ x y n d hy hn period div hit
  obtain ⟨k,hk⟩ := div
  have ye : y^(n-1) = 1 := by
    rw [← hit, ← pow_mul, hk, pow_mul, period, one_pow]
  have yn : y^n = y := by
    calc
      _ = y^(n-1+1) := by rw [Nat.sub_add_cancel hn]
      _ = y := by rw [pow_succ, ye, one_mul]
  rw [mul_pow, yn] at hit
  have xe : x^n = 1 := mul_right_cancel₀ hy (hit.trans (one_mul y).symm)
  exact Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one xe)
    (orderOf_dvd_of_pow_eq_one ye) ((Nat.coprime_self_sub_right hn).mpr (by simp))

private lemma nz {q a : ℕ} (ha : 0 < a) (h : a < q) : (a : ZMod q) ≠ 0 := by
  intro z
  exact h.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp z))

theorem main : H1 → H2 → type_of% @OMA.S_mo_497324.main := by
  intro hits proj
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,d,hn,hd,div,prime,hit⟩ := hits (B+4)
  let _ : Fact (d+1).Prime := ⟨prime⟩
  have h2 : (2 : ZMod (d+1)) ≠ 0 := by simpa using nz (a:=2) (q:=d+1) (by decide) (by omega)
  have h3 : (3 : ZMod (d+1)) ≠ 0 := by simpa using nz (a:=3) (q:=d+1) (by decide) (by omega)
  refine ⟨d+1, ⟨prime, by omega, proj _ 2 3 n d h3 (by omega) ?_ div ?_⟩, by omega⟩
  · simpa using ZMod.pow_card_sub_one_eq_one (mul_ne_zero h2 h3)
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hit
    norm_num at h ⊢
    exact h

private lemma idem {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ k : ℕ, 0 < k ∧ x^k * x^k = x^k := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
  have pair : ∃ a b : ℕ, a < b ∧ x^b = x^a := by
    rcases ne.lt_or_gt with h|h
    · exact ⟨i,j,h,e.symm⟩
    · exact ⟨j,i,h,e⟩
  obtain ⟨a,b,lt,h⟩ := pair
  let k := (b-a)*(a+1)
  have bound : a+1 ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have step : x^k * x^(b-a) = x^k := by
    have eq : k+(b-a) = k-a+b := by omega
    rw [← pow_add, eq, pow_add, h, ← pow_add, Nat.sub_add_cancel (by omega)]
  have many (t : ℕ) : x^k * (x^(b-a))^t = x^k := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← mul_assoc, ih, step]
  exact ⟨k, by omega, by simpa only [← pow_mul] using many (a+1)⟩

theorem converse (inf : type_of% @OMA.S_mo_497324.main) : H1 := by
  intro B
  obtain ⟨q,⟨prime,hq,co⟩,big⟩ := inf.exists_gt (B*B+5)
  let _ : Fact q.Prime := ⟨prime⟩
  let _ : NeZero (q-1) := ⟨by omega⟩
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using nz (a:=2) (q:=q) (by decide) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa using nz (a:=3) (q:=q) (by decide) (by omega)
  obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder co 0 1
  obtain ⟨k,hk,he⟩ := idem (r : ZMod (q-1))
  let n := r^k % (q-1)
  have hn : n < q-1 := Nat.mod_lt _ (by omega)
  have eq : n ≡ r^k [MOD q-1] := Nat.mod_modEq _ _
  have e : (n : ZMod (q-1)) * n = n := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr eq, Nat.cast_pow]
    exact he
  have tw : (2 : ZMod q)^n = 1 := by
    rw [pow_eq_pow_of_modEq eq (ZMod.pow_card_sub_one_eq_one h2),
      pow_eq_pow_of_modEq (hr.pow k) (pow_orderOf_eq_one (2 : ZMod q)), zero_pow hk.ne', pow_zero]
  have th : (3 : ZMod q)^n = 3 := by
    rw [pow_eq_pow_of_modEq eq (ZMod.pow_card_sub_one_eq_one h3),
      pow_eq_pow_of_modEq (hs.pow k) (pow_orderOf_eq_one (3 : ZMod q)), one_pow, pow_one]
  have pos : 2 ≤ n := by
    by_contra! h
    interval_cases n
    · rw [pow_zero] at th
      exact h2 (by linear_combination -th)
    · rw [pow_one] at tw
      exact h2 (by linear_combination 2*tw)
  have div : q-1 ∣ n*(n-1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_sub, e, mul_one, sub_self]
  have gt : B < n := by
    by_contra! h
    have := (Nat.le_of_dvd (by exact Nat.mul_pos (by omega) (by omega)) div).trans
      (Nat.mul_le_mul h (show n-1 ≤ B by omega))
    omega
  refine ⟨n,q-1,gt,hn,div,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  refine ⟨prime,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow, show ((6 : ℕ) : ZMod q) = 2*3 by norm_num, mul_pow,tw,th,one_mul]
  norm_num

theorem equivalence : H1 ↔ type_of% @OMA.S_mo_497324.main :=
  ⟨fun h => main h H2_holds, converse⟩

end OMA.R_mo_497324_R2

