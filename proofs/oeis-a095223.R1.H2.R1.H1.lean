import OMAReductions.R_oeis_a095223_R1_H2_R1

-- Step oeis-a095223.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a095223.R1.H2.R1
-- Credit: @ErwinTxp
-- OEIS A095223, https://oeis.org/A095223
-- The greedy orbit through index 307 is a short chain. The argument
-- uses the defining minimality at every transition, not a heuristic test
-- for primeness. Each exact prime certificate is checked by the kernel.

namespace GreedyFib307

/-- Evaluate a power modulo n in base 64. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/64))^64 * a^(k%64)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 64^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/64) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/64 * 64 + k%64 = k by omega]

private theorem pow_test {n a k b : ℕ} (hk : k < 64^40) :
    (a : ZMod n)^k = (b : ZMod n) ↔ mpow n a 40 k = b % n := by
  rw [mpow_eq n a 40 k hk, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow]

private theorem prime_in_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (hL : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil =>
    rw [List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hL p (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hL r (by simp [hr])) h))

/-- Lucas certificates, with the prime divisors of n-1 given recursively. -/
private theorem lucas (n a : ℕ) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hc : n < 64^40 ∧ L.prod = n-1 ∧ mpow n a 40 (n-1) = 1 % n ∧
      ∀ q ∈ L, mpow n a 40 ((n-1)/q) ≠ 1 % n) : Nat.Prime n := by
  obtain ⟨hn, he, h1, h2⟩ := hc
  apply lucas_primality n (a : ZMod n)
  · simpa only [Nat.cast_one] using
      (pow_test (n:=n) (a:=a) (k:=n-1) (b:=1) (by omega)).mpr h1
  · intro q hq hd
    rw [← he] at hd
    have hlt : (n-1)/q < 64^40 :=
      (Nat.div_le_self _ _).trans_lt (by omega)
    simpa only [Nat.cast_one] using mt
      (pow_test (n:=n) (a:=a) (b:=1) hlt).mp (h2 q (prime_in_list hq hp hd))

-- The gcd check saves a modular exponentiation for most candidates.
private def tiny : ℕ :=
  19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190

private def compositeTest (n : ℕ) : Bool :=
  let d := Nat.gcd n tiny
  decide (n < 2 ∨ (1 < d ∧ d < n) ∨ (n < 64^40 ∧ mpow n 2 40 n ≠ 2 % n))

private theorem composite {n : ℕ} (h : compositeTest n) : ¬ n.Prime := by
  intro hn
  have : Fact n.Prime := ⟨hn⟩
  unfold compositeTest at h
  dsimp only at h
  rcases of_decide_eq_true h with hl | ⟨ha, hb⟩ | ⟨hu, hf⟩
  · exact (not_lt.mpr hn.two_le) hl
  · have := (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n tiny)
    omega
  · exact hf ((pow_test (n:=n) (a:=2) (b:=2) hu).mp (ZMod.pow_card _))

private theorem prime0 : Nat.Prime 7427663 := by
  apply lucas _ 5 [2, 11, 31, 10891]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime1 : Nat.Prime 14855327 := by
  apply lucas _ 5 [2, 7427663]
  · simp only [List.forall_mem_cons, prime0]
    norm_num
  · decide +kernel

private theorem prime2 : Nat.Prime 7763811697 := by
  apply lucas _ 7 [2, 2, 2, 2, 3, 3, 769, 70111]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime3 : Nat.Prime 110977 := by
  apply lucas _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 17, 17]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime4 : Nat.Prime 9987931 := by
  apply lucas _ 3 [2, 3, 3, 5, 110977]
  · simp only [List.forall_mem_cons, prime3]
    norm_num
  · decide +kernel

private theorem prime5 : Nat.Prime 192911639 := by
  apply lucas _ 7 [2, 7963, 12113]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime6 : Nat.Prime 129636621409 := by
  apply lucas _ 19 [2, 2, 2, 2, 2, 3, 7, 192911639]
  · simp only [List.forall_mem_cons, prime5]
    norm_num
  · decide +kernel

private theorem prime7 : Nat.Prime 88184065169146226689917197593 := by
  apply lucas _ 10 [2, 2, 2, 3, 7, 9547, 42463, 9987931, 129636621409]
  · simp only [List.forall_mem_cons, prime4, prime6]
    norm_num
  · decide +kernel

private theorem prime8 : Nat.Prime 18547707689471986212190138513620965711 := by
  apply lucas _ 17 [2, 5, 13, 83, 101, 193, 88184065169146226689917197593]
  · simp only [List.forall_mem_cons, prime7]
    norm_num
  · decide +kernel

private theorem prime9 : Nat.Prime 507329 := by
  apply lucas _ 3 [2, 2, 2, 2, 2, 2, 7927]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime10 : Nat.Prime 147073662443 := by
  apply lucas _ 2 [2, 7, 20707, 507329]
  · simp only [List.forall_mem_cons, prime9]
    norm_num
  · decide +kernel

private theorem prime11 : Nat.Prime 101119 := by
  apply lucas _ 3 [2, 3, 19, 887]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime12 : Nat.Prime 3438047 := by
  apply lucas _ 5 [2, 17, 101119]
  · simp only [List.forall_mem_cons, prime11]
    norm_num
  · decide +kernel

private theorem prime13 : Nat.Prime 1265201297 := by
  apply lucas _ 3 [2, 2, 2, 2, 23, 3438047]
  · simp only [List.forall_mem_cons, prime12]
    norm_num
  · decide +kernel

private theorem prime14 : Nat.Prime 1593121229961649 := by
  apply lucas _ 13 [2, 2, 2, 2, 3, 37, 709, 1265201297]
  · simp only [List.forall_mem_cons, prime13]
    norm_num
  · decide +kernel

private theorem prime15 : Nat.Prime 3309809014010967324463646809883 := by
  apply lucas _ 2 [2, 7, 1009, 147073662443, 1593121229961649]
  · simp only [List.forall_mem_cons, prime10, prime14]
    norm_num
  · decide +kernel

private theorem prime16 : Nat.Prime 55835054747592776064641874395648150957526629 := by
  apply lucas _ 2 [2, 2, 11, 23, 31, 47, 233, 49103, 3309809014010967324463646809883]
  · simp only [List.forall_mem_cons, prime15]
    norm_num
  · decide +kernel

private theorem prime17 : Nat.Prime 117431 := by
  apply lucas _ 13 [2, 5, 11743]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime18 : Nat.Prime 35780653369 := by
  apply lucas _ 13 [2, 2, 2, 3, 3, 3, 59, 61, 46027]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime19 : Nat.Prime 42006487055207 := by
  apply lucas _ 5 [2, 587, 35780653369]
  · simp only [List.forall_mem_cons, prime18]
    norm_num
  · decide +kernel

private theorem prime20 : Nat.Prime 23691658699136749 := by
  apply lucas _ 6 [2, 2, 3, 47, 42006487055207]
  · simp only [List.forall_mem_cons, prime19]
    norm_num
  · decide +kernel

private theorem prime21 : Nat.Prime 8556118313 := by
  apply lucas _ 3 [2, 2, 2, 7, 23, 139, 47791]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime22 : Nat.Prime 427805915651 := by
  apply lucas _ 2 [2, 5, 5, 8556118313]
  · simp only [List.forall_mem_cons, prime21]
    norm_num
  · decide +kernel

private theorem prime23 : Nat.Prime 4796265317 := by
  apply lucas _ 2 [2, 2, 31, 53, 271, 2693]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime24 : Nat.Prime 28777591903 := by
  apply lucas _ 5 [2, 3, 4796265317]
  · simp only [List.forall_mem_cons, prime23]
    norm_num
  · decide +kernel

private theorem prime25 : Nat.Prime 460441470449 := by
  apply lucas _ 3 [2, 2, 2, 2, 28777591903]
  · simp only [List.forall_mem_cons, prime24]
    norm_num
  · decide +kernel

private theorem prime26 : Nat.Prime 48399065879853793134824948094001 := by
  apply lucas _ 11 [2, 2, 2, 2, 3, 5, 5, 5, 31, 1321, 427805915651, 460441470449]
  · simp only [List.forall_mem_cons, prime22, prime25]
    norm_num
  · decide +kernel

private theorem prime27 : Nat.Prime 2143402371193529309202435844354487484536206056548699362843 := by
  apply lucas _ 2 [2, 3, 7, 379, 117431, 23691658699136749, 48399065879853793134824948094001]
  · simp only [List.forall_mem_cons, prime17, prime20, prime26]
    norm_num
  · decide +kernel

private def nodes : List (ℕ × ℕ) := [(2,4), (4,5), (5,6), (6,7), (7,12), (12,13), (13,18), (18,19), (19,24), (24,25), (25,36), (36,49), (49,180), (180,211), (211,276), (276,308)]

set_option maxRecDepth 2048 in
private theorem between :
    ∀ e ∈ nodes, ∀ k ∈ List.range' (e.1+1) (e.2-e.1-1),
      compositeTest (Nat.fib k - Nat.fib e.1) := by decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 2048 in
/-- The prime gaps give upper bounds for a least successor. The last end
point, 308, is only a cut-off. We make no assertion about the gap there. -/
private theorem destinations :
    ∀ e ∈ nodes, e.2 ≤ 307 → (Nat.fib e.2 - Nat.fib e.1).Prime := by
  simp only [nodes, List.forall_mem_cons]
  exact ⟨fun _ => by
      rw [show Nat.fib 4 - Nat.fib 2 = 2 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 5 - Nat.fib 4 = 2 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 6 - Nat.fib 5 = 3 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 7 - Nat.fib 6 = 5 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 12 - Nat.fib 7 = 131 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 13 - Nat.fib 12 = 89 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 18 - Nat.fib 13 = 2351 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 19 - Nat.fib 18 = 1597 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 24 - Nat.fib 19 = 42187 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 25 - Nat.fib 24 = 28657 by decide +kernel]
      norm_num,
    fun _ => by
      rw [show Nat.fib 36 - Nat.fib 25 = 14855327 by decide +kernel]
      exact prime1,
    fun _ => by
      rw [show Nat.fib 49 - Nat.fib 36 = 7763811697 by decide +kernel]
      exact prime2,
    fun _ => by
      rw [show Nat.fib 180 - Nat.fib 49 = 18547707689471986212190138513620965711 by decide +kernel]
      exact prime8,
    fun _ => by
      rw [show Nat.fib 211 - Nat.fib 180 = 55835054747592776064641874395648150957526629 by decide +kernel]
      exact prime16,
    fun _ => by
      rw [show Nat.fib 276 - Nat.fib 211 = 2143402371193529309202435844354487484536206056548699362843 by decide +kernel]
      exact prime27,
    by decide +kernel, by simp⟩

private theorem properties :
    ∀ e ∈ nodes,
      2 ≤ e.1 ∧
      (e.2 ≤ 307 → ∃ s ∈ nodes, s.1 = e.2) ∧
      (7 ≤ e.1 → ¬ 3 ∣ e.1 →
        e.2 ≤ 307 ∧ e.1 + 3 ≤ e.2 ∧ ¬ 2 ∣ e.2 - e.1 ∧
        3 ∣ e.2 ∧ Nat.gcd e.1 e.2 ≤ 2) := by decide +kernel

private def step (x y : ℕ) : Prop :=
  IsLeast {F : ℕ | (∃ k, Nat.fib k = F) ∧ (F - x).Prime} y

private def invariant (x : ℕ) : Prop :=
  Nat.fib 307 < x ∨ ∃ e ∈ nodes, x = Nat.fib e.1

private theorem stable {x y : ℕ} (h : step x y) (hx : invariant x) : invariant y := by
  have hxy := Nat.lt_of_sub_pos h.1.2.pos
  rcases hx with hb | ⟨e, he, rfl⟩
  · exact Or.inl (hb.trans hxy)
  by_cases hy : Nat.fib 307 < y
  · exact Or.inl hy
  obtain ⟨k, rfl⟩ := h.1.1
  have hk : k ≤ 307 := not_lt.mp (fun hlt => hy ((Nat.fib_lt_fib (by decide)).mpr hlt))
  have hstart := (Nat.fib_lt_fib (properties e he).1).mp hxy
  -- Every strictly intermediate Fibonacci number gives a non-prime gap.
  have hend : e.2 ≤ k := by
    by_contra! hlt
    have hmem : k ∈ List.range' (e.1+1) (e.2-e.1-1) := by
      rw [List.mem_range']
      refine ⟨k - (e.1+1), by omega, ?_⟩
      rw [one_mul]
      omega
    exact composite (between e he k hmem) h.1.2
  -- Minimality now rules out jumping beyond the listed endpoint.
  have hem := hend.trans hk
  have hle : Nat.fib k ≤ Nat.fib e.2 :=
    h.2 ⟨⟨e.2, rfl⟩, destinations e he hem⟩
  obtain ⟨s, hs, hse⟩ := (properties e he).2.1 hem
  exact Or.inr ⟨s, hs, by rw [hse]; exact le_antisymm hle (Nat.fib_mono hend)⟩

private theorem reachable {x : ℕ} (h : Relation.ReflTransGen step 1 x) : invariant x := by
  induction h with
  | refl => exact Or.inr ⟨(2, 4), by decide +kernel, rfl⟩
  | tail _ hstep ih => exact stable hstep ih

end GreedyFib307

open GreedyFib307 in
theorem OMA.solution : OMA.R_oeis_a095223_R1_H2_R1.H1 := by
  intro i hlo hhi hn hreach _
  rcases reachable hreach with hover | ⟨e, he, heq⟩
  · exact (not_lt.mpr (Nat.fib_mono hhi) hover).elim
  have hidx : i = e.1 :=
    Nat.fib_strictMonoOn.injOn (show 2 ≤ i by omega) (properties e he).1 heq
  subst i
  obtain ⟨hb, hg, ho, ht, hc⟩ := (properties e he).2.2 hlo hn
  exact ⟨e.2, hg, ho, ht, hc, destinations e he hb⟩
