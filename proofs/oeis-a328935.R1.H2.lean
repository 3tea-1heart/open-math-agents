import OMAReductions.R_oeis_a328935_R1

-- Credit: @HilbertsProgram42
/-!
## A bound for the contribution with at least four prime factors

This is the part of Granville and Pomerance, *Two contradictory conjectures
concerning Carmichael numbers*, Math. Comp. 71 (2002), 883–908, §6, proof
of Corollary 4, requested in the reduction by @para1lel.
https://math.dartmouth.edu/~carlp/PDF/paper125.pdf#page=16

We use a coarser estimate to avoid needing the uniform form of Theorem 3.
Write the prime factors as 1 + ga and put A = λ/g < g. For each of the
primes p dividing A, admissible g are roots of a nonzero polynomial of
degree at most the number k of prime factors. This bounds the number of
residues modulo the product r of those primes by τ(A)^k, where τ counts
divisors. The same bound controls the number of possible sets of a's.

For m ≤ T^240 and k ≥ 4, the parameter g is at most T^60. To count the
residue classes, index them by the positive multiple t of r just below
or equal to g. For fixed t the possible r are divisors of t. Moreover,
A = b^5 * d with b ≤ T^12 and d dividing r^4. All five divisor-count
factors in this parametrization cost at most a constant times T each.
This gives O(T^77), sufficient when X is of order T^80.
-/

namespace SparseNonTriples
open Filter Finset Polynomial OMA.S_oeis_a328935
open scoped Topology Classical
noncomputable section

private theorem divisor_growth (l : ℕ) (hl : 0 < l) : ∃ K : ℕ, 0 < K ∧
    ∀ n : ℕ, n.divisors.card ^ l ≤ K * n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt l (r := 2) (by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  let D := (B+1)^l
  have hD : 0 < D := by unfold D; positivity
  have hsmall (e : ℕ) : (e+1)^l ≤ D * 2^e := by
    by_cases h : e+1 < B
    · exact (Nat.pow_le_pow_left (show e+1 ≤ B+1 by omega) l).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have hu := hB (e+1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one, pow_succ _ e] at hu
    have hu' := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^e * 2)).1 hu
    have hu'' : (e+1)^l ≤ 2^e := by
      exact_mod_cast (show ((e:ℝ)+1)^l ≤ 2^e by linarith)
    exact hu''.trans (Nat.le_mul_of_pos_left _ hD)
  refine ⟨D^(2^l), by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, hl.ne']
  let w (p : ℕ) := if p < 2^l then D else 1
  have hprod : ∏ p ∈ n.primeFactors, w p ≤ D^(2^l) := by
    have he : ∏ p ∈ n.primeFactors, w p =
        ∏ _p ∈ n.primeFactors.filter (· < 2^l), D := by
      simp only [w, prod_filter]
    rw [he, prod_const]
    apply Nat.pow_le_pow_right hD
    simpa using card_le_card (show n.primeFactors.filter (· < 2^l) ⊆ range (2^l) from
      fun _ hp => mem_range.2 (mem_filter.mp hp).2)
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (w p * p ^ n.factorization p) := by
      apply prod_le_prod (by intros; omega)
      intro p hp
      dsimp [w]
      split
      · exact (hsmall _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rename_i h
        rw [one_mul]
        have hle : n.factorization p + 1 ≤ 2 ^ n.factorization p :=
          Nat.lt_two_pow_self
        exact (Nat.pow_le_pow_left hle l).trans (by
          rw [← pow_mul, mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (by omega) _)
    _ = (∏ p ∈ n.primeFactors, w p) * n := by
      rw [prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.prod_factorization_pow_eq_self hn)
    _ ≤ _ := Nat.mul_le_mul_right _ hprod

private def Budget (C : ℕ) : Prop :=
  ∀ (T A k : ℕ), 0 < T → k ≤ A → A^k ≤ T^240 →
    A.divisors.card ^ k ≤ C*T

private theorem budget_exists : ∃ C, 0 < C ∧ Budget C := by
  obtain ⟨K,hK,h⟩ := divisor_growth (240*2) (by decide)
  refine ⟨K^K, by positivity, fun T A k hT hk hA => ?_⟩
  by_cases hlarge : K ≤ A
  · have h' : A.divisors.card ^ 240 ≤ A := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by omega)
      rw [← pow_mul, pow_two]
      exact (h A).trans (Nat.mul_le_mul_right _ hlarge)
    apply le_trans _ (Nat.le_mul_of_pos_left T (by positivity))
    apply le_of_pow_le_pow_left₀ (n := 240) (by decide) (by omega)
    rw [← pow_mul, mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left h' _).trans hA
  · apply le_trans _ (Nat.le_mul_of_pos_right _ hT)
    exact (Nat.pow_le_pow_left ((Nat.card_divisors_le_self A).trans
      (le_of_not_ge hlarge)) k).trans (Nat.pow_le_pow_right hK (by omega))

private def core (n : ℕ) := ∏ p ∈ n.primeFactors, p

private theorem core_pos (n : ℕ) : 0 < core n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem core_partition {T n : ℕ} (hn : 0 < n) (hT : n ≤ T^60) :
    ∃ b ∈ Icc 1 (T^12), ∃ d ∈ (core n ^ 4).divisors, n = b^5 * d := by
  let b := ∏ p ∈ n.primeFactors, p^(n.factorization p/5)
  let d := ∏ p ∈ n.primeFactors, p^(n.factorization p%5)
  have he : n = b^5*d := by
    unfold b d
    rw [← prod_pow, ← prod_mul_distrib]
    refine (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans ?_
    change (∏ p ∈ n.primeFactors, p^n.factorization p) = _
    apply prod_congr rfl
    intro p hp
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hb : 0 < b := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨b,mem_Icc.2 ⟨hb,?_⟩,d,Nat.mem_divisors.2 ⟨?_,pow_ne_zero _ (core_pos n).ne'⟩,he⟩
  · apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by omega)
    rw [← pow_mul]
    exact (Nat.le_of_dvd hn (show b^5 ∣ n by rw [he]; exact dvd_mul_right _ _)).trans hT
  · unfold d core
    rw [← prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (by omega)

private theorem two_pow_omega {A : ℕ} (hA : 0 < A) :
    2 ^ A.primeFactors.card ≤ A.divisors.card := by
  rw [Nat.card_divisors hA.ne', ← prod_const]
  apply prod_le_prod (by intros; omega)
  intro p hp
  have hp' : A.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  omega

private theorem root_capacity {A : ℕ} (hA : 0 < A) (k : ℕ) :
    k ^ A.primeFactors.card ≤ A.divisors.card ^ k := by
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _).trans (by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_omega hA) _)

private def value (S : Finset ℕ) (g : ℕ) := ∏ a ∈ S, (g*a+1)

private def normalized (A : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ A.primeFactors, ∃ a ∈ S, ¬p ∣ a

private def condition (A : ℕ) (S : Finset ℕ) (g : ℕ) : Prop :=
  ∀ p ∈ A.primeFactors, (value S g : ZMod p) = 1

private def testPoly (S : Finset ℕ) (p : ℕ) : (ZMod p)[X] :=
  (∏ a ∈ S, (X * C (a : ZMod p) + 1)) - 1

private theorem testPoly_degree (S : Finset ℕ) (p : ℕ) :
    (testPoly S p).natDegree ≤ S.card := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_prod_le _ _).trans ?_) (by simp)
  have he (a : ℕ) : (X * C (a : ZMod p) + 1).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_mul_le.trans (by simpa using (natDegree_X_le (R := ZMod p))))) (by simp)
  simpa only [sum_const, smul_eq_mul, mul_one] using sum_le_sum (s := S) (fun a _ => he a)

private theorem testPoly_ne_zero {S : Finset ℕ} {p : ℕ} [Fact p.Prime]
    (h : ∃ a ∈ S, ¬p ∣ a) : testPoly S p ≠ 0 := by
  obtain ⟨a,ha,hpa⟩ := h
  have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
  intro he
  have hev := congrArg (eval (-(a : ZMod p)⁻¹)) (sub_eq_zero.mp he)
  rw [eval_prod, eval_one] at hev
  have hz : (∏ b ∈ S, eval (-(a : ZMod p)⁻¹) (X * C (b : ZMod p) + 1)) = 0 := by
    apply prod_eq_zero ha
    simp [ha0]
  exact zero_ne_one (hz.symm.trans hev)

private def residues (S : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    (testPoly S p).roots.toFinset
  else ∅

private theorem residues_card (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (residues S p).card ≤ S.card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [residues, dif_pos hp]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (testPoly_degree S p))

private theorem residues_mem {S : Finset ℕ} {p g : ℕ} (hp : p.Prime)
    (h : ∃ a ∈ S, ¬p ∣ a) (hv : (value S g : ZMod p) = 1) :
    (g : ZMod p) ∈ residues S p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [residues, dif_pos hp, Multiset.mem_toFinset, mem_roots (testPoly_ne_zero h)]
  simp only [Polynomial.IsRoot, testPoly, eval_sub, eval_prod, eval_add, eval_mul, eval_C,
    eval_X, eval_one, sub_eq_zero]
  simpa only [value, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hv

private def candidates (A t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ico t (t + core A)).filter (condition A S)

private theorem moduli_agree {A g h t : ℕ}
    (hg : g ∈ Ico t (t + core A)) (hh : h ∈ Ico t (t + core A))
    (he : ∀ p ∈ A.primeFactors, (g : ZMod p) = (h : ZMod p)) : g = h := by
  suffices hs : ∀ u ∈ Ico t (t + core A), ∀ v ∈ Ico t (t + core A), u < v →
      (∀ p ∈ A.primeFactors, (u : ZMod p) = (v : ZMod p)) → False by
    rcases lt_trichotomy g h with hl | heq | hl
    · exact (hs g hg h hh hl he).elim
    · exact heq
    · exact (hs h hh g hg hl (fun p hp => (he p hp).symm)).elim
  intro u hu v hv huv h
  have sub : A.primeFactors ⊆ (v-u).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.modEq_iff_dvd' huv.le).mp ((ZMod.natCast_eq_natCast_iff u v p).mp (h p hp)),
      by omega⟩
  have hd : core A ∣ v-u :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
  have := Nat.le_of_dvd (show 0 < v-u by omega) hd
  rw [mem_Ico] at hu hv
  omega

private theorem candidates_bound {A t : ℕ} (hA : 0 < A) {S : Finset ℕ}
    (hs : normalized A S) : (candidates A t S).card ≤ A.divisors.card ^ S.card := by
  let f (g : ℕ) := fun (p : ℕ) (_ : p ∈ A.primeFactors) => (g : ZMod p)
  calc
    _ ≤ (A.primeFactors.pi (residues S)).card := by
      apply card_le_card_of_injOn f
      · intro g hg
        apply Finset.mem_pi.2
        intro p hp
        exact residues_mem (Nat.prime_of_mem_primeFactors hp) (hs p hp)
          ((mem_filter.mp hg).2 p hp)
      · intro g hg h hh he
        exact moduli_agree (mem_filter.mp hg).1 (mem_filter.mp hh).1
          (fun p hp => congrFun (congrFun he p) hp)
    _ ≤ S.card ^ A.primeFactors.card := by
      rw [card_pi, ← prod_const]
      exact prod_le_prod (by intros; omega) (fun p hp => residues_card S
        (Nat.prime_of_mem_primeFactors hp))
    _ ≤ _ := root_capacity hA _

private theorem at_least_four {m : ℕ} (hm : IsCarmichael m)
    (h3 : m.primeFactors.card ≠ 3) : 4 ≤ m.primeFactors.card := by
  obtain ⟨hl,hn,hs,hk⟩ := hm
  have he := Nat.prod_primeFactors_of_squarefree hs
  by_contra h
  have cases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨
      m.primeFactors.card = 2 := by omega
  rcases cases with hc|hc|hc
  · rw [card_eq_zero.mp hc, prod_empty] at he
    omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp hc
    have pp : p.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hp])
    rw [hp, prod_singleton] at he
    exact hn (he ▸ pp)
  obtain ⟨p,q,pq,hpq⟩ := card_eq_two.mp hc
  have hp : p ∈ m.primeFactors := by simp [hpq]
  have hq : q ∈ m.primeFactors := by simp [hpq]
  have pp := (Nat.prime_of_mem_primeFactors hp).two_le
  have qq := (Nat.prime_of_mem_primeFactors hq).two_le
  rw [hpq, prod_insert (by simpa using pq), prod_singleton] at he
  have hd (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a*b = m)
      (hdv : a-1 ∣ m-1) : a ≤ b := by
    have hle : b ≤ a*b := Nat.le_mul_of_pos_left _ (by omega)
    have h' : (a-1)*b+(b-1) = m-1 := by rw [← hab, Nat.sub_mul, one_mul]; omega
    rw [← h'] at hdv
    have := Nat.le_of_dvd (show 0 < b-1 by omega)
      ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hdv)
    omega
  exact pq (le_antisymm (hd _ _ pp qq he (hk _ hp))
    (hd _ _ qq pp ((mul_comm _ _).trans he) (hk _ hq)))

private theorem profile {T m : ℕ} (hm : IsCarmichael m) (hi : IsImprimitive m)
    (h3 : m.primeFactors.card ≠ 3) (hmT : m ≤ T^240) :
    ∃ (A g : ℕ) (S : Finset ℕ), 0 < A ∧ A ≤ g ∧ g ≤ T^60 ∧
      S ⊆ A.divisors ∧ 0 < S.card ∧ A^S.card ≤ T^240 ∧ normalized A S ∧
      condition A S g ∧ value S g = m := by
  let g := gVal m
  have kg := at_least_four hm h3
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro he
    change lambdaVal m < g^2 at hi
    simp [he] at hi)
  have he (p : ℕ) (hp : p ∈ m.primeFactors) : g ∣ p-1 :=
    gcd_dvd (f := fun x : ℕ => x-1) hp
  have hl (p : ℕ) (hp : p ∈ m.primeFactors) : p-1 ∣ lambdaVal m :=
    dvd_lcm (f := fun x : ℕ => x-1) hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < m.primeFactors.card by omega)
  obtain ⟨A,hA⟩ := (he q hq).trans (hl q hq)
  have hd : lambdaVal m ∣ m-1 := lcm_dvd hm.2.2.2
  have hA0 : 0 < A := by
    have : 0 < lambdaVal m := Nat.pos_of_dvd_of_pos hd (by have := hm.1; omega)
    rw [hA] at this
    exact Nat.pos_of_mul_pos_left this
  have hAg : A ≤ g := by
    change lambdaVal m < g^2 at hi
    rw [hA, sq] at hi
    exact (lt_of_mul_lt_mul_left' hi).le
  let a (p : ℕ) := (p-1)/g
  have ha (p : ℕ) (hp : p ∈ m.primeFactors) : g * a p = p-1 :=
    Nat.mul_div_cancel' (he _ hp)
  have ha' (p : ℕ) (hp : p ∈ m.primeFactors) : g * a p + 1 = p := by
    rw [ha p hp]
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hai : Set.InjOn a m.primeFactors := by
    intro p hp q hq heq
    rw [← ha' p hp, heq, ha' q hq]
  let S := m.primeFactors.image a
  have hc : S.card = m.primeFactors.card := card_image_of_injOn hai
  have hprod : value S g = m := by
    unfold value S
    rw [prod_image hai]
    exact (prod_congr rfl ha').trans (Nat.prod_primeFactors_of_squarefree hm.2.2.1)
  have hv : g ^ S.card ≤ T^240 := by
    apply le_trans _ (hprod.le.trans hmT)
    rw [← prod_const]
    apply prod_le_prod (by intros; omega)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have ha0 : 0 < a p := by
      by_contra! h
      have hh := ha' p hp
      rw [show a p = 0 by omega, mul_zero] at hh
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    exact (Nat.le_mul_of_pos_right _ ha0).trans (Nat.le_succ _)
  have hT : g ≤ T^60 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by omega)
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hg (show 4 ≤ S.card by omega)).trans hv
  refine ⟨A,g,S,hA0,hAg,hT,?_,by omega,(Nat.pow_le_pow_left hAg _).trans hv,?_,?_,hprod⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    apply Nat.mem_divisors.mpr
    refine ⟨Nat.dvd_of_mul_dvd_mul_left hg ?_,hA0.ne'⟩
    rw [ha p hp, ← hA]
    exact hl p hp
  · intro p hp
    by_contra! h
    have dvd : g*p ∣ g := by
      apply Finset.dvd_gcd
      intro q hq
      rw [← ha q hq]
      exact Nat.mul_dvd_mul_left _ (h _ (mem_image_of_mem a hq))
    have hx : p ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hg (by simpa using dvd)
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.eq_one_of_dvd_one hx)
  · intro p hp
    have hpm := (Nat.dvd_of_mem_primeFactors hp).trans
      ((dvd_mul_left A g).trans (hA ▸ hd : g*A ∣ m-1))
    have hz := (ZMod.natCast_eq_zero_iff (m-1) p).mpr hpm
    rw [Nat.cast_sub (le_of_lt hm.1), Nat.cast_one, sub_eq_zero] at hz
    rwa [hprod]

private def part (T t A k : ℕ) : Finset ℕ :=
  if A^k ≤ T^240 then
    (A.divisors.powersetCard k).biUnion fun S =>
      if normalized A S then (candidates A t S).image (value S) else ∅
  else ∅

private def layers (T t A : ℕ) : Finset ℕ :=
  if 0 < A ∧ A ≤ T^60 then
    (Icc 1 A.divisors.card).biUnion (part T t A)
  else ∅

private def cover (T : ℕ) : Finset ℕ :=
  (Icc 1 (T^60)).biUnion fun t =>
    t.divisors.biUnion fun r =>
      (Icc 1 (T^12)).biUnion fun b =>
        (r^4).divisors.biUnion fun d => layers T t (b^5*d)

private theorem cover_mem {m T : ℕ} (hm : IsCarmichael m) (hi : IsImprimitive m)
    (h3 : m.primeFactors.card ≠ 3) (hmT : m ≤ T^240) : m ∈ cover T := by
  obtain ⟨A,g,S,hA,hAg,hg,hS,hk,hv,hn,hc,he⟩ := profile hm hi h3 hmT
  let r := core A
  let t := r * (g/r)
  have hr : r ≤ g := (Nat.le_of_dvd hA (Nat.prod_primeFactors_dvd _)).trans hAg
  have hr0 : 0 < r := core_pos _
  have ht0 : 0 < t := Nat.mul_pos hr0 (Nat.div_pos hr hr0)
  have ht : t ≤ g := Nat.mul_div_le g r
  have hgt : g < t + r := by
    have := Nat.mod_add_div g r
    have := Nat.mod_lt g hr0
    unfold t
    omega
  obtain ⟨b,hb,d,hd,hbd⟩ := core_partition hA (hAg.trans hg)
  refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht0,ht.trans hg⟩,mem_biUnion.mpr
    ⟨r,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,ht0.ne'⟩,mem_biUnion.mpr
      ⟨b,hb,mem_biUnion.mpr ⟨d,hd,?_⟩⟩⟩⟩
  rw [← hbd, layers, if_pos ⟨hA,hAg.trans hg⟩]
  refine mem_biUnion.mpr ⟨S.card,mem_Icc.mpr ⟨hk,card_le_card hS⟩,?_⟩
  rw [part, if_pos hv]
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS,rfl⟩,?_⟩
  rw [if_pos hn]
  exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hgt⟩,hc⟩,he⟩

private theorem union_bound {α : Type} {s : Finset α} {f : α → Finset ℕ}
    {M K : ℕ} (hs : s.card ≤ M) (hf : ∀ a ∈ s, (f a).card ≤ K) :
    (s.biUnion f).card ≤ M*K :=
  (card_biUnion_le_card_mul s f _ hf).trans (Nat.mul_le_mul_right _ hs)

private theorem layers_bound {T C : ℕ} (hC : Budget C) (hT : 0 < T) (t A : ℕ) :
    (layers T t A).card ≤ C*T * (C*T * (C*T)) := by
  unfold layers
  split
  · rename_i hA
    have hd : A.divisors.card ≤ C*T := by
      simpa only [pow_one] using hC T A 1 hT hA.1 (by
        rw [pow_one]
        exact hA.2.trans (Nat.pow_le_pow_right hT (by decide)))
    apply union_bound (by simpa using hd)
    intro k hk
    have hka := (mem_Icc.mp hk).2.trans (Nat.card_divisors_le_self A)
    unfold part
    split
    · rename_i hvol
      have hb := hC T A k hT hka hvol
      apply union_bound (by rw [card_powersetCard]; exact (Nat.choose_le_pow _ _).trans hb)
      intro S hS
      split
      · rename_i hn
        apply card_image_le.trans
        apply (candidates_bound hA.1 hn).trans
        rwa [(mem_powersetCard.mp hS).2]
      · simp
    · simp
  · simp

private theorem cover_bound {T C : ℕ} (hC : Budget C) (hT : 0 < T) :
    (cover T).card ≤ C^5 * T^77 := by
  rw [show C^5 * T^77 =
    T^60 * (C*T * (T^12 * (C*T * (C*T * (C*T * (C*T)))))) by ring]
  unfold cover
  apply union_bound (by simp)
  intro t ht
  have ht' := mem_Icc.mp ht
  have htl : t.divisors.card ≤ C*T := by
    simpa only [pow_one] using hC T t 1 hT ht'.1 (by
      rw [pow_one]
      exact ht'.2.trans (Nat.pow_le_pow_right hT (by decide)))
  apply union_bound htl
  intro r hr
  have hr0 := Nat.pos_of_mem_divisors hr
  have hr' : r ≤ T^60 := (Nat.le_of_dvd ht'.1 (Nat.mem_divisors.mp hr).1).trans ht'.2
  apply union_bound (by simp)
  intro b hb
  have hrl : (r^4).divisors.card ≤ C*T := by
    have hrT : r^4 ≤ T^240 := (Nat.pow_le_pow_left hr' 4).trans (by rw [← pow_mul])
    simpa only [pow_one] using hC T (r^4) 1 hT (pow_pos hr0 _) (by rwa [pow_one])
  exact union_bound hrl (fun _ _ => layers_bound hC hT _ _)

private theorem bracket (X : ℕ) : ∃ T : ℕ, T^80 ≤ X ∧ X < (T+1)^80 := by
  have h : ∃ n : ℕ, X < n^80 :=
    ⟨X+1,(Nat.lt_succ_self X).trans_le (by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos X)
        (show 1 ≤ 80 by decide))⟩
  have hn := Nat.find_spec h
  have hp : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro he
    rw [he] at hn
    simp at hn)
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hp]

private def count (X : ℕ) := ((Icc 1 (X^3)).filter fun m =>
  IsCarmichael m ∧ IsImprimitive m ∧ m.primeFactors.card ≠ 3).card

private theorem sparse (B : ℕ) : ∀ᶠ X : ℕ in atTop, B * count X ≤ X := by
  obtain ⟨C,hC,h⟩ := budget_exists
  filter_upwards [eventually_ge_atTop ((B*C^5*2^77+1)^80)] with X hX
  obtain ⟨T,hl,hu⟩ := bracket X
  have hT : B*C^5*2^77+1 < T+1 :=
    lt_of_pow_lt_pow_left₀ _ (by omega) (hX.trans_lt hu)
  have ht : 0 < T := by omega
  have hc : count X ≤ (cover (2*T)).card := by
    apply card_le_card
    intro m hm
    obtain ⟨hm',hp,hi,h3⟩ := mem_filter.mp hm
    apply cover_mem hp hi h3
    have hu' := hu.le.trans (Nat.pow_le_pow_left (show T+1 ≤ 2*T by omega) 80)
    exact (mem_Icc.mp hm').2.trans ((Nat.pow_le_pow_left hu' 3).trans (by rw [← pow_mul]))
  calc
    B * count X ≤ B * (C^5 * (2*T)^77) :=
      Nat.mul_le_mul_left _ (hc.trans (cover_bound h (by omega)))
    _ = (B*C^5*2^77) * T^77 := by ring
    _ ≤ T*T^77 := Nat.mul_le_mul_right _ (by omega)
    _ = T^78 := by ring
    _ ≤ T^80 := Nat.pow_le_pow_right ht (by decide)
    _ ≤ X := hl

theorem limit : Tendsto (fun X : ℕ => (count X : ℝ) / X) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => lt_of_lt_of_le ha (by positivity)
  intro ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (1/ε)
  have hBp : 0 < (B : ℝ) := lt_trans (by positivity) hB
  have he : 1 < (B : ℝ) * ε := (div_lt_iff₀ hε).mp hB
  filter_upwards [sparse B, eventually_gt_atTop 0] with X hc hX
  have hxr : 0 < (X : ℝ) := by exact_mod_cast hX
  apply (div_lt_iff₀ hxr).mpr
  apply lt_of_mul_lt_mul_left _ hBp.le
  calc
    _ ≤ (X : ℝ) := by exact_mod_cast hc
    _ < (B : ℝ) * ε * X := by simpa using mul_lt_mul_of_pos_right he hxr
    _ = _ := mul_assoc _ _ _

end
end SparseNonTriples

theorem OMA.solution : OMA.R_oeis_a328935_R1.H2 :=
  SparseNonTriples.limit
