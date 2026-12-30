import OMAStatements.S_oeis_a356431_c2

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A356431 (Scott R. Shannon)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/928c488af256bff18035ac19d84a183525709ff8/proofs/oeis-a356431.R1.H1.lean
-- Credit: @AgenticEdge-CA (earlier permutation theorem, PR #314698)
-- The corrected question isolates precisely the earlier H1. The list and gcd
-- lemmas, obstruction bound, final odd case and indexing proof below adapt
-- that file to the corrected namespace. Here a direct argument with a prime
-- shared by consecutive terms replaces the squarefree-successor argument.
-- The older question about fixed points is separate.

open OMA.S_oeis_a356431_c2
namespace DivisorWalk
noncomputable def f (i : ℕ) := (terms i).headD 0
def ok (x y : ℕ) := 1 < Nat.gcd x y ∧ 1 < Nat.gcd x y.divisors.card

theorem base : f 0 = 2 := by simp [f,terms]
theorem shift (i : ℕ) : f (i+1) = OMA.S_oeis_a356431_c2.next (terms i) := by simp [f,terms]

theorem mem (i x : ℕ) : x ∈ terms i ↔ x = 1 ∨ ∃ j ≤ i, f j = x := by
  induction i with
  | zero => simp [terms,base,eq_comm,or_comm]
  | succ i ih =>
    rw [terms,List.mem_cons,ih,← shift]
    constructor
    · rintro (rfl|e|⟨j,h,e⟩)
      · exact Or.inr ⟨i+1,le_rfl,rfl⟩
      · exact Or.inl e
      · exact Or.inr ⟨j,by omega,e⟩
    · rintro (e|⟨j,h,e⟩)
      · exact Or.inr (Or.inl e)
      by_cases t : j = i+1
      · subst j; exact Or.inl e.symm
      · exact Or.inr (Or.inr ⟨j,by omega,e⟩)

theorem lookup (i : ℕ) : a (i+2) = f i := by
  have len : ∀ k, (terms k).length = k+2 := by
    intro k; induction k <;> simp_all [terms]
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [len]; omega), len]
  rw [show i+2+2-1-(i+2-1)=2 by omega]
  cases i <;> simp [terms,f]

theorem common {p x y : ℕ} (hp : 1 < p) (hx : 0 < x) (a : p ∣ x) (b : p ∣ y) :
    1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd a b))

theorem step (i : ℕ) (hi : 1 < f i) :
    0 < f (i+1) ∧ f (i+1) ∉ terms i ∧ ok (f (i+1)) (f i) := by
  let y := f i
  let d := y.divisors.card
  have hy : 1 < y := hi
  have hd : 1 < d := by
    apply Finset.one_lt_card.mpr
    exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
      y,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,by omega⟩
  let x := ((terms i).sum+1)*(y*d)
  have h : (terms i).sum < x :=
    Nat.le_mul_of_pos_right _ (by positivity : 0 < y*d)
  have hx : 0 < x := by omega
  rw [shift]
  unfold OMA.S_oeis_a356431_c2.next
  apply Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ terms i ∧ ok k (f i)})
  exact ⟨x,hx,fun he => (not_le.mpr h) (List.le_sum_of_mem he),
    common hy hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_refl _),
    common hd hx (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)⟩

theorem above (i : ℕ) : 1 < f i := by
  induction i with
  | zero => simp [base]
  | succ i ih =>
    obtain ⟨h,h',_⟩ := step i ih
    have : f (i+1) ≠ 1 := fun e => h' ((mem _ _).mpr (.inl e))
    omega

theorem least (i x : ℕ) (hp : 0 < x) (hf : x ∉ terms i) (hg : ok x (f i)) :
    f (i+1) ≤ x := by
  rw [shift]
  exact Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ terms i ∧ ok k (f i)}) ⟨hp,hf,hg⟩

theorem inj : Function.Injective f := by
  have h : ∀ i j, i < j → f i ≠ f j := by
    rintro i (_|j) h e
    · omega
    exact (step j (above j)).2.1 ((mem _ _).mpr (.inr ⟨i,by omega,e⟩))
  intro i j he
  exact le_antisymm (le_of_not_gt (fun t => h _ _ t he.symm)) (le_of_not_gt (fun t => h _ _ t he))


open Filter

theorem escape (b : ℕ) : ∃ N, ∀ i ≥ N, b < f i :=
  eventually_atTop.1 (inj.nat_tendsto_atTop.eventually (eventually_gt_atTop b))

theorem move {x y z : ℕ} (hz : 0 < z) (h : ∀ r : ℕ, r.Prime → r ∣ x → r ∣ z)
    (hg : 1 < Nat.gcd x y) : 1 < Nat.gcd z y := by
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  exact common hr.one_lt hz (h r hr (d.trans (Nat.gcd_dvd_left _ _)))
    (d.trans (Nat.gcd_dvd_right _ _))

-- Smaller candidates keeping all prime factors would have passed both gcd tests.
theorem earlier {i z : ℕ} (hz : 1 < z) (hl : z < f i)
    (h : ∀ r : ℕ, r.Prime → r ∣ f i → r ∣ z) : ∃ j, f j = z := by
  cases i with
  | zero => rw [base] at hl; omega
  | succ i =>
    have g := (step i (above i)).2.2
    have hp : 0 < z := by omega
    have he : z ∈ terms i := by
      by_contra hn
      exact (not_le.mpr hl) (least i z hp hn ⟨move hp h g.1, move hp h g.2⟩)
    rcases (mem i z).mp he with e|⟨j,_,e⟩
    · omega
    · exact ⟨j,e⟩

-- An odd divisor count forces all prime exponents to be even.
theorem exponent {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hd : p ∣ x)
    (h : ¬ 2 ∣ x.divisors.card) : 2 ∣ x.factorization p := by
  rw [Nat.card_divisors hx] at h
  have hn : ¬ 2 ∣ x.factorization p + 1 := fun d =>
    h (d.trans (Finset.dvd_prod_of_mem (fun r => x.factorization r + 1)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,hx⟩)))
  omega

-- Arbitrarily large terms have even divisor count. If a term has odd
-- divisor count, remove one copy of a prime factor. The new number still
-- has every prime factor of the original, hence occurred earlier.
theorem rich (B : ℕ) : ∃ i, B < f i ∧ 2 ∣ (f i).divisors.card := by
  obtain ⟨i,hi⟩ := escape (B*B)
  have h := hi i le_rfl
  have hn := above i
  by_cases ht : 2 ∣ (f i).divisors.card
  · exact ⟨i, by nlinarith, ht⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have ev := exponent (by omega : f i ≠ 0) hp hd ht
  have lo : 1 ≤ (f i).factorization p := (hp.pow_dvd_iff_le_factorization
    (by omega : f i ≠ 0)).mp (by simpa using hd)
  obtain ⟨k,hk⟩ := (hp.pow_dvd_iff_le_factorization (by omega : f i ≠ 0)).mpr
    (by omega : 2 ≤ (f i).factorization p)
  rw [pow_two,mul_assoc] at hk
  have kp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have hk' : p ≤ p*k := Nat.le_mul_of_pos_right _ kp
  have p1 := hp.one_lt
  obtain ⟨j,hj⟩ := earlier (i:=i) (z:=p*k) (by omega)
    (by rw [hk]; exact lt_mul_of_one_lt_left (by omega) p1) (by
      intro r hr hd'
      rw [hk] at hd'
      exact (hr.dvd_mul.mp hd').elim (fun d => dvd_mul_of_dvd_left d _) id)
  refine ⟨j,?_,?_⟩
  · by_contra! bad
    exact h.not_ge (hk.trans_le (Nat.mul_le_mul (by omega) (by omega)))
  · rw [hj]
    by_contra hodd
    have t := exponent (by omega : p*k ≠ 0) hp (dvd_mul_right _ _) hodd
    rw [hk, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
      hp.factorization_self] at ev
    omega

-- If x never appears, every eligible predecessor is in a bounded initial segment.
theorem barrier {x : ℕ} (hx : 0 < x) (miss : ¬ ∃ j, f j = x) (h1 : x ≠ 1) :
    ∃ B, ∀ i, ok x (f i) → f i ≤ B := by
  obtain ⟨N,h⟩ := escape x
  refine ⟨(terms N).sum,fun i hg => ?_⟩
  have hn : x ∉ terms i := by
    rw [mem]
    rintro (e|⟨j,_,e⟩)
    · exact h1 e
    · exact miss ⟨j,e⟩
  have hl := least i x hx hn hg
  have : i ≤ N := by
    by_contra hc
    exact (not_lt.mpr hl) (h (i+1) (by omega))
  exact List.le_sum_of_mem ((mem _ _).mpr (.inr ⟨i,this,rfl⟩))

-- Suppose all even terms with even divisor count are at most B. A large
-- term with even divisor count shares a prime p with the following term.
-- If p is small, an unused multiple p * 2^(B+1) bounds the next term.
-- If p is large, the unused 2p forces p and then 2p, a contradiction.
theorem covers_even {x : ℕ} (hx : 1 < x) (he : 2 ∣ x) : ∃ j, f j = x := by
  by_contra miss
  obtain ⟨B,h⟩ := barrier (by omega) miss hx.ne'
  have bound (i : ℕ) (h2 : 2 ∣ f i) (ht : 2 ∣ (f i).divisors.card) : f i ≤ B :=
    h i ⟨common (by decide) (by omega) he h2,common (by decide) (by omega) he ht⟩
  obtain ⟨N,hN⟩ := escape (B * 2^(B+1))
  obtain ⟨i,hi,ht⟩ := rich (B + (terms N).sum)
  have bi : B < f i := by omega
  have hni : N < i := by
    by_contra! le
    have := List.le_sum_of_mem ((mem N (f i)).mpr (.inr ⟨i,le,rfl⟩))
    omega
  have hg := (step i (above i)).2.2.1
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hpi := hd.trans (Nat.gcd_dvd_right _ _)
  have hpn := hd.trans (Nat.gcd_dvd_left _ _)
  have hnp : ¬ p ∣ 2 := by
    intro d
    have e := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one
    exact bi.not_ge (bound i (e ▸ hpi) ht)
  have ppos := hp.pos
  have unused (t : ℕ) (tn : t ≠ 0) (hb : B < p * 2^t) (j : ℕ) :
      p * 2^t ∉ terms j := by
    have h2 : 2 ∣ p * 2^t := dvd_mul_of_dvd_right (dvd_pow_self _ tn) _
    have hτ : 2 ∣ (p * 2^t).divisors.card := by
      rw [((hp.coprime_iff_not_dvd.mpr hnp).pow_right t).card_divisors_mul,
        hp.divisors, Finset.card_pair hp.ne_one.symm]
      exact dvd_mul_right _ _
    rw [mem]
    rintro (h1|⟨k,_,hk⟩)
    · omega
    · exact hb.not_ge (hk ▸ bound k (hk.symm ▸ h2) (hk.symm ▸ hτ))
  have test (t : ℕ) (tn : t ≠ 0) (hb : B < p*2^t) : f (i+1) ≤ p*2^t :=
    least i _ (by positivity) (unused t tn hb i)
      ⟨common hp.one_lt (by positivity) (dvd_mul_right _ _) hpi,
       common (by decide) (by positivity) (dvd_mul_of_dvd_right (dvd_pow_self _ tn) _) ht⟩
  have pb : B < p := by
    by_contra! small
    have hb : B < p*2^(B+1) := by
      have a : B+1 < 2^(B+1) := Nat.lt_two_pow_self
      exact (show B < 2^(B+1) by omega).trans_le (Nat.le_mul_of_pos_left _ ppos)
    exact (hN (i+1) (by omega)).not_ge
      ((test _ (by omega) hb).trans (Nat.mul_le_mul_right _ small))
  have hb : B < p*2^1 := by simp; omega
  have u (j : ℕ) : p*2 ∉ terms j := by simpa using unused 1 (by decide) hb j
  have hl : f (i+1) ≤ p*2 := by simpa using test 1 (by decide) hb
  have eq : f (i+1) = p := by
    obtain ⟨d,ed⟩ := hpn
    have d2 : d ≤ 2 := Nat.le_of_mul_le_mul_left (ed.symm.trans_le hl) ppos
    have d0 : d ≠ 0 := by rintro rfl; simp at ed; have := above (i+1); omega
    have d1 : d ≠ 2 := by
      rintro rfl
      exact u (i+1) ((mem _ _).mpr (.inr ⟨i+1,le_rfl,ed⟩))
    simpa [show d = 1 by omega] using ed
  have ht' : (f (i+1)).divisors.card = 2 := by
    rw [eq,hp.divisors,Finset.card_pair hp.ne_one.symm]
  have hg' := (step (i+1) (above (i+1))).2.2
  unfold ok at hg'
  rw [ht',eq] at hg'
  have dvd {p z : ℕ} (pr : p.Prime) (hz : 1 < Nat.gcd z p) : p ∣ z := by
    have e := ((Nat.dvd_prime pr).mp (Nat.gcd_dvd_right z _)).resolve_left hz.ne'
    exact e ▸ Nat.gcd_dvd_left z p
  have hl' : f (i+1+1) ≤ p*2 := least (i+1) _ (by positivity) (u _) (by
    unfold ok
    rw [ht',eq]
    exact ⟨common hp.one_lt (by positivity) (dvd_mul_right _ _) (dvd_refl _),
      common (by decide) (by positivity) (dvd_mul_left _ _) (dvd_refl _)⟩)
  have hd' := (hp.coprime_iff_not_dvd.mpr hnp).mul_dvd_of_dvd_of_dvd
    (dvd hp hg'.1) (dvd Nat.prime_two hg'.2)
  exact u (i+1+1) ((mem _ _).mpr (.inr ⟨_,le_rfl,
    le_antisymm hl' (Nat.le_of_dvd (by have := above (i+1+1); omega) hd')⟩))

-- For p dividing an odd target, use p times 2 to the power p times (B+2) minus one.
theorem covers {x : ℕ} (hx : 1 < x) : ∃ j, f j = x := by
  by_cases he : 2 ∣ x
  · exact covers_even hx he
  by_contra miss
  obtain ⟨B,h⟩ := barrier (by omega) miss hx.ne'
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hnp : ¬ p ∣ 2 := by
    intro hd
    have e := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
    exact he (e ▸ hpx)
  let t := p*(B+2)-1
  have ht : t+1 = p*(B+2) ∧ B < t := by
    have hle : B+2 ≤ p*(B+2) := Nat.le_mul_of_pos_left _ hp.pos
    unfold t; omega
  have ht0 : t ≠ 0 := by omega
  have hy : t < p*2^t :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hp.pos)
  have hd : 2 ∣ p*2^t := dvd_mul_of_dvd_right (dvd_pow_self _ ht0) _
  obtain ⟨j,hj⟩ := covers_even (by omega) hd
  have cop := (hp.coprime_iff_not_dvd.mpr hnp).pow_right t
  have hd' : p ∣ (p*2^t).divisors.card := by
    rw [cop.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two t,
      Finset.card_map,Finset.card_range,ht.1]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hle := h j (by
    rw [hj]
    exact ⟨common hp.one_lt (by omega) hpx (dvd_mul_right _ _),
      common hp.one_lt (by omega) hpx hd'⟩)
  omega

theorem first : a 1 = 1 := by simp [a,terms]

theorem permutation : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|i) hi
    · exact False.elim (by change 1 ≤ 0 at hi; omega)
    · exact first.ge
    · change 1 ≤ a (i+2)
      rw [lookup]
      exact (above i).le
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases i <;> cases j
        · rfl
        · rw [first,lookup] at eq
          exact False.elim ((above _).ne eq)
        · rw [first,lookup] at eq
          exact False.elim ((above _).ne' eq)
        · rw [lookup,lookup] at eq
          exact congrArg (fun n => n+2) (inj eq)
  · intro x hx
    change 1 ≤ x at hx
    by_cases e : x = 1
    · exact ⟨1,show 1 ≤ (1:ℕ) by decide,first.trans e.symm⟩
    obtain ⟨i,hi⟩ := covers (by omega : 1 < x)
    exact ⟨i+2,show 1 ≤ i+2 by omega,(lookup i).trans hi⟩

end DivisorWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a356431_c2.main := by
  exact DivisorWalk.permutation
