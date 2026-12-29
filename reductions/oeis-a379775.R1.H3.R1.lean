import OMAReductions.R_oeis_a379775_R1

-- Reduction oeis-a379775.R1.H3.R1 of step oeis-a379775.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a379775_R1_H3_R1

open OMA.S_oeis_a379775 Finset Filter
open scoped Classical Topology

/-- In the first n cubed transitions let f be the proportion with q dividing
the first candidate. Average the sum of log q over its distinct prime divisors
q at most n. This average reaches a fixed multiple of log(n+2) infinitely often. -/
def H1 : Prop :=
  let f (n q : ℕ) : ℝ :=
    (((range (n^3)).filter (fun i => q ∣ 2*a (i+1)-1)).card : ℝ) / (n:ℝ)^3
  ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ n ≥ B,
    c * Real.log ((n:ℝ)+2) ≤ ∑ q ∈ Nat.primesLE n, Real.log q * f n q

/-- The weighted second moment of the hit frequencies is eventually at most
a fixed multiple of log(n+2). Equivalently this controls shared prime
divisors of two first candidates, averaged over pairs of indices. -/
def H2 : Prop :=
  let f (n q : ℕ) : ℝ :=
    (((range (n^3)).filter (fun i => q ∣ 2*a (i+1)-1)).card : ℝ) / (n:ℝ)^3
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ q ∈ Nat.primesLE n, (q:ℝ) * Real.log q * f n q ^ 2) ≤ C * Real.log ((n:ℝ)+2)

lemma append (n : ℕ) : terms (n+1) = terms n ++ [a (n+2)] := by
  simp [terms, a]

lemma stage_iff (x n : ℕ) : x ∈ terms n ↔ ∃ i ≤ n, a (i+1) = x := by
  induction n with
  | zero =>
    simp [terms, a, eq_comm]
  | succ n ih =>
    rw [append,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨i,hi,eq⟩|rfl)
      · exact ⟨i,by omega,eq⟩
      exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨i,hi,eq⟩
      rcases (show i ≤ n ∨ i=n+1 by omega) with h|rfl
      · exact Or.inl ⟨i,h,eq⟩
      exact Or.inr eq.symm

lemma first {p x : ℕ} {S : Finset ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (hd : p ∣ 2*x-1) (h : p ∉ S) :
    OMA.S_oeis_a379775.next S x ≤ p ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let I := {k : ℕ | ∃ q, q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S}
  have hi : 0 ∈ I := by
    refine ⟨p,hp,?_,h⟩
    rw [pow_zero,one_mul,show 2*x-2+1=2*x-1 by omega]
    exact hd
  have e : sInf I = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hi)
  let Q := {q : ℕ | q.Prime ∧ q ∣ 2^(sInf I)*(2*x-2)+1 ∧ q ∉ S}
  have hq : p ∈ Q := by
    refine ⟨hp,?_,h⟩
    rw [e,pow_zero,one_mul,show 2*x-2+1=2*x-1 by omega]
    exact hd
  change sInf Q ≤ p ∧ sInf Q ∉ S
  exact ⟨Nat.sInf_le hq,(Nat.sInf_mem (show Q.Nonempty from ⟨p,hq⟩)).2.2⟩

-- A power of two congruent to 1 modulo x times the old odd entries
-- makes the candidate x times a cofactor coprime to all old primes.
lemma witness (S : Finset ℕ) {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ k q : ℕ, q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S := by
  let P := ∏ q ∈ S.filter Odd, q
  have co : Nat.Coprime 2 P := Nat.Coprime.prod_right
    (fun q h => Nat.coprime_two_left.mpr (mem_filter.mp h).2)
  have hpo : Odd P := Nat.coprime_two_left.mp co
  have hp : 0 < P := by obtain ⟨z,hz⟩ := hpo; omega
  have cc : Nat.Coprime 2 (x*P) := (Nat.coprime_two_left.mpr ho).mul_right co
  let e := (x*P).totient
  have he : 0 < e := Nat.totient_pos.mpr (by positivity)
  have h2 : 1 < 2^e := Nat.one_lt_pow he.ne' (by decide)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h2.le).mp (Nat.ModEq.pow_totient cc).symm
  have ht' : 2^e = x*P*t+1 := by omega
  have tp : 0 < t := by
    by_contra! hu
    rw [show t=0 by omega,mul_zero] at ht'
    omega
  let y := P*t*(x-1)+1
  have hy : 1 < y := by
    have : 0 < P*t*(x-1) := by
      have : 0 < x-1 := by omega
      positivity
    unfold y
    omega
  have eq : 2^(e-1)*(2*x-2)+1 = x*y := by
    have a : 2^(e-1)*2 = 2^e := by rw [← pow_succ,Nat.sub_add_cancel he]
    rw [show 2*x-2 = 2*(x-1) by omega, ← mul_assoc,a,ht']
    unfold y
    set m := x-1
    have h : x = m+1 := by omega
    rw [h]
    ring
  obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd hy.ne'
  refine ⟨e-1,q,hq,by rw [eq]; exact dvd_mul_of_dvd_right hqy x,?_⟩
  intro hqS
  have hd : q ∣ P*t*(x-1) := by
    by_cases eq2 : q=2
    · subst q
      obtain ⟨z,hz⟩ := ho
      exact dvd_mul_of_dvd_right ⟨z,by omega⟩ _
    have hP : q ∣ P := dvd_prod_of_mem id (mem_filter.mpr ⟨hqS,hq.odd_of_ne_two eq2⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP _) _
  exact hq.not_dvd_one ((Nat.dvd_add_right hd).mp hqy)

lemma spec {x : ℕ} {S : Finset ℕ}
    (w : ∃ k q : ℕ, q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S) :
    (OMA.S_oeis_a379775.next S x).Prime ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let T := {k : ℕ | ∃ q : ℕ, q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S}
  have ht := Nat.sInf_mem (show T.Nonempty from w)
  let Q := {q : ℕ | q.Prime ∧ q ∣ 2^(sInf T)*(2*x-2)+1 ∧ q ∉ S}
  have hp := Nat.sInf_mem (show Q.Nonempty from ht)
  exact ⟨hp.1,hp.2.2⟩

-- The two nested minima really are attained at every transition.
lemma props (i : ℕ) : (a (i+1)).Prime ∧ ∀ j < i, a (j+1) ≠ a (i+1) := by
  induction i with
  | zero =>
    exact ⟨show Nat.Prime 2 by decide,fun j hj => by omega⟩
  | succ i ih =>
    have w : ∃ k q : ℕ, q.Prime ∧ q ∣ 2^k*(2*a (i+1)-2)+1 ∧ q ∉ (terms i).toFinset := by
      by_cases h : i = 0
      · subst i
        refine ⟨0,3,by decide,?_,?_⟩
        · change 3 ∣ 2^0*(2*(2:ℕ)-2)+1
          decide
        simp [terms]
      have h2 : a (i+1) ≠ 2 := (ih.2 0 (by omega)).symm
      exact witness _ ih.1.one_lt (ih.1.odd_of_ne_two h2)
    have hn := spec w
    have e : a (i+2) = OMA.S_oeis_a379775.next (terms i).toFinset (a (i+1)) := by
      simp [a, terms]
    rw [← e,List.mem_toFinset,stage_iff] at hn
    exact ⟨hn.1,fun j hj eq => hn.2 ⟨j,by omega,eq⟩⟩

lemma inj : Function.Injective (fun i : ℕ => a (i+1)) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((props j).2 i h e).elim
  · exact h
  exact ((props i).2 j h e.symm).elim

lemma squeeze {M ε V A B : ℝ} (he : 0 < ε)
    (hm : 4/ε+1 < M) (hb : B < ε/2) (hc : (A-B)*M^2 ≤ V) (hv : V < M+1) :
    A < ε := by
  have hm' : 1 < M := by linarith [show 0 < 4/ε by positivity]
  have h₁ : 4 < M*ε := (div_lt_iff₀ he).mp (by linarith)
  by_contra! hh
  have h₂ := mul_lt_mul_of_pos_right h₁ (show 0 < M by linarith)
  have h₃ := mul_lt_mul_of_pos_right (show ε/2 < A-B by linarith) (sq_pos_of_pos (show 0 < M by linarith))
  linarith only [h₂,h₃,hc,hv,hm']

lemma weighted_square {p r t : ℝ} (hp : 0 < p) (hl : 0 ≤ Real.log p) :
    2*t * (Real.log p * r) ≤ t^2 * (p * Real.log p * r^2) + Real.log p / p := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  nlinarith only [mul_nonneg hl (sq_nonneg (p*t*r-1))]

lemma gap {c C t D A J K W : ℝ}
    (ht : 0 < t) (he : t*C = c) (hd : D < c/4) (ha : A < t*c/2)
    (hj : c ≤ J) (hk : K ≤ C) (hw : W ≤ A) (hf : 2*t * J ≤ t^2 * K + W + 2*t*D) :
    False := by
  have h₁ := mul_le_mul_of_nonneg_left hj ht.le
  have h₂ := mul_le_mul_of_nonneg_left hk (sq_nonneg t)
  have h₃ := mul_lt_mul_of_pos_left hd ht
  have h₄ := congrArg (fun x => t*x) he
  linarith only [h₁,h₂,h₃,h₄,hf,hw,ha]

open ArithmeticFunction ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_oeis_a379775_R1.H3 := by
  intro hl hu
  -- An omitted prime forces every sufficiently large prime in its
  -- forbidden class to be omitted too.
  let seen (p : ℕ) := ∃ i, a (i+1) = p

  have forced {p x : ℕ} (hp : p.Prime) (hx : x.Prime) (hd : p ∣ 2*x-1)
      (hh : ¬seen p) {i : ℕ} (hi : a (i+1) = x) :
      a (i+2) ≤ p ∧ a (i+2) ∉ terms i := by
    have absent : p ∉ (terms i).toFinset := by
      rw [List.mem_toFinset,stage_iff]
      exact fun ⟨j,_,hj⟩ => hh ⟨j,hj⟩
    obtain ⟨e,h⟩ := first hp hx.one_lt.le hd absent
    have ne : a (i+2) = OMA.S_oeis_a379775.next (terms i).toFinset x := by
      rw [← hi]
      simp [a, terms]
    rw [ne]
    exact ⟨e,by simpa only [List.mem_toFinset] using h⟩

  have settled (p : ℕ) :
      ∀ᶠ n : ℕ in atTop, ∀ q ∈ range (p+1), seen q → q ∈ terms n := by
    rw [eventually_all_finset]
    intro q _
    by_cases hq : seen q
    · obtain ⟨i,hi⟩ := hq
      filter_upwards [eventually_ge_atTop i] with n hn _
      exact (stage_iff q n).mpr ⟨i,hn,hi⟩
    exact Eventually.of_forall fun _ h => (hq h).elim

  have cascade {p : ℕ} (hp : p.Prime) (h : ¬seen p) :
      ∀ᶠ x : ℕ in atTop, x.Prime → p ∣ 2*x-1 → ¬seen x := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (settled p)
    filter_upwards [eventually_gt_atTop ((range N).sup (fun i => a (i+1)))] with x hx hprime hd
    rintro ⟨i,hi⟩
    have hNi : N ≤ i := by
      by_contra! hlt
      have he := Finset.le_sup (f := fun i => a (i+1)) (mem_range.mpr hlt)
      exact hx.not_ge (hi ▸ he)
    obtain ⟨h₁,h₂⟩ := forced hp hprime hd h hi
    exact h₂ (hN i hNi _ (mem_range.mpr (by omega : a (i+2) < p+1)) ⟨i+1,rfl⟩)

  have avoid (F : Finset ℕ) (hF : ∀ q ∈ F, Nat.Prime q ∧ ¬seen q) :
      ∀ᶠ x : ℕ in atTop, x.Prime → seen x → ∀ q ∈ F, ¬q ∣ 2*x-1 := by
    have e : ∀ᶠ x : ℕ in atTop, ∀ q ∈ F, x.Prime → q ∣ 2*x-1 → ¬seen x :=
      (eventually_all_finset F).mpr fun q h => cascade (hF q h).1 (hF q h).2
    filter_upwards [e] with x hx hp hs q hq hd
    exact hx q hq hp hd hs

  -- Average over integers with Dirichlet weights at exponent 1 + d n.
  let d (n : ℕ) := (Real.log ((n:ℝ)+2))⁻¹

  have dpos (n : ℕ) : 0 < d n :=
    inv_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

  have dlim : Tendsto d atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        tendsto_natCast_atTop_atTop
    exact (Real.tendsto_log_atTop.comp t).inv_tendsto_atTop

  let v (n x : ℕ) := d n * (vonMangoldt x / (x:ℝ) ^ (1 + d n))

  have vnn (n x : ℕ) : 0 ≤ v n x :=
    mul_nonneg (dpos n).le (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _))

  have vsum (n : ℕ) : Summable (v n) := by
    have hn : 1 < ((1 + d n : ℝ) : ℂ).re := by simpa using dpos n
    have hs := LSeriesSummable_vonMangoldt hn
    apply Summable.mul_left
    apply Complex.summable_ofReal.mp
    refine hs.congr ?_
    intro x
    rw [LSeries.term_of_ne_zero' (by intro e; rw [e] at hn; norm_num at hn)]
    simp only [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg x),
      Complex.ofReal_natCast]

  -- Subtract the pole of the L-series in each reduced residue class.
  let mass {m : ℕ} (a : ZMod m) (n : ℕ) :=
    ∑' x : ℕ, d n * (residueClass a x / (x:ℝ) ^ (1 + d n))

  have pole {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
      Tendsto (mass a) atTop (𝓝 ((m.totient:ℝ)⁻¹)) := by
    let s (n : ℕ) := ((1+d n:ℝ):ℂ)
    have hg (n : ℕ) : 1 < (s n).re := by simpa [s] using dpos n
    have t : Tendsto s atTop (𝓝 1) := by
      simpa only [zero_add,add_zero,Complex.ofReal_one] using
        (tendsto_ofReal_iff.mpr (tendsto_const_nhds (x:=(1:ℝ)) |>.add dlim))
    have ht := (continuousOn_LFunctionResidueClassAux a 1 (show (1:ℂ) ∈ {z : ℂ | 1 ≤ z.re} by simp)).tendsto
    have h := ht.comp (tendsto_nhdsWithin_iff.mpr ⟨t, Eventually.of_forall fun n => (hg n).le⟩)
    have hd := tendsto_ofReal_iff.mpr dlim
    have h' := (hd.mul h).add_const ((m.totient:ℂ)⁻¹)
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at h'
    apply tendsto_ofReal_iff.mp
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    apply h'.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only [Function.comp_apply]
    rw [eqOn_LFunctionResidueClassAux ha (show s n ∈ {z : ℂ | 1 < z.re} from hg n)]
    have e : s n - 1 = (d n:ℂ) := by simp [s]
    have hn : (d n:ℂ) ≠ 0 := by exact_mod_cast (dpos n).ne'
    have ne : s n ≠ 0 := by
      intro he
      have := hg n
      rw [he] at this
      norm_num at this
    dsimp only
    rw [e,mul_sub,mul_div_cancel₀ _ hn,sub_add_cancel]
    unfold mass LSeries
    rw [tsum_mul_left,Complex.ofReal_mul,Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro x
    rw [LSeries.term_of_ne_zero' ne]
    simp only [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg x), Complex.ofReal_natCast, s]

  let dens (m : ℕ) := (m.totient:ℝ)⁻¹

  let hit (m x : ℕ) : ℝ := if m ∣ 2*x-1 then 1 else 0

  -- The condition m ∣ 2*x-1 selects the inverse of 2 modulo odd m.
  have eqhit {m : ℕ} (hm : Odd m) :
      ∃ a : ZMod m, IsUnit a ∧ ∀ x : ℕ, residueClass a x = vonMangoldt x * hit m x := by
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hm)
    refine ⟨↑u⁻¹,(u⁻¹).isUnit,?_⟩
    intro x
    rcases eq_or_ne x 0 with rfl|hx
    · simp [residueClass_apply_zero]
    have he : (x:ZMod m) = ↑u⁻¹ ↔ m ∣ 2*x-1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ 2*x), Nat.cast_one,
        sub_eq_zero,Nat.cast_mul]
      change _ ↔ (u:ZMod m) * (x:ZMod m) = 1
      constructor
      · rintro he
        rw [he,Units.mul_inv]
      intro e
      rw [← one_mul (x:ZMod m), ← Units.inv_mul u,mul_assoc,e,mul_one]
    simp only [residueClass,Set.indicator,Set.mem_ofPred_eq,he,hit]
    split <;> simp

  let freq (m n : ℕ) := ∑' x : ℕ, v n x * hit m x

  have freq_lim (m : ℕ) (hm : Odd m) : Tendsto (freq m) atTop (𝓝 (dens m)) := by
    have : NeZero m := ⟨by obtain ⟨r,h⟩ := hm; omega⟩
    obtain ⟨a,ha,e⟩ := eqhit hm
    apply (pole ha).congr'
    refine Eventually.of_forall fun n => tsum_congr fun x => ?_
    rw [e]
    unfold v
    ring

  have vsplit (n : ℕ) {x : ℕ} (hx : 0 < x) :
      v n x = (d n * vonMangoldt x / Real.exp (Real.log x * d n)) / x := by
    have h : 0 < (x:ℝ) := by positivity
    unfold v
    rw [Real.rpow_add h,Real.rpow_one,Real.rpow_def_of_pos h]
    ring

  have vlim (x : ℕ) : Tendsto (fun n => v n x) atTop (𝓝 0) := by
    rcases eq_or_ne x 0 with rfl|h
    · simp [v]
    simp_rw [vsplit _ (Nat.pos_of_ne_zero h)]
    simpa using (((dlim.mul_const (vonMangoldt x)).div
      (Real.continuous_exp.continuousAt.tendsto.comp (dlim.const_mul (Real.log x)))
      (Real.exp_pos _).ne').div_const (x:ℝ))

  have vle (n x : ℕ) : v n x ≤ 1/(x:ℝ) := by
    rcases eq_or_ne x 0 with rfl|h
    · simp [v]
    rw [vsplit n (Nat.pos_of_ne_zero h)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (Real.exp_pos _),one_mul]
    exact (mul_le_mul_of_nonneg_left vonMangoldt_le_log (dpos n).le).trans
      (by rw [mul_comm]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

  have vp (n : ℕ) (hn : d n ≤ 1) (x : ℕ) : v n x ≤ vonMangoldt x / x := by
    rcases eq_or_ne x 0 with rfl|h
    · simp [v]
    rw [vsplit n (Nat.pos_of_ne_zero h)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (Real.exp_pos _)]
    have he : 1 ≤ Real.exp (Real.log x * d n) := Real.one_le_exp
      (mul_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h))) (dpos n).le)
    exact (mul_le_of_le_one_left vonMangoldt_nonneg hn).trans (le_mul_of_one_le_right vonMangoldt_nonneg he)

  have positive {m : ℕ} (hm : 0 < m) : 0 < dens m := by
    exact inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hm))

  -- Otherwise dominated convergence would annihilate the positive limit.
  -- Higher prime powers have summable weights at exponent one.
  have unbounded {m : ℕ} (hm : Odd m) (B : ℕ) (K : ℝ) :
      ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ m ∣ 2*q-1 ∧ B ≤ q) ∧ K < ∑ q ∈ F, dens q := by
    obtain ⟨a,_,e⟩ := eqhit hm
    let P (q : ℕ) := q.Prime ∧ m ∣ 2*q-1 ∧ B ≤ q
    let g (x : ℕ) := if P x then dens x else 0
    let j (x : ℕ) := if x < B then 1/(x:ℝ) else 0
    let u (x : ℕ) := (if Nat.Prime x then 0 else residueClass a x) / (x:ℝ)
    have hg (x : ℕ) : 0 ≤ g x := by unfold g dens; split <;> positivity
    have hj (x : ℕ) : 0 ≤ j x := by unfold j; split <;> positivity
    have hu (x : ℕ) : 0 ≤ u x := by
      apply div_nonneg _ (by positivity)
      split
      · exact le_rfl
      exact residueClass_nonneg _ _
    by_contra! bad
    have sg : Summable g := by
      apply summable_of_sum_range_le hg (c := K)
      intro n
      unfold g
      rw [← sum_filter]
      exact bad _ fun q hq => (mem_filter.mp hq).2
    have sj : Summable j := summable_of_ne_finset_zero (s := range B)
      fun x hx => if_neg (mt mem_range.mpr hx)
    have su : Summable u := summable_residueClass_non_primes_div a
    have hbound : ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, ‖v n x * hit m x‖ ≤ (g x + j x) + u x := by
      filter_upwards [dlim.eventually_lt_const zero_lt_one] with n hn x
      have hx := vnn n x
      by_cases hd : m ∣ 2*x-1
      · rw [show hit m x = 1 by simp [hit,hd],mul_one,Real.norm_of_nonneg hx]
        by_cases hp : Nat.Prime x
        · by_cases hb : B ≤ x
          · have hl : 1/(x:ℝ) ≤ g x := by
              unfold g
              rw [if_pos (show P x from ⟨hp,hd,hb⟩)]
              unfold dens
              rw [← one_div]
              exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.totient_pos.mpr hp.pos))
                (by exact_mod_cast Nat.totient_le x)
            linarith only [hl,vle n x,hj x,hu x]
          have he : j x = 1/(x:ℝ) := if_pos (lt_of_not_ge hb)
          linarith only [he,vle n x,hg x,hu x]
        have he : u x = vonMangoldt x / x := by simp [u,hp,e,hit,hd]
        linarith only [he,vp n hn.le x,hg x,hj x]
      rw [show hit m x = 0 by simp [hit,hd],mul_zero,norm_zero]
      exact add_nonneg (add_nonneg (hg x) (hj x)) (hu x)
    have t := tendsto_tsum_of_dominated_convergence
      (f := fun n x => v n x * hit m x) (g := fun _ => (0:ℝ)) ((sg.add sj).add su)
      (fun x => by simpa using (vlim x).mul_const (hit m x)) hbound
    have ht : Tendsto (freq m) atTop (𝓝 0) := by
      rw [tsum_zero] at t
      exact t
    have hm' : 0 < m := by obtain ⟨r,h⟩ := hm; omega
    exact (positive hm').ne' (tendsto_nhds_unique (freq_lim m hm) ht)

  -- Distinct prime conditions are independent in the limiting mean.
  have joint (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (x : ℕ) :
      hit q x * hit r x = hit (if q = r then q else q*r) x := by
    by_cases e : q = r
    · subst r
      simp only [if_true,hit]
      split <;> norm_num
    have he : q*r ∣ 2*x-1 ↔ q ∣ 2*x-1 ∧ r ∣ 2*x-1 :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right q r) h,dvd_trans (dvd_mul_left r q) h⟩,
        fun h => (Nat.coprime_primes hq hr |>.mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [if_neg e]
    unfold hit
    simp only [he]
    split_ifs <;> first | norm_num; done | tauto

  let centered (q x : ℕ) : ℝ := hit q x - dens q

  let diagonal (q r : ℕ) : ℝ :=
    if q=r then dens q - dens q ^ 2 else 0

  let cov (q r n : ℕ) :=
    freq (if q=r then q else q*r) n - freq q n * dens r -
      freq r n * dens q + freq 1 n * (dens q * dens r)

  have hsum (q n : ℕ) : HasSum (fun x => v n x * hit q x) (freq q n) := by
    refine (Summable.of_nonneg_of_le ?_ ?_ (vsum n)).hasSum
    · intro x
      unfold hit
      split <;> simp [vnn]
    · intro x
      unfold hit
      split <;> simp [vnn]

  have covsum {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (n : ℕ) :
      HasSum (fun x => v n x * (centered q x * centered r x)) (cov q r n) := by
    refine ((((hsum (if q=r then q else q*r) n).sub ((hsum q n).mul_right (dens r))).sub
      ((hsum r n).mul_right (dens q))).add ((hsum 1 n).mul_right (dens q * dens r))).congr_fun ?_
    intro x
    simp only [← joint q r hq hr,centered,show hit 1 x = 1 by simp [hit]]
    ring

  have independent {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
      (oq : Odd q) (orr : Odd r) :
      Tendsto (cov q r) atTop (𝓝 (diagonal q r)) := by
    let m := if q=r then q else q*r
    have om : Odd m := by unfold m; split; exact oq; exact oq.mul orr
    have hv : dens m - dens q * dens r - dens r * dens q + dens q * dens r = diagonal q r := by
      unfold m diagonal
      split
      · next e => subst r; ring
      · next e =>
        have hd : dens (q*r) = dens q * dens r := by
          unfold dens
          rw [Nat.totient_mul ((Nat.coprime_primes hq hr).mpr e),Nat.cast_mul]
          simp [mul_comm]
        rw [hd]
        ring
    have t := (((freq_lim m om).sub ((freq_lim q oq).mul_const (dens r))).sub
      ((freq_lim r orr).mul_const (dens q))).add
        ((freq_lim 1 odd_one).mul_const (dens q * dens r))
    rw [show dens 1 = 1 by simp [dens],one_mul,hv] at t
    exact t

  -- The limiting second moment is bounded by the sum of the densities.
  let scatter (F : Finset ℕ) (x : ℕ) := (∑ q ∈ F, centered q x)^2

  let total (F : Finset ℕ) (n : ℕ) := ∑ q ∈ F, ∑ r ∈ F, cov q r n

  have spsum (F : Finset ℕ) (hf : ∀ q ∈ F, Nat.Prime q) (n : ℕ) :
      HasSum (fun x => v n x * scatter F x) (total F n) := by
    have h : HasSum (fun x => ∑ q ∈ F, ∑ r ∈ F,
        v n x * (centered q x * centered r x)) (total F n) := by
      unfold total
      apply hasSum_sum
      intro q hq
      apply hasSum_sum
      intro r hr
      exact covsum (hf q hq) (hf r hr) n
    refine h.congr_fun ?_
    intro x
    unfold scatter
    rw [sq,sum_mul]
    simp only [mul_sum]

  have variance (F : Finset ℕ) (hf : ∀ q ∈ F, Nat.Prime q ∧ Odd q) :
      ∀ᶠ n : ℕ in atTop, total F n < (∑ q ∈ F, dens q)+1 := by
    have t : Tendsto (total F) atTop (𝓝 (∑ q ∈ F, ∑ r ∈ F, diagonal q r)) := by
      unfold total
      apply tendsto_finsetSum
      intro q hq
      apply tendsto_finsetSum
      intro r hr
      exact independent (hf q hq).1 (hf r hr).1 (hf q hq).2 (hf r hr).2
    have hd : ∑ q ∈ F, ∑ r ∈ F, diagonal q r ≤ ∑ q ∈ F, dens q := by
      refine sum_le_sum fun q hq => ?_
      simp only [diagonal, sum_ite_eq, if_pos hq]
      exact sub_le_self _ (sq_nonneg _)
    exact t.eventually_lt_const (hd.trans_lt (lt_add_one _))

  have vanished (F : Finset ℕ) {x : ℕ}
      (h : ∀ q ∈ F, ¬q ∣ 2*x-1) : scatter F x = (∑ q ∈ F, dens q)^2 := by
    have e : ∑ q ∈ F, centered q x = -∑ q ∈ F, dens q := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun q hq => by simp [centered,hit,h q hq])
    unfold scatter
    rw [e,neg_sq]

  -- A single omission supplies a finite family of arbitrarily large mass.
  have extract {p : ℕ} (hp : p.Prime) (h : ¬seen p) (K : ℝ) :
      ∃ F : Finset ℕ, (∀ q ∈ F, Nat.Prime q ∧ Odd q ∧ ¬seen q) ∧ K < ∑ q ∈ F, dens q := by
    obtain ⟨B,hB⟩ := eventually_atTop.mp (cascade hp h)
    have op : Odd p := hp.odd_of_ne_two (by rintro rfl; exact h ⟨0,rfl⟩)
    obtain ⟨F,hF,hm⟩ := unbounded op (B+3) K
    refine ⟨F,?_,hm⟩
    intro q hq
    obtain ⟨h₁,h₂,h₃⟩ := hF q hq
    exact ⟨h₁,h₁.odd_of_ne_two (by omega),hB q (by omega) h₁ h₂⟩

  -- Outside a fixed finite set each visited value contributes the full
  -- square of that mass.
  let active (n : ℕ) := ∑ x ∈ (Nat.primesLE n).filter seen, v n x

  have charge (F : Finset ℕ) (hf : ∀ q ∈ F, Nat.Prime q ∧ ¬seen q) :
      ∃ B : ℕ, ∀ n : ℕ, (active n - ∑ x ∈ range B, v n x) * (∑ q ∈ F, dens q)^2 ≤
        total F n := by
    obtain ⟨B,hB⟩ := eventually_atTop.mp (avoid F hf)
    refine ⟨B,?_⟩
    intro n
    let A := (Nat.primesLE n).filter seen
    let T := A.filter (fun x => B ≤ x)
    have hsum : ∑ x ∈ A, v n x = active n := rfl
    have le : active n - ∑ x ∈ range B, v n x ≤ ∑ x ∈ T, v n x := by
      rw [sub_le_iff_le_add,← hsum,← sum_filter_add_sum_filter_not A (fun x => B ≤ x)]
      apply add_le_add le_rfl
      apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => vnn n x)
      intro x hx
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hx).2)
    have h := spsum F (fun q hq => (hf q hq).1) n
    calc
      _ ≤ (∑ x ∈ T, v n x) * (∑ q ∈ F, dens q)^2 := mul_le_mul_of_nonneg_right le (sq_nonneg _)
      _ = ∑ x ∈ T, v n x * scatter F x := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro x hx
        obtain ⟨hx,hge⟩ := mem_filter.mp hx
        obtain ⟨hp,hs⟩ := mem_filter.mp hx
        rw [vanished F (hB _ hge (Nat.mem_primesLE.mp hp).2 hs)]
      _ ≤ _ := by
        rw [← h.tsum_eq]
        exact h.summable.sum_le_tsum _ fun x _ => mul_nonneg (vnn n x) (sq_nonneg _)

  have sparse {p : ℕ} (hp : p.Prime) (h : ¬seen p) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, active n < ε := by
    obtain ⟨F,hf,hm⟩ := extract hp h (4/ε+1)
    obtain ⟨B,hB⟩ := charge F (fun q hq => ⟨(hf q hq).1,(hf q hq).2.2⟩)
    have hv := variance F (fun q hq => ⟨(hf q hq).1,(hf q hq).2.1⟩)
    have ht : Tendsto (fun n => ∑ x ∈ range B, v n x) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using
        (tendsto_finsetSum (range B) (f := fun x n => v n x) (a := fun _ => (0:ℝ)) (fun x _ => vlim x))
    filter_upwards [hv,ht.eventually_lt_const (half_pos he)] with n hn hb
    exact squeeze he hm hb (hB n) hn

  -- Remove the damping factor on primes up to n.
  have point {n x : ℕ} (hx : x ∈ Nat.primesLE n) :
      d n * (Real.log x / x) ≤ Real.exp 1 * v n x := by
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hx
    have hx' : 0 < (x:ℝ) := by exact_mod_cast hp.pos
    have h₁ : Real.log x * d n ≤ 1 := by
      unfold d
      rw [← div_eq_mul_inv,div_le_iff₀ (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 < (n:ℝ)+2)),one_mul]
      exact Real.log_le_log hx' ((show (x:ℝ) ≤ n by exact_mod_cast hle).trans (le_add_of_nonneg_right (by norm_num)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) (vnn n x))
    rw [vsplit n hp.pos,vonMangoldt_apply_prime hp, ← mul_div_assoc,
      ← mul_div_assoc, mul_div_cancel₀ _ (Real.exp_pos _).ne']

  have visited (n : ℕ) :
      d n * (∑ x ∈ (Nat.primesLE n).filter seen, Real.log x / x) ≤ Real.exp 1 * active n := by
    unfold active
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun x hx => point (mem_filter.mp hx).1

  -- Now count divisibilities on the first n cubed indices.
  let trials (n q : ℕ) :=
    (range (n^3)).filter (fun i => q ∣ 2*a (i+1)-1)

  let rate (n q : ℕ) : ℝ := ((trials n q).card : ℝ) / (n:ℝ)^3

  -- A hit on an omitted prime forces a distinct, smaller successor.
  have few (n : ℕ) {q : ℕ} (hp : q.Prime) (h : ¬seen q) :
      (trials n q).card ≤ q := by
    have hs : Set.MapsTo (fun i => a (i+2)) (trials n q) (range q) := by
      intro i hi
      have he := (forced hp (props i).1 (mem_filter.mp hi).2 h (i:=i) rfl).1
      have ne : a (i+2) ≠ q := fun eq => h ⟨i+1,eq⟩
      exact mem_range.mpr (lt_of_le_of_ne he ne)
    have hneq : Function.Injective (fun i => a (i+2)) := by
      intro i j h
      have : i+1 = j+1 := @inj (i+1) (j+1) h
      omega
    simpa using card_le_card_of_injOn _ hs hneq.injOn

  have rare {n q : ℕ} (hn : 0 < n) (hq : q ∈ Nat.primesLE n) (h : ¬seen q) :
      Real.log q * rate n q ≤ 1/(n:ℝ) := by
    obtain ⟨hqn,hp⟩ := Nat.mem_primesLE.mp hq
    have hl : Real.log q ≤ (n:ℝ) := by
      have hq' : (q:ℝ) ≤ n := by exact_mod_cast hqn
      linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos : 0 < (q:ℝ))]
    have ht : ((trials n q).card:ℝ) ≤ (n:ℝ) := by exact_mod_cast (few n hp h).trans hqn
    unfold rate
    rw [← mul_div_assoc]
    calc
      _ ≤ ((n:ℝ) * n) / (n:ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul hl ht (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp

  let firstMoment (n : ℕ) := ∑ q ∈ Nat.primesLE n, Real.log q * rate n q

  let secondMoment (n : ℕ) := ∑ q ∈ Nat.primesLE n, (q:ℝ) * Real.log q * rate n q ^ 2

  -- Charge missing primes at most 1/n each, then use a square
  -- inequality on the visited primes.
  have transfer {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
      2*t * firstMoment n ≤ t^2 * secondMoment n +
        (∑ x ∈ (Nat.primesLE n).filter seen, Real.log x / x) + 2*t := by
    have hcard : (Nat.primesLE n).card ≤ n := by
      have hs : Nat.primesLE n ⊆ Icc 1 n := by
        intro q hq
        obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp hq
        exact mem_Icc.mpr ⟨hp.pos,le⟩
      simpa using card_le_card hs
    have hu : (∑ _q ∈ Nat.primesLE n, 2*t * (1/(n:ℝ))) ≤ 2*t := by
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (show ((Nat.primesLE n).card:ℝ) ≤ n by exact_mod_cast hcard) (by positivity))
      apply le_of_eq
      field_simp
    refine le_trans ?_ (add_le_add le_rfl hu)
    unfold firstMoment secondMoment
    rw [mul_sum,mul_sum,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum ?_
    intro q hq
    have hp := (Nat.mem_primesLE.mp hq).2
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    by_cases e : seen q
    · rw [if_pos e]
      exact (weighted_square (by exact_mod_cast hp.pos : 0 < (q:ℝ)) hlog).trans
        (le_add_of_nonneg_right (by positivity))
    rw [if_neg e]
    exact (mul_le_mul_of_nonneg_left (rare hn hq e) (by positivity : 0 ≤ 2*t)).trans
      (le_add_of_nonneg_left (by positivity))

  obtain ⟨c,hc,hl⟩ := hl
  obtain ⟨C,hC,hu⟩ := hu
  change ∀ B : ℕ, ∃ n ≥ B, c * Real.log ((n:ℝ)+2) ≤ firstMoment n at hl
  change ∀ᶠ n : ℕ in atTop, secondMoment n ≤ C * Real.log ((n:ℝ)+2) at hu
  intro p hp
  change Nat.Prime p at hp
  suffices seen p by
    obtain ⟨i,hi⟩ := this
    exact ⟨i+1,Nat.succ_pos i,hi⟩
  by_contra h
  let t := c/C
  have ht : 0 < t := div_pos hc hC
  have h₁ := sparse hp h (div_pos (show 0 < t*c/2 by positivity) (Real.exp_pos 1))
  have h₂ := dlim.eventually_lt_const (show 0 < c/4 by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hu.and (h₁.and (h₂.and (eventually_gt_atTop 0))))
  obtain ⟨n,hn,he⟩ := hl B
  obtain ⟨hk,ha,hd,hn'⟩ := hB n hn
  have hl' : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hd' := (dpos n).le
  have e (x : ℝ) : d n * (x * Real.log ((n:ℝ)+2)) = x := by
    unfold d
    field_simp
  have hj := mul_le_mul_of_nonneg_left he hd'
  have hv := mul_le_mul_of_nonneg_left hk hd'
  rw [e] at hj hv
  have hz := (lt_div_iff₀ (Real.exp_pos 1)).mp ha
  rw [mul_comm (active n)] at hz
  apply gap ht (div_mul_cancel₀ c hC.ne') hd hz hj hv (visited n)
  have htr := mul_le_mul_of_nonneg_left (transfer hn' ht) hd'
  linarith only [htr]

end OMA.R_oeis_a379775_R1_H3_R1
