import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-!
Take the first 4m internal positions at length 12m. Keep deletions whose
least prime divisor exceeds b^(4m). The window has width less than this
cutoff, so survivors are pairwise coprime. A survivor has at most two
prime factors counted with multiplicity. A composite contributes exactly
one distinct prime below the square-root cutoff for the whole row, even
if it is a square. Thus counting distinct prime divisors of one product
counts the composite survivors exactly.

The two remaining estimates compare counts on either side of b^(5m).
They are open. The progression removes all fixed small-prime obstructions.
-/

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2

open Finset OMA.S_mo_516812 OMA.NearRepunit

private lemma upper (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : R n b < b^n := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    have step : R (n+1) b = R n b + b^n := by simp [R, sum_range_succ]
    rw [step, pow_succ]
    have := Nat.mul_le_mul_left (b^n) hb
    omega

private lemma interval {b m k : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hk : k ∈ Icc 1 (4*m)) :
    1 < R (12*m) b - b^k ∧ b^k ≤ b^(4*m) ∧ b^k ≤ R (12*m) b := by
  obtain ⟨_,h⟩ := mem_Icc.mp hk
  have high := last_power_le (b := b) (n := 12*m) (k := k) (by omega) (by omega)
  have lo : b^1 ≤ b^(12*m-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at lo
  exact ⟨by omega, Nat.pow_le_pow_right (by omega) h, by omega⟩

/-- Two offsets smaller than the same prime cannot be congruent
unless they agree. -/
private lemma one_position {b n i j p : ℕ} (hb : 2 ≤ b)
    (hi : b^i ≤ R n b) (hj : b^j ≤ R n b) (li : b^i < p) (lj : b^j < p)
    (di : p ∣ R n b - b^i) (dj : p ∣ R n b - b^j) : i = j := by
  have ei := (Nat.modEq_iff_dvd' hi).mpr di
  have ej := (Nat.modEq_iff_dvd' hj).mpr dj
  have e : b^i % p = b^j % p := ei.trans ej.symm
  rw [Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] at e
  exact (pow_right_strictMono₀ (show 1 < b by omega)).injective e

/-- A small prime in the product must be the smaller factor of a
composite. The small gap from N to W lets all positions share W. -/
private lemma identify {W N C p : ℕ} (hn : 1 < N) (gap : W ≤ N+C)
    (size : N < C^3) (rough : C < N.minFac)
    (hp : p.Prime) (dv : p ∣ N) (sq : p^2 ≤ W) :
    ¬N.Prime ∧ N.minFac = p := by
  have hmin := Nat.minFac_le_of_dvd hp.two_le dv
  have big : C < p := rough.trans_le hmin
  obtain ⟨q,eq⟩ := dv
  have pq : p ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show q+1 ≤ p from h)
    rw [mul_add,mul_one] at this
    rw [pow_two] at sq
    omega
  have qpos := hp.one_lt.trans_le pq
  have primeQ : q.Prime := by
    by_contra bad
    have low := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans (show q ∣ N by rw [eq]; exact dvd_mul_left _ _))
    have cq : C^2 ≤ q := (Nat.pow_le_pow_left (rough.trans_le low).le 2).trans
      (Nat.minFac_sq_le_self (by omega) bad)
    exact (not_le_of_gt size) (by
      rw [eq, pow_succ, mul_comm (C^2)]
      exact Nat.mul_le_mul big.le cq)
  constructor
  · rw [eq]
    exact Nat.not_prime_mul hp.ne_one primeQ.ne_one
  · have pm := Nat.minFac_prime (by omega : N ≠ 1)
    have hdiv := Nat.minFac_dvd N
    have hx : N.minFac ∣ p*q := hdiv.trans (dvd_of_eq eq)
    rcases pm.dvd_mul.mp hx with e | e
    · exact (Nat.prime_dvd_prime_iff_eq pm hp).mp e
    · have h := (Nat.prime_dvd_prime_iff_eq pm primeQ).mp e
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-516812.R2.H1.R1.lean (via LTS Wiki)
-- Adapted from the presieve lemma. We also exclude common prime divisors
-- at any two internal positions whose difference divides the length.
private lemma obstruction {b n k p : ℕ} (hb : 2 ≤ b) (hd : b-1 ∣ n)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p.Prime) (dv : p ∣ R n b - b^k) :
    (b : ZMod p) ≠ 0 ∧ (b : ZMod p)^n ≠ 1 ∧
    (R n b : ZMod p) = (b : ZMod p)^k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sub : b^k ≤ R n b :=
    single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hkn)
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_sub sub, Nat.cast_pow, sub_eq_zero] at e
  have hs : (R n b : ZMod p) = ∑ i ∈ range n, (b : ZMod p)^i := by simp [R]
  have mul := geom_sum_mul (b : ZMod p) n
  rw [← hs, e] at mul
  have hz : (b : ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow (by omega : k ≠ 0), zero_pow (by omega : n ≠ 0)] at mul
    simp at mul
  refine ⟨hz,?_,e⟩
  intro pow
  rw [pow, sub_self] at mul
  have one := sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_left (pow_ne_zero _ hz))
  have pd : p ∣ b-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1 ≤ b), one, Nat.cast_one, sub_self]
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr (pd.trans hd)
  rw [hs] at e
  simp [one, zero] at e

private lemma block {b n P : ℕ} (hb : 2 ≤ b) (hd : b-1 ∣ n)
    (hm : ∀ a : ℕ, 0 < a → a ≤ P → a ∣ n) :
    (∀ k : ℕ, 1 ≤ k → k < n → ∀ p : ℕ, p.Prime → p ≤ P → ¬p ∣ R n b - b^k) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → j < n → j-i ≤ P →
      Nat.Coprime (R n b - b^i) (R n b - b^j)) := by
  constructor
  · intro k hk hkn p hp hP dv
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨nz,bad,_⟩ := obstruction hb hd hk hkn hp dv
    obtain ⟨t,ht⟩ := hm (p-1) (by have := hp.one_lt; omega) (by omega)
    apply bad
    rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow]
  · intro i j hi lt hj len
    apply Nat.coprime_of_dvd
    intro p hp di dj
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨nz,bad,ei⟩ := obstruction hb hd hi (lt.trans hj) hp di
    obtain ⟨_,_,ej⟩ := obstruction hb hd (hi.trans lt.le) hj hp dj
    have same : (b : ZMod p)^i * (b : ZMod p)^(j-i) = (b : ZMod p)^i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, ← ei, ← ej]
    have h := mul_left_cancel₀ (pow_ne_zero i nz) same
    obtain ⟨t,ht⟩ := hm (j-i) (by omega) len
    apply bad
    rw [ht, pow_mul, h, one_pow]

/-- Counting small prime divisors of the product counts exactly the
composite survivors, with no multiplicity correction. -/
private lemma exact_count {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) :
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    F.card = (S.filter fun k => ¬(N k).Prime).card := by
  intro W N S F
  let T := S.filter fun k => ¬(N k).Prime
  have data (k) (hk : k ∈ S) : 1 < N k ∧ b^k ≤ b^(4*m) ∧ b^k ≤ W :=
    interval hb hm (mem_filter.mp hk).1
  have rough (k) (hk : k ∈ S) : b^(4*m) < (N k).minFac := (mem_filter.mp hk).2
  have pos (k) (hk : k ∈ S) : N k ≠ 0 := (zero_lt_one.trans (data k hk).1).ne'
  have nz : (∏ k ∈ S, N k) ≠ 0 := prod_ne_zero_iff.mpr pos
  have key : F = T.image (fun k => (N k).minFac) := by
    ext p
    constructor
    · intro h
      obtain ⟨hf,sq⟩ := mem_filter.mp h
      have hp := Nat.prime_of_mem_primeFactors hf
      obtain ⟨k,hk,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hf)
      have bound : W < (b^(4*m))^3 := by
        rw [← pow_mul, show 4*m*3 = 12*m by omega]
        exact upper b hb _
      have cut : W ≤ N k + b^(4*m) := by
        have := (data k hk).2.1
        change W ≤ W - b^k + b^(4*m)
        omega
      obtain ⟨nc,eq⟩ := identify (data k hk).1 cut ((Nat.sub_le W (b^k)).trans_lt bound)
        (rough k hk) hp hdiv sq
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,nc⟩,eq⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨ks,nc⟩ := mem_filter.mp hk
      have hn := (data k ks).1
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne',
        (Nat.minFac_dvd _).trans (dvd_prod_of_mem N ks),nz⟩,?_⟩
      exact (Nat.minFac_sq_le_self (zero_lt_one.trans hn) nc).trans (Nat.sub_le _ _)
  rw [key]
  apply card_image_of_injOn
  intro i hi j hj eq
  have si := (mem_filter.mp hi).1
  have sj := (mem_filter.mp hj).1
  have ei := (data i si).2
  have ej := (data j sj).2
  have h : (N i).minFac = (N j).minFac := eq
  refine one_position (n := 12*m) (p := (N i).minFac) hb ei.2 ej.2
    (ei.1.trans_lt (rough i si)) (ej.1.trans_lt (rough i si)) (Nat.minFac_dvd _) ?_
  rw [h]
  exact Nat.minFac_dvd _
private lemma contradict_counts (row : ℕ → ℕ × ℕ × ℕ) (D X : ℕ)
    (more : 3 * (∑ t ∈ Icc 2 X, (row (D*t)).2.1) < ∑ t ∈ Icc 2 X, (row (D*t)).1)
    (ratio : (∑ t ∈ Icc 2 X, (row (D*t)).2.2) ≤ 2 * ∑ t ∈ Icc 2 X, (row (D*t)).2.1)
    (each : ∀ t ∈ Icc 2 X, (row (D*t)).1 = (row (D*t)).2.1 + (row (D*t)).2.2) : False := by
  have total := sum_congr (s₁ := Icc 2 X) rfl each
  rw [sum_add_distrib] at total
  omega

private lemma partition_row {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (absent : ¬∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) :
  let row := fun m : ℕ =>
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    (S.card, (F.filter fun p => p ≤ b^(5*m)).card, (F.filter fun p => ¬p ≤ b^(5*m)).card)
  (row m).1 = (row m).2.1 + (row m).2.2 := by
    intro row
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    have no : (S.filter fun k => ¬(N k).Prime) = S := by
      apply filter_eq_self.mpr
      intro k h pr
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_filter.mp h).1
      exact absent ⟨12*m,k,by omega,l,by omega,pr⟩
    have count : F.card = (S.filter fun k => ¬(N k).Prime).card :=
      exact_count hb hm
    rw [no] at count
    exact count.symm.trans (card_filter_add_card_filter_not (s := F)
      (fun p => p ≤ b^(5*m))).symm


/-- On progressions avoiding small divisors and short collisions, the
survivor count exceeds three times the lower-band count cofinally. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
  let row := fun m : ℕ =>
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    (S.card, (F.filter fun p => p ≤ b^(5*m)).card, (F.filter fun p => ¬p ≤ b^(5*m)).card)
  ∃ P : ℕ, ∀ D : ℕ, 0 < D →
    (∀ t : ℕ, 2 ≤ t →
      let n := 12*(D*t)
      (∀ k : ℕ, 1 ≤ k → k < n → ∀ p : ℕ, p.Prime → p ≤ P → ¬p ∣ R n b - b^k) ∧
      (∀ i j : ℕ, 1 ≤ i → i < j → j < n → j-i ≤ P →
        Nat.Coprime (R n b - b^i) (R n b - b^j))) →
    ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
      3 * (∑ t ∈ Icc 2 X, (row (D*t)).2.1) < ∑ t ∈ Icc 2 X, (row (D*t)).1

/-- An upper bound for balanced semiprimes relative to the lower band.
Only the comparison between the two divisor counts occurs here. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
  let row := fun m : ℕ =>
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    (S.card, (F.filter fun p => p ≤ b^(5*m)).card, (F.filter fun p => ¬p ≤ b^(5*m)).card)
  ∀ D : ℕ, 0 < D → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
    (∑ t ∈ Icc 2 X, (row (D*t)).2.2) ≤ 2 * ∑ t ∈ Icc 2 X, (row (D*t)).2.1

theorem main : H1 → H2 → OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro low high b hb odd h5 h7 h3 h11 h13 h17 h19 hA hB
  let row := fun m : ℕ =>
    let W := R (12*m) b
    let N := fun k => W - b^k
    let S := (Icc 1 (4*m)).filter (fun k => b^(4*m) < (N k).minFac)
    let F := (∏ k ∈ S, N k).primeFactors.filter (fun p => p^2 ≤ W)
    (S.card, (F.filter fun p => p ≤ b^(5*m)).card, (F.filter fun p => ¬p ≤ b^(5*m)).card)
  have hb2 : 2 ≤ b := le_trans (by decide : 2 ≤ 19) hb
  obtain ⟨P,search⟩ := low b hb odd h5 h7 h3 h11 h13 h17 h19 hA hB
  let D := (b-1) * P.factorial
  have hd : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt hb2) (Nat.factorial_pos P)
  obtain ⟨Y,ratio⟩ := high b hb odd h5 h7 h3 h11 h13 h17 h19 hA hB D hd
  specialize search D hd (by
    intro t _
    apply block (b := b) (P := P) hb2
    · have hD : b-1 ∣ D := Nat.dvd_mul_right _ _
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD t) 12
    · intro a ha bound
      have hD : a ∣ D := dvd_mul_of_dvd_right (Nat.dvd_factorial ha bound) (b-1)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD t) 12)
  obtain ⟨X,hX,more⟩ := search Y
  specialize ratio X hX
  by_contra absent
  have each (t : ℕ) (ht : t ∈ Icc 2 X) :
      (row (D*t)).1 = (row (D*t)).2.1 + (row (D*t)).2.2 := by
    let m := D*t
    have hm : 2 ≤ m := (mem_Icc.mp ht).1.trans (Nat.le_mul_of_pos_left t hd)
    exact partition_row hb2 hm absent
  exact contradict_counts row D X more ratio each

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2
