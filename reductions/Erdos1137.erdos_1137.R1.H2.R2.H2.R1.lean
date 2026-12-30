import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R2

-- Reduction Erdos1137.erdos_1137.R1.H2.R2.H2.R1 of step Erdos1137.erdos_1137.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R2_H2_R1

/-!
## First adjacent large gaps via two counts in a finite sieve

Fix k and a power of two h. At each b = 1, 2, ... test the open interval
(bh, bh+kh). Let M be the last index before the first interval containing
no prime. Such an interval occurs no later than the first grid point
strictly beyond the product of primes up to (k+1)h. In particular
M h ≤ 4^((k+1)h). All tests for fixed k and h are finite.

Consider windows [n,n+4h] inside (h,Mh] with a prime in [n+h,n+3h].
Write W for their starts. Count how many of these windows have at least
two survivors under each of two tests, each applied to the whole window.

* U removes multiples of primes up to h.
* V removes multiples of primes up to the square root of the number being
  tested. For numbers above h ≥ 2 its survivors are exactly the primes.

H1 allows at most h windows to lack a second survivor already at U.
H2 allows the loss of at most h more windows when passing from U to V.
The second loss vanishes below (h+1)². Both estimates remain open.

If 8h ≤ t < 16h, use k = 16K. In the absence of the requested earlier
gap the grid extends far enough past the isolated prime to fit 2h+1
different windows with only that prime. This exceeds the combined loss.
Conversely, the original assertion for k+1 forces both losses to vanish
eventually, as shown by the lemma necessary. Passing to a grid and splitting
the sieve thus imposes no stronger asymptotic hypothesis.
-/

open Finset
lemma strictly : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_at (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-- Locate the pair of consecutive primes bracketing a given integer. -/
lemma bracket (n : ℕ) (hn : 2 ≤ n) :
    ∃ i, Nat.nth Nat.Prime i ≤ n ∧ n < Nat.nth Nat.Prime (i+1) := by
  have ex : ∃ i, n < Nat.nth Nat.Prime i := by
    obtain ⟨q,l,hq⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨Nat.count Nat.Prime q,by rw [Nat.nth_count hq];omega⟩
  have major := Nat.find_spec ex
  have base : Nat.nth Nat.Prime 0 ≤ 2 := by
    exact (strictly.monotone (Nat.zero_le (Nat.count Nat.Prime 2))).trans
      (Nat.nth_count (show Nat.Prime 2 by decide)).le
  have pos : 0 < Nat.find ex := by
    by_contra! h
    rw [show Nat.find ex=0 by omega] at major
    omega
  refine ⟨Nat.find ex-1,le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel pos]

lemma no_between (i n : ℕ) (lo : Nat.nth Nat.Prime i < n)
    (hi : n < Nat.nth Nat.Prime (i+1)) : ¬ Nat.Prime n := by
  intro pn
  have e := Nat.nth_count pn
  have l := strictly.lt_iff_lt.mp (lo.trans_le e.ge)
  have r := strictly.lt_iff_lt.mp (e.le.trans_lt hi)
  omega

/-- An empty open interval produces a gap whose index is controlled by the start. -/
lemma earlier_gap (i n L : ℕ) (hn : 2 ≤ n) (hi : n < Nat.nth Nat.Prime (i+1))
    (empty : ∀ q ∈ Ioo n (n+L), ¬Nat.Prime q) : ∃ r ≤ i, L ≤ primeGap r := by
  obtain ⟨r,lo,up⟩ := bracket n hn
  have le := strictly.lt_iff_lt.mp (lo.trans_lt hi)
  refine ⟨r,by omega,?_⟩
  unfold primeGap
  by_contra! l
  exact empty _ (mem_Ioo.mpr ⟨up,by omega⟩) (prime_at (r+1))

/-- In the indicated range the small divisors test primality exactly. -/
lemma sieve (m z : ℕ) (lo : m < z) (hz : 2 ≤ z) (bound : z < (m+1)^2) :
    Nat.Coprime z m.factorial ↔ Nat.Prime z := by
  constructor
  · intro c
    by_contra h
    let q := z.minFac
    have prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have dv : q ∣ z := Nat.minFac_dvd z
    have up : q*q ≤ z := (Nat.le_div_iff_mul_le prime.pos).mp (Nat.minFac_le_div (by omega) h)
    have l : q ≤ m := by
      by_contra! hn
      have e := Nat.pow_le_pow_left hn 2
      rw [sq q] at e
      exact bound.not_ge (e.trans up)
    exact prime.not_dvd_one (by
      rw [←c.gcd_eq_one]; exact Nat.dvd_gcd dv (prime.dvd_factorial.mpr l))
  · intro p
    exact p.coprime_iff_not_dvd.mpr fun h => (p.dvd_factorial.mp h).not_gt lo

lemma exact_sieve (z : ℕ) (hz : 2 ≤ z) :
    Nat.Coprime z (Nat.sqrt z).factorial ↔ Nat.Prime z := by
  apply sieve _ _ _ hz
  · rw [sq]; exact Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  · exact Nat.sqrt_lt.mpr (by nlinarith)

/-- Each offset from two through (k+1)h shares a prime divisor with the primorial. -/
lemma primorial_block (k h : ℕ) (hp : 0 < h) :
    let P := primorial ((k+1)*h)
    let b := P/h+1
    ∀ q ∈ Ioo (b*h) (b*h+k*h), ¬Nat.Prime q := by
  intro P b q hq
  obtain ⟨l,r⟩ := mem_Ioo.mp hq
  have low : P < b*h := (Nat.div_lt_iff_lt_mul hp).mp (show P/h < P/h+1 by omega)
  have high : b*h ≤ P+h := by
    unfold b;rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) h
  let z := q-P
  have lo : 2 ≤ z := by unfold z;omega
  have up : z ≤ (k+1)*h := by unfold z;rw [add_mul,one_mul]; omega
  obtain ⟨d,pr,dz⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have le := Nat.le_of_dvd (by omega : 0 < z) dz
  have dp : d ∣ P := dvd_trans pr.dvd_primorial (primorial_dvd_primorial (le.trans up))
  have pq : P+z=q := Nat.add_sub_of_le (by omega)
  have pos : 0 < P := primorial_pos _
  exact Nat.not_prime_of_dvd_of_lt (by rw [←pq];exact dvd_add dp dz) pr.two_le (by omega)

/-- The covered prefix ends before the first aligned block in the primorial construction. -/
lemma small_grid (k h M : ℕ) (h2 : 2 ≤ h)
    (hit : ∀ b ∈ Icc 1 M, ((Ioo (b*h) (b*h+k*h)).filter
      (fun z => Nat.Coprime z (Nat.sqrt z).factorial)).Nonempty) :
    M*h ≤ primorial ((k+1)*h) ∧ M*h ≤ 4^((k+1)*h) := by
  let P := primorial ((k+1)*h)
  have le : M*h ≤ P := by
    by_contra! lt
    have b : P/h+1 ≤ M := (Nat.div_lt_iff_lt_mul (by omega : 0<h)).mpr lt
    obtain ⟨z,hz⟩ := hit (P/h+1) (mem_Icc.mpr ⟨Nat.succ_pos _,b⟩)
    obtain ⟨m,c⟩ := mem_filter.mp hz
    have l : 2 ≤ z := by
      have := (mem_Ioo.mp m).1
      have := Nat.mul_le_mul_right h (show 1 ≤ P/h+1 from Nat.succ_pos _)
      omega
    exact primorial_block k h (by omega) z m ((exact_sieve z l).mp c)
  exact ⟨le,le.trans (primorial_le_four_pow _)⟩

/-- Choose a power of two in the interval (t/16, t/8]. -/
lemma scale (t H : ℕ) (ht : 16*H ≤ t) (lo : 2 ≤ H) :
    ∃ h ≥ H, (∃ e : ℕ, h=2^e) ∧ 8*h ≤ t ∧ t < 16*h := by
  let m := Nat.log 2 (t/8)
  have a : 2^m ≤ t/8 := Nat.pow_log_le_self _ (by omega)
  have b : t/8 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at b
  exact ⟨2^m,by omega,⟨m,rfl⟩,by omega,by omega⟩

/-- If the desired long gap is absent, all grid starts through four cells past the central cell pass. -/
lemma full_grid (K t h j : ℕ) (h2 : 2 ≤ h) (lo : 8*h ≤ t) (hi : t < 16*h)
    (d : t ≤ primeGap (j+1))
    (no : ¬ ∃ r ≤ j+1, K*t ≤ primeGap r) :
    let p := Nat.nth Nat.Prime (j+1)
    let M := p/h+4
    ∀ b ∈ Icc 1 M, ((Ioo (b*h) (b*h+(16*K)*h)).filter
      (fun z => Nat.Coprime z (Nat.sqrt z).factorial)).Nonempty := by
  intro p M b hb
  obtain ⟨a,l⟩ := mem_Icc.mp hb
  have z : 2 ≤ b*h := h2.trans (by simpa using Nat.mul_le_mul_right h a)
  have upper : b*h ≤ p+4*h := by
    have le := Nat.mul_le_mul_right h l
    unfold M at le
    rw [add_mul] at le
    exact le.trans (Nat.add_le_add_right (Nat.div_mul_le_self p h) _)
  have bound : b*h < Nat.nth Nat.Prime (j+1+1) := by
    unfold p at upper
    unfold primeGap at d
    omega
  by_contra fail
  have emp (q : ℕ) (hq : q ∈ Ioo (b*h) (b*h+(16*K)*h)) : ¬ Nat.Prime q := by
    intro pr
    exact fail ⟨q,mem_filter.mpr ⟨hq,(exact_sieve q pr.two_le).mpr pr⟩⟩
  obtain ⟨r,le,large⟩ := earlier_gap (j+1) _ _ z bound emp
  have gt : K*t ≤ (16*K)*h := by
    rw [mul_comm 16,mul_assoc]
    exact Nat.mul_le_mul_left _ hi.le
  exact no ⟨r,le,gt.trans large⟩

/-- The finite minimum used in both counts captures every covered prefix. -/
lemma grid_end (k h : ℕ) (h2 : 2 ≤ h) :
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let cap := primorial ((k+1)*h)/h+1
    let holes := (Icc 1 cap).filter
      (fun b => ((Ioo (b*h) (b*h+k*h)).filter V) = ∅)
    let M := (insert cap holes).min' (insert_nonempty _ _) - 1
    let hit := fun b : ℕ => (Ioo (b*h) (b*h+k*h)).filter V
    (∀ b ∈ Icc 1 M, (hit b).Nonempty) ∧
    (∀ m, (∀ b ∈ Icc 1 m, (hit b).Nonempty) → m ≤ M) ∧ M*h ≤ 4^((k+1)*h) := by
  intro V cap holes M hit
  let D := (insert cap holes).min' (insert_nonempty _ _)
  have hm : M = D-1 := rfl
  have mem : D ∈ insert cap holes := min'_mem _ _
  have le : D ≤ cap := min'_le _ _ (mem_insert_self _ _)
  have full : ∀ b ∈ Icc 1 M, (hit b).Nonempty := by
    intro b hb
    obtain ⟨l,r⟩ := mem_Icc.mp hb
    by_contra emp
    have bh : b ∈ holes := mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,not_nonempty_iff_eq_empty.mp emp⟩
    have db : D ≤ b := min'_le _ _ (mem_insert_of_mem bh)
    omega
  refine ⟨full,?_,(small_grid k h M h2 full).2⟩
  intro m ok
  have capm : m < cap := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0<h)).mpr
    (small_grid k h m h2 ok).1)
  by_contra! bigger
  rcases mem_insert.mp mem with e|e
  · omega
  obtain ⟨a,b⟩ := mem_filter.mp e
  have z := ok D (mem_Icc.mpr ⟨(mem_Icc.mp a).1,by omega⟩)
  exact z.ne_empty b

/-- Initial sieve. Bound the number of windows already down to one survivor at h. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → (∃ e : ℕ, h=2^e) →
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let cap := primorial ((k+1)*h)/h+1
    let holes := (Icc 1 cap).filter
      (fun b => ((Ioo (b*h) (b*h+k*h)).filter V) = ∅)
    let M := (insert cap holes).min' (insert_nonempty _ _) - 1
    let U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    W.card ≤ (pairs U).card+h

/-- Further sieving. Bound the decrease in the number of windows retaining a pair. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → (∃ e : ℕ, h=2^e) →
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let cap := primorial ((k+1)*h)/h+1
    let holes := (Icc 1 cap).filter
      (fun b => ((Ioo (b*h) (b*h+k*h)).filter V) = ∅)
    let M := (insert cap holes).min' (insert_nonempty _ _) - 1
    let U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    (h+1)^2 ≤ M*h → (pairs U).card ≤ (pairs V).card+h

/-- Below (h+1)² there are no further deletions after the first sieve. -/
lemma collapse (M h : ℕ) (h2 : 2 ≤ h) (small : M*h < (h+1)^2) :
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    pairs U = pairs V := by
  intro V U W pairs
  apply filter_congr
  intro n hn
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have eq : (Icc n (n+4*h)).filter U = (Icc n (n+4*h)).filter V := by
    apply filter_congr
    intro z hz
    obtain ⟨a,b⟩ := mem_Icc.mp hz
    exact (sieve h z (by omega) (by omega) (by omega)).trans (exact_sieve z (by omega)).symm
  rw [eq]

/-- Slide the window so that the isolated prime ranges over its middle half. -/
lemma many_windows (t h j : ℕ) (h2 : 2 ≤ h) (lo : 8*h ≤ t)
    (a : t ≤ primeGap j) (b : t ≤ primeGap (j+1)) :
    let p := Nat.nth Nat.Prime (j+1)
    ∀ M : ℕ, p/h+4 ≤ M →
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let _U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    (pairs V).card + (2*h+1) ≤ W.card := by
  intro p M hm V U W pairs
  have prev := (prime_at j).two_le
  unfold primeGap at a b
  have pp : 8*h+2 ≤ p := by unfold p;omega
  have m : p+3*h ≤ M*h := by
    have l : p < (p/h+1)*h := (Nat.div_lt_iff_lt_mul (by omega : 0<h)).mp (Nat.lt_succ_self _)
    have e := Nat.mul_le_mul_right h hm
    rw [add_mul] at l e
    omega
  let I := Icc (p-3*h) (p-h)
  have sub : I ⊆ W \ (pairs V) := by
    intro n hn
    obtain ⟨l,r⟩ := mem_Icc.mp hn
    have c : p ∈ Icc (n+h) (n+3*h) := mem_Icc.mpr ⟨by omega,by omega⟩
    have v : V p := (exact_sieve p (by omega)).mpr (prime_at _)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      ⟨p,mem_filter.mpr ⟨c,v⟩⟩⟩,?_⟩
    intro hit
    have low : 2 ≤ ((Icc n (n+4*h)).filter V).card := (mem_filter.mp hit).2
    have one : (Icc n (n+4*h)).filter V ⊆ {p} := by
      intro z hz
      obtain ⟨w,u⟩ := mem_filter.mp hz
      obtain ⟨q,f⟩ := mem_Icc.mp w
      have pr := (exact_sieve z (by omega)).mp u
      rw [mem_singleton]
      unfold p at *
      rcases lt_trichotomy z (Nat.nth Nat.Prime (j+1)) with lt|eq|gt
      · exact (no_between j z (by omega) lt pr).elim
      · exact eq
      · exact (no_between (j+1) z gt (by omega) pr).elim
    have := card_le_card one
    rw [card_singleton] at this
    omega
  have count := card_le_card sub
  unfold I at count
  rw [Nat.card_Icc,card_sdiff_of_subset (filter_subset _ _)] at count
  unfold pairs
  omega

/-- Rounding a gap start upwards to the grid costs at most one cell. -/
lemma grid_blocks (k h M r : ℕ) (h2 : 2 ≤ h)
    (grid : ∀ b ∈ Icc 1 M, ((Ioo (b*h) (b*h+k*h)).filter
      (fun z => Nat.Coprime z (Nat.sqrt z).factorial)).Nonempty)
    (start : Nat.nth Nat.Prime r ≤ M*h) :
    primeGap r < (k+1)*h := by
  let p := Nat.nth Nat.Prime r
  have pp : 2 ≤ p := (prime_at _).two_le
  let b := (p-1)/h + 1
  have u : b ≤ M := (Nat.div_lt_iff_lt_mul (by omega : 0<h)).mpr
    (show p-1 < M*h by change p ≤ M*h at start; omega)
  have l : 1 ≤ b := Nat.succ_pos _
  obtain ⟨q,hq⟩ := grid b (mem_Icc.mpr ⟨l,u⟩)
  obtain ⟨z,c⟩ := mem_filter.mp hq
  obtain ⟨v,w⟩ := mem_Ioo.mp z
  have le : p-1 < b*h := (Nat.div_lt_iff_lt_mul (by omega : 0<h)).mp (Nat.lt_succ_self _)
  have up : b*h ≤ p-1+h := by
    unfold b
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  by_contra! high
  rw [add_mul,one_mul] at high
  unfold primeGap at high
  change (k*h+h ≤ Nat.nth Nat.Prime (r+1)-p) at high
  have pr := (exact_sieve q (by omega)).mp c
  exact no_between r q (show p < q by omega) (by omega) pr

lemma transfer_earlier
    (orig : ∀ K : ℕ, 1 ≤ K → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      ∀ j : ℕ, t ≤ primeGap j → t ≤ primeGap (j + 1) →
        (∀ i : ℕ, i < j → primeGap i < t ∨ primeGap (i + 1) < t) →
        ∃ r : ℕ, r ≤ j + 1 ∧ K * t ≤ primeGap r) (k : ℕ) :
    ∃ H ≥ 2, ∀ h ≥ H, ∀ M : ℕ,
    (∀ b ∈ Icc 1 M, ((Ioo (b*h) (b*h+k*h)).filter
      (fun z => Nat.Coprime z (Nat.sqrt z).factorial)).Nonempty) →
    ∀ j : ℕ, Nat.nth Nat.Prime (j+1) ≤ M*h →
      primeGap j < h ∨ primeGap (j+1) < h := by
  obtain ⟨T,ht⟩ := orig (k+1) (Nat.succ_pos k)
  refine ⟨max T 2,le_max_right _ _,?_⟩
  intro h lh M grid j start
  by_contra! big
  let P := fun i => h ≤ primeGap i ∧ h ≤ primeGap (i+1)
  have ex : ∃ i, P i := ⟨j,big⟩
  have spec := Nat.find_spec ex
  obtain ⟨r,l,w⟩ := ht h (by omega) (Nat.find ex) spec.1 spec.2 (by
    intro i il
    have := Nat.find_min ex il
    unfold P at this; omega)
  have e := Nat.find_min' ex (show P j from big)
  exact w.not_gt (grid_blocks k h M r (by omega) grid
    ((strictly.monotone (show r ≤ j+1 by omega)).trans start))

/-- Either adjacent short gap supplies a second prime in the window. -/
lemma companions (M h : ℕ) (h2 : 2 ≤ h)
    (near : ∀ j : ℕ, Nat.nth Nat.Prime (j+1) ≤ M*h →
      primeGap j < h ∨ primeGap (j+1) < h) :
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    pairs V = W ∧ pairs U = W := by
  intro V U W pairs
  have all (P : ℕ → Prop) [DecidablePred P]
      (pass : ∀ q, h < q → Nat.Prime q → P q) : pairs P = W := by
    apply filter_eq_self.mpr
    intro n hn
    obtain ⟨i,⟨q,hq⟩⟩ := mem_filter.mp hn
    obtain ⟨l,r⟩ := mem_Ioc.mp i
    obtain ⟨c,v⟩ := mem_filter.mp hq
    obtain ⟨a,b⟩ := mem_Icc.mp c
    have prime := (exact_sieve q (by omega)).mp v
    have inq : q ∈ (Icc n (n+4*h)).filter P :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pass q (by omega) prime⟩
    obtain ⟨j,prev,next⟩ := bracket (q-1) (by omega)
    have eq : Nat.nth Nat.Prime (j+1) = q := by
      by_contra ne
      exact no_between j q (by omega) (by omega) prime
    obtain lo|hi := near j (by omega)
    · unfold primeGap at lo
      rw [eq] at lo
      have exist : Nat.nth Nat.Prime j ∈ (Icc n (n+4*h)).filter P :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pass _ (by omega) (prime_at _)⟩
      exact Finset.one_lt_card.mpr ⟨_,exist,_,inq,by omega⟩
    · unfold primeGap at hi
      rw [eq] at hi
      have gt : Nat.nth Nat.Prime (j+1) < Nat.nth Nat.Prime (j+1+1) := strictly (Nat.lt_succ_self (j+1))
      rw [eq] at gt
      have exist : Nat.nth Nat.Prime (j+1+1) ∈ (Icc n (n+4*h)).filter P :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pass _ (by omega) (prime_at _)⟩
      exact Finset.one_lt_card.mpr ⟨_,exist,_,inq,by omega⟩
  exact ⟨all V (fun q _ p => (exact_sieve q p.two_le).mpr p),
    all U (fun q l p => p.coprime_iff_not_dvd.mpr (fun d => (p.dvd_factorial.mp d).not_gt l))⟩

/-- The two sieve bounds follow from the original assertion, with no losses for large h. -/
lemma necessary (orig : ∀ K : ℕ, 1 ≤ K → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      ∀ j : ℕ, t ≤ primeGap j → t ≤ primeGap (j + 1) →
        (∀ i : ℕ, i < j → primeGap i < t ∨ primeGap (i + 1) < t) →
        ∃ r : ℕ, r ≤ j + 1 ∧ K * t ≤ primeGap r) : H1 ∧ H2 := by
  constructor
  · intro k _
    obtain ⟨H,hH,grid⟩ := transfer_earlier orig k
    refine ⟨H,?_⟩
    intro h hh _ V cap hit M U W pairs
    have he : pairs U = W := (companions M h (hH.trans hh) (grid h hh M (grid_end k h (hH.trans hh)).1)).2
    rw [he];omega
  · intro k _
    obtain ⟨H,hH,grid⟩ := transfer_earlier orig k
    refine ⟨H,?_⟩
    intro h hh _ V cap hit M U W pairs _
    have he : pairs V = W ∧ pairs U = W := companions M h (hH.trans hh) (grid h hh M (grid_end k h (hH.trans hh)).1)
    rw [he.1,he.2];omega

/-- Add the two loss budgets at the same endpoint. -/
lemma grid_count (h1 : H1) (h2 : H2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ H ≥ 2, ∀ h ≥ H, (∃ e : ℕ, h=2^e) →
    let V := fun z : ℕ => Nat.Coprime z (Nat.sqrt z).factorial
    let cap := primorial ((k+1)*h)/h+1
    let holes := (Icc 1 cap).filter
      (fun b => ((Ioo (b*h) (b*h+k*h)).filter V) = ∅)
    let M := (insert cap holes).min' (insert_nonempty _ _) - 1
    let _U := fun z : ℕ => Nat.Coprime z h.factorial
    let W := (Ioc h (M*h-4*h)).filter
      (fun n => ((Icc (n+h) (n+3*h)).filter V).Nonempty)
    let pairs := fun (P : ℕ → Prop) [DecidablePred P] =>
      W.filter (fun n => 2 ≤ ((Icc n (n+4*h)).filter P).card)
    W.card ≤ (pairs V).card+2*h := by
  obtain ⟨x,hx⟩ := h1 k hk
  obtain ⟨y,hy⟩ := h2 k hk
  refine ⟨max 2 (max x y),le_max_left _ _,?_⟩
  intro h lo dy V cap hit M U W pairs
  have hh : 2 ≤ h := by omega
  have a : W.card ≤ (pairs U).card+h := hx h (by omega) dy
  have b : (pairs U).card ≤ (pairs V).card+h := by
    by_cases large : (h+1)^2 ≤ M*h
    · exact hy h (by omega) dy large
    · have c : pairs U = pairs V := collapse M h hh (by omega)
      rw [c]; omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R2.H2 := by
  intro h1 h2 K hk
  obtain ⟨H,hH,grid⟩ := grid_count h1 h2 (16*K) (by omega)
  refine ⟨16*H,?_⟩
  intro t ht j a b _
  obtain ⟨h,hh,dy,lo,hi⟩ := scale t H ht hH
  have h2' := hH.trans hh
  by_contra no
  have g := full_grid K t h j h2' lo hi b no
  have m := (grid_end (16*K) h h2').2.1 (Nat.nth Nat.Prime (j+1)/h+4) g
  have large := many_windows t h j h2' lo a b _ m
  have le := grid h hh dy
  exact (Nat.not_lt_of_ge le) (by
    rw [Nat.lt_iff_add_one_le,Nat.add_assoc]; exact large)
end OMA.R_Erdos1137_erdos_1137_R1_H2_R2_H2_R1
