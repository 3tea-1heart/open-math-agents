import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H4.R1.H1.R1.H2.R1.H2.R1.H3.lean (via LTS Wiki)
-- Adapted from verified sibling H3 (fifth prime 83, tail min 85) to fifth primes 61 (tail min 63) and 73 (tail min 75).

/-
For both cases [3², 5^b, 17², 41^c, q^d] with q ∈ {61, 73} and four tail primes ≥ q+2:
1. Propagate a maximal interval (`band s 12`) of subset sums of divisors via `testChain`.
2. The only missing even excess below 12 is E = 2, which forces gcd(D, σ(D)) ∣ 2.
3. A finite kernel check (`viable61`, `viable73`) reduces (a, b, c) to a handful of triples.
4. For each triple, the congruence 2·D·M + 2 = F·σ(M) with 4 ∣ σ(M) determines M mod 2·F.
   - All triples with D·rem ≥ 10²¹ fail immediately by size.
   - The two remaining (0, 1, 0) triples leave only 6 (resp. 3) concrete candidates for M,
     each ruled out by a small prime factor < q+2 (or, for q=73 k=1, M = 457·4483·30713 having
     wrong σ(M)).
-/

namespace OddWeirdH2

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ (d ≤ 17 ∧ d+3 ≤ u ∧ L = 12) ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (base : 143 ≤ wt z) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|⟨smallD,early,rfl⟩|a
      · have := Nat.mul_le_mul_right v a; omega
      · by_cases enough : 8 ≤ v
        · have z0 := Nat.mul_le_mul_right v early
          rw [add_mul] at z0
          omega
        · have z0 := Nat.mul_le_mul_right v smallD
          omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (base : 143 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp base ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*9) (cop : A.Coprime 9)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 8*B+9*L ≤ 9*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*9+E = sig (A*9) → hits b E)
    (hw : (B*M).Weird) (defi : ∀ d ∈ (B*M).properDivisors, d.Deficient) : False := by
  have np := hw.1.pos
  have mp := Nat.pos_of_mul_pos_left np
  have sub : b ⊆ (B*M).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M,np.ne'⟩
  classical
  let family := (B*M).divisors.powerset.filter (fun u => band u L)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ (B*M).divisors := Nat.mem_divisors.mpr ⟨hx,np.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx np
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := extendChain closed (base.trans (maxz b hmc)) (wi.trans (maxz b hmc)) step ds cert mx mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*9+E = sig (A*9) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 9 = 13 by decide] at val
  have defA := sig_def np (by decide : 1 < 9) (show A*9 ∣ B*M by rw [rel]) defi
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) (by omega) he
      exact ⟨w,hw'.trans sub,e⟩
  obtain ⟨w,hw',e⟩ := rep
  have sp : w ⊆ (B*M).properDivisors := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    have le : x ≤ wt w := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _) hx
    exact ⟨(Nat.mem_divisors.mp (hw' hx)).1,by omega⟩
  apply hw.2
  refine ⟨np,(B*M).properDivisors \ w,sdiff_subset,?_⟩
  have eq := sum_sdiff (f := fun i => i) sp
  unfold wt at e hE
  omega

private def start : Finset ℕ := {1,3,5,9,15,17,25,41,45}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 161 at hi
  have top : i ≤ 149 := by omega
  interval_cases i
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{15},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exact ⟨{5,17},by decide,by decide⟩
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{9,17},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{5,9,17},by decide,by decide⟩
  · exact ⟨{15,17},by decide,by decide⟩
  · exact ⟨{1,15,17},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{3,15,17},by decide,by decide⟩
  · exact ⟨{1,3,15,17},by decide,by decide⟩
  · exact ⟨{5,15,17},by decide,by decide⟩
  · exact ⟨{1,5,15,17},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{17,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{5,17,25},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{9,41},by decide,by decide⟩
  · exact ⟨{9,17,25},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,41},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{5,9,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{15,17,25},by decide,by decide⟩
  · exact ⟨{17,41},by decide,by decide⟩
  · exact ⟨{3,15,41},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{17,45},by decide,by decide⟩
  · exact ⟨{5,17,41},by decide,by decide⟩
  · exact ⟨{3,5,15,41},by decide,by decide⟩
  · exact ⟨{9,15,41},by decide,by decide⟩
  · exact ⟨{25,41},by decide,by decide⟩
  · exact ⟨{9,17,41},by decide,by decide⟩
  · exact ⟨{3,9,15,41},by decide,by decide⟩
  · exact ⟨{3,25,41},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{5,25,41},by decide,by decide⟩
  · exact ⟨{5,9,17,41},by decide,by decide⟩
  · exact ⟨{15,17,41},by decide,by decide⟩
  · exact ⟨{1,15,17,41},by decide,by decide⟩
  · exact ⟨{9,25,41},by decide,by decide⟩
  · exact ⟨{3,15,17,41},by decide,by decide⟩
  · exact ⟨{15,17,45},by decide,by decide⟩
  · exact ⟨{5,15,17,41},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,17,41},by decide,by decide⟩
  · exact ⟨{17,25,41},by decide,by decide⟩
  · exact ⟨{3,15,25,41},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{41,45},by decide,by decide⟩
  · exact ⟨{17,25,45},by decide,by decide⟩
  · exact ⟨{5,17,25,41},by decide,by decide⟩
  · exact ⟨{3,41,45},by decide,by decide⟩
  · exact ⟨{9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,41,45},by decide,by decide⟩
  · exact ⟨{9,17,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{9,41,45},by decide,by decide⟩
  · exact ⟨{9,17,25,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,41},by decide,by decide⟩
  · exact ⟨{15,17,25,41},by decide,by decide⟩
  · exact ⟨{1,15,17,25,41},by decide,by decide⟩
  · exact ⟨{5,9,41,45},by decide,by decide⟩
  · exact ⟨{15,41,45},by decide,by decide⟩
  · exact ⟨{15,17,25,45},by decide,by decide⟩
  · exact ⟨{17,41,45},by decide,by decide⟩
  · exact ⟨{3,15,41,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,15,41,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25,41},by decide,by decide⟩
  · exact ⟨{5,17,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,41,45},by decide,by decide⟩
  · exact ⟨{9,15,41,45},by decide,by decide⟩
  · exact ⟨{25,41,45},by decide,by decide⟩
  · exact ⟨{9,17,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{5,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,17,41,45},by decide,by decide⟩
  · exact ⟨{15,17,41,45},by decide,by decide⟩
  · exact ⟨{1,15,17,41,45},by decide,by decide⟩
  · exact ⟨{9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,15,17,41,45},by decide,by decide⟩
  · exact ⟨{1,3,15,17,41,45},by decide,by decide⟩
  · exact ⟨{5,15,17,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,41,45},by decide,by decide⟩
  · exact ⟨{5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{15,25,41,45},by decide,by decide⟩
  · exact ⟨{9,15,17,41,45},by decide,by decide⟩
  · exact ⟨{17,25,41,45},by decide,by decide⟩
  · exact ⟨{3,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,17,41,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,41,45},by decide,by decide⟩
  · exact ⟨{5,17,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{9,17,25,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,41,45},by decide,by decide⟩
  · exact ⟨{15,17,25,41,45},by decide,by decide⟩
  · exact ⟨{1,15,17,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,17,25,41,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,15,17,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,17,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25,41,45},by decide,by decide⟩

private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 63 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 6) :
    4 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
  have tw0 (h : a0=1) : 2 ∣ sig (p0^a0) := by
    rw [h,pow_one,sig_prime P0]
    obtain ⟨k,hk⟩ := P0.odd_of_ne_two (by omega)
    omega
  have tw1 (h : a1=1) : 2 ∣ sig (p1^a1) := by
    rw [h,pow_one,sig_prime P1]
    obtain ⟨k,hk⟩ := P1.odd_of_ne_two (by omega)
    omega
  have tw2 (h : a2=1) : 2 ∣ sig (p2^a2) := by
    rw [h,pow_one,sig_prime P2]
    obtain ⟨k,hk⟩ := P2.odd_of_ne_two (by omega)
    omega
  have tw3 (h : a3=1) : 2 ∣ sig (p3^a3) := by
    rw [h,pow_one,sig_prime P3]
    obtain ⟨k,hk⟩ := P3.odd_of_ne_two (by omega)
    omega
  by_cases h0 : a0 = 1
  · by_cases h1 : a1 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  by_cases h1 : a1 = 1
  · by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  by_cases h2 : a2 = 1
  · by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  clear tw0 tw1 tw2 tw3
  omega


private def divisorsList61 : List ℕ := [1, 3, 5, 9, 15, 17, 25, 41, 45, 51, 61, 75, 85, 123, 153, 183, 205, 225, 255, 289, 305, 369, 425, 549, 615, 697, 765, 867, 915, 1025, 1037, 1275, 1445, 1525, 1845, 2091, 2501, 2601, 2745, 3075, 3111, 3485, 3825, 4335, 4575, 5185, 6273, 7225, 7503, 9225, 9333, 10455, 11849, 12505, 13005, 13725, 15555, 17425, 17629, 21675, 22509, 25925, 31365, 35547, 37515, 42517, 46665, 52275, 52887, 59245, 62525, 65025, 77775, 88145, 106641, 112545, 127551, 156825, 158661, 177735, 187575, 212585, 233325, 264435, 296225, 382653, 440725, 533205, 562725, 637755, 722789, 793305, 888675, 1062925, 1322175, 1913265, 2168367, 2666025, 3188775, 3613945, 3966525, 6505101, 9566325, 10841835, 18069725, 32525505, 54209175]
set_option maxRecDepth 6000 in
private lemma verified61 : testChain 162627525 9 12 159541959 0 0 divisorsList61 := by decide

private def D61 (a b c : ℕ) := 162627525*(5^a*41^b*61^c)
private def F61 (a b c : ℕ) := 13*geo 5 (2+a)*307*geo 41 (1+b)*geo 61 (1+c)
private lemma sigD61 (a b c : ℕ) : sig (D61 a b c) = F61 a b c := by
  rw [show D61 a b c = 3^2*5^(2+a)*17^2*41^(1+b)*61^(1+c) by unfold D61; rw [pow_add,pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*17^2*41^(1+b)) (61^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 17 61).pow_left _⟩,(by decide : Nat.Coprime 41 61).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*17^2) (41^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 5 41).pow_left _⟩,(by decide : Nat.Coprime 17 41).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (17^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 17).pow_left _,(by decide : Nat.Coprime 5 17).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 17), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 61)]
  rfl

private def choices61 (a b c : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 4 ∧ b = 1 ∧ c = 0)
private instance (a b c : ℕ) : Decidable (choices61 a b c) := by unfold choices61; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable61 : ∀ a : Fin 8, ∀ b : Fin 4, ∀ c : Fin 3,
    D61 a b c*27433619 < 10^21 → Nat.gcd (D61 a b c) (F61 a b c) ∣ 2 → choices61 a b c := by
  decide +kernel

set_option maxHeartbeats 3500000 in
private lemma solve61 {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 63 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 162627525*((5^a*41^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (162627525*((5^a*41^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (162627525*((5^a*41^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 162627525*((5^a*41^b*61^c)*M) < 10^21 at total
  have hn : 162627525*M < 10^21 := (Nat.mul_le_mul_left 162627525
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*61^c))).trans_lt total
  have q0 : 67 ≤ p0 := by
    by_contra h
    have : p0 = 63 ∨ p0 = 65 := by
      obtain ⟨t, ht⟩ := P0.odd_of_ne_two (by omega)
      omega
    rcases this with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 63) P0
    · exact (by decide : ¬ Nat.Prime 65) P0
  have q1 : 71 ≤ p1 := by
    by_contra h
    have : p1 = 69 := by
      obtain ⟨t, ht⟩ := P1.odd_of_ne_two (by omega)
      omega
    subst this
    exact (by decide : ¬ Nat.Prime 69) P1
  have q2 : 73 ≤ p2 := by omega
  have q3 : 79 ≤ p3 := by
    by_contra h
    have : p3 = 75 ∨ p3 = 77 := by
      obtain ⟨t, ht⟩ := P3.odd_of_ne_two (by omega)
      omega
    rcases this with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 75) P3
    · exact (by decide : ¬ Nat.Prime 77) P3
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 67 ≤ p0^a0 := by omega
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 71 ≤ p1^a1 := by omega
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 73 ≤ p2^a2 := by omega
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 79 ≤ p3^a3 := by omega
  have c0 : Nat.Coprime 162627525 p0 := by
    rw [show 162627525 = 3^2*5^2*17^2*41^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩
  have c1 : Nat.Coprime 162627525 p1 := by
    rw [show 162627525 = 3^2*5^2*17^2*41^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have c2 : Nat.Coprime 162627525 p2 := by
    rw [show 162627525 = 3^2*5^2*17^2*41^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have c3 : Nat.Coprime 162627525 p3 := by
    rw [show 162627525 = 3^2*5^2*17^2*41^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 162627525 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 347261*p3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3
  have mx : bounded 17707201 M := bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 17707201) a0) (bound_pwr P1 (by omega : p1 ≤ 17707201) a1)) (bound_pwr P2 (by omega : p2 ≤ 17707201) a2)) (bound_pwr P3 (by omega : p3 ≤ 17707201) a3)
  have mlow : 27433619 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3
  have lt : D61 a b c*27433619 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*61^c ≤ 224141 := by unfold D61 at lt; omega
  have ha : a < 8 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 41^b)) (by positivity : 0 < 61^c)
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 61^c)
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*41^b)
      (Nat.pow_le_pow_right (by decide : 0 < 61) h)
    omega
  have cross : Nat.Coprime (D61 a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 162627525)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 162627525)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 61 ∣ 162627525)).pow_left c⟩⟩
  have rel : 162627525*((5^a*41^b*61^c)*M) = 18069725*((5^a*41^b*61^c)*M)*9 := by ring
  have cop : Nat.Coprime (18069725*((5^a*41^b*61^c)*M)) 9 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide, ⟨⟨⟨(by decide : Nat.Coprime 5 9).pow_left _,
        (by decide : Nat.Coprime 41 9).pow_left _⟩,(by decide : Nat.Coprime 61 9).pow_left _⟩,
      (cp.of_dvd_left (by decide : 9 ∣ 162627525)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 17707201) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 17707201) b))
    (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 17707201) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 63 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    obtain ⟨r0, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a0 from u0)
    obtain ⟨r1, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a1 from u1)
    obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a2 from u2)
    obtain ⟨r3, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a3 from u3)
    have hr : 3 ≤ r0+r1+r2+r3 := by omega
    have low : 67^3 ≤ 67^(r0+r1+r2+r3) := Nat.pow_le_pow_right (by decide) hr
    rw [pow_add, pow_add, pow_add] at low
    have rem_le : 67^3 ≤ p0^r0*p1^r1*p2^r2*p3^r3 :=
      low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega : 67 ≤ p0) r0)
        (Nat.pow_le_pow_left (by omega : 67 ≤ p1) r1))
        (Nat.pow_le_pow_left (by omega : 67 ≤ p2) r2))
        (Nat.pow_le_pow_left (by omega : 67 ≤ p3) r3))
    have prod_eq : M = (p0*p1*p2*p3)*(p0^r0*p1^r1*p2^r2*p3^r3) := by
      simp only [M, pow_add, pow_one]; ring
    have base_le : 27433619 ≤ p0*p1*p2*p3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) q2) q3
    have lt' : 162627525*((27433619)*67^3) ≤ 162627525*M := by
      rw [prod_eq]
      exact Nat.mul_le_mul_left 162627525 (Nat.mul_le_mul base_le rem_le)
    have big : 10^21 ≤ 162627525*(27433619*67^3) := by decide
    omega
  have divM : 4 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough (by omega) l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop mx' (by decide) divisorsList61 verified61 start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 162627525] at he
  change 2*(D61 a b c*M)+E = sig (D61 a b c*M) at he
  rw [sig_mul cross,sigD61] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(D61 a b c*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(D61 a b c*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 4) divM) _
    exact (Nat.dvd_add_iff_right left).mpr sum2
  by_cases ne : E ≠ 2
  · clear he
    have h : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
  have eq : E = 2 := not_not.mp ne
  subst E
  exfalso
  have dv : Nat.gcd (D61 a b c) (F61 a b c) ∣ 2 := by
    have left : Nat.gcd (D61 a b c) (F61 a b c) ∣ 2*(D61 a b c*M) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    have all : Nat.gcd (D61 a b c) (F61 a b c) ∣ 2*(D61 a b c*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices61 a b c := viable61 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt dv
  clear dv
  rw [← mul_assoc] at total
  change D61 a b c*M < 10^21 at total
  unfold choices61 at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D61 0 1 0 = 6667728525 by decide] at total he
    rw [show F61 0 1 0 = 13216619546 by decide] at he
    have sigma : 2*6667728525*M+2 = 13216619546*sig M := by rw [mul_assoc]; exact he
    have rem : M % 26433239092 = 3968902643 := by
      have h : 6667728525*M+1 ≡ 0 [MOD 26433239092] := by
        change (6667728525*M+1)%26433239092 = 0%26433239092
        obtain ⟨k,hk⟩ := divM
        have e : 6667728525*M+1 = 26433239092*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6667728525*3968902643+1 ≡ 0 [MOD 26433239092] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 26433239092 6667728525 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have hMmax : M ≤ 149976111992 := by
      have : 6667728525 * M < 6667728525 * (149976111992 + 1) := by linarith only [total]
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
    have hcases : M = 3968902643 ∨ M = 30402141735 ∨ M = 56835380827 ∨ M = 83268619919 ∨ M = 109701859011 ∨ M = 136135098103 := by
      have aux : ∀ n : ℕ, n % 26433239092 = 3968902643 → n ≤ 149976111992 → n = 3968902643 ∨ n = 30402141735 ∨ n = 56835380827 ∨ n = 83268619919 ∨ n = 109701859011 ∨ n = 136135098103 := by
        intro n h1 h2; omega
      exact aux M rem hMmax
    rcases hcases with hM | hM | hM | hM | hM | hM
    · have hbad : 37 ∣ M := by rw [hM]; norm_num
      have := rough 37 (by decide) hbad
      omega
    · have hbad : 3 ∣ M := by rw [hM]; norm_num
      have := rough 3 (by decide) hbad
      omega
    · have hbad : 19 ∣ M := by rw [hM]; norm_num
      have := rough 19 (by decide) hbad
      omega
    · have hbad : 43 ∣ M := by rw [hM]; norm_num
      have := rough 43 (by decide) hbad
      omega
    · have hbad : 3 ∣ M := by rw [hM]; norm_num
      have := rough 3 (by decide) hbad
      omega
    · have hbad : 47 ∣ M := by rw [hM]; norm_num
      have := rough 47 (by decide) hbad
      omega
  · rw [show D61 0 1 2 = 24810617841525 by decide] at total he
    rw [show F61 0 1 2 = 49192257950212 by decide] at he
    have sigma : 2*24810617841525*M+2 = 49192257950212*sig M := by rw [mul_assoc]; exact he
    have rem : M % 98384515900424 = 37780849974683 := by
      have h : 24810617841525*M+1 ≡ 0 [MOD 98384515900424] := by
        change (24810617841525*M+1)%98384515900424 = 0%98384515900424
        obtain ⟨k,hk⟩ := divM
        have e : 24810617841525*M+1 = 98384515900424*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24810617841525*37780849974683+1 ≡ 0 [MOD 98384515900424] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 98384515900424 24810617841525 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 37780849974683 ≤ M := rem ▸ Nat.mod_le M 98384515900424
    exact (not_lt_of_ge (by norm_num : 10^21 ≤ 24810617841525*37780849974683)) ((Nat.mul_le_mul_left 24810617841525 ge).trans_lt total)
  · rw [show D61 2 1 0 = 166693213125 by decide] at total he
    rw [show F61 2 1 0 = 332973544046 by decide] at he
    have sigma : 2*166693213125*M+2 = 332973544046*sig M := by rw [mul_assoc]; exact he
    have rem : M % 665947088092 = 523741534559 := by
      have h : 166693213125*M+1 ≡ 0 [MOD 665947088092] := by
        change (166693213125*M+1)%665947088092 = 0%665947088092
        obtain ⟨k,hk⟩ := divM
        have e : 166693213125*M+1 = 665947088092*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 166693213125*523741534559+1 ≡ 0 [MOD 665947088092] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 665947088092 166693213125 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 523741534559 ≤ M := rem ▸ Nat.mod_le M 665947088092
    exact (not_lt_of_ge (by norm_num : 10^21 ≤ 166693213125*523741534559)) ((Nat.mul_le_mul_left 166693213125 ge).trans_lt total)
  · rw [show D61 4 1 0 = 4167330328125 by decide] at total he
    rw [show F61 4 1 0 = 8326896656546 by decide] at he
    have sigma : 2*4167330328125*M+2 = 8326896656546*sig M := by rw [mul_assoc]; exact he
    have rem : M % 16653793313092 = 4044361510427 := by
      have h : 4167330328125*M+1 ≡ 0 [MOD 16653793313092] := by
        change (4167330328125*M+1)%16653793313092 = 0%16653793313092
        obtain ⟨k,hk⟩ := divM
        have e : 4167330328125*M+1 = 16653793313092*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4167330328125*4044361510427+1 ≡ 0 [MOD 16653793313092] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 16653793313092 4167330328125 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 4044361510427 ≤ M := rem ▸ Nat.mod_le M 16653793313092
    exact (not_lt_of_ge (by norm_num : 10^21 ≤ 4167330328125*4044361510427)) ((Nat.mul_le_mul_left 4167330328125 ge).trans_lt total)


private def divisorsList73 : List ℕ := [1, 3, 5, 9, 15, 17, 25, 41, 45, 51, 73, 75, 85, 123, 153, 205, 219, 225, 255, 289, 365, 369, 425, 615, 657, 697, 765, 867, 1025, 1095, 1241, 1275, 1445, 1825, 1845, 2091, 2601, 2993, 3075, 3285, 3485, 3723, 3825, 4335, 5475, 6205, 6273, 7225, 8979, 9225, 10455, 11169, 11849, 13005, 14965, 16425, 17425, 18615, 21097, 21675, 26937, 31025, 31365, 35547, 44895, 50881, 52275, 55845, 59245, 63291, 65025, 74825, 93075, 105485, 106641, 134685, 152643, 156825, 177735, 189873, 224475, 254405, 279225, 296225, 316455, 457929, 527425, 533205, 673425, 763215, 864977, 888675, 949365, 1272025, 1582275, 2289645, 2594931, 2666025, 3816075, 4324885, 4746825, 7784793, 11448225, 12974655, 21624425, 38923965, 64873275]
set_option maxRecDepth 6000 in
private lemma verified73 : testChain 194619825 9 12 189905043 0 0 divisorsList73 := by decide

private def D73 (a b c : ℕ) := 194619825*(5^a*41^b*73^c)
private def F73 (a b c : ℕ) := 13*geo 5 (2+a)*307*geo 41 (1+b)*geo 73 (1+c)
private lemma sigD73 (a b c : ℕ) : sig (D73 a b c) = F73 a b c := by
  rw [show D73 a b c = 3^2*5^(2+a)*17^2*41^(1+b)*73^(1+c) by unfold D73; rw [pow_add,pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*17^2*41^(1+b)) (73^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 5 73).pow_left _⟩,(by decide : Nat.Coprime 17 73).pow_left _⟩,(by decide : Nat.Coprime 41 73).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*17^2) (41^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 5 41).pow_left _⟩,(by decide : Nat.Coprime 17 41).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (17^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 17).pow_left _,(by decide : Nat.Coprime 5 17).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 17), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 73)]
  rfl

private def choices73 (a b c : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 4 ∧ b = 1 ∧ c = 0)
private instance (a b c : ℕ) : Decidable (choices73 a b c) := by unfold choices73; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable73 : ∀ a : Fin 8, ∀ b : Fin 4, ∀ c : Fin 3,
    D73 a b c*31640625 < 10^21 → Nat.gcd (D73 a b c) (F73 a b c) ∣ 2 → choices73 a b c := by
  decide +kernel

set_option maxHeartbeats 3500000 in
private lemma solve73 {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 194619825*((5^a*41^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (194619825*((5^a*41^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (194619825*((5^a*41^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 194619825*((5^a*41^b*73^c)*M) < 10^21 at total
  have hn : 194619825*M < 10^21 := (Nat.mul_le_mul_left 194619825
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*73^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c0 : Nat.Coprime 194619825 p0 := by
    rw [show 194619825 = 3^2*5^2*17^2*41^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have c1 : Nat.Coprime 194619825 p1 := by
    rw [show 194619825 = 3^2*5^2*17^2*41^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have c2 : Nat.Coprime 194619825 p2 := by
    rw [show 194619825 = 3^2*5^2*17^2*41^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have c3 : Nat.Coprime 194619825 p3 := by
    rw [show 194619825 = 3^2*5^2*17^2*41^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 194619825 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 421875*p3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3
  have mx : bounded 12179490 M := bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 12179490) a0) (bound_pwr P1 (by omega : p1 ≤ 12179490) a1)) (bound_pwr P2 (by omega : p2 ≤ 12179490) a2)) (bound_pwr P3 (by omega : p3 ≤ 12179490) a3)
  have mlow : 31640625 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3
  have lt : D73 a b c*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*73^c ≤ 162393 := by unfold D73 at lt; omega
  have ha : a < 8 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 41^b)) (by positivity : 0 < 73^c)
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 73^c)
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*41^b)
      (Nat.pow_le_pow_right (by decide : 0 < 73) h)
    omega
  have cross : Nat.Coprime (D73 a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 194619825)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 194619825)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 73 ∣ 194619825)).pow_left c⟩⟩
  have rel : 194619825*((5^a*41^b*73^c)*M) = 21624425*((5^a*41^b*73^c)*M)*9 := by ring
  have cop : Nat.Coprime (21624425*((5^a*41^b*73^c)*M)) 9 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide, ⟨⟨⟨(by decide : Nat.Coprime 5 9).pow_left _,
        (by decide : Nat.Coprime 41 9).pow_left _⟩,(by decide : Nat.Coprime 73 9).pow_left _⟩,
      (cp.of_dvd_left (by decide : 9 ∣ 194619825)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 12179490) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 12179490) b))
    (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 12179490) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 75 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 75^7 ≤ 75^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 75^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 75 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 75 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 75 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 75 ≤ p3) a3))
    omega
  have divM : 4 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough (by omega) l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop mx' (by decide) divisorsList73 verified73 start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 194619825] at he
  change 2*(D73 a b c*M)+E = sig (D73 a b c*M) at he
  rw [sig_mul cross,sigD73] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(D73 a b c*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(D73 a b c*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 4) divM) _
    exact (Nat.dvd_add_iff_right left).mpr sum2
  by_cases ne : E ≠ 2
  · clear he
    have h : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
  have eq : E = 2 := not_not.mp ne
  subst E
  exfalso
  have dv : Nat.gcd (D73 a b c) (F73 a b c) ∣ 2 := by
    have left : Nat.gcd (D73 a b c) (F73 a b c) ∣ 2*(D73 a b c*M) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    have all : Nat.gcd (D73 a b c) (F73 a b c) ∣ 2*(D73 a b c*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices73 a b c := viable73 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt dv
  clear dv
  rw [← mul_assoc] at total
  change D73 a b c*M < 10^21 at total
  unfold choices73 at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D73 0 1 0 = 7979412825 by decide] at total he
    rw [show F73 0 1 0 = 15774674942 by decide] at he
    have sigma : 2*7979412825*M+2 = 15774674942*sig M := by rw [mul_assoc]; exact he
    have rem : M % 31549349884 = 31373325319 := by
      have h : 7979412825*M+1 ≡ 0 [MOD 31549349884] := by
        change (7979412825*M+1)%31549349884 = 0%31549349884
        obtain ⟨k,hk⟩ := divM
        have e : 7979412825*M+1 = 31549349884*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7979412825*31373325319+1 ≡ 0 [MOD 31549349884] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 31549349884 7979412825 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have hMmax : M ≤ 125322504541 := by
      have : 7979412825 * M < 7979412825 * (125322504541 + 1) := by linarith only [total]
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
    have hcases : M = 31373325319 ∨ M = 62922675203 ∨ M = 94472025087 := by
      have aux : ∀ n : ℕ, n % 31549349884 = 31373325319 → n ≤ 125322504541 → n = 31373325319 ∨ n = 62922675203 ∨ n = 94472025087 := by
        intro n h1 h2; omega
      exact aux M rem hMmax
    rcases hcases with hM | hM | hM
    · have hbad : 7 ∣ M := by rw [hM]; norm_num
      have := rough 7 (by decide) hbad
      omega
    · have hM' : M = 457 * 4483 * 30713 := by linarith only [hM]
      have hsig : sig M = 63076481808 := by
        rw [hM']
        have c12 : Nat.Coprime 457 4483 := by norm_num
        have c123 : Nat.Coprime (457 * 4483) 30713 := by norm_num
        rw [sig_mul c123, sig_mul c12,
            sig_prime (by norm_num : Nat.Prime 457),
            sig_prime (by norm_num : Nat.Prime 4483),
            sig_prime (by norm_num : Nat.Prime 30713)]
      rw [hsig, hM] at sigma
      norm_num at sigma
    · have hbad : 3 ∣ M := by rw [hM]; norm_num
      have := rough 3 (by decide) hbad
      omega
  · rw [show D73 2 1 0 = 199485320625 by decide] at total he
    rw [show F73 2 1 0 = 397420036442 by decide] at he
    have sigma : 2*199485320625*M+2 = 397420036442*sig M := by rw [mul_assoc]; exact he
    have rem : M % 794840072884 = 102172143803 := by
      have h : 199485320625*M+1 ≡ 0 [MOD 794840072884] := by
        change (199485320625*M+1)%794840072884 = 0%794840072884
        obtain ⟨k,hk⟩ := divM
        have e : 199485320625*M+1 = 794840072884*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 199485320625*102172143803+1 ≡ 0 [MOD 794840072884] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 794840072884 199485320625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 102172143803 ≤ M := rem ▸ Nat.mod_le M 794840072884
    exact (not_lt_of_ge (by norm_num : 10^21 ≤ 199485320625*102172143803)) ((Nat.mul_le_mul_left 199485320625 ge).trans_lt total)
  · rw [show D73 4 1 0 = 4987133015625 by decide] at total he
    rw [show F73 4 1 0 = 9938554073942 by decide] at he
    have sigma : 2*4987133015625*M+2 = 9938554073942*sig M := by rw [mul_assoc]; exact he
    have rem : M % 19877108147884 = 10459052931247 := by
      have h : 4987133015625*M+1 ≡ 0 [MOD 19877108147884] := by
        change (4987133015625*M+1)%19877108147884 = 0%19877108147884
        obtain ⟨k,hk⟩ := divM
        have e : 4987133015625*M+1 = 19877108147884*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4987133015625*10459052931247+1 ≡ 0 [MOD 19877108147884] := by norm_num [Nat.ModEq]
      exact Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.gcd 19877108147884 4987133015625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 10459052931247 ≤ M := rem ▸ Nat.mod_le M 19877108147884
    exact (not_lt_of_ge (by norm_num : 10^21 ≤ 4987133015625*10459052931247)) ((Nat.mul_le_mul_left 4987133015625 ge).trans_lt total)

end OddWeirdH2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨?_, ?_⟩
  · intro xs ys ht _
    obtain ⟨s0,ht,hl0⟩ := ht
    obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
    obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
    obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
    obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
    obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
    obtain rfl := List.forall₂_nil_left_iff.mp s5
    obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
    obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
    obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
    obtain rfl := List.length_eq_zero_iff.mp hl4
    simp only [List.foldr_cons,List.foldr_nil] at ht
    rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
    have eq0 : 2 = e0 := g0 rfl
    subst e0
    have eq2 : 2 = e2 := g2 rfl
    subst e2
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
    intro n hn hw hd
    have en : n = 162627525*((5^a*41^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
    rw [en] at hn hw hd
    exact OddWeirdH2.solve61 (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
  · intro xs ys ht _
    obtain ⟨s0,ht,hl0⟩ := ht
    obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
    obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
    obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
    obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
    obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
    obtain rfl := List.forall₂_nil_left_iff.mp s5
    obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
    obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
    obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
    obtain rfl := List.length_eq_zero_iff.mp hl4
    simp only [List.foldr_cons,List.foldr_nil] at ht
    rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
    have eq0 : 2 = e0 := g0 rfl
    subst e0
    have eq2 : 2 = e2 := g2 rfl
    subst e2
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
    intro n hn hw hd
    have en : n = 194619825*((5^a*41^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
    rw [en] at hn hw hd
    exact OddWeirdH2.solve73 (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
