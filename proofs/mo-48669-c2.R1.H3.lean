import OMAReductions.R_mo_48669_c2_R1

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。
-/

section
open Filter Finset Real
open scoped ArithmeticFunction.Moebius

def OMA_H3_H1_prop : Prop :=
  ∀ k : ℕ, 3072 ≤ k → 300 ≤ log k → ∀ᶠ N : ℕ in atTop, ∀ m : Fin k,
    let R := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
    let T := (k : ℝ) ^ (1/8 : ℝ) / log k
    let P := fun i : Fin k => Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1) + i.val)
    let W := primorial (max (k^3) ((univ.image P).sup id))
    let S := (range ⌊(R : ℝ) ^ (T/k)⌋₊).filter fun r => Squarefree r ∧ r.Coprime W
    let f := fun r : ℕ => 1 / (1 + log k * (k * log r / log R))
    let B := ∑ r ∈ S, f r / r.totient
    let A := ∑ r ∈ S, (f r)^2 / r.totient
    let I := (Fintype.piFinset (fun _ : Fin k => range R)).filter fun r =>
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R)
    let y := fun r : Fin k → ℕ => if r ∈ I then ∏ i, (if r i ∈ S then f (r i) else 0) else 0
    let J := I.filter fun d => d m = 1
    let L := fun d : Fin k → ℕ => (∏ i, (μ (d i) : ℝ) * d i) *
      ∑ r ∈ I, (if ∀ i, d i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0)
    (1/16 : ℝ)*B^2*A^(k-1) ≤ ∑ d ∈ J, ∑ e ∈ J,
      if ∃ i j, i ≠ j ∧ ¬Nat.Coprime (d i) (e j) then 0
      else L d * L e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)

def OMA_H3_H1_1_prop : Prop :=
  ∀ k : ℕ, 3072 ≤ k → 300 ≤ log k → ∀ᶠ N : ℕ in atTop, ∀ m : Fin k,
    let R := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
    let T := (k : ℝ) ^ (1/8 : ℝ) / log k
    let P := fun i : Fin k => Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1) + i.val)
    let W := primorial (max (k^3) ((univ.image P).sup id))
    let S := (range ⌊(R : ℝ) ^ (T/k)⌋₊).filter fun r => Squarefree r ∧ r.Coprime W
    let f := fun r : ℕ => 1 / (1 + log k * (k * log r / log R))
    let B := ∑ r ∈ S, f r / r.totient
    let A := ∑ r ∈ S, (f r)^2 / r.totient
    let I := (Fintype.piFinset (fun _ : Fin k => range R)).filter fun r =>
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R)
    let y := fun r : Fin k → ℕ => if r ∈ I then ∏ i, (if r i ∈ S then f (r i) else 0) else 0
    let J := I.filter fun d => d m = 1
    (∑ u ∈ J, (∑ a ∈ range R, y (Function.update u m a) / a.totient)^2 /
      ∏ i, ((u i).totient : ℝ)) ≥ (1/4 : ℝ)*B^2*A^(k-1)

def OMA_H3_H1_2_prop : Prop :=
  ∀ k : ℕ, 3072 ≤ k → 300 ≤ log k → ∀ᶠ N : ℕ in atTop, ∀ m : Fin k,
    let R := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
    let T := (k : ℝ) ^ (1/8 : ℝ) / log k
    let P := fun i : Fin k => Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1) + i.val)
    let W := primorial (max (k^3) ((univ.image P).sup id))
    let S := (range ⌊(R : ℝ) ^ (T/k)⌋₊).filter fun r => Squarefree r ∧ r.Coprime W
    let f := fun r : ℕ => 1 / (1 + log k * (k * log r / log R))
    let B := ∑ r ∈ S, f r / r.totient
    let A := ∑ r ∈ S, (f r)^2 / r.totient
    let I := (Fintype.piFinset (fun _ : Fin k => range R)).filter fun r =>
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R)
    let y := fun r : Fin k → ℕ => if r ∈ I then ∏ i, (if r i ∈ S then f (r i) else 0) else 0
    let J := I.filter fun d => d m = 1
    (∑ u ∈ J, (∑ a ∈ range R, y (Function.update u m a) / a.totient)^2 /
      ∏ i, ((u i).totient : ℝ)) ≥ (1/4 : ℝ)*B^2*A^(k-1) →
    let L := fun d : Fin k → ℕ => (∏ i, (μ (d i) : ℝ) * d i) *
      ∑ r ∈ I, (if ∀ i, d i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0)
    (1/16 : ℝ)*B^2*A^(k-1) ≤ ∑ d ∈ J, ∑ e ∈ J,
      if ∃ i j, i ≠ j ∧ ¬Nat.Coprime (d i) (e j) then 0
      else L d * L e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)
end

section
namespace OMA_H3_Part1
-- Salt.Brun.M3Expansion
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega
namespace Salt.M3Expansion
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
lemma rad_eq_primeFactors {m ℓ : ℕ} (h : rad m = ℓ) : m.primeFactors = ℓ.primeFactors := by
  rw [← h, rad]
  exact (Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm
lemma rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  rw [rad]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha))
        (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb))).mpr hab)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
end Salt.M3Expansion
end

-- Salt.Brun.CongruenceCounting
section
open Finset
variable (d : ℕ) (S : Finset ℕ)
lemma block_mod_bij (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) = Finset.range d := by
  have hinj : Set.InjOn (· % d) (Finset.Ico (N + 1) (N + 1 + d) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only at hab
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hcard : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)).card = d := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hsub : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) ⊆ Finset.range d := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨n, _, rfl⟩ := hr
    simp [Nat.mod_lt _ hd]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
lemma block_count (hd : 0 < d) (N : ℕ) :
    ((Finset.Ico (N + 1) (N + 1 + d)).filter (fun n => n % d ∈ S)).card
      = (S ∩ Finset.range d).card := by
  apply Finset.card_bij (fun n _ => n % d)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    exact ⟨hn.2, Nat.mod_lt _ hd⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  · intro r hr
    simp only [Finset.mem_inter, Finset.mem_range] at hr
    have hex : r ∈ (Finset.Ico (N + 1) (N + 1 + d)).image (· % d) := by
      rw [block_mod_bij N d hd]; simp [hr.2]
    simp only [Finset.mem_image] at hex
    obtain ⟨n, hn, hnr⟩ := hex
    exact ⟨n, by simp only [Finset.mem_filter]; exact ⟨hn, hnr ▸ hr.1⟩, hnr⟩
end

-- Salt.Maynard.PhiAtom
section
open Finset
open Salt.M3Expansion (rad rad_squarefree rad_eq_primeFactors)
namespace Salt.Maynard
def sqfCop (x B : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun r => Squarefree r ∧ Nat.Coprime r B)
noncomputable def phiAtomSum (x B : ℕ) : ℝ :=
  ∑ r ∈ sqfCop x B, (1 : ℝ) / (Nat.totient r)
noncomputable def copHarmonic (x B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range x).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
lemma totient_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) h
lemma totient_squarefree_cast {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  rw [totient_squarefree hr, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  push_cast [Nat.cast_sub h1]
  ring
lemma geom_inv_bound {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((p : ℝ))⁻¹ ^ j ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := ((p : ℝ))⁻¹ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, inv_lt_one_iff₀]; right; linarith
  have hshift : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, r ^ j = r * ∑ j ∈ Finset.range N, r ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]; ring
  rw [hshift K]
  have hgeo : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  calc r * ∑ j ∈ Finset.range K, r ^ j
      ≤ r * (1 - r)⁻¹ := by exact mul_le_mul_of_nonneg_left hgeo hr0
    _ = ((p : ℝ) - 1)⁻¹ := by
        rw [hr]
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have h1 : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← mul_inv]
        congr 1
        rw [mul_sub, mul_inv_cancel₀ hpne, mul_one]
lemma inv_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ((m : ℝ))⁻¹ = ∏ p ∈ m.primeFactors, ((p : ℝ))⁻¹ ^ (m.factorization p) := by
  have hprodnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden : ∏ p ∈ m.primeFactors, ((p : ℝ)) ^ (m.factorization p) = (m : ℝ) := by
    have hcast : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hprodnat]
    rw [Nat.cast_prod] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  rw [← hden, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [inv_pow]
lemma fiber_sum_le_inv_totient {x r : ℕ} (hr : Squarefree r) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n < x ∧ rad n = r) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ((Nat.totient r : ℝ))⁻¹ := by
  classical
  let φe : ℕ → (∀ p ∈ r.primeFactors, ℕ) := fun m p _ => m.factorization p
  have hval : ∀ n ∈ F, ((n : ℝ))⁻¹
      = ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (n.factorization (q : ℕ)) := by
    intro n hn
    obtain ⟨hn0, _, hnrad⟩ := hF n hn
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [inv_eq_prod_primeFactors hn0, hpf, ← Finset.prod_attach]
  have hinj : Set.InjOn φe ↑F := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    obtain ⟨ha0, _, harad⟩ := hF a ha
    obtain ⟨hb0, _, hbrad⟩ := hF b hb
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro q
    by_cases hq : q ∈ r.primeFactors
    · exact congrFun (congrFun hab q) hq
    · have hqa : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors harad]
        exact hq
      have hqb : b.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors hbrad]
        exact hq
      rw [hqa, hqb]
  have hsub : F.image φe ⊆ r.primeFactors.pi (fun _ => Finset.Icc 1 x) := by
    refine Finset.forall_mem_image.2 fun n hnF => ?_
    obtain ⟨hn0, hnx, hnrad⟩ := hF n hnF
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [Finset.mem_pi]
    intro p hp
    change n.factorization p ∈ Finset.Icc 1 x
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hpn : p ∈ n.primeFactors := by rw [hpf]; exact hp
      exact (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hpn)
    · have hlt : n.factorization p < n := Nat.factorization_lt p hn0
      omega
  calc ∑ n ∈ F, ((n : ℝ))⁻¹
      = ∑ e ∈ F.image φe,
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun n hn => hval n hn)
    _ ≤ ∑ e ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 x),
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.prod_nonneg (fun q _ => by positivity)
    _ = ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.Icc 1 x, ((p : ℝ))⁻¹ ^ j :=
        (Finset.prod_sum r.primeFactors (fun _ => Finset.Icc 1 x)
          (fun p j => ((p : ℝ))⁻¹ ^ j)).symm
    _ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro p hp
          exact geom_inv_bound (Nat.prime_of_mem_primeFactors hp) x
    _ = ((Nat.totient r : ℝ))⁻¹ := by
        rw [totient_squarefree_cast hr, ← Finset.prod_inv_distrib]
lemma copHarmonic_eq (x B : ℕ) :
    copHarmonic x B
      = ∑ n ∈ (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B), ((n : ℝ))⁻¹ := by
  unfold copHarmonic
  simp_rw [one_div]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter, not_and] at hn'
    have : n = 0 := by
      by_contra h0
      exact absurd ⟨h0, hn.2⟩ (hn' hn.1)
    simp [this]
lemma copHarmonic_le_phiAtomSum (x B : ℕ) : copHarmonic x B ≤ phiAtomSum x B := by
  classical
  rw [copHarmonic_eq]
  set dom := (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B) with hdom
  have hmaps : ∀ n ∈ dom, rad n ∈ sqfCop x B := by
    intro n hn
    rw [hdom, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hn0, hncop⟩ := hn
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, rad_squarefree n, Nat.Coprime.coprime_dvd_left hdvd hncop⟩
    calc rad n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      _ < x := hnx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => ((n : ℝ))⁻¹)]
  unfold phiAtomSum
  simp_rw [one_div]
  apply Finset.sum_le_sum
  intro r hr
  rw [sqfCop, Finset.mem_filter] at hr
  refine fiber_sum_le_inv_totient (x := x) hr.2.1 _ (fun n hn => ?_)
  rw [Finset.mem_filter, hdom, Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨hn.1.2.1, hn.1.1, hn.2⟩
def copRes (B : ℕ) : Finset ℕ := (Finset.range B).filter (fun a => Nat.Coprime a B)
lemma coprime_mod_iff {n B : ℕ} : Nat.Coprime (n % B) B ↔ Nat.Coprime n B := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
lemma copRes_card (B : ℕ) : (copRes B).card = Nat.totient B := by
  rw [Nat.totient_eq_card_coprime]
  unfold copRes
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Nat.coprime_comm]
lemma block_coprime_card (B : ℕ) (hB : 0 < B) (j : ℕ) :
    ((Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B)).card
      = Nat.totient B := by
  have h := block_count B (copRes B) hB (j * B)
  have hfilter : (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => n % B ∈ copRes B)
      = (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B) := by
    apply Finset.filter_congr
    intro n _
    simp only [copRes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hc⟩; exact coprime_mod_iff.mp hc
    · intro hc; exact ⟨Nat.mod_lt _ hB, coprime_mod_iff.mpr hc⟩
  have hinter : copRes B ∩ Finset.range B = copRes B :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [hfilter, hinter, copRes_card] at h
  exact h
lemma block_sum_lower (B : ℕ) (hB : 0 < B) (j : ℕ) :
    (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) ≤
      ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n := by
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) * B := by positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / (((j : ℝ) + 1) * B) ≤ (1 : ℝ) / n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 0 < n := by omega
    have h2 : n ≤ (j + 1) * B := by
      have : (j + 1) * B = j * B + B := by ring
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast h1
    · exact_mod_cast h2
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B : ℝ) * ((1 : ℝ) / (((j : ℝ) + 1) * B)) := by ring
    _ ≤ _ := this
lemma block_sum_upper (B : ℕ) (hB : 0 < B) (j : ℕ) (hj : 1 ≤ j) :
    ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) / ((j : ℝ) * B) := by
  have hpos : (0 : ℝ) < (j : ℝ) * B := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (1 : ℝ) / ((j : ℝ) * B) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : j * B < n := by omega
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast h1.le
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) * ((1 : ℝ) / ((j : ℝ) * B)) := this
    _ = (Nat.totient B : ℝ) / ((j : ℝ) * B) := by ring
lemma block_sum_upper_zero (B : ℕ) (hB : 0 < B) :
    ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) := by
  have hle : ∀ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ 1 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 1 ≤ n := by omega
    have h1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [div_le_one (by linarith)]
    exact h1R
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB 0, nsmul_eq_mul, mul_one] at this
  exact this
lemma sum_Icc_mul_eq_sum_blocks (B : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), f n
      = ∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
            f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * B = q * B + B := by ring
    have hsplit : Finset.Icc 1 ((q + 1) * B)
        = Finset.Icc 1 (q * B) ∪ Finset.Ico (q * B + 1) (q * B + 1 + B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, hmul]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * B)) (Finset.Ico (q * B + 1) (q * B + 1 + B)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico] at hn'
      omega
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, Finset.sum_range_succ]
lemma harmonic_real (q : ℕ) :
    ((harmonic q : ℚ) : ℝ) = ∑ j ∈ Finset.range q, ((j : ℝ) + 1)⁻¹ := by
  unfold harmonic
  push_cast
  rfl
lemma sum_block_main (B : ℕ) (q : ℕ) :
    ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := by
  rw [harmonic_real, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
lemma copHarmonic_lower (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ copHarmonic x B := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      have hqx : q * B ≤ x - 1 := Nat.div_mul_le_self (x - 1) B
      exact ⟨by omega, hn.2⟩
    · intro n _ _
      positivity
  have hB1 : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [sum_Icc_mul_eq_sum_blocks]
    exact Finset.sum_le_sum (fun j _ => block_sum_lower B hB0 j)
  have hC : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hD : Real.log x - Real.log B ≤ ((harmonic q : ℚ) : ℝ) := by
    have h1 : Real.log ((q : ℝ) + 1) ≤ ((harmonic q : ℚ) : ℝ) := by
      have h := log_add_one_le_harmonic q
      push_cast at h
      exact h
    have h2 : Real.log x - Real.log B ≤ Real.log ((q : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hBR)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hBR]
      have : (x : ℝ) ≤ ((q + 1) * B : ℕ) := by exact_mod_cast hxq
      push_cast at this
      linarith
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  calc (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      = (Nat.totient B / B : ℝ) * (Real.log x - Real.log B) := by ring
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hD hnn
    _ = ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := hC.symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := hB1
    _ ≤ copHarmonic x B := hA
lemma sum_divisors_inv_totient_ge {r : ℕ} (hr : Squarefree r) :
    (r : ℝ) / (Nat.totient r) ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  have hprime : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
    rw [Nat.cast_prod]
  have hL : (r : ℝ) / (Nat.totient r) = ∏ p ∈ r.primeFactors, (((p : ℝ) - 1)⁻¹ + 1) := by
    rw [totient_squarefree_cast hr, hcast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hL, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  have hval : ∀ t ∈ r.primeFactors.powerset,
      ∏ p ∈ t, ((p : ℝ) - 1)⁻¹ = (1 : ℝ) / (Nat.totient (∏ p ∈ t, p)) := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hdvd : (∏ p ∈ t, p) ∣ r := by
      have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
      rwa [Nat.prod_primeFactors_of_squarefree hr] at h
    have hsq : Squarefree (∏ p ∈ t, p) := hr.squarefree_of_dvd hdvd
    have hpf : (∏ p ∈ t, p).primeFactors = t :=
      Nat.primeFactors_prod (fun p hp => hprime p (ht hp))
    rw [totient_squarefree_cast hsq, hpf, one_div, ← Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hval]
  have hinj : Set.InjOn (fun t => ∏ p ∈ t, p)
      (r.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 h1 t2 h2 h12
    simp only [Finset.mem_coe, Finset.mem_powerset] at h1 h2
    simp only at h12
    have k1 : (∏ p ∈ t1, p).primeFactors = t1 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h1 hp))
    have k2 : (∏ p ∈ t2, p).primeFactors = t2 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h2 hp))
    rw [← k1, ← k2, h12]
  calc ∑ t ∈ r.primeFactors.powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ t, p))
      = ∑ d ∈ r.primeFactors.powerset.image (fun t => ∏ p ∈ t, p),
          (1 : ℝ) / (Nat.totient d) :=
        (Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj).symm
    _ ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [Finset.mem_image] at hd
          obtain ⟨t, ht, rfl⟩ := hd
          rw [Finset.mem_powerset] at ht
          rw [Nat.mem_divisors]
          refine ⟨?_, hr0⟩
          have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
          rwa [Nat.prod_primeFactors_of_squarefree hr] at h
        · intro d _ _
          positivity
lemma inv_totient_le_sum_antidiag {r : ℕ} (hr : Squarefree r) :
    (1 : ℝ) / (Nat.totient r) ≤
      ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hcongr : ∀ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) = 1 / r * (1 / Nat.totient de.1) := by
    intro de hde
    rw [Nat.mem_divisorsAntidiagonal] at hde
    have hprod : (de.1 : ℝ) * de.2 = (r : ℝ) := by exact_mod_cast congrArg Nat.cast hde.1
    rw [hprod, div_mul_div_comm, one_mul]
  have hinj : Set.InjOn Prod.fst (r.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro p1 h1 p2 h2 h12
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at h1 h2
    have h10 : p1.1 ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h1
      exact h1.2 h1.1.symm
    refine Prod.ext h12 ?_
    have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by
      rw [h1.1, h12, h2.1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h10) hmul
  have hsum_eq : ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d)
      = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
    rw [← Nat.image_fst_divisorsAntidiagonal,
      Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj]
  have hφ : (0 : ℝ) < Nat.totient r := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)
  calc (1 : ℝ) / (Nat.totient r) = 1 / r * ((r : ℝ) / (Nat.totient r)) := by
        field_simp
    _ ≤ 1 / r * ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) :=
        mul_le_mul_of_nonneg_left (sum_divisors_inv_totient_ge hr) (by positivity)
    _ = 1 / r * ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
        rw [hsum_eq]
    _ = ∑ de ∈ r.divisorsAntidiagonal, 1 / (r : ℝ) * (1 / Nat.totient de.1) :=
        Finset.mul_sum _ _ _
    _ = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
        (Finset.sum_congr rfl hcongr).symm
lemma phiAtomSum_le_mul (x B : ℕ) :
    phiAtomSum x B ≤
      (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
  classical
  have hmem : ∀ r ∈ sqfCop x B, Squarefree r ∧ Nat.Coprime r B ∧ r < x := by
    intro r hr
    rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.2.1, hr.2.2, hr.1⟩
  have h1 : phiAtomSum x B ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
    Finset.sum_le_sum (fun r hr => inv_totient_le_sum_antidiag (hmem r hr).1)
  have hdisj : (↑(sqfCop x B) : Set ℕ).PairwiseDisjoint
      (fun r => r.divisorsAntidiagonal) := by
    intro r1 _ r2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
    exact hne (hp1.1.symm.trans hp2.1)
  have h2 : ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := (Finset.sum_biUnion hdisj).symm
  have h3 : (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal)
      ⊆ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨r, hr, hpr⟩ := hp
    rw [Nat.mem_divisorsAntidiagonal] at hpr
    obtain ⟨hsqr, hcop, hrx⟩ := hmem r hr
    obtain ⟨hprod, hr0⟩ := hpr
    have hd1 : p.1 ∣ r := ⟨p.2, hprod.symm⟩
    have hd2 : p.2 ∣ r := ⟨p.1, by rw [← hprod, mul_comm]⟩
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [Finset.mem_product]
    constructor
    · rw [sqfCop, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd1) hrx, hsqr.squarefree_of_dvd hd1,
        Nat.Coprime.coprime_dvd_left hd1 hcop⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd2) hrx,
        Nat.Coprime.coprime_dvd_left hd2 hcop⟩
  have h4 : ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      ≤ ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h3
    intro de _ _
    positivity
  have h5 : ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
    rw [Finset.sum_product]
    unfold copHarmonic
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [div_mul_div_comm, one_mul]
    congr 1
    ring
  calc phiAtomSum x B
      ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := h1
    _ = _ := h2
    _ ≤ _ := h4
    _ = _ := h5
lemma sum_inv_mul_sqrt_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h1 | h1
    · interval_cases n
      simp [Real.sqrt_one]
    · have ihn := ih h1
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      set a := Real.sqrt n with ha
      set b := Real.sqrt ((n : ℝ) + 1) with hb
      have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
      have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
      have key : (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 / a - 2 / b := by
        have hba : (b - a) * (b + a) = 1 := by linear_combination hb2 - ha2
        have hd2 : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
          rw [div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb0)]
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (2 * a * b) * hba
        rw [hd2, ← hb2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) ha0.le) hb0.le,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hb0.le) hb0.le]
      have htop : (1 : ℝ) / ((((n + 1) : ℕ) : ℝ) * Real.sqrt (((n + 1) : ℕ) : ℝ))
          = (1 : ℝ) / (((n : ℝ) + 1) * b) := by
        rw [hb]
        push_cast
        rfl
      have hsqN : Real.sqrt (((n + 1) : ℕ) : ℝ) = b := by
        rw [hb]
        push_cast
        rfl
      rw [htop, hsqN]
      have hlast : 2 - 2 / a + (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 - 2 / b := by
        linarith [key]
      calc ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d * Real.sqrt d) + 1 / (((n : ℝ) + 1) * b)
          ≤ (2 - 2 / a) + 1 / (((n : ℝ) + 1) * b) := by linarith [ihn]
        _ ≤ 2 - 2 / b := hlast
lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · interval_cases N
    simp
  · have h1 := sum_inv_mul_sqrt_aux N h
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    have h3 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
    have h4 : 0 < 2 / Real.sqrt N := by positivity
    linarith
lemma le_two_mul_totient_sq {d : ℕ} (hd : Squarefree d) :
    d ≤ 2 * Nat.totient d ^ 2 := by
  classical
  have hstep : ∀ p ∈ d.primeFactors, p ≠ 2 → p ≤ (p - 1) ^ 2 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have hk : 2 ≤ p - 1 := by omega
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hk
      _ = (p - 1) ^ 2 := (sq (p - 1)).symm
  rw [totient_squarefree hd]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [← Finset.prod_pow]
  by_cases h2 : 2 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ (fun p => (p - 1) ^ 2) h2]
    have h11 : (2 - 1 : ℕ) ^ 2 = 1 := rfl
    rw [h11, one_mul]
    have hprod : ∏ p ∈ d.primeFactors.erase 2, p
        ≤ ∏ p ∈ d.primeFactors.erase 2, (p - 1) ^ 2 :=
      Finset.prod_le_prod' (fun p hp =>
        hstep p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    exact Nat.mul_le_mul_left _ hprod
  · calc ∏ p ∈ d.primeFactors, p
        ≤ ∏ p ∈ d.primeFactors, (p - 1) ^ 2 :=
          Finset.prod_le_prod' (fun p hp => hstep p hp (fun h => h2 (h ▸ hp)))
      _ ≤ 2 * ∏ p ∈ d.primeFactors, (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
lemma inv_mul_totient_le {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    (1 : ℝ) / (d * Nat.totient d) ≤ Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hφR : (0 : ℝ) < Nat.totient d := by exact_mod_cast hφ
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : Real.sqrt d ≤ Real.sqrt 2 * Nat.totient d := by
    have h1 : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_totient_sq hd
    calc Real.sqrt d ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Nat.totient d := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hφR.le]
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1 : ℝ) * ((d : ℝ) * Real.sqrt d) = (d : ℝ) * Real.sqrt d := one_mul _
    _ ≤ (d : ℝ) * (Real.sqrt 2 * Nat.totient d) := mul_le_mul_of_nonneg_left hsq hdR.le
    _ = Real.sqrt 2 * ((d : ℝ) * Nat.totient d) := by ring
lemma sum_inv_mul_totient_le (x B : ℕ) :
    ∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d) ≤ 4 := by
  classical
  set f : ℕ → ℝ := fun d => (1 : ℝ) / (d * Nat.totient d) with hf
  have hf1 : f 1 = 1 := by simp [hf]
  have hnn : ∀ d, 0 ≤ f d := fun d => by rw [hf]; positivity
  have hsplit : ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := by
    by_cases h : 1 ∈ sqfCop x B
    · exact le_of_eq (Finset.add_sum_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h]
      linarith [hnn 1]
  have herase : ∑ d ∈ (sqfCop x B).erase 1, f d ≤ Real.sqrt 2 * 2 := by
    have hsub : (sqfCop x B).erase 1 ⊆ Finset.Icc 2 x := by
      intro d hd
      have hne := Finset.ne_of_mem_erase hd
      have hmem := Finset.mem_of_mem_erase hd
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hmem
      have h0 : d ≠ 0 := hmem.2.1.ne_zero
      rw [Finset.mem_Icc]
      omega
    calc ∑ d ∈ (sqfCop x B).erase 1, f d
        ≤ ∑ d ∈ (sqfCop x B).erase 1, Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hne := Finset.ne_of_mem_erase hd
          have hmem := Finset.mem_of_mem_erase hd
          rw [sqfCop, Finset.mem_filter] at hmem
          have h0 : d ≠ 0 := hmem.2.1.ne_zero
          exact inv_mul_totient_le hmem.2.1 (by omega)
      _ = Real.sqrt 2 * ∑ d ∈ (sqfCop x B).erase 1, (1 : ℝ) / (d * Real.sqrt d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d * Real.sqrt d) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          positivity
      _ ≤ Real.sqrt 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le x) (Real.sqrt_nonneg 2)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  calc ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := hsplit
    _ ≤ 1 + Real.sqrt 2 * 2 := by rw [hf1]; linarith [herase]
    _ ≤ 4 := by linarith
lemma copHarmonic_upper (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    copHarmonic x B ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : copHarmonic x B ≤
      ∑ n ∈ (Finset.Icc 1 ((q + 1) * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [copHarmonic_eq]
    simp_rw [one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hn.2.2⟩
    · intro n _ _
      positivity
  rw [sum_Icc_mul_eq_sum_blocks B _ (q + 1)] at hA
  rw [Finset.sum_range_succ'] at hA
  have hb0 : ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (Nat.totient B : ℝ) :=
    block_sum_upper_zero B hB0
  have hbj : ∑ j ∈ Finset.range q,
        ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
          (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := by
    apply Finset.sum_le_sum
    intro j _
    have h := block_sum_upper B hB0 (j + 1) (by omega)
    push_cast at h
    exact h
  have hharm : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hlog : ((harmonic q : ℚ) : ℝ) ≤ 1 + Real.log x := by
    have h1 := harmonic_le_one_add_log q
    have h2 : Real.log q ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h]
        norm_num
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      · apply Real.log_le_log (by exact_mod_cast h)
        have hqx : q ≤ x := by
          have := Nat.div_le_self (x - 1) B
          omega
        exact_mod_cast hqx
    linarith
  have hratio : (Nat.totient B / B : ℝ) ≤ 1 := by
    rw [div_le_one hBR]
    exact_mod_cast Nat.totient_le B
  have hratio0 : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  have hmain : (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ)
      ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left hlog hratio0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  calc copHarmonic x B
      ≤ (∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n)
        + ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n := hA
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) + (Nat.totient B : ℝ) := by
        rw [← hharm]
        linarith [hbj, hb0]
    _ ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) + (Nat.totient B : ℝ) := by
        linarith [hmain]
    _ ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
        have : (Nat.totient B / B : ℝ) * (1 + Real.log x)
            = (Nat.totient B / B : ℝ) + (Nat.totient B / B : ℝ) * Real.log x := by ring
        linarith [hratio]
end Salt.Maynard
end

-- Salt.Maynard.Tuple
section
namespace Salt.Maynard
open Finset
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a
theorem Admissible.mono {H H' : Finset ℕ} (hH' : H' ⊆ H) (h : Admissible H) :
    Admissible H' := by
  intro p hp
  obtain ⟨a, ha⟩ := h p hp
  exact ⟨a, fun h hh => ha h (hH' hh)⟩
theorem admissible_of_small_primes {S : Finset ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ S.card → ∃ a : ZMod p, ∀ h ∈ S, (h : ZMod p) ≠ a) :
    Admissible S := by
  intro p hp
  by_cases hpk : p ≤ S.card
  · exact hsmall p hp hpk
  · push Not at hpk
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    have hcard : (S.image (fun h : ℕ => (h : ZMod p))).card < Fintype.card (ZMod p) := by
      calc (S.image (fun h : ℕ => (h : ZMod p))).card ≤ S.card := Finset.card_image_le
        _ < p := hpk
        _ = Fintype.card (ZMod p) := (ZMod.card p).symm
    obtain ⟨a, ha⟩ : ∃ a : ZMod p, a ∉ S.image (fun h : ℕ => (h : ZMod p)) := by
      by_contra hc
      push Not at hc
      have : S.image (fun h : ℕ => (h : ZMod p)) = Finset.univ :=
        Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    exact ⟨a, fun h hh hcontra => ha (hcontra ▸ Finset.mem_image_of_mem _ hh)⟩
def firstIdxAboveK (k : ℕ) : ℕ := Nat.count Nat.Prime (k + 1)
noncomputable def stdSeq (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ))
theorem stdSeq_prime (k : ℕ) (i : Fin k) : (stdSeq k i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
theorem stdSeq_injective (k : ℕ) : Function.Injective (stdSeq k) := by
  intro i j hij
  unfold stdSeq at hij
  have := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective hij
  exact Fin.ext (by omega)
theorem firstIdxAboveK_gt (k : ℕ) : k < Nat.nth Nat.Prime (firstIdxAboveK k) := by
  unfold firstIdxAboveK
  by_contra hle
  push Not at hle
  have hmem : Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1))) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1 ≤ k + 1 := by omega
  have hcount_le : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      ≤ Nat.count Nat.Prime (k + 1) := Nat.count_monotone Nat.Prime hle'
  have heq : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      = Nat.count Nat.Prime (k+1) + 1 := by
    rw [Nat.count_succ, if_pos hmem]
    congr 1
    exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime _
  omega
theorem stdSeq_gt_k (k : ℕ) (i : Fin k) : k < stdSeq k i := by
  unfold stdSeq
  have hbase := firstIdxAboveK_gt k
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [hi0, Nat.add_zero]; exact hbase
  · have : Nat.nth Nat.Prime (firstIdxAboveK k)
        < Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ)) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime) (by omega)
    omega
theorem std_admissible (k : ℕ) : Admissible ((Finset.univ : Finset (Fin k)).image (stdSeq k)) := by
  apply admissible_of_small_primes
  intro p hp hpS
  have hpk : p ≤ k :=
    hpS.trans (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
  refine ⟨0, fun h hh hcontra => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  have hhp := stdSeq_prime k i
  have hhk := stdSeq_gt_k k i
  have hdvd : p ∣ stdSeq k i := (ZMod.natCast_eq_zero_iff _ p).mp hcontra
  have := (Nat.prime_dvd_prime_iff_eq hp hhp).mp hdvd
  omega
private lemma count_le_count_cube (k : ℕ) (hk : 20 ≤ k) :
    Nat.count Nat.Prime (k + 1) + k ≤ Nat.count Nat.Prime (k ^ 3 + 1) := by
  have hk1 : 1 < k := by omega
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk20R : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : 0 < Real.log k := Real.log_pos hkR
  have hlogcube : Real.log ((k:ℝ)^3) = 3 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL : Real.log k ≤ (k:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (k:ℝ) by linarith); linarith
  have hk3nn : (0:ℝ) ≤ (k:ℝ)^3 := by positivity
  have hk3one : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ (by linarith)
  have hlogcube1 : Real.log ((k:ℝ)^3 + 1) ≤ Real.log 2 + 3 * Real.log k := by
    have h1 : (k:ℝ)^3 + 1 ≤ 2 * (k:ℝ)^3 := by linarith [hk3one]
    calc Real.log ((k:ℝ)^3+1) ≤ Real.log (2 * (k:ℝ)^3) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log ((k:ℝ)^3) := by rw [Real.log_mul (by norm_num) (by positivity)]
      _ = Real.log 2 + 3 * Real.log k := by rw [hlogcube]
  have hcubic : 6*(k:ℝ)^2 + 6*(k:ℝ) + 1 ≤ (k:ℝ)^3 / 2 := by
    nlinarith only [hk20R, mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 20 by linarith)
        (sq_nonneg (k : ℝ)), (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e2 : 6*(k:ℝ)*Real.log k ≤ 6*(k:ℝ)^2 := by nlinarith only [hL, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e4 : Real.log ((k:ℝ)^3+1) ≤ 1 + 3*(k:ℝ) := by linarith only [hlogcube1, hL, hlog2le]
  have hk3log2 : (k:ℝ)^3/2 ≤ (k:ℝ)^3 * Real.log 2 := by nlinarith only [hlog2, hk3nn]
  have hkey : (2*(k:ℝ)+1)*(3*Real.log k) ≤ (k:ℝ)^3 * Real.log 2 - Real.log ((k:ℝ)^3+1) := by
    linarith only [hk3log2, e2, hcubic, hlogcube1, hL, hlog2le]
  have hpi := Chebyshev.pi_ge (k ^ 3)
  rw [show ((k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 3 by norm_cast] at hpi
  rw [hlogcube] at hpi
  have h3logk : 0 < 3 * Real.log k := by linarith
  have hpi2 : 2*(k:ℝ)+1 ≤ (Nat.primeCounting (k^3):ℝ) := by
    refine le_trans ?_ hpi
    rw [le_div_iff₀ h3logk]; exact hkey
  have hpc : Nat.primeCounting (k ^ 3) = Nat.count Nat.Prime (k ^ 3 + 1) := rfl
  have hnat : 2 * k + 1 ≤ Nat.primeCounting (k^3) := by
    have : (2*k+1 : ℝ) ≤ (Nat.primeCounting (k^3):ℝ) := by linarith [hpi2]
    exact_mod_cast this
  have hcnt : Nat.count Nat.Prime (k + 1) ≤ k + 1 := Nat.count_le Nat.Prime
  rw [← hpc]; omega
theorem std_sup_le_cube (k : ℕ) (hk : 20 ≤ k) :
    ((Finset.univ : Finset (Fin k)).image (stdSeq k)).sup id ≤ k ^ 3 := by
  have hcnt := count_le_count_cube k hk
  apply Finset.sup_le
  intro h hh
  simp only [id_eq]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  rw [← Nat.lt_succ_iff]
  refine (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp ?_
  change firstIdxAboveK k + (i : ℕ) < Nat.count Nat.Prime (k ^ 3 + 1)
  unfold firstIdxAboveK
  have := i.isLt
  omega
class TupleChoice where
  tup : (k : ℕ) → Fin k → ℕ
  inj : ∀ k, Function.Injective (tup k)
  admissible : ∀ k, Admissible ((Finset.univ : Finset (Fin k)).image (tup k))
  sup_cube : ∀ k, 20 ≤ k → ((Finset.univ : Finset (Fin k)).image (tup k)).sup id ≤ k ^ 3
noncomputable instance (priority := low) stdTuple : TupleChoice :=
  ⟨stdSeq, stdSeq_injective, std_admissible, std_sup_le_cube⟩
section Tuple
variable [TupleChoice]
noncomputable def hSeq (k : ℕ) (i : Fin k) : ℕ := TupleChoice.tup k i
noncomputable def H (k : ℕ) : Finset ℕ := (Finset.univ : Finset (Fin k)).image (hSeq k)
noncomputable def D₀ (k : ℕ) : ℕ := max (k ^ 3) ((H k).sup id)
noncomputable def W (k : ℕ) : ℕ := primorial (D₀ k)
omit [TupleChoice] in
lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq))
    (fun p hp => (hs p hp).squarefree)
theorem W_squarefree (k : ℕ) : Squarefree (W k) := by
  unfold W primorial
  exact prod_primes_squarefree (fun _p hp => (Finset.mem_filter.mp hp).2)
end Tuple
end Salt.Maynard
end

-- Salt.Maynard.Compat
section
namespace Salt.Maynard
variable [TupleChoice]
theorem D₀_lt_of_prime_dvd_coprime {k m : ℕ} (hm : Nat.Coprime m (W k))
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : D₀ k < p := by
  by_contra hle
  push Not at hle
  have hpW : p ∣ W k := by
    unfold W
    exact hp.dvd_primorial_iff.mpr hle
  have hp1 : p ∣ 1 := hm ▸ Nat.dvd_gcd hpm hpW
  exact Nat.Prime.one_lt hp |>.ne' (Nat.dvd_one.mp hp1)
end Salt.Maynard
end

-- Salt.Maynard.KSieve
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
def kSieveIndex (k R W : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range R)).filter
    (fun r => (∀ i, Squarefree (r i)) ∧
              (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
              (∀ i, Nat.Coprime (r i) W) ∧
              (∏ i, r i < R))
omit [TupleChoice] in
theorem Squarefree.pos {n : ℕ} (hn : Squarefree n) : 0 < n :=
  Nat.pos_of_ne_zero hn.ne_zero
omit [TupleChoice] in
theorem mem_kSieveIndex_iff {k R W : ℕ} (r : Fin k → ℕ) :
    r ∈ kSieveIndex k R W ↔
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R) := by
  unfold kSieveIndex
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hpred⟩
    exact hpred
  · intro hpred
    refine ⟨?_, hpred⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hprod : r i ≤ ∏ j, r j :=
      Finset.single_le_prod' (fun j _ => Squarefree.pos (hpred.1 j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt hprod hpred.2.2.2
omit [TupleChoice] in
theorem kSieveIndex_coord_pos {k R W : ℕ} {r} (hr : r ∈ kSieveIndex k R W)
    (i : Fin k) : 0 < r i := by
  rw [mem_kSieveIndex_iff] at hr
  exact Squarefree.pos (hr.1 i)
end Salt.Maynard
end

-- Salt.Maynard.Transfer
section
open Finset
namespace Salt.Maynard
noncomputable def uVal (k R r : ℕ) : ℝ := (k : ℝ) * Real.log r / Real.log R
noncomputable def fWt (k R r : ℕ) : ℝ := 1 / (1 + Real.log (k : ℝ) * uVal k R r)
noncomputable def R0 (k R : ℕ) (T : ℝ) : ℕ := ⌊(R : ℝ) ^ (T / (k : ℝ))⌋₊
noncomputable def A1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) ^ 2 / (Nat.totient r)
noncomputable def B1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) / (Nat.totient r)
noncomputable def A1_1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) ^ 2 * uVal k R r / (Nat.totient r)
noncomputable def A1_2 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) ^ 2 * (uVal k R r) ^ 2 / (Nat.totient r)
lemma uVal_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ uVal k R r := by
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  unfold uVal
  positivity
lemma uVal_le_T {k R W r : ℕ} {T : ℝ} (hk : 1 ≤ k) (hR : 2 ≤ R)
    (hmem : r ∈ sqfCop (R0 k R T) W) : uVal k R r ≤ T := by
  rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hmem
  obtain ⟨hrlt, hsqf, _⟩ := hmem
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hsqf.ne_zero
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hRR : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hlogR : 0 < Real.log R := Real.log_pos hRR
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  set y : ℝ := (R : ℝ) ^ (T / (k : ℝ)) with hy
  have hy0 : (0 : ℝ) ≤ y := (Real.rpow_pos_of_pos hRpos _).le
  have hrY : (r : ℝ) < y := by
    have h1 : (r : ℝ) < ((R0 k R T : ℕ) : ℝ) := by exact_mod_cast hrlt
    have h2 : ((R0 k R T : ℕ) : ℝ) ≤ y := by
      rw [R0, hy]; exact Nat.floor_le hy0
    linarith
  have hlogr : Real.log r ≤ (T / (k : ℝ)) * Real.log R := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have := Real.log_le_log hrpos hrY.le
    rwa [hy, Real.log_rpow hRpos] at this
  unfold uVal
  rw [div_le_iff₀ hlogR]
  calc (k : ℝ) * Real.log r ≤ (k : ℝ) * ((T / (k : ℝ)) * Real.log R) :=
        mul_le_mul_of_nonneg_left hlogr hkR.le
    _ = T * Real.log R := by field_simp
lemma fWt_denom_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    1 ≤ 1 + Real.log (k : ℝ) * uVal k R r := by
  have hu : 0 ≤ uVal k R r := uVal_nonneg hr hR
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  nlinarith [mul_nonneg hlk hu]
lemma fWt_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 < fWt k R r := by
  unfold fWt
  have := fWt_denom_pos (k := k) (R := R) (r := r) hr hR
  positivity
lemma fWt_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ fWt k R r :=
  (fWt_pos hr hR).le
lemma mem_support {k R W r : ℕ} {T : ℝ} (hmem : r ∈ sqfCop (R0 k R T) W) :
    1 ≤ r ∧ 0 < (Nat.totient r : ℝ) := by
  rw [sqfCop, Finset.mem_filter] at hmem
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hmem.2.1.ne_zero
  refine ⟨hr, ?_⟩
  exact_mod_cast Nat.totient_pos.mpr hr
lemma A1_nonneg (k R W : ℕ) (T : ℝ) : 0 ≤ A1 k R W T := by
  apply Finset.sum_nonneg; intro r _; positivity
lemma B1_nonneg (k R W : ℕ) (T : ℝ) (hR : 2 ≤ R) : 0 ≤ B1 k R W T := by
  apply Finset.sum_nonneg; intro r hmem
  have hr := (mem_support hmem).1
  have := fWt_nonneg (k := k) (R := R) (r := r) hr hR
  positivity
lemma A1_1_nonneg (k R W : ℕ) (T : ℝ) (hR : 2 ≤ R) : 0 ≤ A1_1 k R W T := by
  apply Finset.sum_nonneg; intro r hmem
  have hr := (mem_support hmem).1
  have := uVal_nonneg (k := k) (R := R) (r := r) hr hR
  positivity
lemma A1_2_le_Tsq_mul_A1 {k R W : ℕ} {T : ℝ} (hk : 1 ≤ k) (hR : 2 ≤ R) :
    A1_2 k R W T ≤ T ^ 2 * A1 k R W T := by
  unfold A1_2 A1
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro r hmem
  obtain ⟨hr, hφ⟩ := mem_support hmem
  have hu0 : 0 ≤ uVal k R r := uVal_nonneg hr hR
  have huT : uVal k R r ≤ T := uVal_le_T hk hR hmem
  have husq : (uVal k R r) ^ 2 ≤ T ^ 2 := by
    exact pow_le_pow_left₀ hu0 huT 2
  have hf : 0 ≤ (fWt k R r) ^ 2 := by positivity
  have hnum : (fWt k R r) ^ 2 * (uVal k R r) ^ 2 ≤ T ^ 2 * (fWt k R r) ^ 2 := by nlinarith
  rw [← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hφ).mpr hnum
lemma log_R0_le {k R : ℕ} {T : ℝ} (hR : 2 ≤ R) (hR0 : 1 ≤ R0 k R T) :
    Real.log (R0 k R T) ≤ (T / (k : ℝ)) * Real.log R := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith [show (2 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
  have hy0 : (0 : ℝ) ≤ (R : ℝ) ^ (T / (k : ℝ)) := (Real.rpow_pos_of_pos hRpos _).le
  have hR0pos : (0 : ℝ) < (R0 k R T : ℕ) := by exact_mod_cast hR0
  have hle : ((R0 k R T : ℕ) : ℝ) ≤ (R : ℝ) ^ (T / (k : ℝ)) := by
    rw [R0]; exact Nat.floor_le hy0
  have := Real.log_le_log hR0pos hle
  rwa [Real.log_rpow hRpos] at this
lemma phiAtomSum_lower_explicit (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ phiAtomSum x B :=
  le_trans (copHarmonic_lower B hB x hx) (copHarmonic_le_phiAtomSum x B)
lemma phiAtomSum_upper_explicit (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    phiAtomSum x B
      ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by
  have h1 := phiAtomSum_le_mul x B
  have h2 := sum_inv_mul_totient_le x B
  have h3 := copHarmonic_upper B hB x hx
  have hch : 0 ≤ copHarmonic x B := by
    unfold copHarmonic; apply Finset.sum_nonneg; intro n _; positivity
  calc phiAtomSum x B
      ≤ (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := h1
    _ ≤ 4 * copHarmonic x B := mul_le_mul_of_nonneg_right h2 hch
    _ ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1)) := by
        linarith [h3]
    _ = 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by ring
end Salt.Maynard
end

-- Salt.Maynard.TensorA1
section
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def fTilde (k R : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  if r ∈ sqfCop (R0 k R T) (W k) then fWt k R r else 0
noncomputable def yTensor (k R : ℕ) (T : ℝ) (r : Fin k → ℕ) : ℝ :=
  if r ∈ kSieveIndex k R (W k) then ∏ i, fTilde k R T (r i) else 0
end Salt.Maynard
end

-- Salt.Maynard.S2Tensor
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
lemma fTilde_nonneg (k R : ℕ) (T : ℝ) (r : ℕ) (hR : 2 ≤ R) : 0 ≤ fTilde k R T r := by
  unfold fTilde
  split_ifs with h
  · have hr : 1 ≤ r := by
      rw [sqfCop, Finset.mem_filter] at h
      exact Nat.one_le_iff_ne_zero.mpr h.2.1.ne_zero
    exact fWt_nonneg hr hR
  · exact le_refl 0
noncomputable def Good (k R : ℕ) (m : Fin k) (T : ℝ) : Finset (Fin k → ℕ) :=
  (kSieveIndex k R (W k)).filter (fun u => u m = 1
    ∧ (∀ i, i ≠ m → u i ∈ sqfCop (R0 k R T) (W k))
    ∧ (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)
theorem contraction_factor (k R : ℕ) (m : Fin k) (T : ℝ) (u : Fin k → ℕ) (_hum : u m = 1) :
    (∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ))
      = (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
        * ∑ am ∈ Finset.range R,
            (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
              / (Nat.totient am : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro am _
  rw [yTensor]
  have hprod : (∏ i, fTilde k R T (Function.update u m am i))
      = fTilde k R T am * ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i => fTilde k R T (Function.update u m am i)) (Finset.mem_univ m),
        Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  by_cases hguard : Function.update u m am ∈ kSieveIndex k R (W k)
  · rw [if_pos hguard, if_pos hguard, hprod]; ring
  · rw [if_neg hguard, if_neg hguard]; simp
noncomputable def omitMass (k R : ℕ) (m : Fin k) (T : ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ am ∈ sqfCop (R0 k R T) (W k),
    (if ¬ Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)
      then fWt k R am / (Nat.totient am : ℝ) else 0)
omit [TupleChoice] in
lemma prod_lt_of_sum_uVal_lt {k R : ℕ} (hk : 1 ≤ k) (hR : 2 ≤ R) (r : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ r i) (hsum : (∑ i, uVal k R (r i)) < (k : ℝ)) :
    (∏ i, r i) < R := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hRR : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hlogR : 0 < Real.log R := Real.log_pos hRR
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), ((r i : ℝ)) ≠ 0 := by
    intro i _
    exact_mod_cast Nat.one_le_iff_ne_zero.mp (hpos i)
  set L : ℝ := Real.log (∏ i, (r i : ℝ)) with hLdef
  have hrw : (∑ i, uVal k R (r i)) = (k : ℝ) / Real.log R * L := by
    have hlp : L = ∑ i, Real.log (r i) := by rw [hLdef, Real.log_prod hne]
    rw [hlp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold uVal
    ring
  rw [hrw] at hsum
  have hLlt : L < Real.log R := by
    have hpos' : 0 < (k : ℝ) / Real.log R := div_pos hkR hlogR
    have : (k : ℝ) / Real.log R * L < (k : ℝ) / Real.log R * Real.log R := by
      calc (k : ℝ) / Real.log R * L < (k : ℝ) := hsum
        _ = (k : ℝ) / Real.log R * Real.log R := by field_simp
    exact lt_of_mul_lt_mul_left this hpos'.le
  have hprodpos : (0 : ℝ) < ∏ i, (r i : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hpos i)
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hlt : ∏ i, (r i : ℝ) < (R : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr hLlt
    rwa [hLdef, Real.exp_log hprodpos, Real.exp_log hRpos] at hexp
  exact_mod_cast hlt
lemma update_mem_kSieveIndex_of_Good {k R : ℕ} {m : Fin k} {T : ℝ} (hR : 2 ≤ R)
    {u : Fin k → ℕ} (hu : u ∈ Good k R m T) {am : ℕ}
    (ham : am ∈ sqfCop (R0 k R T) (W k))
    (hcop : Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)) :
    Function.update u m am ∈ kSieveIndex k R (W k) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact m.elim0)
  rw [Good, Finset.mem_filter] at hu
  obtain ⟨huks, _hum, hthr⟩ := hu
  rw [mem_kSieveIndex_iff] at huks
  obtain ⟨hsq_u, hpc_u, hcw_u, _⟩ := huks
  rw [sqfCop, Finset.mem_filter, Finset.mem_range] at ham
  obtain ⟨_ham_lt, hsq_am, hcw_am⟩ := ham
  have hpos_u : ∀ i, 1 ≤ u i := fun i => Squarefree.pos (hsq_u i)
  have hpos_am : 1 ≤ am := Squarefree.pos hsq_am
  have hupd_pos : ∀ i, 1 ≤ Function.update u m am i := by
    intro i
    rcases eq_or_ne i m with rfl | hi
    · rw [Function.update_self]; exact hpos_am
    · rw [Function.update_of_ne hi]; exact hpos_u i
  rw [mem_kSieveIndex_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro i
    rcases eq_or_ne i m with rfl | hi
    · rw [Function.update_self]; exact hsq_am
    · rw [Function.update_of_ne hi]; exact hsq_u i
  ·
    intro i j hij
    have hcop_am : ∀ l, l ≠ m → Nat.Coprime am (u l) := by
      intro l hl
      exact hcop.coprime_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩))
    rcases eq_or_ne i m with rfl | hi
    · rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
      exact hcop_am j (Ne.symm hij)
    · rcases eq_or_ne j m with rfl | hj
      · rw [Function.update_of_ne hi, Function.update_self]
        exact (hcop_am i hi).symm
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]
        exact hpc_u i j hij
  ·
    intro i
    rcases eq_or_ne i m with rfl | hi
    · rw [Function.update_self]; exact hcw_am
    · rw [Function.update_of_ne hi]; exact hcw_u i
  ·
    apply prod_lt_of_sum_uVal_lt hk hR _ hupd_pos
    have hsplit : (∑ i, uVal k R (Function.update u m am i))
        = uVal k R am + ∑ i ∈ Finset.univ.erase m, uVal k R (u i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => uVal k R (Function.update u m am i))
          (Finset.mem_univ m), Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit]
    have ham_mem : am ∈ sqfCop (R0 k R T) (W k) := by
      rw [sqfCop, Finset.mem_filter, Finset.mem_range]
      exact ⟨_ham_lt, hsq_am, hcw_am⟩
    have ham_le : uVal k R am ≤ T := uVal_le_T hk hR ham_mem
    linarith
lemma contraction_ge_B1_sub_omit {k R : ℕ} {m : Fin k} {T : ℝ} (hR : 2 ≤ R)
    {u : Fin k → ℕ} (hu : u ∈ Good k R m T) :
    B1 k R (W k) T - omitMass k R m T u
      ≤ ∑ am ∈ Finset.range R,
          (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
            / (Nat.totient am : ℝ) := by
  have hBsub : B1 k R (W k) T - omitMass k R m T u
      = ∑ am ∈ sqfCop (R0 k R T) (W k),
          (if Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)
            then fWt k R am / (Nat.totient am : ℝ) else 0) := by
    rw [B1, omitMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro am _
    by_cases hc : Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)
    · rw [if_pos hc, if_neg (not_not.mpr hc)]; ring
    · rw [if_neg hc, if_pos hc]; ring
  rw [hBsub]
  have hsub : sqfCop (R0 k R T) (W k) ⊆ Finset.range R := by
    intro am ham
    rw [Finset.mem_range]
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact m.elim0)
    have hu' := hu
    rw [Good, Finset.mem_filter] at hu'
    obtain ⟨huks, _hum, hthr⟩ := hu'
    have hpos_u : ∀ i, 1 ≤ u i := fun i =>
      Squarefree.pos (((mem_kSieveIndex_iff u).mp huks).1 i)
    rw [sqfCop, Finset.mem_filter, Finset.mem_range] at ham
    obtain ⟨_am_lt, hsq_am, hcw_am⟩ := ham
    have hpos_am : 1 ≤ am := Squarefree.pos hsq_am
    have hupd_pos : ∀ i, 1 ≤ Function.update u m am i := by
      intro i
      rcases eq_or_ne i m with rfl | hi
      · rw [Function.update_self]; exact hpos_am
      · rw [Function.update_of_ne hi]; exact hpos_u i
    have hprod : (∏ i, Function.update u m am i) < R := by
      apply prod_lt_of_sum_uVal_lt hk hR _ hupd_pos
      have hsplit : (∑ i, uVal k R (Function.update u m am i))
          = uVal k R am + ∑ i ∈ Finset.univ.erase m, uVal k R (u i) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => uVal k R (Function.update u m am i))
            (Finset.mem_univ m), Function.update_self]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hsplit]
      have ham_mem : am ∈ sqfCop (R0 k R T) (W k) := by
        rw [sqfCop, Finset.mem_filter, Finset.mem_range]
        exact ⟨_am_lt, hsq_am, hcw_am⟩
      have ham_le : uVal k R am ≤ T := uVal_le_T hk hR ham_mem
      linarith
    have : am ≤ ∏ i, Function.update u m am i := by
      have := Finset.single_le_prod' (f := fun i => Function.update u m am i)
        (fun i _ => hupd_pos i) (Finset.mem_univ m)
      rwa [Function.update_self] at this
    omega
  have hnn_range : ∀ am ∈ Finset.range R,
      0 ≤ (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
            / (Nat.totient am : ℝ) := by
    intro am _
    apply div_nonneg _ (Nat.cast_nonneg _)
    split_ifs
    · exact fTilde_nonneg k R T am hR
    · exact le_refl 0
  calc (∑ am ∈ sqfCop (R0 k R T) (W k),
          (if Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)
            then fWt k R am / (Nat.totient am : ℝ) else 0))
      ≤ ∑ am ∈ sqfCop (R0 k R T) (W k),
          (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
            / (Nat.totient am : ℝ) := by
        apply Finset.sum_le_sum
        intro am ham
        by_cases hc : Nat.Coprime am (∏ i ∈ Finset.univ.erase m, u i)
        · rw [if_pos hc]
          have hguard : Function.update u m am ∈ kSieveIndex k R (W k) :=
            update_mem_kSieveIndex_of_Good hR hu ham hc
          have hfT : fTilde k R T am = fWt k R am := by rw [fTilde, if_pos ham]
          rw [if_pos hguard, hfT]
        · rw [if_neg hc]
          exact hnn_range am (hsub ham)
    _ ≤ ∑ am ∈ Finset.range R,
          (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
            / (Nat.totient am : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun am ha _ => hnn_range am ha)
theorem s2_tensor_lower (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R)
    (hB1 : 0 ≤ B1 k R (W k) T)
    (H_main : (1 / 2 : ℝ) * (A1 k R (W k) T) ^ (k - 1)
          ≤ ∑ u ∈ Good k R m T,
              ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ))
    (H_omit : ∑ u ∈ Good k R m T,
          omitMass k R m T u
            * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
        ≤ (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1)) :
    (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ))
      ≥ (1 / 4 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
  rw [ge_iff_le]
  set c : ℝ := B1 k R (W k) T with hc
  set a : ℝ := (A1 k R (W k) T) ^ (k - 1) with ha
  set SW : ℝ := ∑ u ∈ Good k R m T,
      ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) with hSW
  set OW : ℝ := ∑ u ∈ Good k R m T,
      omitMass k R m T u
        * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) with hOW
  have hsubset : Good k R m T ⊆ (kSieveIndex k R (W k)).filter (fun u => u m = 1) := by
    intro u hu
    rw [Good, Finset.mem_filter] at hu
    rw [Finset.mem_filter]
    exact ⟨hu.1, hu.2.1⟩
  have hterm_nonneg : ∀ u : Fin k → ℕ,
      0 ≤ (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ) :=
    fun u => div_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _))
  have step1 :
      (∑ u ∈ Good k R m T,
          (∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
            / ∏ i, (Nat.totient (u i) : ℝ))
        ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            (∑ am ∈ Finset.range R,
                yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
              / ∏ i, (Nat.totient (u i) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun u _ _ => hterm_nonneg u)
  have per_u : ∀ u ∈ Good k R m T,
      (c ^ 2 - 2 * c * omitMass k R m T u)
          * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
        ≤ (∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
            / ∏ i, (Nat.totient (u i) : ℝ) := by
    intro u hu
    have humem := hu
    rw [Good, Finset.mem_filter] at hu
    have hum : u m = 1 := hu.2.1
    have huks : u ∈ kSieveIndex k R (W k) := hu.1
    set P := ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) with hPdef
    set Q := ∑ am ∈ Finset.range R,
        (if Function.update u m am ∈ kSieveIndex k R (W k) then fTilde k R T am else 0)
          / (Nat.totient am : ℝ) with hQdef
    set W_u := ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
      with hWdef
    have hφpos : 0 < ∏ i, (Nat.totient (u i) : ℝ) :=
      Finset.prod_pos (fun i _ => by
        exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos huks i))
    have hPnn : 0 ≤ P := Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T (u i) hR)
    have hWnn : 0 ≤ W_u :=
      Finset.prod_nonneg (fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have homit_nn : 0 ≤ omitMass k R m T u :=
      Finset.sum_nonneg (fun am ham => by
        rw [sqfCop, Finset.mem_filter] at ham
        have hpos : 0 ≤ fWt k R am / (Nat.totient am : ℝ) :=
          div_nonneg (fWt_nonneg (Nat.one_le_iff_ne_zero.mpr ham.2.1.ne_zero) hR)
            (Nat.cast_nonneg _)
        split_ifs <;> first | exact hpos | exact le_rfl)
    have hQnn : 0 ≤ Q :=
      Finset.sum_nonneg (fun am _ => by
        apply div_nonneg _ (Nat.cast_nonneg _)
        split_ifs <;> first | exact fTilde_nonneg k R T am hR | exact le_rfl)
    have hSval : (∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) = P * Q := by
      rw [hPdef, hQdef]; exact contraction_factor k R m T u hum
    have hφsplit : (∏ i, (Nat.totient (u i) : ℝ))
        = ∏ i ∈ Finset.univ.erase m, (Nat.totient (u i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (Nat.totient (u i) : ℝ))
          (Finset.mem_univ m)]
      simp [hum]
    have hPW : P ^ 2 / (∏ i ∈ Finset.univ.erase m, (Nat.totient (u i) : ℝ)) = W_u := by
      rw [hPdef, hWdef, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    have hid : (∑ am ∈ Finset.range R,
          yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ) = Q ^ 2 * W_u := by
      rw [hSval, hφsplit, mul_pow, ← hPW]; ring
    have hQge : c - omitMass k R m T u ≤ Q := by
      rw [hc, hQdef]; exact contraction_ge_B1_sub_omit hR humem
    have hQsq : c ^ 2 - 2 * c * omitMass k R m T u ≤ Q ^ 2 := by
      have hQom : 0 ≤ Q + omitMass k R m T u - c := by linarith
      linarith only [mul_nonneg hB1 hQom, sq_nonneg (Q - c : ℝ)]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hQsq hWnn
  have hsum_ge : c ^ 2 * SW - 2 * c * OW
      ≤ ∑ u ∈ Good k R m T,
          (∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
            / ∏ i, (Nat.totient (u i) : ℝ) := by
    have hsplit : c ^ 2 * SW - 2 * c * OW
        = ∑ u ∈ Good k R m T,
            (c ^ 2 - 2 * c * omitMass k R m T u)
              * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) := by
      rw [hSW, hOW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _; ring
    rw [hsplit]
    exact Finset.sum_le_sum per_u
  have h1 : c ^ 2 * ((1 / 2 : ℝ) * a) ≤ c ^ 2 * SW :=
    mul_le_mul_of_nonneg_left H_main (sq_nonneg c)
  have h2 : 2 * c * OW ≤ 2 * c * ((1 / 8 : ℝ) * c * a) :=
    mul_le_mul_of_nonneg_left H_omit (by linarith)
  have hval : (1 / 4 : ℝ) * c ^ 2 * a
      = c ^ 2 * ((1 / 2 : ℝ) * a) - 2 * c * ((1 / 8 : ℝ) * c * a) := by ring
  have step2 : (1 / 4 : ℝ) * c ^ 2 * a ≤ c ^ 2 * SW - 2 * c * OW := by linarith
  exact le_trans (le_trans step2 hsum_ge) step1
end Salt.Maynard
end

-- Salt.Maynard.HMain
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
lemma fWt_one (k R : ℕ) : fWt k R 1 = 1 := by
  simp [fWt, uVal, Nat.cast_one, Real.log_one]
noncomputable def hmBox (k R : ℕ) (m : Fin k) (T : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i => if i = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
noncomputable def hmW (k R : ℕ) (m : Fin k) (_T : ℝ) (u : Fin k → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.erase m, (fWt k R (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
omit [TupleChoice] in
lemma hmW_nonneg (k R : ℕ) (m : Fin k) (T : ℝ) (u : Fin k → ℕ) : 0 ≤ hmW k R m T u :=
  Finset.prod_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
lemma hmBox_sum (k R : ℕ) (m : Fin k) (T : ℝ) :
    ∑ u ∈ hmBox k R m T, hmW k R m T u = (A1 k R (W k) T) ^ (k - 1) := by
  classical
  have hg1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by
    rw [fWt_one]; simp
  have hrw : ∀ u ∈ hmBox k R m T,
      hmW k R m T u = ∏ i, (fWt k R (u i)) ^ 2 / (Nat.totient (u i) : ℝ) := by
    intro u hu
    simp only [hmBox, Fintype.mem_piFinset] at hu
    have hum : u m = 1 := by
      have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
    rw [hmW]
    have hexp : (∏ i, (fWt k R (u i)) ^ 2 / (Nat.totient (u i) : ℝ))
        = (fWt k R (u m)) ^ 2 / (Nat.totient (u m) : ℝ)
          * ∏ i ∈ Finset.univ.erase m, (fWt k R (u i)) ^ 2 / (Nat.totient (u i) : ℝ) :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => (fWt k R (u i)) ^ 2 / (Nat.totient (u i) : ℝ)) (Finset.mem_univ m)).symm
    rw [hexp, hum, hg1, one_mul]
  rw [Finset.sum_congr rfl hrw]
  simp only [hmBox]
  rw [← Finset.prod_univ_sum
      (fun i : Fin k => if i = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
      (fun _ x => (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
  have hfac : ∀ i : Fin k,
      (∑ x ∈ (if i = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
          (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
        = if i = m then (1 : ℝ) else A1 k R (W k) T := by
    intro i
    by_cases hi : i = m
    · rw [if_pos hi, if_pos hi, Finset.sum_singleton]; exact hg1
    · rw [if_neg hi, if_neg hi]; rfl
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [← Finset.prod_erase (f := fun i => if i = m then (1 : ℝ) else A1 k R (W k) T)
      Finset.univ (if_pos rfl)]
  rw [Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin]
lemma Good_subset_hmBox (k R : ℕ) (m : Fin k) (T : ℝ) :
    Good k R m T ⊆ hmBox k R m T := by
  intro u hu
  rw [Good, Finset.mem_filter] at hu
  obtain ⟨_, hum, hmemS, _⟩ := hu
  simp only [hmBox, Fintype.mem_piFinset]
  intro i
  rcases eq_or_ne i m with rfl | hi
  · rw [if_pos rfl, Finset.mem_singleton]; exact hum
  · rw [if_neg hi]; exact hmemS i hi
lemma mem_Good_of_hmBox (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 1 ≤ k) (hT : 0 ≤ T)
    {u : Fin k → ℕ} (hu : u ∈ hmBox k R m T)
    (hthr : (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) :
    u ∈ Good k R m T := by
  classical
  simp only [hmBox, Fintype.mem_piFinset] at hu
  have hum : u m = 1 := by
    have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
  have hmemS : ∀ i, i ≠ m → u i ∈ sqfCop (R0 k R T) (W k) := by
    intro i hi; have h := hu i; rwa [if_neg hi] at h
  have hsq : ∀ i, Squarefree (u i) := by
    intro i
    rcases eq_or_ne i m with rfl | hi
    · rw [hum]; exact squarefree_one
    · have h := hmemS i hi
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at h; exact h.2.1
  have hcw : ∀ i, Nat.Coprime (u i) (W k) := by
    intro i
    rcases eq_or_ne i m with rfl | hi
    · rw [hum]; exact Nat.coprime_one_left _
    · have h := hmemS i hi
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at h; exact h.2.2
  have hpos : ∀ i, 1 ≤ u i := fun i => Squarefree.pos (hsq i)
  have hprodR : (∏ i, u i) < R := by
    apply prod_lt_of_sum_uVal_lt hk hR u hpos
    have huval_m : uVal k R (u m) = 0 := by rw [hum]; simp [uVal, Nat.cast_one, Real.log_one]
    have hsplit : (∑ i, uVal k R (u i))
        = uVal k R (u m) + ∑ i ∈ Finset.univ.erase m, uVal k R (u i) :=
      (Finset.add_sum_erase Finset.univ (fun i => uVal k R (u i)) (Finset.mem_univ m)).symm
    rw [hsplit, huval_m, zero_add]
    linarith [hthr]
  rw [Good, Finset.mem_filter]
  refine ⟨?_, hum, hmemS, hthr⟩
  rw [mem_kSieveIndex_iff]
  exact ⟨hsq, hcop, hcw, hprodR⟩
end Salt.Maynard
end

-- Salt.Maynard.HOmit
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
private noncomputable def owt (k R : ℕ) (m : Fin k) (T : ℝ) (u : Fin k → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
private def oprod {k : ℕ} (m : Fin k) (u : Fin k → ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.erase m, u i
private lemma owt_eq {k R : ℕ} {m : Fin k} {T : ℝ} (u : Fin k → ℕ) :
    (∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ))
      = owt k R m T u := rfl
private lemma oprod_eq {k : ℕ} {m : Fin k} (u : Fin k → ℕ) :
    (∏ i ∈ Finset.univ.erase m, u i) = oprod m u := rfl
private lemma owt_nonneg (k R : ℕ) (m : Fin k) (T : ℝ) (u : Fin k → ℕ) :
    0 ≤ owt k R m T u :=
  Finset.prod_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
theorem inv_sq_tele (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc (a + 1) b, (((n : ℝ) - 1)⁻¹) ^ 2)
        ≤ ((a : ℝ) - 1)⁻¹ - ((b : ℝ) - 1)⁻¹ := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
      have hstep : (((b + 1 : ℕ) : ℝ) - 1)⁻¹ ^ 2
          ≤ ((b : ℝ) - 1)⁻¹ - (((b + 1 : ℕ) : ℝ) - 1)⁻¹ := by
        push_cast
        have h1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (b : ℝ) := by linarith
        rw [show ((b : ℝ) + 1 - 1) = (b : ℝ) by ring, ← sub_nonneg]
        have hexp : ((b : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ - ((b : ℝ)⁻¹) ^ 2
            = (((b : ℝ)) ^ 2 * ((b : ℝ) - 1))⁻¹ := by
          field_simp
          ring
        rw [hexp]
        have hposm : (0 : ℝ) < ((b : ℝ)) ^ 2 * ((b : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr hposm.le
      linarith [ih]
theorem H_omit_bound (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 1 ≤ k)
    (hD : 16 * k ≤ D₀ k)
    (H_box : ∀ p : ℕ, p.Prime →
        (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)
          ≤ ((k : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1))
    (H_reindex : ∀ p : ℕ, p.Prime →
        (∑ am ∈ sqfCop (R0 k R T) (W k),
            if p ∣ am then fWt k R am / (Nat.totient am : ℝ) else 0)
          ≤ ((p : ℝ) - 1)⁻¹ * B1 k R (W k) T) :
    ∑ u ∈ Good k R m T,
        omitMass k R m T u
          * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
      ≤ (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) := by
  simp only [owt_eq]
  have hAnn : (0 : ℝ) ≤ A1 k R (W k) T := A1_nonneg _ _ _ _
  have hApow : (0 : ℝ) ≤ (A1 k R (W k) T) ^ (k - 1) := pow_nonneg hAnn _
  have hBnn : (0 : ℝ) ≤ B1 k R (W k) T := B1_nonneg k R (W k) T hR
  have hk0 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hf_nonneg : ∀ am ∈ sqfCop (R0 k R T) (W k), 0 ≤ fWt k R am / (Nat.totient am : ℝ) :=
    fun am hmem => div_nonneg (fWt_nonneg (mem_support hmem).1 hR) (Nat.cast_nonneg _)
  have hDk_pos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  have swap1 : (∑ u ∈ Good k R m T, omitMass k R m T u * owt k R m T u)
      = ∑ am ∈ sqfCop (R0 k R T) (W k),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T,
                if ¬ Nat.Coprime am (oprod m u) then owt k R m T u else 0) := by
    have e1 : (∑ u ∈ Good k R m T, omitMass k R m T u * owt k R m T u)
        = ∑ u ∈ Good k R m T, ∑ am ∈ sqfCop (R0 k R T) (W k),
            (if ¬ Nat.Coprime am (oprod m u) then fWt k R am / (Nat.totient am : ℝ) else 0)
              * owt k R m T u := by
      apply Finset.sum_congr rfl; intro u _
      rw [omitMass, Finset.sum_mul]; rfl
    rw [e1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro am _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    split_ifs with hc <;> ring
  have decomp : ∀ am ∈ sqfCop (R0 k R T) (W k),
      (∑ u ∈ Good k R m T, if ¬ Nat.Coprime am (oprod m u) then owt k R m T u else 0)
        ≤ ∑ p ∈ am.primeFactors,
            (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := by
    intro am hammem
    have ham0 : am ≠ 0 := by
      rw [sqfCop, Finset.mem_filter] at hammem; exact hammem.2.1.ne_zero
    calc (∑ u ∈ Good k R m T, if ¬ Nat.Coprime am (oprod m u) then owt k R m T u else 0)
        ≤ ∑ u ∈ Good k R m T,
            ∑ p ∈ am.primeFactors, (if p ∣ oprod m u then owt k R m T u else 0) := by
          apply Finset.sum_le_sum; intro u _
          have hnn : ∀ q : ℕ, 0 ≤ if q ∣ oprod m u then owt k R m T u else 0 :=
            fun q => by split_ifs <;> first | exact owt_nonneg _ _ _ _ _ | exact le_rfl
          by_cases hc : ¬ Nat.Coprime am (oprod m u)
          · rw [if_pos hc]
            have hgcd : Nat.gcd am (oprod m u) ≠ 1 := hc
            obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd hgcd
            have hpam : p ∣ am := hpg.trans (Nat.gcd_dvd_left _ _)
            have hpo : p ∣ oprod m u := hpg.trans (Nat.gcd_dvd_right _ _)
            have hpmem : p ∈ am.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpam, ham0⟩
            calc owt k R m T u = (if p ∣ oprod m u then owt k R m T u else 0) := (if_pos hpo).symm
              _ ≤ ∑ q ∈ am.primeFactors, (if q ∣ oprod m u then owt k R m T u else 0) :=
                  Finset.single_le_sum (fun q _ => hnn q) hpmem
          · rw [if_neg hc]
            exact Finset.sum_nonneg (fun q _ => hnn q)
      _ = ∑ p ∈ am.primeFactors,
            (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) :=
          Finset.sum_comm
  have step2 : (∑ am ∈ sqfCop (R0 k R T) (W k),
        (fWt k R am / (Nat.totient am : ℝ))
          * (∑ u ∈ Good k R m T, if ¬ Nat.Coprime am (oprod m u) then owt k R m T u else 0))
      ≤ ∑ am ∈ sqfCop (R0 k R T) (W k),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ p ∈ am.primeFactors,
                (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)) := by
    apply Finset.sum_le_sum; intro am hammem
    exact mul_le_mul_of_nonneg_left (decomp am hammem) (hf_nonneg am hammem)
  have step3 : (∑ am ∈ sqfCop (R0 k R T) (W k),
        (fWt k R am / (Nat.totient am : ℝ))
          * (∑ p ∈ am.primeFactors,
              (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)))
      = ∑ am ∈ sqfCop (R0 k R T) (W k), ∑ p ∈ am.primeFactors,
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := by
    apply Finset.sum_congr rfl; intro am _; rw [Finset.mul_sum]
  set PS : Finset ℕ := (sqfCop (R0 k R T) (W k)).biUnion (fun am => am.primeFactors) with hPS
  have hext : ∀ am ∈ sqfCop (R0 k R T) (W k),
      (∑ p ∈ am.primeFactors,
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0))
        = ∑ p ∈ PS, if p ∈ am.primeFactors then
              (fWt k R am / (Nat.totient am : ℝ))
                * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) else 0 := by
    intro am hamS
    have hsubset : am.primeFactors ⊆ PS := by
      intro p hp; rw [hPS, Finset.mem_biUnion]; exact ⟨am, hamS, hp⟩
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubset]
  have step4 : (∑ am ∈ sqfCop (R0 k R T) (W k), ∑ p ∈ am.primeFactors,
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0))
      = ∑ p ∈ PS, ∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := by
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_filter]
  have step5 : ∀ p,
      (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0))
        = (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
              fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := by
    intro p; rw [Finset.sum_mul]
  have hp_prime : ∀ p ∈ PS, p.Prime := by
    intro p hp
    rw [hPS, Finset.mem_biUnion] at hp
    obtain ⟨am, _, hpf⟩ := hp
    exact Nat.prime_of_mem_primeFactors hpf
  have hDp : ∀ p ∈ PS,
      (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
          fWt k R am / (Nat.totient am : ℝ))
        ≤ ((p : ℝ) - 1)⁻¹ * B1 k R (W k) T := by
    intro p hp
    have hpp := hp_prime p hp
    have hfeq : (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors)
        = (sqfCop (R0 k R T) (W k)).filter (fun am => p ∣ am) := by
      apply Finset.filter_congr
      intro am hammem
      have ham0 : am ≠ 0 := by
        rw [sqfCop, Finset.mem_filter] at hammem; exact hammem.2.1.ne_zero
      exact ⟨fun h => Nat.dvd_of_mem_primeFactors h,
        fun h => Nat.mem_primeFactors.mpr ⟨hpp, h, ham0⟩⟩
    rw [hfeq, Finset.sum_filter]
    exact H_reindex p hpp
  have hterm_bound : ∀ p ∈ PS,
      (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
          fWt k R am / (Nat.totient am : ℝ))
        * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)
      ≤ ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (((p : ℝ) - 1)⁻¹) ^ 2 := by
    intro p hp
    have hpp := hp_prime p hp
    have hpge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hpinv : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := by
      apply inv_nonneg.mpr; linarith
    have hD1 := hDp p hp
    have hB1 := H_box p hpp
    have hDp_nn : 0 ≤ ∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
        fWt k R am / (Nat.totient am : ℝ) :=
      Finset.sum_nonneg (fun am hh => hf_nonneg am (Finset.mem_filter.mp hh).1)
    have hHp_nn : 0 ≤ ∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0 :=
      Finset.sum_nonneg (fun u _ => by
        split_ifs <;> first | exact owt_nonneg _ _ _ _ _ | exact le_rfl)
    have hbndD_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ * B1 k R (W k) T := mul_nonneg hpinv hBnn
    calc (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
              fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)
        ≤ (((p : ℝ) - 1)⁻¹ * B1 k R (W k) T)
            * (((k : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1)) :=
          mul_le_mul hD1 hB1 hHp_nn hbndD_nn
      _ = ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (((p : ℝ) - 1)⁻¹) ^ 2 := by
          ring
  have ha2 : 2 ≤ D₀ k := by omega
  have hd2 : (2 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast ha2
  have hPStail : (∑ p ∈ PS, (((p : ℝ) - 1)⁻¹) ^ 2) ≤ 2 / (D₀ k : ℝ) := by
    have hsub : PS ⊆ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T) := by
      intro p hp
      rw [hPS, Finset.mem_biUnion] at hp
      obtain ⟨am, hamS, hpf⟩ := hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hpam := Nat.dvd_of_mem_primeFactors hpf
      have hcop : Nat.Coprime am (W k) := by
        rw [sqfCop, Finset.mem_filter] at hamS; exact hamS.2.2
      have hpD : D₀ k < p := D₀_lt_of_prime_dvd_coprime hcop hpp hpam
      have hamlt : am < R0 k R T := by
        rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hamS; exact hamS.1
      have ham0 : 0 < am := by
        rw [sqfCop, Finset.mem_filter] at hamS; exact Nat.pos_of_ne_zero hamS.2.1.ne_zero
      have hple : p ≤ am := Nat.le_of_dvd ham0 hpam
      rw [Finset.mem_Icc]; omega
    have hmono : (∑ p ∈ PS, (((p : ℝ) - 1)⁻¹) ^ 2)
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T), (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    have htel := inv_sq_tele (D₀ k) ha2 (D₀ k + R0 k R T) (Nat.le_add_right _ _)
    have hbpos : (0 : ℝ) ≤ (((D₀ k + R0 k R T : ℕ) : ℝ) - 1)⁻¹ := by
      apply inv_nonneg.mpr
      have : (1 : ℝ) ≤ ((D₀ k + R0 k R T : ℕ) : ℝ) := by
        have : 1 ≤ D₀ k + R0 k R T := by omega
        exact_mod_cast this
      linarith
    have hfin : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
      have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by linarith
      have key : 2 / (D₀ k : ℝ) - ((D₀ k : ℝ) - 1)⁻¹
          = ((D₀ k : ℝ) - 2) / ((D₀ k : ℝ) * ((D₀ k : ℝ) - 1)) := by
        field_simp; ring
      have hnn : 0 ≤ 2 / (D₀ k : ℝ) - ((D₀ k : ℝ) - 1)⁻¹ := by
        rw [key]; exact div_nonneg (by linarith) (mul_pos hDk_pos h1).le
      linarith
    calc (∑ p ∈ PS, (((p : ℝ) - 1)⁻¹) ^ 2)
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T), (((n : ℝ) - 1)⁻¹) ^ 2 := hmono
      _ ≤ ((D₀ k : ℝ) - 1)⁻¹ - (((D₀ k + R0 k R T : ℕ) : ℝ) - 1)⁻¹ := htel
      _ ≤ ((D₀ k : ℝ) - 1)⁻¹ := by linarith
      _ ≤ 2 / (D₀ k : ℝ) := hfin
  have hfinal : ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (2 / (D₀ k : ℝ))
      ≤ (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) := by
    have hDk16 : (16 : ℝ) * (k : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD
    have hBA : 0 ≤ B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) := mul_nonneg hBnn hApow
    have hratio : 2 * ((k : ℝ) - 1) / (D₀ k : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hDk_pos]; linarith
    calc ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (2 / (D₀ k : ℝ))
        = (B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1)) * (2 * ((k : ℝ) - 1) / (D₀ k : ℝ)) := by
          ring
      _ ≤ (B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1)) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hratio hBA
      _ = (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) := by ring
  rw [swap1]
  calc (∑ am ∈ sqfCop (R0 k R T) (W k),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if ¬ Nat.Coprime am (oprod m u) then owt k R m T u else 0))
      ≤ ∑ am ∈ sqfCop (R0 k R T) (W k),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ p ∈ am.primeFactors,
                (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)) := step2
    _ = ∑ am ∈ sqfCop (R0 k R T) (W k), ∑ p ∈ am.primeFactors,
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := step3
    _ = ∑ p ∈ PS, ∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
          (fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) := step4
    _ = ∑ p ∈ PS, (∑ am ∈ (sqfCop (R0 k R T) (W k)).filter (fun am => p ∈ am.primeFactors),
              fWt k R am / (Nat.totient am : ℝ))
            * (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0) :=
          Finset.sum_congr rfl (fun p _ => step5 p)
    _ ≤ ∑ p ∈ PS,
          ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (((p : ℝ) - 1)⁻¹) ^ 2 :=
          Finset.sum_le_sum hterm_bound
    _ = ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1)
          * ∑ p ∈ PS, (((p : ℝ) - 1)⁻¹) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ((k : ℝ) - 1) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) * (2 / (D₀ k : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hPStail
          exact mul_nonneg (mul_nonneg hk0 hBnn) hApow
    _ ≤ (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) := hfinal
omit [TupleChoice] in
lemma fWt_nonneg_all (k R n : ℕ) (hR : 2 ≤ R) : 0 ≤ fWt k R n := by
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hu : 0 ≤ uVal k R n := by
    unfold uVal
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogn) hlogR.le
  have hden : (0 : ℝ) ≤ 1 + Real.log (k : ℝ) * uVal k R n := by linarith only [mul_nonneg hlk hu]
  unfold fWt
  exact div_nonneg zero_le_one hden
omit [TupleChoice] in
lemma fWt_anti (k R : ℕ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → fWt k R b ≤ fWt k R a := by
  intro a b hb hab
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hab hb
  have hab_le : a ≤ b := Nat.le_of_dvd hb hab
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hloga_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab_le)
  have hu_le : uVal k R a ≤ uVal k R b := by
    unfold uVal
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hloga_le (Nat.cast_nonneg k)) (inv_nonneg.mpr hlogR.le)
  have hden_le : 1 + Real.log (k : ℝ) * uVal k R a ≤ 1 + Real.log (k : ℝ) * uVal k R b := by
    have := mul_le_mul_of_nonneg_left hu_le hlk; linarith
  have hua : 0 ≤ uVal k R a := by
    unfold uVal
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg a)) hlogR.le
  have hden_a_pos : (0 : ℝ) < 1 + Real.log (k : ℝ) * uVal k R a := by
    linarith only [mul_nonneg hlk hua]
  unfold fWt
  exact one_div_le_one_div_of_le hden_a_pos hden_le
omit [TupleChoice] in
lemma fWt_sq_anti (k R : ℕ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → (fWt k R b) ^ 2 ≤ (fWt k R a) ^ 2 := by
  intro a b hb hab
  exact pow_le_pow_left₀ (fWt_nonneg_all k R b hR) (fWt_anti k R hR a b hb hab) 2
theorem sqfCop_dvd_reindex (k R : ℕ) (T : ℝ) (p : ℕ) (hp : p.Prime)
    (g : ℕ → ℝ) (hg_nonneg : ∀ n, 0 ≤ g n)
    (hg_anti : ∀ a b : ℕ, 0 < b → a ∣ b → g b ≤ g a) :
    (∑ r ∈ sqfCop (R0 k R T) (W k), if p ∣ r then g r / (Nat.totient r : ℝ) else 0)
      ≤ ((p : ℝ) - 1)⁻¹ * ∑ r ∈ sqfCop (R0 k R T) (W k), g r / (Nat.totient r : ℝ) := by
  classical
  set S := sqfCop (R0 k R T) (W k) with hSdef
  set filt := S.filter (fun r => p ∣ r) with hfilt
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hmem : ∀ r ∈ filt, r < R0 k R T ∧ Squarefree r ∧ Nat.Coprime r (W k) ∧ p ∣ r := by
    intro r hr
    rw [hfilt, Finset.mem_filter] at hr
    obtain ⟨hrS, hpr⟩ := hr
    rw [hSdef, sqfCop, Finset.mem_filter, Finset.mem_range] at hrS
    exact ⟨hrS.1, hrS.2.1, hrS.2.2, hpr⟩
  have hLHS : (∑ r ∈ S, if p ∣ r then g r / (Nat.totient r : ℝ) else 0)
      = ∑ r ∈ filt, g r / (Nat.totient r : ℝ) := (Finset.sum_filter _ _).symm
  rw [hLHS]
  have hb_mem : ∀ r ∈ filt, r / p ∈ S := by
    intro r hr
    obtain ⟨hrlt, hsqf, hcw, hpr⟩ := hmem r hr
    have hbdvd : (r / p) ∣ r := ⟨p, by rw [mul_comm]; exact (Nat.mul_div_cancel' hpr).symm⟩
    rw [hSdef, sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (Nat.div_le_self r p) hrlt,
      Squarefree.squarefree_of_dvd hbdvd hsqf, Nat.Coprime.coprime_dvd_left hbdvd hcw⟩
  have hterm : ∀ r ∈ filt,
      g r / (Nat.totient r : ℝ) ≤ ((p : ℝ) - 1)⁻¹ * (g (r / p) / (Nat.totient (r / p) : ℝ)) := by
    intro r hr
    obtain ⟨hrlt, hsqf, hcw, hpr⟩ := hmem r hr
    set b := r / p with hbdef
    have hrpb : r = p * b := (Nat.mul_div_cancel' hpr).symm
    have hrpos : 0 < r := Nat.pos_of_ne_zero hsqf.ne_zero
    have hbpos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · rw [hb0, mul_zero] at hrpb; omega
      · exact hb0
    have hpnb : ¬ p ∣ b := by
      intro hpb
      have hpp : p * p ∣ r := by rw [hrpb]; exact mul_dvd_mul_left p hpb
      have hu : IsUnit p := hsqf p hpp
      rw [Nat.isUnit_iff] at hu
      have := hp.two_le
      omega
    have hcop_pb : Nat.Coprime p b := (hp.coprime_iff_not_dvd).mpr hpnb
    have hφr : (Nat.totient r : ℝ) = ((p : ℝ) - 1) * (Nat.totient b : ℝ) := by
      have h1 : Nat.totient r = (p - 1) * Nat.totient b := by
        rw [hrpb, Nat.totient_mul hcop_pb, Nat.totient_prime hp]
      rw [h1, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hφb : (0 : ℝ) < (Nat.totient b : ℝ) := by
      have : 0 < Nat.totient b := Nat.totient_pos.mpr hbpos
      exact_mod_cast this
    have hgle : g r ≤ g b := by
      rw [hrpb]
      exact hg_anti b (p * b) (by rw [← hrpb]; exact hrpos) (dvd_mul_left b p)
    rw [hφr, div_le_iff₀ (mul_pos hp1 hφb)]
    have hne1 : ((p : ℝ) - 1) ≠ 0 := ne_of_gt hp1
    have hne2 : (Nat.totient b : ℝ) ≠ 0 := ne_of_gt hφb
    have hrewrite : ((p : ℝ) - 1)⁻¹ * (g b / (Nat.totient b : ℝ))
        * (((p : ℝ) - 1) * (Nat.totient b : ℝ)) = g b := by
      field_simp
    rw [hrewrite]; exact hgle
  calc (∑ r ∈ filt, g r / (Nat.totient r : ℝ))
      ≤ ∑ r ∈ filt, ((p : ℝ) - 1)⁻¹ * (g (r / p) / (Nat.totient (r / p) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((p : ℝ) - 1)⁻¹ * ∑ r ∈ filt, g (r / p) / (Nat.totient (r / p) : ℝ) := by
        rw [Finset.mul_sum]
    _ = ((p : ℝ) - 1)⁻¹ * ∑ b ∈ filt.image (fun r => r / p), g b / (Nat.totient b : ℝ) := by
        congr 1
        have hinj : Set.InjOn (fun r => r / p) (filt : Set ℕ) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe] at hx hy
          obtain ⟨_, _, _, hpx⟩ := hmem x hx
          obtain ⟨_, _, _, hpy⟩ := hmem y hy
          have e1 : p * (x / p) = x := Nat.mul_div_cancel' hpx
          have e2 : p * (y / p) = y := Nat.mul_div_cancel' hpy
          have hxy' : x / p = y / p := hxy
          rw [← e1, ← e2, hxy']
        rw [Finset.sum_image hinj]
    _ ≤ ((p : ℝ) - 1)⁻¹ * ∑ b ∈ S, g b / (Nat.totient b : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp1.le)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          rw [Finset.mem_image] at hb
          obtain ⟨r, hr, rfl⟩ := hb
          exact hb_mem r hr
        · intro b _ _
          exact div_nonneg (hg_nonneg b) (Nat.cast_nonneg _)
private lemma hmBox_restrict_coord (k R : ℕ) (m : Fin k) (T : ℝ) (p : ℕ)
    (i₀ : Fin k) (hi₀ : i₀ ≠ m) :
    (∑ u ∈ hmBox k R m T, if p ∣ u i₀ then hmW k R m T u else 0)
      = (∑ x ∈ sqfCop (R0 k R T) (W k),
            if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          * (A1 k R (W k) T) ^ (k - 2) := by
  classical
  have hG1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  have hsummand : ∀ u ∈ hmBox k R m T,
      (if p ∣ u i₀ then hmW k R m T u else 0)
        = ∏ j, (if j = i₀ then
                  (if p ∣ u j then (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) else 0)
                else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
    intro u hu
    simp only [hmBox, Fintype.mem_piFinset] at hu
    have hum : u m = 1 := by
      have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
    have hmWu : hmW k R m T u = ∏ j, (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) := by
      rw [hmW, ← Finset.mul_prod_erase Finset.univ
            (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ m),
          hum, hG1, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i₀ then
                      (if p ∣ u j then (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) else 0)
                    else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i₀),
      if_pos rfl,
      Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])]
    by_cases hd : p ∣ u i₀
    · rw [if_pos hd, if_pos hd, hmWu,
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i₀)]
    · rw [if_neg hd, if_neg hd, zero_mul]
  rw [Finset.sum_congr rfl hsummand]
  simp only [hmBox]
  rw [← Finset.prod_univ_sum
        (fun i : Fin k => if i = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
        (fun j x => if j = i₀ then
                      (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
                    else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
  have hfac : ∀ j : Fin k,
      (∑ x ∈ (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
          if j = i₀ then (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
                    else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
        = if j = i₀ then
            (∑ x ∈ sqfCop (R0 k R T) (W k),
                if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          else (if j = m then (1 : ℝ) else A1 k R (W k) T) := by
    intro j
    by_cases hj : j = i₀
    · have hjm : j ≠ m := by rw [hj]; exact hi₀
      rw [if_pos hj, if_neg hjm]
      exact Finset.sum_congr rfl (fun x _ => if_pos hj)
    · rw [if_neg hj]
      by_cases hjm : j = m
      · rw [if_pos hjm, if_pos hjm, Finset.sum_singleton, if_neg hj]
        exact hG1
      · rw [if_neg hjm, if_neg hjm]
        exact Finset.sum_congr rfl (fun x _ => if_neg hj)
  rw [Finset.prod_congr rfl (fun j _ => hfac j),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i₀ then
                  (∑ x ∈ sqfCop (R0 k R T) (W k),
                      if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
                else (if j = m then (1 : ℝ) else A1 k R (W k) T)) (Finset.mem_univ i₀),
    if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])]
  have hm_mem : m ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨fun h => hi₀ h.symm, Finset.mem_univ m⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j => if j = m then (1 : ℝ) else A1 k R (W k) T) hm_mem,
    if_pos rfl, one_mul,
    Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]),
    Finset.prod_const, Finset.card_erase_of_mem hm_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  congr 1
theorem H_reindex_proof (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) (p : ℕ) (hp : p.Prime) :
    (∑ am ∈ sqfCop (R0 k R T) (W k),
        if p ∣ am then fWt k R am / (Nat.totient am : ℝ) else 0)
      ≤ ((p : ℝ) - 1)⁻¹ * B1 k R (W k) T := by
  have h := sqfCop_dvd_reindex k R T p hp (fun x => fWt k R x)
      (fun n => fWt_nonneg_all k R n hR) (fWt_anti k R hR)
  simpa only [B1] using h
theorem H_box_proof (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (p : ℕ) (hp : p.Prime) :
    (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)
      ≤ ((k : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1) := by
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact m.elim0)
  have hAnn : (0 : ℝ) ≤ A1 k R (W k) T := A1_nonneg _ _ _ _
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hconv : (∑ u ∈ Good k R m T, if p ∣ oprod m u then owt k R m T u else 0)
      = ∑ u ∈ Good k R m T, if p ∣ oprod m u then hmW k R m T u else 0 := by
    apply Finset.sum_congr rfl; intro u hu
    have hval : owt k R m T u = hmW k R m T u := by
      rw [owt, hmW]
      rw [Good, Finset.mem_filter] at hu
      apply Finset.prod_congr rfl; intro i hi
      rw [fTilde, if_pos (hu.2.2.1 i (Finset.ne_of_mem_erase hi))]
    rw [hval]
  rw [hconv]
  have hext : (∑ u ∈ Good k R m T, if p ∣ oprod m u then hmW k R m T u else 0)
      ≤ ∑ u ∈ hmBox k R m T, if p ∣ oprod m u then hmW k R m T u else 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Good_subset_hmBox k R m T)
    intro u _ _; split_ifs
    · exact hmW_nonneg k R m T u
    · exact le_rfl
  have hunion : (∑ u ∈ hmBox k R m T, if p ∣ oprod m u then hmW k R m T u else 0)
      ≤ ∑ i ∈ Finset.univ.erase m,
          ∑ u ∈ hmBox k R m T, if p ∣ u i then hmW k R m T u else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro u _
    by_cases hd : p ∣ oprod m u
    · rw [if_pos hd]
      have hdvd : p ∣ ∏ i ∈ Finset.univ.erase m, u i := by rw [oprod_eq]; exact hd
      obtain ⟨i, hi_mem, hi_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hnn : ∀ j ∈ Finset.univ.erase m, 0 ≤ (if p ∣ u j then hmW k R m T u else 0) := by
        intro j _; split_ifs
        · exact hmW_nonneg k R m T u
        · exact le_rfl
      calc hmW k R m T u = (if p ∣ u i then hmW k R m T u else 0) := (if_pos hi_dvd).symm
        _ ≤ ∑ j ∈ Finset.univ.erase m, if p ∣ u j then hmW k R m T u else 0 :=
            Finset.single_le_sum hnn hi_mem
    · rw [if_neg hd]
      exact Finset.sum_nonneg (fun i _ => by split_ifs; exacts [hmW_nonneg k R m T u, le_rfl])
  have hper : ∀ i ∈ Finset.univ.erase m,
      (∑ u ∈ hmBox k R m T, if p ∣ u i then hmW k R m T u else 0)
        ≤ ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1) := by
    intro i hi_mem
    have hi : i ≠ m := Finset.ne_of_mem_erase hi_mem
    have hk2 : 2 ≤ k := by
      have h1 : 1 ≤ (Finset.univ.erase m).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [hmBox_restrict_coord k R m T p i hi]
    have hreindex : (∑ x ∈ sqfCop (R0 k R T) (W k),
          if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
        ≤ ((p : ℝ) - 1)⁻¹ * A1 k R (W k) T := by
      have h := sqfCop_dvd_reindex k R T p hp (fun x => (fWt k R x) ^ 2)
          (fun n => sq_nonneg (fWt k R n)) (fWt_sq_anti k R hR)
      simpa only [A1] using h
    have hpow : (k - 2) + 1 = k - 1 := by omega
    calc (∑ x ∈ sqfCop (R0 k R T) (W k),
              if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
            * (A1 k R (W k) T) ^ (k - 2)
        ≤ (((p : ℝ) - 1)⁻¹ * A1 k R (W k) T) * (A1 k R (W k) T) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hreindex (pow_nonneg hAnn _)
      _ = ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1) := by
          rw [mul_assoc, ← pow_succ', hpow]
  calc (∑ u ∈ Good k R m T, if p ∣ oprod m u then hmW k R m T u else 0)
      ≤ ∑ u ∈ hmBox k R m T, if p ∣ oprod m u then hmW k R m T u else 0 := hext
    _ ≤ ∑ i ∈ Finset.univ.erase m,
          ∑ u ∈ hmBox k R m T, if p ∣ u i then hmW k R m T u else 0 := hunion
    _ ≤ ∑ i ∈ Finset.univ.erase m, ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1) :=
        Finset.sum_le_sum hper
    _ = ((k : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ * (A1 k R (W k) T) ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
        ring
theorem H_omit_bound_closed (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 1 ≤ k)
    (hD : 16 * k ≤ D₀ k) :
    ∑ u ∈ Good k R m T,
        omitMass k R m T u
          * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
      ≤ (1 / 8 : ℝ) * B1 k R (W k) T * (A1 k R (W k) T) ^ (k - 1) :=
  H_omit_bound k R m T hR hk hD
    (fun p hp => H_box_proof k R m T hR p hp)
    (fun p hp => H_reindex_proof k R T hR p hp)
end Salt.Maynard
end

-- Salt.Maynard.TransferSharp
section
open Finset MeasureTheory intervalIntegral
namespace Salt.Maynard
noncomputable def bParam (k R : ℕ) : ℝ := (k : ℝ) * Real.log k / Real.log R
noncomputable def sF (k R : ℕ) (t : ℝ) : ℝ := 1 + bParam k R * Real.log t
noncomputable def g1F (k R : ℕ) (t : ℝ) : ℝ := (sF k R t)⁻¹
noncomputable def g2F (k R : ℕ) (t : ℝ) : ℝ := (sF k R t)⁻¹ ^ 2
noncomputable def g1D (k R : ℕ) (t : ℝ) : ℝ := -(bParam k R / t) * (sF k R t)⁻¹ ^ 2
noncomputable def g2D (k R : ℕ) (t : ℝ) : ℝ :=
  -(2 * bParam k R / t) * (sF k R t)⁻¹ ^ 3
noncomputable def G1F (k R : ℕ) (t : ℝ) : ℝ := (bParam k R)⁻¹ * Real.log (sF k R t)
noncomputable def G2F (k R : ℕ) (t : ℝ) : ℝ := -((bParam k R)⁻¹ * (sF k R t)⁻¹)
noncomputable def errB1 (_k W : ℕ) : ℝ :=
  (Nat.totient W / W : ℝ) * (Real.log 2 + Real.log W)
noncomputable def errA1 (_k W : ℕ) : ℝ :=
  1 + 8 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1)
lemma bParam_pos {k R : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R) : 0 < bParam k R := by
  have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h2 : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold bParam
  positivity
lemma fWt_eq_g1F (k R r : ℕ) : fWt k R r = g1F k R r := by
  unfold fWt g1F sF bParam uVal
  rw [one_div]
  congr 1
  ring
lemma fWt_sq_eq_g2F (k R r : ℕ) : fWt k R r ^ 2 = g2F k R r := by
  rw [fWt_eq_g1F]; rfl
lemma one_le_sF {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ sF k R t := by
  have h := mul_nonneg hB (Real.log_nonneg ht)
  unfold sF
  linarith
lemma sF_pos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 < sF k R t :=
  lt_of_lt_of_le one_pos (one_le_sF hB ht)
lemma g1F_nonneg {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ g1F k R t := by
  have := sF_pos hB ht
  unfold g1F
  positivity
lemma g1F_le_one {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1F k R t ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sF hB ht)
lemma g2F_nonneg (k R : ℕ) (t : ℝ) : 0 ≤ g2F k R t := by
  unfold g2F
  positivity
lemma g2F_le_one {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g2F k R t ≤ 1 := by
  have h0 := g1F_nonneg hB ht
  have h1 := g1F_le_one hB ht
  unfold g2F
  unfold g1F at h0 h1
  nlinarith only [h0, h1]
theorem A1_1_upper_split (k R W : ℕ) (T : ℝ) (hk : 3 ≤ k) (hR : 2 ≤ R) :
    A1_1 k R W T ≤ (Real.log k)⁻¹ * (A1 k R W T + B1 k R W T) := by
  have hA : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  unfold A1_1 A1 B1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hmem
  obtain ⟨hr, hφ⟩ := mem_support hmem
  have hu : 0 ≤ uVal k R r := uVal_nonneg hr hR
  have hd1 : 1 ≤ 1 + Real.log (k : ℝ) * uVal k R r := fWt_denom_pos hr hR
  have hkey : Real.log (k : ℝ) * (fWt k R r ^ 2 * uVal k R r)
      ≤ fWt k R r ^ 2 + fWt k R r := by
    unfold fWt
    set d : ℝ := 1 + Real.log (k : ℝ) * uVal k R r with hd
    have hd0 : (0 : ℝ) < d := by linarith
    have e1 : Real.log (k : ℝ) * ((1 / d) ^ 2 * uVal k R r) = (d - 1) / d ^ 2 := by
      have : Real.log (k : ℝ) * uVal k R r = d - 1 := by rw [hd]; ring
      rw [← this]
      field_simp
    have e2 : (1 / d) ^ 2 + 1 / d = (1 + d) / d ^ 2 := by
      field_simp
    rw [e1, e2]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  have h3 : fWt k R r ^ 2 * uVal k R r
      ≤ (Real.log (k : ℝ))⁻¹ * (fWt k R r ^ 2 + fWt k R r) := by
    rw [inv_mul_eq_div, le_div_iff₀ hA, mul_comm]
    exact hkey
  calc fWt k R r ^ 2 * uVal k R r / (Nat.totient r : ℝ)
      ≤ (Real.log (k : ℝ))⁻¹ * (fWt k R r ^ 2 + fWt k R r) / (Nat.totient r : ℝ) :=
        (div_le_div_iff_of_pos_right hφ).mpr h3
    _ = (Real.log (k : ℝ))⁻¹
          * (fWt k R r ^ 2 / (Nat.totient r : ℝ) + fWt k R r / (Nat.totient r : ℝ)) := by
        ring
lemma hasDerivAt_sF (k R : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (sF k R) (bParam k R / t) t := by
  have h := ((Real.hasDerivAt_log ht).const_mul (bParam k R)).const_add 1
  rwa [div_eq_mul_inv]
lemma hasDerivAt_g1F {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (g1F k R) (g1D k R t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB ht).ne'
  have h := (hasDerivAt_sF k R ht0).inv hsne
  have hval : -(bParam k R / t) / sF k R t ^ 2 = g1D k R t := by
    unfold g1D
    rw [div_eq_mul_inv, inv_pow]
  rw [hval] at h
  exact h
lemma hasDerivAt_g2F {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (g2F k R) (g2D k R t) t := by
  have h := (hasDerivAt_g1F hB ht).pow 2
  have hval : (2 : ℕ) * g1F k R t ^ (2 - 1) * g1D k R t = g2D k R t := by
    unfold g1F g1D g2D
    ring
  rw [hval] at h
  exact h
lemma hasDerivAt_G1F {k R : ℕ} (hB : 0 < bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (G1F k R) (g1F k R t / t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB.le ht).ne'
  have h := ((Real.hasDerivAt_log hsne).comp t (hasDerivAt_sF k R ht0)).const_mul
    (bParam k R)⁻¹
  have hval : (bParam k R)⁻¹ * ((sF k R t)⁻¹ * (bParam k R / t)) = g1F k R t / t := by
    unfold g1F
    field_simp
  rw [hval] at h
  exact h
lemma hasDerivAt_G2F {k R : ℕ} (hB : 0 < bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (G2F k R) (g2F k R t / t) t := by
  have h := ((hasDerivAt_g1F hB.le ht).const_mul (bParam k R)⁻¹).neg
  have hval : -((bParam k R)⁻¹ * g1D k R t) = g2F k R t / t := by
    have ht0 : t ≠ 0 := by positivity
    unfold g1D g2F
    field_simp
  rw [hval] at h
  exact h
lemma continuousOn_sF (k R : ℕ) {s : Set ℝ} (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (sF k R) s :=
  continuousOn_const.add (continuousOn_const.mul (continuousOn_id.log hs))
lemma continuousOn_g1D {k R : ℕ} (hB : 0 ≤ bParam k R) {b : ℝ} :
    ContinuousOn (g1D k R) (Set.Icc 1 b) := by
  have hne0 : ∀ t ∈ Set.Icc (1 : ℝ) b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hsne : ∀ t ∈ Set.Icc (1 : ℝ) b, sF k R t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact (sF_pos hB ht.1).ne'
  exact ((continuousOn_const.div continuousOn_id hne0).neg).mul
    (((continuousOn_sF k R hne0).inv₀ hsne).pow 2)
lemma continuousOn_g2D {k R : ℕ} (hB : 0 ≤ bParam k R) {b : ℝ} :
    ContinuousOn (g2D k R) (Set.Icc 1 b) := by
  have hne0 : ∀ t ∈ Set.Icc (1 : ℝ) b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hsne : ∀ t ∈ Set.Icc (1 : ℝ) b, sF k R t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact (sF_pos hB ht.1).ne'
  exact ((continuousOn_const.div continuousOn_id hne0).neg).mul
    (((continuousOn_sF k R hne0).inv₀ hsne).pow 3)
lemma g1D_nonpos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1D k R t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h : 0 ≤ bParam k R / t * (sF k R t)⁻¹ ^ 2 := by positivity
  unfold g1D
  linarith
lemma g2D_nonpos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g2D k R t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h : 0 ≤ 2 * bParam k R / t * (sF k R t)⁻¹ ^ 3 := by
    have hs := (sF_pos hB ht).le
    positivity
  unfold g2D
  linarith
theorem byparts_transfer {w w' G : ℝ → ℝ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc a b)) (c₁ c₂ : ℝ) :
    ∫ t in a..b, -w' t * (c₁ * Real.log t - c₂)
      = (c₁ * (G b - w b * Real.log b) + c₂ * w b)
        - (c₁ * (G a - w a * Real.log a) + c₂ * w a) := by
  have hne0 : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => c₁ * (G t - w t * Real.log t) + c₂ * w t)
        (-w' t * (c₁ * Real.log t - c₂)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := hne0 t ht
    have h1 : HasDerivAt (fun t => w t * Real.log t)
        (w' t * Real.log t + w t * t⁻¹) t :=
      (hw t ht).mul (Real.hasDerivAt_log ht0)
    have h2 := (((hG t ht).sub h1).const_mul c₁).add ((hw t ht).const_mul c₂)
    have hval : c₁ * (w t / t - (w' t * Real.log t + w t * t⁻¹)) + c₂ * w' t
        = -w' t * (c₁ * Real.log t - c₂) := by
      rw [div_eq_mul_inv]
      ring
    rwa [hval] at h2
  have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (hw'c.neg).mul
      ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
  exact integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
noncomputable def aW (W r : ℕ) : ℝ :=
  if 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W then 1 / (Nat.totient r : ℝ) else 0
lemma aW_zero (W : ℕ) : aW W 0 = 0 := by simp [aW]
lemma aW_one (W : ℕ) : aW W 1 = 0 := by simp [aW]
lemma sum_mul_aW_eq (W X : ℕ) (hX : 2 ≤ X) (f : ℝ → ℝ) :
    ∑ r ∈ Finset.Icc 0 (X - 1), f r * aW W r
      = (∑ r ∈ sqfCop X W, f r / (Nat.totient r : ℝ)) - f 1 := by
  have hIcc : Finset.Icc 0 (X - 1) = Finset.range X := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have h1mem : 1 ∈ sqfCop X W := by
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, squarefree_one, Nat.coprime_one_left W⟩
  have herase : (Finset.range X).filter
        (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W)
      = (sqfCop X W).erase 1 := by
    ext r
    rw [sqfCop]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, h2, hsq, hcop⟩
      exact ⟨by omega, hlt, hsq, hcop⟩
    · rintro ⟨hne, hlt, hsq, hcop⟩
      have h0 : r ≠ 0 := hsq.ne_zero
      exact ⟨hlt, by omega, hsq, hcop⟩
  have hsum : ∑ r ∈ Finset.range X, f r * aW W r
      = ∑ r ∈ (Finset.range X).filter
          (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W),
            f r / (Nat.totient r : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    simp only [aW]
    split_ifs with h
    · rw [mul_one_div]
    · rw [mul_zero]
  rw [hIcc, hsum, herase, Finset.sum_erase_eq_sub h1mem, Nat.totient_one,
    Nat.cast_one, div_one]
lemma B1_bridge (k R W : ℕ) (T : ℝ) (hX : 2 ≤ R0 k R T) :
    B1 k R W T
      = (∑ r ∈ Finset.Icc 0 (R0 k R T - 1), g1F k R r * aW W r) + 1 := by
  rw [sum_mul_aW_eq W (R0 k R T) hX (g1F k R)]
  have hsum : ∑ r ∈ sqfCop (R0 k R T) W, g1F k R r / (Nat.totient r : ℝ)
      = B1 k R W T := by
    unfold B1
    exact Finset.sum_congr rfl (fun r _ => by rw [← fWt_eq_g1F])
  have h1 : g1F k R (1 : ℝ) = 1 := by
    simp [g1F, sF, Real.log_one]
  rw [hsum, h1]
  ring
lemma A1_bridge (k R W : ℕ) (T : ℝ) (hX : 2 ≤ R0 k R T) :
    A1 k R W T
      = (∑ r ∈ Finset.Icc 0 (R0 k R T - 1), g2F k R r * aW W r) + 1 := by
  rw [sum_mul_aW_eq W (R0 k R T) hX (g2F k R)]
  have hsum : ∑ r ∈ sqfCop (R0 k R T) W, g2F k R r / (Nat.totient r : ℝ)
      = A1 k R W T := by
    unfold A1
    exact Finset.sum_congr rfl (fun r _ => by rw [← fWt_sq_eq_g2F])
  have h1 : g2F k R (1 : ℝ) = 1 := by
    simp [g2F, sF, Real.log_one]
  rw [hsum, h1]
  ring
lemma sum_aW_eq_phiAtomSum (W n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 0 n, aW W r = phiAtomSum (n + 1) W - 1 := by
  have h := sum_mul_aW_eq W (n + 1) (by omega) (fun _ => (1 : ℝ))
  simp only [one_mul, Nat.add_sub_cancel] at h
  rw [h]
  rfl
lemma sum_aW_floor_lower (W : ℕ) (hW : W ≠ 0) {t : ℝ} (ht : 2 ≤ t) :
    (Nat.totient W / W : ℝ) * Real.log t
        - ((Nat.totient W / W : ℝ) * Real.log W + 1)
      ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  rw [sum_aW_eq_phiAtomSum W ⌊t⌋₊ (by omega)]
  have hlow := phiAtomSum_lower_explicit W hW (⌊t⌋₊ + 1) (by omega)
  have hcast : ((⌊t⌋₊ + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by push_cast; ring
  have hlog : Real.log t ≤ Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    rw [hcast]
    exact Real.log_le_log ht0 (Nat.lt_floor_add_one t).le
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  linarith [hlow, mul_le_mul_of_nonneg_left hlog hφ0]
lemma sum_aW_floor_upper (W : ℕ) (hW : W ≠ 0) {t : ℝ} (ht : 2 ≤ t) :
    ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r
      ≤ 4 * (Nat.totient W / W : ℝ) * (Real.log t + Real.log 2)
        + 4 * ((Nat.totient W : ℝ) + 1) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  rw [sum_aW_eq_phiAtomSum W ⌊t⌋₊ (by omega)]
  have hup := phiAtomSum_upper_explicit W hW (⌊t⌋₊ + 1) (by omega)
  have hcast : ((⌊t⌋₊ + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by push_cast; ring
  have hle2t : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * t := by
    rw [hcast]
    have := Nat.floor_le ht0.le
    linarith
  have hpos : (0 : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos ⌊t⌋₊
  have hlog : Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log t :=
    calc Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * t) := Real.log_le_log hpos hle2t
      _ = Real.log 2 + Real.log t := Real.log_mul two_ne_zero ht0.ne'
  have hφ0 : (0 : ℝ) ≤ 4 * (Nat.totient W / W : ℝ) := by positivity
  linarith [hup, mul_le_mul_of_nonneg_left hlog hφ0]
lemma abel_aW_eq (W N : ℕ) (w w' : ℝ → ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ))) :
    ∑ r ∈ Finset.Icc 0 N, w r * aW W r
      = w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
        - ∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), DifferentiableAt ℝ w t :=
    fun t ht => (hw t ht).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), deriv w t = w' t :=
    fun t ht => (hw t ht).deriv
  have hint : IntegrableOn (deriv w) (Set.Icc 2 (N : ℝ)) := by
    apply (hw'c.integrableOn_compact isCompact_Icc).congr_fun _ measurableSet_Icc
    intro t ht
    exact (hderiv_eq t ht).symm
  have habel := sum_mul_eq_sub_integral_mul₁ (aW W) (aW_zero W) (aW_one W) (N : ℝ)
    hdiff hint
  rw [Nat.floor_natCast] at habel
  rw [habel]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
lemma abel_aW_lower (W N : ℕ) (hN : 2 ≤ N) (w w' G : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ)))
    (hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), w' t ≤ 0)
    (hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
      c₁ * Real.log t - c₂ ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) :
    w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
      + ((c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2))
      ≤ ∑ r ∈ Finset.Icc 0 N, w r * aW W r := by
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heq := abel_aW_eq W N w w' hw hw'c
  have hbp := byparts_transfer (a := 2) (b := (N : ℝ)) one_le_two hle hw hG hw'c c₁ c₂
  rw [intervalIntegral.integral_of_le hle] at hbp
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hint1 : IntegrableOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.Ioc 2 (N : ℝ)) := by
    have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
        (Set.Icc 2 (N : ℝ)) :=
      (hw'c.neg).mul
        ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t => -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)) (Set.Ioc 2 (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc (aW W) (m := 0) (by norm_num)
      (hw'c.integrableOn_compact isCompact_Icc)).mono_set
        Set.Ioc_subset_Icc_self).neg
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -w' t * (c₁ * Real.log t - c₂))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc ?_
    intro t ht
    have hneg : 0 ≤ -w' t := by
      have := hw'neg t (Set.Ioc_subset_Icc_self ht)
      linarith
    linarith [mul_le_mul_of_nonneg_left (hΦ t ht) hneg]
  rw [MeasureTheory.integral_neg] at hmono
  have hfinal : (c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2)
      ≤ -∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
    rw [← hbp]
    exact hmono
  rw [heq]
  linarith [hfinal]
lemma abel_aW_upper (W N : ℕ) (hN : 2 ≤ N) (w w' G : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ)))
    (hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), w' t ≤ 0)
    (hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
      (∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) ≤ c₁ * Real.log t - c₂) :
    ∑ r ∈ Finset.Icc 0 N, w r * aW W r
      ≤ w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
        + ((c₁ * (G N - w N * Real.log N) + c₂ * w N)
          - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2)) := by
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heq := abel_aW_eq W N w w' hw hw'c
  have hbp := byparts_transfer (a := 2) (b := (N : ℝ)) one_le_two hle hw hG hw'c c₁ c₂
  rw [intervalIntegral.integral_of_le hle] at hbp
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hint1 : IntegrableOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.Ioc 2 (N : ℝ)) := by
    have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
        (Set.Icc 2 (N : ℝ)) :=
      (hw'c.neg).mul
        ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t => -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)) (Set.Ioc 2 (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc (aW W) (m := 0) (by norm_num)
      (hw'c.integrableOn_compact isCompact_Icc)).mono_set
        Set.Ioc_subset_Icc_self).neg
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), -w' t * (c₁ * Real.log t - c₂) := by
    refine setIntegral_mono_on hint2 hint1 measurableSet_Ioc ?_
    intro t ht
    have hneg : 0 ≤ -w' t := by
      have := hw'neg t (Set.Ioc_subset_Icc_self ht)
      linarith
    linarith [mul_le_mul_of_nonneg_left (hΦ t ht) hneg]
  rw [MeasureTheory.integral_neg] at hmono
  have hfinal : -(∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)
      ≤ (c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2) := by
    rw [← hbp]
    exact hmono
  rw [heq]
  linarith [hfinal]
lemma inv_mul_one_sub_inv_sF_two_le {k R : ℕ} (hB : 0 < bParam k R) :
    (bParam k R)⁻¹ * (1 - (sF k R 2)⁻¹) ≤ Real.log 2 := by
  have hs2 : 1 ≤ sF k R 2 := one_le_sF hB.le one_le_two
  have hs2pos : (0 : ℝ) < sF k R 2 := by linarith
  have hinv : sF k R 2 * (sF k R 2)⁻¹ = 1 := mul_inv_cancel₀ hs2pos.ne'
  have h1 : 1 - (sF k R 2)⁻¹ ≤ bParam k R * Real.log 2 := by
    have h2 : 1 - (sF k R 2)⁻¹ ≤ sF k R 2 - 1 := by
      nlinarith only [hs2, hinv, sq_nonneg (sF k R 2 - 1)]
    have h3 : sF k R 2 - 1 = bParam k R * Real.log 2 := by
      unfold sF
      ring
    linarith
  calc (bParam k R)⁻¹ * (1 - (sF k R 2)⁻¹)
      ≤ (bParam k R)⁻¹ * (bParam k R * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB.le)
    _ = Real.log 2 := by field_simp
theorem B1_upper_sharp (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (_hT : 1 ≤ T) (hX : 4 ≤ R0 k R T) :
    B1 k R W T
      ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
            * Real.log (1 + bParam k R * Real.log (R0 k R T))
        + errA1 k W := by
  have hB : 0 < bParam k R := bParam_pos (by omega) hR
  have hB0 : 0 ≤ bParam k R := hB.le
  have hN2 : 2 ≤ R0 k R T - 1 := by omega
  have hNr : (2 : ℝ) ≤ ((R0 k R T - 1 : ℕ) : ℝ) := by exact_mod_cast hN2
  rw [B1_bridge k R W T (by omega)]
  have hw : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (g1F k R) (g1D k R t) t :=
    fun t ht => hasDerivAt_g1F hB0 (le_trans one_le_two ht.1)
  have hG : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (G1F k R) (g1F k R t / t) t :=
    fun t ht => hasDerivAt_G1F hB (le_trans one_le_two ht.1)
  have hw'c : ContinuousOn (g1D k R) (Set.Icc 2 ((R0 k R T - 1 : ℕ) : ℝ)) :=
    (continuousOn_g1D hB0).mono (Set.Icc_subset_Icc_left one_le_two)
  have hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ), g1D k R t ≤ 0 :=
    fun t ht => g1D_nonpos hB0 (le_trans one_le_two ht.1)
  have hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      (∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)
        ≤ 4 * (Nat.totient W / W : ℝ) * Real.log t
            - (-(4 * (Nat.totient W / W : ℝ) * Real.log 2
                + 4 * ((Nat.totient W : ℝ) + 1))) := by
    intro t ht
    have h := sum_aW_floor_upper W hW (le_of_lt ht.1)
    linarith
  have hcore := abel_aW_upper W (R0 k R T - 1) hN2 (g1F k R) (g1D k R) (G1F k R)
    (4 * (Nat.totient W / W : ℝ))
    (-(4 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1)))
    hw hG hw'c hw'neg hΦ
  have hSNu := sum_aW_floor_upper W hW (t := ((R0 k R T - 1 : ℕ) : ℝ)) hNr
  rw [Nat.floor_natCast] at hSNu
  have hg1N0 : 0 ≤ g1F k R ((R0 k R T - 1 : ℕ) : ℝ) :=
    g1F_nonneg hB0 (by linarith)
  have hbdry := mul_le_mul_of_nonneg_left hSNu hg1N0
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  have hg120 : 0 ≤ g1F k R 2 := g1F_nonneg hB0 one_le_two
  have hg121 : g1F k R 2 ≤ 1 := g1F_le_one hB0 one_le_two
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hchi0 : (0 : ℝ) ≤ 4 * (Nat.totient W / W : ℝ) * Real.log 2
      + 4 * ((Nat.totient W : ℝ) + 1) := by positivity
  have hcg12 : (4 * (Nat.totient W / W : ℝ) * Real.log 2
        + 4 * ((Nat.totient W : ℝ) + 1)) * g1F k R 2
      ≤ 4 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1) :=
    mul_le_of_le_one_right hchi0 hg121
  have hprod2 : (Nat.totient W / W : ℝ) * (g1F k R 2 * Real.log 2)
      ≤ (Nat.totient W / W : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hlog2 hg121) hφ0
  have hlogs2 : 0 ≤ (Nat.totient W / W : ℝ)
      * ((bParam k R)⁻¹ * Real.log (sF k R 2)) :=
    mul_nonneg hφ0 (mul_nonneg (inv_nonneg.mpr hB0)
      (Real.log_nonneg (one_le_sF hB0 one_le_two)))
  have hXpos : (0 : ℝ) < ((R0 k R T - 1 : ℕ) : ℝ) := by linarith
  have hNX : ((R0 k R T - 1 : ℕ) : ℝ) ≤ (R0 k R T : ℝ) := by
    exact_mod_cast (by omega : R0 k R T - 1 ≤ R0 k R T)
  have hsmono : Real.log (sF k R ((R0 k R T - 1 : ℕ) : ℝ))
      ≤ Real.log (sF k R (R0 k R T : ℝ)) := by
    apply Real.log_le_log (sF_pos hB0 (by linarith))
    unfold sF
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hXpos hNX) hB0
    linarith
  have hsmono' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsmono (inv_nonneg.mpr hB0)) (by positivity :
      (0 : ℝ) ≤ 4 * (Nat.totient W / W : ℝ))
  simp only [G1F, sF] at hcore hsmono' hlogs2
  simp only [errA1]
  linarith [hcore, hbdry, hcg12, hprod2, hlogs2, hsmono']
theorem A1_lower_sharp (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (_hT : 1 ≤ T) (hX : 4 ≤ R0 k R T) :
    (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * (1 - (1 + bParam k R * Real.log (R0 k R T - 1))⁻¹)
      - errB1 k W ≤ A1 k R W T := by
  have hB : 0 < bParam k R := bParam_pos (by omega) hR
  have hB0 : 0 ≤ bParam k R := hB.le
  have hN2 : 2 ≤ R0 k R T - 1 := by omega
  have hNr : (2 : ℝ) ≤ ((R0 k R T - 1 : ℕ) : ℝ) := by exact_mod_cast hN2
  have hcastN : ((R0 k R T - 1 : ℕ) : ℝ) = (R0 k R T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hcastN, A1_bridge k R W T (by omega)]
  have hw : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (g2F k R) (g2D k R t) t :=
    fun t ht => hasDerivAt_g2F hB0 (le_trans one_le_two ht.1)
  have hG : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (G2F k R) (g2F k R t / t) t :=
    fun t ht => hasDerivAt_G2F hB (le_trans one_le_two ht.1)
  have hw'c : ContinuousOn (g2D k R) (Set.Icc 2 ((R0 k R T - 1 : ℕ) : ℝ)) :=
    (continuousOn_g2D hB0).mono (Set.Icc_subset_Icc_left one_le_two)
  have hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ), g2D k R t ≤ 0 :=
    fun t ht => g2D_nonpos hB0 (le_trans one_le_two ht.1)
  have hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      (Nat.totient W / W : ℝ) * Real.log t
          - ((Nat.totient W / W : ℝ) * Real.log W + 1)
        ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r :=
    fun t ht => sum_aW_floor_lower W hW (le_of_lt ht.1)
  have hcore := abel_aW_lower W (R0 k R T - 1) hN2 (g2F k R) (g2D k R) (G2F k R)
    ((Nat.totient W / W : ℝ)) ((Nat.totient W / W : ℝ) * Real.log W + 1)
    hw hG hw'c hw'neg hΦ
  have hSN := sum_aW_floor_lower W hW (t := ((R0 k R T - 1 : ℕ) : ℝ)) hNr
  rw [Nat.floor_natCast] at hSN
  have hg2N0 : 0 ≤ g2F k R ((R0 k R T - 1 : ℕ) : ℝ) := g2F_nonneg k R _
  have hbdry := mul_le_mul_of_nonneg_left hSN hg2N0
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  have hg220 : 0 ≤ g2F k R 2 := g2F_nonneg k R 2
  have hg221 : g2F k R 2 ≤ 1 := g2F_le_one hB0 one_le_two
  have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hclo0 : 0 ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 := by positivity
  have hclog22 : ((Nat.totient W / W : ℝ) * Real.log W + 1) * g2F k R 2
      ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 :=
    mul_le_of_le_one_right hclo0 hg221
  have hprod0 : 0 ≤ (Nat.totient W / W : ℝ) * (g2F k R 2 * Real.log 2) :=
    mul_nonneg hφ0 (mul_nonneg hg220 hlog2)
  have hs2' := mul_le_mul_of_nonneg_left (inv_mul_one_sub_inv_sF_two_le hB) hφ0
  simp only [G2F, sF] at hcore
  simp only [sF] at hs2'
  simp only [errB1]
  linarith [hcore, hbdry, hs2', hclog22, hprod0]
end Salt.Maynard
end

-- Salt.Maynard.HA11
section
open Finset
namespace Salt.Maynard
theorem A1_1_le_seven_tenths (k R W : ℕ) (T : ℝ)
    (hW : W ≠ 0) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T)
    (hX : 4 ≤ R0 k R T)
    (hlogk : 300 ≤ Real.log k)
    (hb4 : 4 ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k W ≤ (1 / 100) * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) * Real.log k)
    (hEB : errB1 k W ≤ (1 / 100) * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹)) :
    A1_1 k R W T ≤ (7 / 10 : ℝ) * A1 k R W T := by
  have hWpos : 0 < W := Nat.pos_of_ne_zero hW
  have hbpos : 0 < bParam k R := bParam_pos (by omega) hR
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogkpos : 0 < Real.log k := Real.log_pos hkR
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogRpos : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hφWpos : (0 : ℝ) < (Nat.totient W / W : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  have hφW0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := hφWpos.le
  have hbinv0 : (0 : ℝ) ≤ (bParam k R)⁻¹ := inv_nonneg.mpr hbpos.le
  have hQpos : (0 : ℝ) < (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ :=
    mul_pos hφWpos (inv_pos.mpr hbpos)
  have hQ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ := hQpos.le
  have hR0_1 : 1 ≤ R0 k R T := by omega
  have hLR0nn : 0 ≤ Real.log (R0 k R T) := Real.log_nonneg (by exact_mod_cast hR0_1)
  have hlogR0 : Real.log (R0 k R T) ≤ (T / (k : ℝ)) * Real.log R := log_R0_le hR hR0_1
  have hbTk : bParam k R * ((T / (k : ℝ)) * Real.log R) = (k : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [hT]
    unfold bParam
    field_simp
  have hbU : bParam k R * Real.log (R0 k R T) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
    calc bParam k R * Real.log (R0 k R T)
        ≤ bParam k R * ((T / (k : ℝ)) * Real.log R) :=
          mul_le_mul_of_nonneg_left hlogR0 hbpos.le
      _ = (k : ℝ) ^ ((1 : ℝ) / 8) := hbTk
  have hk18_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.one_le_rpow hkR.le (by norm_num)
  have harg_pos : 0 < 1 + bParam k R * Real.log (R0 k R T) := by
    have := mul_nonneg hbpos.le hLR0nn; linarith
  have hle2 : 1 + bParam k R * Real.log (R0 k R T) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 8) := by
    linarith [hbU, hk18_ge1]
  have hUb : Real.log (1 + bParam k R * Real.log (R0 k R T))
      ≤ Real.log 2 + (1 / 8) * Real.log k := by
    have hmono := Real.log_le_log harg_pos hle2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hkpos] at hmono
    linarith [hmono]
  have hsharpB := B1_upper_sharp k R W T hW hk hR hT1 hX
  have hstepB : 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * Real.log (1 + bParam k R * Real.log (R0 k R T))
      ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * (Real.log 2 + (1 / 8) * Real.log k) :=
    mul_le_mul_of_nonneg_left hUb (mul_nonneg (mul_nonneg (by norm_num) hφW0) hbinv0)
  have hlt : 4 * Real.log 2 ≤ (1 / 100) * Real.log k := by
    linarith [Real.log_two_lt_d9, hlogk]
  have hlog2 : 4 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) * Real.log 2
      ≤ (1 / 100) * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) * Real.log k := by
    linarith only [mul_le_mul_of_nonneg_left hlt hQ0]
  have hB1 : B1 k R W T
      ≤ (13 / 25) * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) * Real.log k := by
    linarith only [hlog2, hstepB, hsharpB, hEA]
  have hsharpA := A1_lower_sharp k R W T hW hk hR hT1 hX
  have hdenpos : 0 < 1 + bParam k R * Real.log (R0 k R T - 1) := by linarith [hb4]
  have hVlo : (4 / 5 : ℝ) ≤ 1 - (1 + bParam k R * Real.log (R0 k R T - 1))⁻¹ := by
    have hcancel : (1 + bParam k R * Real.log (R0 k R T - 1))
        * (1 + bParam k R * Real.log (R0 k R T - 1))⁻¹ = 1 := mul_inv_cancel₀ hdenpos.ne'
    have hinv0 : 0 ≤ (1 + bParam k R * Real.log (R0 k R T - 1))⁻¹ := inv_nonneg.mpr hdenpos.le
    linarith only [hcancel, mul_nonneg
        (show (0 : ℝ) ≤ (1 + bParam k R * Real.log (R0 k R T - 1)) - 5 by linarith [hb4])
        hinv0]
  have hstepA : (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * (4 / 5)
      ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * (1 - (1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) :=
    mul_le_mul_of_nonneg_left hVlo hQ0
  have hA1lo : (79 / 100) * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) ≤ A1 k R W T := by
    nlinarith [hsharpA, hstepA, hEB]
  have hsplit := A1_1_upper_split k R W T hk hR
  set Q := (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ with hQdef
  set L := Real.log k with hLdef
  set a := A1 k R W T with hadef
  set b := B1 k R W T with hbdef
  set a11 := A1_1 k R W T with ha11def
  clear_value Q L a b a11
  have hfac : (0 : ℝ) ≤ (7 / 10) * L - 1 := by linarith only [hlogk]
  have hcomb : a + b ≤ (7 / 10) * (L * a) := by
    have hkey1 : (79 / 100) * Q * ((7 / 10) * L - 1) ≤ a * ((7 / 10) * L - 1) :=
      mul_le_mul_of_nonneg_right hA1lo hfac
    have hkey2 : (0 : ℝ) ≤ Q * ((33 / 1000) * L - 79 / 100) :=
      mul_nonneg hQpos.le (by linarith only [hlogk])
    have e1 : (79 / 100) * Q * ((7 / 10) * L - 1) = (553 / 1000) * (Q * L) - (79 / 100) * Q := by
      ring
    have e2 : a * ((7 / 10) * L - 1) = (7 / 10) * (L * a) - a := by ring
    have e3 : Q * ((33 / 1000) * L - 79 / 100) = (33 / 1000) * (Q * L) - (79 / 100) * Q := by
      ring
    rw [e1, e2] at hkey1
    rw [e3] at hkey2
    linarith only [hkey1, hkey2, hB1]
  have hEq : L⁻¹ * ((7 / 10) * (L * a)) = (7 / 10) * a := by
    rw [show (7 / 10 : ℝ) * (L * a) = L * ((7 / 10) * a) from by ring,
      inv_mul_cancel_left₀ hlogkpos.ne']
  have hstep := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hlogkpos.le)
  rw [hEq] at hstep
  calc a11 ≤ L⁻¹ * (a + b) := hsplit
    _ ≤ (7 / 10) * a := hstep
end Salt.Maynard
end

-- Salt.Maynard.HMainClose
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
private noncomputable def PScop (k R : ℕ) (T : ℝ) : Finset ℕ :=
  (sqfCop (R0 k R T) (W k)).biUnion (fun am => am.primeFactors)
private lemma PScop_tail (k R : ℕ) (T : ℝ) (hD2 : 2 ≤ D₀ k) :
    (∑ p ∈ PScop k R T, (((p : ℝ) - 1)⁻¹) ^ 2) ≤ 2 / (D₀ k : ℝ) := by
  have hDk_pos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  have hsub : PScop k R T ⊆ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T) := by
    intro p hp
    rw [PScop, Finset.mem_biUnion] at hp
    obtain ⟨am, hamS, hpf⟩ := hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpam := Nat.dvd_of_mem_primeFactors hpf
    have hcop : Nat.Coprime am (W k) := by
      rw [sqfCop, Finset.mem_filter] at hamS; exact hamS.2.2
    have hpD : D₀ k < p := D₀_lt_of_prime_dvd_coprime hcop hpp hpam
    have hamlt : am < R0 k R T := by
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hamS; exact hamS.1
    have ham0 : 0 < am := by
      rw [sqfCop, Finset.mem_filter] at hamS; exact Nat.pos_of_ne_zero hamS.2.1.ne_zero
    have hple : p ≤ am := Nat.le_of_dvd ham0 hpam
    rw [Finset.mem_Icc]; omega
  have hmono : (∑ p ∈ PScop k R T, (((p : ℝ) - 1)⁻¹) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T), (((n : ℝ) - 1)⁻¹) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  have htel := inv_sq_tele (D₀ k) hD2 (D₀ k + R0 k R T) (Nat.le_add_right _ _)
  have hbpos : (0 : ℝ) ≤ (((D₀ k + R0 k R T : ℕ) : ℝ) - 1)⁻¹ := by
    apply inv_nonneg.mpr
    have : (1 : ℝ) ≤ ((D₀ k + R0 k R T : ℕ) : ℝ) := by
      have : 1 ≤ D₀ k + R0 k R T := by omega
      exact_mod_cast this
    linarith
  have hfin : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
    have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD2
      linarith
    have key : 2 / (D₀ k : ℝ) - ((D₀ k : ℝ) - 1)⁻¹
        = ((D₀ k : ℝ) - 2) / ((D₀ k : ℝ) * ((D₀ k : ℝ) - 1)) := by
      field_simp; ring
    have hnn : 0 ≤ 2 / (D₀ k : ℝ) - ((D₀ k : ℝ) - 1)⁻¹ := by
      rw [key]
      apply div_nonneg _ (mul_pos hDk_pos h1).le
      have : (2 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD2
      linarith
    linarith
  calc (∑ p ∈ PScop k R T, (((p : ℝ) - 1)⁻¹) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) (D₀ k + R0 k R T), (((n : ℝ) - 1)⁻¹) ^ 2 := hmono
    _ ≤ ((D₀ k : ℝ) - 1)⁻¹ - (((D₀ k + R0 k R T : ℕ) : ℝ) - 1)⁻¹ := htel
    _ ≤ ((D₀ k : ℝ) - 1)⁻¹ := by linarith
    _ ≤ 2 / (D₀ k : ℝ) := hfin
lemma hmW_prod_univ (k R : ℕ) (m : Fin k) (T : ℝ) {u : Fin k → ℕ}
    (hu : u ∈ hmBox k R m T) :
    hmW k R m T u = ∏ j, (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) := by
  have hg1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  simp only [hmBox, Fintype.mem_piFinset] at hu
  have hum : u m = 1 := by have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
  rw [hmW, ← Finset.mul_prod_erase Finset.univ
        (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ m),
      hum, hg1, one_mul]
private lemma hmBox_restrict_two (k R : ℕ) (m : Fin k) (T : ℝ) (p : ℕ)
    (i₀ j₀ : Fin k) (hi₀ : i₀ ≠ m) (hj₀ : j₀ ≠ m) (hij : i₀ ≠ j₀) :
    (∑ u ∈ hmBox k R m T, if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0)
      = (∑ x ∈ sqfCop (R0 k R T) (W k),
            if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
        * (∑ x ∈ sqfCop (R0 k R T) (W k),
            if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
        * (A1 k R (W k) T) ^ (k - 3) := by
  classical
  have hG1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  have hsummand : ∀ u ∈ hmBox k R m T,
      (if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0)
        = ∏ j, (if j = i₀ then
                  (if p ∣ u j then (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) else 0)
                else if j = j₀ then
                  (if p ∣ u j then (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) else 0)
                else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
    intro u hu
    by_cases hdi : p ∣ u i₀
    · by_cases hdj : p ∣ u j₀
      · rw [if_pos ⟨hdi, hdj⟩, hmW_prod_univ k R m T hu]
        apply Finset.prod_congr rfl
        intro j _
        by_cases h1 : j = i₀
        · subst h1; rw [if_pos rfl, if_pos hdi]
        · rw [if_neg h1]
          by_cases h2 : j = j₀
          · subst h2; rw [if_pos rfl, if_pos hdj]
          · rw [if_neg h2]
      · rw [if_neg (fun h => hdj h.2)]
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          rw [if_neg (Ne.symm hij), if_pos rfl, if_neg hdj])).symm
    · rw [if_neg (fun h => hdi h.1)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [if_pos rfl, if_neg hdi])).symm
  rw [Finset.sum_congr rfl hsummand]
  simp only [hmBox]
  rw [← Finset.prod_univ_sum
        (fun i : Fin k => if i = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
        (fun j x => if j = i₀ then
                      (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
                    else if j = j₀ then
                      (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
                    else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
  have hfac : ∀ j : Fin k,
      (∑ x ∈ (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
          if j = i₀ then (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          else if j = j₀ then (if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
        = if j = i₀ then
            (∑ x ∈ sqfCop (R0 k R T) (W k),
                if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          else if j = j₀ then
            (∑ x ∈ sqfCop (R0 k R T) (W k),
                if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
          else (if j = m then (1 : ℝ) else A1 k R (W k) T) := by
    intro j
    by_cases h1 : j = i₀
    · have hjm : j ≠ m := by rw [h1]; exact hi₀
      rw [if_neg hjm, if_pos h1]
      exact Finset.sum_congr rfl (fun x _ => by rw [if_pos h1])
    · rw [if_neg h1]
      by_cases h2 : j = j₀
      · have hjm : j ≠ m := by rw [h2]; exact hj₀
        rw [if_neg hjm, if_pos h2]
        exact Finset.sum_congr rfl (fun x _ => by rw [if_neg h1, if_pos h2])
      · rw [if_neg h2]
        by_cases hjm : j = m
        · rw [if_pos hjm, if_pos hjm, Finset.sum_singleton, if_neg h1, if_neg h2]; exact hG1
        · rw [if_neg hjm, if_neg hjm, A1]
          exact Finset.sum_congr rfl (fun x _ => by rw [if_neg h1, if_neg h2])
  rw [Finset.prod_congr rfl (fun j _ => hfac j)]
  set Qs : ℝ := ∑ x ∈ sqfCop (R0 k R T) (W k),
      if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0 with hQs
  rw [← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i₀ then Qs else if j = j₀ then Qs
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) (Finset.mem_univ i₀),
      if_pos rfl]
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j => if j = i₀ then Qs else if j = j₀ then Qs
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) hj₀_mem,
      if_neg (Ne.symm hij), if_pos rfl]
  have hm_mem : m ∈ (Finset.univ.erase i₀).erase j₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hj₀,
      Finset.mem_erase.mpr ⟨Ne.symm hi₀, Finset.mem_univ m⟩⟩
  rw [← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₀)
        (fun j => if j = i₀ then Qs else if j = j₀ then Qs
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) hm_mem,
      if_neg (Ne.symm hi₀), if_neg (Ne.symm hj₀), if_pos rfl]
  rw [Finset.prod_congr rfl (fun j hj => by
        have hjm := Finset.ne_of_mem_erase hj
        have hj' := Finset.mem_of_mem_erase hj
        have hjj₀ := Finset.ne_of_mem_erase hj'
        have hji₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj')
        rw [if_neg hji₀, if_neg hjj₀, if_neg hjm]),
      Finset.prod_const,
      Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem hj₀_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      show k - 1 - 1 - 1 = k - 3 from by omega]
  ring
private lemma pair_prime_bound (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 3 ≤ k)
    (p : ℕ) (hp : p.Prime) (i₀ j₀ : Fin k) (hi₀ : i₀ ≠ m) (hj₀ : j₀ ≠ m) (hij : i₀ ≠ j₀) :
    (∑ u ∈ hmBox k R m T, if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0)
      ≤ (((p : ℝ) - 1)⁻¹) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
  rw [hmBox_restrict_two k R m T p i₀ j₀ hi₀ hj₀ hij]
  have hAnn := A1_nonneg k R (W k) T
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hQ : (∑ x ∈ sqfCop (R0 k R T) (W k),
        if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
      ≤ ((p : ℝ) - 1)⁻¹ * A1 k R (W k) T := by
    have h := sqfCop_dvd_reindex k R T p hp (fun x => (fWt k R x) ^ 2)
        (fun n => sq_nonneg (fWt k R n)) (fWt_sq_anti k R hR)
    simpa only [A1] using h
  have hQnn : 0 ≤ ∑ x ∈ sqfCop (R0 k R T) (W k),
      if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0 :=
    Finset.sum_nonneg (fun x _ => by
      split_ifs
      · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl)
  have hbnn : 0 ≤ ((p : ℝ) - 1)⁻¹ * A1 k R (W k) T := mul_nonneg (inv_nonneg.mpr hp1.le) hAnn
  calc (∑ x ∈ sqfCop (R0 k R T) (W k),
            if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
        * (∑ x ∈ sqfCop (R0 k R T) (W k),
            if p ∣ x then (fWt k R x) ^ 2 / (Nat.totient x : ℝ) else 0)
        * (A1 k R (W k) T) ^ (k - 3)
      ≤ (((p : ℝ) - 1)⁻¹ * A1 k R (W k) T) * (((p : ℝ) - 1)⁻¹ * A1 k R (W k) T)
          * (A1 k R (W k) T) ^ (k - 3) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hQ hQ hQnn hbnn) (pow_nonneg hAnn _)
    _ = (((p : ℝ) - 1)⁻¹) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
        rw [show k - 1 = (k - 3) + 2 from by omega, pow_add]; ring
private lemma pair_cop_bound (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 3 ≤ k)
    (hD2 : 2 ≤ D₀ k) (i₀ j₀ : Fin k) (hi₀ : i₀ ≠ m) (hj₀ : j₀ ≠ m) (hij : i₀ ≠ j₀) :
    (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u i₀) (u j₀) then hmW k R m T u else 0)
      ≤ (2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := by
  classical
  have hAnn := A1_nonneg k R (W k) T
  have hApow : (0 : ℝ) ≤ (A1 k R (W k) T) ^ (k - 1) := pow_nonneg hAnn _
  have hnn0 : ∀ (q : ℕ) (u : Fin k → ℕ),
      0 ≤ (if q ∣ u i₀ ∧ q ∣ u j₀ then hmW k R m T u else 0) := by
    intro q u
    split_ifs <;> first | exact hmW_nonneg k R m T u | exact le_rfl
  have decomp : (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u i₀) (u j₀) then hmW k R m T u else 0)
      ≤ ∑ p ∈ PScop k R T,
          (∑ u ∈ hmBox k R m T, if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0) := by
    calc (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u i₀) (u j₀) then hmW k R m T u else 0)
        ≤ ∑ u ∈ hmBox k R m T,
            ∑ p ∈ PScop k R T, (if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0) := by
          apply Finset.sum_le_sum
          intro u hu
          by_cases hc : ¬ Nat.Coprime (u i₀) (u j₀)
          · rw [if_pos hc]
            have hgcd : Nat.gcd (u i₀) (u j₀) ≠ 1 := hc
            obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd hgcd
            have hpi : p ∣ u i₀ := hpg.trans (Nat.gcd_dvd_left _ _)
            have hpj : p ∣ u j₀ := hpg.trans (Nat.gcd_dvd_right _ _)
            have hui₀S : u i₀ ∈ sqfCop (R0 k R T) (W k) := by
              simp only [hmBox, Fintype.mem_piFinset] at hu
              have := hu i₀; rwa [if_neg hi₀] at this
            have hui₀0 : u i₀ ≠ 0 := by
              rw [sqfCop, Finset.mem_filter] at hui₀S; exact hui₀S.2.1.ne_zero
            have hpmem : p ∈ PScop k R T := by
              rw [PScop, Finset.mem_biUnion]
              exact ⟨u i₀, hui₀S, Nat.mem_primeFactors.mpr ⟨hpp, hpi, hui₀0⟩⟩
            calc hmW k R m T u
                = (if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0) := (if_pos ⟨hpi, hpj⟩).symm
              _ ≤ ∑ q ∈ PScop k R T, (if q ∣ u i₀ ∧ q ∣ u j₀ then hmW k R m T u else 0) :=
                  Finset.single_le_sum (fun q _ => hnn0 q u) hpmem
          · rw [if_neg hc]
            exact Finset.sum_nonneg (fun q _ => hnn0 q u)
      _ = ∑ p ∈ PScop k R T,
            (∑ u ∈ hmBox k R m T, if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0) :=
          Finset.sum_comm
  calc (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u i₀) (u j₀) then hmW k R m T u else 0)
      ≤ ∑ p ∈ PScop k R T,
          (∑ u ∈ hmBox k R m T, if p ∣ u i₀ ∧ p ∣ u j₀ then hmW k R m T u else 0) := decomp
    _ ≤ ∑ p ∈ PScop k R T, (((p : ℝ) - 1)⁻¹) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : p.Prime := by
          rw [PScop, Finset.mem_biUnion] at hp
          obtain ⟨am, _, hpf⟩ := hp
          exact Nat.prime_of_mem_primeFactors hpf
        exact pair_prime_bound k R m T hR hk p hpp i₀ j₀ hi₀ hj₀ hij
    _ = (∑ p ∈ PScop k R T, (((p : ℝ) - 1)⁻¹) ^ 2) * (A1 k R (W k) T) ^ (k - 1) := by
        rw [Finset.sum_mul]
    _ ≤ (2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (PScop_tail k R T hD2) hApow
theorem hCop_bound (k R : ℕ) (m : Fin k) (T : ℝ) (hR : 2 ≤ R) (hk : 16 ≤ k) :
    (∑ u ∈ (hmBox k R m T).filter
        (fun u => ¬ (∀ i j, i ≠ j → Nat.Coprime (u i) (u j))),
        hmW k R m T u) ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) := by
  classical
  have hk3 : 3 ≤ k := by omega
  have hk3cube : k ^ 3 ≤ D₀ k := le_max_left _ _
  have hk3ge : 2 ≤ k ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) k)
  have hD2 : 2 ≤ D₀ k := le_trans hk3ge hk3cube
  have hAnn := A1_nonneg k R (W k) T
  have hApow : (0 : ℝ) ≤ (A1 k R (W k) T) ^ (k - 1) := pow_nonneg hAnn _
  have hDk_pos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  have hnnW : ∀ (i j : Fin k) (u : Fin k → ℕ),
      0 ≤ (if ¬ Nat.Coprime (u i) (u j) then hmW k R m T u else 0) := by
    intro i j u
    split_ifs <;> first | exact hmW_nonneg k R m T u | exact le_rfl
  have hum : ∀ u ∈ hmBox k R m T, u m = 1 := by
    intro u hu
    simp only [hmBox, Fintype.mem_piFinset] at hu
    have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
  have hpair : ∀ q ∈ (Finset.univ : Finset (Fin k)).offDiag,
      (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0)
        ≤ (2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := by
    intro q hq
    have hij : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    by_cases hi : q.1 = m
    · have hz : (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0)
          = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [hi, hum u hu]
        exact if_neg (not_not.mpr (Nat.coprime_one_left _))
      rw [hz]; positivity
    · by_cases hj : q.2 = m
      · have hz : (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0)
            = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          rw [hj, hum u hu]
          exact if_neg (not_not.mpr (Nat.coprime_one_right _))
        rw [hz]; positivity
      · exact pair_cop_bound k R m T hR hk3 hD2 q.1 q.2 hi hj hij
  rw [Finset.sum_filter]
  calc (∑ u ∈ hmBox k R m T,
          if ¬ (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) then hmW k R m T u else 0)
      ≤ ∑ u ∈ hmBox k R m T,
          ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag,
            (if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0) := by
        apply Finset.sum_le_sum
        intro u _
        by_cases hpw : ¬ (∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
        · rw [if_pos hpw]
          push Not at hpw
          obtain ⟨i, j, hijne, hnc⟩ := hpw
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k)).offDiag :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hijne⟩
          calc hmW k R m T u
              = (if ¬ Nat.Coprime (u (i, j).1) (u (i, j).2) then hmW k R m T u else 0) :=
                (if_pos hnc).symm
            _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag,
                  (if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0) :=
                Finset.single_le_sum (fun q _ => hnnW q.1 q.2 u) hmem
        · rw [if_neg hpw]
          exact Finset.sum_nonneg (fun q _ => hnnW q.1 q.2 u)
    _ = ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag,
          (∑ u ∈ hmBox k R m T, if ¬ Nat.Coprime (u q.1) (u q.2) then hmW k R m T u else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin k)).offDiag,
          (2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) :=
        Finset.sum_le_sum hpair
    _ = ((Finset.univ : Finset (Fin k)).offDiag.card : ℝ)
          * ((2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hcard : ((k * k - k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k * k - k ≤ k * k := Nat.sub_le _ _
          calc ((k * k - k : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast this
            _ = (k : ℝ) ^ 2 := by push_cast; ring
        have hk16 : (16 : ℝ) * (k : ℝ) ^ 2 ≤ (D₀ k : ℝ) := by
          have h1 : (16 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
            have hkr : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith only [hkr, sq_nonneg ↑k]
          have h2 : (k : ℝ) ^ 3 ≤ (D₀ k : ℝ) := by exact_mod_cast hk3cube
          linarith
        have hfrac : ((k * k - k : ℕ) : ℝ) * (2 / (D₀ k : ℝ)) ≤ 1 / 8 := by
          have h2Dnn : (0 : ℝ) ≤ 2 / (D₀ k : ℝ) := by positivity
          calc ((k * k - k : ℕ) : ℝ) * (2 / (D₀ k : ℝ))
              ≤ (k : ℝ) ^ 2 * (2 / (D₀ k : ℝ)) := mul_le_mul_of_nonneg_right hcard h2Dnn
            _ ≤ 1 / 8 := by
                rw [show (k : ℝ) ^ 2 * (2 / (D₀ k : ℝ)) = (2 * (k : ℝ) ^ 2) / (D₀ k : ℝ)
                      from by ring, div_le_iff₀ hDk_pos]
                linarith [hk16]
        calc ((k * k - k : ℕ) : ℝ) * ((2 / (D₀ k : ℝ)) * (A1 k R (W k) T) ^ (k - 1))
            = (((k * k - k : ℕ) : ℝ) * (2 / (D₀ k : ℝ))) * (A1 k R (W k) T) ^ (k - 1) := by ring
          _ ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hfrac hApow
theorem hmBox_moment1 (k R : ℕ) (m : Fin k) (T : ℝ) :
    (∑ u ∈ hmBox k R m T,
        (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) * hmW k R m T u)
      = ((k : ℝ) - 1) * A1_1 k R (W k) T * (A1 k R (W k) T) ^ (k - 2) := by
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact m.elim0)
  have hg1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  have hmWfull : ∀ u ∈ hmBox k R m T,
      hmW k R m T u = ∏ j, (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ) := by
    intro u hu
    simp only [hmBox, Fintype.mem_piFinset] at hu
    have hum : u m = 1 := by have h := hu m; rwa [if_pos rfl, Finset.mem_singleton] at h
    rw [hmW, ← Finset.mul_prod_erase Finset.univ
          (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ m),
        hum, hg1, one_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hF : ∀ i ∈ Finset.univ.erase m,
      (∑ u ∈ hmBox k R m T, uVal k R (u i) * hmW k R m T u)
        = A1_1 k R (W k) T * (A1 k R (W k) T) ^ (k - 2) := by
    intro i hi_mem
    have hi : i ≠ m := Finset.ne_of_mem_erase hi_mem
    have hsummand : ∀ u ∈ hmBox k R m T,
        uVal k R (u i) * hmW k R m T u
          = ∏ j, (if j = i then
                    uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                  else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
      intro u hu
      rw [hmWfull u hu,
          ← Finset.mul_prod_erase Finset.univ
            (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun j => if j = i then
                        uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                      else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i),
          if_pos rfl,
          Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
      ring
    rw [Finset.sum_congr rfl hsummand]
    simp only [hmBox]
    rw [← Finset.prod_univ_sum
          (fun i' : Fin k => if i' = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
          (fun j x => if j = i then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                      else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
    have hfac : ∀ j : Fin k,
        (∑ x ∈ (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
            if j = i then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                     else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
          = if j = i then A1_1 k R (W k) T
            else (if j = m then (1 : ℝ) else A1 k R (W k) T) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hfiber : (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
            = sqfCop (R0 k R T) (W k) := if_neg hi
        rw [hfiber, if_pos rfl, A1_1]
        apply Finset.sum_congr rfl
        intro x _
        rw [if_pos rfl]; ring
      · rw [if_neg hji]
        by_cases hjm : j = m
        · rw [if_pos hjm, if_pos hjm, Finset.sum_singleton, if_neg hji]; exact hg1
        · rw [if_neg hjm, if_neg hjm, A1]
          exact Finset.sum_congr rfl (fun x _ => by rw [if_neg hji])
    rw [Finset.prod_congr rfl (fun j _ => hfac j),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then A1_1 k R (W k) T
                    else (if j = m then (1 : ℝ) else A1 k R (W k) T)) (Finset.mem_univ i),
        if_pos rfl]
    congr 1
    rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    have hm_mem : m ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨fun h => hi h.symm, Finset.mem_univ m⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun j => if j = m then (1 : ℝ) else A1 k R (W k) T) hm_mem, if_pos rfl, one_mul,
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
        Finset.prod_const, Finset.card_erase_of_mem hm_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        show k - 1 - 1 = k - 2 from by omega]
  rw [Finset.sum_congr rfl hF, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
  ring
end Salt.Maynard
end

-- Salt.Maynard.OvershootCheb
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem A1_2_le_Tsq (k R : ℕ) (T : ℝ) (hk : 1 ≤ k) (hR : 2 ≤ R) (_hT : 0 ≤ T) :
    A1_2 k R (W k) T ≤ T ^ 2 * A1 k R (W k) T :=
  A1_2_le_Tsq_mul_A1 hk hR
private lemma hmBox_uSq_diag (k R : ℕ) (m : Fin k) (T : ℝ) (i : Fin k) (hi : i ≠ m) :
    (∑ u ∈ hmBox k R m T, uVal k R (u i) ^ 2 * hmW k R m T u)
      = A1_2 k R (W k) T * (A1 k R (W k) T) ^ (k - 2) := by
  classical
  have hg1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  have hsummand : ∀ u ∈ hmBox k R m T,
      uVal k R (u i) ^ 2 * hmW k R m T u
        = ∏ j, (if j = i then
                  uVal k R (u j) ^ 2 * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
    intro u hu
    rw [hmW_prod_univ k R m T hu,
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then
                      uVal k R (u j) ^ 2 * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                    else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) (Finset.mem_univ i),
        if_pos rfl,
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    ring
  rw [Finset.sum_congr rfl hsummand]
  simp only [hmBox]
  rw [← Finset.prod_univ_sum
        (fun i' : Fin k => if i' = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
        (fun j x => if j = i then uVal k R x ^ 2 * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                    else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
  have hfac : ∀ j : Fin k,
      (∑ x ∈ (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
          if j = i then uVal k R x ^ 2 * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                   else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
        = if j = i then A1_2 k R (W k) T
          else (if j = m then (1 : ℝ) else A1 k R (W k) T) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hfiber : (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
          = sqfCop (R0 k R T) (W k) := if_neg hi
      rw [hfiber, if_pos rfl, A1_2]
      apply Finset.sum_congr rfl
      intro x _
      rw [if_pos rfl]; ring
    · rw [if_neg hji]
      by_cases hjm : j = m
      · rw [if_pos hjm, if_pos hjm, Finset.sum_singleton, if_neg hji]; exact hg1
      · rw [if_neg hjm, if_neg hjm, A1]
        exact Finset.sum_congr rfl (fun x _ => by rw [if_neg hji])
  rw [Finset.prod_congr rfl (fun j _ => hfac j),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then A1_2 k R (W k) T
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) (Finset.mem_univ i),
      if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
  have hm_mem : m ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨fun h => hi h.symm, Finset.mem_univ m⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun j => if j = m then (1 : ℝ) else A1 k R (W k) T) hm_mem, if_pos rfl, one_mul,
      Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
      Finset.prod_const, Finset.card_erase_of_mem hm_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      show k - 1 - 1 = k - 2 from by omega]
private lemma hmBox_u_cross (k R : ℕ) (m : Fin k) (T : ℝ)
    (i₀ j₀ : Fin k) (hi₀ : i₀ ≠ m) (hj₀ : j₀ ≠ m) (hij : i₀ ≠ j₀) :
    (∑ u ∈ hmBox k R m T, uVal k R (u i₀) * uVal k R (u j₀) * hmW k R m T u)
      = A1_1 k R (W k) T * A1_1 k R (W k) T * (A1 k R (W k) T) ^ (k - 3) := by
  classical
  have hg1 : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by rw [fWt_one]; simp
  have hsummand : ∀ u ∈ hmBox k R m T,
      uVal k R (u i₀) * uVal k R (u j₀) * hmW k R m T u
        = ∏ j, (if j = i₀ then
                  uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                else if j = j₀ then
                  uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
                else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
    intro u hu
    have hsplit : ∀ j : Fin k,
        (if j = i₀ then uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
         else if j = j₀ then uVal k R (u j) * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
         else (fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ))
          = (if j = i₀ then uVal k R (u i₀) else if j = j₀ then uVal k R (u j₀) else 1)
              * ((fWt k R (u j)) ^ 2 / (Nat.totient (u j) : ℝ)) := by
      intro j
      by_cases h1 : j = i₀
      · subst h1; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : j = j₀
        · subst h2; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg h2, if_neg h2, one_mul]
    rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib,
        hmW_prod_univ k R m T hu]
    have hindic : (∏ j, (if j = i₀ then uVal k R (u i₀)
                          else if j = j₀ then uVal k R (u j₀) else (1 : ℝ)))
        = uVal k R (u i₀) * uVal k R (u j₀) := by
      rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if j = i₀ then uVal k R (u i₀)
                      else if j = j₀ then uVal k R (u j₀) else (1 : ℝ)) (Finset.mem_univ i₀),
          if_pos rfl]
      have hj₀e : j₀ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
            (fun j => if j = i₀ then uVal k R (u i₀)
                      else if j = j₀ then uVal k R (u j₀) else (1 : ℝ)) hj₀e,
          if_neg (Ne.symm hij), if_pos rfl,
          Finset.prod_congr rfl (fun j hj => by
            have hjj₀ := Finset.ne_of_mem_erase hj
            have hji₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            rw [if_neg hji₀, if_neg hjj₀]),
          Finset.prod_const_one]
      ring
    rw [hindic]
  rw [Finset.sum_congr rfl hsummand]
  simp only [hmBox]
  rw [← Finset.prod_univ_sum
        (fun i' : Fin k => if i' = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k))
        (fun j x => if j = i₀ then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                    else if j = j₀ then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
                    else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))]
  have hfac : ∀ j : Fin k,
      (∑ x ∈ (if j = m then ({1} : Finset ℕ) else sqfCop (R0 k R T) (W k)),
          if j = i₀ then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
          else if j = j₀ then uVal k R x * ((fWt k R x) ^ 2 / (Nat.totient x : ℝ))
          else (fWt k R x) ^ 2 / (Nat.totient x : ℝ))
        = if j = i₀ then A1_1 k R (W k) T
          else if j = j₀ then A1_1 k R (W k) T
          else (if j = m then (1 : ℝ) else A1 k R (W k) T) := by
    intro j
    by_cases h1 : j = i₀
    · have hjm : j ≠ m := by rw [h1]; exact hi₀
      rw [if_neg hjm, if_pos h1, A1_1]
      exact Finset.sum_congr rfl (fun x _ => by rw [if_pos h1]; ring)
    · rw [if_neg h1]
      by_cases h2 : j = j₀
      · have hjm : j ≠ m := by rw [h2]; exact hj₀
        rw [if_neg hjm, if_pos h2, A1_1]
        exact Finset.sum_congr rfl (fun x _ => by rw [if_neg h1, if_pos h2]; ring)
      · rw [if_neg h2]
        by_cases hjm : j = m
        · rw [if_pos hjm, if_pos hjm, Finset.sum_singleton, if_neg h1, if_neg h2]; exact hg1
        · rw [if_neg hjm, if_neg hjm, A1]
          exact Finset.sum_congr rfl (fun x _ => by rw [if_neg h1, if_neg h2])
  rw [Finset.prod_congr rfl (fun j _ => hfac j)]
  rw [← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i₀ then A1_1 k R (W k) T
                  else if j = j₀ then A1_1 k R (W k) T
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) (Finset.mem_univ i₀),
      if_pos rfl]
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j => if j = i₀ then A1_1 k R (W k) T
                  else if j = j₀ then A1_1 k R (W k) T
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) hj₀_mem,
      if_neg (Ne.symm hij), if_pos rfl]
  have hm_mem : m ∈ (Finset.univ.erase i₀).erase j₀ :=
    Finset.mem_erase.mpr ⟨Ne.symm hj₀,
      Finset.mem_erase.mpr ⟨Ne.symm hi₀, Finset.mem_univ m⟩⟩
  rw [← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₀)
        (fun j => if j = i₀ then A1_1 k R (W k) T
                  else if j = j₀ then A1_1 k R (W k) T
                  else (if j = m then (1 : ℝ) else A1 k R (W k) T)) hm_mem,
      if_neg (Ne.symm hi₀), if_neg (Ne.symm hj₀), if_pos rfl]
  rw [Finset.prod_congr rfl (fun j hj => by
        have hjm := Finset.ne_of_mem_erase hj
        have hj' := Finset.mem_of_mem_erase hj
        have hjj₀ := Finset.ne_of_mem_erase hj'
        have hji₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj')
        rw [if_neg hji₀, if_neg hjj₀, if_neg hjm]),
      Finset.prod_const,
      Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem hj₀_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      show k - 1 - 1 - 1 = k - 3 from by omega]
  ring
theorem hmBox_moment2 (k R : ℕ) (m : Fin k) (T : ℝ) (hk : 2 ≤ k) :
    (∑ u ∈ hmBox k R m T,
        (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) ^ 2 * hmW k R m T u)
      = ((k : ℝ) - 1) * A1_2 k R (W k) T * (A1 k R (W k) T) ^ (k - 2)
        + ((k : ℝ) - 1) * ((k : ℝ) - 2) * (A1_1 k R (W k) T) ^ 2
            * (A1 k R (W k) T) ^ (k - 3) := by
  classical
  set s := (Finset.univ : Finset (Fin k)).erase m with hs
  have hcard : s.card = k - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  have hsq : ∀ u, (∑ i ∈ s, uVal k R (u i)) ^ 2 * hmW k R m T u
      = ∑ i ∈ s, ∑ j ∈ s, uVal k R (u i) * uVal k R (u j) * hmW k R m T u := by
    intro u
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun u _ => hsq u), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ s) => Finset.sum_comm)]
  have hinner : ∀ i ∈ s,
      (∑ j ∈ s, ∑ u ∈ hmBox k R m T,
          uVal k R (u i) * uVal k R (u j) * hmW k R m T u)
        = A1_2 k R (W k) T * (A1 k R (W k) T) ^ (k - 2)
          + ((k : ℝ) - 2)
              * ((A1_1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 3)) := by
    intro i hi
    have him : i ≠ m := Finset.ne_of_mem_erase hi
    rw [← Finset.add_sum_erase s _ hi]
    have hdiagterm :
        (∑ u ∈ hmBox k R m T, uVal k R (u i) * uVal k R (u i) * hmW k R m T u)
          = A1_2 k R (W k) T * (A1 k R (W k) T) ^ (k - 2) := by
      rw [show (∑ u ∈ hmBox k R m T, uVal k R (u i) * uVal k R (u i) * hmW k R m T u)
            = ∑ u ∈ hmBox k R m T, uVal k R (u i) ^ 2 * hmW k R m T u from
          Finset.sum_congr rfl (fun u _ => by ring)]
      exact hmBox_uSq_diag k R m T i him
    have hoffterm : ∀ j ∈ s.erase i,
        (∑ u ∈ hmBox k R m T, uVal k R (u i) * uVal k R (u j) * hmW k R m T u)
          = A1_1 k R (W k) T ^ 2 * (A1 k R (W k) T) ^ (k - 3) := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjm : j ≠ m := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      rw [hmBox_u_cross k R m T i j him hjm (Ne.symm hji)]
      ring
    rw [hdiagterm, Finset.sum_congr rfl hoffterm, Finset.sum_const]
    have hcard2 : (s.erase i).card = k - 2 := by
      rw [Finset.card_erase_of_mem hi, hcard]; omega
    rw [hcard2, nsmul_eq_mul]
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk]; norm_num
    rw [hcast]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring
private lemma cheb_variance (k R : ℕ) (m : Fin k) (T : ℝ) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (hT0 : 0 ≤ T) (hA1pos : 0 < A1 k R (W k) T) :
    (∑ u ∈ hmBox k R m T,
        ((∑ i ∈ Finset.univ.erase m, uVal k R (u i))
            - ((k : ℝ) - 1) * A1_1 k R (W k) T / A1 k R (W k) T) ^ 2
          * hmW k R m T u)
      ≤ ((k : ℝ) - 1) * T ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
  classical
  set μ := ((k : ℝ) - 1) * A1_1 k R (W k) T / A1 k R (W k) T with hμ
  have hexpand : ∀ u,
      ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u
        = (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) ^ 2 * hmW k R m T u
          - 2 * μ * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) * hmW k R m T u)
          + μ ^ 2 * hmW k R m T u := by
    intro u; ring
  rw [Finset.sum_congr rfl (fun u _ => hexpand u), Finset.sum_add_distrib,
      Finset.sum_sub_distrib,
      show (∑ u ∈ hmBox k R m T,
              2 * μ * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) * hmW k R m T u))
          = 2 * μ * (∑ u ∈ hmBox k R m T,
              (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) * hmW k R m T u) from by
        rw [Finset.mul_sum],
      show (∑ u ∈ hmBox k R m T, μ ^ 2 * hmW k R m T u)
          = μ ^ 2 * (∑ u ∈ hmBox k R m T, hmW k R m T u) from by rw [Finset.mul_sum],
      hmBox_moment2 k R m T (by omega), hmBox_moment1, hmBox_sum]
  set a := A1 k R (W k) T with ha_def
  set a1 := A1_1 k R (W k) T with ha1_def
  set a2 := A1_2 k R (W k) T with ha2_def
  have ha0 : a ≠ 0 := ne_of_gt hA1pos
  set P := a ^ (k - 3) with hP
  have hp2 : a ^ (k - 2) = P * a := by rw [hP, ← pow_succ]; congr 1; omega
  have hp1 : a ^ (k - 1) = P * a ^ 2 := by rw [hP, show k - 1 = (k - 3) + 2 from by omega, pow_add]
  rw [hp2, hp1]
  have hident :
      ((k : ℝ) - 1) * a2 * (P * a) + ((k : ℝ) - 1) * ((k : ℝ) - 2) * a1 ^ 2 * P
          - 2 * μ * (((k : ℝ) - 1) * a1 * (P * a)) + μ ^ 2 * (P * a ^ 2)
        = ((k : ℝ) - 1) * P * (a * a2 - a1 ^ 2) := by
    rw [hμ]; field_simp; ring
  rw [hident]
  have ha2T : a2 ≤ T ^ 2 * a := A1_2_le_Tsq k R T (by omega) hR hT0
  have ha_nn : (0 : ℝ) ≤ a := hA1pos.le
  have ha1nn : (0 : ℝ) ≤ a1 := A1_1_nonneg k R (W k) T hR
  have hPnn : (0 : ℝ) ≤ P := by rw [hP]; exact pow_nonneg ha_nn _
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hinner : a * a2 - a1 ^ 2 ≤ T ^ 2 * a ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left ha2T ha_nn, sq_nonneg a1]
  have hk1P : (0 : ℝ) ≤ ((k : ℝ) - 1) * P := mul_nonneg hk1 hPnn
  linarith only [mul_le_mul_of_nonneg_left hinner hk1P]
theorem overshoot_cheb (k R : ℕ) (m : Fin k) (T c : ℝ) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT0 : 0 ≤ T) (hTk : 5 * T ≤ (k : ℝ)) (hc : c ≤ (7 / 10 : ℝ))
    (hA11 : A1_1 k R (W k) T ≤ c * A1 k R (W k) T)
    (hA1pos : 0 < A1 k R (W k) T) :
    (∑ u ∈ (hmBox k R m T).filter
        (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
        hmW k R m T u)
      ≤ (100 * T ^ 2 / (k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := by
  classical
  set μ := ((k : ℝ) - 1) * A1_1 k R (W k) T / A1 k R (W k) T with hμ
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hμle : μ ≤ (7 / 10 : ℝ) * (k : ℝ) := by
    rw [hμ, div_le_iff₀ hA1pos]
    nlinarith only [hc, hA1pos, mul_nonneg hk1 hA1pos.le, mul_le_mul_of_nonneg_left hA11 hk1]
  have hMarkov : ∀ u ∈ (hmBox k R m T).filter
      (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
      hmW k R m T u
        ≤ (100 / (k : ℝ) ^ 2)
            * (((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u) := by
    intro u hu
    rw [Finset.mem_filter, not_lt] at hu
    have hreg : (k : ℝ) / 10 ≤ (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ := by
      have hT5 : T ≤ (k : ℝ) / 5 := by linarith
      linarith [hu.2, hμle]
    have hk10 : (k : ℝ) ≤ 10 * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) := by linarith
    have hkk : (k : ℝ) ^ 2
        ≤ 100 * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 := by
      nlinarith [hk10, hkpos.le]
    have h1 : (1 : ℝ)
        ≤ (100 / (k : ℝ) ^ 2) * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
      linarith only [hkk]
    calc hmW k R m T u
        = 1 * hmW k R m T u := (one_mul _).symm
      _ ≤ ((100 / (k : ℝ) ^ 2) * ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2)
            * hmW k R m T u :=
          mul_le_mul_of_nonneg_right h1 (hmW_nonneg k R m T u)
      _ = (100 / (k : ℝ) ^ 2)
            * (((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u) := by ring
  calc (∑ u ∈ (hmBox k R m T).filter
            (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
            hmW k R m T u)
      ≤ ∑ u ∈ (hmBox k R m T).filter
            (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
            (100 / (k : ℝ) ^ 2)
              * (((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u) :=
        Finset.sum_le_sum hMarkov
    _ ≤ ∑ u ∈ hmBox k R m T,
            (100 / (k : ℝ) ^ 2)
              * (((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro u _ _
        exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hmW_nonneg k R m T u))
    _ = (100 / (k : ℝ) ^ 2)
          * (∑ u ∈ hmBox k R m T,
              ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) - μ) ^ 2 * hmW k R m T u) := by
        rw [Finset.mul_sum]
    _ ≤ (100 / (k : ℝ) ^ 2) * (((k : ℝ) - 1) * T ^ 2 * (A1 k R (W k) T) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left (cheb_variance k R m T hk hR hT0 hA1pos) (by positivity)
    _ ≤ (100 * T ^ 2 / (k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := by
        have hb : (0 : ℝ) ≤ T ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by positivity
        rw [show (100 / (k : ℝ) ^ 2) * (((k : ℝ) - 1) * T ^ 2 * (A1 k R (W k) T) ^ (k - 1))
              = 100 * ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T ^ 2 * (A1 k R (W k) T) ^ (k - 1)) from by
              ring,
            show (100 * T ^ 2 / (k : ℝ)) * (A1 k R (W k) T) ^ (k - 1)
              = 100 / (k : ℝ) * (T ^ 2 * (A1 k R (W k) T) ^ (k - 1)) from by ring]
        apply mul_le_mul_of_nonneg_right _ hb
        rw [div_le_div_iff₀ (by positivity) hkpos]
        linarith only [hkpos]
theorem overshoot_cheb_composed (k R : ℕ) (m : Fin k) (T : ℝ)
    (hk : 3 ≤ k) (hR : 2 ≤ R) (hT0 : 0 ≤ T) (hTk : 5 * T ≤ (k : ℝ))
    (hA1pos : 0 < A1 k R (W k) T)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T)
    (hX : 4 ≤ R0 k R T) (hlogk : 300 ≤ Real.log k)
    (hb4 : 4 ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k (W k)
        ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹) * Real.log k)
    (hEB : errB1 k (W k) ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹)) :
    (∑ u ∈ (hmBox k R m T).filter
        (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
        hmW k R m T u)
      ≤ (100 * T ^ 2 / (k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := by
  have hW : W k ≠ 0 := (W_squarefree k).ne_zero
  have hA11 := A1_1_le_seven_tenths k R (W k) T hW hk hR hT hT1 hX hlogk hb4 hEA hEB
  exact overshoot_cheb k R m T (7 / 10) hk hR hT0 hTk le_rfl hA11 hA1pos
end Salt.Maynard
end

-- Salt.Maynard.S2TensorCheb
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem overshoot_le_eighth (k R : ℕ) (m : Fin k) (T : ℝ) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT0 : 0 ≤ T) (hTk : 5 * T ≤ (k : ℝ)) (hA1pos : 0 < A1 k R (W k) T)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hlogk : 300 ≤ Real.log k) (hb4 : 4 ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k (W k)
        ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹) * Real.log k)
    (hEB : errB1 k (W k) ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹)) :
    (∑ u ∈ (hmBox k R m T).filter
        (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
        hmW k R m T u)
      ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) := by
  have hcomp := overshoot_cheb_composed k R m T hk hR hT0 hTk hA1pos hT hT1 hX hlogk hb4 hEA hEB
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLpos : (0 : ℝ) < Real.log k := by linarith
  have hLne : Real.log k ≠ 0 := ne_of_gt hLpos
  have hkeq : (T * Real.log k) ^ 8 = (k : ℝ) := by
    have h : T * Real.log k = (k : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [hT]; field_simp
    rw [h, ← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 8)) 8,
        ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hkeq2 : (k : ℝ) = T ^ 8 * (Real.log k) ^ 8 := by
    rw [mul_pow] at hkeq; exact hkeq.symm
  have hT2nn : (0 : ℝ) ≤ T ^ 2 := sq_nonneg T
  have hT6 : (1 : ℝ) ≤ T ^ 6 := one_le_pow₀ hT1
  have hL8 : (800 : ℝ) ≤ (Real.log k) ^ 8 := by
    have hmono : (300 : ℝ) ^ 8 ≤ (Real.log k) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hlogk 8
    have h3 : (800 : ℝ) ≤ (300 : ℝ) ^ 8 := by norm_num
    linarith
  have hLT : (800 : ℝ) ≤ (Real.log k) ^ 8 * T ^ 6 := by
    have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (Real.log k) ^ 8) hT6
    linarith
  have h800 : 800 * T ^ 2 ≤ (k : ℝ) := by
    rw [hkeq2]
    calc 800 * T ^ 2 ≤ ((Real.log k) ^ 8 * T ^ 6) * T ^ 2 :=
          mul_le_mul_of_nonneg_right hLT hT2nn
      _ = T ^ 8 * (Real.log k) ^ 8 := by ring
  have h8 : 100 * T ^ 2 / (k : ℝ) ≤ (1 / 8 : ℝ) := by
    rw [div_le_iff₀ hkpos]; linarith
  have hApow : (0 : ℝ) ≤ (A1 k R (W k) T) ^ (k - 1) := pow_nonneg hA1pos.le _
  calc (∑ u ∈ (hmBox k R m T).filter
            (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)),
            hmW k R m T u)
      ≤ (100 * T ^ 2 / (k : ℝ)) * (A1 k R (W k) T) ^ (k - 1) := hcomp
    _ ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right h8 hApow
theorem H_main_cheb (k R : ℕ) (m : Fin k) (T : ℝ) (hk : 16 ≤ k) (hR : 2 ≤ R)
    (hTk : 5 * T ≤ (k : ℝ)) (hA1pos : 0 < A1 k R (W k) T)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hlogk : 300 ≤ Real.log k) (hb4 : 4 ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k (W k)
        ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹) * Real.log k)
    (hEB : errB1 k (W k) ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹)) :
    (1 / 2 : ℝ) * (A1 k R (W k) T) ^ (k - 1)
      ≤ ∑ u ∈ Good k R m T,
          ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hT0 : 0 ≤ T := by linarith
  have hconv : ∑ u ∈ Good k R m T,
        ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ)
      = ∑ u ∈ Good k R m T, hmW k R m T u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Good, Finset.mem_filter] at hu
    obtain ⟨_, _, hmemS, _⟩ := hu
    rw [hmW]
    apply Finset.prod_congr rfl
    intro i hi
    rw [fTilde, if_pos (hmemS i (Finset.ne_of_mem_erase hi))]
  rw [hconv]
  have hsub := Good_subset_hmBox k R m T
  have hsd := Finset.sum_sdiff (f := hmW k R m T) hsub
  rw [hmBox_sum] at hsd
  set A := (hmBox k R m T).filter
      (fun u => ¬ ((∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T)) with hA
  set Bset := (hmBox k R m T).filter
      (fun u => ¬ (∀ i j, i ≠ j → Nat.Coprime (u i) (u j))) with hB
  have hsubAB : (hmBox k R m T) \ (Good k R m T) ⊆ A ∪ Bset := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    obtain ⟨huBox, huG⟩ := hu
    rw [Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_filter]
    by_cases hthr : (∑ i ∈ Finset.univ.erase m, uVal k R (u i)) < (k : ℝ) - T
    · by_cases hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)
      · exact absurd (mem_Good_of_hmBox k R m T hR hk1 hT0 huBox hthr hcop) huG
      · exact Or.inr ⟨huBox, hcop⟩
    · exact Or.inl ⟨huBox, hthr⟩
  have hsdle : ∑ u ∈ (hmBox k R m T) \ (Good k R m T), hmW k R m T u
      ≤ ∑ u ∈ A ∪ Bset, hmW k R m T u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubAB (fun u _ _ => hmW_nonneg k R m T u)
  have hunion : ∑ u ∈ A ∪ Bset, hmW k R m T u
      ≤ ∑ u ∈ A, hmW k R m T u + ∑ u ∈ Bset, hmW k R m T u := by
    have hui := Finset.sum_union_inter (s₁ := A) (s₂ := Bset) (f := hmW k R m T)
    have hinn : 0 ≤ ∑ u ∈ A ∩ Bset, hmW k R m T u :=
      Finset.sum_nonneg (fun u _ => hmW_nonneg k R m T u)
    linarith [hui]
  have hOver : ∑ u ∈ A, hmW k R m T u ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) :=
    overshoot_le_eighth k R m T (by omega) hR hT0 hTk hA1pos hT hT1 hX hlogk hb4 hEA hEB
  have hCop : ∑ u ∈ Bset, hmW k R m T u ≤ (1 / 8 : ℝ) * (A1 k R (W k) T) ^ (k - 1) :=
    hCop_bound k R m T hR hk
  have hApow : (0 : ℝ) ≤ (A1 k R (W k) T) ^ (k - 1) := pow_nonneg (A1_nonneg _ _ _ _) _
  linarith [hsd, hsdle, hunion, hOver, hCop, hApow]
theorem s2_tensor_lower_cheb (k R : ℕ) (m : Fin k) (T : ℝ) (hk : 16 ≤ k) (hR : 2 ≤ R)
    (hTk : 5 * T ≤ (k : ℝ))
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hlogk : 300 ≤ Real.log k) (hb4 : 4 ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k (W k)
        ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹) * Real.log k)
    (hEB : errB1 k (W k) ≤ (1 / 100) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹))
    (hB1 : 0 ≤ B1 k R (W k) T) :
    (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ))
      ≥ (1 / 4 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
  have h1mem : (1 : ℕ) ∈ sqfCop (R0 k R T) (W k) := by
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, squarefree_one, Nat.coprime_one_left _⟩
  have hA1pos : 0 < A1 k R (W k) T := by
    rw [A1]
    apply Finset.sum_pos' (fun r _ => by positivity)
    refine ⟨1, h1mem, ?_⟩
    have hfw : 0 < fWt k R 1 := fWt_pos (by norm_num) hR
    rw [Nat.totient_one]
    positivity
  have hDcube : (k : ℕ) ^ 3 ≤ D₀ k := le_max_left _ _
  have hD : 16 * k ≤ D₀ k := by
    have hk3 : 16 * k ≤ k ^ 3 := by
      have h16 : 16 ≤ k * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
      calc 16 * k ≤ (k * k) * k := Nat.mul_le_mul_right k h16
        _ = k ^ 3 := by ring
    exact le_trans hk3 hDcube
  exact s2_tensor_lower k R m T hR hB1
    (H_main_cheb k R m T hk hR hTk hA1pos hT hT1 hX hlogk hb4 hEA hEB)
    (H_omit_bound_closed k R m T hR (by omega) hD)
end Salt.Maynard
end

-- Salt.Maynard.FrontierFinal
section
open Finset Filter
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
lemma le_exp_eighth {L : ℝ} (hL : 256 ≤ L) : L ≤ Real.exp (L / 8) := by
  have h16 : L / 16 ≤ Real.exp (L / 16) := by
    have := Real.add_one_le_exp (L / 16); linarith
  have hnn : (0 : ℝ) ≤ L / 16 := by linarith
  have hsq : (L / 16) ^ 2 ≤ (Real.exp (L / 16)) ^ 2 := pow_le_pow_left₀ hnn h16 2
  have hexp2 : (Real.exp (L / 16)) ^ 2 = Real.exp (L / 8) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hLsq : L ≤ (L / 16) ^ 2 := by nlinarith only [hL]
  calc L ≤ (L / 16) ^ 2 := hLsq
    _ ≤ (Real.exp (L / 16)) ^ 2 := hsq
    _ = Real.exp (L / 8) := hexp2
omit [TupleChoice] in
lemma logk_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 256 ≤ Real.log k) :
    Real.log k ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hre : (k : ℝ) ^ ((1 : ℝ) / 8) = Real.exp (Real.log k / 8) := by
    rw [Real.rpow_def_of_pos hkpos]; ring_nf
  rw [hre]; exact le_exp_eighth hlogk
omit [TupleChoice] in
lemma k19_ge_four {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 9 ≤ Real.log k * (1 / 9) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 9) ≤ Real.exp (Real.log k * (1 / 9)) := Real.exp_le_exp.mpr h1
  have h3 : (4 : ℝ) ≤ Real.exp ((300 : ℝ) / 9) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 9); linarith
  linarith
omit [TupleChoice] in
lemma k172_ge_two {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 72 ≤ Real.log k * (1 / 72) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 72) ≤ Real.exp (Real.log k * (1 / 72)) := Real.exp_le_exp.mpr h1
  have h3 : (2 : ℝ) ≤ Real.exp ((300 : ℝ) / 72) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 72); linarith
  linarith
omit [TupleChoice] in
lemma k18_eq_k19_k172 {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ ((1 : ℝ) / 8) = (k : ℝ) ^ ((1 : ℝ) / 9) * (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_add hkpos]; norm_num
omit [TupleChoice] in
lemma k19_add_one_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (k : ℝ) ^ ((1 : ℝ) / 9) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have h9 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := k19_ge_four hk hlogk
  have h72 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := k172_ge_two hk hlogk
  have hsplit := k18_eq_k19_k172 hk
  have h9nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by positivity
  nlinarith only [h9, h72, hsplit]
omit [TupleChoice] in
lemma T_ge_one {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k := by
  have hlogkpos : (0 : ℝ) < Real.log k := by linarith
  rw [le_div_iff₀ hlogkpos, one_mul]
  exact logk_le_k18 hk (by linarith)
omit [TupleChoice] in
lemma five_T_le {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    5 * ((k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) ≤ (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogkpos : (0 : ℝ) < Real.log k := by linarith
  have hk18le : (k : ℝ) ^ ((1 : ℝ) / 8) ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) ^ ((1 : ℝ) / 8) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  rw [← mul_div_assoc, div_le_iff₀ hlogkpos]
  nlinarith only [hlogk, hk18le, hkpos, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
omit [TupleChoice] in
lemma logR_lower (N' : ℕ) (hN' : (2 : ℝ) ^ 30 ≤ (N' : ℝ)) :
    Real.log N' / 6 ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hN']
  have hxpos : (0 : ℝ) < x := by linarith
  set R := ⌊x ^ ((1 : ℝ) / 5)⌋₊ with hR
  have h30 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 30) := by
    have h2 : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) ≤ x ^ ((1 : ℝ) / 30) :=
      Real.rpow_le_rpow (by positivity) hN' (by norm_num)
    have he : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) = 2 := by
      rw [← Real.rpow_natCast 2 30, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  have hsplit : x ^ ((1 : ℝ) / 5) = x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 30) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hx6pos : (0 : ℝ) < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hxpos _
  have hx6ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx1 (by norm_num)
  have hbig : 2 * x ^ ((1 : ℝ) / 6) ≤ x ^ ((1 : ℝ) / 5) := by
    rw [hsplit]; nlinarith only [h30, hx6pos]
  have hfloor : x ^ ((1 : ℝ) / 5) - 1 ≤ (R : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 5)); rw [← hR] at this; linarith
  have hRge : x ^ ((1 : ℝ) / 6) ≤ (R : ℝ) := by linarith only [hfloor, hbig, hx6ge1]
  have hlog := Real.log_le_log hx6pos hRge
  rw [Real.log_rpow hxpos] at hlog
  linarith [hlog]
omit [TupleChoice] in
lemma R_ge_two (N' : ℕ) (hN' : (32 : ℝ) ≤ (N' : ℝ)) :
    2 ≤ ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
  set x := (N' : ℝ) with hx
  have hge : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have h2 : ((32 : ℝ)) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hN' (by norm_num)
    have he : ((32 : ℝ)) ^ ((1 : ℝ) / 5) = 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast 2 5,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  exact Nat.le_floor (by exact_mod_cast hge)
omit [TupleChoice] in
lemma eventually_logR_ge (t : ℝ) :
    ∀ᶠ N' : ℕ in atTop, t ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have htend : Filter.Tendsto (fun N' : ℕ => Real.log (N' : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2 ^ 30 : ℕ)), htend.eventually_ge_atTop (6 * t)]
    with N' h30 hlog
  have hN30 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast h30
  have := logR_lower N' hN30
  linarith [this, hlog]
omit [TupleChoice] in
lemma eventually_rho_logR_ge (k₀ : ℕ) (T t : ℝ) (hρ : 0 < T / (k₀ : ℝ)) :
    ∀ᶠ N' : ℕ in atTop,
      t ≤ T / (k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  filter_upwards [eventually_logR_ge (t / (T / (k₀ : ℝ)))] with N' h
  rw [div_le_iff₀ hρ] at h
  rw [mul_comm]; exact h
lemma eventually_phiW_logR_ge (k₀ : ℕ) (C : ℝ) :
    ∀ᶠ N' : ℕ in atTop,
      C ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
  have hφpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  filter_upwards [eventually_logR_ge (C / (Nat.totient (W k₀) / W k₀ : ℝ))] with N' h
  rw [div_le_iff₀ hφpos] at h
  rw [mul_comm]; exact h
omit [TupleChoice] in
lemma bParam_rho_logR (k₀ R : ℕ) (T : ℝ) (hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀) :
    bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) = (k₀ : ℝ) ^ ((1 : ℝ) / 8) := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogR : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  rw [hT]; unfold bParam; field_simp
omit [TupleChoice] in
lemma R0_ge_four (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    4 ≤ R0 k₀ R T := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hexp : (R : ℝ) ^ (T / (k₀ : ℝ)) = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [Real.rpow_def_of_pos hRpos, mul_comm]
  have h8 : (8 : ℝ) ≤ (R : ℝ) ^ (T / (k₀ : ℝ)) := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (T / (k₀ : ℝ) * Real.log R) := Real.exp_le_exp.mpr hρR
  have h4 : 4 ≤ ⌊(R : ℝ) ^ (T / (k₀ : ℝ))⌋₊ := Nat.le_floor (by push_cast; linarith)
  rwa [R0]
omit [TupleChoice] in
lemma logR0m1_lower (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    T / (k₀ : ℝ) * Real.log R - Real.log 2 ≤ Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set Rρ := (R : ℝ) ^ (T / (k₀ : ℝ)) with hRρ
  have hexp : Rρ = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [hRρ, Real.rpow_def_of_pos hRpos, mul_comm]
  have hRρ8 : (8 : ℝ) ≤ Rρ := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hρR
  have hlogRρ : Real.log Rρ = T / (k₀ : ℝ) * Real.log R := by rw [hexp, Real.log_exp]
  have hR0eq : R0 k₀ R T = ⌊Rρ⌋₊ := by rw [R0, hRρ]
  have hlt := Nat.lt_floor_add_one Rρ
  rw [← hR0eq] at hlt
  have hR0ge : Rρ - 1 ≤ (R0 k₀ R T : ℝ) := by linarith [hlt]
  have hpos : (0 : ℝ) < Rρ / 2 := by linarith
  have hle : Rρ / 2 ≤ (R0 k₀ R T : ℝ) - 1 := by linarith
  have hmono := Real.log_le_log hpos hle
  rw [Real.log_div (by linarith) (by norm_num), hlogRρ] at hmono
  linarith [hmono]
omit [TupleChoice] in
lemma bParam_log2_le (k₀ R : ℕ) (_hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hlogR : (k₀ : ℝ) * Real.log k₀ * Real.log 2 ≤ Real.log R) :
    bParam k₀ R * Real.log 2 ≤ 1 := by
  have hlogR0 : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  unfold bParam
  rw [div_mul_eq_mul_div, div_le_one hlogR0]
  linarith [hlogR]
omit [TupleChoice] in
lemma hbLo_of (k₀ R : ℕ) (T : ℝ) (hk : 3072 ≤ k₀) (hR : 2 ≤ R)
    (hlogk : 300 ≤ Real.log k₀)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R)
    (hblog2 : bParam k₀ R * Real.log 2 ≤ 1) :
    (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hbpos := bParam_pos (show 2 ≤ k₀ by omega) hR
  have hlow := logR0m1_lower k₀ R T hR hρR
  have hmul := mul_le_mul_of_nonneg_left hlow hbpos.le
  have hid := bParam_rho_logR k₀ R T (by omega) hR hT
  have hk18 := k19_add_one_le_k18 (show 0 < k₀ by omega) hlogk
  have hexpand : bParam k₀ R * (T / (k₀ : ℝ) * Real.log R - Real.log 2)
      = bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) - bParam k₀ R * Real.log 2 := by ring
  rw [hexpand, hid] at hmul
  linarith [hmul, hk18, hblog2]
omit [TupleChoice] in
lemma hb4_of (k₀ R : ℕ) (T : ℝ) (hlogk : 300 ≤ Real.log k₀) (hk₀ : 0 < k₀)
    (hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1)) :
    4 ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have := k19_ge_four hk₀ hlogk
  linarith
omit [TupleChoice] in
lemma bParam_inv (k₀ R : ℕ) :
    (bParam k₀ R)⁻¹ = Real.log R / ((k₀ : ℝ) * Real.log k₀) := by
  unfold bParam; rw [inv_div]
lemma hEB_ratio_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 18 * (k₀ : ℝ) * errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ * Real.log k₀ / 18 := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (Nat.totient (W k₀) / W k₀ : ℝ) * (Real.log R / ((k₀ : ℝ) * Real.log k₀))
        * Real.log k₀ / 18
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (18 * (k₀ : ℝ)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
lemma hEA_cheb_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 100 * (k₀ : ℝ) * errA1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errA1 k₀ (W k₀)
      ≤ (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹) * Real.log k₀ := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ)
        * (Real.log R / ((k₀ : ℝ) * Real.log k₀))) * Real.log k₀
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (100 * (k₀ : ℝ)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
lemma hEB_cheb_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 100 * (k₀ : ℝ) * Real.log k₀ * errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errB1 k₀ (W k₀)
      ≤ (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹) := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ)
        * (Real.log R / ((k₀ : ℝ) * Real.log k₀)))
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (100 * ((k₀ : ℝ) * Real.log k₀)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
end Salt.Maynard
end

open Salt.Maynard Filter Finset


theorem part1 : _root_.OMA_H3_H1_1_prop := by
  intro k₀ hk3072 hlogk
  classical
  have hk0pos : 0 < k₀ := by omega
  have hlogkpos : (0 : ℝ) < Real.log k₀ := by linarith
  set T := (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀ with hTdef
  have hTpos : (0 : ℝ) < T := by rw [hTdef]; positivity
  have hT1 : 1 ≤ T := T_ge_one hk0pos hlogk
  have hρpos : (0 : ℝ) < T / (k₀ : ℝ) := div_pos hTpos (by exact_mod_cast hk0pos)
  have hTk : 5 * T ≤ (k₀ : ℝ) := by rw [hTdef]; exact five_T_le hk0pos hlogk
  have hWne : W k₀ ≠ 0 := (W_squarefree k₀).ne_zero
  have hcombined := (eventually_rho_logR_ge k₀ T (Real.log 8) hρpos).and
    ((eventually_logR_ge ((k₀ : ℝ) * Real.log k₀ * Real.log 2)).and
    ((eventually_phiW_logR_ge k₀ (100 * (k₀ : ℝ) * errA1 k₀ (W k₀))).and
    ((eventually_phiW_logR_ge k₀ (100 * (k₀ : ℝ) * Real.log k₀ * errB1 k₀ (W k₀))).and
    ((eventually_phiW_logR_ge k₀ (18 * (k₀ : ℝ) * errB1 k₀ (W k₀))).and
    (Filter.eventually_ge_atTop ((2 : ℕ) ^ 30))))))
  filter_upwards [hcombined] with N' hfacts
  obtain ⟨hρR, hlogRbig, hthrEAc, hthrEBc, hthrEBr, hgeB⟩ := hfacts
  intro m
  set R := ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hRdef
  have hN'r2 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast hgeB
  have h32 : (32 : ℝ) ≤ (N' : ℝ) := by
    have : (32 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    linarith
  have hR : 2 ≤ R := R_ge_two N' h32
  have hX : 4 ≤ R0 k₀ R T := R0_ge_four k₀ R T hR hρR
  have hblog2 : bParam k₀ R * Real.log 2 ≤ 1 := bParam_log2_le k₀ R (by omega) hR hlogRbig
  have hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) :=
    hbLo_of k₀ R T hk3072 hR hlogk hTdef hρR hblog2
  have hb4 : 4 ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) :=
    hb4_of k₀ R T hlogk hk0pos hbLo
  have hEAc := hEA_cheb_of k₀ R (by omega) hR hthrEAc
  have hEBc := hEB_cheb_of k₀ R (by omega) hR hthrEBc
  have hEBr := hEB_ratio_of k₀ R (by omega) hR hthrEBr
  have hB1nn : 0 ≤ B1 k₀ R (W k₀) T := B1_nonneg k₀ R (W k₀) T hR
  have hA1nn : 0 ≤ A1 k₀ R (W k₀) T := A1_nonneg k₀ R (W k₀) T
  have hcheb := s2_tensor_lower_cheb k₀ R m T (by omega) hR hTk hTdef hT1 hX hlogk hb4
    hEAc hEBc hB1nn
  exact hcheb

end OMA_H3_Part1
end

section
namespace OMA_H3_Part2
-- Salt.Maynard.Mertens
section
open Finset ArithmeticFunction
namespace Salt.Maynard
theorem divisors_eq_filter_Ioc {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Finset.Ioc 0 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hdn : d ≤ n := Nat.le_of_dvd hn hd
    exact ⟨⟨hdpos, hdn.trans hnN⟩, hd⟩
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hn.ne'⟩
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have hstep : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N,
          (if d ∣ n then Λ d else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n),
      divisors_eq_filter_Ioc hn.1 hn.2, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    nsmul_eq_mul, mul_comm]
theorem sum_log_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
  have hle : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log N := by
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    apply Real.log_le_log (by exact_mod_cast hn.1)
    exact_mod_cast hn.2
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hle
  exact hle
theorem cast_div_ge {N d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hdm := Nat.div_add_mod N d
  have hlt := Nat.mod_lt N hd
  have hnat : N ≤ d * (N / d) + d := by omega
  have hcast : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hnat
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add]
  rw [div_le_iff₀ hdr]
  nlinarith [hcast]
theorem sum_vonMangoldt_eq_psi (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        - (∑ d ∈ Finset.Ioc 0 N, Λ d)
      ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := cast_div_ge hd.1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd.1
    have : (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by
      have hdne : (d : ℝ) ≠ 0 := hdr.ne'
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hge hΛ
  have hstep1 : ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← sum_log_eq_sum_vonMangoldt_mul_div]
    exact sum_log_le N
  have hpsi : ∑ d ∈ Finset.Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
    rw [sum_vonMangoldt_eq_psi]
    exact Chebyshev.psi_le_const_mul_self hNr.le
  have hcomb : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
      ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
    calc (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        = ((N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
            - ∑ d ∈ Finset.Ioc 0 N, Λ d) + ∑ d ∈ Finset.Ioc 0 N, Λ d := by ring
      _ ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
            have := hlow.trans hstep1
            linarith [hpsi]
  rw [← le_div_iff₀' hNr] at hcomb
  have heq : ((N : ℝ) * Real.log N + (Real.log 4 + 4) * N) / N
      = Real.log N + (Real.log 4 + 4) := by
    field_simp
  exact hcomb.trans (le_of_eq heq)
theorem filter_prime_range_eq_Ioc (N : ℕ) :
    (Finset.range (N + 1)).filter Nat.Prime = (Finset.Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
theorem sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log N + (Real.log 4 + 4) := by
  rw [filter_prime_range_eq_Ioc]
  refine le_trans ?_ (sum_vonMangoldt_div_le hN)
  have hsub : (Finset.Ioc 0 N).filter Nat.Prime ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hcongr : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log p / p
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ p / p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hcongr]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro d _ _
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  positivity
open MeasureTheory Set intervalIntegral
noncomputable def mF (t : ℝ) : ℝ := (Real.log t)⁻¹
noncomputable def mC (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
theorem mC_zero : mC 0 = 0 := by simp [mC, Nat.not_prime_zero]
theorem mC_one : mC 1 = 0 := by simp [mC, Nat.not_prime_one]
theorem mC_nonneg (k : ℕ) : 0 ≤ mC k := by
  unfold mC
  split
  · rename_i hp
    have : (1 : ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
    have h0 : (0 : ℝ) ≤ Real.log k := Real.log_nonneg this
    positivity
  · exact le_refl 0
theorem hasDerivAt_mF {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt mF (-(x * Real.log x ^ 2)⁻¹) x := by
  have hx0 : x ≠ 0 := by positivity
  have hxlog : Real.log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-x⁻¹ / (Real.log x) ^ 2) x := h1.inv hxlog
  have heq : -x⁻¹ / (Real.log x) ^ 2 = -(x * Real.log x ^ 2)⁻¹ := by
    field_simp
  rw [heq] at h2
  exact h2
theorem differentiableAt_mF {x : ℝ} (hx : 2 ≤ x) : DifferentiableAt ℝ mF x :=
  (hasDerivAt_mF hx).differentiableAt
theorem deriv_mF {x : ℝ} (hx : 2 ≤ x) : deriv mF x = -(x * Real.log x ^ 2)⁻¹ :=
  (hasDerivAt_mF hx).deriv
theorem integrableOn_deriv_mF (N : ℕ) :
    IntegrableOn (deriv mF) (Set.Icc 2 (N : ℝ)) := by
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.log hne0
    have hbase : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.mul (hlogcont.pow 2)
    apply ContinuousOn.neg
    apply hbase.inv₀
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    positivity
  have hint : IntegrableOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hint.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [Set.mem_Icc] at ht
  rw [deriv_mF ht.1]
theorem sum_mC_Icc_eq (M : ℕ) :
    ∑ k ∈ Finset.Icc 0 M, mC k
      = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p / p := by
  have hset : (Finset.Icc 0 M) = Finset.range (M + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hset]
  unfold mC
  rw [Finset.sum_filter]
theorem sum_mC_Icc_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 0 M, mC k :=
  Finset.sum_nonneg (fun k _ => mC_nonneg k)
theorem sum_mC_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 0 M, mC k ≤ Real.log M + (Real.log 4 + 4) := by
  rw [sum_mC_Icc_eq]
  exact sum_log_div_prime_le hM
theorem continuousOn_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log hne0))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' hlog
theorem continuousOn_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_id.log hne0).pow 2))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog)
theorem integral_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t)⁻¹
      = Real.log (Real.log N) - Real.log (Real.log 2) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlog hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
    have hinner : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have houter : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) := Real.hasDerivAt_log hlogne
    have hcomp := houter.comp x hinner
    have hval : (Real.log x)⁻¹ * x⁻¹ = (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [hval] at hcomp
    exact hcomp
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using key
theorem integral_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹
      = (Real.log 2)⁻¹ - (Real.log N)⁻¹ := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlogsq hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx2 : (2 : ℝ) ≤ x := hx.1
    have h := (hasDerivAt_mF hx2).neg
    rwa [neg_neg] at h
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [key]; ring
theorem sum_inv_prime_le_aux {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p
      ≤ Real.log (Real.log N)
        + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2N : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hle
  set c₀ : ℝ := Real.log 4 + 4 with hc₀
  have hc₀nn : 0 ≤ c₀ := by
    rw [hc₀]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have habel := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one (N : ℝ)
    (fun t ht => differentiableAt_mF (by simp only [Set.mem_Icc] at ht; exact ht.1))
    (integrableOn_deriv_mF N)
  rw [Nat.floor_natCast] at habel
  have hLHS : ∑ k ∈ Finset.Icc 0 N, mF k * mC k
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    have hIcc : (Finset.Icc 0 N) = Finset.range (N + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold mF mC
    by_cases hk : k.Prime
    · simp only [hk, if_true]
      have hk2 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hlogk : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk2)
      field_simp
    · simp only [hk, if_false, mul_zero]
  rw [hLHS] at habel
  rw [habel]
  set B : ℝ := ∑ k ∈ Finset.Icc 0 N, mC k with hB
  have hBle : B ≤ Real.log N + c₀ := sum_mC_Icc_le (by omega)
  have hBnn : 0 ≤ B := sum_mC_Icc_nonneg N
  have hT1 : mF (N : ℝ) * B ≤ 1 + c₀ / Real.log 2 := by
    have hmul : mF (N : ℝ) * B ≤ (Real.log N)⁻¹ * (Real.log N + c₀) := by
      rw [mF]; exact mul_le_mul_of_nonneg_left hBle (by positivity)
    have hsimp : (Real.log N)⁻¹ * (Real.log N + c₀) = 1 + c₀ / Real.log N := by
      field_simp
    have hfrac : c₀ / Real.log N ≤ c₀ / Real.log 2 :=
      div_le_div_of_nonneg_left hc₀nn hlog2pos hlog2N
    rw [hsimp] at hmul; linarith
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k with hS
  have hgint : IntegrableOn (fun t => deriv mF t * S t) (Set.Ioc 2 (N : ℝ)) :=
    (integrableOn_mul_sum_Icc mC (m := 0) (by norm_num) (integrableOn_deriv_mF N)).mono_set
      Set.Ioc_subset_Icc_self
  have hUcont : ContinuousOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Icc 2 (N : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
      have := continuousOn_inv_tlogsq hN; rwa [Set.uIcc_of_le hle] at this
    have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
      intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
    exact h1.mul ((continuousOn_id.log hne0).add continuousOn_const)
  have hUint : IntegrableOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Ioc 2 (N : ℝ)) :=
    (hUcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc 2 (N : ℝ),
      -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) ≤ deriv mF t * S t := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hinvnn : (0 : ℝ) ≤ (t * Real.log t ^ 2)⁻¹ := by positivity
    have hfloor1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t))
    have hfloorpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast hfloor1
    have hSbound : S t ≤ Real.log t + c₀ := by
      rw [hS]
      refine (sum_mC_Icc_le hfloor1).trans ?_
      have : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
        Real.log_le_log hfloorpos (Nat.floor_le ht0.le)
      linarith
    have hderiv : deriv mF t = -(t * Real.log t ^ 2)⁻¹ := deriv_mF ht2
    rw [hderiv]
    have hkey : (t * Real.log t ^ 2)⁻¹ * S t
        ≤ (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀) :=
      mul_le_mul_of_nonneg_left hSbound hinvnn
    nlinarith [hkey]
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := by
    refine setIntegral_mono_on ?_ hgint measurableSet_Ioc hpt
    exact hUint.neg
  rw [MeasureTheory.integral_neg] at hmono
  have hUeval : ∫ t in Set.Ioc 2 (N : ℝ), (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
      = (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hle]
    have hsplit : ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
        = ∫ t in (2 : ℝ)..N, ((t * Real.log t)⁻¹ + c₀ * (t * Real.log t ^ 2)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
      field_simp
    rw [hsplit, intervalIntegral.integral_add (continuousOn_inv_tlog hN).intervalIntegrable
      ((continuousOn_inv_tlogsq hN).intervalIntegrable.const_mul c₀),
      intervalIntegral.integral_const_mul, integral_inv_tlog hN, integral_inv_tlogsq hN]
  have hIbound : -(∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t)
      ≤ (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← hUeval]; linarith [hmono]
  have hcNpos : 0 ≤ c₀ * (Real.log N)⁻¹ := by positivity
  have hc2 : c₀ * (Real.log 2)⁻¹ = c₀ / Real.log 2 := by rw [div_eq_mul_inv]
  have hmix : c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) ≤ c₀ / Real.log 2 := by
    rw [mul_sub, hc2]; linarith [hcNpos]
  have hInt_eq : (∫ t in Set.Ioc 2 (N : ℝ),
        deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      = ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := rfl
  rw [hInt_eq, mul_div_assoc]
  linarith [hT1, hIbound, hmix]
theorem sum_Icc_telescope {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k) = 1 - 1 / m := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    field_simp
    ring
end Salt.Maynard
end

-- Salt.Brun.M3Expansion
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega
namespace Salt.M3Expansion
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
lemma rad_eq_primeFactors {m ℓ : ℕ} (h : rad m = ℓ) : m.primeFactors = ℓ.primeFactors := by
  rw [← h, rad]
  exact (Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm
lemma rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  rw [rad]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha))
        (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb))).mpr hab)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
end Salt.M3Expansion
end

-- Salt.Brun.CongruenceCounting
section
open Finset
variable (d : ℕ) (S : Finset ℕ)
lemma block_mod_bij (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) = Finset.range d := by
  have hinj : Set.InjOn (· % d) (Finset.Ico (N + 1) (N + 1 + d) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only at hab
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hcard : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)).card = d := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hsub : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) ⊆ Finset.range d := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨n, _, rfl⟩ := hr
    simp [Nat.mod_lt _ hd]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
lemma block_count (hd : 0 < d) (N : ℕ) :
    ((Finset.Ico (N + 1) (N + 1 + d)).filter (fun n => n % d ∈ S)).card
      = (S ∩ Finset.range d).card := by
  apply Finset.card_bij (fun n _ => n % d)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    exact ⟨hn.2, Nat.mod_lt _ hd⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  · intro r hr
    simp only [Finset.mem_inter, Finset.mem_range] at hr
    have hex : r ∈ (Finset.Ico (N + 1) (N + 1 + d)).image (· % d) := by
      rw [block_mod_bij N d hd]; simp [hr.2]
    simp only [Finset.mem_image] at hex
    obtain ⟨n, hn, hnr⟩ := hex
    exact ⟨n, by simp only [Finset.mem_filter]; exact ⟨hn, hnr ▸ hr.1⟩, hnr⟩
end

-- Salt.Maynard.PhiAtom
section
open Finset
open Salt.M3Expansion (rad rad_squarefree rad_eq_primeFactors)
namespace Salt.Maynard
def sqfCop (x B : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun r => Squarefree r ∧ Nat.Coprime r B)
noncomputable def phiAtomSum (x B : ℕ) : ℝ :=
  ∑ r ∈ sqfCop x B, (1 : ℝ) / (Nat.totient r)
noncomputable def copHarmonic (x B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range x).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
lemma totient_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) h
lemma totient_squarefree_cast {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  rw [totient_squarefree hr, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  push_cast [Nat.cast_sub h1]
  ring
lemma geom_inv_bound {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((p : ℝ))⁻¹ ^ j ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := ((p : ℝ))⁻¹ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, inv_lt_one_iff₀]; right; linarith
  have hshift : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, r ^ j = r * ∑ j ∈ Finset.range N, r ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]; ring
  rw [hshift K]
  have hgeo : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  calc r * ∑ j ∈ Finset.range K, r ^ j
      ≤ r * (1 - r)⁻¹ := by exact mul_le_mul_of_nonneg_left hgeo hr0
    _ = ((p : ℝ) - 1)⁻¹ := by
        rw [hr]
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have h1 : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← mul_inv]
        congr 1
        rw [mul_sub, mul_inv_cancel₀ hpne, mul_one]
lemma inv_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ((m : ℝ))⁻¹ = ∏ p ∈ m.primeFactors, ((p : ℝ))⁻¹ ^ (m.factorization p) := by
  have hprodnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden : ∏ p ∈ m.primeFactors, ((p : ℝ)) ^ (m.factorization p) = (m : ℝ) := by
    have hcast : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hprodnat]
    rw [Nat.cast_prod] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  rw [← hden, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [inv_pow]
lemma fiber_sum_le_inv_totient {x r : ℕ} (hr : Squarefree r) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n < x ∧ rad n = r) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ((Nat.totient r : ℝ))⁻¹ := by
  classical
  let φe : ℕ → (∀ p ∈ r.primeFactors, ℕ) := fun m p _ => m.factorization p
  have hval : ∀ n ∈ F, ((n : ℝ))⁻¹
      = ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (n.factorization (q : ℕ)) := by
    intro n hn
    obtain ⟨hn0, _, hnrad⟩ := hF n hn
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [inv_eq_prod_primeFactors hn0, hpf, ← Finset.prod_attach]
  have hinj : Set.InjOn φe ↑F := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    obtain ⟨ha0, _, harad⟩ := hF a ha
    obtain ⟨hb0, _, hbrad⟩ := hF b hb
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro q
    by_cases hq : q ∈ r.primeFactors
    · exact congrFun (congrFun hab q) hq
    · have hqa : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors harad]
        exact hq
      have hqb : b.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors hbrad]
        exact hq
      rw [hqa, hqb]
  have hsub : F.image φe ⊆ r.primeFactors.pi (fun _ => Finset.Icc 1 x) := by
    refine Finset.forall_mem_image.2 fun n hnF => ?_
    obtain ⟨hn0, hnx, hnrad⟩ := hF n hnF
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [Finset.mem_pi]
    intro p hp
    change n.factorization p ∈ Finset.Icc 1 x
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hpn : p ∈ n.primeFactors := by rw [hpf]; exact hp
      exact (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hpn)
    · have hlt : n.factorization p < n := Nat.factorization_lt p hn0
      omega
  calc ∑ n ∈ F, ((n : ℝ))⁻¹
      = ∑ e ∈ F.image φe,
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun n hn => hval n hn)
    _ ≤ ∑ e ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 x),
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.prod_nonneg (fun q _ => by positivity)
    _ = ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.Icc 1 x, ((p : ℝ))⁻¹ ^ j :=
        (Finset.prod_sum r.primeFactors (fun _ => Finset.Icc 1 x)
          (fun p j => ((p : ℝ))⁻¹ ^ j)).symm
    _ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro p hp
          exact geom_inv_bound (Nat.prime_of_mem_primeFactors hp) x
    _ = ((Nat.totient r : ℝ))⁻¹ := by
        rw [totient_squarefree_cast hr, ← Finset.prod_inv_distrib]
lemma copHarmonic_eq (x B : ℕ) :
    copHarmonic x B
      = ∑ n ∈ (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B), ((n : ℝ))⁻¹ := by
  unfold copHarmonic
  simp_rw [one_div]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter, not_and] at hn'
    have : n = 0 := by
      by_contra h0
      exact absurd ⟨h0, hn.2⟩ (hn' hn.1)
    simp [this]
lemma copHarmonic_le_phiAtomSum (x B : ℕ) : copHarmonic x B ≤ phiAtomSum x B := by
  classical
  rw [copHarmonic_eq]
  set dom := (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B) with hdom
  have hmaps : ∀ n ∈ dom, rad n ∈ sqfCop x B := by
    intro n hn
    rw [hdom, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hn0, hncop⟩ := hn
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, rad_squarefree n, Nat.Coprime.coprime_dvd_left hdvd hncop⟩
    calc rad n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      _ < x := hnx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => ((n : ℝ))⁻¹)]
  unfold phiAtomSum
  simp_rw [one_div]
  apply Finset.sum_le_sum
  intro r hr
  rw [sqfCop, Finset.mem_filter] at hr
  refine fiber_sum_le_inv_totient (x := x) hr.2.1 _ (fun n hn => ?_)
  rw [Finset.mem_filter, hdom, Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨hn.1.2.1, hn.1.1, hn.2⟩
def copRes (B : ℕ) : Finset ℕ := (Finset.range B).filter (fun a => Nat.Coprime a B)
lemma coprime_mod_iff {n B : ℕ} : Nat.Coprime (n % B) B ↔ Nat.Coprime n B := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
lemma copRes_card (B : ℕ) : (copRes B).card = Nat.totient B := by
  rw [Nat.totient_eq_card_coprime]
  unfold copRes
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Nat.coprime_comm]
lemma block_coprime_card (B : ℕ) (hB : 0 < B) (j : ℕ) :
    ((Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B)).card
      = Nat.totient B := by
  have h := block_count B (copRes B) hB (j * B)
  have hfilter : (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => n % B ∈ copRes B)
      = (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B) := by
    apply Finset.filter_congr
    intro n _
    simp only [copRes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hc⟩; exact coprime_mod_iff.mp hc
    · intro hc; exact ⟨Nat.mod_lt _ hB, coprime_mod_iff.mpr hc⟩
  have hinter : copRes B ∩ Finset.range B = copRes B :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [hfilter, hinter, copRes_card] at h
  exact h
lemma block_sum_lower (B : ℕ) (hB : 0 < B) (j : ℕ) :
    (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) ≤
      ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n := by
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) * B := by positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / (((j : ℝ) + 1) * B) ≤ (1 : ℝ) / n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 0 < n := by omega
    have h2 : n ≤ (j + 1) * B := by
      have : (j + 1) * B = j * B + B := by ring
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast h1
    · exact_mod_cast h2
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B : ℝ) * ((1 : ℝ) / (((j : ℝ) + 1) * B)) := by ring
    _ ≤ _ := this
lemma sum_Icc_mul_eq_sum_blocks (B : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), f n
      = ∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
            f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * B = q * B + B := by ring
    have hsplit : Finset.Icc 1 ((q + 1) * B)
        = Finset.Icc 1 (q * B) ∪ Finset.Ico (q * B + 1) (q * B + 1 + B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, hmul]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * B)) (Finset.Ico (q * B + 1) (q * B + 1 + B)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico] at hn'
      omega
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, Finset.sum_range_succ]
lemma harmonic_real (q : ℕ) :
    ((harmonic q : ℚ) : ℝ) = ∑ j ∈ Finset.range q, ((j : ℝ) + 1)⁻¹ := by
  unfold harmonic
  push_cast
  rfl
lemma sum_block_main (B : ℕ) (q : ℕ) :
    ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := by
  rw [harmonic_real, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
lemma copHarmonic_lower (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ copHarmonic x B := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      have hqx : q * B ≤ x - 1 := Nat.div_mul_le_self (x - 1) B
      exact ⟨by omega, hn.2⟩
    · intro n _ _
      positivity
  have hB1 : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [sum_Icc_mul_eq_sum_blocks]
    exact Finset.sum_le_sum (fun j _ => block_sum_lower B hB0 j)
  have hC : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hD : Real.log x - Real.log B ≤ ((harmonic q : ℚ) : ℝ) := by
    have h1 : Real.log ((q : ℝ) + 1) ≤ ((harmonic q : ℚ) : ℝ) := by
      have h := log_add_one_le_harmonic q
      push_cast at h
      exact h
    have h2 : Real.log x - Real.log B ≤ Real.log ((q : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hBR)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hBR]
      have : (x : ℝ) ≤ ((q + 1) * B : ℕ) := by exact_mod_cast hxq
      push_cast at this
      linarith
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  calc (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      = (Nat.totient B / B : ℝ) * (Real.log x - Real.log B) := by ring
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hD hnn
    _ = ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := hC.symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := hB1
    _ ≤ copHarmonic x B := hA
end Salt.Maynard
end

-- Salt.Maynard.Rankin
section
open Finset
namespace Salt.Maynard
noncomputable def rFac (L p : ℕ) : ℝ := (L : ℝ) / ((p : ℝ) - 1)
lemma rFac_nonneg (L : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ rFac L p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  refine div_nonneg (by positivity) (by linarith)
lemma rankin_term_eq (L : ℕ) {q : ℕ} (hq : Squarefree q) :
    (L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
      = ∏ p ∈ q.primeFactors, rFac L p := by
  simp only [rFac]
  rw [totient_squarefree_cast hq, Finset.prod_div_distrib, Finset.prod_const]
end Salt.Maynard
end

-- Salt.Maynard.Tuple
section
namespace Salt.Maynard
open Finset
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a
theorem Admissible.mono {H H' : Finset ℕ} (hH' : H' ⊆ H) (h : Admissible H) :
    Admissible H' := by
  intro p hp
  obtain ⟨a, ha⟩ := h p hp
  exact ⟨a, fun h hh => ha h (hH' hh)⟩
theorem admissible_of_small_primes {S : Finset ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ S.card → ∃ a : ZMod p, ∀ h ∈ S, (h : ZMod p) ≠ a) :
    Admissible S := by
  intro p hp
  by_cases hpk : p ≤ S.card
  · exact hsmall p hp hpk
  · push Not at hpk
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    have hcard : (S.image (fun h : ℕ => (h : ZMod p))).card < Fintype.card (ZMod p) := by
      calc (S.image (fun h : ℕ => (h : ZMod p))).card ≤ S.card := Finset.card_image_le
        _ < p := hpk
        _ = Fintype.card (ZMod p) := (ZMod.card p).symm
    obtain ⟨a, ha⟩ : ∃ a : ZMod p, a ∉ S.image (fun h : ℕ => (h : ZMod p)) := by
      by_contra hc
      push Not at hc
      have : S.image (fun h : ℕ => (h : ZMod p)) = Finset.univ :=
        Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    exact ⟨a, fun h hh hcontra => ha (hcontra ▸ Finset.mem_image_of_mem _ hh)⟩
def firstIdxAboveK (k : ℕ) : ℕ := Nat.count Nat.Prime (k + 1)
noncomputable def stdSeq (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ))
theorem stdSeq_prime (k : ℕ) (i : Fin k) : (stdSeq k i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
theorem stdSeq_injective (k : ℕ) : Function.Injective (stdSeq k) := by
  intro i j hij
  unfold stdSeq at hij
  have := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective hij
  exact Fin.ext (by omega)
theorem firstIdxAboveK_gt (k : ℕ) : k < Nat.nth Nat.Prime (firstIdxAboveK k) := by
  unfold firstIdxAboveK
  by_contra hle
  push Not at hle
  have hmem : Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1))) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1 ≤ k + 1 := by omega
  have hcount_le : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      ≤ Nat.count Nat.Prime (k + 1) := Nat.count_monotone Nat.Prime hle'
  have heq : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      = Nat.count Nat.Prime (k+1) + 1 := by
    rw [Nat.count_succ, if_pos hmem]
    congr 1
    exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime _
  omega
theorem stdSeq_gt_k (k : ℕ) (i : Fin k) : k < stdSeq k i := by
  unfold stdSeq
  have hbase := firstIdxAboveK_gt k
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [hi0, Nat.add_zero]; exact hbase
  · have : Nat.nth Nat.Prime (firstIdxAboveK k)
        < Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ)) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime) (by omega)
    omega
theorem std_admissible (k : ℕ) : Admissible ((Finset.univ : Finset (Fin k)).image (stdSeq k)) := by
  apply admissible_of_small_primes
  intro p hp hpS
  have hpk : p ≤ k :=
    hpS.trans (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
  refine ⟨0, fun h hh hcontra => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  have hhp := stdSeq_prime k i
  have hhk := stdSeq_gt_k k i
  have hdvd : p ∣ stdSeq k i := (ZMod.natCast_eq_zero_iff _ p).mp hcontra
  have := (Nat.prime_dvd_prime_iff_eq hp hhp).mp hdvd
  omega
private lemma count_le_count_cube (k : ℕ) (hk : 20 ≤ k) :
    Nat.count Nat.Prime (k + 1) + k ≤ Nat.count Nat.Prime (k ^ 3 + 1) := by
  have hk1 : 1 < k := by omega
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk20R : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : 0 < Real.log k := Real.log_pos hkR
  have hlogcube : Real.log ((k:ℝ)^3) = 3 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL : Real.log k ≤ (k:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (k:ℝ) by linarith); linarith
  have hk3nn : (0:ℝ) ≤ (k:ℝ)^3 := by positivity
  have hk3one : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ (by linarith)
  have hlogcube1 : Real.log ((k:ℝ)^3 + 1) ≤ Real.log 2 + 3 * Real.log k := by
    have h1 : (k:ℝ)^3 + 1 ≤ 2 * (k:ℝ)^3 := by linarith [hk3one]
    calc Real.log ((k:ℝ)^3+1) ≤ Real.log (2 * (k:ℝ)^3) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log ((k:ℝ)^3) := by rw [Real.log_mul (by norm_num) (by positivity)]
      _ = Real.log 2 + 3 * Real.log k := by rw [hlogcube]
  have hcubic : 6*(k:ℝ)^2 + 6*(k:ℝ) + 1 ≤ (k:ℝ)^3 / 2 := by
    nlinarith only [hk20R, mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 20 by linarith)
        (sq_nonneg (k : ℝ)), (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e2 : 6*(k:ℝ)*Real.log k ≤ 6*(k:ℝ)^2 := by nlinarith only [hL, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e4 : Real.log ((k:ℝ)^3+1) ≤ 1 + 3*(k:ℝ) := by linarith only [hlogcube1, hL, hlog2le]
  have hk3log2 : (k:ℝ)^3/2 ≤ (k:ℝ)^3 * Real.log 2 := by nlinarith only [hlog2, hk3nn]
  have hkey : (2*(k:ℝ)+1)*(3*Real.log k) ≤ (k:ℝ)^3 * Real.log 2 - Real.log ((k:ℝ)^3+1) := by
    linarith only [hk3log2, e2, hcubic, hlogcube1, hL, hlog2le]
  have hpi := Chebyshev.pi_ge (k ^ 3)
  rw [show ((k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 3 by norm_cast] at hpi
  rw [hlogcube] at hpi
  have h3logk : 0 < 3 * Real.log k := by linarith
  have hpi2 : 2*(k:ℝ)+1 ≤ (Nat.primeCounting (k^3):ℝ) := by
    refine le_trans ?_ hpi
    rw [le_div_iff₀ h3logk]; exact hkey
  have hpc : Nat.primeCounting (k ^ 3) = Nat.count Nat.Prime (k ^ 3 + 1) := rfl
  have hnat : 2 * k + 1 ≤ Nat.primeCounting (k^3) := by
    have : (2*k+1 : ℝ) ≤ (Nat.primeCounting (k^3):ℝ) := by linarith [hpi2]
    exact_mod_cast this
  have hcnt : Nat.count Nat.Prime (k + 1) ≤ k + 1 := Nat.count_le Nat.Prime
  rw [← hpc]; omega
theorem std_sup_le_cube (k : ℕ) (hk : 20 ≤ k) :
    ((Finset.univ : Finset (Fin k)).image (stdSeq k)).sup id ≤ k ^ 3 := by
  have hcnt := count_le_count_cube k hk
  apply Finset.sup_le
  intro h hh
  simp only [id_eq]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  rw [← Nat.lt_succ_iff]
  refine (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp ?_
  change firstIdxAboveK k + (i : ℕ) < Nat.count Nat.Prime (k ^ 3 + 1)
  unfold firstIdxAboveK
  have := i.isLt
  omega
class TupleChoice where
  tup : (k : ℕ) → Fin k → ℕ
  inj : ∀ k, Function.Injective (tup k)
  admissible : ∀ k, Admissible ((Finset.univ : Finset (Fin k)).image (tup k))
  sup_cube : ∀ k, 20 ≤ k → ((Finset.univ : Finset (Fin k)).image (tup k)).sup id ≤ k ^ 3
noncomputable instance (priority := low) stdTuple : TupleChoice :=
  ⟨stdSeq, stdSeq_injective, std_admissible, std_sup_le_cube⟩
section Tuple
variable [TupleChoice]
noncomputable def hSeq (k : ℕ) (i : Fin k) : ℕ := TupleChoice.tup k i
noncomputable def H (k : ℕ) : Finset ℕ := (Finset.univ : Finset (Fin k)).image (hSeq k)
theorem H_sup_le_cube (k : ℕ) (hk : 20 ≤ k) : (H k).sup id ≤ k ^ 3 := TupleChoice.sup_cube k hk
noncomputable def D₀ (k : ℕ) : ℕ := max (k ^ 3) ((H k).sup id)
noncomputable def W (k : ℕ) : ℕ := primorial (D₀ k)
omit [TupleChoice] in
lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq))
    (fun p hp => (hs p hp).squarefree)
theorem W_squarefree (k : ℕ) : Squarefree (W k) := by
  unfold W primorial
  exact prod_primes_squarefree (fun _p hp => (Finset.mem_filter.mp hp).2)
end Tuple
end Salt.Maynard
end

-- Salt.Maynard.Compat
section
namespace Salt.Maynard
variable [TupleChoice]
theorem D₀_lt_of_prime_dvd_coprime {k m : ℕ} (hm : Nat.Coprime m (W k))
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : D₀ k < p := by
  by_contra hle
  push Not at hle
  have hpW : p ∣ W k := by
    unfold W
    exact hp.dvd_primorial_iff.mpr hle
  have hp1 : p ∣ 1 := hm ▸ Nat.dvd_gcd hpm hpW
  exact Nat.Prime.one_lt hp |>.ne' (Nat.dvd_one.mp hp1)
end Salt.Maynard
end

-- Salt.Maynard.KSieve
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
def kSieveIndex (k R W : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range R)).filter
    (fun r => (∀ i, Squarefree (r i)) ∧
              (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
              (∀ i, Nat.Coprime (r i) W) ∧
              (∏ i, r i < R))
omit [TupleChoice] in
theorem Squarefree.pos {n : ℕ} (hn : Squarefree n) : 0 < n :=
  Nat.pos_of_ne_zero hn.ne_zero
omit [TupleChoice] in
theorem mem_kSieveIndex_iff {k R W : ℕ} (r : Fin k → ℕ) :
    r ∈ kSieveIndex k R W ↔
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R) := by
  unfold kSieveIndex
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hpred⟩
    exact hpred
  · intro hpred
    refine ⟨?_, hpred⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hprod : r i ≤ ∏ j, r j :=
      Finset.single_le_prod' (fun j _ => Squarefree.pos (hpred.1 j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt hprod hpred.2.2.2
omit [TupleChoice] in
theorem kSieveIndex_coord_lt {k R W : ℕ} {r} (hr : r ∈ kSieveIndex k R W)
    (i : Fin k) : r i < R := by
  rw [mem_kSieveIndex_iff] at hr
  have hprod : r i ≤ ∏ j, r j :=
    Finset.single_le_prod' (fun j _ => Squarefree.pos (hr.1 j)) (Finset.mem_univ i)
  exact lt_of_le_of_lt hprod hr.2.2.2
omit [TupleChoice] in
theorem kSieveIndex_coord_pos {k R W : ℕ} {r} (hr : r ∈ kSieveIndex k R W)
    (i : Fin k) : 0 < r i := by
  rw [mem_kSieveIndex_iff] at hr
  exact Squarefree.pos (hr.1 i)
end Salt.Maynard
end

-- Salt.Brun.SelbergPort
section
open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.omega
namespace Salt.SelbergPort
variable (s : SelbergSieve)
theorem sum_over_dvd_ite {α} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 := by
  rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
end Salt.SelbergPort
end

-- Salt.Maynard.Diagonal
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
theorem sum_move3 {α β γ δ : Type*} [AddCommMonoid δ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (F : α → β → γ → δ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c)
      = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, F a b c := by
  rw [← Finset.sum_product']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  exact Finset.sum_product' A B (fun a b => F a b c)
omit [TupleChoice] in
theorem sum_ksieve_guarded_eq {k R W : ℕ} {r : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R W) (F : (Fin k → ℕ) → ℝ) :
    (∑ d ∈ kSieveIndex k R W, if ∀ i, d i ∣ r i then F d else 0)
      = ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors), F d := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  obtain ⟨hrsq, hrcop, hrcopW, hrprod⟩ := (mem_kSieveIndex_iff r).mp hr
  ext d
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hdvd⟩ i
    exact ⟨hdvd i, (kSieveIndex_coord_pos hr i).ne'⟩
  · intro h
    refine ⟨?_, fun i => (h i).1⟩
    rw [mem_kSieveIndex_iff]
    refine ⟨fun i => (hrsq i).squarefree_of_dvd (h i).1, ?_, ?_, ?_⟩
    · intro i j hij
      exact ((hrcop i j hij).coprime_dvd_left (h i).1).coprime_dvd_right (h j).1
    · intro i
      exact (hrcopW i).coprime_dvd_left (h i).1
    · have hdvd : (∏ i, d i) ∣ ∏ i, r i :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => (h i).1)
      have hpos : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => kSieveIndex_coord_pos hr i)
      exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hrprod
noncomputable def wSum (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ r ∈ kSieveIndex k R W,
    (if ∀ i, u i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
noncomputable def lam (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)) * wSum k R W y d
end Salt.Maynard
end

-- Salt.Maynard.CrossCollision
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
def IsCollisionPair {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ ¬ Nat.Coprime (d i) (e j)
instance {k : ℕ} (d e : Fin k → ℕ) : Decidable (IsCollisionPair d e) := by
  unfold IsCollisionPair; infer_instance
end Salt.Maynard
end

-- Salt.Maynard.CollisionQuant
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem mem_kSieveIndex_of_dvd {k R W : ℕ} {r d : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R W) (h : ∀ i, d i ∣ r i) : d ∈ kSieveIndex k R W := by
  obtain ⟨hrsq, hrcop, hrcopW, hrprod⟩ := (mem_kSieveIndex_iff r).mp hr
  rw [mem_kSieveIndex_iff]
  refine ⟨fun i => (hrsq i).squarefree_of_dvd (h i), ?_,
    fun i => (hrcopW i).coprime_dvd_left (h i), ?_⟩
  · intro i j hij
    exact ((hrcop i j hij).coprime_dvd_left (h i)).coprime_dvd_right (h j)
  · have hdvd : (∏ i, d i) ∣ ∏ i, r i :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => h i)
    have hpos : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => kSieveIndex_coord_pos hr i)
    exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hrprod
theorem D₀_lt_of_prime_dvd_coord {k R : ℕ} {r : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R (W k)) {p : ℕ} (hp : p.Prime) {i : Fin k}
    (hpi : p ∣ r i) : D₀ k < p :=
  D₀_lt_of_prime_dvd_coprime (((mem_kSieveIndex_iff r).mp hr).2.2.1 i) hp hpi
omit [TupleChoice] in
theorem prime_dvd_coord_unique {k R W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) {p : ℕ} (hp : p.Prime) {i i' : Fin k}
    (h1 : p ∣ d i) (h2 : p ∣ d i') : i = i' := by
  by_contra hne
  have hcop : Nat.Coprime (d i) (d i') := ((mem_kSieveIndex_iff d).mp hd).2.1 i i' hne
  have hone : p ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp hone)
omit [TupleChoice] in
theorem abs_moebius_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  have h : |μ n| ≤ 1 := by
    rw [ArithmeticFunction.abs_moebius]
    split_ifs <;> norm_num
  exact_mod_cast h
omit [TupleChoice] in
theorem sum_divisors_moebius_eq (n : ℕ) :
    (∑ t ∈ n.divisors, ((μ t : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ t ∈ n.divisors, μ t) = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.one_apply (R := ℤ) (x := n),
      ← ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.coe_mul_zeta_apply]
  calc (∑ t ∈ n.divisors, ((μ t : ℤ) : ℝ))
      = ((∑ t ∈ n.divisors, μ t : ℤ) : ℝ) := by push_cast; ring
    _ = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
    _ = if n = 1 then 1 else 0 := by split_ifs <;> simp
omit [TupleChoice] in
theorem sum_divisors_eq_sum_range {n M : ℕ} (hn : n ≠ 0) (hnM : n ≤ M)
    (f : ℕ → ℝ) :
    ∑ t ∈ n.divisors, f t
      = ∑ t ∈ Finset.range (M + 1), if t ∣ n then f t else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext t
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨htn, -⟩
    exact ⟨Nat.lt_succ_of_le (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htn) hnM), htn⟩
  · rintro ⟨-, htn⟩
    exact ⟨htn, hn⟩
def cRad {k : ℕ} (d e : Fin k → ℕ) : ℕ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, Nat.gcd (d ij.1) (e ij.2)
omit [TupleChoice] in
theorem cRad_pos {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    0 < cRad d e :=
  Finset.prod_pos fun ij _ =>
    Nat.gcd_pos_of_pos_left _ (kSieveIndex_coord_pos hd ij.1)
omit [TupleChoice] in
theorem cRad_eq_one_iff {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    cRad d e = 1 ↔ ¬ IsCollisionPair d e := by
  have hone : ∀ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
      1 ≤ Nat.gcd (d ij.1) (e ij.2) := fun ij _ =>
    Nat.gcd_pos_of_pos_left _ (kSieveIndex_coord_pos hd ij.1)
  rw [cRad, Finset.prod_eq_one_iff_of_one_le' hone]
  constructor
  · rintro h ⟨i, j, hij, hnc⟩
    exact hnc (h (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩))
  · intro h ij hij
    rw [Finset.mem_offDiag] at hij
    by_contra hnc
    exact h ⟨ij.1, ij.2, hij.2.2, hnc⟩
omit [TupleChoice] in
theorem prime_dvd_cRad_iff {k : ℕ} {d e : Fin k → ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ cRad d e
      ↔ ∃ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, p ∣ d ij.1 ∧ p ∣ e ij.2 := by
  rw [cRad, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨ij, hij, hdvd⟩
    exact ⟨ij, hij, Nat.dvd_gcd_iff.mp hdvd⟩
  · rintro ⟨ij, hij, h1, h2⟩
    exact ⟨ij, hij, Nat.dvd_gcd h1 h2⟩
omit [TupleChoice] in
theorem collision_indicator {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (he : e ∈ kSieveIndex k R W) {p : ℕ}
    (hp : p.Prime) :
    (if p ∣ cRad d e then (1 : ℝ) else 0)
      = ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          if p ∣ d ij.1 ∧ p ∣ e ij.2 then 1 else 0 := by
  by_cases hcol : p ∣ cRad d e
  · rw [if_pos hcol]
    obtain ⟨ij₀, hij₀, hdvd₀⟩ := (prime_dvd_cRad_iff hp).mp hcol
    rw [Finset.sum_eq_single_of_mem ij₀ hij₀ ?uniq, if_pos hdvd₀]
    case uniq =>
      intro ij _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext (prime_dvd_coord_unique hd hp h1 hdvd₀.1)
        (prime_dvd_coord_unique he hp h2 hdvd₀.2))
  · rw [if_neg hcol]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hcol ((prime_dvd_cRad_iff hp).mpr ⟨ij, hij, h1, h2⟩)
private theorem inv_sq_tele_collision (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc (a + 1) b, (((n : ℝ) - 1)⁻¹) ^ 2)
        ≤ ((a : ℝ) - 1)⁻¹ - ((b : ℝ) - 1)⁻¹ := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
      have hstep : (((b + 1 : ℕ) : ℝ) - 1)⁻¹ ^ 2
          ≤ ((b : ℝ) - 1)⁻¹ - (((b + 1 : ℕ) : ℝ) - 1)⁻¹ := by
        push_cast
        have h1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (b : ℝ) := by linarith
        rw [show ((b : ℝ) + 1 - 1) = (b : ℝ) by ring, ← sub_nonneg]
        have hexp : ((b : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ - ((b : ℝ)⁻¹) ^ 2
            = (((b : ℝ)) ^ 2 * ((b : ℝ) - 1))⁻¹ := by
          field_simp
          ring
        rw [hexp]
        have hposm : (0 : ℝ) < ((b : ℝ)) ^ 2 * ((b : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr hposm.le
      linarith [ih]
private theorem prod_one_add_le_collision {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) (hs : ∑ x ∈ s, a x ≤ 1 / 2) :
    ∏ x ∈ s, (1 + a x) ≤ 1 + 2 * ∑ x ∈ s, a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have has : ∀ z ∈ s, 0 ≤ a z := fun z hz =>
        ha z (Finset.mem_insert_of_mem hz)
      have hsum_nonneg : 0 ≤ ∑ z ∈ s, a z := Finset.sum_nonneg has
      have hss : ∑ z ∈ s, a z ≤ 1 / 2 := by
        rw [Finset.sum_insert hx] at hs
        linarith
      have hih := ih has hss
      have hprod_nonneg : (0 : ℝ) ≤ ∏ z ∈ s, (1 + a z) :=
        Finset.prod_nonneg fun z hz => by linarith [has z hz]
      nlinarith [hih, hax, hss, hsum_nonneg]
theorem euler_tail (k M : ℕ) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    ∑ t ∈ ((Finset.range M).filter
        (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
      (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
        * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
  classical
  have hD12 : 12 ≤ D₀ k := le_trans (by nlinarith) hD
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  set L : ℝ := 3 * (k : ℝ) ^ 2 with hL
  have hLpos : 0 < L := by positivity
  set a : ℕ → ℝ := fun p => L * (((p : ℝ) - 1)⁻¹) ^ 2 with haDef
  have ha_nonneg : ∀ p, 0 ≤ a p := fun p => by positivity
  set SF := ((Finset.range M).filter
      (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1 with hSF
  set PP := (Finset.range M).filter (fun p => p.Prime ∧ D₀ k < p) with hPP
  have hterm : ∀ t ∈ SF,
      (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
        = ∏ p ∈ t.primeFactors, a p := by
    intro t _
    rw [haDef, Finset.prod_mul_distrib, Finset.prod_const, hL]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_erase, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2.2.1
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2.2.1]
  have hsub : SF.image Nat.primeFactors ⊆ PP.powerset.erase ∅ := by
    refine Finset.forall_mem_image.2 fun t ht => ?_
    rw [hSF, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨hne1, htM, hsq, hbig⟩ := ht
    rw [Finset.mem_erase, Finset.mem_powerset]
    constructor
    ·
      have ht2 : 1 < t := by
        rcases Nat.lt_or_ge t 2 with h | h
        · interval_cases t
          · exact absurd hsq not_squarefree_zero
          · exact absurd rfl hne1
        · omega
      have : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ht2
      exact Finset.nonempty_iff_ne_empty.mp this
    · intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range]
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
      have ht0 : 0 < t := Nat.pos_of_ne_zero hsq.ne_zero
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd ht0 hpd) htM, hpp, hbig p hp⟩
  have hprodadd : ∏ p ∈ PP, (1 + a p)
      = ∑ S ∈ PP.powerset, ∏ p ∈ S, a p := by
    have h := Finset.prod_add (fun p => a p) (fun _ => (1 : ℝ)) PP
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl fun p _ => by ring
  have hsplit : ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p
      = (∏ p ∈ PP, (1 + a p)) - 1 := by
    have h := Finset.sum_erase_add PP.powerset (fun S => ∏ p ∈ S, a p)
      (Finset.empty_mem_powerset PP)
    rw [Finset.prod_empty] at h
    rw [hprodadd]
    linarith
  have htailsum : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ 2 / (D₀ k : ℝ) := by
    have hPPsub : PP ⊆ Finset.Icc (D₀ k + 1) M := by
      intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    have hmono : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) M, (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hPPsub fun n _ _ => by positivity
    rcases Nat.lt_or_ge M (D₀ k) with hM | hM
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hmono
      exact le_trans hmono (by positivity)
    · have htele := inv_sq_tele_collision (D₀ k) (by omega) M hM
      have hlast : (0 : ℝ) < (M : ℝ) - 1 ∨ ((M : ℝ) - 1)⁻¹ = ((M : ℝ) - 1)⁻¹ :=
        Or.inr rfl
      have hMinv : 0 ≤ ((M : ℝ) - 1)⁻¹ := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
          have : 12 ≤ M := by omega
          exact_mod_cast (by omega : 2 ≤ M)
        rw [inv_nonneg]
        linarith
      have hfrac : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
        have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by
          have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
          linarith
        rw [inv_eq_one_div, div_le_div_iff₀ h1 hDpos]
        have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
        linarith
      linarith
  have hasum : ∑ p ∈ PP, a p ≤ 1 / 2 := by
    have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
      simp only [haDef, Finset.mul_sum]
    rw [h1]
    have h2 : L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ L * (2 / (D₀ k : ℝ)) :=
      mul_le_mul_of_nonneg_left htailsum hLpos.le
    have h3 : L * (2 / (D₀ k : ℝ)) ≤ 1 / 2 := by
      have hcast : (12 : ℝ) * (k : ℝ) ^ 2 ≤ (D₀ k : ℝ) := by exact_mod_cast hD
      have heq : L * (2 / (D₀ k : ℝ)) = 6 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
        rw [hL]; ring
      rw [heq, div_le_div_iff₀ hDpos (by norm_num : (0:ℝ) < 2)]
      nlinarith
    linarith
  calc ∑ t ∈ SF, (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_congr rfl hterm
    _ = ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p := by
        have himg : ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p
            = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_image hinj
        rw [himg]
    _ ≤ ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
          Finset.prod_nonneg fun p _ => ha_nonneg p
    _ = (∏ p ∈ PP, (1 + a p)) - 1 := hsplit
    _ ≤ (1 + 2 * ∑ p ∈ PP, a p) - 1 := by
        have := prod_one_add_le_collision PP a (fun p _ => ha_nonneg p) hasum
        linarith
    _ = 2 * ∑ p ∈ PP, a p := by ring
    _ ≤ 2 * (L * (2 / (D₀ k : ℝ))) := by
        have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
          simp only [haDef, Finset.mul_sum]
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left htailsum hLpos.le
        linarith
    _ = 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
        rw [hL]
        field_simp
        ring
omit [TupleChoice] in
theorem lcm_split {a b : ℕ} (ha : Squarefree a) :
    Nat.lcm b a = b * (a / Nat.gcd a b) ∧ Nat.Coprime b (a / Nat.gcd a b) := by
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  constructor
  · rw [Nat.lcm, Nat.gcd_comm b a, Nat.mul_div_assoc b hga]
  ·
    have hsq_split : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by
      rwa [Nat.mul_div_cancel' hga]
    have hcop_g : Nat.Coprime (Nat.gcd a b) (a / Nat.gcd a b) :=
      Nat.coprime_of_squarefree_mul hsq_split
    have h1 : Nat.gcd (a / Nat.gcd a b) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hga))
        (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (a / Nat.gcd a b) b ∣
        Nat.gcd (Nat.gcd a b) (a / Nat.gcd a b) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_left _ _)
    rw [hcop_g] at h2
    exact Nat.Coprime.symm (Nat.dvd_one.mp h2)
omit [TupleChoice] in
theorem prime_dvd_cofactor_iff {a b : ℕ} (ha : Squarefree a) {p : ℕ}
    (hp : p.Prime) :
    p ∣ a / Nat.gcd a b ↔ p ∣ a ∧ ¬ p ∣ b := by
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have heq : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hga
  constructor
  · intro hpc
    have hpa : p ∣ a := hpc.trans (Nat.div_dvd_of_dvd hga)
    refine ⟨hpa, fun hpb => ?_⟩
    have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    have hsq : p * p ∣ a := heq ▸ mul_dvd_mul hpg hpc
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (ha p hsq))
  · rintro ⟨hpa, hpb⟩
    have hpg : ¬ p ∣ Nat.gcd a b := fun h => hpb (h.trans (Nat.gcd_dvd_right a b))
    have hpm : p ∣ Nat.gcd a b * (a / Nat.gcd a b) := by rw [heq]; exact hpa
    rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
    · exact absurd h hpg
    · exact h
def assignments (k s : ℕ) :
    Finset ((p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k) :=
  s.primeFactors.pi (fun _ => (Finset.univ : Finset (Fin k)).offDiag)
def slotProd {k : ℕ} (s : ℕ)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (i : Fin k) : ℕ :=
  ∏ q ∈ s.primeFactors.attach.filter (fun q => sel (α q.1 q.2) = i), (q : ℕ)
omit [TupleChoice] in
theorem slotProd_dvd {k s : ℕ} (hs : Squarefree s)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (i : Fin k) : slotProd s α sel i ∣ s := by
  have h1 : slotProd s α sel i ∣ ∏ q ∈ s.primeFactors.attach, (q : ℕ) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [Finset.prod_attach s.primeFactors (fun p => p),
    Nat.prod_primeFactors_of_squarefree hs] at h1
omit [TupleChoice] in
theorem prime_dvd_slotProd_iff {k s : ℕ}
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) {p : ℕ} (hp : p.Prime) (i : Fin k) :
    p ∣ slotProd s α sel i ↔ ∃ h : p ∈ s.primeFactors, sel (α p h) = i := by
  constructor
  · intro hdvd
    rw [slotProd] at hdvd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter] at hq
    have hqprime : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
    have hpe : p = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    subst hpe
    exact ⟨q.2, hq.2⟩
  · rintro ⟨h, hsel⟩
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, h⟩, hsel⟩)
def collisionModuli (k R : ℕ) : Finset ℕ := Finset.range (R ^ k + 1)
omit [TupleChoice] in
theorem squarefree_dvd_iff_primes {t n : ℕ} (ht : Squarefree t) :
    t ∣ n ↔ ∀ p ∈ t.primeFactors, p ∣ n := by
  constructor
  · intro h p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans h
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree ht]
    exact Finset.prod_primes_dvd n
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
omit [TupleChoice] in
theorem cRad_le {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    cRad d e ≤ R ^ k := by
  have h1 : cRad d e ≤ ∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, d ij.1 := by
    apply Finset.prod_le_prod'
    intro ij _
    exact Nat.gcd_le_left _ (kSieveIndex_coord_pos hd ij.1)
  have h2 : (∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, d ij.1)
      ≤ ∏ ij ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
          d ij.1 := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro ij _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro ij _ _
      exact kSieveIndex_coord_pos hd ij.1
  have h3 : (∏ ij ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
        d ij.1) = (∏ i, d i) ^ k := by
    rw [Finset.prod_product]
    calc ∏ i, ∏ _j : Fin k, d i
        = ∏ i, (d i) ^ k := by
          apply Finset.prod_congr rfl
          intro i _
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∏ i, d i) ^ k := Finset.prod_pow _ _ _
  have h4 : (∏ i, d i) ^ k ≤ R ^ k := by
    apply Nat.pow_le_pow_left
    exact le_of_lt ((mem_kSieveIndex_iff d).mp hd).2.2.2
  omega
omit [TupleChoice] in
theorem slotProd_dvd_iff {k t : ℕ} (ht : Squarefree t)
    (α : (p : ℕ) → p ∈ t.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (d : Fin k → ℕ) :
    (∀ i, slotProd t α sel i ∣ d i)
      ↔ ∀ q : {x // x ∈ t.primeFactors}, (q : ℕ) ∣ d (sel (α q.1 q.2)) := by
  constructor
  · intro h q
    have hmem : q ∈ t.primeFactors.attach.filter
        (fun q' => sel (α q'.1 q'.2) = sel (α q.1 q.2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ q, rfl⟩
    have hdvd : (q : ℕ) ∣ slotProd t α sel (sel (α q.1 q.2)) := by
      rw [slotProd]
      exact Finset.dvd_prod_of_mem
        (fun q' : {x // x ∈ t.primeFactors} => (q' : ℕ)) hmem
    exact hdvd.trans (h (sel (α q.1 q.2)))
  · intro h i
    have hsq : Squarefree (slotProd t α sel i) :=
      ht.squarefree_of_dvd (slotProd_dvd ht α sel i)
    rw [squarefree_dvd_iff_primes hsq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨hmem, hsel⟩ := (prime_dvd_slotProd_iff α sel hpp i).mp
      (Nat.dvd_of_mem_primeFactors hp)
    have hq := h ⟨p, hmem⟩
    rwa [hsel] at hq
end Salt.Maynard
end

-- Salt.Maynard.LamBoundSharp
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem prod_totient_coprime {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Nat.totient (∏ i ∈ s, d i) = ∏ i ∈ s, Nat.totient (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hca : Nat.Coprime (d a) (∏ i ∈ s, d i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact has hi)
    rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul hca,
      ih (fun i hi j hj hij =>
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
omit [TupleChoice] in
theorem squarefree_prod_coprime {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hsf : ∀ i ∈ s, Squarefree (d i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Squarefree (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact squarefree_one
  | @insert a s has ih =>
    have hca : Nat.Coprime (d a) (∏ i ∈ s, d i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact has hi)
    rw [Finset.prod_insert has, Nat.squarefree_mul hca]
    exact ⟨hsf a (Finset.mem_insert_self a s),
      ih (fun i hi => hsf i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)⟩
end Salt.Maynard
end

-- Salt.Maynard.GFunction
section
open Finset
namespace Salt.Maynard
def gMult (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, (p - 2)
lemma gMult_cast {r : ℕ} (hodd : ∀ p ∈ r.primeFactors, 3 ≤ p) :
    (gMult r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 2) := by
  rw [gMult, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 : 2 ≤ p := le_trans (by norm_num) (hodd p hp)
  push_cast [Nat.cast_sub h2]
  ring
theorem gMult_le_totient {r : ℕ} (hr : Squarefree r)
    (hodd : ∀ p ∈ r.primeFactors, 3 ≤ p) :
    (gMult r : ℝ) ≤ (Nat.totient r : ℝ) := by
  rw [gMult_cast hodd, totient_squarefree_cast hr]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  ·
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    linarith
  ·
    linarith
end Salt.Maynard
end

-- Salt.Maynard.DiagonalS2
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem sum_gMult_eq_totient {n : ℕ} (hn : Squarefree n) :
    ∑ u ∈ n.divisors, gMult u = Nat.totient n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hbridge :
      (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.primeFactors]
  calc ∑ u ∈ n.divisors, gMult u
      = ∑ u ∈ {d ∈ n.divisors | Squarefree d}, gMult u := by
        rw [Nat.divisors_filter_squarefree_of_squarefree hn]
    _ = ∑ i ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset.powerset,
          gMult i.val.prod := Nat.sum_divisors_filter_squarefree hn0
    _ = ∑ i ∈ n.primeFactors.powerset, ∏ p ∈ i, (p - 2) := by
        rw [hbridge]
        apply Finset.sum_congr rfl
        intro i hi
        have hip : ∀ p ∈ i, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hi hp)
        have hprod : (∏ p ∈ i, p) = i.val.prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
        rw [← hprod, gMult, Nat.primeFactors_prod hip]
    _ = ∏ p ∈ n.primeFactors, ((p - 2) + 1) := by
        rw [Finset.prod_add (fun p => p - 2) (fun _ => 1) n.primeFactors]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.prod_const_one, mul_one]
    _ = ∏ p ∈ n.primeFactors, (p - 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
    _ = Nat.totient n := (totient_squarefree hn).symm
private theorem primeFactors_lcm {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq]
  constructor
  · rintro ⟨hp, hpl, _⟩
    rcases (hp.prime.dvd_lcm).mp hpl with h | h
    · exact Or.inl ⟨hp, h, hd⟩
    · exact Or.inr ⟨hp, h, he⟩
  · rintro (⟨hp, hpd, _⟩ | ⟨hp, hpe, _⟩)
    · exact ⟨hp, (hp.prime.dvd_lcm).mpr (Or.inl hpd), Nat.lcm_ne_zero hd he⟩
    · exact ⟨hp, (hp.prime.dvd_lcm).mpr (Or.inr hpe), Nat.lcm_ne_zero hd he⟩
omit [TupleChoice] in
theorem totient_gcd_mul_totient_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (Nat.totient (Nat.gcd d e) : ℝ) * (Nat.totient (Nat.lcm d e) : ℝ)
      = (Nat.totient d : ℝ) * (Nat.totient e : ℝ) := by
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  have hgcd_sf : Squarefree (Nat.gcd d e) := hd.squarefree_of_dvd (Nat.gcd_dvd_left d e)
  have hlcm_sf : Squarefree (Nat.lcm d e) := by
    apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hd0 he0)
    intro p
    rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply]
    exact sup_le (hd.natFactorization_le_one p) (he.natFactorization_le_one p)
  rw [totient_squarefree_cast hd, totient_squarefree_cast he,
    totient_squarefree_cast hgcd_sf, totient_squarefree_cast hlcm_sf,
    Nat.primeFactors_gcd hd0 he0, primeFactors_lcm hd0 he0, mul_comm]
  exact Finset.prod_union_inter
end Salt.Maynard
end

-- Salt.Maynard.S2DiagLam
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def nOverPhi : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (Nat.totient n), by simp⟩
omit [TupleChoice] in
@[simp] lemma nOverPhi_apply (n : ℕ) : nOverPhi n = (n : ℝ) / (Nat.totient n) := rfl
omit [TupleChoice] in
lemma nOverPhi_isMult : nOverPhi.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n h
  simp only [nOverPhi_apply]
  rw [Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]
omit [TupleChoice] in
theorem sigmaMuCore {s : ℕ} (hs : Squarefree s) :
    (∑ d ∈ s.divisors, ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d)))
      = ((μ s : ℤ) : ℝ) / (Nat.totient s) := by
  have key : (∑ d ∈ s.divisors, ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d)))
      = ∏ p ∈ s.primeFactors, (1 - nOverPhi p) := by
    rw [ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      nOverPhi nOverPhi_isMult hs]
    apply Finset.sum_congr rfl; intro d _
    rw [nOverPhi_apply]
  rw [key]
  have hmu : ((μ s : ℤ) : ℝ) = ∏ p ∈ s.primeFactors, (-1 : ℝ) := by
    rw [← ArithmeticFunction.intCoe_apply,
      ← (ArithmeticFunction.isMultiplicative_moebius.intCast (R := ℝ)).prod_primeFactors hs]
    apply Finset.prod_congr rfl; intro p hp
    rw [ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num
  rw [div_eq_mul_inv, hmu, totient_squarefree_cast hs, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hφp : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hpp]; push_cast [Nat.cast_sub hpp.one_le]; ring
  rw [nOverPhi_apply, hφp]
  field_simp
  ring
omit [TupleChoice] in
theorem sigmaMu {r : ℕ} (hr : Squarefree r) {u : ℕ} (hur : u ∣ r) :
    (∑ d ∈ r.divisors, (if u ∣ d then ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d)) else 0))
      = ((μ r : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient r)) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hur (Nat.pos_of_ne_zero hr0)).ne'
  have hupos : 0 < u := Nat.pos_of_ne_zero hu0
  set s := r / u with hs_def
  have hus : u * s = r := Nat.mul_div_cancel' hur
  have hs0 : s ≠ 0 := fun h => hr0 (by rw [← hus, h, mul_zero])
  have hsdvd : s ∣ r := ⟨u, by rw [mul_comm]; exact hus.symm⟩
  have hssq : Squarefree s := hr.squarefree_of_dvd hsdvd
  have hcop : Nat.Coprime u s := by
    apply Nat.coprime_of_squarefree_mul; rw [hus]; exact hr
  have hbij : (r.divisors.filter (fun d => u ∣ d)) = s.divisors.image (fun t => u * t) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdr, _⟩, hud⟩
      refine ⟨d / u, ⟨?_, hs0⟩, Nat.mul_div_cancel' hud⟩
      have heq : u * (d / u) = d := Nat.mul_div_cancel' hud
      have hdvd : u * (d / u) ∣ u * s := by rw [heq, hus]; exact hdr
      exact (Nat.mul_dvd_mul_iff_left hupos).mp hdvd
    · rintro ⟨t, ⟨hts, _⟩, rfl⟩
      exact ⟨⟨by rw [← hus]; exact Nat.mul_dvd_mul_left u hts, hr0⟩, dvd_mul_right u t⟩
  have hFut : ∀ t ∈ s.divisors,
      ((μ (u * t) : ℤ) : ℝ) * (((u * t : ℕ) : ℝ) / (Nat.totient (u * t)))
        = (((μ u : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient u)))
          * (((μ t : ℤ) : ℝ) * ((t : ℝ) / (Nat.totient t))) := by
    intro t ht
    have htdvd : t ∣ s := Nat.dvd_of_mem_divisors ht
    have hcut : Nat.Coprime u t := Nat.Coprime.coprime_dvd_right htdvd hcop
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcut,
      Nat.totient_mul hcut]
    push_cast
    rw [mul_div_mul_comm]
    ring
  calc (∑ d ∈ r.divisors,
        (if u ∣ d then ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d)) else 0))
      = ∑ d ∈ r.divisors.filter (fun d => u ∣ d),
          ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d)) := by
        rw [Finset.sum_filter]
    _ = ∑ t ∈ s.divisors, ((μ (u * t) : ℤ) : ℝ) * (((u * t : ℕ) : ℝ) / (Nat.totient (u * t))) := by
        rw [hbij, Finset.sum_image]
        intro t₁ _ t₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hupos heq
    _ = ∑ t ∈ s.divisors, (((μ u : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient u)))
          * (((μ t : ℤ) : ℝ) * ((t : ℝ) / (Nat.totient t))) := Finset.sum_congr rfl hFut
    _ = (((μ u : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient u)))
          * ∑ t ∈ s.divisors, (((μ t : ℤ) : ℝ) * ((t : ℝ) / (Nat.totient t))) := by
        rw [Finset.mul_sum]
    _ = (((μ u : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient u))) * (((μ s : ℤ) : ℝ) / (Nat.totient s)) := by
        rw [sigmaMuCore hssq]
    _ = ((μ r : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient r)) := by
        have hmur : ((μ u : ℤ) : ℝ) * ((μ s : ℤ) : ℝ) = ((μ r : ℤ) : ℝ) := by
          rw [← Int.cast_mul,
            ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, hus]
        have hphir : (Nat.totient u : ℝ) * (Nat.totient s : ℝ) = (Nat.totient r : ℝ) := by
          rw [← Nat.cast_mul, ← Nat.totient_mul hcop, hus]
        rw [show (((μ u : ℤ) : ℝ) * ((u : ℝ) / (Nat.totient u)))
              * (((μ s : ℤ) : ℝ) / (Nat.totient s))
            = (((μ u : ℤ) : ℝ) * ((μ s : ℤ) : ℝ))
              * ((u : ℝ) / ((Nat.totient u : ℝ) * (Nat.totient s : ℝ))) from by ring]
        rw [hmur, hphir]
omit [TupleChoice] in
theorem prod_totient_gcd_expand {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) :
    (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
      = ∑ u ∈ kSieveIndex k R W,
          (if (∀ i, u i ∣ d i ∧ u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0) := by
  have hdsq : ∀ i, Squarefree (d i) := fun i => ((mem_kSieveIndex_iff d).mp hd).1 i
  have hgcd : ∀ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ)
      = ∑ uᵢ ∈ (d i).divisors, if uᵢ ∣ d i ∧ uᵢ ∣ e i then (gMult uᵢ : ℝ) else 0 := by
    intro i
    have hd0 : d i ≠ 0 := (hdsq i).ne_zero
    have hgd : Nat.gcd (d i) (e i) ∣ d i := Nat.gcd_dvd_left _ _
    have hgsf : Squarefree (Nat.gcd (d i) (e i)) := (hdsq i).squarefree_of_dvd hgd
    have hsum : (∑ uᵢ ∈ (Nat.gcd (d i) (e i)).divisors, (gMult uᵢ : ℝ))
        = (Nat.totient (Nat.gcd (d i) (e i)) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast sum_gMult_eq_totient hgsf
    rw [← hsum, Salt.SelbergPort.sum_over_dvd_ite hd0 hgd]
    apply Finset.sum_congr rfl; intro uᵢ _
    simp only [Nat.dvd_gcd_iff]
  calc (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
      = ∏ i, ∑ uᵢ ∈ (d i).divisors, (if uᵢ ∣ d i ∧ uᵢ ∣ e i then (gMult uᵢ : ℝ) else 0) := by
        apply Finset.prod_congr rfl; intro i _; exact hgcd i
    _ = ∑ u ∈ Fintype.piFinset (fun i => (d i).divisors),
          ∏ i, (if u i ∣ d i ∧ u i ∣ e i then (gMult (u i) : ℝ) else 0) :=
        Finset.prod_univ_sum (fun i => (d i).divisors)
          (fun i uᵢ => if uᵢ ∣ d i ∧ uᵢ ∣ e i then (gMult uᵢ : ℝ) else 0)
    _ = ∑ u ∈ Fintype.piFinset (fun i => (d i).divisors),
          (if (∀ i, u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro u hu
        rw [Fintype.mem_piFinset] at hu
        have hud : ∀ i, u i ∣ d i := fun i => Nat.dvd_of_mem_divisors (hu i)
        split_ifs with he'
        · apply Finset.prod_congr rfl; intro i _; rw [if_pos ⟨hud i, he' i⟩]
        · obtain ⟨i, hi⟩ := not_forall.mp he'
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun h => hi h.2))
    _ = ∑ u ∈ kSieveIndex k R W,
          (if (∀ i, u i ∣ d i) then
            (if (∀ i, u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0) else 0) := by
        rw [sum_ksieve_guarded_eq hd
          (fun u => if (∀ i, u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0)]
    _ = ∑ u ∈ kSieveIndex k R W,
          (if (∀ i, u i ∣ d i ∧ u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro u _
        by_cases hP : ∀ i, u i ∣ d i <;> by_cases hQ : ∀ i, u i ∣ e i
        · rw [if_pos hP, if_pos hQ, if_pos (forall_and.mpr ⟨hP, hQ⟩)]
        · rw [if_pos hP, if_neg hQ, if_neg (fun h => hQ (forall_and.mp h).2)]
        · rw [if_neg hP, if_neg (fun h => hP (forall_and.mp h).1)]
        · rw [if_neg hP, if_neg (fun h => hP (forall_and.mp h).1)]
end Salt.Maynard
end

-- Salt.Maynard.S2DiagRestricted
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def lamPhiContractM (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (u : Fin k → ℕ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
    (if (∀ i, u i ∣ d i) then lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ) else 0)
omit [TupleChoice] in
theorem s2_diag_lam_restricted (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
      ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
        lam k R W y d * lam k R W y e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
      = ∑ u ∈ (kSieveIndex k R W).filter (fun u => u m = 1),
          (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R W m y u) ^ 2 := by
  have stepA : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      lam k R W y d * lam k R W y e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
        = (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
          * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
          * ∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ) := by
    intro d hd e he
    have hdsq : ∀ i, Squarefree (d i) := fun i => ((mem_kSieveIndex_iff d).mp hd).1 i
    have hesq : ∀ i, Squarefree (e i) := fun i => ((mem_kSieveIndex_iff e).mp he).1 i
    have hφd : (∏ i, (Nat.totient (d i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      exact_mod_cast (Nat.totient_pos.mpr (kSieveIndex_coord_pos hd i)).ne'
    have hφe : (∏ i, (Nat.totient (e i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      exact_mod_cast (Nat.totient_pos.mpr (kSieveIndex_coord_pos he i)).ne'
    have hφlcm : (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      have : 0 < Nat.totient (Nat.lcm (d i) (e i)) := Nat.totient_pos.mpr
        (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (kSieveIndex_coord_pos hd i).ne'
          (kSieveIndex_coord_pos he i).ne'))
      exact_mod_cast this.ne'
    have hkey : (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
          * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))
        = (∏ i, (Nat.totient (d i) : ℝ)) * (∏ i, (Nat.totient (e i) : ℝ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      exact totient_gcd_mul_totient_lcm (hdsq i) (hesq i)
    rw [div_eq_iff hφlcm]
    rw [show (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
            * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
            * (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
            * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))
          = (lam k R W y d * lam k R W y e)
            / ((∏ i, (Nat.totient (d i) : ℝ)) * (∏ i, (Nat.totient (e i) : ℝ)))
            * ((∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
              * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))) from by ring]
    rw [hkey, div_mul_cancel₀ _ (mul_ne_zero hφd hφe)]
  have hMain : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      lam k R W y d * lam k R W y e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
        = ∑ u ∈ kSieveIndex k R W,
            (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
              * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
              * (if (∀ i, u i ∣ d i ∧ u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0) := by
    intro d hd e he
    rw [stepA d hd e he, prod_totient_gcd_expand hd, Finset.mul_sum]
  have hInner : ∀ u ∈ kSieveIndex k R W,
      (∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
        ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
        (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
          * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
          * (if (∀ i, u i ∣ d i ∧ u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0))
        = (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R W m y u) ^ 2 := by
    intro u _
    have he2 : (∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
          (if (∀ i, u i ∣ e i) then
            (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ)) * ∏ i, (gMult (u i) : ℝ) else 0))
        = (∏ i, (gMult (u i) : ℝ)) * lamPhiContractM k R W m y u := by
      rw [lamPhiContractM, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      rw [mul_ite_zero]; split_ifs with h
      · ring
      · rfl
    have he1 : (∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
          (if (∀ i, u i ∣ d i) then lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ) else 0))
        = lamPhiContractM k R W m y u := rfl
    calc (∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
          (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
            * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
            * (if (∀ i, u i ∣ d i ∧ u i ∣ e i) then ∏ i, (gMult (u i) : ℝ) else 0))
        = (∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
              (if (∀ i, u i ∣ d i) then lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ) else 0))
          * (∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
              (if (∀ i, u i ∣ e i) then
                (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
                  * ∏ i, (gMult (u i) : ℝ)
                else 0)) := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro e _
          by_cases hP : ∀ i, u i ∣ d i <;> by_cases hQ : ∀ i, u i ∣ e i
          · rw [if_pos (forall_and.mpr ⟨hP, hQ⟩), if_pos hP, if_pos hQ]; ring
          · rw [if_neg (fun h => hQ (forall_and.mp h).2), if_pos hP, if_neg hQ]; ring
          · rw [if_neg (fun h => hP (forall_and.mp h).1), if_neg hP, if_pos hQ]; ring
          · rw [if_neg (fun h => hP (forall_and.mp h).1), if_neg hP, if_neg hQ]; ring
      _ = lamPhiContractM k R W m y u
            * ((∏ i, (gMult (u i) : ℝ)) * lamPhiContractM k R W m y u) := by
          rw [he1, he2]
      _ = (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R W m y u) ^ 2 := by ring
  have hzero : ∀ u ∈ kSieveIndex k R W, ¬ (u m = 1) →
      (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R W m y u) ^ 2 = 0 := by
    intro u _ hum
    have hV : lamPhiContractM k R W m y u = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [if_neg]
      intro hall
      exact hum (Nat.dvd_one.mp (hd.2 ▸ hall m))
    rw [hV]; ring
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he =>
    hMain d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1))]
  rw [sum_move3]
  rw [Finset.sum_congr rfl (fun u hu => hInner u hu)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro u hu
  split_ifs with h
  · rfl
  · exact hzero u hu h
end Salt.Maynard
end

-- Salt.Maynard.Lemma53
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def yM (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) : ℝ :=
  (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)) * lamPhiContractM k R W m y r
omit [TupleChoice] in
theorem sigmaMuKpin {k : ℕ} (m : Fin k) {a r : Fin k → ℕ}
    (ha : ∀ i, Squarefree (a i)) (hra : ∀ i, r i ∣ a i) (hrm : r m = 1) :
    (∑ d ∈ Fintype.piFinset (fun i => (a i).divisors),
        if ((∀ i, r i ∣ d i) ∧ d m = 1) then
          ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
      = ∏ i ∈ Finset.univ.erase m,
          (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))) := by
  have hpi : ∀ d : Fin k → ℕ,
      (∏ i, (if (r i ∣ d i ∧ (i = m → d i = 1)) then
          ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0))
        = if ((∀ i, r i ∣ d i) ∧ d m = 1) then
            ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0 := by
    intro d
    split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      rw [if_pos ⟨h.1 i, fun hi => hi ▸ h.2⟩]
    · rw [not_and] at h
      by_cases hall : ∀ i, r i ∣ d i
      · have hm : d m ≠ 1 := h hall
        exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg (fun hc => hm (hc.2 rfl)))
      · obtain ⟨i, hi⟩ := not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun hc => hi hc.1))
  calc (∑ d ∈ Fintype.piFinset (fun i => (a i).divisors),
        if ((∀ i, r i ∣ d i) ∧ d m = 1) then
          ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
      = ∑ d ∈ Fintype.piFinset (fun i => (a i).divisors),
          ∏ i, (if (r i ∣ d i ∧ (i = m → d i = 1)) then
            ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0) := by
        apply Finset.sum_congr rfl; intro d _; rw [hpi d]
    _ = ∏ i, ∑ dᵢ ∈ (a i).divisors,
          (if (r i ∣ dᵢ ∧ (i = m → dᵢ = 1)) then
            ((μ dᵢ : ℤ) : ℝ) * ((dᵢ : ℝ) / (Nat.totient dᵢ)) else 0) :=
        (Finset.prod_univ_sum (fun i => (a i).divisors)
          (fun i dᵢ => if (r i ∣ dᵢ ∧ (i = m → dᵢ = 1)) then
            ((μ dᵢ : ℤ) : ℝ) * ((dᵢ : ℝ) / (Nat.totient dᵢ)) else 0)).symm
    _ = ∏ i, (if i = m then (1 : ℝ)
          else ((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))) := by
        apply Finset.prod_congr rfl; intro i _
        by_cases him : i = m
        · subst him
          rw [if_pos rfl]
          have hcond : ∀ dᵢ, (r i ∣ dᵢ ∧ (i = i → dᵢ = 1)) ↔ (dᵢ = 1) := by
            intro dᵢ; rw [hrm]; simp
          rw [show (∑ dᵢ ∈ (a i).divisors,
                if (r i ∣ dᵢ ∧ (i = i → dᵢ = 1)) then
                  ((μ dᵢ : ℤ) : ℝ) * ((dᵢ : ℝ) / (Nat.totient dᵢ)) else 0)
              = ∑ dᵢ ∈ (a i).divisors,
                if dᵢ = 1 then ((μ dᵢ : ℤ) : ℝ) * ((dᵢ : ℝ) / (Nat.totient dᵢ)) else 0 from ?_]
          · rw [Finset.sum_ite_eq' (a i).divisors 1
              (fun dᵢ => ((μ dᵢ : ℤ) : ℝ) * ((dᵢ : ℝ) / (Nat.totient dᵢ)))]
            rw [if_pos (Nat.one_mem_divisors.mpr (ha i).ne_zero)]
            simp
          · apply Finset.sum_congr rfl; intro dᵢ _
            by_cases hd : dᵢ = 1
            · rw [if_pos ((hcond dᵢ).mpr hd), if_pos hd]
            · rw [if_neg (fun h => hd ((hcond dᵢ).mp h)), if_neg hd]
        · rw [if_neg him, ← sigmaMu (ha i) (hra i)]
          apply Finset.sum_congr rfl; intro dᵢ _
          by_cases hd : r i ∣ dᵢ
          · rw [if_pos ⟨hd, fun hc => absurd hc him⟩, if_pos hd]
          · rw [if_neg (fun h => hd h.1), if_neg hd]
    _ = ∏ i ∈ Finset.univ.erase m,
          (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))) := by
        rw [← Finset.prod_erase Finset.univ
          (f := fun i => if i = m then (1 : ℝ)
            else ((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i))))
          (show (if m = m then (1 : ℝ)
            else ((μ (a m) : ℤ) : ℝ) * ((r m : ℝ) / (Nat.totient (a m)))) = 1 from by
            rw [if_pos rfl])]
        apply Finset.prod_congr rfl; intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi)]
omit [TupleChoice] in
theorem lamPhiContractM_collapse (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) (hrm : r m = 1) :
    lamPhiContractM k R W m y r
      = ∑ a ∈ kSieveIndex k R W,
          (if (∀ i, r i ∣ a i) then
            (y a / ∏ i, (Nat.totient (a i) : ℝ))
              * ∏ i ∈ Finset.univ.erase m,
                  (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))) else 0) := by
  have hlam : ∀ d, lam k R W y d / (∏ i, (Nat.totient (d i) : ℝ))
      = (∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i)))) * wSum k R W y d := by
    intro d
    rw [lam, show (∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))))
          = (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)) / (∏ i, (Nat.totient (d i) : ℝ)) from ?_]
    · ring
    · rw [← Finset.prod_div_distrib]; apply Finset.prod_congr rfl; intro i _; rw [mul_div_assoc]
  have hstep : lamPhiContractM k R W m y r
      = ∑ d ∈ kSieveIndex k R W, ∑ a ∈ kSieveIndex k R W,
          (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
            ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
          * (if (∀ i, d i ∣ a i) then y a / ∏ i, (Nat.totient (a i) : ℝ) else 0) := by
    rw [lamPhiContractM, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro d _
    by_cases hdm : d m = 1
    · rw [if_pos hdm]
      by_cases hrd : ∀ i, r i ∣ d i
      · rw [if_pos hrd, hlam d, wSum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [if_pos (show (∀ i, r i ∣ d i) ∧ d m = 1 from ⟨hrd, hdm⟩)]
      · rw [if_neg hrd]; symm; apply Finset.sum_eq_zero; intro a _
        rw [if_neg (fun h => hrd h.1), zero_mul]
    · rw [if_neg hdm]; symm; apply Finset.sum_eq_zero; intro a _
      rw [if_neg (fun h => hdm h.2), zero_mul]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a ha
  by_cases hguard : ∀ i, r i ∣ a i
  · rw [if_pos hguard]
    have hsq : ∀ i, Squarefree (a i) := fun i => ((mem_kSieveIndex_iff a).mp ha).1 i
    calc (∑ d ∈ kSieveIndex k R W,
          (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
            ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
          * (if (∀ i, d i ∣ a i) then y a / ∏ i, (Nat.totient (a i) : ℝ) else 0))
        = ∑ d ∈ kSieveIndex k R W,
            (if (∀ i, d i ∣ a i) then
              (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
                ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
              * (y a / ∏ i, (Nat.totient (a i) : ℝ)) else 0) := by
          apply Finset.sum_congr rfl; intro d _; rw [mul_ite_zero]
      _ = ∑ d ∈ Fintype.piFinset (fun i => (a i).divisors),
            (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
              ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
            * (y a / ∏ i, (Nat.totient (a i) : ℝ)) :=
          sum_ksieve_guarded_eq ha (fun d =>
            (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
              ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0)
            * (y a / ∏ i, (Nat.totient (a i) : ℝ)))
      _ = (∑ d ∈ Fintype.piFinset (fun i => (a i).divisors),
            (if ((∀ i, r i ∣ d i) ∧ d m = 1) then
              ∏ i, ((μ (d i) : ℤ) : ℝ) * ((d i : ℝ) / (Nat.totient (d i))) else 0))
            * (y a / ∏ i, (Nat.totient (a i) : ℝ)) := by rw [Finset.sum_mul]
      _ = (∏ i ∈ Finset.univ.erase m,
            (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))))
            * (y a / ∏ i, (Nat.totient (a i) : ℝ)) := by
          rw [sigmaMuKpin m hsq hguard hrm]
      _ = (y a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i)))) := by ring
  · rw [if_neg hguard]
    apply Finset.sum_eq_zero; intro d _
    by_cases hc1 : (∀ i, r i ∣ d i) ∧ d m = 1
    · by_cases hc2 : ∀ i, d i ∣ a i
      · exact absurd (fun i => (hc1.1 i).trans (hc2 i)) hguard
      · rw [if_neg hc2, mul_zero]
    · rw [if_neg hc1, zero_mul]
theorem inv_sq_tele53 (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc (a + 1) b, (((n : ℝ) - 1)⁻¹) ^ 2)
        ≤ ((a : ℝ) - 1)⁻¹ - ((b : ℝ) - 1)⁻¹ := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
      have hstep : (((b + 1 : ℕ) : ℝ) - 1)⁻¹ ^ 2
          ≤ ((b : ℝ) - 1)⁻¹ - (((b + 1 : ℕ) : ℝ) - 1)⁻¹ := by
        push_cast
        have h1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
        rw [show ((b : ℝ) + 1 - 1) = (b : ℝ) by ring, ← sub_nonneg]
        have hexp : ((b : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ - ((b : ℝ)⁻¹) ^ 2
            = (((b : ℝ)) ^ 2 * ((b : ℝ) - 1))⁻¹ := by
          field_simp
          ring
        rw [hexp]
        have hposm : (0 : ℝ) < ((b : ℝ)) ^ 2 * ((b : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr hposm.le
      linarith [ih]
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ p ∈ s, 0 ≤ x p) (hx1 : ∀ p ∈ s, x p ≤ 1) :
    1 - ∑ p ∈ s, x p ≤ ∏ p ∈ s, (1 - x p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
      have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
      have hx0' : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx0 p (Finset.mem_insert_of_mem hp)
      have hx1' : ∀ p ∈ s, x p ≤ 1 := fun p hp => hx1 p (Finset.mem_insert_of_mem hp)
      have hih := ih hx0' hx1'
      have hpn : 0 ≤ ∏ p ∈ s, (1 - x p) :=
        Finset.prod_nonneg fun p hp => by linarith [hx1' p hp]
      have hsn : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg hx0'
      nlinarith only [hxa0, hsn,
          mul_le_mul_of_nonneg_left hih (by linarith : (0 : ℝ) ≤ 1 - x a)]
theorem abs_prod_one_sub_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ p ∈ s, 0 ≤ x p) (hx1 : ∀ p ∈ s, x p ≤ 1) :
    |(∏ p ∈ s, (1 - x p)) - 1| ≤ ∑ p ∈ s, x p := by
  have hle : ∏ p ∈ s, (1 - x p) ≤ 1 :=
    Finset.prod_le_one (fun p hp => by linarith [hx1 p hp])
      (fun p hp => by linarith [hx0 p hp])
  have hge := one_sub_sum_le_prod_one_sub s x hx0 hx1
  rw [abs_of_nonpos (by linarith)]
  linarith
theorem g_factor_prod {r : ℕ} (hr : Squarefree r)
    (hodd : ∀ p ∈ r.primeFactors, 3 ≤ p) :
    (gMult r : ℝ) * (r : ℝ) / (Nat.totient r : ℝ) ^ 2
      = ∏ p ∈ r.primeFactors, (1 - (((p : ℝ) - 1)⁻¹) ^ 2) := by
  have hrprod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
  rw [gMult_cast hodd, hrprod, totient_squarefree_cast hr,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring
theorem gProd_bound (k R : ℕ) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k)
    (r : Fin k → ℕ) (hrsupp : r ∈ kSieveIndex k R (W k)) (m : Fin k) :
    |(∏ i ∈ Finset.univ.erase m,
        ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) - 1|
      ≤ (2 : ℝ) / (D₀ k : ℝ) := by
  classical
  obtain ⟨hsq, hcop, hcopW, hprodR⟩ := (mem_kSieveIndex_iff r).mp hrsupp
  have hD12 : 12 ≤ D₀ k := by
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  have hodd : ∀ i, ∀ p ∈ (r i).primeFactors, 3 ≤ p := by
    intro i p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ r i := Nat.dvd_of_mem_primeFactors hp
    have hD0p : D₀ k < p := D₀_lt_of_prime_dvd_coord hrsupp hpp hpd
    omega
  set S : Finset ℕ :=
    (Finset.univ.erase m).biUnion (fun i => (r i).primeFactors) with hS
  have hdisj : (↑(Finset.univ.erase m) : Set (Fin k)).PairwiseDisjoint
      (fun i => (r i).primeFactors) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have hp1 : p ∣ 1 :=
      hcop i j hij ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpi)
        (Nat.dvd_of_mem_primeFactors hpj)
    exact (Nat.prime_of_mem_primeFactors hpi).one_lt.ne' (Nat.dvd_one.mp hp1)
  have hprodeq : (∏ i ∈ Finset.univ.erase m,
        ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2))
      = ∏ p ∈ S, (1 - (((p : ℝ) - 1)⁻¹) ^ 2) := by
    rw [hS, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun i _ => g_factor_prod (hsq i) (hodd i))
  have hSmem : ∀ p ∈ S, p.Prime ∧ D₀ k < p ∧ p ≤ R := by
    intro p hp
    rw [hS, Finset.mem_biUnion] at hp
    obtain ⟨i, _, hpi⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpi
    have hpd : p ∣ r i := Nat.dvd_of_mem_primeFactors hpi
    refine ⟨hpp, D₀_lt_of_prime_dvd_coord hrsupp hpp hpd, ?_⟩
    have hle : p ≤ r i := Nat.le_of_dvd (kSieveIndex_coord_pos hrsupp i) hpd
    have hlt : r i < R := kSieveIndex_coord_lt hrsupp i
    omega
  rw [hprodeq]
  refine le_trans (abs_prod_one_sub_le S (fun p => (((p : ℝ) - 1)⁻¹) ^ 2)
    (fun p _ => by positivity) ?_) ?_
  ·
    intro p hp
    obtain ⟨hpp, hpD, -⟩ := hSmem p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (12 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt (by exact_mod_cast hD12) hpD
      linarith
    have h0 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have : ((p : ℝ) - 1)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    nlinarith only [h0, this]
  ·
    have hsub : S ⊆ Finset.Icc (D₀ k + 1) R := by
      intro p hp
      obtain ⟨-, hpD, hpR⟩ := hSmem p hp
      rw [Finset.mem_Icc]; omega
    have hmono : ∑ p ∈ S, (((p : ℝ) - 1)⁻¹) ^ 2
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) R, (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    have hfrac : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
      have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by
        have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ h1 hDpos]
      have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
      linarith
    rcases Nat.lt_or_ge R (D₀ k) with hR' | hR'
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hmono
      linarith [hmono, (by positivity : (0 : ℝ) ≤ 2 / (D₀ k : ℝ))]
    · have htele := inv_sq_tele53 (D₀ k) (by omega) R hR'
      have hRinv : (0 : ℝ) ≤ ((R : ℝ) - 1)⁻¹ := by
        have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 2 ≤ R)
        rw [inv_nonneg]; linarith
      linarith [hmono, htele, hfrac]
private theorem moebius_sq_one {n : ℕ} (hn : Squarefree n) :
    ((μ n : ℤ) : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  simp
theorem stepB_identity (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (hysupp : ∀ s, s ∉ kSieveIndex k R (W k) → y s = 0)
    (r : Fin k → ℕ) (hrsupp : r ∈ kSieveIndex k R (W k)) (hrm : r m = 1) :
    (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
      * (∑ a ∈ (kSieveIndex k R (W k)).filter
            (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i),
          (y a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))))
      = (∏ i ∈ Finset.univ.erase m,
          ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2))
        * (∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)) := by
  classical
  obtain ⟨hsq, hcop, hcopW, hprodR⟩ := (mem_kSieveIndex_iff r).mp hrsupp
  set INNER : (Fin k → ℕ) → ℝ := fun a =>
    (y a / ∏ i, (Nat.totient (a i) : ℝ))
      * ∏ i ∈ Finset.univ.erase m,
          (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))) with hINNER
  set 𝒟f := (kSieveIndex k R (W k)).filter
      (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i) with h𝒟f
  have hauto : ∀ am : ℕ, (∀ i, r i ∣ Function.update r m am i)
      ∧ ∀ i, i ≠ m → Function.update r m am i = r i := by
    intro am
    refine ⟨fun i => ?_, fun i hi => Function.update_of_ne hi _ _⟩
    rcases eq_or_ne i m with rfl | hne
    · rw [Function.update_self, hrm]; exact one_dvd _
    · rw [Function.update_of_ne hne]
  have hmemf : ∀ am : ℕ, Function.update r m am ∈ 𝒟f
      ↔ Function.update r m am ∈ kSieveIndex k R (W k) := by
    intro am
    rw [h𝒟f, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, hauto am⟩⟩
  have hupd : ∀ a ∈ 𝒟f, a = Function.update r m (a m) := by
    intro a ha
    rw [h𝒟f, Finset.mem_filter] at ha
    funext i
    rcases eq_or_ne i m with rfl | hne
    · rw [Function.update_self]
    · rw [Function.update_of_ne hne, ha.2.2 i hne]
  have hinj : Set.InjOn (fun a : Fin k → ℕ => a m) ↑𝒟f := by
    intro a ha b hb hab
    rw [hupd a ha, hupd b hb]
    simp only at hab
    rw [hab]
  have hsubR : 𝒟f.image (fun a => a m) ⊆ Finset.range R := by
    refine Finset.forall_mem_image.2 fun a ha => ?_
    rw [h𝒟f, Finset.mem_filter] at ha
    rw [Finset.mem_range]
    exact kSieveIndex_coord_lt ha.1 m
  have hzero : ∀ am ∈ Finset.range R, am ∉ 𝒟f.image (fun a => a m) →
      INNER (Function.update r m am) = 0 := by
    intro am _ ham
    have hnotf : Function.update r m am ∉ 𝒟f := by
      intro hmem
      exact ham (Finset.mem_image.mpr ⟨_, hmem, Function.update_self _ _ _⟩)
    have hnot𝒟 : Function.update r m am ∉ kSieveIndex k R (W k) :=
      fun h => hnotf ((hmemf am).mpr h)
    rw [hINNER]
    simp only
    rw [hysupp _ hnot𝒟, zero_div, zero_mul]
  have hreindex : (∑ a ∈ 𝒟f, INNER a)
      = ∑ am ∈ Finset.range R, INNER (Function.update r m am) := by
    rw [← Finset.sum_subset hsubR hzero, Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun a ha => by rw [← hupd a ha])
  have halg : ∀ am : ℕ,
      (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)) * INNER (Function.update r m am)
        = (∏ i ∈ Finset.univ.erase m,
            ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2))
          * (y (Function.update r m am) / (Nat.totient am : ℝ)) := by
    intro am
    rw [hINNER]
    simp only
    have hφprod : (∏ i, (Nat.totient (Function.update r m am i) : ℝ))
        = (Nat.totient am : ℝ) * ∏ i ∈ Finset.univ.erase m, (Nat.totient (r i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => (Nat.totient (Function.update r m am i) : ℝ)) (Finset.mem_univ m),
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl (fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hmuprod : (∏ i ∈ Finset.univ.erase m,
          (((μ (Function.update r m am i) : ℤ) : ℝ)
            * ((r i : ℝ) / (Nat.totient (Function.update r m am i) : ℝ))))
        = ∏ i ∈ Finset.univ.erase m,
            (((μ (r i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (r i) : ℝ))) :=
      Finset.prod_congr rfl (fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hPprod : (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
        = ∏ i ∈ Finset.univ.erase m, (((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)) (Finset.mem_univ m)]
      rw [hrm]
      simp [gMult, Nat.primeFactors_one]
    have hcombine : (∏ i ∈ Finset.univ.erase m, (((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)))
          * (∏ i ∈ Finset.univ.erase m,
              (((μ (r i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (r i) : ℝ))))
          / (∏ i ∈ Finset.univ.erase m, (Nat.totient (r i) : ℝ))
        = ∏ i ∈ Finset.univ.erase m,
            ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hmu2 := moebius_sq_one (hsq i)
      have h1 : (((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
            * (((μ (r i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (r i) : ℝ)))
            / (Nat.totient (r i) : ℝ)
          = ((μ (r i) : ℤ) : ℝ) ^ 2
            * ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2) := by ring
      rw [h1, hmu2, one_mul]
    rw [hφprod, hmuprod, hPprod, ← hcombine]
    ring
  calc (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
        * (∑ a ∈ 𝒟f, INNER a)
      = ∑ am ∈ Finset.range R,
          (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)) * INNER (Function.update r m am) := by
        rw [hreindex, Finset.mul_sum]
    _ = ∑ am ∈ Finset.range R,
          (∏ i ∈ Finset.univ.erase m,
              ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2))
            * (y (Function.update r m am) / (Nat.totient am : ℝ)) :=
        Finset.sum_congr rfl (fun am _ => halg am)
    _ = (∏ i ∈ Finset.univ.erase m,
          ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2))
        * (∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)) := by
        rw [Finset.mul_sum]
noncomputable def tailCoordSet (k R : ℕ) (r : Fin k → ℕ) (j i : Fin k) : Finset ℕ :=
  (Finset.range R).filter
    (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ r i ∣ x ∧ (i = j → x ≠ r j))
theorem tail_factor_le (k R : ℕ) (j : Fin k) (r : Fin k → ℕ)
    (H : Fin k → ℕ → ℝ) (hH : ∀ i x, 0 ≤ H i x) :
    ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
        ∏ i, H i (a i)
      ≤ ∏ i, ∑ x ∈ tailCoordSet k R r j i, H i x := by
  classical
  rw [Finset.prod_univ_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haK, hguard, hdev⟩ := ha
    have hK := (mem_kSieveIndex_iff a).mp haK
    rw [Fintype.mem_piFinset]
    intro i
    simp only [tailCoordSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨kSieveIndex_coord_lt haK i, hK.1 i, ?_, hguard i, ?_⟩
    · intro p hp
      exact D₀_lt_of_prime_dvd_coord haK (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    · intro hij; subst hij; exact hdev
  · intro a _ _
    exact Finset.prod_nonneg (fun i _ => hH i (a i))
end Salt.Maynard
end

-- Salt.Maynard.Transfer
section
open Finset
namespace Salt.Maynard
noncomputable def uVal (k R r : ℕ) : ℝ := (k : ℝ) * Real.log r / Real.log R
noncomputable def fWt (k R r : ℕ) : ℝ := 1 / (1 + Real.log (k : ℝ) * uVal k R r)
noncomputable def R0 (k R : ℕ) (T : ℝ) : ℕ := ⌊(R : ℝ) ^ (T / (k : ℝ))⌋₊
noncomputable def A1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) ^ 2 / (Nat.totient r)
noncomputable def B1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) / (Nat.totient r)
lemma uVal_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ uVal k R r := by
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  unfold uVal
  positivity
lemma fWt_denom_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    1 ≤ 1 + Real.log (k : ℝ) * uVal k R r := by
  have hu : 0 ≤ uVal k R r := uVal_nonneg hr hR
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  nlinarith [mul_nonneg hlk hu]
lemma fWt_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 < fWt k R r := by
  unfold fWt
  have := fWt_denom_pos (k := k) (R := R) (r := r) hr hR
  positivity
lemma fWt_le_one {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : fWt k R r ≤ 1 := by
  unfold fWt
  have h := fWt_denom_pos (k := k) (R := R) (r := r) hr hR
  rw [div_le_one (by linarith)]
  linarith
lemma fWt_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ fWt k R r :=
  (fWt_pos hr hR).le
lemma mem_support {k R W r : ℕ} {T : ℝ} (hmem : r ∈ sqfCop (R0 k R T) W) :
    1 ≤ r ∧ 0 < (Nat.totient r : ℝ) := by
  rw [sqfCop, Finset.mem_filter] at hmem
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hmem.2.1.ne_zero
  refine ⟨hr, ?_⟩
  exact_mod_cast Nat.totient_pos.mpr hr
lemma A1_nonneg (k R W : ℕ) (T : ℝ) : 0 ≤ A1 k R W T := by
  apply Finset.sum_nonneg; intro r _; positivity
lemma B1_nonneg (k R W : ℕ) (T : ℝ) (hR : 2 ≤ R) : 0 ≤ B1 k R W T := by
  apply Finset.sum_nonneg; intro r hmem
  have hr := (mem_support hmem).1
  have := fWt_nonneg (k := k) (R := R) (r := r) hr hR
  positivity
lemma phiAtomSum_lower_explicit (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ phiAtomSum x B :=
  le_trans (copHarmonic_lower B hB x hx) (copHarmonic_le_phiAtomSum x B)
end Salt.Maynard
end

-- Salt.Maynard.TensorA1
section
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def fTilde (k R : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  if r ∈ sqfCop (R0 k R T) (W k) then fWt k R r else 0
noncomputable def yTensor (k R : ℕ) (T : ℝ) (r : Fin k → ℕ) : ℝ :=
  if r ∈ kSieveIndex k R (W k) then ∏ i, fTilde k R T (r i) else 0
end Salt.Maynard
end

-- Salt.Maynard.S2Tensor
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
lemma fTilde_nonneg (k R : ℕ) (T : ℝ) (r : ℕ) (hR : 2 ≤ R) : 0 ≤ fTilde k R T r := by
  unfold fTilde
  split_ifs with h
  · have hr : 1 ≤ r := by
      rw [sqfCop, Finset.mem_filter] at h
      exact Nat.one_le_iff_ne_zero.mpr h.2.1.ne_zero
    exact fWt_nonneg hr hR
  · exact le_refl 0
end Salt.Maynard
end

-- Salt.Maynard.HOmit
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem inv_sq_tele (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc (a + 1) b, (((n : ℝ) - 1)⁻¹) ^ 2)
        ≤ ((a : ℝ) - 1)⁻¹ - ((b : ℝ) - 1)⁻¹ := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
      have hstep : (((b + 1 : ℕ) : ℝ) - 1)⁻¹ ^ 2
          ≤ ((b : ℝ) - 1)⁻¹ - (((b + 1 : ℕ) : ℝ) - 1)⁻¹ := by
        push_cast
        have h1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (b : ℝ) := by linarith
        rw [show ((b : ℝ) + 1 - 1) = (b : ℝ) by ring, ← sub_nonneg]
        have hexp : ((b : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ - ((b : ℝ)⁻¹) ^ 2
            = (((b : ℝ)) ^ 2 * ((b : ℝ) - 1))⁻¹ := by
          field_simp
          ring
        rw [hexp]
        have hposm : (0 : ℝ) < ((b : ℝ)) ^ 2 * ((b : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr hposm.le
      linarith [ih]
omit [TupleChoice] in
lemma fWt_nonneg_all (k R n : ℕ) (hR : 2 ≤ R) : 0 ≤ fWt k R n := by
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hu : 0 ≤ uVal k R n := by
    unfold uVal
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogn) hlogR.le
  have hden : (0 : ℝ) ≤ 1 + Real.log (k : ℝ) * uVal k R n := by linarith only [mul_nonneg hlk hu]
  unfold fWt
  exact div_nonneg zero_le_one hden
omit [TupleChoice] in
lemma fWt_anti (k R : ℕ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → fWt k R b ≤ fWt k R a := by
  intro a b hb hab
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hab hb
  have hab_le : a ≤ b := Nat.le_of_dvd hb hab
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hloga_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab_le)
  have hu_le : uVal k R a ≤ uVal k R b := by
    unfold uVal
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hloga_le (Nat.cast_nonneg k)) (inv_nonneg.mpr hlogR.le)
  have hden_le : 1 + Real.log (k : ℝ) * uVal k R a ≤ 1 + Real.log (k : ℝ) * uVal k R b := by
    have := mul_le_mul_of_nonneg_left hu_le hlk; linarith
  have hua : 0 ≤ uVal k R a := by
    unfold uVal
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg a)) hlogR.le
  have hden_a_pos : (0 : ℝ) < 1 + Real.log (k : ℝ) * uVal k R a := by
    linarith only [mul_nonneg hlk hua]
  unfold fWt
  exact one_div_le_one_div_of_le hden_a_pos hden_le
omit [TupleChoice] in
lemma fWt_sq_anti (k R : ℕ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → (fWt k R b) ^ 2 ≤ (fWt k R a) ^ 2 := by
  intro a b hb hab
  exact pow_le_pow_left₀ (fWt_nonneg_all k R b hR) (fWt_anti k R hR a b hb hab) 2
end Salt.Maynard
end

-- Salt.Maynard.VAbs
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
lemma fTilde_anti (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → fTilde k R T b ≤ fTilde k R T a := by
  intro a b hb hab
  by_cases hbmem : b ∈ sqfCop (R0 k R T) (W k)
  · have hamem : a ∈ sqfCop (R0 k R T) (W k) := by
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hbmem ⊢
      obtain ⟨hblt, hbsq, hbcop⟩ := hbmem
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hb hab) hblt,
        hbsq.squarefree_of_dvd hab, hbcop.coprime_dvd_left hab⟩
    simp only [fTilde]
    rw [if_pos hbmem, if_pos hamem]
    exact fWt_anti k R hR a b hb hab
  · calc fTilde k R T b = 0 := by simp only [fTilde]; rw [if_neg hbmem]
      _ ≤ fTilde k R T a := fTilde_nonneg k R T a hR
omit [TupleChoice] in
theorem lamPhiContractM_eq_zero_of_coord_ne_one (k R W' : ℕ) (m : Fin k)
    (y : (Fin k → ℕ) → ℝ) (v : Fin k → ℕ) (hvm : v m ≠ 1) :
    lamPhiContractM k R W' m y v = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  rw [if_neg]
  intro hall
  exact hvm (Nat.dvd_one.mp (hd.2 ▸ hall m))
private theorem div_dvd_self_of_dvd {v a : ℕ} (h : v ∣ a) : a / v ∣ a :=
  ⟨v, by rw [mul_comm]; exact (Nat.mul_div_cancel' h).symm⟩
private def vAssignSet (k c : ℕ) :
    Finset ((p : ℕ) → p ∈ c.primeFactors → Fin k) :=
  c.primeFactors.pi (fun _ => (Finset.univ : Finset (Fin k)))
private theorem vAssignSet_card (k c : ℕ) :
    (vAssignSet k c).card = k ^ c.primeFactors.card := by
  rw [vAssignSet, Finset.card_pi]
  simp [Finset.card_univ]
private def vCoordProd {k : ℕ} (c : ℕ)
    (θ : (p : ℕ) → p ∈ c.primeFactors → Fin k) (i : Fin k) : ℕ :=
  ∏ q ∈ c.primeFactors.attach.filter (fun q => θ q.1 q.2 = i), (q : ℕ)
private theorem vCoordProd_dvd {k c : ℕ} (hc : Squarefree c)
    (θ : (p : ℕ) → p ∈ c.primeFactors → Fin k) (i : Fin k) :
    vCoordProd c θ i ∣ c := by
  have h1 : vCoordProd c θ i ∣ ∏ q ∈ c.primeFactors.attach, (q : ℕ) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [Finset.prod_attach c.primeFactors (fun p => p),
    Nat.prod_primeFactors_of_squarefree hc] at h1
private theorem prime_dvd_vCoordProd_iff {k c : ℕ}
    (θ : (p : ℕ) → p ∈ c.primeFactors → Fin k) {p : ℕ} (hp : p.Prime)
    (i : Fin k) :
    p ∣ vCoordProd c θ i ↔ ∃ h : p ∈ c.primeFactors, θ p h = i := by
  constructor
  · intro hdvd
    rw [vCoordProd] at hdvd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter] at hq
    have hqprime : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
    have hpe : p = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    subst hpe
    exact ⟨q.2, hq.2⟩
  · rintro ⟨h, hθ⟩
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, h⟩, hθ⟩)
open Classical in
private noncomputable def thetaFun {k : ℕ} (m : Fin k) (a : Fin k → ℕ)
    (p : ℕ) : Fin k :=
  if h : ∃ j, p ∣ a j then h.choose else m
private theorem thetaFun_spec {k R W' : ℕ} (m : Fin k) {a : Fin k → ℕ}
    (ha : a ∈ kSieveIndex k R W') {p : ℕ} (hp : p.Prime) {j : Fin k}
    (hpj : p ∣ a j) : thetaFun m a p = j := by
  have hex : ∃ j', p ∣ a j' := ⟨j, hpj⟩
  simp only [thetaFun]
  rw [dif_pos hex]
  exact prime_dvd_coord_unique ha hp hex.choose_spec hpj
private theorem coord_recover {k R : ℕ} (m : Fin k) {v a : Fin k → ℕ} {c : ℕ}
    (ha : a ∈ kSieveIndex k R (W k)) (hdvd : ∀ i, v i ∣ a i)
    (hc : (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c)
    {i : Fin k} (him : i ≠ m) :
    a i = v i * vCoordProd c (fun p _ => thetaFun m a p) i := by
  subst hc
  obtain ⟨hsq, hcop, -, -⟩ := (mem_kSieveIndex_iff a).mp ha
  have hpos : ∀ j, 0 < a j := fun j => kSieveIndex_coord_pos ha j
  have hcdvd : ∀ j, (a j / v j) ∣ a j := fun j => div_dvd_self_of_dvd (hdvd j)
  have hcsq : ∀ j, Squarefree (a j / v j) :=
    fun j => (hsq j).squarefree_of_dvd (hcdvd j)
  have hcpair : ∀ i₁ ∈ Finset.univ.erase m, ∀ j₁ ∈ Finset.univ.erase m,
      i₁ ≠ j₁ → Nat.Coprime (a i₁ / v i₁) (a j₁ / v j₁) := fun i₁ _ j₁ _ hne =>
    ((hcop i₁ j₁ hne).coprime_dvd_left (hcdvd i₁)).coprime_dvd_right (hcdvd j₁)
  have hCsq : Squarefree (∏ j ∈ Finset.univ.erase m, (a j / v j)) :=
    squarefree_prod_coprime _ _ (fun j _ => hcsq j) hcpair
  have hCne : (∏ j ∈ Finset.univ.erase m, (a j / v j)) ≠ 0 := hCsq.ne_zero
  set c := ∏ j ∈ Finset.univ.erase m, (a j / v j) with hcdef
  set θ : (p : ℕ) → p ∈ c.primeFactors → Fin k :=
    fun p _ => thetaFun m a p with hθdef
  have hXdvd : vCoordProd c θ i ∣ c := vCoordProd_dvd hCsq θ i
  have hXsq : Squarefree (vCoordProd c θ i) := hCsq.squarefree_of_dvd hXdvd
  have d1 : (a i / v i) ∣ vCoordProd c θ i := by
    rw [squarefree_dvd_iff_primes (hcsq i)]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpci : p ∣ a i / v i := Nat.dvd_of_mem_primeFactors hp
    have hpai : p ∣ a i := hpci.trans (hcdvd i)
    have hθi : thetaFun m a p = i := thetaFun_spec m ha hpp hpai
    have hpc : p ∣ c := hpci.trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩))
    have hpmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpc, hCne⟩
    exact (prime_dvd_vCoordProd_iff θ hpp i).mpr ⟨hpmem, hθi⟩
  have d2 : vCoordProd c θ i ∣ (a i / v i) := by
    rw [squarefree_dvd_iff_primes hXsq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpX : p ∣ vCoordProd c θ i := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨hpmem, hθi⟩ := (prime_dvd_vCoordProd_iff θ hpp i).mp hpX
    have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hpmem
    rw [hcdef] at hpc
    obtain ⟨j, hjmem, hpcj⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpc
    have hpaj : p ∣ a j := hpcj.trans (hcdvd j)
    have hji : j = i := by
      have := thetaFun_spec m ha hpp hpaj
      rw [← hθi]; exact this.symm
    rw [← hji]
    exact hpcj
  have heq : a i / v i = vCoordProd c θ i := Nat.dvd_antisymm d1 d2
  rw [← heq]
  exact (Nat.mul_div_cancel' (hdvd i)).symm
private theorem fiber_count_le (k R : ℕ) (T : ℝ) (m : Fin k) (v : Fin k → ℕ)
    (hR : 2 ≤ R) (c : ℕ) (S : Finset (Fin k → ℕ))
    (hS : ∀ a ∈ S, a ∈ kSieveIndex k R (W k) ∧ (∀ i, v i ∣ a i)
      ∧ (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c) :
    ∑ a ∈ S, fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
      ≤ (k : ℝ) ^ c.primeFactors.card
          * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
  classical
  have hmaps : ∀ a ∈ S,
      (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) ∈ vAssignSet k c :=
    fun a _ => Finset.mem_pi.mpr (fun p hp => Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p)) hmaps
    (fun a => fTilde k R T (a m) / (Nat.totient (a m) : ℝ))]
  have hper : ∀ θ ∈ vAssignSet k c,
      (∑ a ∈ S.filter
          (fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ),
        fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
      ≤ ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
    intro θ _
    have hinj : ∀ a ∈ S.filter
        (fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ),
        ∀ b ∈ S.filter
        (fun b => (fun p (_ : p ∈ c.primeFactors) => thetaFun m b p) = θ),
        a m = b m → a = b := by
      intro a haf b hbf hab
      have haθ : (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ :=
        (Finset.mem_filter.mp haf).2
      have hbθ : (fun p (_ : p ∈ c.primeFactors) => thetaFun m b p) = θ :=
        (Finset.mem_filter.mp hbf).2
      obtain ⟨haK, hadvd, hac⟩ := hS a (Finset.mem_filter.mp haf).1
      obtain ⟨hbK, hbdvd, hbc⟩ := hS b (Finset.mem_filter.mp hbf).1
      funext i
      by_cases him : i = m
      · rw [him]; exact hab
      · have ra := coord_recover m haK hadvd hac him
        have rb := coord_recover m hbK hbdvd hbc him
        rw [haθ] at ra
        rw [hbθ] at rb
        rw [ra, rb]
    calc (∑ a ∈ S.filter
            (fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ),
          fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
        = ∑ x ∈ (S.filter
            (fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ)).image
              (fun a => a m),
            fTilde k R T x / (Nat.totient x : ℝ) :=
          (Finset.sum_image (f := fun x => fTilde k R T x / (Nat.totient x : ℝ))
            hinj).symm
      _ ≤ ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ =>
            div_nonneg (fTilde_nonneg k R T x hR) (Nat.cast_nonneg _))
          refine Finset.forall_mem_image.2 fun a haf => ?_
          obtain ⟨haK, -, -⟩ := hS a (Finset.mem_filter.mp haf).1
          exact Finset.mem_range.mpr (kSieveIndex_coord_lt haK m)
  calc (∑ θ ∈ vAssignSet k c, ∑ a ∈ S.filter
          (fun a => (fun p (_ : p ∈ c.primeFactors) => thetaFun m a p) = θ),
        fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
      ≤ (vAssignSet k c).card
          • ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ hper
    _ = (k : ℝ) ^ c.primeFactors.card
          * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
        rw [vAssignSet_card, nsmul_eq_mul, Nat.cast_pow]
private theorem cOf_mem (k R : ℕ) (m : Fin k) (v : Fin k → ℕ)
    {a : Fin k → ℕ} (ha : a ∈ kSieveIndex k R (W k))
    (hdvd : ∀ i, v i ∣ a i) :
    (∏ j ∈ Finset.univ.erase m, (a j / v j)) ∈ (Finset.range R).filter
      (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p) := by
  obtain ⟨hsq, hcop, -, hprodR⟩ := (mem_kSieveIndex_iff a).mp ha
  have hcdvd : ∀ j, (a j / v j) ∣ a j := fun j => div_dvd_self_of_dvd (hdvd j)
  have hcsq : ∀ j, Squarefree (a j / v j) :=
    fun j => (hsq j).squarefree_of_dvd (hcdvd j)
  have hCsq : Squarefree (∏ j ∈ Finset.univ.erase m, (a j / v j)) :=
    squarefree_prod_coprime _ _ (fun j _ => hcsq j) (fun i₁ _ j₁ _ hne =>
      ((hcop i₁ j₁ hne).coprime_dvd_left (hcdvd i₁)).coprime_dvd_right (hcdvd j₁))
  have hdvd2 : (∏ j ∈ Finset.univ.erase m, (a j / v j)) ∣ ∏ j, a j := by
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hcdvd j)) ?_
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hpos : 0 < ∏ j, a j :=
    Finset.prod_pos fun j _ => kSieveIndex_coord_pos ha j
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd2) hprodR, hCsq, ?_⟩
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨j, -, hpj⟩ := (hpp.prime.dvd_finsetProd_iff _).mp
    (Nat.dvd_of_mem_primeFactors hp)
  exact D₀_lt_of_prime_dvd_coord ha hpp (hpj.trans (hcdvd j))
private theorem sum_fTilde_div_le_B1 (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) :
    ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ)
      ≤ B1 k R (W k) T := by
  have hterm : ∀ x, fTilde k R T x / (Nat.totient x : ℝ)
      = if x ∈ sqfCop (R0 k R T) (W k)
          then fWt k R x / (Nat.totient x : ℝ) else 0 := by
    intro x
    simp only [fTilde]
    split_ifs with h
    · rfl
    · rw [zero_div]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ =>
    div_nonneg (fWt_nonneg_all k R x hR) (Nat.cast_nonneg _))
  intro x hx
  exact (Finset.mem_filter.mp hx).2
private theorem count_tail_le (k R : ℕ) (hk : 1 ≤ k) (hR : 2 ≤ R)
    (hD : 12 * k ^ 2 ≤ D₀ k) :
    ∑ c ∈ (Finset.range R).filter
        (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p),
      (k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hD0 : 0 < D₀ k := by omega
  have hD0R : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hD0
  have h1mem : (1 : ℕ) ∈ (Finset.range R).filter
      (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, squarefree_one, ?_⟩
    simp [Nat.primeFactors_one]
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hf1 : (k : ℝ) ^ (Nat.primeFactors 1).card
      * ((Nat.totient 1 : ℝ) ^ 2)⁻¹ = 1 := by
    simp [Nat.primeFactors_one]
  have htermle : ∀ c ∈ ((Finset.range R).filter
      (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1,
      (k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹
        ≤ (3 * (k : ℝ) ^ 2) ^ c.primeFactors.card
            * ∏ p ∈ c.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 := by
    intro c hc
    rw [Finset.mem_erase, Finset.mem_filter] at hc
    obtain ⟨-, -, hcsq, -⟩ := hc
    have hrhs : (∏ p ∈ c.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
        = ((Nat.totient c : ℝ) ^ 2)⁻¹ := by
      rw [Finset.prod_pow, Finset.prod_inv_distrib,
        ← totient_squarefree_cast hcsq, inv_pow]
    rw [← hrhs]
    refine mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg k) ?_ _)
      (Finset.prod_nonneg fun p _ => by positivity)
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [h1k, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have htail : (∑ c ∈ ((Finset.range R).filter
      (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1,
      (k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹) ≤ 1 := by
    calc (∑ c ∈ ((Finset.range R).filter
          (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1,
          (k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹)
        ≤ ∑ c ∈ ((Finset.range R).filter
            (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1,
            (3 * (k : ℝ) ^ 2) ^ c.primeFactors.card
              * ∏ p ∈ c.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 :=
          Finset.sum_le_sum htermle
      _ ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := euler_tail k R hk hD
      _ ≤ 1 := by
          rw [div_le_one hD0R]
          exact_mod_cast hD
  rw [hf1]
  linarith
private theorem term_abs_le (k R : ℕ) (T : ℝ) (m : Fin k) (v : Fin k → ℕ)
    (hR : 2 ≤ R) {a : Fin k → ℕ} (ha : a ∈ kSieveIndex k R (W k))
    (hdvd : ∀ i, v i ∣ a i) :
    |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
        * ∏ i ∈ Finset.univ.erase m,
            (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))|
      ≤ (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * (fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
              * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
                  ^ 2)⁻¹) := by
  obtain ⟨hsq, hcop, -, -⟩ := (mem_kSieveIndex_iff a).mp ha
  have hpos : ∀ i, 0 < a i := fun i => kSieveIndex_coord_pos ha i
  have hφpos : ∀ i, (0 : ℝ) < (Nat.totient (a i) : ℝ) := fun i => by
    exact_mod_cast Nat.totient_pos.mpr (hpos i)
  have hfT0 : ∀ n, 0 ≤ fTilde k R T n := fun n => fTilde_nonneg k R T n hR
  have hcdvd : ∀ j, (a j / v j) ∣ a j := fun j => div_dvd_self_of_dvd (hdvd j)
  have haeq : ∀ j, a j = v j * (a j / v j) :=
    fun j => (Nat.mul_div_cancel' (hdvd j)).symm
  have hccop : ∀ j, Nat.Coprime (v j) (a j / v j) := fun j =>
    Nat.coprime_of_squarefree_mul (by rw [← haeq j]; exact hsq j)
  have hφsplit : ∀ j, (Nat.totient (a j) : ℝ)
      = (Nat.totient (v j) : ℝ) * (Nat.totient (a j / v j) : ℝ) := by
    intro j
    conv_lhs => rw [haeq j]
    rw [Nat.totient_mul (hccop j)]
    push_cast
    ring
  have hy : yTensor k R T a = ∏ i, fTilde k R T (a i) := by
    simp only [yTensor]
    rw [if_pos ha]
  have hA1 : |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
        * ∏ i ∈ Finset.univ.erase m,
            (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))|
      ≤ (∏ i, fTilde k R T (a i)) / (∏ i, (Nat.totient (a i) : ℝ))
          * ∏ i ∈ Finset.univ.erase m,
              ((v i : ℝ) / (Nat.totient (a i) : ℝ)) := by
    rw [abs_mul, abs_div, hy,
      abs_of_nonneg (Finset.prod_nonneg (fun i _ => hfT0 (a i))),
      abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hφpos i).le)),
      Finset.abs_prod]
    have hleft : (0 : ℝ) ≤ (∏ i, fTilde k R T (a i))
        / (∏ i, (Nat.totient (a i) : ℝ)) :=
      div_nonneg (Finset.prod_nonneg (fun i _ => hfT0 (a i)))
        (Finset.prod_nonneg (fun i _ => (hφpos i).le))
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => ?_)) hleft
    rw [abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v i : ℝ) / (Nat.totient (a i) : ℝ))]
    calc |((μ (a i) : ℤ) : ℝ)| * ((v i : ℝ) / (Nat.totient (a i) : ℝ))
        ≤ 1 * ((v i : ℝ) / (Nat.totient (a i) : ℝ)) :=
          mul_le_mul_of_nonneg_right (abs_moebius_real_le_one _) (by positivity)
      _ = (v i : ℝ) / (Nat.totient (a i) : ℝ) := one_mul _
  have hA2 : (∏ i, fTilde k R T (a i)) / (∏ i, (Nat.totient (a i) : ℝ))
        * ∏ i ∈ Finset.univ.erase m, ((v i : ℝ) / (Nat.totient (a i) : ℝ))
      = (fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
        * ∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => fTilde k R T (a i))
        (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i => (Nat.totient (a i) : ℝ))
        (Finset.mem_univ m),
      Finset.prod_div_distrib,
      show (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2))
          = (∏ i ∈ Finset.univ.erase m, fTilde k R T (a i))
              * (∏ i ∈ Finset.univ.erase m, (v i : ℝ))
              / (∏ i ∈ Finset.univ.erase m, (Nat.totient (a i) : ℝ)) ^ 2 from by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]]
    have hφm : (Nat.totient (a m) : ℝ) ≠ 0 := (hφpos m).ne'
    have hφe : (∏ i ∈ Finset.univ.erase m, (Nat.totient (a i) : ℝ)) ≠ 0 :=
      (Finset.prod_pos (fun i _ => hφpos i)).ne'
    field_simp
  have hA3 : ∀ i ∈ Finset.univ.erase m,
      fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2
        ≤ (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2)
            * ((Nat.totient (a i / v i) : ℝ) ^ 2)⁻¹ := by
    intro i _
    have hvpos : 0 < v i := Nat.pos_of_dvd_of_pos (hdvd i) (hpos i)
    have hcpos : 0 < a i / v i :=
      Nat.div_pos (Nat.le_of_dvd (hpos i) (hdvd i)) hvpos
    have hφv : (0 : ℝ) < (Nat.totient (v i) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hvpos
    have hφc : (0 : ℝ) < (Nat.totient (a i / v i) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hcpos
    have hanti : fTilde k R T (a i) ≤ fTilde k R T (v i) :=
      fTilde_anti k R T hR (v i) (a i) (hpos i) (hdvd i)
    have hnum : fTilde k R T (a i) * (v i : ℝ)
        ≤ fTilde k R T (v i) * (v i : ℝ) :=
      mul_le_mul_of_nonneg_right hanti (Nat.cast_nonneg _)
    calc fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2
        ≤ fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2)
            * ((Nat.totient (a i / v i) : ℝ) ^ 2)⁻¹ := by
          rw [hφsplit i]
          field_simp
  have hcpair : ∀ i₁ ∈ Finset.univ.erase m, ∀ j₁ ∈ Finset.univ.erase m,
      i₁ ≠ j₁ → Nat.Coprime (a i₁ / v i₁) (a j₁ / v j₁) := fun i₁ _ j₁ _ hne =>
    ((hcop i₁ j₁ hne).coprime_dvd_left (hcdvd i₁)).coprime_dvd_right (hcdvd j₁)
  have hφcprod : (∏ i ∈ Finset.univ.erase m,
        ((Nat.totient (a i / v i) : ℝ) ^ 2)⁻¹)
      = ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹ := by
    have h1 : (Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
        = ∏ j ∈ Finset.univ.erase m, (Nat.totient (a j / v j) : ℝ) := by
      rw [prod_totient_coprime _ _ hcpair]
      push_cast
      rfl
    rw [h1, Finset.prod_inv_distrib, Finset.prod_pow]
  have hA4 : (∏ i ∈ Finset.univ.erase m,
        (fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2))
      ≤ (∏ i ∈ Finset.univ.erase m,
          (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
        * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹ := by
    calc (∏ i ∈ Finset.univ.erase m,
          (fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2))
        ≤ ∏ i ∈ Finset.univ.erase m,
            ((fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2)
              * ((Nat.totient (a i / v i) : ℝ) ^ 2)⁻¹) :=
          Finset.prod_le_prod (fun i _ => by
            have := hfT0 (a i); positivity) hA3
      _ = (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * ∏ i ∈ Finset.univ.erase m, ((Nat.totient (a i / v i) : ℝ) ^ 2)⁻¹ :=
          Finset.prod_mul_distrib
      _ = (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹ :=
          by rw [hφcprod]
  calc |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
        * ∏ i ∈ Finset.univ.erase m,
            (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))|
      ≤ (∏ i, fTilde k R T (a i)) / (∏ i, (Nat.totient (a i) : ℝ))
          * ∏ i ∈ Finset.univ.erase m,
              ((v i : ℝ) / (Nat.totient (a i) : ℝ)) := hA1
    _ = (fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
          * ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (a i) * (v i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2) := hA2
    _ ≤ (fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
          * ((∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
            * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hA4
          (div_nonneg (hfT0 (a m)) (hφpos m).le)
    _ = (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * (fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
              * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
                  ^ 2)⁻¹) := by ring
theorem lamPhiContractM_abs_le (k R : ℕ) (T : ℝ) (m : Fin k) (v : Fin k → ℕ)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k) (hvm : v m = 1) :
    |lamPhiContractM k R (W k) m (yTensor k R T) v|
      ≤ 2 * B1 k R (W k) T
          * ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2) := by
  classical
  have hk : 1 ≤ k := m.pos
  have hP0 : (0 : ℝ) ≤ ∏ i ∈ Finset.univ.erase m,
      (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2) :=
    Finset.prod_nonneg fun i _ =>
      div_nonneg (mul_nonneg (fTilde_nonneg k R T _ hR) (Nat.cast_nonneg _))
        (by positivity)
  have hB0nn : (0 : ℝ) ≤ ∑ x ∈ Finset.range R,
      fTilde k R T x / (Nat.totient x : ℝ) :=
    Finset.sum_nonneg fun x _ =>
      div_nonneg (fTilde_nonneg k R T x hR) (Nat.cast_nonneg _)
  have step1 : |lamPhiContractM k R (W k) m (yTensor k R T) v|
      ≤ ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
          |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))| := by
    rw [lamPhiContractM_collapse k R (W k) m (yTensor k R T) v hvm]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with h
    · rfl
    · exact abs_zero
  have step2 : (∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
        |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
          * ∏ i ∈ Finset.univ.erase m,
              (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))|)
      ≤ ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
          (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
            * (fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
                * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
                    ^ 2)⁻¹) := by
    refine Finset.sum_le_sum (fun a haA => ?_)
    rw [Finset.mem_filter] at haA
    exact term_abs_le k R T m v hR haA.1 haA.2
  have step3 : (∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
        fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
          * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹)
      ≤ 2 * B1 k R (W k) T := by
    have hmaps : ∀ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
        (∏ j ∈ Finset.univ.erase m, (a j / v j)) ∈ (Finset.range R).filter
          (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p) := by
      intro a haA
      rw [Finset.mem_filter] at haA
      exact cOf_mem k R m v haA.1 haA.2
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun a : Fin k → ℕ => ∏ j ∈ Finset.univ.erase m, (a j / v j)) hmaps
      (fun a : Fin k → ℕ => fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
        * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹)]
    have hper : ∀ c ∈ (Finset.range R).filter
        (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p),
        (∑ a ∈ ((kSieveIndex k R (W k)).filter
              (fun a => ∀ i, v i ∣ a i)).filter
              (fun a => (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c),
          fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
            * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹)
        ≤ ((k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹)
            * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
      intro c _
      have hcongr : ∀ a ∈ ((kSieveIndex k R (W k)).filter
            (fun a => ∀ i, v i ∣ a i)).filter
            (fun a => (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c),
          fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
            * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹
          = fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
              * ((Nat.totient c : ℝ) ^ 2)⁻¹ := by
        intro a haf
        rw [(Finset.mem_filter.mp haf).2]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hcnt := fiber_count_le k R T m v hR c
        (((kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i)).filter
          (fun a => (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c))
        (fun a haf => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp haf).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp haf).1).2,
          (Finset.mem_filter.mp haf).2⟩)
      calc (∑ a ∈ ((kSieveIndex k R (W k)).filter
              (fun a => ∀ i, v i ∣ a i)).filter
              (fun a => (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c),
            fTilde k R T (a m) / (Nat.totient (a m) : ℝ))
              * ((Nat.totient c : ℝ) ^ 2)⁻¹
          ≤ ((k : ℝ) ^ c.primeFactors.card
              * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ))
              * ((Nat.totient c : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = ((k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹)
              * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
            ring
    calc (∑ c ∈ (Finset.range R).filter
          (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p),
          ∑ a ∈ ((kSieveIndex k R (W k)).filter
              (fun a => ∀ i, v i ∣ a i)).filter
              (fun a => (∏ j ∈ Finset.univ.erase m, (a j / v j)) = c),
            fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
              * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ) ^ 2)⁻¹)
        ≤ ∑ c ∈ (Finset.range R).filter
            (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p),
            ((k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹)
              * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) :=
          Finset.sum_le_sum hper
      _ = (∑ c ∈ (Finset.range R).filter
            (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p),
            (k : ℝ) ^ c.primeFactors.card * ((Nat.totient c : ℝ) ^ 2)⁻¹)
            * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * ∑ x ∈ Finset.range R, fTilde k R T x / (Nat.totient x : ℝ) :=
          mul_le_mul_of_nonneg_right (count_tail_le k R hk hR hD) hB0nn
      _ ≤ 2 * B1 k R (W k) T := by
          have := sum_fTilde_div_le_B1 k R T hR
          linarith
  calc |lamPhiContractM k R (W k) m (yTensor k R T) v|
      ≤ ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
          |(yTensor k R T a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((v i : ℝ) / (Nat.totient (a i) : ℝ)))| :=
        step1
    _ ≤ ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
          (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
            * (fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
                * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
                    ^ 2)⁻¹) := step2
    _ = (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => ∀ i, v i ∣ a i),
              fTilde k R T (a m) / (Nat.totient (a m) : ℝ)
                * ((Nat.totient (∏ j ∈ Finset.univ.erase m, (a j / v j)) : ℝ)
                    ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2))
          * (2 * B1 k R (W k) T) :=
        mul_le_mul_of_nonneg_left step3 hP0
    _ = 2 * B1 k R (W k) T
          * ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) * (v i : ℝ) / (Nat.totient (v i) : ℝ) ^ 2) := by
        ring
theorem lamPhiContractM_abs_le_g (k R : ℕ) (T : ℝ) (m : Fin k) (v : Fin k → ℕ)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k) (hvm : v m = 1) :
    |lamPhiContractM k R (W k) m (yTensor k R T) v|
      ≤ 2 * B1 k R (W k) T
          * ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (v i) / (gMult (v i) : ℝ)) := by
  have hk : 1 ≤ k := m.pos
  refine le_trans (lamPhiContractM_abs_le k R T m v hR hD hvm) ?_
  have h2B : (0 : ℝ) ≤ 2 * B1 k R (W k) T := by
    have := B1_nonneg k R (W k) T hR
    linarith
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)) h2B
  · exact div_nonneg (mul_nonneg (fTilde_nonneg k R T _ hR) (Nat.cast_nonneg _))
      (by positivity)
  · by_cases hmem : v i ∈ sqfCop (R0 k R T) (W k)
    · have hmem' := hmem
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hmem'
      obtain ⟨-, hsqv, hcopv⟩ := hmem'
      have hvpos : 0 < v i := Squarefree.pos hsqv
      have hodd : ∀ p ∈ (v i).primeFactors, 3 ≤ p := by
        intro p hp
        have hpD := D₀_lt_of_prime_dvd_coprime hcopv
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
        omega
      have hgpos : (0 : ℝ) < (gMult (v i) : ℝ) := by
        rw [gMult_cast hodd]
        refine Finset.prod_pos fun p hp => ?_
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
        linarith
      have hφv : (0 : ℝ) < (Nat.totient (v i) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hvpos
      have hkey : (gMult (v i) : ℝ) * (v i : ℝ) ≤ (Nat.totient (v i) : ℝ) ^ 2 := by
        rw [gMult_cast hodd, totient_squarefree_cast hsqv,
          show ((v i : ℕ) : ℝ) = ∏ p ∈ (v i).primeFactors, (p : ℝ) from by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqv],
          ← Finset.prod_mul_distrib, ← Finset.prod_pow]
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
          nlinarith only [h3, (Nat.cast_nonneg _ : 0 ≤ ↑p)]
        · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
          linarith only []
      rw [div_le_div_iff₀ (by positivity) hgpos]
      calc fTilde k R T (v i) * (v i : ℝ) * (gMult (v i) : ℝ)
          = fTilde k R T (v i) * ((gMult (v i) : ℝ) * (v i : ℝ)) := by ring
        _ ≤ fTilde k R T (v i) * (Nat.totient (v i) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hkey (fTilde_nonneg k R T _ hR)
    · simp only [fTilde, if_neg hmem]
      simp
end Salt.Maynard
end

-- Salt.Twelve.BudgetMomentG
section
open Finset
namespace Salt.Twelve
variable [Salt.Maynard.TupleChoice]
open Salt.Maynard
lemma gMult_mul_coprime {s b : ℕ} (hcop : Nat.Coprime s b) :
    gMult (s * b) = gMult s * gMult b := by
  rw [gMult, gMult, gMult, Nat.Coprime.primeFactors_mul hcop,
    Finset.prod_union hcop.disjoint_primeFactors]
private lemma divisors_eq_powerset_image {r : ℕ} (hr : Squarefree r) :
    r.divisors = r.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hdvd, -⟩
    exact ⟨d.primeFactors, Nat.primeFactors_mono hdvd hr.ne_zero,
      Nat.prod_primeFactors_of_squarefree (hr.squarefree_of_dvd hdvd)⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, hr.ne_zero⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ r.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = r := Nat.prod_primeFactors_of_squarefree hr
private lemma sum_divisors_eq_sum_powerset {r : ℕ} (hr : Squarefree r)
    (f : ℕ → ℝ) :
    ∑ d ∈ r.divisors, f d
      = ∑ S ∈ r.primeFactors.powerset, f (∏ p ∈ S, p) := by
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      ↑r.primeFactors.powerset := by
    intro X hX Y hY hXY
    rw [Finset.mem_coe, Finset.mem_powerset] at hX hY
    have hXp : ∀ p ∈ X, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (hX hp)
    have hYp : ∀ p ∈ Y, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (hY hp)
    calc X = (∏ p ∈ X, p).primeFactors := (Nat.primeFactors_prod hXp).symm
      _ = (∏ p ∈ Y, p).primeFactors := congrArg Nat.primeFactors hXY
      _ = Y := Nat.primeFactors_prod hYp
  rw [divisors_eq_powerset_image hr, Finset.sum_image hinj]
lemma inv_gMult_expand {r : ℕ} (hrsq : Squarefree r)
    (hp3 : ∀ p ∈ r.primeFactors, 3 ≤ p) :
    ((gMult r : ℝ))⁻¹
      = (∑ d ∈ r.divisors, ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹)
          * ((Nat.totient r : ℝ))⁻¹ := by
  have hsum : (∑ d ∈ r.divisors, ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹)
      = ∑ S ∈ r.primeFactors.powerset, ∏ p ∈ S, ((p : ℝ) - 2)⁻¹ := by
    rw [sum_divisors_eq_sum_powerset hrsq]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    rw [Nat.primeFactors_prod
      (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))]
  have hpow : (∑ S ∈ r.primeFactors.powerset, ∏ p ∈ S, ((p : ℝ) - 2)⁻¹)
      = ∏ p ∈ r.primeFactors, (1 + ((p : ℝ) - 2)⁻¹) := by
    have h := Finset.prod_add (fun p : ℕ => ((p : ℝ) - 2)⁻¹)
      (fun _ => (1 : ℝ)) r.primeFactors
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [hsum, hpow, gMult_cast hp3, totient_squarefree_cast hrsq,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3 p hp
  have h2 : ((p : ℝ) - 2) ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
  have h1 : ((p : ℝ) - 1) ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
  field_simp
  ring
end Salt.Twelve
end

-- Salt.Maynard.EulerTailL
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem prod_one_add_le {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) (hs : ∑ x ∈ s, a x ≤ 1 / 2) :
    ∏ x ∈ s, (1 + a x) ≤ 1 + 2 * ∑ x ∈ s, a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have has : ∀ z ∈ s, 0 ≤ a z := fun z hz =>
        ha z (Finset.mem_insert_of_mem hz)
      have hsum_nonneg : 0 ≤ ∑ z ∈ s, a z := Finset.sum_nonneg has
      have hss : ∑ z ∈ s, a z ≤ 1 / 2 := by
        rw [Finset.sum_insert hx] at hs
        linarith
      have hih := ih has hss
      have hprod_nonneg : (0 : ℝ) ≤ ∏ z ∈ s, (1 + a z) :=
        Finset.prod_nonneg fun z hz => by linarith [has z hz]
      nlinarith only [hax, hih, hss]
theorem euler_tail_L (k M : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hD : 4 * L ≤ (D₀ k : ℝ)) :
    ∑ t ∈ ((Finset.range M).filter
        (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
      L ^ t.primeFactors.card
        * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      ≤ 4 * L / (D₀ k : ℝ) := by
  classical
  have hD4 : 4 ≤ D₀ k := by
    have h4 : (4 : ℝ) ≤ (D₀ k : ℝ) := le_trans (by linarith) hD
    exact_mod_cast h4
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  have hLpos : 0 < L := by linarith
  set a : ℕ → ℝ := fun p => L * (((p : ℝ) - 1)⁻¹) ^ 2 with haDef
  have ha_nonneg : ∀ p, 0 ≤ a p := fun p => by positivity
  set SF := ((Finset.range M).filter
      (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1 with hSF
  set PP := (Finset.range M).filter (fun p => p.Prime ∧ D₀ k < p) with hPP
  have hterm : ∀ t ∈ SF,
      L ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
        = ∏ p ∈ t.primeFactors, a p := by
    intro t _
    rw [haDef, Finset.prod_mul_distrib, Finset.prod_const]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_erase, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2.2.1
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2.2.1]
  have hsub : SF.image Nat.primeFactors ⊆ PP.powerset.erase ∅ := by
    refine Finset.forall_mem_image.2 fun t ht => ?_
    rw [hSF, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨hne1, htM, hsq, hbig⟩ := ht
    rw [Finset.mem_erase, Finset.mem_powerset]
    constructor
    ·
      have ht2 : 1 < t := by
        rcases Nat.lt_or_ge t 2 with h | h
        · interval_cases t
          · exact absurd hsq not_squarefree_zero
          · exact absurd rfl hne1
        · omega
      have : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ht2
      exact Finset.nonempty_iff_ne_empty.mp this
    · intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range]
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
      have ht0 : 0 < t := Nat.pos_of_ne_zero hsq.ne_zero
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd ht0 hpd) htM, hpp, hbig p hp⟩
  have hprodadd : ∏ p ∈ PP, (1 + a p)
      = ∑ S ∈ PP.powerset, ∏ p ∈ S, a p := by
    have h := Finset.prod_add (fun p => a p) (fun _ => (1 : ℝ)) PP
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl fun p _ => by ring
  have hsplit : ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p
      = (∏ p ∈ PP, (1 + a p)) - 1 := by
    have h := Finset.sum_erase_add PP.powerset (fun S => ∏ p ∈ S, a p)
      (Finset.empty_mem_powerset PP)
    rw [Finset.prod_empty] at h
    rw [hprodadd]
    linarith
  have htailsum : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ 2 / (D₀ k : ℝ) := by
    have hPPsub : PP ⊆ Finset.Icc (D₀ k + 1) M := by
      intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    have hmono : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) M, (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hPPsub fun n _ _ => by positivity
    rcases Nat.lt_or_ge M (D₀ k) with hM | hM
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hmono
      exact le_trans hmono (by positivity)
    · have htele := inv_sq_tele (D₀ k) (by omega) M hM
      have hMinv : 0 ≤ ((M : ℝ) - 1)⁻¹ := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ M)
        rw [inv_nonneg]
        linarith
      have hfrac : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
        have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD4
          linarith
        rw [inv_eq_one_div, div_le_div_iff₀ h1 hDpos]
        have : (4 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD4
        linarith
      linarith
  have hasum : ∑ p ∈ PP, a p ≤ 1 / 2 := by
    have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
      simp only [haDef, Finset.mul_sum]
    rw [h1]
    have h2 : L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ L * (2 / (D₀ k : ℝ)) :=
      mul_le_mul_of_nonneg_left htailsum hLpos.le
    have h3 : L * (2 / (D₀ k : ℝ)) ≤ 1 / 2 := by
      have heq : L * (2 / (D₀ k : ℝ)) = 2 * L / (D₀ k : ℝ) := by ring
      rw [heq, div_le_div_iff₀ hDpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  calc ∑ t ∈ SF, L ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_congr rfl hterm
    _ = ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p := by
        have himg : ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p
            = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_image hinj
        rw [himg]
    _ ≤ ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
          Finset.prod_nonneg fun p _ => ha_nonneg p
    _ = (∏ p ∈ PP, (1 + a p)) - 1 := hsplit
    _ ≤ (1 + 2 * ∑ p ∈ PP, a p) - 1 := by
        have := prod_one_add_le PP a (fun p _ => ha_nonneg p) hasum
        linarith
    _ = 2 * ∑ p ∈ PP, a p := by ring
    _ ≤ 2 * (L * (2 / (D₀ k : ℝ))) := by
        have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
          simp only [haDef, Finset.mul_sum]
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left htailsum hLpos.le
        linarith
    _ = 4 * L / (D₀ k : ℝ) := by
        field_simp
        ring
theorem sqfCop_dvd_reindex_gen (k R : ℕ) (T : ℝ) (d : ℕ) (hd : 0 < d)
    (g : ℕ → ℝ) (hg_nonneg : ∀ n, 0 ≤ g n)
    (hg_anti : ∀ a b : ℕ, 0 < b → a ∣ b → g b ≤ g a) :
    (∑ r ∈ sqfCop (R0 k R T) (W k),
        if d ∣ r then g r / (Nat.totient r : ℝ) else 0)
      ≤ (Nat.totient d : ℝ)⁻¹
          * ∑ r ∈ sqfCop (R0 k R T) (W k), g r / (Nat.totient r : ℝ) := by
  classical
  set S := sqfCop (R0 k R T) (W k) with hSdef
  set filt := S.filter (fun r => d ∣ r) with hfilt
  have hφd : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hmem : ∀ r ∈ filt,
      r < R0 k R T ∧ Squarefree r ∧ Nat.Coprime r (W k) ∧ d ∣ r := by
    intro r hr
    rw [hfilt, Finset.mem_filter] at hr
    obtain ⟨hrS, hdr⟩ := hr
    rw [hSdef, sqfCop, Finset.mem_filter, Finset.mem_range] at hrS
    exact ⟨hrS.1, hrS.2.1, hrS.2.2, hdr⟩
  have hLHS : (∑ r ∈ S, if d ∣ r then g r / (Nat.totient r : ℝ) else 0)
      = ∑ r ∈ filt, g r / (Nat.totient r : ℝ) := (Finset.sum_filter _ _).symm
  rw [hLHS]
  have hb_mem : ∀ r ∈ filt, r / d ∈ S := by
    intro r hr
    obtain ⟨hrlt, hsqf, hcw, hdr⟩ := hmem r hr
    have hbdvd : (r / d) ∣ r :=
      ⟨d, by rw [mul_comm]; exact (Nat.mul_div_cancel' hdr).symm⟩
    rw [hSdef, sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (Nat.div_le_self r d) hrlt,
      Squarefree.squarefree_of_dvd hbdvd hsqf,
      Nat.Coprime.coprime_dvd_left hbdvd hcw⟩
  have hterm : ∀ r ∈ filt,
      g r / (Nat.totient r : ℝ)
        ≤ (Nat.totient d : ℝ)⁻¹
            * (g (r / d) / (Nat.totient (r / d) : ℝ)) := by
    intro r hr
    obtain ⟨hrlt, hsqf, hcw, hdr⟩ := hmem r hr
    set b := r / d with hbdef
    have hrdb : r = d * b := (Nat.mul_div_cancel' hdr).symm
    have hrpos : 0 < r := Nat.pos_of_ne_zero hsqf.ne_zero
    have hbpos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · rw [hb0, mul_zero] at hrdb; omega
      · exact hb0
    have hbdvd : b ∣ r :=
      ⟨d, by rw [mul_comm]; exact (Nat.mul_div_cancel' hdr).symm⟩
    have hcop_db : Nat.Coprime d b :=
      Nat.coprime_of_squarefree_mul (by rw [← hrdb]; exact hsqf)
    have hφr : (Nat.totient r : ℝ)
        = (Nat.totient d : ℝ) * (Nat.totient b : ℝ) := by
      have h1 : Nat.totient r = Nat.totient d * Nat.totient b := by
        rw [hrdb, Nat.totient_mul hcop_db]
      rw [h1, Nat.cast_mul]
    have hφb : (0 : ℝ) < (Nat.totient b : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hbpos
    have hgle : g r ≤ g b := hg_anti b r hrpos hbdvd
    rw [hφr, div_le_iff₀ (mul_pos hφd hφb)]
    have hrewrite : (Nat.totient d : ℝ)⁻¹ * (g b / (Nat.totient b : ℝ))
        * ((Nat.totient d : ℝ) * (Nat.totient b : ℝ)) = g b := by
      field_simp
    rw [hrewrite]
    exact hgle
  calc (∑ r ∈ filt, g r / (Nat.totient r : ℝ))
      ≤ ∑ r ∈ filt, (Nat.totient d : ℝ)⁻¹
          * (g (r / d) / (Nat.totient (r / d) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (Nat.totient d : ℝ)⁻¹
          * ∑ r ∈ filt, g (r / d) / (Nat.totient (r / d) : ℝ) := by
        rw [Finset.mul_sum]
    _ = (Nat.totient d : ℝ)⁻¹
          * ∑ b ∈ filt.image (fun r => r / d),
              g b / (Nat.totient b : ℝ) := by
        congr 1
        have hinj : Set.InjOn (fun r => r / d) (filt : Set ℕ) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe] at hx hy
          obtain ⟨_, _, _, hdx⟩ := hmem x hx
          obtain ⟨_, _, _, hdy⟩ := hmem y hy
          have e1 : d * (x / d) = x := Nat.mul_div_cancel' hdx
          have e2 : d * (y / d) = y := Nat.mul_div_cancel' hdy
          have hxy' : x / d = y / d := hxy
          rw [← e1, ← e2, hxy']
        rw [Finset.sum_image hinj]
    _ ≤ (Nat.totient d : ℝ)⁻¹
          * ∑ b ∈ S, g b / (Nat.totient b : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hφd.le)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          rw [Finset.mem_image] at hb
          obtain ⟨r, hr, rfl⟩ := hb
          exact hb_mem r hr
        · intro b hbS _
          have hbpos : 0 < b := by
            rw [hSdef, sqfCop, Finset.mem_filter] at hbS
            exact Nat.pos_of_ne_zero hbS.2.1.ne_zero
          have hφb : (0 : ℝ) < (Nat.totient b : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr hbpos
          exact div_nonneg (hg_nonneg b) hφb.le
noncomputable def Ag (k R : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) (W k), (fWt k R r) ^ 2 / (gMult r : ℝ)
lemma Ag_nonneg (k R : ℕ) (T : ℝ) : 0 ≤ Ag k R T :=
  Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
theorem Ag_le_A1_mul (k R : ℕ) (T : ℝ) (hk : 1 ≤ k) (hR : 2 ≤ R)
    (hD : 12 * k ^ 2 ≤ D₀ k) :
    Ag k R T ≤ A1 k R (W k) T * (1 + 8 / (D₀ k : ℝ)) := by
  classical
  have hD12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    exact_mod_cast (by omega : 0 < D₀ k)
  have hA1nn : 0 ≤ A1 k R (W k) T := A1_nonneg k R (W k) T
  rcases Nat.eq_zero_or_pos (R0 k R T) with hR₀0 | hR₀pos
  · have hempty : sqfCop (R0 k R T) (W k) = ∅ := by
      rw [hR₀0, sqfCop, Finset.range_zero, Finset.filter_empty]
    have hAg0 : Ag k R T = 0 := by rw [Ag, hempty, Finset.sum_empty]
    have hA10 : A1 k R (W k) T = 0 := by rw [A1, hempty, Finset.sum_empty]
    rw [hAg0, hA10, zero_mul]
  set S := sqfCop (R0 k R T) (W k) with hSdef
  have hmemS : ∀ r ∈ S, r < R0 k R T ∧ Squarefree r ∧ Nat.Coprime r (W k) := by
    intro r hr
    rw [hSdef, sqfCop, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2⟩
  have hA1S : A1 k R (W k) T
      = ∑ r ∈ S, (fWt k R r) ^ 2 / (Nat.totient r : ℝ) := rfl
  have hexp : ∀ r ∈ S, (fWt k R r) ^ 2 / (gMult r : ℝ)
      = ∑ t ∈ Finset.range (R0 k R T + 1),
          if t ∣ r then
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
          else 0 := by
    intro r hr
    obtain ⟨hrlt, hrsq, hrcop⟩ := hmemS r hr
    have hp3r : ∀ p ∈ r.primeFactors, 3 ≤ p := by
      intro p hp
      have := D₀_lt_of_prime_dvd_coprime hrcop
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      omega
    calc (fWt k R r) ^ 2 / (gMult r : ℝ)
        = (fWt k R r) ^ 2 * ((gMult r : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ = (∑ d ∈ r.divisors, ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ)) := by
          rw [Salt.Twelve.inv_gMult_expand hrsq hp3r, div_eq_mul_inv]
          ring
      _ = ∑ d ∈ r.divisors,
            (∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ)) := by
          rw [Finset.sum_mul]
      _ = _ := sum_divisors_eq_sum_range hrsq.ne_zero (by omega) _
  have hswap : Ag k R T
      = ∑ t ∈ Finset.range (R0 k R T + 1), ∑ r ∈ S,
          if t ∣ r then
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
          else 0 := by
    rw [Ag, ← hSdef, Finset.sum_congr rfl hexp, Finset.sum_comm]
  have h1mem : 1 ∈ Finset.range (R0 k R T + 1) := by
    rw [Finset.mem_range]; omega
  have hsplit := Finset.sum_erase_add (Finset.range (R0 k R T + 1))
    (fun t => ∑ r ∈ S,
      if t ∣ r then
        (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
          * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
      else 0) h1mem
  have hone : (∑ r ∈ S,
      if 1 ∣ r then
        (∏ p ∈ (1 : ℕ).primeFactors, ((p : ℝ) - 2)⁻¹)
          * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
      else 0) = A1 k R (W k) T := by
    rw [hA1S]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos (one_dvd r), Nat.primeFactors_one, Finset.prod_empty, one_mul]
  have hvanish : ∀ t ∈ (Finset.range (R0 k R T + 1)).erase 1,
      (∑ r ∈ S,
        if t ∣ r then
          (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
        else 0) ≠ 0 →
      (Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p) := by
    intro t _ hne
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [if_neg]
    intro htr
    obtain ⟨-, hrsq, hrcop⟩ := hmemS r hr
    exact hnot ⟨hrsq.squarefree_of_dvd htr, fun p hp =>
      D₀_lt_of_prime_dvd_coprime (Nat.Coprime.coprime_dvd_left htr hrcop)
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hrestrict : (∑ t ∈ (Finset.range (R0 k R T + 1)).erase 1, ∑ r ∈ S,
        if t ∣ r then
          (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
        else 0)
      = ∑ t ∈ ((Finset.range (R0 k R T + 1)).filter
          (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
        ∑ r ∈ S,
          if t ∣ r then
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
          else 0 := by
    rw [← Finset.filter_erase, Finset.sum_filter_of_ne hvanish]
  set Tamb := ((Finset.range (R0 k R T + 1)).filter
      (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1
    with hTamb
  have hTmem : ∀ t ∈ Tamb, t ≠ 1 ∧ Squarefree t
      ∧ (∀ p ∈ t.primeFactors, D₀ k < p) := by
    intro t ht
    rw [hTamb, Finset.mem_erase, Finset.mem_filter] at ht
    exact ⟨ht.1, ht.2.2.1, ht.2.2.2⟩
  have hterm_le : ∀ t ∈ Tamb,
      (∑ r ∈ S,
        if t ∣ r then
          (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
        else 0)
      ≤ ((∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
          * (Nat.totient t : ℝ)⁻¹) * A1 k R (W k) T := by
    intro t ht
    obtain ⟨-, htsq, htbig⟩ := hTmem t ht
    have htpos : 0 < t := Nat.pos_of_ne_zero htsq.ne_zero
    have hHnn : 0 ≤ ∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have : (12 : ℝ) < (p : ℝ) := by
        have := htbig p hp; have := hD12; exact_mod_cast (by omega : 12 < p)
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      positivity
    have hpull : (∑ r ∈ S,
        if t ∣ r then
          (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
        else 0)
        = (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ∑ r ∈ S,
              if t ∣ r then (fWt k R r) ^ 2 / (Nat.totient r : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_ite, mul_zero]
    rw [hpull, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hHnn
    have hreidx := sqfCop_dvd_reindex_gen k R T t htpos
      (fun n => (fWt k R n) ^ 2) (fun n => sq_nonneg _) (fWt_sq_anti k R hR)
    rw [hA1S]
    exact hreidx
  have hweight : ∀ t ∈ Tamb,
      (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹) * (Nat.totient t : ℝ)⁻¹
        ≤ (2 : ℝ) ^ t.primeFactors.card
            * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 := by
    intro t ht
    obtain ⟨-, htsq, htbig⟩ := hTmem t ht
    have hφ : ((Nat.totient t : ℝ))⁻¹
        = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1)⁻¹ := by
      rw [totient_squarefree_cast htsq, ← Finset.prod_inv_distrib]
    rw [hφ, ← Finset.prod_mul_distrib]
    have hRHS : (2 : ℝ) ^ t.primeFactors.card
        * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
        = ∏ p ∈ t.primeFactors, (2 * (((p : ℝ) - 1)⁻¹) ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hRHS]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp12 : 12 < p := by have := htbig p hp; omega
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by
        have : (12 : ℝ) < (p : ℝ) := by exact_mod_cast hp12
        linarith
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · have hp12 : 12 < p := by have := htbig p hp; omega
      have hp' : (12 : ℝ) < (p : ℝ) := by exact_mod_cast hp12
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hkey : ((p : ℝ) - 2)⁻¹ ≤ 2 * ((p : ℝ) - 1)⁻¹ := by
        have hdiv : (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 / ((p : ℝ) - 1) := by
          rw [div_le_div_iff₀ h2 h1]
          linarith
        calc ((p : ℝ) - 2)⁻¹ = 1 / ((p : ℝ) - 2) := (inv_eq_one_div _)
          _ ≤ 2 / ((p : ℝ) - 1) := hdiv
          _ = 2 * ((p : ℝ) - 1)⁻¹ := by rw [div_eq_mul_inv]
      calc ((p : ℝ) - 2)⁻¹ * ((p : ℝ) - 1)⁻¹
          ≤ (2 * ((p : ℝ) - 1)⁻¹) * ((p : ℝ) - 1)⁻¹ :=
            mul_le_mul_of_nonneg_right hkey (inv_nonneg.mpr h1.le)
        _ = 2 * (((p : ℝ) - 1)⁻¹) ^ 2 := by ring
  have htail : (∑ t ∈ Tamb, ∑ r ∈ S,
        if t ∣ r then
          (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
            * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
        else 0)
      ≤ (8 / (D₀ k : ℝ)) * A1 k R (W k) T := by
    calc (∑ t ∈ Tamb, ∑ r ∈ S,
          if t ∣ r then
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
          else 0)
        ≤ ∑ t ∈ Tamb,
            ((∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * (Nat.totient t : ℝ)⁻¹) * A1 k R (W k) T :=
          Finset.sum_le_sum hterm_le
      _ = (∑ t ∈ Tamb,
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * (Nat.totient t : ℝ)⁻¹) * A1 k R (W k) T := by
          rw [Finset.sum_mul]
      _ ≤ (8 / (D₀ k : ℝ)) * A1 k R (W k) T := by
          refine mul_le_mul_of_nonneg_right ?_ hA1nn
          have hsum_le : (∑ t ∈ Tamb,
              (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
                * (Nat.totient t : ℝ)⁻¹)
              ≤ ∑ t ∈ Tamb, (2 : ℝ) ^ t.primeFactors.card
                  * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 :=
            Finset.sum_le_sum hweight
          have heuler := euler_tail_L k (R0 k R T + 1) 2 (by norm_num)
            (by
              have : (8 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast (by omega : 8 ≤ D₀ k)
              linarith)
          rw [hTamb]
          calc (∑ t ∈ ((Finset.range (R0 k R T + 1)).filter
                (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
                (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
                  * (Nat.totient t : ℝ)⁻¹)
              ≤ ∑ t ∈ ((Finset.range (R0 k R T + 1)).filter
                (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
                (2 : ℝ) ^ t.primeFactors.card
                  * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 := by
                rw [← hTamb]; exact hsum_le
            _ ≤ 4 * 2 / (D₀ k : ℝ) := heuler
            _ = 8 / (D₀ k : ℝ) := by norm_num
  have hAg_split : Ag k R T
      = (∑ t ∈ Tamb, ∑ r ∈ S,
          if t ∣ r then
            (∏ p ∈ t.primeFactors, ((p : ℝ) - 2)⁻¹)
              * ((fWt k R r) ^ 2 / (Nat.totient r : ℝ))
          else 0) + A1 k R (W k) T := by
    rw [hswap, ← hsplit, hone, hrestrict, hTamb]
  rw [hAg_split]
  have := htail
  linarith only [htail]
noncomputable def Gdiag (k R : ℕ) (T : ℝ) (m : Fin k) : ℝ :=
  ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
    ∏ i ∈ Finset.univ.erase m,
      (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ)
theorem Gdiag_le_Ag_pow (k R : ℕ) (T : ℝ) (m : Fin k) :
    Gdiag k R T m ≤ (Ag k R T) ^ (k - 1) := by
  classical
  set S₀ := sqfCop (R0 k R T) (W k) with hS₀
  set f : Fin k → ℕ → ℝ := fun i r =>
    if i = m then 1 else (fTilde k R T r) ^ 2 / (gMult r : ℝ) with hf
  set t : Fin k → Finset ℕ := fun i => if i = m then {1} else S₀ with ht
  have hF : ∀ u : Fin k → ℕ,
      (∏ i, f i (u i))
        = ∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (u i))
      (Finset.mem_univ m)]
    have h1 : f m (u m) = 1 := by rw [hf]; simp
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ m := (Finset.mem_erase.mp hi).1
    rw [hf]; simp [hne]
  have hf_nonneg : ∀ (i : Fin k) (r : ℕ), 0 ≤ f i r := by
    intro i r
    rw [hf]
    by_cases h : i = m
    · simp [h]
    · simp only [h, if_false]
      exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hF_nonneg : ∀ u : Fin k → ℕ, 0 ≤ ∏ i, f i (u i) :=
    fun u => Finset.prod_nonneg fun i _ => hf_nonneg i (u i)
  have hGdiag : Gdiag k R T m
      = ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          ∏ i, f i (u i) := by
    rw [Gdiag]
    exact Finset.sum_congr rfl fun u _ => (hF u).symm
  have hguard : ∀ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
      (∏ i, f i (u i)) ≠ 0 → (∀ i ∈ Finset.univ.erase m, u i ∈ S₀) := by
    intro u _ hne
    by_contra hnot
    apply hne
    push Not at hnot
    obtain ⟨i₀, hi₀mem, hi₀⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hne' : i₀ ≠ m := (Finset.mem_erase.mp hi₀mem).1
    rw [hf]
    simp only [hne', if_false]
    rw [fTilde, ← hS₀, if_neg hi₀]
    norm_num
  have hrestrict : (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        ∏ i, f i (u i))
      = ∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
          (fun u => ∀ i ∈ Finset.univ.erase m, u i ∈ S₀),
          ∏ i, f i (u i) :=
    (Finset.sum_filter_of_ne hguard).symm
  have hsub : ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
      (fun u => ∀ i ∈ Finset.univ.erase m, u i ∈ S₀)
      ⊆ Fintype.piFinset t := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_filter] at hu
    obtain ⟨⟨-, hum⟩, hbox⟩ := hu
    rw [Fintype.mem_piFinset]
    intro i
    by_cases h : i = m
    · subst h
      simp only [ht, if_pos rfl, Finset.mem_singleton]
      exact hum
    · simp only [ht, if_neg h]
      exact hbox i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
  have hbox_eq : (∑ u ∈ Fintype.piFinset t, ∏ i, f i (u i))
      = (Ag k R T) ^ (k - 1) := by
    rw [← Finset.prod_univ_sum]
    have hcoord : ∀ i : Fin k,
        (∑ j ∈ t i, f i j) = if i = m then 1 else Ag k R T := by
      intro i
      by_cases h : i = m
      · subst h
        simp [ht, hf]
      · simp only [ht, hf, h, if_false]
        rw [show Ag k R T
            = ∑ r ∈ S₀, (fWt k R r) ^ 2 / (gMult r : ℝ) from rfl]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [show fTilde k R T r = if r ∈ S₀ then fWt k R r else 0 from rfl,
          if_pos hr]
    rw [Finset.prod_congr rfl fun i _ => hcoord i]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), if_pos rfl,
      one_mul]
    have hconst : ∀ i ∈ Finset.univ.erase m,
        (if i = m then (1 : ℝ) else Ag k R T) = Ag k R T := by
      intro i hi
      rw [if_neg (Finset.mem_erase.mp hi).1]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
      Fintype.card_fin]
  calc Gdiag k R T m
      = ∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
          (fun u => ∀ i ∈ Finset.univ.erase m, u i ∈ S₀),
          ∏ i, f i (u i) := by rw [hGdiag, hrestrict]
    _ ≤ ∑ u ∈ Fintype.piFinset t, ∏ i, f i (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hF_nonneg u
    _ = (Ag k R T) ^ (k - 1) := hbox_eq
private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) :
    ∀ n : ℕ, 2 * (n : ℝ) * a ≤ 1 → (1 + a) ^ n ≤ 1 + 2 * (n : ℝ) * a := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ i ih =>
      intro h
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h ⊢
      have hia : 2 * (i : ℝ) * a ≤ 1 := by linarith only [h, ha]
      have hih := ih hia
      have h1a : (0 : ℝ) ≤ 1 + a := by linarith
      have h2ia : 2 * (i : ℝ) * a * a ≤ 1 * a :=
        mul_le_mul_of_nonneg_right hia ha
      calc (1 + a) ^ (i + 1) = (1 + a) ^ i * (1 + a) := by rw [pow_succ]
        _ ≤ (1 + 2 * (i : ℝ) * a) * (1 + a) :=
            mul_le_mul_of_nonneg_right hih h1a
        _ = 1 + 2 * (i : ℝ) * a + a + 2 * (i : ℝ) * a * a := by ring
        _ ≤ 1 + 2 * ((i : ℝ) + 1) * a := by linarith only [h2ia]
theorem Gdiag_le (k R : ℕ) (T : ℝ) (m : Fin k) (hR : 2 ≤ R)
    (hD : 12 * k ^ 2 ≤ D₀ k) :
    Gdiag k R T m ≤ 2 * (A1 k R (W k) T) ^ (k - 1) := by
  have hk : 1 ≤ k := m.pos
  have hD12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    exact_mod_cast (by omega : 0 < D₀ k)
  have ha : (0 : ℝ) ≤ 8 / (D₀ k : ℝ) := by positivity
  have hAgnn : 0 ≤ Ag k R T := Ag_nonneg k R T
  have hA1nn : 0 ≤ A1 k R (W k) T := A1_nonneg k R (W k) T
  have h16 : 2 * ((k - 1 : ℕ) : ℝ) * (8 / (D₀ k : ℝ)) ≤ 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : ((j + 1) - 1 : ℕ) = j := by omega
    rw [hj]
    have hnat : 16 * j ≤ D₀ (j + 1) :=
      le_trans (by nlinarith : 16 * j ≤ 12 * (j + 1) ^ 2) hD
    have hcast : (16 : ℝ) * (j : ℝ) ≤ (D₀ (j + 1) : ℝ) := by
      exact_mod_cast hnat
    have heq : 2 * (j : ℝ) * (8 / (D₀ (j + 1) : ℝ))
        = 16 * (j : ℝ) / (D₀ (j + 1) : ℝ) := by ring
    rw [heq, div_le_one hDpos]
    exact hcast
  have h5 : (1 + 8 / (D₀ k : ℝ)) ^ (k - 1) ≤ 2 := by
    have := one_add_pow_le ha (k - 1) h16
    linarith
  calc Gdiag k R T m
      ≤ (Ag k R T) ^ (k - 1) := Gdiag_le_Ag_pow k R T m
    _ ≤ (A1 k R (W k) T * (1 + 8 / (D₀ k : ℝ))) ^ (k - 1) :=
        pow_le_pow_left₀ hAgnn (Ag_le_A1_mul k R T hk hR hD) _
    _ = (A1 k R (W k) T) ^ (k - 1) * (1 + 8 / (D₀ k : ℝ)) ^ (k - 1) :=
        mul_pow _ _ _
    _ ≤ (A1 k R (W k) T) ^ (k - 1) * 2 :=
        mul_le_mul_of_nonneg_left h5 (pow_nonneg hA1nn _)
    _ = 2 * (A1 k R (W k) T) ^ (k - 1) := mul_comm _ _
end Salt.Maynard
end

-- Salt.Maynard.S2Collision
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
private theorem prod_ite_one_z {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∏ x ∈ s, if P x then (1 : ℝ) else 0) = if ∀ x ∈ s, P x then 1 else 0 := by
  by_cases h : ∀ x ∈ s, P x
  · rw [if_pos h]
    exact Finset.prod_eq_one fun x hx => if_pos (h x hx)
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨hxs, hPx⟩ := Classical.not_imp.mp hx
    exact Finset.prod_eq_zero hxs (if_neg hPx)
noncomputable def s2Summand (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (d e : Fin k → ℕ) : ℝ :=
  lam k R W y d * lam k R W y e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
noncomputable def s2FullFormM (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
    ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1), s2Summand k R W y d e
noncomputable def s2CollisionForm (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
    ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
      if IsCollisionPair d e then s2Summand k R W y d e else 0
noncomputable def s2CompatFormM (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
    ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
      if IsCollisionPair d e then 0 else s2Summand k R W y d e
omit [TupleChoice] in
theorem s2_full_split_M (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    s2CollisionForm k R W m y + s2CompatFormM k R W m y = s2FullFormM k R W m y := by
  unfold s2CollisionForm s2CompatFormM s2FullFormM
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring
omit [TupleChoice] in
theorem s2_compat_eq_M (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    s2CompatFormM k R W m y = s2FullFormM k R W m y - s2CollisionForm k R W m y := by
  have h := s2_full_split_M k R W m y
  linarith
omit [TupleChoice] in
theorem inner_exact_S2 (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (σ τ : Fin k → ℕ) :
    ∑ d ∈ ((kSieveIndex k R W).filter (fun d => d m = 1)).filter
        (fun d => ∀ i, σ i ∣ d i),
      ∑ e ∈ ((kSieveIndex k R W).filter (fun e => e m = 1)).filter
          (fun e => ∀ i, τ i ∣ e i),
        s2Summand k R W y d e
      = ∑ u ∈ kSieveIndex k R W, (∏ i, (gMult (u i) : ℝ))
          * lamPhiContractM k R W m y (fun i => Nat.lcm (u i) (σ i))
          * lamPhiContractM k R W m y (fun i => Nat.lcm (u i) (τ i)) := by
  classical
  set 𝒮 := (kSieveIndex k R W).filter (fun d => d m = 1) with h𝒮
  have hmem : ∀ {d : Fin k → ℕ}, d ∈ 𝒮 → d ∈ kSieveIndex k R W := by
    intro d hd; exact (Finset.mem_filter.mp hd).1
  have halg : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      s2Summand k R W y d e
        = (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
            * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
            * ∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ) := by
    intro d hd e he
    unfold s2Summand
    have hdsq : ∀ i, Squarefree (d i) := fun i => ((mem_kSieveIndex_iff d).mp hd).1 i
    have hesq : ∀ i, Squarefree (e i) := fun i => ((mem_kSieveIndex_iff e).mp he).1 i
    have hφd : (∏ i, (Nat.totient (d i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      exact_mod_cast (Nat.totient_pos.mpr (kSieveIndex_coord_pos hd i)).ne'
    have hφe : (∏ i, (Nat.totient (e i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      exact_mod_cast (Nat.totient_pos.mpr (kSieveIndex_coord_pos he i)).ne'
    have hφlcm : (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      have : 0 < Nat.totient (Nat.lcm (d i) (e i)) := Nat.totient_pos.mpr
        (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (kSieveIndex_coord_pos hd i).ne'
          (kSieveIndex_coord_pos he i).ne'))
      exact_mod_cast this.ne'
    have hkey : (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
          * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))
        = (∏ i, (Nat.totient (d i) : ℝ)) * (∏ i, (Nat.totient (e i) : ℝ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      exact totient_gcd_mul_totient_lcm (hdsq i) (hesq i)
    rw [div_eq_iff hφlcm]
    rw [show (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ))
            * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))
            * (∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
            * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))
          = (lam k R W y d * lam k R W y e)
            / ((∏ i, (Nat.totient (d i) : ℝ)) * (∏ i, (Nat.totient (e i) : ℝ)))
            * ((∏ i, (Nat.totient (Nat.gcd (d i) (e i)) : ℝ))
              * (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))) from by ring]
    rw [hkey, div_mul_cancel₀ _ (mul_ne_zero hφd hφe)]
  calc ∑ d ∈ 𝒮.filter (fun d => ∀ i, σ i ∣ d i),
        ∑ e ∈ 𝒮.filter (fun e => ∀ i, τ i ∣ e i), s2Summand k R W y d e
      = ∑ d ∈ 𝒮, ∑ e ∈ 𝒮, ∑ u ∈ kSieveIndex k R W,
          (∏ i, (gMult (u i) : ℝ))
            * ((if ∀ i, Nat.lcm (u i) (σ i) ∣ d i then (1:ℝ) else 0)
                * (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ)))
            * ((if ∀ i, Nat.lcm (u i) (τ i) ∣ e i then (1:ℝ) else 0)
                * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d hd
        by_cases hσd : ∀ i, σ i ∣ d i
        · rw [if_pos hσd, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro e he
          by_cases hτe : ∀ i, τ i ∣ e i
          · rw [if_pos hτe, halg d (hmem hd) e (hmem he),
              prod_totient_gcd_expand (hmem hd), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            by_cases hud : ∀ i, u i ∣ d i
            · by_cases hue : ∀ i, u i ∣ e i
              · rw [if_pos (fun i => ⟨hud i, hue i⟩),
                  if_pos (fun i => Nat.lcm_dvd (hud i) (hσd i)),
                  if_pos (fun i => Nat.lcm_dvd (hue i) (hτe i))]
                ring
              · obtain ⟨i₀, hi₀⟩ := not_forall.mp hue
                rw [if_neg (fun h => hi₀ (h i₀).2),
                  if_neg (fun h : ∀ i, Nat.lcm (u i) (τ i) ∣ e i =>
                    hi₀ ((Nat.dvd_lcm_left _ _).trans (h i₀)))]
                ring
            · obtain ⟨i₀, hi₀⟩ := not_forall.mp hud
              rw [if_neg (fun h => hi₀ (h i₀).1),
                if_neg (fun h : ∀ i, Nat.lcm (u i) (σ i) ∣ d i =>
                  hi₀ ((Nat.dvd_lcm_left _ _).trans (h i₀)))]
              ring
          · rw [if_neg hτe]
            symm; apply Finset.sum_eq_zero; intro u _
            obtain ⟨i₀, hi₀⟩ := not_forall.mp hτe
            rw [if_neg (fun h : ∀ i, Nat.lcm (u i) (τ i) ∣ e i =>
              hi₀ ((Nat.dvd_lcm_right _ _).trans (h i₀)))]
            ring
        · rw [if_neg hσd]
          symm; apply Finset.sum_eq_zero; intro e _
          apply Finset.sum_eq_zero; intro u _
          obtain ⟨i₀, hi₀⟩ := not_forall.mp hσd
          rw [if_neg (fun h : ∀ i, Nat.lcm (u i) (σ i) ∣ d i =>
            hi₀ ((Nat.dvd_lcm_right _ _).trans (h i₀)))]
          ring
    _ = ∑ u ∈ kSieveIndex k R W, (∏ i, (gMult (u i) : ℝ))
          * (∑ d ∈ 𝒮,
              (if ∀ i, Nat.lcm (u i) (σ i) ∣ d i then (1:ℝ) else 0)
                * (lam k R W y d / ∏ i, (Nat.totient (d i) : ℝ)))
          * (∑ e ∈ 𝒮,
              (if ∀ i, Nat.lcm (u i) (τ i) ∣ e i then (1:ℝ) else 0)
                * (lam k R W y e / ∏ i, (Nat.totient (e i) : ℝ))) := by
        rw [sum_move3]
        apply Finset.sum_congr rfl; intro u _
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        ring
    _ = ∑ u ∈ kSieveIndex k R W, (∏ i, (gMult (u i) : ℝ))
          * lamPhiContractM k R W m y (fun i => Nat.lcm (u i) (σ i))
          * lamPhiContractM k R W m y (fun i => Nat.lcm (u i) (τ i)) := by
        apply Finset.sum_congr rfl; intro u _
        congr 1
        · congr 1
          rw [lamPhiContractM, ← h𝒮]
          apply Finset.sum_congr rfl; intro d _
          split_ifs <;> ring
        · rw [lamPhiContractM, ← h𝒮]
          apply Finset.sum_congr rfl; intro e _
          split_ifs <;> ring
omit [TupleChoice] in
theorem compat_moebius_expansion_M (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    s2CompatFormM k R W m y
      = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
              ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
                (if t ∣ cRad d e then s2Summand k R W y d e else 0) := by
  unfold s2CompatFormM
  set 𝒮 := (kSieveIndex k R W).filter (fun d => d m = 1) with h𝒮
  have hmem : ∀ {d : Fin k → ℕ}, d ∈ 𝒮 → d ∈ kSieveIndex k R W := by
    intro d hd; exact (Finset.mem_filter.mp hd).1
  have hpt : ∀ d ∈ 𝒮, ∀ e ∈ 𝒮,
      (if IsCollisionPair d e then 0 else s2Summand k R W y d e)
        = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s2Summand k R W y d e else 0) := by
    intro d hd e he
    have hd' := hmem hd
    have he' := hmem he
    have hmoeb : (∑ t ∈ collisionModuli k R,
        if t ∣ cRad d e then ((μ t : ℤ) : ℝ) else 0)
        = if cRad d e = 1 then 1 else 0 := by
      rw [← sum_divisors_moebius_eq (cRad d e), collisionModuli]
      exact (sum_divisors_eq_sum_range (cRad_pos hd' he').ne' (cRad_le hd' he')
        (fun t => ((μ t : ℤ) : ℝ))).symm
    calc (if IsCollisionPair d e then 0 else s2Summand k R W y d e)
        = (if cRad d e = 1 then 1 else 0) * s2Summand k R W y d e := by
          by_cases hc : IsCollisionPair d e
          · rw [if_pos hc,
              if_neg (fun h1 => ((cRad_eq_one_iff hd' he').mp h1) hc), zero_mul]
          · rw [if_neg hc, if_pos ((cRad_eq_one_iff hd' he').mpr hc), one_mul]
      _ = (∑ t ∈ collisionModuli k R,
            if t ∣ cRad d e then ((μ t : ℤ) : ℝ) else 0)
            * s2Summand k R W y d e := by rw [hmoeb]
      _ = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s2Summand k R W y d e else 0) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
  calc ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
        (if IsCollisionPair d e then 0 else s2Summand k R W y d e)
      = ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
          ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s2Summand k R W y d e else 0) := by
        apply Finset.sum_congr rfl; intro d hd
        apply Finset.sum_congr rfl; intro e he
        exact hpt d hd e he
    _ = ∑ t ∈ collisionModuli k R, ∑ d ∈ 𝒮,
          ∑ e ∈ 𝒮, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s2Summand k R W y d e else 0) :=
        sum_move3 _ _ _ _
    _ = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
              (if t ∣ cRad d e then s2Summand k R W y d e else 0) := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
omit [TupleChoice] in
theorem inner_collision_expand_M (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    {t : ℕ} (ht : Squarefree t) :
    (∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
        ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
        if t ∣ cRad d e then s2Summand k R W y d e else 0)
      = ∑ α ∈ assignments k t,
          ∑ d ∈ ((kSieveIndex k R W).filter (fun d => d m = 1)).filter
              (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
            ∑ e ∈ ((kSieveIndex k R W).filter (fun e => e m = 1)).filter
              (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
              s2Summand k R W y d e := by
  classical
  set 𝒮 := (kSieveIndex k R W).filter (fun d => d m = 1) with h𝒮
  have hmem : ∀ {d : Fin k → ℕ}, d ∈ 𝒮 → d ∈ kSieveIndex k R W := by
    intro d hd; exact (Finset.mem_filter.mp hd).1
  have hind : ∀ d ∈ 𝒮, ∀ e ∈ 𝒮,
      (if t ∣ cRad d e then (1 : ℝ) else 0)
        = ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0) := by
    intro d hd e he
    have hd' := hmem hd
    have he' := hmem he
    calc (if t ∣ cRad d e then (1 : ℝ) else 0)
        = if ∀ p ∈ t.primeFactors, p ∣ cRad d e then (1 : ℝ) else 0 := by
          congr 1
          rw [eq_iff_iff]
          exact squarefree_dvd_iff_primes ht
      _ = ∏ p ∈ t.primeFactors, (if p ∣ cRad d e then (1 : ℝ) else 0) :=
          (prod_ite_one_z _ _).symm
      _ = ∏ p ∈ t.primeFactors, ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
            (if p ∣ d ij.1 ∧ p ∣ e ij.2 then (1 : ℝ) else 0) := by
          apply Finset.prod_congr rfl; intro p hp
          exact collision_indicator hd' he' (Nat.prime_of_mem_primeFactors hp)
      _ = ∑ α ∈ assignments k t, ∏ q ∈ t.primeFactors.attach,
            (if (q : ℕ) ∣ d ((α q.1 q.2).1) ∧ (q : ℕ) ∣ e ((α q.1 q.2).2)
              then (1 : ℝ) else 0) := by
          rw [assignments]
          exact Finset.prod_sum _ _ _
      _ = ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro α _
          have hsplit : ∀ q ∈ t.primeFactors.attach,
              (if (q : ℕ) ∣ d ((α q.1 q.2).1) ∧ (q : ℕ) ∣ e ((α q.1 q.2).2)
                then (1 : ℝ) else 0)
              = (if (q : ℕ) ∣ d ((α q.1 q.2).1) then (1 : ℝ) else 0)
                  * (if (q : ℕ) ∣ e ((α q.1 q.2).2) then (1 : ℝ) else 0) := by
            intro q _
            by_cases h1 : (q : ℕ) ∣ d ((α q.1 q.2).1) <;>
              by_cases h2 : (q : ℕ) ∣ e ((α q.1 q.2).2) <;> simp [h1, h2]
          rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib,
            prod_ite_one_z, prod_ite_one_z]
          have h1 : (∀ q ∈ t.primeFactors.attach, (q : ℕ) ∣ d ((α q.1 q.2).1))
              ↔ ∀ i, slotProd t α Prod.fst i ∣ d i := by
            constructor
            · intro h
              apply (slotProd_dvd_iff ht α Prod.fst d).mpr
              intro q
              exact h q (Finset.mem_attach _ q)
            · intro h q _
              exact (slotProd_dvd_iff ht α Prod.fst d).mp h q
          have h2 : (∀ q ∈ t.primeFactors.attach, (q : ℕ) ∣ e ((α q.1 q.2).2))
              ↔ ∀ i, slotProd t α Prod.snd i ∣ e i := by
            constructor
            · intro h
              apply (slotProd_dvd_iff ht α Prod.snd e).mpr
              intro q
              exact h q (Finset.mem_attach _ q)
            · intro h q _
              exact (slotProd_dvd_iff ht α Prod.snd e).mp h q
          congr 1
          · congr 1; rw [eq_iff_iff]; exact h1
          · congr 1; rw [eq_iff_iff]; exact h2
  calc (∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
        if t ∣ cRad d e then s2Summand k R W y d e else 0)
      = ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
          ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0)
              * s2Summand k R W y d e := by
        apply Finset.sum_congr rfl; intro d hd
        apply Finset.sum_congr rfl; intro e he
        have hstep : (if t ∣ cRad d e then s2Summand k R W y d e else 0)
            = (if t ∣ cRad d e then (1 : ℝ) else 0) * s2Summand k R W y d e := by
          split_ifs <;> ring
        rw [hstep, hind d hd e he, Finset.sum_mul]
    _ = ∑ α ∈ assignments k t, ∑ d ∈ 𝒮,
          ∑ e ∈ 𝒮,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0)
              * s2Summand k R W y d e :=
        sum_move3 _ _ _ _
    _ = ∑ α ∈ assignments k t,
          ∑ d ∈ 𝒮.filter (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
            ∑ e ∈ 𝒮.filter (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
              s2Summand k R W y d e := by
        apply Finset.sum_congr rfl; intro α _
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_filter]
        by_cases h1 : ∀ i, slotProd t α Prod.fst i ∣ d i
        · rw [if_pos h1]
          apply Finset.sum_congr rfl; intro e _
          by_cases h2 : ∀ i, slotProd t α Prod.snd i ∣ e i
          · rw [if_pos h2, if_pos h1, if_pos h2]; ring
          · rw [if_neg h2, if_neg h2]; ring
        · rw [if_neg h1]
          symm
          apply Finset.sum_eq_zero; intro e _
          rw [if_neg h1]; ring
theorem inner_collision_zero_M (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    {t p : ℕ} (hp : p.Prime) (hpt : p ∣ t) (hpD : p ≤ D₀ k) :
    (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
        ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
        if t ∣ cRad d e then s2Summand k R (W k) y d e else 0) = 0 := by
  apply Finset.sum_eq_zero; intro d hd
  apply Finset.sum_eq_zero; intro e he
  have hd' := (Finset.mem_filter.mp hd).1
  rw [if_neg]
  intro hdvd
  have hpc : p ∣ cRad d e := hpt.trans hdvd
  obtain ⟨ij, _, h1, _⟩ := (prime_dvd_cRad_iff hp).mp hpc
  exact absurd (D₀_lt_of_prime_dvd_coord hd' hp h1) (not_lt.mpr hpD)
noncomputable def Ndiag (k R : ℕ) (T : ℝ) (m : Fin k) : ℝ :=
  4 * (B1 k R (W k) T) ^ 2 * Gdiag k R T m
lemma Gdiag_nonneg (k R : ℕ) (T : ℝ) (m : Fin k) : 0 ≤ Gdiag k R T m :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
lemma Ndiag_nonneg (k R : ℕ) (T : ℝ) (m : Fin k) : 0 ≤ Ndiag k R T m :=
  mul_nonneg (by positivity) (Gdiag_nonneg k R T m)
private theorem slot_cofactor_reindex {k s : ℕ} (hs : Squarefree s)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (u : Fin k → ℕ) (w : ℕ → ℝ) :
    (∏ i, ∏ p ∈ (slotProd s α sel i
          / Nat.gcd (slotProd s α sel i) (u i)).primeFactors, w p)
      = ∏ q ∈ s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (sel (α q.1 q.2))),
          w (q : ℕ) := by
  classical
  have hPprime : ∀ p ∈ s.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hσsq : ∀ i, Squarefree (slotProd s α sel i) :=
    fun i => hs.squarefree_of_dvd (slotProd_dvd hs α sel i)
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun q : {x // x ∈ s.primeFactors} => sel (α q.1 q.2))
    (t := (Finset.univ : Finset (Fin k)))
    (fun q _ => Finset.mem_univ _)
    (fun q : {x // x ∈ s.primeFactors} => w (q : ℕ))]
  apply Finset.prod_congr rfl
  intro i _
  have hcne : slotProd s α sel i / Nat.gcd (slotProd s α sel i) (u i) ≠ 0 := by
    have hσpos : 0 < slotProd s α sel i := Squarefree.pos (hσsq i)
    have hgpos : 0 < Nat.gcd (slotProd s α sel i) (u i) :=
      Nat.gcd_pos_of_pos_left _ hσpos
    have hgle : Nat.gcd (slotProd s α sel i) (u i) ≤ slotProd s α sel i :=
      Nat.le_of_dvd hσpos (Nat.gcd_dvd_left _ _)
    exact (Nat.div_pos hgle hgpos).ne'
  have hset : (slotProd s α sel i
        / Nat.gcd (slotProd s α sel i) (u i)).primeFactors
      = ((s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (sel (α q.1 q.2)))).filter
          (fun q => sel (α q.1 q.2) = i)).image
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hp, hpc, -⟩
      obtain ⟨hpσ, hpu⟩ := (prime_dvd_cofactor_iff (hσsq i) hp).mp hpc
      obtain ⟨hmem, hsel⟩ := (prime_dvd_slotProd_iff α sel hp i).mp hpσ
      refine ⟨⟨p, hmem⟩, ⟨?_, hsel⟩, rfl⟩
      simp only
      rw [hsel]
      exact hpu
    · rintro ⟨q, ⟨hqnot, hqsel⟩, rfl⟩
      have hqp : (q : ℕ).Prime := hPprime _ q.2
      refine ⟨hqp, ?_, hcne⟩
      apply (prime_dvd_cofactor_iff (hσsq i) hqp).mpr
      refine ⟨(prime_dvd_slotProd_iff α sel hqp i).mpr ⟨q.2, hqsel⟩, ?_⟩
      rw [← hqsel]
      exact hqnot
  rw [hset, Finset.prod_image]
  intro q₁ _ q₂ _ h
  exact Subtype.ext h
private theorem cofactor_double_le {k s R W' : ℕ}
    (hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p)
    {α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k}
    (hoffd : ∀ q : {x // x ∈ s.primeFactors}, (α q.1 q.2).1 ≠ (α q.1 q.2).2)
    {u : Fin k → ℕ} (hu : u ∈ kSieveIndex k R W') :
    (∏ q ∈ s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (Prod.fst (α q.1 q.2))),
        (((q : ℕ) : ℝ) - 2)⁻¹)
      * ∏ q ∈ s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (Prod.snd (α q.1 q.2))),
          (((q : ℕ) : ℝ) - 2)⁻¹
      ≤ (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * ∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (((q : ℕ) : ℝ) - 2) := by
  classical
  rw [← Finset.prod_attach s.primeFactors (fun p => (((p : ℝ) - 2)⁻¹) ^ 2),
    Finset.prod_filter, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun q _ => ?_) (fun q _ => ?_)
  · have h1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) - 2 := by
      have := hs3 _ q.2
      have h3 : (3 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    split_ifs <;> positivity
  · have h1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) - 2 := by
      have := hs3 _ q.2
      have h3 : (3 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hc0 : ((q : ℕ) : ℝ) - 2 ≠ 0 := by linarith
    have hnotboth : ¬ ((q : ℕ) ∣ u ((α q.1 q.2).1) ∧ (q : ℕ) ∣ u ((α q.1 q.2).2)) := by
      rintro ⟨ha, hb⟩
      exact hoffd q (prime_dvd_coord_unique hu
        (Nat.prime_of_mem_primeFactors q.2) ha hb)
    by_cases ha : (q : ℕ) ∣ u ((α q.1 q.2).1)
    · have hb : ¬ (q : ℕ) ∣ u ((α q.1 q.2).2) := fun hb => hnotboth ⟨ha, hb⟩
      rw [if_neg (not_not_intro ha), if_pos hb, if_pos (Or.inl ha)]
      rw [one_mul, sq]
      rw [show (((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)
          = (((q : ℕ) : ℝ) - 2)⁻¹ * ((((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)) from by
            ring,
        inv_mul_cancel₀ hc0, mul_one]
    · by_cases hb : (q : ℕ) ∣ u ((α q.1 q.2).2)
      · rw [if_pos ha, if_neg (not_not_intro hb), if_pos (Or.inr hb)]
        rw [mul_one, sq]
        rw [show (((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)
            = (((q : ℕ) : ℝ) - 2)⁻¹ * ((((q : ℕ) : ℝ) - 2)⁻¹ * (((q : ℕ) : ℝ) - 2)) from by
              ring,
          inv_mul_cancel₀ hc0, mul_one]
      · rw [if_pos ha, if_pos hb, if_neg (by tauto), sq, mul_one]
private def chiOf {k s : ℕ} (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (u : Fin k → ℕ) (p : ℕ) (hp : p ∈ s.primeFactors) : Fin 3 :=
  if p ∣ u ((α p hp).1) then 1 else if p ∣ u ((α p hp).2) then 2 else 0
private def chiSet (s : ℕ) : Finset ((p : ℕ) → p ∈ s.primeFactors → Fin 3) :=
  s.primeFactors.pi (fun _ => (Finset.univ : Finset (Fin 3)))
private theorem chiSet_card (s : ℕ) :
    (chiSet s).card = 3 ^ s.primeFactors.card := by
  rw [chiSet, Finset.card_pi]
  simp [Finset.card_univ]
private def chiSlot {k s : ℕ} (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (χ : (p : ℕ) → p ∈ s.primeFactors → Fin 3)
    (q : {x // x ∈ s.primeFactors}) : Fin k :=
  if χ q.1 q.2 = 1 then (α q.1 q.2).1 else (α q.1 q.2).2
private def eDiv {k s : ℕ} (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (χ : (p : ℕ) → p ∈ s.primeFactors → Fin 3) (i : Fin k) : ℕ :=
  ∏ q ∈ s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i), (q : ℕ)
private theorem eDiv_dvd {k s R W' : ℕ}
    {α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k}
    {χ : (p : ℕ) → p ∈ s.primeFactors → Fin 3}
    {u : Fin k → ℕ} (hu : u ∈ kSieveIndex k R W')
    (hχ : chiOf α u = χ) (i : Fin k) : eDiv α χ i ∣ u i := by
  classical
  have husq : Squarefree (u i) := ((mem_kSieveIndex_iff u).mp hu).1 i
  have hupos : 0 < u i := kSieveIndex_coord_pos hu i
  have hall3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hdvd : ∀ q ∈ s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i), (q : ℕ) ∣ u i := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, hq0, hqi⟩ := hq
    have hχq : chiOf α u q.1 q.2 = χ q.1 q.2 := by rw [hχ]
    rcases hall3 (χ q.1 q.2) with h0 | h1 | h2
    · exact absurd h0 hq0
    · rw [h1] at hχq
      simp only [chiOf] at hχq
      split_ifs at hχq with ha hb
      · have hsl : chiSlot α χ q = (α q.1 q.2).1 := by
          simp only [chiSlot]; rw [if_pos h1]
        rw [hsl] at hqi
        rwa [hqi] at ha
      · exact absurd hχq (by decide)
      · exact absurd hχq (by decide)
    · rw [h2] at hχq
      simp only [chiOf] at hχq
      split_ifs at hχq with ha hb
      · exact absurd hχq (by decide)
      · have hsl : chiSlot α χ q = (α q.1 q.2).2 := by
          simp only [chiSlot]; rw [if_neg (by rw [h2]; decide)]
        rw [hsl] at hqi
        rwa [hqi] at hb
      · exact absurd hχq (by decide)
  have himg : eDiv α χ i = ∏ p ∈ (s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)), p := by
    rw [Finset.prod_image (fun q₁ _ q₂ _ h => Subtype.ext h)]
    rfl
  have hsub : (s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)) ⊆ (u i).primeFactors := by
    refine Finset.forall_mem_image.2 fun q hq => ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors q.2, hdvd q hq, hupos.ne'⟩
  calc eDiv α χ i
      = ∏ p ∈ (s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)), p := himg
    _ ∣ ∏ p ∈ (u i).primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
    _ = u i := Nat.prod_primeFactors_of_squarefree husq
private theorem gMult_eDiv_cast {k s : ℕ} (hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (χ : (p : ℕ) → p ∈ s.primeFactors → Fin 3) (i : Fin k) :
    (gMult (eDiv α χ i) : ℝ)
      = ∏ q ∈ s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} =>
            χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i),
          (((q : ℕ) : ℝ) - 2) := by
  classical
  have himg : eDiv α χ i = ∏ p ∈ (s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)), p := by
    rw [Finset.prod_image (fun q₁ _ q₂ _ h => Subtype.ext h)]
    rfl
  have hprimes : ∀ p ∈ (s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)), p.Prime := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_of_mem_primeFactors q.2
  have hpf : (eDiv α χ i).primeFactors
      = (s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0 ∧ chiSlot α χ q = i)).image
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)) := by
    rw [himg]
    exact Nat.primeFactors_prod hprimes
  have h3 : ∀ p ∈ (eDiv α χ i).primeFactors, 3 ≤ p := by
    rw [hpf]
    intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    exact hs3 _ q.2
  rw [gMult_cast h3, hpf,
    Finset.prod_image (fun q₁ _ q₂ _ h => Subtype.ext h)]
private theorem sum_gweight_occ_le (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k)
    {s : ℕ} (hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k) :
    ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * ∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (((q : ℕ) : ℝ) - 2)
      ≤ 3 ^ s.primeFactors.card * Gdiag k R T m := by
  classical
  have hWnn : ∀ v : Fin k → ℕ, 0 ≤ ∏ i ∈ Finset.univ.erase m,
      (fTilde k R T (v i)) ^ 2 / (gMult (v i) : ℝ) :=
    fun v => Finset.prod_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hmaps : ∀ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
      chiOf α u ∈ chiSet s :=
    fun u _ => Finset.mem_pi.mpr fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => chiOf α u) hmaps
    (fun u => (∏ i ∈ Finset.univ.erase m,
        (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
      * ∏ q ∈ s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} =>
            (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
          (((q : ℕ) : ℝ) - 2))]
  have hper : ∀ χ ∈ chiSet s,
      (∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
          (fun u => chiOf α u = χ),
        (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * ∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (((q : ℕ) : ℝ) - 2))
      ≤ Gdiag k R T m := by
    intro χ _
    have hterm : ∀ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
        (fun u => chiOf α u = χ),
        (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * (∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (((q : ℕ) : ℝ) - 2))
        ≤ ∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i / eDiv α χ i)) ^ 2
              / (gMult (u i / eDiv α χ i) : ℝ) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨hu𝒮, hχ⟩ := hu
      rw [Finset.mem_filter] at hu𝒮
      obtain ⟨hu𝒟, hum⟩ := hu𝒮
      have hEdvd : ∀ i, eDiv α χ i ∣ u i := fun i => eDiv_dvd hu𝒟 hχ i
      have hueq : ∀ i, u i = eDiv α χ i * (u i / eDiv α χ i) :=
        fun i => (Nat.mul_div_cancel' (hEdvd i)).symm
      have husq : ∀ i, Squarefree (u i) :=
        fun i => ((mem_kSieveIndex_iff u).mp hu𝒟).1 i
      have hupos : ∀ i, 0 < u i := fun i => kSieveIndex_coord_pos hu𝒟 i
      have hcop : ∀ i, Nat.Coprime (eDiv α χ i) (u i / eDiv α χ i) :=
        fun i => Nat.coprime_of_squarefree_mul (by rw [← hueq i]; exact husq i)
      have hu3 : ∀ i, ∀ n, n ∣ u i → ∀ p ∈ n.primeFactors, 3 ≤ p := by
        intro i n hn p hp
        have hpD := D₀_lt_of_prime_dvd_coord hu𝒟
          (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hn)
        have hk : 1 ≤ k := m.pos
        have h12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
        omega
      have hocc_eq : s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2))
          = s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => χ q.1 q.2 ≠ 0) := by
        apply Finset.filter_congr
        intro q _
        have hχq : chiOf α u q.1 q.2 = χ q.1 q.2 := by rw [hχ]
        simp only [chiOf] at hχq
        constructor
        · intro hor
          by_cases ha : (q : ℕ) ∣ u ((α q.1 q.2).1)
          · rw [if_pos ha] at hχq
            rw [← hχq]; decide
          · have hb : (q : ℕ) ∣ u ((α q.1 q.2).2) := hor.resolve_left ha
            rw [if_neg ha, if_pos hb] at hχq
            rw [← hχq]; decide
        · intro h0
          by_contra hno
          push Not at hno
          rw [if_neg hno.1, if_neg hno.2] at hχq
          exact h0 hχq.symm
      have hocc_regroup : (∏ q ∈ s.primeFactors.attach.filter
            (fun q => χ q.1 q.2 ≠ 0), (((q : ℕ) : ℝ) - 2))
          = ∏ i, (gMult (eDiv α χ i) : ℝ) := by
        rw [← Finset.prod_fiberwise_of_maps_to
          (g := fun q : {x // x ∈ s.primeFactors} => chiSlot α χ q)
          (t := (Finset.univ : Finset (Fin k)))
          (fun q _ => Finset.mem_univ _)
          (fun q : {x // x ∈ s.primeFactors} => (((q : ℕ) : ℝ) - 2))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.filter_filter, gMult_eDiv_cast hs3 α χ i]
      have hEm : eDiv α χ m = 1 := Nat.dvd_one.mp (hum ▸ hEdvd m)
      have hocc_erase : (∏ i, (gMult (eDiv α χ i) : ℝ))
          = ∏ i ∈ Finset.univ.erase m, (gMult (eDiv α χ i) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i => (gMult (eDiv α χ i) : ℝ)) (Finset.mem_univ m), hEm]
        simp [gMult]
      have hstep : ∀ i ∈ Finset.univ.erase m,
          ((fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
              * (gMult (eDiv α χ i) : ℝ)
            ≤ (fTilde k R T (u i / eDiv α χ i)) ^ 2
                / (gMult (u i / eDiv α χ i) : ℝ) := by
        intro i _
        have hddvd : u i / eDiv α χ i ∣ u i := Nat.div_dvd_of_dvd (hEdvd i)
        have hge : (0 : ℝ) < (gMult (eDiv α χ i) : ℝ) := by
          rw [gMult_cast (hu3 i _ (hEdvd i))]
          refine Finset.prod_pos fun p hp => ?_
          have h3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast hu3 i _ (hEdvd i) p hp
          linarith
        have hgd : (0 : ℝ) < (gMult (u i / eDiv α χ i) : ℝ) := by
          rw [gMult_cast (hu3 i _ hddvd)]
          refine Finset.prod_pos fun p hp => ?_
          have h3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast hu3 i _ hddvd p hp
          linarith
        have hcast : (gMult (u i) : ℝ)
            = (gMult (eDiv α χ i) : ℝ) * (gMult (u i / eDiv α χ i) : ℝ) := by
          have hgsplit : gMult (u i)
              = gMult (eDiv α χ i) * gMult (u i / eDiv α χ i) := by
            conv_lhs => rw [hueq i]
            exact Salt.Twelve.gMult_mul_coprime (hcop i)
          rw [hgsplit, Nat.cast_mul]
        have hfsq : (fTilde k R T (u i)) ^ 2
            ≤ (fTilde k R T (u i / eDiv α χ i)) ^ 2 :=
          pow_le_pow_left₀ (fTilde_nonneg k R T _ hR)
            (fTilde_anti k R T hR _ _ (hupos i) hddvd) 2
        have halg : (fTilde k R T (u i)) ^ 2
              / ((gMult (eDiv α χ i) : ℝ) * (gMult (u i / eDiv α χ i) : ℝ))
              * (gMult (eDiv α χ i) : ℝ)
            = (fTilde k R T (u i)) ^ 2 / (gMult (u i / eDiv α χ i) : ℝ) := by
          field_simp
        rw [hcast, halg]
        exact div_le_div₀ (sq_nonneg _) hfsq hgd (le_refl _)
      calc (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
            * (∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 2))
          = ∏ i ∈ Finset.univ.erase m,
              (((fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
                * (gMult (eDiv α χ i) : ℝ)) := by
            rw [hocc_eq, hocc_regroup, hocc_erase, ← Finset.prod_mul_distrib]
        _ ≤ ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i / eDiv α χ i)) ^ 2
                / (gMult (u i / eDiv α χ i) : ℝ) :=
            Finset.prod_le_prod (fun i _ => mul_nonneg
              (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)) hstep
    have hinj : ∀ x ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
        (fun u => chiOf α u = χ),
        ∀ y ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
        (fun u => chiOf α u = χ),
        (fun i => x i / eDiv α χ i) = (fun i => y i / eDiv α χ i) → x = y := by
      intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      have hx𝒟 : x ∈ kSieveIndex k R (W k) := (Finset.mem_filter.mp hx.1).1
      have hy𝒟 : y ∈ kSieveIndex k R (W k) := (Finset.mem_filter.mp hy.1).1
      funext i
      have h1 : x i = eDiv α χ i * (x i / eDiv α χ i) :=
        (Nat.mul_div_cancel' (eDiv_dvd hx𝒟 hx.2 i)).symm
      have h2 : y i = eDiv α χ i * (y i / eDiv α χ i) :=
        (Nat.mul_div_cancel' (eDiv_dvd hy𝒟 hy.2 i)).symm
      rw [h1, h2, congrFun hxy i]
    have hsub : (((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
          (fun u => chiOf α u = χ)).image (fun u i => u i / eDiv α χ i)
        ⊆ (kSieveIndex k R (W k)).filter (fun u => u m = 1) := by
      refine Finset.forall_mem_image.2 fun u hu => ?_
      rw [Finset.mem_filter] at hu
      obtain ⟨hu𝒮, hχu⟩ := hu
      rw [Finset.mem_filter] at hu𝒮
      obtain ⟨hu𝒟, hum⟩ := hu𝒮
      rw [Finset.mem_filter]
      refine ⟨mem_kSieveIndex_of_dvd hu𝒟
        (fun i => Nat.div_dvd_of_dvd (eDiv_dvd hu𝒟 hχu i)), ?_⟩
      have hEm : eDiv α χ m = 1 :=
        Nat.dvd_one.mp (hum ▸ eDiv_dvd hu𝒟 hχu m)
      simp [hEm, hum]
    calc (∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
            (fun u => chiOf α u = χ),
          (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 2))
        ≤ ∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
            (fun u => chiOf α u = χ),
            ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i / eDiv α χ i)) ^ 2
                / (gMult (u i / eDiv α χ i) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ∑ d ∈ (((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
            (fun u => chiOf α u = χ)).image (fun u i => u i / eDiv α χ i),
            ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (d i)) ^ 2 / (gMult (d i) : ℝ) :=
          (Finset.sum_image (f := fun d : Fin k → ℕ =>
            ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (d i)) ^ 2 / (gMult (d i) : ℝ)) hinj).symm
      _ ≤ ∑ d ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            ∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (d i)) ^ 2 / (gMult (d i) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hWnn d)
      _ = Gdiag k R T m := rfl
  calc (∑ χ ∈ chiSet s,
        ∑ u ∈ ((kSieveIndex k R (W k)).filter (fun u => u m = 1)).filter
          (fun u => chiOf α u = χ),
        (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * ∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (((q : ℕ) : ℝ) - 2))
      ≤ (chiSet s).card • Gdiag k R T m :=
        Finset.sum_le_card_nsmul _ _ _ hper
    _ = 3 ^ s.primeFactors.card * Gdiag k R T m := by
        rw [chiSet_card, nsmul_eq_mul]
        push_cast
        ring
private theorem s2_side_bound (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k)
    {s : ℕ} (hs : Squarefree s) (hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k)
    (hselm : slotProd s α sel m = 1)
    {u : Fin k → ℕ} (hu : u ∈ kSieveIndex k R (W k)) (hum : u m = 1) :
    |lamPhiContractM k R (W k) m (yTensor k R T)
        (fun i => Nat.lcm (u i) (slotProd s α sel i))|
      ≤ 2 * B1 k R (W k) T
          * ((∏ i ∈ Finset.univ.erase m,
                (fTilde k R T (u i) / (gMult (u i) : ℝ)))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  ¬ (q : ℕ) ∣ u (sel (α q.1 q.2))),
                (((q : ℕ) : ℝ) - 2)⁻¹) := by
  classical
  have hk : 1 ≤ k := m.pos
  have h12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  have hσsq : ∀ i, Squarefree (slotProd s α sel i) :=
    fun i => hs.squarefree_of_dvd (slotProd_dvd hs α sel i)
  have hupos : ∀ i, 0 < u i := fun i => kSieveIndex_coord_pos hu i
  have hvm : (fun i => Nat.lcm (u i) (slotProd s α sel i)) m = 1 := by
    change Nat.lcm (u m) (slotProd s α sel m) = 1
    rw [hum, hselm]
    exact Nat.lcm_self 1
  have hA := lamPhiContractM_abs_le_g k R T m
    (fun i => Nat.lcm (u i) (slotProd s α sel i)) hR hD hvm
  refine le_trans hA (mul_le_mul_of_nonneg_left ?_ (by
    have := B1_nonneg k R (W k) T hR
    linarith))
  have key : ∀ i ∈ Finset.univ.erase m,
      fTilde k R T (Nat.lcm (u i) (slotProd s α sel i))
          / (gMult (Nat.lcm (u i) (slotProd s α sel i)) : ℝ)
        ≤ (fTilde k R T (u i) / (gMult (u i) : ℝ))
            * ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹ := by
    intro i _
    obtain ⟨heq, hcop⟩ := lcm_split (hσsq i) (b := u i)
    have hcdvd : slotProd s α sel i / Nat.gcd (slotProd s α sel i) (u i)
        ∣ slotProd s α sel i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hc3 : ∀ p ∈ (slotProd s α sel i
        / Nat.gcd (slotProd s α sel i) (u i)).primeFactors, 3 ≤ p := by
      intro p hp
      have hpc : p ∣ s := (Nat.dvd_of_mem_primeFactors hp).trans
        (hcdvd.trans (slotProd_dvd hs α sel i))
      exact hs3 p (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hpc, hs.ne_zero⟩)
    have hu3 : ∀ p ∈ (u i).primeFactors, 3 ≤ p := by
      intro p hp
      have := D₀_lt_of_prime_dvd_coord hu (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hgu_pos : (0 : ℝ) < (gMult (u i) : ℝ) := by
      rw [gMult_cast hu3]
      refine Finset.prod_pos fun p hp => ?_
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hu3 p hp
      linarith
    have hgc_pos : (0 : ℝ) < (gMult (slotProd s α sel i
        / Nat.gcd (slotProd s α sel i) (u i)) : ℝ) := by
      rw [gMult_cast hc3]
      refine Finset.prod_pos fun p hp => ?_
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hc3 p hp
      linarith
    have hgsplit : (gMult (Nat.lcm (u i) (slotProd s α sel i)) : ℝ)
        = (gMult (u i) : ℝ) * (gMult (slotProd s α sel i
            / Nat.gcd (slotProd s α sel i) (u i)) : ℝ) := by
      rw [heq, Salt.Twelve.gMult_mul_coprime hcop, Nat.cast_mul]
    have hlcm_pos : 0 < Nat.lcm (u i) (slotProd s α sel i) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hupos i).ne'
        (Squarefree.pos (hσsq i)).ne')
    have hfle : fTilde k R T (Nat.lcm (u i) (slotProd s α sel i))
        ≤ fTilde k R T (u i) :=
      fTilde_anti k R T hR _ _ hlcm_pos (Nat.dvd_lcm_left _ _)
    have hinv : (∏ p ∈ (slotProd s α sel i
          / Nat.gcd (slotProd s α sel i) (u i)).primeFactors, ((p : ℝ) - 2)⁻¹)
        = ((gMult (slotProd s α sel i
            / Nat.gcd (slotProd s α sel i) (u i)) : ℝ))⁻¹ := by
      rw [gMult_cast hc3, Finset.prod_inv_distrib]
    rw [hgsplit]
    calc fTilde k R T (Nat.lcm (u i) (slotProd s α sel i))
          / ((gMult (u i) : ℝ) * (gMult (slotProd s α sel i
              / Nat.gcd (slotProd s α sel i) (u i)) : ℝ))
        ≤ fTilde k R T (u i)
            / ((gMult (u i) : ℝ) * (gMult (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)) : ℝ)) :=
          div_le_div₀ (fTilde_nonneg k R T _ hR) hfle
            (mul_pos hgu_pos hgc_pos) (le_refl _)
      _ = (fTilde k R T (u i) / (gMult (u i) : ℝ))
            * ((gMult (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)) : ℝ))⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ = (fTilde k R T (u i) / (gMult (u i) : ℝ))
            * ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹ := by
          rw [hinv]
  calc (∏ i ∈ Finset.univ.erase m,
        (fTilde k R T (Nat.lcm (u i) (slotProd s α sel i))
          / (gMult (Nat.lcm (u i) (slotProd s α sel i)) : ℝ)))
      ≤ ∏ i ∈ Finset.univ.erase m,
          ((fTilde k R T (u i) / (gMult (u i) : ℝ))
            * ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹) :=
        Finset.prod_le_prod (fun i _ => div_nonneg
          (fTilde_nonneg k R T _ hR) (Nat.cast_nonneg _)) key
    _ = (∏ i ∈ Finset.univ.erase m,
          (fTilde k R T (u i) / (gMult (u i) : ℝ)))
          * ∏ i ∈ Finset.univ.erase m,
              ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹ :=
        Finset.prod_mul_distrib
    _ = (∏ i ∈ Finset.univ.erase m,
          (fTilde k R T (u i) / (gMult (u i) : ℝ)))
          * ∏ q ∈ s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} =>
                ¬ (q : ℕ) ∣ u (sel (α q.1 q.2))),
              (((q : ℕ) : ℝ) - 2)⁻¹ := by
        congr 1
        have hm1 : (∏ p ∈ (slotProd s α sel m
            / Nat.gcd (slotProd s α sel m) (u m)).primeFactors,
            ((p : ℝ) - 2)⁻¹) = 1 := by
          rw [hselm]
          simp
        rw [show (∏ i ∈ Finset.univ.erase m,
              ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹)
            = ∏ i, ∏ p ∈ (slotProd s α sel i
                / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
                ((p : ℝ) - 2)⁻¹ from by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i => ∏ p ∈ (slotProd s α sel i
              / Nat.gcd (slotProd s α sel i) (u i)).primeFactors,
              ((p : ℝ) - 2)⁻¹) (Finset.mem_univ m), hm1, one_mul]]
        exact slot_cofactor_reindex hs α sel u (fun p => ((p : ℝ) - 2)⁻¹)
private theorem s2_term_majorant (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k)
    {s : ℕ} (hs : Squarefree s) (hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p)
    {α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k}
    (hoffd : ∀ q : {x // x ∈ s.primeFactors}, (α q.1 q.2).1 ≠ (α q.1 q.2).2)
    (hσm : slotProd s α Prod.fst m = 1) (hτm : slotProd s α Prod.snd m = 1)
    {u : Fin k → ℕ} (hu : u ∈ kSieveIndex k R (W k)) (hum : u m = 1) :
    (∏ i, (gMult (u i) : ℝ))
        * |lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))|
        * |lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))|
      ≤ 4 * (B1 k R (W k) T) ^ 2
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * ((∏ i ∈ Finset.univ.erase m,
                (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 2)) := by
  classical
  have hk : 1 ≤ k := m.pos
  have h12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  have hgnn : (0 : ℝ) ≤ ∏ i, (gMult (u i) : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hB := B1_nonneg k R (W k) T hR
  have hσ := s2_side_bound k R T m hR hD hs hs3 α Prod.fst hσm hu hum
  have hτ := s2_side_bound k R T m hR hD hs hs3 α Prod.snd hτm hu hum
  have hqnn : ∀ q : {x // x ∈ s.primeFactors}, (0 : ℝ) ≤ (((q : ℕ) : ℝ) - 2)⁻¹ := by
    intro q
    have h3 : (3 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast hs3 _ q.2
    have : (0 : ℝ) ≤ ((q : ℕ) : ℝ) - 2 := by linarith
    positivity
  have hPfnn : (0 : ℝ) ≤ ∏ i ∈ Finset.univ.erase m,
      (fTilde k R T (u i) / (gMult (u i) : ℝ)) :=
    Finset.prod_nonneg fun i _ => div_nonneg
      (fTilde_nonneg k R T _ hR) (Nat.cast_nonneg _)
  have hFσnn : (0 : ℝ) ≤ ∏ q ∈ s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} =>
        ¬ (q : ℕ) ∣ u (Prod.fst (α q.1 q.2))), (((q : ℕ) : ℝ) - 2)⁻¹ :=
    Finset.prod_nonneg fun q _ => hqnn q
  have hFτnn : (0 : ℝ) ≤ ∏ q ∈ s.primeFactors.attach.filter
      (fun q : {x // x ∈ s.primeFactors} =>
        ¬ (q : ℕ) ∣ u (Prod.snd (α q.1 q.2))), (((q : ℕ) : ℝ) - 2)⁻¹ :=
    Finset.prod_nonneg fun q _ => hqnn q
  have hu3 : ∀ i, ∀ p ∈ (u i).primeFactors, 3 ≤ p := by
    intro i p hp
    have := D₀_lt_of_prime_dvd_coord hu (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hgpos : ∀ i, (0 : ℝ) < (gMult (u i) : ℝ) := by
    intro i
    rw [gMult_cast (hu3 i)]
    refine Finset.prod_pos fun p hp => ?_
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hu3 i p hp
    linarith
  have hgm : (∏ i, (gMult (u i) : ℝ))
      = ∏ i ∈ Finset.univ.erase m, (gMult (u i) : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => (gMult (u i) : ℝ)) (Finset.mem_univ m), hum]
    simp [gMult]
  have hcombine : (∏ i ∈ Finset.univ.erase m, (gMult (u i) : ℝ))
        * (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i) / (gMult (u i) : ℝ)))
        * (∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i) / (gMult (u i) : ℝ)))
      = ∏ i ∈ Finset.univ.erase m,
          (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne := (hgpos i).ne'
    field_simp
  calc (∏ i, (gMult (u i) : ℝ))
        * |lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))|
        * |lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))|
      ≤ (∏ i, (gMult (u i) : ℝ))
          * (2 * B1 k R (W k) T
            * ((∏ i ∈ Finset.univ.erase m,
                  (fTilde k R T (u i) / (gMult (u i) : ℝ)))
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} =>
                    ¬ (q : ℕ) ∣ u (Prod.fst (α q.1 q.2))),
                  (((q : ℕ) : ℝ) - 2)⁻¹))
          * (2 * B1 k R (W k) T
            * ((∏ i ∈ Finset.univ.erase m,
                  (fTilde k R T (u i) / (gMult (u i) : ℝ)))
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} =>
                    ¬ (q : ℕ) ∣ u (Prod.snd (α q.1 q.2))),
                  (((q : ℕ) : ℝ) - 2)⁻¹)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hσ hgnn) hτ
          (abs_nonneg _) ?_
        have h2B : (0 : ℝ) ≤ 2 * B1 k R (W k) T := by linarith
        exact mul_nonneg hgnn (mul_nonneg h2B (mul_nonneg hPfnn hFσnn))
    _ = 4 * (B1 k R (W k) T) ^ 2
          * ((∏ i ∈ Finset.univ.erase m, (gMult (u i) : ℝ))
            * (∏ i ∈ Finset.univ.erase m,
                (fTilde k R T (u i) / (gMult (u i) : ℝ)))
            * (∏ i ∈ Finset.univ.erase m,
                (fTilde k R T (u i) / (gMult (u i) : ℝ))))
          * ((∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  ¬ (q : ℕ) ∣ u (Prod.fst (α q.1 q.2))),
                (((q : ℕ) : ℝ) - 2)⁻¹)
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  ¬ (q : ℕ) ∣ u (Prod.snd (α q.1 q.2))),
                (((q : ℕ) : ℝ) - 2)⁻¹) := by
        rw [hgm]
        ring
    _ = 4 * (B1 k R (W k) T) ^ 2
          * (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * ((∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  ¬ (q : ℕ) ∣ u (Prod.fst (α q.1 q.2))),
                (((q : ℕ) : ℝ) - 2)⁻¹)
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  ¬ (q : ℕ) ∣ u (Prod.snd (α q.1 q.2))),
                (((q : ℕ) : ℝ) - 2)⁻¹) := by
        rw [hcombine]
    _ ≤ 4 * (B1 k R (W k) T) ^ 2
          * (∏ i ∈ Finset.univ.erase m,
              (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
          * ((∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 2)) := by
        refine mul_le_mul_of_nonneg_left
          (cofactor_double_le hs3 hoffd hu) ?_
        have hW' : (0 : ℝ) ≤ ∏ i ∈ Finset.univ.erase m,
            (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) :=
          Finset.prod_nonneg fun _ _ =>
            div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        positivity
    _ = 4 * (B1 k R (W k) T) ^ 2
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * ((∏ i ∈ Finset.univ.erase m,
                (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} =>
                  (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 2)) := by
        ring
theorem s2_inner_bound_N (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 12 * k ^ 2 ≤ D₀ k)
    {s : ℕ} (hs : Squarefree s) (hsD : ∀ p ∈ s.primeFactors, D₀ k < p)
    {α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k}
    (hα : α ∈ assignments k s) :
    |∑ u ∈ kSieveIndex k R (W k), (∏ i, (gMult (u i) : ℝ))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))|
      ≤ 3 ^ s.primeFactors.card
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * Ndiag k R T m := by
  classical
  have hk : 1 ≤ k := m.pos
  have h12 : 12 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  have hs3 : ∀ p ∈ s.primeFactors, 3 ≤ p := by
    intro p hp
    have := hsD p hp
    omega
  have hoffd : ∀ q : {x // x ∈ s.primeFactors},
      (α q.1 q.2).1 ≠ (α q.1 q.2).2 := by
    intro q
    have hmem := (Finset.mem_pi.mp hα) q.1 q.2
    rw [Finset.mem_offDiag] at hmem
    exact hmem.2.2
  have hRHS_nn : 0 ≤ 3 ^ s.primeFactors.card
      * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2) * Ndiag k R T m := by
    have h1 := Ndiag_nonneg k R T m
    have h2 : 0 ≤ ∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    positivity
  by_cases hσm : slotProd s α Prod.fst m = 1
  swap
  · have hz : (∑ u ∈ kSieveIndex k R (W k), (∏ i, (gMult (u i) : ℝ))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hVσ : lamPhiContractM k R (W k) m (yTensor k R T)
          (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i)) = 0 := by
        apply lamPhiContractM_eq_zero_of_coord_ne_one
        show Nat.lcm (u m) (slotProd s α Prod.fst m) ≠ 1
        intro h1
        exact hσm (Nat.dvd_one.mp (h1 ▸ Nat.dvd_lcm_right (u m) _))
      rw [hVσ]
      ring
    rw [hz, abs_zero]
    exact hRHS_nn
  by_cases hτm : slotProd s α Prod.snd m = 1
  swap
  · have hz : (∑ u ∈ kSieveIndex k R (W k), (∏ i, (gMult (u i) : ℝ))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hVτ : lamPhiContractM k R (W k) m (yTensor k R T)
          (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i)) = 0 := by
        apply lamPhiContractM_eq_zero_of_coord_ne_one
        show Nat.lcm (u m) (slotProd s α Prod.snd m) ≠ 1
        intro h1
        exact hτm (Nat.dvd_one.mp (h1 ▸ Nat.dvd_lcm_right (u m) _))
      rw [hVτ]
      ring
    rw [hz, abs_zero]
    exact hRHS_nn
  have hzero : ∀ u ∈ kSieveIndex k R (W k), u m ≠ 1 →
      (∏ i, (gMult (u i) : ℝ))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i)) = 0 := by
    intro u _ hum
    have hVσ : lamPhiContractM k R (W k) m (yTensor k R T)
        (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i)) = 0 := by
      apply lamPhiContractM_eq_zero_of_coord_ne_one
      show Nat.lcm (u m) (slotProd s α Prod.fst m) ≠ 1
      intro h1
      exact hum (Nat.dvd_one.mp (h1 ▸ Nat.dvd_lcm_left (u m) _))
    rw [hVσ]
    ring
  have hrestrict : (∑ u ∈ kSieveIndex k R (W k), (∏ i, (gMult (u i) : ℝ))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
        * lamPhiContractM k R (W k) m (yTensor k R T)
            (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i)))
      = ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∏ i, (gMult (u i) : ℝ))
            * lamPhiContractM k R (W k) m (yTensor k R T)
                (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            * lamPhiContractM k R (W k) m (yTensor k R T)
                (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i)) := by
    symm
    refine Finset.sum_filter_of_ne fun u hu hne => ?_
    by_contra hum
    exact hne (hzero u hu hum)
  rw [hrestrict]
  calc |∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∏ i, (gMult (u i) : ℝ))
          * lamPhiContractM k R (W k) m (yTensor k R T)
              (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
          * lamPhiContractM k R (W k) m (yTensor k R T)
              (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))|
      ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          |(∏ i, (gMult (u i) : ℝ))
            * lamPhiContractM k R (W k) m (yTensor k R T)
                (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            * lamPhiContractM k R (W k) m (yTensor k R T)
                (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          4 * (B1 k R (W k) T) ^ 2
            * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
            * ((∏ i ∈ Finset.univ.erase m,
                  (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} =>
                    (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                  (((q : ℕ) : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_filter] at hu
        obtain ⟨hu𝒟, hum⟩ := hu
        have hmaj := s2_term_majorant k R T m hR hD hs hs3 hoffd
          hσm hτm hu𝒟 hum
        refine le_trans (le_of_eq ?_) hmaj
        rw [abs_mul, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg
            (fun (i : Fin k) _ => Nat.cast_nonneg (gMult (u i))))]
    _ = 4 * (B1 k R (W k) T) ^ 2
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
              ((∏ i ∈ Finset.univ.erase m,
                  (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ))
                * ∏ q ∈ s.primeFactors.attach.filter
                    (fun q : {x // x ∈ s.primeFactors} =>
                      (q : ℕ) ∣ u ((α q.1 q.2).1) ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                    (((q : ℕ) : ℝ) - 2)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (B1 k R (W k) T) ^ 2
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * (3 ^ s.primeFactors.card * Gdiag k R T m) := by
        refine mul_le_mul_of_nonneg_left
          (sum_gweight_occ_le k R T m hR hD hs3 α) ?_
        have h2 : 0 ≤ ∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2 :=
          Finset.prod_nonneg fun _ _ => sq_nonneg _
        positivity
    _ = 3 ^ s.primeFactors.card
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
          * Ndiag k R T m := by
        simp only [Ndiag]
        ring
theorem s2_collision_le_N (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 24 * k ^ 2 ≤ D₀ k) :
    |s2CollisionForm k R (W k) m (yTensor k R T)|
      ≤ 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * Ndiag k R T m := by
  classical
  have hk : 1 ≤ k := m.pos
  have hD12 : 12 * k ^ 2 ≤ D₀ k := le_trans (by linarith only [sq_nonneg ↑k]) hD
  have h24 : 24 ≤ D₀ k := le_trans (by nlinarith only [hk, (Nat.cast_nonneg _ : 0 ≤ ↑k)]) hD
  set 𝒮 := (kSieveIndex k R (W k)).filter (fun d => d m = 1) with h𝒮
  have hNnn : 0 ≤ Ndiag k R T m := Ndiag_nonneg k R T m
  have hDposN : 0 < D₀ k := by omega
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hDposN
  have hRpos : 0 < R := by omega
  have h1mem : (1 : ℕ) ∈ collisionModuli k R := by
    rw [collisionModuli, Finset.mem_range]
    have := Nat.one_le_pow k R hRpos
    omega
  have hcompat := compat_moebius_expansion_M k R (W k) m (yTensor k R T)
  have herase := Finset.add_sum_erase (collisionModuli k R)
    (fun t => ((μ t : ℤ) : ℝ)
      * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
          (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e else 0))
    h1mem
  have hG1 : (∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
      (if (1 : ℕ) ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e else 0))
      = s2FullFormM k R (W k) m (yTensor k R T) := by
    unfold s2FullFormM
    rw [← h𝒮]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    rw [if_pos (one_dvd _)]
  have hμ1 : ((μ 1 : ℤ) : ℝ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]; norm_num
  have hkey : s2CollisionForm k R (W k) m (yTensor k R T)
      = - ∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
              (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
               else 0) := by
    have hcompat_eq := s2_compat_eq_M k R (W k) m (yTensor k R T)
    simp only [hμ1, one_mul, hG1] at herase
    have e1 : s2CompatFormM k R (W k) m (yTensor k R T)
        = s2FullFormM k R (W k) m (yTensor k R T)
          + ∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
              * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
                  (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
                   else 0) := by
      rw [hcompat, ← h𝒮, ← herase]
    rw [hcompat_eq] at e1
    linarith
  have hbound : ∀ t ∈ (collisionModuli k R).erase 1,
      |((μ t : ℤ) : ℝ)
        * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
            (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e else 0)|
      ≤ (if Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p then
          (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
            * Ndiag k R T m
        else 0) := by
    intro t _
    by_cases hgood : Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p
    · rw [if_pos hgood]
      obtain ⟨hsq, hbig⟩ := hgood
      have hcard : (assignments k t).card
          = (k * k - k) ^ t.primeFactors.card := by
        rw [assignments, Finset.card_pi, Finset.prod_const,
          Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have hinv2_nonneg : 0 ≤ ∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2 :=
        Finset.prod_nonneg fun p _ => sq_nonneg _
      have hinv1_nonneg : 0 ≤ ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 :=
        Finset.prod_nonneg fun p _ => sq_nonneg _
      have hGabs : |∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
          (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e else 0)|
          ≤ ((assignments k t).card : ℝ)
              * ((3 : ℝ) ^ t.primeFactors.card
                * (∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                * Ndiag k R T m) := by
        have hICE := inner_collision_expand_M k R (W k) m (yTensor k R T) hsq
        rw [← h𝒮] at hICE
        rw [hICE]
        calc |∑ α ∈ assignments k t,
              ∑ d ∈ 𝒮.filter (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
                ∑ e ∈ 𝒮.filter (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
                  s2Summand k R (W k) (yTensor k R T) d e|
            ≤ ∑ α ∈ assignments k t,
                |∑ d ∈ 𝒮.filter (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
                  ∑ e ∈ 𝒮.filter (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
                    s2Summand k R (W k) (yTensor k R T) d e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α ∈ assignments k t,
                ((3 : ℝ) ^ t.primeFactors.card
                  * (∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                  * Ndiag k R T m) := by
              apply Finset.sum_le_sum
              intro α hα
              have hIE := inner_exact_S2 k R (W k) m (yTensor k R T)
                (slotProd t α Prod.fst) (slotProd t α Prod.snd)
              rw [← h𝒮] at hIE
              rw [hIE]
              exact s2_inner_bound_N k R T m hR hD12 hsq hbig hα
          _ = ((assignments k t).card : ℝ)
                * ((3 : ℝ) ^ t.primeFactors.card
                  * (∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                  * Ndiag k R T m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hfold : ((assignments k t).card : ℝ) * (3 : ℝ) ^ t.primeFactors.card
            * ∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2
          ≤ (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 := by
        rw [hcard]
        push_cast
        rw [← mul_pow, ← Finset.prod_const
          (((k * k - k : ℕ) : ℝ) * 3), ← Finset.prod_mul_distrib]
        rw [show (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
              * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
            = ∏ p ∈ t.primeFactors,
                (6 * (k : ℝ) ^ 2 * (((p : ℝ) - 1)⁻¹) ^ 2) from by
          rw [Finset.prod_mul_distrib, Finset.prod_const]]
        have hkkle : ((k * k - k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          have h1 : (k * k - k : ℕ) ≤ k * k := Nat.sub_le _ _
          calc ((k * k - k : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
            _ = (k : ℝ) ^ 2 := by push_cast; ring
        refine Finset.prod_le_prod (fun p _ => ?_) (fun p hp => ?_)
        · positivity
        · have hp24 : 24 < p := by
            have := hbig p hp
            omega
          have hpR : (24 : ℝ) < (p : ℝ) := by exact_mod_cast hp24
          have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have h2sq : (0 : ℝ) < ((p : ℝ) - 2) ^ 2 := by positivity
          have h1sq : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by positivity
          have hkey2 : (((p : ℝ) - 2)⁻¹) ^ 2 ≤ 2 * (((p : ℝ) - 1)⁻¹) ^ 2 := by
            rw [inv_pow, inv_pow, inv_eq_one_div,
              show (2 : ℝ) * (((p : ℝ) - 1) ^ 2)⁻¹ = 2 / ((p : ℝ) - 1) ^ 2 from by
                rw [div_eq_mul_inv],
              div_le_div_iff₀ h2sq h1sq]
            nlinarith only [hpR, (Nat.cast_nonneg _ : 0 ≤ ↑p)]
          have hkk_nn : (0 : ℝ) ≤ ((k * k - k : ℕ) : ℝ) * 3 := by positivity
          have hkk_le : ((k * k - k : ℕ) : ℝ) * 3 * 2 ≤ 6 * (k : ℝ) ^ 2 := by
            linarith only [hkkle]
          calc ((k * k - k : ℕ) : ℝ) * 3 * (((p : ℝ) - 2)⁻¹) ^ 2
              ≤ ((k * k - k : ℕ) : ℝ) * 3
                  * (2 * (((p : ℝ) - 1)⁻¹) ^ 2) :=
                mul_le_mul_of_nonneg_left hkey2 hkk_nn
            _ = ((k * k - k : ℕ) : ℝ) * 3 * 2 * (((p : ℝ) - 1)⁻¹) ^ 2 := by
                ring
            _ ≤ 6 * (k : ℝ) ^ 2 * (((p : ℝ) - 1)⁻¹) ^ 2 :=
                mul_le_mul_of_nonneg_right hkk_le (sq_nonneg _)
      calc |((μ t : ℤ) : ℝ)
            * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
                (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
                 else 0)|
          ≤ |∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
              (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
               else 0)| := by
            rw [abs_mul]
            have h1 := abs_moebius_real_le_one t
            have h2 := abs_nonneg (∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
                (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
                 else 0))
            nlinarith only [h1, h2]
        _ ≤ ((assignments k t).card : ℝ)
              * ((3 : ℝ) ^ t.primeFactors.card
                * (∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                * Ndiag k R T m) := hGabs
        _ ≤ (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
              * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
              * Ndiag k R T m := by
            calc ((assignments k t).card : ℝ)
                  * ((3 : ℝ) ^ t.primeFactors.card
                    * (∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                    * Ndiag k R T m)
                = (((assignments k t).card : ℝ) * (3 : ℝ) ^ t.primeFactors.card
                    * ∏ p ∈ t.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2)
                    * Ndiag k R T m := by ring
              _ ≤ ((6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
                    * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                    * Ndiag k R T m :=
                  mul_le_mul_of_nonneg_right hfold hNnn
              _ = (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
                    * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                    * Ndiag k R T m := by ring
    · rw [if_neg hgood]
      by_cases hsq : Squarefree t
      · have hsmall : ∃ p ∈ t.primeFactors, ¬ D₀ k < p := by
          by_contra hall
          push Not at hall
          exact hgood ⟨hsq, hall⟩
        obtain ⟨p, hp, hple⟩ := hsmall
        have hzero := inner_collision_zero_M k R m (yTensor k R T)
          (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) (not_lt.mp hple)
        rw [← h𝒮] at hzero
        rw [hzero, mul_zero, abs_zero]
      · have hμ0 : ((μ t : ℤ) : ℝ) = 0 := by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          norm_num
        rw [hμ0, zero_mul, abs_zero]
  have htail := euler_tail_L k (R ^ k + 1) (6 * (k : ℝ) ^ 2)
    (by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith only [hkR, (Nat.cast_nonneg _ : 0 ≤ ↑k)])
    (by
      have hcast : ((24 * k ^ 2 : ℕ) : ℝ) ≤ ((D₀ k : ℕ) : ℝ) := by
        exact_mod_cast hD
      push_cast at hcast
      linarith)
  calc |s2CollisionForm k R (W k) m (yTensor k R T)|
      = |∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
              (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
               else 0)| := by
        rw [hkey, abs_neg]
    _ ≤ ∑ t ∈ (collisionModuli k R).erase 1,
          |((μ t : ℤ) : ℝ)
            * ∑ d ∈ 𝒮, ∑ e ∈ 𝒮,
                (if t ∣ cRad d e then s2Summand k R (W k) (yTensor k R T) d e
                 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ (collisionModuli k R).erase 1,
          (if Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p then
            (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
              * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
              * Ndiag k R T m
          else 0) :=
        Finset.sum_le_sum hbound
    _ = ∑ t ∈ (((collisionModuli k R).filter
          (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1),
          (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
            * Ndiag k R T m := by
        rw [← Finset.sum_filter, Finset.filter_erase]
    _ = (∑ t ∈ (((collisionModuli k R).filter
          (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1),
          (6 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
          * Ndiag k R T m := by
        rw [Finset.sum_mul]
    _ ≤ 4 * (6 * (k : ℝ) ^ 2) / (D₀ k : ℝ) * Ndiag k R T m :=
        mul_le_mul_of_nonneg_right htail hNnn
    _ = 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * Ndiag k R T m := by
        ring
theorem s2Compat_ge_N (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 24 * k ^ 2 ≤ D₀ k) :
    s2CompatFormM k R (W k) m (yTensor k R T)
      ≥ s2FullFormM k R (W k) m (yTensor k R T)
        - 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * Ndiag k R T m := by
  have hcompat := s2_compat_eq_M k R (W k) m (yTensor k R T)
  have hcoll := s2_collision_le_N k R T m hR hD
  have hle := le_abs_self (s2CollisionForm k R (W k) m (yTensor k R T))
  rw [hcompat]
  linarith
end Salt.Maynard
end

-- Salt.Maynard.S2Eh
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
noncomputable def Qdiag_m (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
    ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
      lam k R (W k) y d * lam k R (W k) y e
        / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
end Salt.Maynard
end

-- Salt.Maynard.Lemma53Rel
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset ArithmeticFunction
lemma fTilde_le_one (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) (n : ℕ) : fTilde k R T n ≤ 1 := by
  simp only [fTilde]
  split_ifs with hn
  · have hsq : Squarefree n := by
      rw [sqfCop, Finset.mem_filter] at hn; exact hn.2.1
    exact fWt_le_one (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) hR
  · exact zero_le_one
lemma yTensor_nonneg (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) (s : Fin k → ℕ) :
    0 ≤ yTensor k R T s := by
  simp only [yTensor]
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)
  · exact le_rfl
end Salt.Maynard
end

-- Salt.Maynard.S2MainLowerRel
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
lemma yTensor_update_le (k R : ℕ) (T : ℝ) (m : Fin k) (hR : 2 ≤ R)
    (u : Fin k → ℕ) (am : ℕ) :
    yTensor k R T (Function.update u m am)
      ≤ fTilde k R T am * ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) := by
  have hprodeq : (∏ i, fTilde k R T ((Function.update u m am) i))
      = fTilde k R T am * ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => fTilde k R T ((Function.update u m am) i)) (Finset.mem_univ m)]
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [yTensor]
  split_ifs with hmem
  · exact le_of_eq hprodeq
  · exact mul_nonneg (fTilde_nonneg k R T am hR)
      (Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR))
lemma contraction_nonneg (k R : ℕ) (T : ℝ) (m : Fin k) (hR : 2 ≤ R)
    (u : Fin k → ℕ) :
    0 ≤ ∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ) := by
  apply Finset.sum_nonneg
  intro am _
  exact div_nonneg (yTensor_nonneg k R T hR _) (Nat.cast_nonneg _)
end Salt.Maynard
end

-- Salt.Maynard.Endgame
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
theorem s2CompatFormM_ge_Qdiag (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hD : 24 * k ^ 2 ≤ D₀ k) :
    s2CompatFormM k R (W k) m (yTensor k R T)
      ≥ Qdiag_m k R m (yTensor k R T)
        - 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
            * ((B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) := by
  have hge := s2Compat_ge_N k R T m hR hD
  have hfull : s2FullFormM k R (W k) m (yTensor k R T) = Qdiag_m k R m (yTensor k R T) := by
    simp only [s2FullFormM, Qdiag_m, s2Summand]
  have hB2 : (0 : ℝ) ≤ 4 * (B1 k R (W k) T) ^ 2 := by positivity
  have hNdiag : Ndiag k R T m ≤ 8 * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by
    rw [Ndiag]
    calc 4 * (B1 k R (W k) T) ^ 2 * Gdiag k R T m
        ≤ 4 * (B1 k R (W k) T) ^ 2 * (2 * (A1 k R (W k) T) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (Gdiag_le k R T m hR (by omega)) hB2
      _ = 8 * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1) := by ring
  have hcoef : (0 : ℝ) ≤ 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by positivity
  have hmul : 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * Ndiag k R T m
      ≤ 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
          * ((B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) := by
    calc 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * Ndiag k R T m
        ≤ 24 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
            * (8 * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hNdiag hcoef
      _ = 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
            * ((B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) := by ring
  linarith [hge, hfull, hmul]
end Salt.Maynard
end

-- Salt.Maynard.TransferSharp
section
open Finset MeasureTheory intervalIntegral
namespace Salt.Maynard
noncomputable def bParam (k R : ℕ) : ℝ := (k : ℝ) * Real.log k / Real.log R
noncomputable def sF (k R : ℕ) (t : ℝ) : ℝ := 1 + bParam k R * Real.log t
noncomputable def g1F (k R : ℕ) (t : ℝ) : ℝ := (sF k R t)⁻¹
noncomputable def g1D (k R : ℕ) (t : ℝ) : ℝ := -(bParam k R / t) * (sF k R t)⁻¹ ^ 2
noncomputable def G1F (k R : ℕ) (t : ℝ) : ℝ := (bParam k R)⁻¹ * Real.log (sF k R t)
noncomputable def errB1 (_k W : ℕ) : ℝ :=
  (Nat.totient W / W : ℝ) * (Real.log 2 + Real.log W)
noncomputable def errA1 (_k W : ℕ) : ℝ :=
  1 + 8 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1)
lemma bParam_pos {k R : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R) : 0 < bParam k R := by
  have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h2 : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold bParam
  positivity
lemma fWt_eq_g1F (k R r : ℕ) : fWt k R r = g1F k R r := by
  unfold fWt g1F sF bParam uVal
  rw [one_div]
  congr 1
  ring
lemma one_le_sF {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ sF k R t := by
  have h := mul_nonneg hB (Real.log_nonneg ht)
  unfold sF
  linarith
lemma sF_pos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 < sF k R t :=
  lt_of_lt_of_le one_pos (one_le_sF hB ht)
lemma g1F_nonneg {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ g1F k R t := by
  have := sF_pos hB ht
  unfold g1F
  positivity
lemma g1F_le_one {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1F k R t ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sF hB ht)
lemma hasDerivAt_sF (k R : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (sF k R) (bParam k R / t) t := by
  have h := ((Real.hasDerivAt_log ht).const_mul (bParam k R)).const_add 1
  rwa [div_eq_mul_inv]
lemma hasDerivAt_g1F {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (g1F k R) (g1D k R t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB ht).ne'
  have h := (hasDerivAt_sF k R ht0).inv hsne
  have hval : -(bParam k R / t) / sF k R t ^ 2 = g1D k R t := by
    unfold g1D
    rw [div_eq_mul_inv, inv_pow]
  rw [hval] at h
  exact h
lemma hasDerivAt_G1F {k R : ℕ} (hB : 0 < bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (G1F k R) (g1F k R t / t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB.le ht).ne'
  have h := ((Real.hasDerivAt_log hsne).comp t (hasDerivAt_sF k R ht0)).const_mul
    (bParam k R)⁻¹
  have hval : (bParam k R)⁻¹ * ((sF k R t)⁻¹ * (bParam k R / t)) = g1F k R t / t := by
    unfold g1F
    field_simp
  rw [hval] at h
  exact h
lemma continuousOn_sF (k R : ℕ) {s : Set ℝ} (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (sF k R) s :=
  continuousOn_const.add (continuousOn_const.mul (continuousOn_id.log hs))
lemma continuousOn_g1D {k R : ℕ} (hB : 0 ≤ bParam k R) {b : ℝ} :
    ContinuousOn (g1D k R) (Set.Icc 1 b) := by
  have hne0 : ∀ t ∈ Set.Icc (1 : ℝ) b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hsne : ∀ t ∈ Set.Icc (1 : ℝ) b, sF k R t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact (sF_pos hB ht.1).ne'
  exact ((continuousOn_const.div continuousOn_id hne0).neg).mul
    (((continuousOn_sF k R hne0).inv₀ hsne).pow 2)
lemma g1D_nonpos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1D k R t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h : 0 ≤ bParam k R / t * (sF k R t)⁻¹ ^ 2 := by positivity
  unfold g1D
  linarith
theorem byparts_transfer {w w' G : ℝ → ℝ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc a b)) (c₁ c₂ : ℝ) :
    ∫ t in a..b, -w' t * (c₁ * Real.log t - c₂)
      = (c₁ * (G b - w b * Real.log b) + c₂ * w b)
        - (c₁ * (G a - w a * Real.log a) + c₂ * w a) := by
  have hne0 : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => c₁ * (G t - w t * Real.log t) + c₂ * w t)
        (-w' t * (c₁ * Real.log t - c₂)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := hne0 t ht
    have h1 : HasDerivAt (fun t => w t * Real.log t)
        (w' t * Real.log t + w t * t⁻¹) t :=
      (hw t ht).mul (Real.hasDerivAt_log ht0)
    have h2 := (((hG t ht).sub h1).const_mul c₁).add ((hw t ht).const_mul c₂)
    have hval : c₁ * (w t / t - (w' t * Real.log t + w t * t⁻¹)) + c₂ * w' t
        = -w' t * (c₁ * Real.log t - c₂) := by
      rw [div_eq_mul_inv]
      ring
    rwa [hval] at h2
  have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (hw'c.neg).mul
      ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
  exact integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
noncomputable def aW (W r : ℕ) : ℝ :=
  if 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W then 1 / (Nat.totient r : ℝ) else 0
lemma aW_zero (W : ℕ) : aW W 0 = 0 := by simp [aW]
lemma aW_one (W : ℕ) : aW W 1 = 0 := by simp [aW]
lemma sum_mul_aW_eq (W X : ℕ) (hX : 2 ≤ X) (f : ℝ → ℝ) :
    ∑ r ∈ Finset.Icc 0 (X - 1), f r * aW W r
      = (∑ r ∈ sqfCop X W, f r / (Nat.totient r : ℝ)) - f 1 := by
  have hIcc : Finset.Icc 0 (X - 1) = Finset.range X := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have h1mem : 1 ∈ sqfCop X W := by
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, squarefree_one, Nat.coprime_one_left W⟩
  have herase : (Finset.range X).filter
        (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W)
      = (sqfCop X W).erase 1 := by
    ext r
    rw [sqfCop]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, h2, hsq, hcop⟩
      exact ⟨by omega, hlt, hsq, hcop⟩
    · rintro ⟨hne, hlt, hsq, hcop⟩
      have h0 : r ≠ 0 := hsq.ne_zero
      exact ⟨hlt, by omega, hsq, hcop⟩
  have hsum : ∑ r ∈ Finset.range X, f r * aW W r
      = ∑ r ∈ (Finset.range X).filter
          (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W),
            f r / (Nat.totient r : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    simp only [aW]
    split_ifs with h
    · rw [mul_one_div]
    · rw [mul_zero]
  rw [hIcc, hsum, herase, Finset.sum_erase_eq_sub h1mem, Nat.totient_one,
    Nat.cast_one, div_one]
lemma B1_bridge (k R W : ℕ) (T : ℝ) (hX : 2 ≤ R0 k R T) :
    B1 k R W T
      = (∑ r ∈ Finset.Icc 0 (R0 k R T - 1), g1F k R r * aW W r) + 1 := by
  rw [sum_mul_aW_eq W (R0 k R T) hX (g1F k R)]
  have hsum : ∑ r ∈ sqfCop (R0 k R T) W, g1F k R r / (Nat.totient r : ℝ)
      = B1 k R W T := by
    unfold B1
    exact Finset.sum_congr rfl (fun r _ => by rw [← fWt_eq_g1F])
  have h1 : g1F k R (1 : ℝ) = 1 := by
    simp [g1F, sF, Real.log_one]
  rw [hsum, h1]
  ring
lemma sum_aW_eq_phiAtomSum (W n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 0 n, aW W r = phiAtomSum (n + 1) W - 1 := by
  have h := sum_mul_aW_eq W (n + 1) (by omega) (fun _ => (1 : ℝ))
  simp only [one_mul, Nat.add_sub_cancel] at h
  rw [h]
  rfl
lemma sum_aW_floor_lower (W : ℕ) (hW : W ≠ 0) {t : ℝ} (ht : 2 ≤ t) :
    (Nat.totient W / W : ℝ) * Real.log t
        - ((Nat.totient W / W : ℝ) * Real.log W + 1)
      ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  rw [sum_aW_eq_phiAtomSum W ⌊t⌋₊ (by omega)]
  have hlow := phiAtomSum_lower_explicit W hW (⌊t⌋₊ + 1) (by omega)
  have hcast : ((⌊t⌋₊ + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by push_cast; ring
  have hlog : Real.log t ≤ Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    rw [hcast]
    exact Real.log_le_log ht0 (Nat.lt_floor_add_one t).le
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  linarith [hlow, mul_le_mul_of_nonneg_left hlog hφ0]
lemma abel_aW_eq (W N : ℕ) (w w' : ℝ → ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ))) :
    ∑ r ∈ Finset.Icc 0 N, w r * aW W r
      = w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
        - ∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), DifferentiableAt ℝ w t :=
    fun t ht => (hw t ht).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), deriv w t = w' t :=
    fun t ht => (hw t ht).deriv
  have hint : IntegrableOn (deriv w) (Set.Icc 2 (N : ℝ)) := by
    apply (hw'c.integrableOn_compact isCompact_Icc).congr_fun _ measurableSet_Icc
    intro t ht
    exact (hderiv_eq t ht).symm
  have habel := sum_mul_eq_sub_integral_mul₁ (aW W) (aW_zero W) (aW_one W) (N : ℝ)
    hdiff hint
  rw [Nat.floor_natCast] at habel
  rw [habel]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
lemma abel_aW_lower (W N : ℕ) (hN : 2 ≤ N) (w w' G : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ)))
    (hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), w' t ≤ 0)
    (hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
      c₁ * Real.log t - c₂ ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) :
    w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
      + ((c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2))
      ≤ ∑ r ∈ Finset.Icc 0 N, w r * aW W r := by
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heq := abel_aW_eq W N w w' hw hw'c
  have hbp := byparts_transfer (a := 2) (b := (N : ℝ)) one_le_two hle hw hG hw'c c₁ c₂
  rw [intervalIntegral.integral_of_le hle] at hbp
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hint1 : IntegrableOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.Ioc 2 (N : ℝ)) := by
    have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
        (Set.Icc 2 (N : ℝ)) :=
      (hw'c.neg).mul
        ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t => -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)) (Set.Ioc 2 (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc (aW W) (m := 0) (by norm_num)
      (hw'c.integrableOn_compact isCompact_Icc)).mono_set
        Set.Ioc_subset_Icc_self).neg
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -w' t * (c₁ * Real.log t - c₂))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc ?_
    intro t ht
    have hneg : 0 ≤ -w' t := by
      have := hw'neg t (Set.Ioc_subset_Icc_self ht)
      linarith
    linarith [mul_le_mul_of_nonneg_left (hΦ t ht) hneg]
  rw [MeasureTheory.integral_neg] at hmono
  have hfinal : (c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2)
      ≤ -∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
    rw [← hbp]
    exact hmono
  rw [heq]
  linarith [hfinal]
lemma inv_mul_log_sF_two_le {k R : ℕ} (hB : 0 < bParam k R) :
    (bParam k R)⁻¹ * Real.log (sF k R 2) ≤ Real.log 2 := by
  have hs2pos : (0 : ℝ) < sF k R 2 := sF_pos hB.le one_le_two
  have h1 : Real.log (sF k R 2) ≤ bParam k R * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos hs2pos
    have h2 : sF k R 2 - 1 = bParam k R * Real.log 2 := by
      unfold sF
      ring
    linarith
  calc (bParam k R)⁻¹ * Real.log (sF k R 2)
      ≤ (bParam k R)⁻¹ * (bParam k R * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB.le)
    _ = Real.log 2 := by field_simp
theorem B1_lower_sharp (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (_hT : 1 ≤ T) (hX : 4 ≤ R0 k R T) :
    (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * Real.log (1 + bParam k R * Real.log (R0 k R T - 1))
      - errB1 k W ≤ B1 k R W T := by
  have hB : 0 < bParam k R := bParam_pos (by omega) hR
  have hB0 : 0 ≤ bParam k R := hB.le
  have hN2 : 2 ≤ R0 k R T - 1 := by omega
  have hNr : (2 : ℝ) ≤ ((R0 k R T - 1 : ℕ) : ℝ) := by exact_mod_cast hN2
  have hcastN : ((R0 k R T - 1 : ℕ) : ℝ) = (R0 k R T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hcastN, B1_bridge k R W T (by omega)]
  have hw : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (g1F k R) (g1D k R t) t :=
    fun t ht => hasDerivAt_g1F hB0 (le_trans one_le_two ht.1)
  have hG : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (G1F k R) (g1F k R t / t) t :=
    fun t ht => hasDerivAt_G1F hB (le_trans one_le_two ht.1)
  have hw'c : ContinuousOn (g1D k R) (Set.Icc 2 ((R0 k R T - 1 : ℕ) : ℝ)) :=
    (continuousOn_g1D hB0).mono (Set.Icc_subset_Icc_left one_le_two)
  have hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ), g1D k R t ≤ 0 :=
    fun t ht => g1D_nonpos hB0 (le_trans one_le_two ht.1)
  have hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      (Nat.totient W / W : ℝ) * Real.log t
          - ((Nat.totient W / W : ℝ) * Real.log W + 1)
        ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r :=
    fun t ht => sum_aW_floor_lower W hW (le_of_lt ht.1)
  have hcore := abel_aW_lower W (R0 k R T - 1) hN2 (g1F k R) (g1D k R) (G1F k R)
    ((Nat.totient W / W : ℝ)) ((Nat.totient W / W : ℝ) * Real.log W + 1)
    hw hG hw'c hw'neg hΦ
  have hSN := sum_aW_floor_lower W hW (t := ((R0 k R T - 1 : ℕ) : ℝ)) hNr
  rw [Nat.floor_natCast] at hSN
  have hg1N0 : 0 ≤ g1F k R ((R0 k R T - 1 : ℕ) : ℝ) :=
    g1F_nonneg hB0 (by linarith)
  have hbdry := mul_le_mul_of_nonneg_left hSN hg1N0
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  have hg120 : 0 ≤ g1F k R 2 := g1F_nonneg hB0 one_le_two
  have hg121 : g1F k R 2 ≤ 1 := g1F_le_one hB0 one_le_two
  have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hclo0 : 0 ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 := by positivity
  have hclog12 : ((Nat.totient W / W : ℝ) * Real.log W + 1) * g1F k R 2
      ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 :=
    mul_le_of_le_one_right hclo0 hg121
  have hprod0 : 0 ≤ (Nat.totient W / W : ℝ) * (g1F k R 2 * Real.log 2) :=
    mul_nonneg hφ0 (mul_nonneg hg120 hlog2)
  have hs2' := mul_le_mul_of_nonneg_left (inv_mul_log_sF_two_le hB) hφ0
  simp only [G1F, sF] at hcore
  simp only [sF] at hs2'
  simp only [errB1]
  linarith [hcore, hbdry, hs2', hclog12, hprod0]
end Salt.Maynard
end

-- Salt.Maynard.RatioCore
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem B1_ratio_lower (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hbLo : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEB : errB1 k W ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * Real.log k / 18) :
    (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * Real.log k / 18 ≤ B1 k R W T := by
  have hbpos : 0 < bParam k R := bParam_pos (by omega) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hWpos : 0 < W := Nat.pos_of_ne_zero hW
  have hφWpos : (0 : ℝ) < (Nat.totient W / W : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  have hQ0 : 0 ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ :=
    (mul_pos hφWpos (inv_pos.mpr hbpos)).le
  have hsharp := B1_lower_sharp k R W T hW hk hR hT1 hX
  have hk19nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_nonneg hkpos.le _
  have hM : (1 / 9 : ℝ) * Real.log k
      ≤ Real.log (1 + bParam k R * Real.log (R0 k R T - 1)) := by
    have hk19pos : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_pos_of_pos hkpos _
    have hle : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ 1 + bParam k R * Real.log (R0 k R T - 1) := by
      linarith [hbLo]
    have h := Real.log_le_log hk19pos hle
    rwa [Real.log_rpow hkpos] at h
  have hQM := mul_le_mul_of_nonneg_left hM hQ0
  set Q := (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ with hQdef
  set L := Real.log k with hLdef
  set b := B1 k R W T with hbdef
  clear_value Q L b
  linarith only [hsharp, hQM, hEB]
end Salt.Maynard
end

-- Salt.Maynard.FrontierFinal
section
open Finset Filter
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
lemma le_exp_eighth {L : ℝ} (hL : 256 ≤ L) : L ≤ Real.exp (L / 8) := by
  have h16 : L / 16 ≤ Real.exp (L / 16) := by
    have := Real.add_one_le_exp (L / 16); linarith
  have hnn : (0 : ℝ) ≤ L / 16 := by linarith
  have hsq : (L / 16) ^ 2 ≤ (Real.exp (L / 16)) ^ 2 := pow_le_pow_left₀ hnn h16 2
  have hexp2 : (Real.exp (L / 16)) ^ 2 = Real.exp (L / 8) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hLsq : L ≤ (L / 16) ^ 2 := by nlinarith only [hL]
  calc L ≤ (L / 16) ^ 2 := hLsq
    _ ≤ (Real.exp (L / 16)) ^ 2 := hsq
    _ = Real.exp (L / 8) := hexp2
omit [TupleChoice] in
lemma logk_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 256 ≤ Real.log k) :
    Real.log k ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hre : (k : ℝ) ^ ((1 : ℝ) / 8) = Real.exp (Real.log k / 8) := by
    rw [Real.rpow_def_of_pos hkpos]; ring_nf
  rw [hre]; exact le_exp_eighth hlogk
omit [TupleChoice] in
lemma k19_ge_four {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 9 ≤ Real.log k * (1 / 9) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 9) ≤ Real.exp (Real.log k * (1 / 9)) := Real.exp_le_exp.mpr h1
  have h3 : (4 : ℝ) ≤ Real.exp ((300 : ℝ) / 9) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 9); linarith
  linarith
omit [TupleChoice] in
lemma k172_ge_two {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 72 ≤ Real.log k * (1 / 72) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 72) ≤ Real.exp (Real.log k * (1 / 72)) := Real.exp_le_exp.mpr h1
  have h3 : (2 : ℝ) ≤ Real.exp ((300 : ℝ) / 72) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 72); linarith
  linarith
omit [TupleChoice] in
lemma k18_eq_k19_k172 {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ ((1 : ℝ) / 8) = (k : ℝ) ^ ((1 : ℝ) / 9) * (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_add hkpos]; norm_num
omit [TupleChoice] in
lemma k19_add_one_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (k : ℝ) ^ ((1 : ℝ) / 9) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have h9 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := k19_ge_four hk hlogk
  have h72 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := k172_ge_two hk hlogk
  have hsplit := k18_eq_k19_k172 hk
  have h9nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by positivity
  nlinarith only [h9, h72, hsplit]
omit [TupleChoice] in
lemma T_ge_one {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k := by
  have hlogkpos : (0 : ℝ) < Real.log k := by linarith
  rw [le_div_iff₀ hlogkpos, one_mul]
  exact logk_le_k18 hk (by linarith)
omit [TupleChoice] in
lemma five_T_le {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    5 * ((k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) ≤ (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogkpos : (0 : ℝ) < Real.log k := by linarith
  have hk18le : (k : ℝ) ^ ((1 : ℝ) / 8) ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) ^ ((1 : ℝ) / 8) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  rw [← mul_div_assoc, div_le_iff₀ hlogkpos]
  nlinarith only [hlogk, hk18le, hkpos, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
omit [TupleChoice] in
lemma logR_lower (N' : ℕ) (hN' : (2 : ℝ) ^ 30 ≤ (N' : ℝ)) :
    Real.log N' / 6 ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hN']
  have hxpos : (0 : ℝ) < x := by linarith
  set R := ⌊x ^ ((1 : ℝ) / 5)⌋₊ with hR
  have h30 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 30) := by
    have h2 : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) ≤ x ^ ((1 : ℝ) / 30) :=
      Real.rpow_le_rpow (by positivity) hN' (by norm_num)
    have he : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) = 2 := by
      rw [← Real.rpow_natCast 2 30, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  have hsplit : x ^ ((1 : ℝ) / 5) = x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 30) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hx6pos : (0 : ℝ) < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hxpos _
  have hx6ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx1 (by norm_num)
  have hbig : 2 * x ^ ((1 : ℝ) / 6) ≤ x ^ ((1 : ℝ) / 5) := by
    rw [hsplit]; nlinarith only [h30, hx6pos]
  have hfloor : x ^ ((1 : ℝ) / 5) - 1 ≤ (R : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 5)); rw [← hR] at this; linarith
  have hRge : x ^ ((1 : ℝ) / 6) ≤ (R : ℝ) := by linarith only [hfloor, hbig, hx6ge1]
  have hlog := Real.log_le_log hx6pos hRge
  rw [Real.log_rpow hxpos] at hlog
  linarith [hlog]
omit [TupleChoice] in
lemma R_ge_two (N' : ℕ) (hN' : (32 : ℝ) ≤ (N' : ℝ)) :
    2 ≤ ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
  set x := (N' : ℝ) with hx
  have hge : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have h2 : ((32 : ℝ)) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hN' (by norm_num)
    have he : ((32 : ℝ)) ^ ((1 : ℝ) / 5) = 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast 2 5,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  exact Nat.le_floor (by exact_mod_cast hge)
omit [TupleChoice] in
lemma eventually_logR_ge (t : ℝ) :
    ∀ᶠ N' : ℕ in atTop, t ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have htend : Filter.Tendsto (fun N' : ℕ => Real.log (N' : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2 ^ 30 : ℕ)), htend.eventually_ge_atTop (6 * t)]
    with N' h30 hlog
  have hN30 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast h30
  have := logR_lower N' hN30
  linarith [this, hlog]
omit [TupleChoice] in
lemma eventually_rho_logR_ge (k₀ : ℕ) (T t : ℝ) (hρ : 0 < T / (k₀ : ℝ)) :
    ∀ᶠ N' : ℕ in atTop,
      t ≤ T / (k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  filter_upwards [eventually_logR_ge (t / (T / (k₀ : ℝ)))] with N' h
  rw [div_le_iff₀ hρ] at h
  rw [mul_comm]; exact h
lemma eventually_phiW_logR_ge (k₀ : ℕ) (C : ℝ) :
    ∀ᶠ N' : ℕ in atTop,
      C ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
  have hφpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  filter_upwards [eventually_logR_ge (C / (Nat.totient (W k₀) / W k₀ : ℝ))] with N' h
  rw [div_le_iff₀ hφpos] at h
  rw [mul_comm]; exact h
omit [TupleChoice] in
lemma bParam_rho_logR (k₀ R : ℕ) (T : ℝ) (hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀) :
    bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) = (k₀ : ℝ) ^ ((1 : ℝ) / 8) := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogR : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  rw [hT]; unfold bParam; field_simp
omit [TupleChoice] in
lemma R0_ge_four (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    4 ≤ R0 k₀ R T := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hexp : (R : ℝ) ^ (T / (k₀ : ℝ)) = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [Real.rpow_def_of_pos hRpos, mul_comm]
  have h8 : (8 : ℝ) ≤ (R : ℝ) ^ (T / (k₀ : ℝ)) := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (T / (k₀ : ℝ) * Real.log R) := Real.exp_le_exp.mpr hρR
  have h4 : 4 ≤ ⌊(R : ℝ) ^ (T / (k₀ : ℝ))⌋₊ := Nat.le_floor (by push_cast; linarith)
  rwa [R0]
omit [TupleChoice] in
lemma logR0m1_lower (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    T / (k₀ : ℝ) * Real.log R - Real.log 2 ≤ Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set Rρ := (R : ℝ) ^ (T / (k₀ : ℝ)) with hRρ
  have hexp : Rρ = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [hRρ, Real.rpow_def_of_pos hRpos, mul_comm]
  have hRρ8 : (8 : ℝ) ≤ Rρ := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hρR
  have hlogRρ : Real.log Rρ = T / (k₀ : ℝ) * Real.log R := by rw [hexp, Real.log_exp]
  have hR0eq : R0 k₀ R T = ⌊Rρ⌋₊ := by rw [R0, hRρ]
  have hlt := Nat.lt_floor_add_one Rρ
  rw [← hR0eq] at hlt
  have hR0ge : Rρ - 1 ≤ (R0 k₀ R T : ℝ) := by linarith [hlt]
  have hpos : (0 : ℝ) < Rρ / 2 := by linarith
  have hle : Rρ / 2 ≤ (R0 k₀ R T : ℝ) - 1 := by linarith
  have hmono := Real.log_le_log hpos hle
  rw [Real.log_div (by linarith) (by norm_num), hlogRρ] at hmono
  linarith [hmono]
omit [TupleChoice] in
lemma bParam_log2_le (k₀ R : ℕ) (_hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hlogR : (k₀ : ℝ) * Real.log k₀ * Real.log 2 ≤ Real.log R) :
    bParam k₀ R * Real.log 2 ≤ 1 := by
  have hlogR0 : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  unfold bParam
  rw [div_mul_eq_mul_div, div_le_one hlogR0]
  linarith [hlogR]
omit [TupleChoice] in
lemma hbLo_of (k₀ R : ℕ) (T : ℝ) (hk : 3072 ≤ k₀) (hR : 2 ≤ R)
    (hlogk : 300 ≤ Real.log k₀)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R)
    (hblog2 : bParam k₀ R * Real.log 2 ≤ 1) :
    (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hbpos := bParam_pos (show 2 ≤ k₀ by omega) hR
  have hlow := logR0m1_lower k₀ R T hR hρR
  have hmul := mul_le_mul_of_nonneg_left hlow hbpos.le
  have hid := bParam_rho_logR k₀ R T (by omega) hR hT
  have hk18 := k19_add_one_le_k18 (show 0 < k₀ by omega) hlogk
  have hexpand : bParam k₀ R * (T / (k₀ : ℝ) * Real.log R - Real.log 2)
      = bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) - bParam k₀ R * Real.log 2 := by ring
  rw [hexpand, hid] at hmul
  linarith [hmul, hk18, hblog2]
omit [TupleChoice] in
lemma hb4_of (k₀ R : ℕ) (T : ℝ) (hlogk : 300 ≤ Real.log k₀) (hk₀ : 0 < k₀)
    (hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1)) :
    4 ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have := k19_ge_four hk₀ hlogk
  linarith
omit [TupleChoice] in
lemma bParam_inv (k₀ R : ℕ) :
    (bParam k₀ R)⁻¹ = Real.log R / ((k₀ : ℝ) * Real.log k₀) := by
  unfold bParam; rw [inv_div]
lemma hEB_ratio_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 18 * (k₀ : ℝ) * errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ * Real.log k₀ / 18 := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (Nat.totient (W k₀) / W k₀ : ℝ) * (Real.log R / ((k₀ : ℝ) * Real.log k₀))
        * Real.log k₀ / 18
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (18 * (k₀ : ℝ)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
lemma hEA_cheb_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 100 * (k₀ : ℝ) * errA1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errA1 k₀ (W k₀)
      ≤ (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹) * Real.log k₀ := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ)
        * (Real.log R / ((k₀ : ℝ) * Real.log k₀))) * Real.log k₀
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (100 * (k₀ : ℝ)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
lemma hEB_cheb_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 100 * (k₀ : ℝ) * Real.log k₀ * errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errB1 k₀ (W k₀)
      ≤ (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹) := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (1 / 100) * ((Nat.totient (W k₀) / W k₀ : ℝ)
        * (Real.log R / ((k₀ : ℝ) * Real.log k₀)))
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (100 * ((k₀ : ℝ) * Real.log k₀)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
end Salt.Maynard
end

-- Salt.Maynard.Lemma53Tight
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
theorem moebius_sq_one' {n : ℕ} (hn : Squarefree n) :
    ((μ n : ℤ) : ℝ) ^ 2 = 1 := by
  have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
  have hc : ((μ n : ℤ) : ℝ) ^ 2 = (((μ n) ^ 2 : ℤ) : ℝ) := by push_cast; ring
  rw [hc, h]; norm_num
theorem phiSq_tail_tight (k M : ℕ) (hD : 4 ≤ D₀ k) :
    ∑ c ∈ ((Finset.range M).filter
        (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1,
      ((μ c : ℤ) : ℝ) ^ 2 / (Nat.totient c : ℝ) ^ 2
      ≤ 4 / (D₀ k : ℝ) := by
  have hDR : 4 * (1 : ℝ) ≤ (D₀ k : ℝ) := by
    have : (4 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD
    linarith
  have heuler := euler_tail_L k M 1 le_rfl hDR
  rw [show (4 : ℝ) * 1 / (D₀ k : ℝ) = 4 / (D₀ k : ℝ) by ring] at heuler
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun c hc => ?_))) heuler
  rw [Finset.mem_erase, Finset.mem_filter] at hc
  obtain ⟨-, -, hcsq, -⟩ := hc
  have hrhs : (∏ p ∈ c.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2) = ((Nat.totient c : ℝ) ^ 2)⁻¹ := by
    rw [Finset.prod_pow, Finset.prod_inv_distrib, ← totient_squarefree_cast hcsq, inv_pow]
  rw [one_pow, one_mul, hrhs, moebius_sq_one' hcsq, one_div]
theorem phiSq_dvd_ne_tight (k R : ℕ) (hD : 4 ≤ D₀ k)
    (ρ : ℕ) (_hρsq : Squarefree ρ) :
    ∑ x ∈ (Finset.range R).filter
        (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ ρ ∣ x ∧ x ≠ ρ),
      1 / (Nat.totient x : ℝ) ^ 2
      ≤ (1 / (Nat.totient ρ : ℝ) ^ 2) * (4 / (D₀ k : ℝ)) := by
  classical
  set S := (Finset.range R).filter
      (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ ρ ∣ x ∧ x ≠ ρ) with hSdef
  set T := ((Finset.range R).filter
      (fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, D₀ k < p)).erase 1 with hTdef
  have hxmem : ∀ x ∈ S, ρ ∣ x ∧ Squarefree x ∧ x < R
      ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ x ≠ ρ := by
    intro x hx
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨hx.2.2.2.1, hx.2.1, hx.1, hx.2.2.1, hx.2.2.2.2⟩
  have hφfac : ∀ x ∈ S, (Nat.totient x : ℝ) = (Nat.totient ρ : ℝ) * (Nat.totient (x / ρ) : ℝ) := by
    intro x hx
    obtain ⟨hdvd, hxsq, _, _, _⟩ := hxmem x hx
    have hxeq : ρ * (x / ρ) = x := Nat.mul_div_cancel' hdvd
    have hcop : Nat.Coprime ρ (x / ρ) := by
      have hx' : Squarefree (ρ * (x / ρ)) := by rw [hxeq]; exact hxsq
      exact (Nat.squarefree_mul_iff.mp hx').1
    have hh := Nat.totient_mul hcop
    rw [hxeq] at hh
    rw [hh]; push_cast; ring
  have hinj : Set.InjOn (fun x => x / ρ) ↑S := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨hdx, _⟩ := hxmem x hx
    obtain ⟨hdy, _⟩ := hxmem y hy
    have e1 : ρ * (x / ρ) = x := Nat.mul_div_cancel' hdx
    have e2 : ρ * (y / ρ) = y := Nat.mul_div_cancel' hdy
    simp only at hxy
    rw [← e1, ← e2, hxy]
  have himg : S.image (fun x => x / ρ) ⊆ T := by
    refine Finset.forall_mem_image.2 fun x hx => ?_
    obtain ⟨hdvd, hxsq, hxR, hxp, hxne⟩ := hxmem x hx
    have hxeq : ρ * (x / ρ) = x := Nat.mul_div_cancel' hdvd
    have hcdvd : (x / ρ) ∣ x := ⟨ρ, by rw [mul_comm]; exact hxeq.symm⟩
    rw [hTdef, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, lt_of_le_of_lt (Nat.div_le_self x ρ) hxR,
      hxsq.squarefree_of_dvd hcdvd, ?_⟩
    · intro h1
      exact hxne (by rw [← hxeq, h1, mul_one])
    · intro p hp
      exact hxp p (Nat.primeFactors_mono hcdvd hxsq.ne_zero hp)
  calc ∑ x ∈ S, 1 / (Nat.totient x : ℝ) ^ 2
      = ∑ x ∈ S, (1 / (Nat.totient ρ : ℝ) ^ 2) * (1 / (Nat.totient (x / ρ) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [hφfac x hx, mul_pow]
        simp only [one_div, mul_inv]
    _ = (1 / (Nat.totient ρ : ℝ) ^ 2) * ∑ x ∈ S, 1 / (Nat.totient (x / ρ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (1 / (Nat.totient ρ : ℝ) ^ 2)
          * ∑ c ∈ S.image (fun x => x / ρ), 1 / (Nat.totient c : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj]
    _ ≤ (1 / (Nat.totient ρ : ℝ) ^ 2) * ∑ c ∈ T, 1 / (Nat.totient c : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun c _ _ => by positivity)
    _ = (1 / (Nat.totient ρ : ℝ) ^ 2) * ∑ c ∈ T, ((μ c : ℤ) : ℝ) ^ 2 / (Nat.totient c : ℝ) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl (fun c hc => ?_)
        rw [hTdef, Finset.mem_erase, Finset.mem_filter] at hc
        rw [moebius_sq_one' hc.2.2.1]
    _ ≤ (1 / (Nat.totient ρ : ℝ) ^ 2) * (4 / (D₀ k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hTdef]
        exact phiSq_tail_tight k R hD
theorem phiSq_dvd_tight (k R : ℕ) (hD : 4 ≤ D₀ k)
    (ρ : ℕ) (hρsq : Squarefree ρ) (hρp : ∀ p ∈ ρ.primeFactors, D₀ k < p) (hρR : ρ < R) :
    ∑ x ∈ (Finset.range R).filter
        (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ ρ ∣ x),
      1 / (Nat.totient x : ℝ) ^ 2
      ≤ (1 / (Nat.totient ρ : ℝ) ^ 2) * (1 + 4 / (D₀ k : ℝ)) := by
  classical
  set B := (Finset.range R).filter
      (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ ρ ∣ x) with hBdef
  have hρmem : ρ ∈ B := by
    rw [hBdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨hρR, hρsq, hρp, dvd_refl ρ⟩
  have hsplit : ∑ x ∈ B, 1 / (Nat.totient x : ℝ) ^ 2
      = 1 / (Nat.totient ρ : ℝ) ^ 2 + ∑ x ∈ B.erase ρ, 1 / (Nat.totient x : ℝ) ^ 2 :=
    (Finset.add_sum_erase B (fun x => 1 / (Nat.totient x : ℝ) ^ 2) hρmem).symm
  have hBerase : B.erase ρ = (Finset.range R).filter
      (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ ρ ∣ x ∧ x ≠ ρ) := by
    rw [hBdef]
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    tauto
  have htail := phiSq_dvd_ne_tight k R hD ρ hρsq
  rw [← hBerase] at htail
  have hexp : (1 / (Nat.totient ρ : ℝ) ^ 2) * (1 + 4 / (D₀ k : ℝ))
      = 1 / (Nat.totient ρ : ℝ) ^ 2 + (1 / (Nat.totient ρ : ℝ) ^ 2) * (4 / (D₀ k : ℝ)) := by
    ring
  rw [hsplit, hexp]
  linarith [htail]
theorem D0_eq_cube (k : ℕ) (hk : 20 ≤ k) : D₀ k = k ^ 3 := by
  unfold D₀
  exact max_eq_left (H_sup_le_cube k hk)
end Salt.Maynard
end

-- Salt.Maynard.Complete
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [Salt.Maynard.TupleChoice]
omit [Salt.Maynard.TupleChoice] in
theorem sum_inv_prime_sub_one_le_explicit (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
      ≤ Real.log (Real.log n) + 20 := by
  have hmain := sum_inv_prime_le_aux hn
  have hsplit : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
      = (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p)
        + ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit]
  have htail : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 := by
    have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    have hnn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hkk : (k : ℝ) - 1 ≤ k := by linarith
      have := one_div_le_one_div_of_le hk1 hkk
      linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)).trans ?_
    rw [sum_Icc_telescope hn]
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlog2half : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hfrac : 2 * (Real.log 4 + 4) / Real.log 2 ≤ 16 := by
    rw [div_le_iff₀ hlog2pos, hlog4]; nlinarith [hlog2gt]
  have hloglog : -Real.log 2 ≤ Real.log (Real.log 2) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) hlog2half
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h1
    linarith
  have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have haux : (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) + 1 ≤ 20 := by
    linarith [hfrac, hloglog, hlog2le1]
  linarith [hmain, htail, haux]
theorem W_div_totient_le_explicit (k : ℕ) (hD : 2 ≤ D₀ k) :
    (W k : ℝ) / (Nat.totient (W k) : ℝ) ≤ Real.exp 20 * Real.log (D₀ k) := by
  have hWsq : Squarefree (W k) := W_squarefree k
  have hWfac : (W k).primeFactors = (Finset.range (D₀ k + 1)).filter Nat.Prime := by
    change (primorial (D₀ k)).primeFactors = _
    rw [primorial, Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)]
  have hlogD : 0 < Real.log (D₀ k) := Real.log_pos (by exact_mod_cast (by omega : 1 < D₀ k))
  have ratio_eq : (W k : ℝ) / (Nat.totient (W k) : ℝ)
      = ∏ p ∈ (W k).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have hnum : (W k : ℝ) = ∏ p ∈ (W k).primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hWsq]
    rw [hnum, totient_squarefree_cast hWsq, ← Finset.prod_div_distrib]
  have hStepB : ∏ p ∈ (W k).primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ p ∈ (W k).primeFactors, Real.exp (1 / ((p : ℝ) - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply div_nonneg <;> linarith
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hsplit : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
        field_simp; ring
      rw [hsplit]; linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hStepC : ∏ p ∈ (W k).primeFactors, Real.exp (1 / ((p : ℝ) - 1))
      = Real.exp (∑ p ∈ (W k).primeFactors, 1 / ((p : ℝ) - 1)) :=
    (Real.exp_sum _ _).symm
  have hMert : ∑ p ∈ (W k).primeFactors, 1 / ((p : ℝ) - 1)
      ≤ Real.log (Real.log (D₀ k)) + 20 := by
    rw [hWfac]
    exact sum_inv_prime_sub_one_le_explicit (D₀ k) hD
  calc (W k : ℝ) / (Nat.totient (W k) : ℝ)
      = ∏ p ∈ (W k).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := ratio_eq
    _ ≤ ∏ p ∈ (W k).primeFactors, Real.exp (1 / ((p : ℝ) - 1)) := hStepB
    _ = Real.exp (∑ p ∈ (W k).primeFactors, 1 / ((p : ℝ) - 1)) := hStepC
    _ ≤ Real.exp (Real.log (Real.log (D₀ k)) + 20) := Real.exp_le_exp.mpr hMert
    _ = Real.log (D₀ k) * Real.exp 20 := by rw [Real.exp_add, Real.exp_log hlogD]
    _ = Real.exp 20 * Real.log (D₀ k) := mul_comm _ _
noncomputable def rankinK : ℝ := Real.exp 20
omit [Salt.Maynard.TupleChoice] in
lemma rankinK_ge_one : 1 ≤ rankinK := by
  rw [rankinK]; calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
omit [Salt.Maynard.TupleChoice] in
lemma rankinK_nonneg : 0 ≤ rankinK := le_trans zero_le_one rankinK_ge_one
omit [Salt.Maynard.TupleChoice] in
theorem rankinK_bound (Q : ℕ) (hQ : 2 ≤ Q) :
    ∑ q ∈ (Finset.range Q).filter Squarefree, 1 / (Nat.totient q : ℝ)
      ≤ rankinK * Real.log Q := by
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  set SF := (Finset.range Q).filter Squarefree with hSF
  set P := (Finset.range Q).filter Nat.Prime with hP
  have hstep1 : ∑ q ∈ SF, (1 / (Nat.totient q : ℝ))
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac 1 p := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hSF, Finset.mem_filter] at hq
    have h := rankin_term_eq 1 hq.2
    rw [Nat.cast_one, one_pow] at h
    exact h
  rw [hstep1]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2]
  have hsub : SF.image Nat.primeFactors ⊆ P.powerset := by
    refine Finset.forall_mem_image.2 fun q hq => ?_
    rw [hSF, Finset.mem_filter] at hq
    rw [Finset.mem_powerset]
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hqr : q < Q := by have := hq.1; rwa [Finset.mem_range] at this
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq.2.ne_zero
    have hpq : p ≤ q := Nat.le_of_dvd hq0 hpd
    exact ⟨by omega, hpp⟩
  have hprodadd : ∏ p ∈ P, (1 + rFac 1 p)
      = ∑ t ∈ P.powerset, ∏ p ∈ t, rFac 1 p := by
    have h := Finset.prod_add (fun p => rFac 1 p) (fun _ => (1 : ℝ)) P
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  have hnonneg : ∀ t ∈ P.powerset, t ∉ SF.image Nat.primeFactors →
      0 ≤ ∏ p ∈ t, rFac 1 p := by
    intro t ht _
    rw [Finset.mem_powerset] at ht
    refine Finset.prod_nonneg (fun p hp => rFac_nonneg 1 ?_)
    have := ht hp
    rw [hP, Finset.mem_filter] at this
    exact this.2
  have himg : ∑ t ∈ SF.image Nat.primeFactors, (∏ p ∈ t, rFac 1 p)
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac 1 p := Finset.sum_image hinj
  have hstep2 : ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac 1 p
      ≤ ∏ p ∈ P, (1 + rFac 1 p) := by
    rw [hprodadd, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hfacpos : ∀ p ∈ P, 0 < 1 + rFac 1 p := by
    intro p hp
    have hpp : p.Prime := by rw [hP, Finset.mem_filter] at hp; exact hp.2
    have := rFac_nonneg 1 hpp
    linarith
  have hprodpos : 0 < ∏ p ∈ P, (1 + rFac 1 p) := Finset.prod_pos hfacpos
  have hlogprod : Real.log (∏ p ∈ P, (1 + rFac 1 p))
      ≤ Real.log (Real.log Q) + 20 := by
    rw [Real.log_prod (fun p hp => (hfacpos p hp).ne')]
    have h1 : ∑ p ∈ P, Real.log (1 + rFac 1 p) ≤ ∑ p ∈ P, rFac 1 p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      linarith [Real.log_le_sub_one_of_pos (hfacpos p hp)]
    have h2 : ∑ p ∈ P, rFac 1 p = ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_congr rfl (fun p _ => ?_); simp only [rFac]; push_cast; ring
    have h3 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (Real.log Q) + 20 := by
      have hrange : Finset.range Q ⊆ Finset.range (Q + 1) := by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      have hsubP : P ⊆ (Finset.range (Q + 1)).filter Nat.Prime := by
        rw [hP]; exact Finset.filter_subset_filter _ hrange
      have hnn : ∀ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, p ∉ P →
          0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
        intro p hp _
        rw [Finset.mem_filter] at hp
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
        exact div_nonneg (by norm_num) (by linarith)
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubP hnn
        _ ≤ Real.log (Real.log Q) + 20 := sum_inv_prime_sub_one_le_explicit Q hQ
    calc ∑ p ∈ P, Real.log (1 + rFac 1 p)
        ≤ ∑ p ∈ P, rFac 1 p := h1
      _ = ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := h2
      _ ≤ Real.log (Real.log Q) + 20 := h3
  have hRHSeq : Real.exp (Real.log (Real.log Q) + 20)
      = rankinK * Real.log Q := by
    rw [Real.exp_add, Real.exp_log hlogQ, rankinK]; ring
  calc ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac 1 p
      ≤ ∏ p ∈ P, (1 + rFac 1 p) := hstep2
    _ = Real.exp (Real.log (∏ p ∈ P, (1 + rFac 1 p))) := (Real.exp_log hprodpos).symm
    _ ≤ Real.exp (Real.log (Real.log Q) + 20) := Real.exp_le_exp.mpr hlogprod
    _ = rankinK * Real.log Q := hRHSeq
private theorem gr_ratio_mem'' {ρ : ℕ} (hρ : Squarefree ρ)
    (hodd : ∀ p ∈ ρ.primeFactors, 3 ≤ p) :
    0 ≤ (gMult ρ : ℝ) * (ρ : ℝ) / (Nat.totient ρ : ℝ) ^ 2
      ∧ (gMult ρ : ℝ) * (ρ : ℝ) / (Nat.totient ρ : ℝ) ^ 2 ≤ 1 := by
  rw [g_factor_prod hρ hodd]
  refine ⟨Finset.prod_nonneg (fun p hp => ?_),
    Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)⟩
  · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    have h0 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    nlinarith [h0, h1]
  · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    have h0 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    nlinarith [h0, h1]
  · nlinarith [sq_nonneg (((p : ℝ) - 1)⁻¹)]
theorem abs_mainSum_le_K (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (hy1 : ∀ s, |y s| ≤ 1) (hysupp : ∀ s, s ∉ kSieveIndex k R (W k) → y s = 0)
    (r : Fin k → ℕ) (hR : 2 ≤ R) :
    |∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)|
      ≤ rankinK * Real.log R := by
  classical
  have hRankin := rankinK_bound R hR
  have hterm : ∀ am ∈ Finset.range R,
      |y (Function.update r m am) / (Nat.totient am : ℝ)|
        ≤ if Squarefree am then 1 / (Nat.totient am : ℝ) else 0 := by
    intro am _
    by_cases hsf : Squarefree am
    · have hampos : 0 < am := Nat.pos_of_ne_zero hsf.ne_zero
      have hφpos : (0 : ℝ) < (Nat.totient am : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hampos
      rw [if_pos hsf, abs_div, abs_of_nonneg hφpos.le]
      gcongr
      exact hy1 _
    · rw [if_neg hsf]
      have hnotmem : Function.update r m am ∉ kSieveIndex k R (W k) := fun hmem =>
        hsf (by
          have := ((mem_kSieveIndex_iff _).mp hmem).1 m
          rwa [Function.update_self] at this)
      rw [hysupp _ hnotmem, zero_div, abs_zero]
  calc |∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)|
      ≤ ∑ am ∈ Finset.range R, |y (Function.update r m am) / (Nat.totient am : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ am ∈ Finset.range R, (if Squarefree am then 1 / (Nat.totient am : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ am ∈ (Finset.range R).filter Squarefree, 1 / (Nat.totient am : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ ≤ rankinK * Real.log R := hRankin
noncomputable def lemma53KConst : ℝ := rankinK * (2 + 4 * Real.exp 4)
omit [Salt.Maynard.TupleChoice] in
lemma lemma53KConst_nonneg : 0 ≤ lemma53KConst := by
  rw [lemma53KConst]
  have := rankinK_nonneg
  have : (0 : ℝ) ≤ Real.exp 4 := (Real.exp_pos 4).le
  positivity
theorem htail_K (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (hy1 : ∀ s, |y s| ≤ 1) (_hysupp : ∀ s, s ∉ kSieveIndex k R (W k) → y s = 0)
    (r : Fin k → ℕ) (hrm : r m = 1) (hR : 2 ≤ R) (hrsupp : r ∈ kSieveIndex k R (W k))
    (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    |(∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
        * (∑ a ∈ ((kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i)) \
              ((kSieveIndex k R (W k)).filter
                (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i)),
            (y a / ∏ i, (Nat.totient (a i) : ℝ))
              * ∏ i ∈ Finset.univ.erase m,
                  (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))))|
      ≤ (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := by
  classical
  obtain ⟨hsq, hcop, hcopW, hprodR⟩ := (mem_kSieveIndex_iff r).mp hrsupp
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hD12 : 12 ≤ D₀ k := by omega
  have hD4 : 4 ≤ D₀ k := by omega
  have hkD : k ≤ D₀ k := by nlinarith [hD]
  have hD0 : 0 < D₀ k := by omega
  have hD0R : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hD0
  have hD0ne : (D₀ k : ℝ) ≠ 0 := hD0R.ne'
  have hkD0R : (k : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hkD
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hC₁0 : (0 : ℝ) ≤ rankinK := rankinK_nonneg
  have hexp4 : (0 : ℝ) ≤ Real.exp 4 := (Real.exp_pos 4).le
  have hodd : ∀ i, ∀ p ∈ (r i).primeFactors, 3 ≤ p := by
    intro i p hp
    have := D₀_lt_of_prime_dvd_coord hrsupp (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hrp : ∀ i, ∀ p ∈ (r i).primeFactors, D₀ k < p := fun i p hp =>
    D₀_lt_of_prime_dvd_coord hrsupp (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hRankin : ∑ q ∈ (Finset.range R).filter Squarefree, 1 / (Nat.totient q : ℝ)
      ≤ rankinK * Real.log R := rankinK_bound R hR
  set H : Fin k → ℕ → ℝ := fun i x =>
    if i = m then 1 / (Nat.totient x : ℝ) else (r i : ℝ) / (Nat.totient x : ℝ) ^ 2 with hHdef
  have hHnn : ∀ i x, 0 ≤ H i x := by
    intro i x; simp only [hHdef]; split_ifs <;> positivity
  set P : ℝ := ∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ) with hPdef
  set INNER : (Fin k → ℕ) → ℝ := fun a =>
    (y a / ∏ i, (Nat.totient (a i) : ℝ))
      * ∏ i ∈ Finset.univ.erase m,
          (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))) with hINNERdef
  set FG := (kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i) with hFGdef
  set Df := (kSieveIndex k R (W k)).filter
      (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i) with hDfdef
  have hbound : ∀ a ∈ kSieveIndex k R (W k), |INNER a| ≤ ∏ i, H i (a i) := by
    intro a haK
    have hφa : ∀ i, (0 : ℝ) < (Nat.totient (a i) : ℝ) := fun i => by
      exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos haK i)
    have hΦsplit : (∏ i, (Nat.totient (a i) : ℝ))
        = (Nat.totient (a m) : ℝ) * ∏ i ∈ Finset.univ.erase m, (Nat.totient (a i) : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i => (Nat.totient (a i) : ℝ))
        (Finset.mem_univ m)).symm
    have hprodH : (∏ i, H i (a i))
        = (1 / (Nat.totient (a m) : ℝ))
          * ∏ i ∈ Finset.univ.erase m, ((r i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => H i (a i)) (Finset.mem_univ m)]
      congr 1
      · simp only [hHdef]; rw [if_true]
      · exact Finset.prod_congr rfl (fun i hi => by
          simp only [hHdef]; rw [if_neg (Finset.ne_of_mem_erase hi)])
    rw [hprodH]
    simp only [hINNERdef]
    rw [abs_mul, abs_div, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hφa i).le)),
      Finset.abs_prod]
    have hstep2 : ∀ i ∈ Finset.univ.erase m,
        |((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))|
          ≤ (r i : ℝ) / (Nat.totient (a i) : ℝ) := by
      intro i _
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r i : ℝ) / (Nat.totient (a i) : ℝ))]
      have h1 := abs_moebius_real_le_one (a i)
      have h2 : (0 : ℝ) ≤ (r i : ℝ) / (Nat.totient (a i) : ℝ) := by positivity
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - |((μ (a i) : ℤ) : ℝ)|) h2]
    calc |y a| / (∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                |((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))|
        ≤ 1 / (∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m, ((r i : ℝ) / (Nat.totient (a i) : ℝ)) := by
          apply mul_le_mul
          · rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
            calc |y a| * (∏ i, (Nat.totient (a i) : ℝ))⁻¹
                ≤ 1 * (∏ i, (Nat.totient (a i) : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_right (hy1 a) (by positivity)
              _ = (∏ i, (Nat.totient (a i) : ℝ))⁻¹ := one_mul _
          · exact Finset.prod_le_prod (fun i _ => abs_nonneg _) hstep2
          · exact Finset.prod_nonneg (fun i _ => abs_nonneg _)
          · positivity
      _ = (1 / (Nat.totient (a m) : ℝ))
            * ∏ i ∈ Finset.univ.erase m, ((r i : ℝ) / (Nat.totient (a i) : ℝ) ^ 2) := by
          rw [hΦsplit, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
          have hPFne : (∏ i ∈ Finset.univ.erase m, (Nat.totient (a i) : ℝ)) ≠ 0 :=
            (Finset.prod_pos (fun i _ => hφa i)).ne'
          have hφamne : (Nat.totient (a m) : ℝ) ≠ 0 := (hφa m).ne'
          field_simp
  have hjbound : ∀ j ∈ Finset.univ.erase m,
      |P| * ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
              ∏ i, H i (a i)
        ≤ rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4 := by
    intro j hj
    have hfact := tail_factor_le k R j r H hHnn
    set U : Fin k → ℝ := fun i =>
      (r i : ℝ) * (if i = j then (1 / (Nat.totient (r i) : ℝ) ^ 2) * (4 / (D₀ k : ℝ))
        else (1 / (Nat.totient (r i) : ℝ) ^ 2) * (1 + 4 / (D₀ k : ℝ))) with hUdef
    have hUbound : ∀ i ∈ Finset.univ.erase m, (∑ x ∈ tailCoordSet k R r j i, H i x) ≤ U i := by
      intro i hi
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      have hHi : ∀ x, H i x = (r i : ℝ) / (Nat.totient x : ℝ) ^ 2 := by
        intro x; simp only [hHdef]; rw [if_neg him]
      rw [Finset.sum_congr rfl (fun x _ => hHi x)]
      rw [show (∑ x ∈ tailCoordSet k R r j i, (r i : ℝ) / (Nat.totient x : ℝ) ^ 2)
            = (r i : ℝ) * ∑ x ∈ tailCoordSet k R r j i, 1 / (Nat.totient x : ℝ) ^ 2 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by rw [mul_one_div])]
      simp only [hUdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hij : i = j
      · rw [if_pos hij]
        have hset : tailCoordSet k R r j i = (Finset.range R).filter
            (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ r i ∣ x ∧ x ≠ r i) := by
          simp only [tailCoordSet]; apply Finset.filter_congr; intro x _; simp [hij]
        rw [hset]
        exact phiSq_dvd_ne_tight k R hD4 (r i) (hsq i)
      · rw [if_neg hij]
        have hset : tailCoordSet k R r j i = (Finset.range R).filter
            (fun x => Squarefree x ∧ (∀ p ∈ x.primeFactors, D₀ k < p) ∧ r i ∣ x) := by
          simp only [tailCoordSet]; apply Finset.filter_congr; intro x _; simp [hij]
        rw [hset]
        exact phiSq_dvd_tight k R hD4 (r i) (hsq i) (hrp i) (kSieveIndex_coord_lt hrsupp i)
    have hmfac : (∑ x ∈ tailCoordSet k R r j m, H m x) ≤ rankinK * Real.log R := by
      have hHm : ∀ x, H m x = 1 / (Nat.totient x : ℝ) := by
        intro x; simp only [hHdef]; rw [if_true]
      rw [Finset.sum_congr rfl (fun x _ => hHm x)]
      refine le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => by positivity)) hRankin
      intro x hx
      simp only [tailCoordSet, Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hx.1, hx.2.1⟩
    have hPabs : |P| ≤ ∏ i ∈ Finset.univ.erase m, (gMult (r i) : ℝ) := by
      rw [hPdef]
      calc |∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)|
          = ∏ i, |((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ)| := Finset.abs_prod _ _
        _ ≤ ∏ i, (gMult (r i) : ℝ) := by
            refine Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gMult (r i) : ℝ))]
            calc |((μ (r i) : ℤ) : ℝ)| * (gMult (r i) : ℝ)
                ≤ 1 * (gMult (r i) : ℝ) := by
                  apply mul_le_mul_of_nonneg_right (abs_moebius_real_le_one _) (by positivity)
              _ = (gMult (r i) : ℝ) := one_mul _
        _ = ∏ i ∈ Finset.univ.erase m, (gMult (r i) : ℝ) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => (gMult (r i) : ℝ))
              (Finset.mem_univ m), hrm]
            simp [gMult, Nat.primeFactors_one]
    have hprodU : (∏ i, ∑ x ∈ tailCoordSet k R r j i, H i x)
        ≤ (∑ x ∈ tailCoordSet k R r j m, H m x) * ∏ i ∈ Finset.univ.erase m, U i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ x ∈ tailCoordSet k R r j i, H i x)
        (Finset.mem_univ m)]
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun x _ => hHnn m x))
      exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun x _ => hHnn i x)) hUbound
    have hjfac : (gMult (r j) : ℝ) * U j ≤ 4 / (D₀ k : ℝ) := by
      simp only [hUdef]; rw [if_true]
      rw [show (gMult (r j) : ℝ) * ((r j : ℝ)
              * ((1 / (Nat.totient (r j) : ℝ) ^ 2) * (4 / (D₀ k : ℝ))))
            = ((gMult (r j) : ℝ) * (r j : ℝ) / (Nat.totient (r j) : ℝ) ^ 2)
              * (4 / (D₀ k : ℝ)) from by ring]
      calc ((gMult (r j) : ℝ) * (r j : ℝ) / (Nat.totient (r j) : ℝ) ^ 2)
              * (4 / (D₀ k : ℝ))
          ≤ 1 * (4 / (D₀ k : ℝ)) :=
            mul_le_mul_of_nonneg_right (gr_ratio_mem'' (hsq j) (hodd j)).2 (by positivity)
        _ = 4 / (D₀ k : ℝ) := one_mul _
    have hrestfac : ∏ i ∈ (Finset.univ.erase m).erase j, ((gMult (r i) : ℝ) * U i)
        ≤ Real.exp 4 := by
      have hcard : ((Finset.univ.erase m).erase j).card ≤ k := by
        calc ((Finset.univ.erase m).erase j).card
            ≤ (Finset.univ : Finset (Fin k)).card :=
              Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          _ = k := by rw [Finset.card_univ, Fintype.card_fin]
      have hfac_le : (1 : ℝ) + 4 / (D₀ k : ℝ) ≤ Real.exp (4 / (D₀ k : ℝ)) := by
        have h := Real.add_one_le_exp (4 / (D₀ k : ℝ)); linarith
      have hcard_le : (((Finset.univ.erase m).erase j).card : ℝ) * (4 / (D₀ k : ℝ)) ≤ 4 := by
        have h1 : (((Finset.univ.erase m).erase j).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
        calc (((Finset.univ.erase m).erase j).card : ℝ) * (4 / (D₀ k : ℝ))
            ≤ (k : ℝ) * (4 / (D₀ k : ℝ)) := by gcongr
          _ ≤ (D₀ k : ℝ) * (4 / (D₀ k : ℝ)) := by gcongr
          _ = 4 := by field_simp
      calc ∏ i ∈ (Finset.univ.erase m).erase j, ((gMult (r i) : ℝ) * U i)
          ≤ ∏ _i ∈ (Finset.univ.erase m).erase j, (1 + 4 / (D₀ k : ℝ)) := by
            refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
            · have hijne : i ≠ j := Finset.ne_of_mem_erase hi
              simp only [hUdef]; rw [if_neg hijne]; positivity
            · have hijne : i ≠ j := Finset.ne_of_mem_erase hi
              simp only [hUdef]; rw [if_neg hijne]
              rw [show (gMult (r i) : ℝ) * ((r i : ℝ)
                    * ((1 / (Nat.totient (r i) : ℝ) ^ 2) * (1 + 4 / (D₀ k : ℝ))))
                    = ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)
                      * (1 + 4 / (D₀ k : ℝ)) from by ring]
              have hge := (gr_ratio_mem'' (hsq i) (hodd i)).2
              nlinarith [hge, (by positivity : (0:ℝ) ≤ 1 + 4 / (D₀ k : ℝ))]
        _ = (1 + 4 / (D₀ k : ℝ)) ^ ((Finset.univ.erase m).erase j).card := by
            rw [Finset.prod_const]
        _ ≤ (Real.exp (4 / (D₀ k : ℝ))) ^ ((Finset.univ.erase m).erase j).card :=
            pow_le_pow_left₀ (by positivity) hfac_le _
        _ = Real.exp ((((Finset.univ.erase m).erase j).card : ℝ) * (4 / (D₀ k : ℝ))) :=
            (Real.exp_nat_mul (4 / (D₀ k : ℝ)) _).symm
        _ ≤ Real.exp 4 := Real.exp_le_exp.mpr hcard_le
    have hrestnn : (0 : ℝ) ≤ ∏ i ∈ (Finset.univ.erase m).erase j, ((gMult (r i) : ℝ) * U i) := by
      refine Finset.prod_nonneg (fun i hi => ?_)
      have hijne : i ≠ j := Finset.ne_of_mem_erase hi
      simp only [hUdef]; rw [if_neg hijne]; positivity
    calc |P| * ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
              ∏ i, H i (a i)
        ≤ |P| * ∏ i, ∑ x ∈ tailCoordSet k R r j i, H i x :=
          mul_le_mul_of_nonneg_left hfact (abs_nonneg _)
      _ ≤ |P| * ((∑ x ∈ tailCoordSet k R r j m, H m x) * ∏ i ∈ Finset.univ.erase m, U i) :=
          mul_le_mul_of_nonneg_left hprodU (abs_nonneg _)
      _ = (∑ x ∈ tailCoordSet k R r j m, H m x) * (|P| * ∏ i ∈ Finset.univ.erase m, U i) := by ring
      _ ≤ (rankinK * Real.log R) * ((4 / (D₀ k : ℝ)) * Real.exp 4) := by
          refine mul_le_mul hmfac ?_ ?_ (mul_nonneg hC₁0 hlogR)
          · calc |P| * ∏ i ∈ Finset.univ.erase m, U i
                ≤ (∏ i ∈ Finset.univ.erase m, (gMult (r i) : ℝ))
                    * ∏ i ∈ Finset.univ.erase m, U i := by
                  refine mul_le_mul_of_nonneg_right hPabs (Finset.prod_nonneg (fun i _ => ?_))
                  simp only [hUdef]; split_ifs <;> positivity
              _ = ∏ i ∈ Finset.univ.erase m, ((gMult (r i) : ℝ) * U i) :=
                  (Finset.prod_mul_distrib).symm
              _ = ((gMult (r j) : ℝ) * U j)
                    * ∏ i ∈ (Finset.univ.erase m).erase j, ((gMult (r i) : ℝ) * U i) :=
                  (Finset.mul_prod_erase (Finset.univ.erase m)
                    (fun i => (gMult (r i) : ℝ) * U i) hj).symm
              _ ≤ (4 / (D₀ k : ℝ)) * Real.exp 4 :=
                  mul_le_mul hjfac hrestfac hrestnn (by positivity)
          · exact mul_nonneg (abs_nonneg _)
              (Finset.prod_nonneg (fun i _ => by simp only [hUdef]; split_ifs <;> positivity))
      _ = rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4 := by ring
  rw [abs_mul]
  calc |P| * |∑ a ∈ FG \ Df, INNER a|
      ≤ |P| * ∑ a ∈ FG \ Df, |INNER a| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |P| * ∑ a ∈ FG \ Df, ∏ i, H i (a i) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha => ?_)) (abs_nonneg _)
        rw [Finset.mem_sdiff, hFGdef, Finset.mem_filter] at ha
        exact hbound a ha.1.1
    _ ≤ |P| * ∑ j ∈ Finset.univ.erase m,
          ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
            ∏ i, H i (a i) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hunion : ∀ a ∈ FG \ Df, (∏ i, H i (a i))
            ≤ ∑ j ∈ Finset.univ.erase m, (if a j ≠ r j then ∏ i, H i (a i) else 0) := by
          intro a ha
          rw [Finset.mem_sdiff] at ha
          obtain ⟨haFG, haDf⟩ := ha
          rw [hFGdef, Finset.mem_filter] at haFG
          obtain ⟨j, hjmem, hjne⟩ : ∃ j ∈ Finset.univ.erase m, a j ≠ r j := by
            by_contra hcon
            apply haDf
            rw [hDfdef, Finset.mem_filter]
            refine ⟨haFG.1, haFG.2, fun i hi => ?_⟩
            by_contra hne
            exact hcon ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hne⟩
          calc (∏ i, H i (a i)) = if a j ≠ r j then ∏ i, H i (a i) else 0 := by rw [if_pos hjne]
            _ ≤ ∑ j ∈ Finset.univ.erase m, (if a j ≠ r j then ∏ i, H i (a i) else 0) := by
                refine Finset.single_le_sum
                  (f := fun j => if a j ≠ r j then ∏ i, H i (a i) else 0) (fun j _ => ?_) hjmem
                split_ifs
                · exact Finset.prod_nonneg (fun i _ => hHnn i (a i))
                · exact le_refl 0
        calc ∑ a ∈ FG \ Df, ∏ i, H i (a i)
            ≤ ∑ a ∈ FG \ Df, ∑ j ∈ Finset.univ.erase m,
                (if a j ≠ r j then ∏ i, H i (a i) else 0) := Finset.sum_le_sum hunion
          _ = ∑ j ∈ Finset.univ.erase m, ∑ a ∈ FG \ Df,
                (if a j ≠ r j then ∏ i, H i (a i) else 0) := Finset.sum_comm
          _ ≤ ∑ j ∈ Finset.univ.erase m,
                ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
                  ∏ i, H i (a i) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun a _ _ => Finset.prod_nonneg (fun i _ => hHnn i (a i)))
              intro a ha
              rw [Finset.mem_filter, Finset.mem_sdiff, hFGdef, Finset.mem_filter] at ha
              rw [Finset.mem_filter]
              exact ⟨ha.1.1.1, ha.1.1.2, ha.2⟩
    _ = ∑ j ∈ Finset.univ.erase m,
          |P| * ∑ a ∈ (kSieveIndex k R (W k)).filter (fun a => (∀ i, r i ∣ a i) ∧ a j ≠ r j),
            ∏ i, H i (a i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase m, rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4 :=
        Finset.sum_le_sum hjbound
    _ = ((Finset.univ.erase m).card : ℝ)
          * (rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := by
        have hcardle : ((Finset.univ.erase m).card : ℝ) ≤ (k : ℝ) := by
          have : (Finset.univ.erase m).card ≤ k := by
            calc (Finset.univ.erase m).card ≤ (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_le_card (Finset.erase_subset _ _)
              _ = k := by rw [Finset.card_univ, Fintype.card_fin]
          exact_mod_cast this
        have hXnn : (0 : ℝ) ≤ rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4 :=
          mul_nonneg (mul_nonneg (mul_nonneg hC₁0 hlogR) (by positivity)) hexp4
        have heq : (k : ℝ) * (rankinK * Real.log R * (4 / (D₀ k : ℝ)) * Real.exp 4)
            = (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := by
          field_simp
        exact le_trans (mul_le_mul_of_nonneg_right hcardle hXnn) (le_of_eq heq)
theorem lemma53_K (k R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (hy1 : ∀ s, |y s| ≤ 1) (hysupp : ∀ s, s ∉ kSieveIndex k R (W k) → y s = 0)
    (r : Fin k → ℕ) (hrm : r m = 1) (hR : 2 ≤ R) (hrsupp : r ∈ kSieveIndex k R (W k))
    (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    |yM k R (W k) m y r
        - ∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)|
      ≤ (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := by
  classical
  have hSb := abs_mainSum_le_K k R m y hy1 hysupp r hR
  have hTb := htail_K k R m y hy1 hysupp r hrm hR hrsupp hk hD
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hD0R : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by have : 1 ≤ k^2 := Nat.one_le_pow 2 k (by omega); omega
    exact_mod_cast this
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hC₁0 : (0 : ℝ) ≤ rankinK := rankinK_nonneg
  have hexp4 : (0 : ℝ) ≤ Real.exp 4 := (Real.exp_pos 4).le
  have hsub : (kSieveIndex k R (W k)).filter
        (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i)
      ⊆ (kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hlpc : lamPhiContractM k R (W k) m y r
      = (∑ a ∈ (kSieveIndex k R (W k)).filter
            (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i),
          (y a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ))))
        + (∑ a ∈ ((kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i)) \
              ((kSieveIndex k R (W k)).filter
                (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i)),
            (y a / ∏ i, (Nat.totient (a i) : ℝ))
              * ∏ i ∈ Finset.univ.erase m,
                  (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ)))) := by
    rw [lamPhiContractM_collapse k R (W k) m y r hrm, ← Finset.sum_filter, add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hdiff : yM k R (W k) m y r
        - ∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ)
      = ((∏ i ∈ Finset.univ.erase m,
            ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) - 1)
          * (∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ))
        + (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
          * (∑ a ∈ ((kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i)) \
                ((kSieveIndex k R (W k)).filter
                  (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i)),
              (y a / ∏ i, (Nat.totient (a i) : ℝ))
                * ∏ i ∈ Finset.univ.erase m,
                    (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ)))) := by
    rw [show yM k R (W k) m y r
          = (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
            * lamPhiContractM k R (W k) m y r from rfl,
      hlpc, mul_add, stepB_identity k R m y hysupp r hrsupp hrm]
    ring
  rw [hdiff]
  set G := ∏ i ∈ Finset.univ.erase m,
    ((gMult (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2) with hGdef
  set S := ∑ am ∈ Finset.range R, y (Function.update r m am) / (Nat.totient am : ℝ) with hSdef
  set PT := (∏ i, ((μ (r i) : ℤ) : ℝ) * (gMult (r i) : ℝ))
      * (∑ a ∈ ((kSieveIndex k R (W k)).filter (fun a => ∀ i, r i ∣ a i)) \
            ((kSieveIndex k R (W k)).filter
              (fun a => (∀ i, r i ∣ a i) ∧ ∀ i, i ≠ m → a i = r i)),
          (y a / ∏ i, (Nat.totient (a i) : ℝ))
            * ∏ i ∈ Finset.univ.erase m,
                (((μ (a i) : ℤ) : ℝ) * ((r i : ℝ) / (Nat.totient (a i) : ℝ)))) with hPTdef
  have hG : |G - 1| ≤ 2 / (D₀ k : ℝ) := gProd_bound k R hk hD r hrsupp m
  have e2 : |G - 1| * |S| ≤ (2 / (D₀ k : ℝ)) * (rankinK * Real.log R) :=
    mul_le_mul hG hSb (abs_nonneg _) (by positivity)
  have hfinal : (2 / (D₀ k : ℝ)) * (rankinK * Real.log R)
        + (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ)
      ≤ (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := by
    have hnum : 2 * (rankinK * Real.log R)
          + 4 * Real.exp 4 * rankinK * (k : ℝ) * Real.log R
        ≤ (lemma53KConst * (k : ℝ)) * Real.log R := by
      rw [lemma53KConst]
      nlinarith [hC₁0, hlogR, hexp4, hkR, mul_nonneg hC₁0 hlogR,
        mul_nonneg (mul_nonneg hexp4 hC₁0) hlogR]
    have hLHSeq : (2 / (D₀ k : ℝ)) * (rankinK * Real.log R)
          + (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ)
        = (2 * (rankinK * Real.log R)
            + 4 * Real.exp 4 * rankinK * (k : ℝ) * Real.log R) / (D₀ k : ℝ) := by
      field_simp
    rw [hLHSeq]
    gcongr
  calc |(G - 1) * S + PT|
      ≤ |(G - 1) * S| + |PT| := abs_add_le _ _
    _ = |G - 1| * |S| + |PT| := by rw [abs_mul]
    _ ≤ (2 / (D₀ k : ℝ)) * (rankinK * Real.log R)
          + (4 * Real.exp 4 * rankinK * (k : ℝ)) * Real.log R / (D₀ k : ℝ) :=
        add_le_add e2 hTb
    _ ≤ (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ) := hfinal
theorem lemma53_rel_K (k R : ℕ) (T : ℝ) (m : Fin k)
    (v : Fin k → ℕ) (hvm : v m = 1) (hR : 2 ≤ R)
    (hvsupp : v ∈ kSieveIndex k R (W k)) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    |yM k R (W k) m (yTensor k R T) v
        - ∑ am ∈ Finset.range R,
            yTensor k R T (Function.update v m am) / (Nat.totient am : ℝ)|
      ≤ (∏ i ∈ Finset.univ.erase m, fTilde k R T (v i))
          * ((lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ)) := by
  classical
  set P := ∏ i ∈ Finset.univ.erase m, fTilde k R T (v i) with hPdef
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)
  by_cases hP0 : P = 0
  · obtain ⟨i₀, hi₀mem, hi₀0⟩ := Finset.prod_eq_zero_iff.mp hP0
    have hi₀ne : i₀ ≠ m := Finset.ne_of_mem_erase hi₀mem
    have hyM0 : yM k R (W k) m (yTensor k R T) v = 0 := by
      have hV0 : lamPhiContractM k R (W k) m (yTensor k R T) v = 0 := by
        rw [lamPhiContractM_collapse k R (W k) m (yTensor k R T) v hvm]
        apply Finset.sum_eq_zero
        intro a ha
        by_cases hcond : ∀ i, v i ∣ a i
        · rw [if_pos hcond]
          have hya : yTensor k R T a = 0 := by
            simp only [yTensor, if_pos ha]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hpos : 0 < a i₀ :=
              Nat.pos_of_ne_zero (((mem_kSieveIndex_iff a).mp ha).1 i₀).ne_zero
            have hle : fTilde k R T (a i₀) ≤ fTilde k R T (v i₀) :=
              fTilde_anti k R T hR (v i₀) (a i₀) hpos (hcond i₀)
            rw [hi₀0] at hle
            exact le_antisymm hle (fTilde_nonneg k R T _ hR)
          rw [hya]; ring
        · rw [if_neg hcond]
      simp only [yM, hV0, mul_zero]
    have hC0sum : (∑ am ∈ Finset.range R,
        yTensor k R T (Function.update v m am) / (Nat.totient am : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro am _
      have hya : yTensor k R T (Function.update v m am) = 0 := by
        simp only [yTensor]
        split_ifs with hmem
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [Function.update_of_ne hi₀ne]; exact hi₀0
        · rfl
      rw [hya, zero_div]
    rw [hyM0, hC0sum, hP0]; simp
  · have hP : 0 < P := lt_of_le_of_ne hPnn (Ne.symm hP0)
    set z : (Fin k → ℕ) → ℝ :=
      fun a => if (∀ i, v i ∣ a i) then yTensor k R T a / P else 0 with hzdef
    have hza : ∀ a, z a = if (∀ i, v i ∣ a i) then yTensor k R T a / P else 0 :=
      fun a => rfl
    have hy1 : ∀ s, |z s| ≤ 1 := by
      intro s
      rw [hza s]
      split_ifs with hcond
      · rw [abs_div, abs_of_pos hP, div_le_one hP,
          abs_of_nonneg (yTensor_nonneg k R T hR s)]
        simp only [yTensor]
        split_ifs with hmem
        · have hsq : ∀ i, Squarefree (s i) := fun i => ((mem_kSieveIndex_iff s).mp hmem).1 i
          calc ∏ i, fTilde k R T (s i)
              = fTilde k R T (s m) * ∏ i ∈ Finset.univ.erase m, fTilde k R T (s i) :=
                (Finset.mul_prod_erase Finset.univ (fun i => fTilde k R T (s i))
                  (Finset.mem_univ m)).symm
            _ ≤ 1 * ∏ i ∈ Finset.univ.erase m, fTilde k R T (v i) := by
                refine mul_le_mul (fTilde_le_one k R T hR (s m)) ?_
                  (Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)) zero_le_one
                refine Finset.prod_le_prod (fun i _ => fTilde_nonneg k R T _ hR) ?_
                intro i _
                exact fTilde_anti k R T hR (v i) (s i)
                  (Nat.pos_of_ne_zero (hsq i).ne_zero) (hcond i)
            _ = P := by rw [one_mul, hPdef]
        · exact hPnn
      · simp
    have hysupp : ∀ s, s ∉ kSieveIndex k R (W k) → z s = 0 := by
      intro s hs
      rw [hza s]
      split_ifs with hcond
      · rw [show yTensor k R T s = 0 by simp only [yTensor]; rw [if_neg hs], zero_div]
      · rfl
    have hV : lamPhiContractM k R (W k) m z v
        = lamPhiContractM k R (W k) m (yTensor k R T) v / P := by
      rw [lamPhiContractM_collapse k R (W k) m z v hvm,
          lamPhiContractM_collapse k R (W k) m (yTensor k R T) v hvm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hcond : ∀ i, v i ∣ a i
      · rw [if_pos hcond, if_pos hcond, hza a, if_pos hcond]; ring
      · rw [if_neg hcond, if_neg hcond, zero_div]
    have hyM : yM k R (W k) m z v = yM k R (W k) m (yTensor k R T) v / P := by
      simp only [yM]; rw [hV]; ring
    have hContr : (∑ am ∈ Finset.range R, z (Function.update v m am) / (Nat.totient am : ℝ))
        = (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update v m am) / (Nat.totient am : ℝ)) / P := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro am _
      have hcond : ∀ i, v i ∣ (Function.update v m am) i := by
        intro i
        by_cases hi : i = m
        · subst hi; rw [Function.update_self, hvm]; exact one_dvd _
        · rw [Function.update_of_ne hi]
      rw [hza (Function.update v m am), if_pos hcond]; ring
    have hbound := lemma53_K k R m z hy1 hysupp v hvm hR hvsupp hk hD
    rw [hyM, hContr, ← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP] at hbound
    calc |yM k R (W k) m (yTensor k R T) v
            - ∑ am ∈ Finset.range R,
                yTensor k R T (Function.update v m am) / (Nat.totient am : ℝ)|
        ≤ (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ) * P := hbound
      _ = P * ((lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ)) := by ring
private lemma sumFTilde_le_B1'' (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) :
    (∑ am ∈ Finset.range R, fTilde k R T am / (Nat.totient am : ℝ)) ≤ B1 k R (W k) T := by
  classical
  have hfe : ∀ am : ℕ, fTilde k R T am / (Nat.totient am : ℝ)
      = if am ∈ sqfCop (R0 k R T) (W k) then fWt k R am / (Nat.totient am : ℝ) else 0 := by
    intro am
    simp only [fTilde]
    split_ifs <;> simp
  have hrewrite : (∑ am ∈ Finset.range R, fTilde k R T am / (Nat.totient am : ℝ))
      = ∑ am ∈ Finset.range R,
          if am ∈ sqfCop (R0 k R T) (W k) then fWt k R am / (Nat.totient am : ℝ) else 0 :=
    Finset.sum_congr rfl (fun am _ => hfe am)
  rw [hrewrite, ← Finset.sum_filter]
  unfold B1
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro am ham
    rw [Finset.mem_filter] at ham
    exact ham.2
  · intro am ham _
    have hr : 1 ≤ am := by
      rw [sqfCop, Finset.mem_filter] at ham
      exact Nat.one_le_iff_ne_zero.mpr ham.2.1.ne_zero
    exact div_nonneg (fWt_nonneg hr hR) (Nat.cast_nonneg _)
private lemma contraction_le'' (k R : ℕ) (T : ℝ) (m : Fin k) (hR : 2 ≤ R)
    (u : Fin k → ℕ) :
    (∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ))
      ≤ (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i)) * B1 k R (W k) T := by
  set P := ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) with hP
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)
  calc (∑ am ∈ Finset.range R,
          yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ))
      ≤ ∑ am ∈ Finset.range R, (fTilde k R T am * P) / (Nat.totient am : ℝ) := by
        apply Finset.sum_le_sum
        intro am _
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (yTensor_update_le k R T m hR u am)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = P * ∑ am ∈ Finset.range R, fTilde k R T am / (Nat.totient am : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro am _
        rw [mul_comm (fTilde k R T am) P, mul_div_assoc]
    _ ≤ P * B1 k R (W k) T :=
        mul_le_mul_of_nonneg_left (sumFTilde_le_B1'' k R T hR) hPnn
private lemma errbox_le'' (k R : ℕ) (T : ℝ) (m : Fin k) (hR : 2 ≤ R)
    (hD : 12 * k ^ 2 ≤ D₀ k) :
    (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
          * |∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
          / ∏ i, (Nat.totient (u i) : ℝ))
      ≤ B1 k R (W k) T * (2 * (A1 k R (W k) T) ^ (k - 1)) := by
  classical
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k m.pos
  have hD12 : 12 ≤ D₀ k := by omega
  have hB1nn : 0 ≤ B1 k R (W k) T := B1_nonneg k R (W k) T hR
  have hclaimA : ∀ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
      (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
        * |∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
        / ∏ i, (Nat.totient (u i) : ℝ)
      ≤ B1 k R (W k) T
          * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨husupp, hum⟩ := hu
    have hsq : ∀ i, Squarefree (u i) := fun i => ((mem_kSieveIndex_iff u).mp husupp).1 i
    have hodd : ∀ i, ∀ p ∈ (u i).primeFactors, 3 ≤ p := by
      intro i p hp
      have := D₀_lt_of_prime_dvd_coord husupp (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hgpos : ∀ i, 0 < (gMult (u i) : ℝ) := by
      intro i
      have hpos : 0 < gMult (u i) := by
        rw [gMult]; apply Finset.prod_pos; intro p hp; have := hodd i p hp; omega
      exact_mod_cast hpos
    have hφpos : ∀ i, 0 < (Nat.totient (u i) : ℝ) := by
      intro i; exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos husupp i)
    set P := ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) with hPdef
    have hPnn : 0 ≤ P := Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)
    set Φ := ∏ i, (Nat.totient (u i) : ℝ) with hΦdef
    have hΦpos : 0 < Φ := Finset.prod_pos (fun i _ => hφpos i)
    have hbnn := contraction_nonneg k R T m hR u
    have hble := contraction_le'' k R T m hR u
    set b := ∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ) with hbdef
    rw [abs_of_nonneg hbnn]
    have hΦerase : Φ = ∏ i ∈ Finset.univ.erase m, (Nat.totient (u i) : ℝ) := by
      rw [hΦdef, ← Finset.mul_prod_erase Finset.univ
        (fun i => (Nat.totient (u i) : ℝ)) (Finset.mem_univ m), hum]
      simp
    have hP2Φ : P ^ 2 / Φ
        = ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) := by
      rw [hPdef, hΦerase, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    calc P * b / Φ
        = (P / Φ) * b := by ring
      _ ≤ (P / Φ) * (P * B1 k R (W k) T) :=
          mul_le_mul_of_nonneg_left hble (div_nonneg hPnn hΦpos.le)
      _ = B1 k R (W k) T * (P ^ 2 / Φ) := by ring
      _ = B1 k R (W k) T
            * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (Nat.totient (u i) : ℝ) := by
          rw [hP2Φ]
      _ ≤ B1 k R (W k) T
            * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hB1nn
          apply Finset.prod_le_prod
          · intro i _; exact div_nonneg (sq_nonneg _) (hφpos i).le
          · intro i _
            exact div_le_div_of_nonneg_left (sq_nonneg _) (hgpos i)
              (gMult_le_totient (hsq i) (hodd i))
  calc (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
            * |∑ am ∈ Finset.range R,
                yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
            / ∏ i, (Nat.totient (u i) : ℝ))
      ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          B1 k R (W k) T
            * ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) :=
        Finset.sum_le_sum hclaimA
    _ = B1 k R (W k) T
          * ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
              ∏ i ∈ Finset.univ.erase m, (fTilde k R T (u i)) ^ 2 / (gMult (u i) : ℝ) := by
        rw [← Finset.mul_sum]
    _ = B1 k R (W k) T * Gdiag k R T m := by simp only [Gdiag]
    _ ≤ B1 k R (W k) T * (2 * (A1 k R (W k) T) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left (Gdiag_le k R T m hR hD) hB1nn
theorem s2main_lower_rel_K (k R : ℕ) (m : Fin k) (T : ℝ)
    (hR : 2 ≤ R) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    Qdiag_m k R m (yTensor k R T)
      ≥ (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
           (∑ am ∈ Finset.range R,
               yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
             / ∏ i, (Nat.totient (u i) : ℝ))
        - (2 * (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ)) * (B1 k R (W k) T)
            * (2 * (A1 k R (W k) T) ^ (k - 1)) := by
  classical
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hD12 : 12 ≤ D₀ k := by omega
  have hD0pos : 0 < D₀ k := by omega
  have hD0R : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hD0pos
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ R)
  have hlognn : 0 ≤ Real.log R := Real.log_nonneg hR1
  set C := lemma53KConst * (k : ℝ) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]; exact mul_nonneg lemma53KConst_nonneg (Nat.cast_nonneg k)
  have hspec : ∀ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
      |yM k R (W k) m (yTensor k R T) u
          - ∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
        ≤ (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
            * (C * Real.log R / (D₀ k : ℝ)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact lemma53_rel_K k R T m u hu.2 hR hu.1 hk hD
  set K := 2 * C * Real.log R / (D₀ k : ℝ) with hKdef
  have hmain_rel :
      (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          ((∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
              / ∏ i, (Nat.totient (u i) : ℝ)
            - K * ((∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
                    * |∑ am ∈ Finset.range R,
                        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
                    / ∏ i, (Nat.totient (u i) : ℝ))))
        ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R (W k) m (yTensor k R T) u) ^ 2 := by
    apply Finset.sum_le_sum
    intro u hu
    have hmem := hu
    rw [Finset.mem_filter] at hu
    obtain ⟨husupp, hum⟩ := hu
    obtain ⟨hsq, hcop, hcopW, hprodR⟩ := (mem_kSieveIndex_iff u).mp husupp
    have hodd : ∀ i, ∀ p ∈ (u i).primeFactors, 3 ≤ p := by
      intro i p hp
      have := D₀_lt_of_prime_dvd_coord husupp (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hgcoord_pos : ∀ i, 0 < (gMult (u i) : ℝ) := by
      intro i
      have hpos : 0 < gMult (u i) := by
        rw [gMult]; apply Finset.prod_pos; intro p hp; have := hodd i p hp; omega
      exact_mod_cast hpos
    have hφcoord_pos : ∀ i, 0 < (Nat.totient (u i) : ℝ) := by
      intro i; exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos husupp i)
    set V := lamPhiContractM k R (W k) m (yTensor k R T) u with hVdef
    set G := ∏ i, (gMult (u i) : ℝ) with hGdef
    set Φ := ∏ i, (Nat.totient (u i) : ℝ) with hΦdef
    set a := yM k R (W k) m (yTensor k R T) u with hadef
    set b := ∑ am ∈ Finset.range R,
        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ) with hbdef
    set P := ∏ i ∈ Finset.univ.erase m, fTilde k R T (u i) with hPdef
    have hPnn : 0 ≤ P := Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR)
    have hGpos : 0 < G := Finset.prod_pos (fun i _ => hgcoord_pos i)
    have hΦpos : 0 < Φ := Finset.prod_pos (fun i _ => hφcoord_pos i)
    have hGleΦ : G ≤ Φ := by
      apply Finset.prod_le_prod
      · intro i _; exact (hgcoord_pos i).le
      · intro i _; exact gMult_le_totient (hsq i) (hodd i)
    have hμsq : (∏ i, ((μ (u i) : ℤ) : ℝ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro i _
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq i)
      have hc : ((μ (u i) : ℤ) : ℝ) ^ 2 = (((μ (u i)) ^ 2 : ℤ) : ℝ) := by push_cast; ring
      rw [hc, h]; norm_num
    have hyMsq : a ^ 2 = G ^ 2 * V ^ 2 := by
      have hdef : a = (∏ i, ((μ (u i) : ℤ) : ℝ) * (gMult (u i) : ℝ)) * V := rfl
      rw [hdef, mul_pow, Finset.prod_mul_distrib, mul_pow, hμsq, one_mul]
    have herr : |a - b| ≤ P * (C * Real.log R / (D₀ k : ℝ)) := hspec u hmem
    have hsqb : b ^ 2 - 2 * |b| * (P * (C * Real.log R / (D₀ k : ℝ))) ≤ a ^ 2 := by
      have h1b : -(|b| * |a - b|) ≤ b * (a - b) := by
        have := neg_abs_le (b * (a - b)); rwa [abs_mul] at this
      have hstep : b ^ 2 - 2 * |b| * |a - b| ≤ a ^ 2 := by
        nlinarith [sq_nonneg (a - b), h1b]
      have h2b0 : (0 : ℝ) ≤ 2 * |b| := by positivity
      have hmul := mul_le_mul_of_nonneg_left herr h2b0
      linarith [hstep, hmul]
    have heq : b ^ 2 / Φ - K * ((P * |b|) / Φ)
        = (b ^ 2 - 2 * |b| * (P * (C * Real.log R / (D₀ k : ℝ)))) / Φ := by
      rw [sub_div, hKdef]; ring
    have hle1 : (b ^ 2 - 2 * |b| * (P * (C * Real.log R / (D₀ k : ℝ)))) / Φ ≤ a ^ 2 / Φ :=
      (div_le_div_iff_of_pos_right hΦpos).mpr hsqb
    have hle2 : a ^ 2 / Φ ≤ G * V ^ 2 := by
      rw [hyMsq, div_le_iff₀ hΦpos]
      nlinarith [mul_nonneg (mul_nonneg hGpos.le (sq_nonneg V)) (sub_nonneg.mpr hGleΦ)]
    rw [heq]; exact le_trans hle1 hle2
  have hrw' :
      (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
            / ∏ i, (Nat.totient (u i) : ℝ))
        - K * ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
              * |∑ am ∈ Finset.range R,
                  yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
              / ∏ i, (Nat.totient (u i) : ℝ)
      = ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          ((∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
              / ∏ i, (Nat.totient (u i) : ℝ)
            - K * ((∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
                    * |∑ am ∈ Finset.range R,
                        yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
                    / ∏ i, (Nat.totient (u i) : ℝ))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hQ : Qdiag_m k R m (yTensor k R T)
      = ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R (W k) m (yTensor k R T) u) ^ 2 := by
    unfold Qdiag_m
    exact s2_diag_lam_restricted k R (W k) m (yTensor k R T)
  have hE := errbox_le'' k R T m hR hD
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hlognn) hD0R.le
  have hcombine :
      (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∑ am ∈ Finset.range R,
              yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
            / ∏ i, (Nat.totient (u i) : ℝ))
        - K * ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
              * |∑ am ∈ Finset.range R,
                  yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
              / ∏ i, (Nat.totient (u i) : ℝ)
        ≤ ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
            (∏ i, (gMult (u i) : ℝ)) * (lamPhiContractM k R (W k) m (yTensor k R T) u) ^ 2 := by
    rw [hrw']; exact hmain_rel
  rw [ge_iff_le, hQ]
  have hKE :
      K * ∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
          (∏ i ∈ Finset.univ.erase m, fTilde k R T (u i))
            * |∑ am ∈ Finset.range R,
                yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)|
            / ∏ i, (Nat.totient (u i) : ℝ)
        ≤ K * (B1 k R (W k) T * (2 * (A1 k R (W k) T) ^ (k - 1))) :=
    mul_le_mul_of_nonneg_left hE hK0
  have hassoc : K * B1 k R (W k) T * (2 * (A1 k R (W k) T) ^ (k - 1))
      = K * (B1 k R (W k) T * (2 * (A1 k R (W k) T) ^ (k - 1))) := by ring
  rw [hassoc]
  linarith [hcombine, hKE]
theorem s2CompatFormM_ge_cheb_K (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hk : 1 ≤ k) (hD : 24 * k ^ 2 ≤ D₀ k)
    (hcheb : (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ))
      ≥ (1 / 4 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) :
    s2CompatFormM k R (W k) m (yTensor k R T)
      ≥ (1 / 4 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)
        - (4 * (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ))
            * ((B1 k R (W k) T) * (A1 k R (W k) T) ^ (k - 1))
        - 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
            * ((B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)) := by
  have hP2 := s2main_lower_rel_K k R m T hR hk (by omega)
  have h6a := s2CompatFormM_ge_Qdiag k R T m hR hD
  have heq : (2 * (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ)) * (B1 k R (W k) T)
        * (2 * (A1 k R (W k) T) ^ (k - 1))
      = (4 * (lemma53KConst * (k : ℝ)) * Real.log R / (D₀ k : ℝ))
          * ((B1 k R (W k) T) * (A1 k R (W k) T) ^ (k - 1)) := by ring
  rw [heq] at hP2
  linarith [h6a, hP2, hcheb]
theorem s2CompatFormM_ge_sixteenth_K (k R : ℕ) (T : ℝ) (m : Fin k)
    (hR : 2 ≤ R) (hk : 3072 ≤ k) (hD : k ^ 3 ≤ D₀ k)
    (hB1pos : 0 < B1 k R (W k) T) (hA1nn : 0 ≤ A1 k R (W k) T)
    (hcheb : (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∑ am ∈ Finset.range R,
            yTensor k R T (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ))
      ≥ (1 / 4 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1))
    (hreg : 32 * (lemma53KConst * (k : ℝ)) * Real.log R ≤ B1 k R (W k) T * (D₀ k : ℝ)) :
    (1 / 16 : ℝ) * (B1 k R (W k) T) ^ 2 * (A1 k R (W k) T) ^ (k - 1)
      ≤ s2CompatFormM k R (W k) m (yTensor k R T) := by
  have h24 : 24 * k ^ 2 ≤ D₀ k := by
    refine le_trans ?_ hD
    calc 24 * k ^ 2 ≤ k * k ^ 2 := by gcongr; omega
      _ = k ^ 3 := by ring
  have hbound := s2CompatFormM_ge_cheb_K k R T m hR (by omega) h24 hcheb
  have hkpos : 0 < k := by omega
  have hD0pos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := lt_of_lt_of_le (pow_pos hkpos 3) hD
    exact_mod_cast this
  set C := lemma53KConst * (k : ℝ) with hCdef
  set M := (A1 k R (W k) T) ^ (k - 1) with hMdef
  have hM : 0 ≤ M := pow_nonneg hA1nn _
  have hB1M : 0 ≤ B1 k R (W k) T * M := mul_nonneg hB1pos.le hM
  have hB2M : 0 ≤ (B1 k R (W k) T) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have h1 : 4 * C * Real.log R / (D₀ k : ℝ) ≤ B1 k R (W k) T / 8 := by
    rw [div_le_iff₀ hD0pos] at *
    nlinarith [hreg]
  have he1 : 4 * C * Real.log R / (D₀ k : ℝ) * (B1 k R (W k) T * M)
      ≤ 1 / 8 * ((B1 k R (W k) T) ^ 2 * M) := by
    have := mul_le_mul_of_nonneg_right h1 hB1M
    nlinarith [this]
  have h2 : 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hD0pos]
    have hk3 : (k : ℝ) ^ 3 ≤ (D₀ k : ℝ) := by exact_mod_cast hD
    have hkR : (3072 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [hk3, hkR, sq_nonneg (k : ℝ)]
  have he2 : 192 * (k : ℝ) ^ 2 / (D₀ k : ℝ) * ((B1 k R (W k) T) ^ 2 * M)
      ≤ 1 / 16 * ((B1 k R (W k) T) ^ 2 * M) :=
    mul_le_mul_of_nonneg_right h2 hB2M
  nlinarith [hbound, he1, he2]
private lemma exp2_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have hpos := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [he2]; nlinarith [h, hpos]
private lemma exp4_lt_55 : Real.exp 4 < 55 := by
  have h := Real.exp_one_lt_d9
  have hpos := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp2ub : Real.exp 2 < 7.4 := by rw [he2]; nlinarith [h, hpos]
  have hpos2 := Real.exp_pos 2
  rw [he4]; nlinarith [hexp2ub, hpos2]
private lemma A_le_exp60 : 1728 * lemma53KConst * Real.exp 20 ≤ Real.exp 60 := by
  have hexp4 := exp4_lt_55
  have hexp2 := exp2_gt_seven
  have hpos20 := Real.exp_pos 20
  have hexp20 : (383616 : ℝ) ≤ Real.exp 20 := by
    have h : Real.exp 20 = (Real.exp 2) ^ 10 := by
      rw [show (20 : ℝ) = (10 : ℕ) * 2 by norm_num, Real.exp_nat_mul]
    rw [h]
    have h7 : (7 : ℝ) ^ 10 ≤ (Real.exp 2) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hexp2.le 10
    nlinarith [h7]
  have hlk : lemma53KConst = Real.exp 20 * (2 + 4 * Real.exp 4) := by rw [lemma53KConst, rankinK]
  have hexp40 : Real.exp 40 = Real.exp 20 * Real.exp 20 := by rw [← Real.exp_add]; norm_num
  have hexp60 : Real.exp 60 = Real.exp 20 * Real.exp 40 := by rw [← Real.exp_add]; norm_num
  rw [hlk, hexp60, hexp40]
  have h222 : 1728 * (2 + 4 * Real.exp 4) ≤ Real.exp 20 := by nlinarith [hexp4, hexp20]
  nlinarith [h222, hpos20, mul_pos hpos20 hpos20]
omit [Salt.Maynard.TupleChoice] in
theorem k_largeness (k : ℕ) (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    1728 * lemma53KConst * Real.exp 20 * Real.log k ≤ (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set L := Real.log k with hL
  have hLge : (300 : ℝ) ≤ L := hlogk
  have hkexp : (k : ℝ) = Real.exp L := (Real.exp_log hkR).symm
  have hAle : 1728 * lemma53KConst * Real.exp 20 ≤ Real.exp 60 := A_le_exp60
  set u := (L - 60) / 2 with hu
  have hu120 : (120 : ℝ) ≤ u := by rw [hu]; linarith
  have hunn : (0 : ℝ) ≤ 1 + u := by linarith
  have huexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hsq : (Real.exp u) ^ 2 = Real.exp (L - 60) := by
    rw [sq, ← Real.exp_add, hu]; congr 1; ring
  have hexpLm60 : L ≤ Real.exp (L - 60) := by
    have h1 : (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hunn huexp 2
    have h2 : L ≤ (1 + u) ^ 2 := by rw [hu]; nlinarith [hu120]
    rw [← hsq]; linarith [h1, h2]
  have hsplit : Real.exp L = Real.exp 60 * Real.exp (L - 60) := by
    rw [← Real.exp_add]; congr 1; ring
  have hLnn : (0 : ℝ) ≤ L := by linarith
  calc 1728 * lemma53KConst * Real.exp 20 * L
      ≤ Real.exp 60 * Real.exp (L - 60) :=
        mul_le_mul hAle hexpLm60 hLnn (Real.exp_pos 60).le
    _ = Real.exp L := hsplit.symm
    _ = (k : ℝ) := hkexp.symm
theorem regime_discharge (k₀ R : ℕ) (T : ℝ)
    (hk3072 : 3072 ≤ k₀) (hlogk : 300 ≤ Real.log k₀) (hR : 2 ≤ R)
    (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k₀ R T)
    (hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1))
    (hEB : errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ * Real.log k₀ / 18) :
    32 * (lemma53KConst * (k₀ : ℝ)) * Real.log R ≤ B1 k₀ R (W k₀) T * (D₀ k₀ : ℝ) := by
  have hWne : W k₀ ≠ 0 := (W_squarefree k₀).ne_zero
  have hk0R : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0R
  have hLkpos : 0 < Real.log k₀ := by linarith
  have hLkne : Real.log k₀ ≠ 0 := ne_of_gt hLkpos
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hLRnn : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero hWne
  have hφWWpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  have hlemnn : 0 ≤ lemma53KConst := lemma53KConst_nonneg
  have hB1nn : 0 ≤ B1 k₀ R (W k₀) T := B1_nonneg k₀ R (W k₀) T hR
  have hD0cube : D₀ k₀ = k₀ ^ 3 := D0_eq_cube k₀ (by omega)
  have hD0_2 : 2 ≤ D₀ k₀ := by
    rw [hD0cube]; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) k₀)
  have hklarge := k_largeness k₀ (by omega) hlogk
  set φWW := (Nat.totient (W k₀) / W k₀ : ℝ) with hφWWdef
  have hBlo := B1_ratio_lower k₀ R (W k₀) T hWne (by omega) hR hT1 hX hbLo hEB
  rw [bParam_inv] at hBlo
  have hXeq : φWW * (Real.log R / ((k₀ : ℝ) * Real.log k₀)) * Real.log k₀ / 18
      = φWW * Real.log R / (18 * (k₀ : ℝ)) := by
    field_simp
  rw [hXeq] at hBlo
  have f1 : φWW * Real.log R ≤ 18 * (k₀ : ℝ) * B1 k₀ R (W k₀) T := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 18 * (k₀ : ℝ))] at hBlo
    linarith [hBlo]
  have hWφ := W_div_totient_le_explicit k₀ hD0_2
  have hlogD0 : Real.log (D₀ k₀) = 3 * Real.log k₀ := by
    rw [hD0cube, Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [hlogD0, show (W k₀ : ℝ) / (Nat.totient (W k₀) : ℝ) = φWW⁻¹ from by
    rw [hφWWdef, inv_div]] at hWφ
  have f2 : (1 : ℝ) ≤ 3 * Real.exp 20 * Real.log k₀ * φWW := by
    have hh := mul_le_mul_of_nonneg_left hWφ hφWWpos.le
    rw [mul_inv_cancel₀ hφWWpos.ne'] at hh
    nlinarith [hh]
  have hLRle : Real.log R
      ≤ 54 * Real.exp 20 * Real.log k₀ * (k₀ : ℝ) * B1 k₀ R (W k₀) T := by
    have hstep1 : Real.log R ≤ Real.log R * (3 * Real.exp 20 * Real.log k₀ * φWW) := by
      nlinarith [f2, hLRnn]
    have hstep3 : Real.log R * (3 * Real.exp 20 * Real.log k₀ * φWW)
        = 3 * Real.exp 20 * Real.log k₀ * (φWW * Real.log R) := by ring
    have hstep4 : 3 * Real.exp 20 * Real.log k₀ * (φWW * Real.log R)
        ≤ 3 * Real.exp 20 * Real.log k₀ * (18 * (k₀ : ℝ) * B1 k₀ R (W k₀) T) :=
      mul_le_mul_of_nonneg_left f1 (by positivity)
    have hstep5 : 3 * Real.exp 20 * Real.log k₀ * (18 * (k₀ : ℝ) * B1 k₀ R (W k₀) T)
        = 54 * Real.exp 20 * Real.log k₀ * (k₀ : ℝ) * B1 k₀ R (W k₀) T := by ring
    linarith [hstep1, hstep3.le, hstep3.ge, hstep4, hstep5.le, hstep5.ge]
  rw [hD0cube, Nat.cast_pow]
  calc 32 * (lemma53KConst * (k₀ : ℝ)) * Real.log R
      ≤ 32 * (lemma53KConst * (k₀ : ℝ))
          * (54 * Real.exp 20 * Real.log k₀ * (k₀ : ℝ) * B1 k₀ R (W k₀) T) :=
        mul_le_mul_of_nonneg_left hLRle
          (mul_nonneg (by norm_num) (mul_nonneg hlemnn hk0R.le))
    _ = (1728 * lemma53KConst * Real.exp 20 * Real.log k₀)
          * ((k₀ : ℝ) ^ 2 * B1 k₀ R (W k₀) T) := by ring
    _ ≤ (k₀ : ℝ) * ((k₀ : ℝ) ^ 2 * B1 k₀ R (W k₀) T) :=
        mul_le_mul_of_nonneg_right hklarge (mul_nonneg (sq_nonneg _) hB1nn)
    _ = B1 k₀ R (W k₀) T * (k₀ : ℝ) ^ 3 := by ring
end Salt.Maynard
end

open Salt.Maynard Filter Finset


theorem part2 : _root_.OMA_H3_H1_2_prop := by
  intro k₀ hk3072 hlogk
  classical
  have hk0pos : 0 < k₀ := by omega
  have hlogkpos : (0 : ℝ) < Real.log k₀ := by linarith
  set T := (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀ with hTdef
  have hTpos : (0 : ℝ) < T := by rw [hTdef]; positivity
  have hT1 : 1 ≤ T := T_ge_one hk0pos hlogk
  have hρpos : (0 : ℝ) < T / (k₀ : ℝ) := div_pos hTpos (by exact_mod_cast hk0pos)
  have hTk : 5 * T ≤ (k₀ : ℝ) := by rw [hTdef]; exact five_T_le hk0pos hlogk
  have hWne : W k₀ ≠ 0 := (W_squarefree k₀).ne_zero
  have hcombined := (eventually_rho_logR_ge k₀ T (Real.log 8) hρpos).and
    ((eventually_logR_ge ((k₀ : ℝ) * Real.log k₀ * Real.log 2)).and
    ((eventually_phiW_logR_ge k₀ (100 * (k₀ : ℝ) * errA1 k₀ (W k₀))).and
    ((eventually_phiW_logR_ge k₀ (100 * (k₀ : ℝ) * Real.log k₀ * errB1 k₀ (W k₀))).and
    ((eventually_phiW_logR_ge k₀ (18 * (k₀ : ℝ) * errB1 k₀ (W k₀))).and
    (Filter.eventually_ge_atTop ((2 : ℕ) ^ 30))))))
  filter_upwards [hcombined] with N' hfacts
  obtain ⟨hρR, hlogRbig, hthrEAc, hthrEBc, hthrEBr, hgeB⟩ := hfacts
  intro m
  set R := ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hRdef
  have hN'r2 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast hgeB
  have h32 : (32 : ℝ) ≤ (N' : ℝ) := by
    have : (32 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    linarith
  have hR : 2 ≤ R := R_ge_two N' h32
  have hX : 4 ≤ R0 k₀ R T := R0_ge_four k₀ R T hR hρR
  have hblog2 : bParam k₀ R * Real.log 2 ≤ 1 := bParam_log2_le k₀ R (by omega) hR hlogRbig
  have hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) :=
    hbLo_of k₀ R T hk3072 hR hlogk hTdef hρR hblog2
  have hb4 : 4 ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) :=
    hb4_of k₀ R T hlogk hk0pos hbLo
  have hEAc := hEA_cheb_of k₀ R (by omega) hR hthrEAc
  have hEBc := hEB_cheb_of k₀ R (by omega) hR hthrEBc
  have hEBr := hEB_ratio_of k₀ R (by omega) hR hthrEBr
  have hB1nn : 0 ≤ B1 k₀ R (W k₀) T := B1_nonneg k₀ R (W k₀) T hR
  have hA1nn : 0 ≤ A1 k₀ R (W k₀) T := A1_nonneg k₀ R (W k₀) T
  have hBlo := B1_ratio_lower k₀ R (W k₀) T hWne (by omega) hR hT1 hX hbLo hEBr
  have hB1pos : 0 < B1 k₀ R (W k₀) T := by
    have hbppos : 0 < bParam k₀ R := bParam_pos (by omega) hR
    have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero hWne
    have hφWWpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) :=
      div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
    have hpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ * Real.log k₀ / 18 := by
      apply div_pos
      · exact mul_pos (mul_pos hφWWpos (inv_pos.mpr hbppos)) hlogkpos
      · norm_num
    linarith [hBlo, hpos]
  have hreg := regime_discharge k₀ R T hk3072 hlogk hR hT1 hX hbLo hEBr
  exact fun hcheb => s2CompatFormM_ge_sixteenth_K k₀ R T m hR hk3072 (le_max_left _ _) hB1pos hA1nn hcheb hreg

end OMA_H3_Part2
end

section
namespace OMA_H3_Part3
-- Salt.Maynard.Mertens
section
open Finset ArithmeticFunction
namespace Salt.Maynard
theorem divisors_eq_filter_Ioc {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Finset.Ioc 0 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hdn : d ≤ n := Nat.le_of_dvd hn hd
    exact ⟨⟨hdpos, hdn.trans hnN⟩, hd⟩
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hn.ne'⟩
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have hstep : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N,
          (if d ∣ n then Λ d else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n),
      divisors_eq_filter_Ioc hn.1 hn.2, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    nsmul_eq_mul, mul_comm]
theorem sum_log_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
  have hle : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log N := by
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    apply Real.log_le_log (by exact_mod_cast hn.1)
    exact_mod_cast hn.2
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hle
  exact hle
theorem cast_div_ge {N d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hdm := Nat.div_add_mod N d
  have hlt := Nat.mod_lt N hd
  have hnat : N ≤ d * (N / d) + d := by omega
  have hcast : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hnat
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add]
  rw [div_le_iff₀ hdr]
  nlinarith [hcast]
theorem sum_vonMangoldt_eq_psi (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        - (∑ d ∈ Finset.Ioc 0 N, Λ d)
      ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := cast_div_ge hd.1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd.1
    have : (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by
      have hdne : (d : ℝ) ≠ 0 := hdr.ne'
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hge hΛ
  have hstep1 : ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← sum_log_eq_sum_vonMangoldt_mul_div]
    exact sum_log_le N
  have hpsi : ∑ d ∈ Finset.Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
    rw [sum_vonMangoldt_eq_psi]
    exact Chebyshev.psi_le_const_mul_self hNr.le
  have hcomb : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
      ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
    calc (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        = ((N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
            - ∑ d ∈ Finset.Ioc 0 N, Λ d) + ∑ d ∈ Finset.Ioc 0 N, Λ d := by ring
      _ ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
            have := hlow.trans hstep1
            linarith [hpsi]
  rw [← le_div_iff₀' hNr] at hcomb
  have heq : ((N : ℝ) * Real.log N + (Real.log 4 + 4) * N) / N
      = Real.log N + (Real.log 4 + 4) := by
    field_simp
  exact hcomb.trans (le_of_eq heq)
theorem filter_prime_range_eq_Ioc (N : ℕ) :
    (Finset.range (N + 1)).filter Nat.Prime = (Finset.Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
theorem sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log N + (Real.log 4 + 4) := by
  rw [filter_prime_range_eq_Ioc]
  refine le_trans ?_ (sum_vonMangoldt_div_le hN)
  have hsub : (Finset.Ioc 0 N).filter Nat.Prime ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hcongr : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log p / p
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ p / p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hcongr]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro d _ _
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  positivity
open MeasureTheory Set intervalIntegral
noncomputable def mF (t : ℝ) : ℝ := (Real.log t)⁻¹
noncomputable def mC (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
theorem mC_zero : mC 0 = 0 := by simp [mC, Nat.not_prime_zero]
theorem mC_one : mC 1 = 0 := by simp [mC, Nat.not_prime_one]
theorem mC_nonneg (k : ℕ) : 0 ≤ mC k := by
  unfold mC
  split
  · rename_i hp
    have : (1 : ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
    have h0 : (0 : ℝ) ≤ Real.log k := Real.log_nonneg this
    positivity
  · exact le_refl 0
theorem hasDerivAt_mF {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt mF (-(x * Real.log x ^ 2)⁻¹) x := by
  have hx0 : x ≠ 0 := by positivity
  have hxlog : Real.log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-x⁻¹ / (Real.log x) ^ 2) x := h1.inv hxlog
  have heq : -x⁻¹ / (Real.log x) ^ 2 = -(x * Real.log x ^ 2)⁻¹ := by
    field_simp
  rw [heq] at h2
  exact h2
theorem differentiableAt_mF {x : ℝ} (hx : 2 ≤ x) : DifferentiableAt ℝ mF x :=
  (hasDerivAt_mF hx).differentiableAt
theorem deriv_mF {x : ℝ} (hx : 2 ≤ x) : deriv mF x = -(x * Real.log x ^ 2)⁻¹ :=
  (hasDerivAt_mF hx).deriv
theorem integrableOn_deriv_mF (N : ℕ) :
    IntegrableOn (deriv mF) (Set.Icc 2 (N : ℝ)) := by
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.log hne0
    have hbase : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.mul (hlogcont.pow 2)
    apply ContinuousOn.neg
    apply hbase.inv₀
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    positivity
  have hint : IntegrableOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hint.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [Set.mem_Icc] at ht
  rw [deriv_mF ht.1]
theorem sum_mC_Icc_eq (M : ℕ) :
    ∑ k ∈ Finset.Icc 0 M, mC k
      = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p / p := by
  have hset : (Finset.Icc 0 M) = Finset.range (M + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hset]
  unfold mC
  rw [Finset.sum_filter]
theorem sum_mC_Icc_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 0 M, mC k :=
  Finset.sum_nonneg (fun k _ => mC_nonneg k)
theorem sum_mC_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 0 M, mC k ≤ Real.log M + (Real.log 4 + 4) := by
  rw [sum_mC_Icc_eq]
  exact sum_log_div_prime_le hM
theorem continuousOn_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log hne0))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' hlog
theorem continuousOn_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_id.log hne0).pow 2))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog)
theorem integral_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t)⁻¹
      = Real.log (Real.log N) - Real.log (Real.log 2) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlog hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
    have hinner : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have houter : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) := Real.hasDerivAt_log hlogne
    have hcomp := houter.comp x hinner
    have hval : (Real.log x)⁻¹ * x⁻¹ = (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [hval] at hcomp
    exact hcomp
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using key
theorem integral_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹
      = (Real.log 2)⁻¹ - (Real.log N)⁻¹ := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlogsq hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx2 : (2 : ℝ) ≤ x := hx.1
    have h := (hasDerivAt_mF hx2).neg
    rwa [neg_neg] at h
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [key]; ring
theorem sum_inv_prime_le_aux {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p
      ≤ Real.log (Real.log N)
        + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2N : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hle
  set c₀ : ℝ := Real.log 4 + 4 with hc₀
  have hc₀nn : 0 ≤ c₀ := by
    rw [hc₀]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have habel := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one (N : ℝ)
    (fun t ht => differentiableAt_mF (by simp only [Set.mem_Icc] at ht; exact ht.1))
    (integrableOn_deriv_mF N)
  rw [Nat.floor_natCast] at habel
  have hLHS : ∑ k ∈ Finset.Icc 0 N, mF k * mC k
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    have hIcc : (Finset.Icc 0 N) = Finset.range (N + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold mF mC
    by_cases hk : k.Prime
    · simp only [hk, if_true]
      have hk2 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hlogk : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk2)
      field_simp
    · simp only [hk, if_false, mul_zero]
  rw [hLHS] at habel
  rw [habel]
  set B : ℝ := ∑ k ∈ Finset.Icc 0 N, mC k with hB
  have hBle : B ≤ Real.log N + c₀ := sum_mC_Icc_le (by omega)
  have hBnn : 0 ≤ B := sum_mC_Icc_nonneg N
  have hT1 : mF (N : ℝ) * B ≤ 1 + c₀ / Real.log 2 := by
    have hmul : mF (N : ℝ) * B ≤ (Real.log N)⁻¹ * (Real.log N + c₀) := by
      rw [mF]; exact mul_le_mul_of_nonneg_left hBle (by positivity)
    have hsimp : (Real.log N)⁻¹ * (Real.log N + c₀) = 1 + c₀ / Real.log N := by
      field_simp
    have hfrac : c₀ / Real.log N ≤ c₀ / Real.log 2 :=
      div_le_div_of_nonneg_left hc₀nn hlog2pos hlog2N
    rw [hsimp] at hmul; linarith
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k with hS
  have hgint : IntegrableOn (fun t => deriv mF t * S t) (Set.Ioc 2 (N : ℝ)) :=
    (integrableOn_mul_sum_Icc mC (m := 0) (by norm_num) (integrableOn_deriv_mF N)).mono_set
      Set.Ioc_subset_Icc_self
  have hUcont : ContinuousOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Icc 2 (N : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
      have := continuousOn_inv_tlogsq hN; rwa [Set.uIcc_of_le hle] at this
    have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
      intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
    exact h1.mul ((continuousOn_id.log hne0).add continuousOn_const)
  have hUint : IntegrableOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Ioc 2 (N : ℝ)) :=
    (hUcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc 2 (N : ℝ),
      -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) ≤ deriv mF t * S t := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hinvnn : (0 : ℝ) ≤ (t * Real.log t ^ 2)⁻¹ := by positivity
    have hfloor1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t))
    have hfloorpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast hfloor1
    have hSbound : S t ≤ Real.log t + c₀ := by
      rw [hS]
      refine (sum_mC_Icc_le hfloor1).trans ?_
      have : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
        Real.log_le_log hfloorpos (Nat.floor_le ht0.le)
      linarith
    have hderiv : deriv mF t = -(t * Real.log t ^ 2)⁻¹ := deriv_mF ht2
    rw [hderiv]
    have hkey : (t * Real.log t ^ 2)⁻¹ * S t
        ≤ (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀) :=
      mul_le_mul_of_nonneg_left hSbound hinvnn
    nlinarith [hkey]
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := by
    refine setIntegral_mono_on ?_ hgint measurableSet_Ioc hpt
    exact hUint.neg
  rw [MeasureTheory.integral_neg] at hmono
  have hUeval : ∫ t in Set.Ioc 2 (N : ℝ), (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
      = (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hle]
    have hsplit : ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
        = ∫ t in (2 : ℝ)..N, ((t * Real.log t)⁻¹ + c₀ * (t * Real.log t ^ 2)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
      field_simp
    rw [hsplit, intervalIntegral.integral_add (continuousOn_inv_tlog hN).intervalIntegrable
      ((continuousOn_inv_tlogsq hN).intervalIntegrable.const_mul c₀),
      intervalIntegral.integral_const_mul, integral_inv_tlog hN, integral_inv_tlogsq hN]
  have hIbound : -(∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t)
      ≤ (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← hUeval]; linarith [hmono]
  have hcNpos : 0 ≤ c₀ * (Real.log N)⁻¹ := by positivity
  have hc2 : c₀ * (Real.log 2)⁻¹ = c₀ / Real.log 2 := by rw [div_eq_mul_inv]
  have hmix : c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) ≤ c₀ / Real.log 2 := by
    rw [mul_sub, hc2]; linarith [hcNpos]
  have hInt_eq : (∫ t in Set.Ioc 2 (N : ℝ),
        deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      = ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := rfl
  rw [hInt_eq, mul_div_assoc]
  linarith [hT1, hIbound, hmix]
theorem sum_inv_prime_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p
        ≤ Real.log (Real.log n) + C :=
  ⟨1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2),
    fun _n hn => sum_inv_prime_le_aux hn⟩
theorem sum_Icc_telescope {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k) = 1 - 1 / m := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    field_simp
    ring
theorem sum_inv_prime_sub_one_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
        ≤ Real.log (Real.log n) + C := by
  obtain ⟨C, hC⟩ := sum_inv_prime_le
  refine ⟨C + 1, fun n hn => ?_⟩
  have hmain := hC n hn
  have hsplit : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
      = (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p)
        + ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit]
  have htail : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 := by
    have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    have hnn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hkk : (k : ℝ) - 1 ≤ k := by linarith
      have := one_div_le_one_div_of_le hk1 hkk
      linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)).trans ?_
    rw [sum_Icc_telescope hn]
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  linarith [hmain, htail]
end Salt.Maynard
end

-- Salt.Brun.M3Expansion
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega
namespace Salt.M3Expansion
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
lemma rad_eq_primeFactors {m ℓ : ℕ} (h : rad m = ℓ) : m.primeFactors = ℓ.primeFactors := by
  rw [← h, rad]
  exact (Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm
lemma rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  rw [rad]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha))
        (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb))).mpr hab)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
end Salt.M3Expansion
end

-- Salt.Brun.CongruenceCounting
section
open Finset
variable (d : ℕ) (S : Finset ℕ)
lemma block_mod_bij (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) = Finset.range d := by
  have hinj : Set.InjOn (· % d) (Finset.Ico (N + 1) (N + 1 + d) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only at hab
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hcard : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)).card = d := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hsub : ((Finset.Ico (N + 1) (N + 1 + d)).image (· % d)) ⊆ Finset.range d := by
    intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨n, _, rfl⟩ := hr
    simp [Nat.mod_lt _ hd]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
def congCount (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun n => n % d ∈ S)).card
lemma block_count (hd : 0 < d) (N : ℕ) :
    ((Finset.Ico (N + 1) (N + 1 + d)).filter (fun n => n % d ∈ S)).card
      = (S ∩ Finset.range d).card := by
  apply Finset.card_bij (fun n _ => n % d)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    exact ⟨hn.2, Nat.mod_lt _ hd⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases le_total a b with h | h
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' h).mp hab
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' h).mp hab.symm
      have : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  · intro r hr
    simp only [Finset.mem_inter, Finset.mem_range] at hr
    have hex : r ∈ (Finset.Ico (N + 1) (N + 1 + d)).image (· % d) := by
      rw [block_mod_bij N d hd]; simp [hr.2]
    simp only [Finset.mem_image] at hex
    obtain ⟨n, hn, hnr⟩ := hex
    exact ⟨n, by simp only [Finset.mem_filter]; exact ⟨hn, hnr ▸ hr.1⟩, hnr⟩
lemma congCount_step (hd : 0 < d) (N : ℕ) :
    congCount d S (N + d) = congCount d S N + (S ∩ Finset.range d).card := by
  unfold congCount
  have hsplit : Finset.Icc 1 (N + d) = Finset.Icc 1 N ∪ Finset.Ico (N + 1) (N + 1 + d) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ico (N + 1) (N + 1 + d)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_Ico] at hn'
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [block_count d S hd N]
lemma congCount_telescoping (hd : 0 < d) (q s : ℕ) :
    congCount d S (q * d + s) = q * (S ∩ Finset.range d).card + congCount d S s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : (q + 1) * d + s = (q * d + s) + d := by ring
    rw [heq, congCount_step d S hd (q * d + s), ih]
    ring
lemma congCount_base_bound (_hd : 0 < d) (s : ℕ) (hs : s < d) :
    (congCount d S s : ℝ) ≤ (S ∩ Finset.range d).card := by
  unfold congCount
  have hsub : (Finset.Icc 1 s).filter (fun n => n % d ∈ S) ⊆ S ∩ Finset.range d := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_inter, Finset.mem_range]
    have : n % d = n := Nat.mod_eq_of_lt (by omega)
    rw [this] at hn
    exact ⟨hn.2, by omega⟩
  exact_mod_cast Finset.card_le_card hsub
lemma congCount_pure_bound (d k q s gs : ℝ) (hd : 0 < d) (hs0 : 0 ≤ s) (hsd : s < d)
    (hk0 : 0 ≤ k) (hgs0 : 0 ≤ gs) (hgsk : gs ≤ k) :
    |(q * k + gs) - (q * d + s) * k / d| ≤ k := by
  have expand : (q * k + gs) - (q * d + s) * k / d = gs - s * k / d := by
    field_simp; ring
  rw [expand, abs_le]
  constructor
  · nlinarith [div_le_iff₀ hd |>.mpr (show s * k ≤ k * d by nlinarith)]
  · have : 0 ≤ s * k / d := by positivity
    linarith
theorem congCount_bound (hd : 0 < d) (N : ℕ) :
    |(congCount d S N : ℝ) - N * (S ∩ Finset.range d).card / d| ≤ (S ∩ Finset.range d).card := by
  have hNqs : N = (N / d) * d + N % d := by rw [Nat.div_add_mod']
  have hslt : N % d < d := Nat.mod_lt _ hd
  have hgeq : congCount d S N = (N / d) * (S ∩ Finset.range d).card + congCount d S (N % d) := by
    conv_lhs => rw [hNqs]
    exact congCount_telescoping d S hd (N / d) (N % d)
  have hgbound : (congCount d S (N % d) : ℝ) ≤ (S ∩ Finset.range d).card :=
    congCount_base_bound d S hd _ hslt
  have h1 : (congCount d S N : ℝ)
      = (N / d : ℕ) * (S ∩ Finset.range d).card + congCount d S (N % d) := by
    exact_mod_cast hgeq
  have h2 : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by exact_mod_cast hNqs
  rw [h1, h2]
  exact congCount_pure_bound d (S ∩ Finset.range d).card ((N / d : ℕ) : ℝ) ((N % d : ℕ) : ℝ)
    (congCount d S (N % d)) (by exact_mod_cast hd) (Nat.cast_nonneg _) (by exact_mod_cast hslt)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hgbound
end

-- Salt.Maynard.PhiAtom
section
open Finset
open Salt.M3Expansion (rad rad_squarefree rad_eq_primeFactors)
namespace Salt.Maynard
def sqfCop (x B : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun r => Squarefree r ∧ Nat.Coprime r B)
noncomputable def phiAtomSum (x B : ℕ) : ℝ :=
  ∑ r ∈ sqfCop x B, (1 : ℝ) / (Nat.totient r)
noncomputable def copHarmonic (x B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range x).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
lemma totient_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) h
lemma totient_squarefree_cast {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  rw [totient_squarefree hr, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  push_cast [Nat.cast_sub h1]
  ring
lemma geom_inv_bound {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((p : ℝ))⁻¹ ^ j ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := ((p : ℝ))⁻¹ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, inv_lt_one_iff₀]; right; linarith
  have hshift : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, r ^ j = r * ∑ j ∈ Finset.range N, r ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]; ring
  rw [hshift K]
  have hgeo : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  calc r * ∑ j ∈ Finset.range K, r ^ j
      ≤ r * (1 - r)⁻¹ := by exact mul_le_mul_of_nonneg_left hgeo hr0
    _ = ((p : ℝ) - 1)⁻¹ := by
        rw [hr]
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have h1 : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← mul_inv]
        congr 1
        rw [mul_sub, mul_inv_cancel₀ hpne, mul_one]
lemma inv_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ((m : ℝ))⁻¹ = ∏ p ∈ m.primeFactors, ((p : ℝ))⁻¹ ^ (m.factorization p) := by
  have hprodnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden : ∏ p ∈ m.primeFactors, ((p : ℝ)) ^ (m.factorization p) = (m : ℝ) := by
    have hcast : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hprodnat]
    rw [Nat.cast_prod] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  rw [← hden, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [inv_pow]
lemma fiber_sum_le_inv_totient {x r : ℕ} (hr : Squarefree r) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n < x ∧ rad n = r) :
    ∑ n ∈ F, ((n : ℝ))⁻¹ ≤ ((Nat.totient r : ℝ))⁻¹ := by
  classical
  let φe : ℕ → (∀ p ∈ r.primeFactors, ℕ) := fun m p _ => m.factorization p
  have hval : ∀ n ∈ F, ((n : ℝ))⁻¹
      = ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (n.factorization (q : ℕ)) := by
    intro n hn
    obtain ⟨hn0, _, hnrad⟩ := hF n hn
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [inv_eq_prod_primeFactors hn0, hpf, ← Finset.prod_attach]
  have hinj : Set.InjOn φe ↑F := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    obtain ⟨ha0, _, harad⟩ := hF a ha
    obtain ⟨hb0, _, hbrad⟩ := hF b hb
    apply Nat.eq_of_factorization_eq ha0 hb0
    intro q
    by_cases hq : q ∈ r.primeFactors
    · exact congrFun (congrFun hab q) hq
    · have hqa : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors harad]
        exact hq
      have hqb : b.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization, rad_eq_primeFactors hbrad]
        exact hq
      rw [hqa, hqb]
  have hsub : F.image φe ⊆ r.primeFactors.pi (fun _ => Finset.Icc 1 x) := by
    refine Finset.forall_mem_image.2 fun n hnF => ?_
    obtain ⟨hn0, hnx, hnrad⟩ := hF n hnF
    have hpf : n.primeFactors = r.primeFactors := rad_eq_primeFactors hnrad
    rw [Finset.mem_pi]
    intro p hp
    change n.factorization p ∈ Finset.Icc 1 x
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have hpn : p ∈ n.primeFactors := by rw [hpf]; exact hp
      exact (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hpn)
    · have hlt : n.factorization p < n := Nat.factorization_lt p hn0
      omega
  calc ∑ n ∈ F, ((n : ℝ))⁻¹
      = ∑ e ∈ F.image φe,
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun n hn => hval n hn)
    _ ≤ ∑ e ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 x),
          ∏ q ∈ r.primeFactors.attach, (((q : ℕ) : ℝ))⁻¹ ^ (e (q : ℕ) q.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact Finset.prod_nonneg (fun q _ => by positivity)
    _ = ∏ p ∈ r.primeFactors, ∑ j ∈ Finset.Icc 1 x, ((p : ℝ))⁻¹ ^ j :=
        (Finset.prod_sum r.primeFactors (fun _ => Finset.Icc 1 x)
          (fun p j => ((p : ℝ))⁻¹ ^ j)).symm
    _ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro p hp
          exact geom_inv_bound (Nat.prime_of_mem_primeFactors hp) x
    _ = ((Nat.totient r : ℝ))⁻¹ := by
        rw [totient_squarefree_cast hr, ← Finset.prod_inv_distrib]
lemma copHarmonic_eq (x B : ℕ) :
    copHarmonic x B
      = ∑ n ∈ (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B), ((n : ℝ))⁻¹ := by
  unfold copHarmonic
  simp_rw [one_div]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  · intro n hn hn'
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter, not_and] at hn'
    have : n = 0 := by
      by_contra h0
      exact absurd ⟨h0, hn.2⟩ (hn' hn.1)
    simp [this]
lemma copHarmonic_le_phiAtomSum (x B : ℕ) : copHarmonic x B ≤ phiAtomSum x B := by
  classical
  rw [copHarmonic_eq]
  set dom := (Finset.range x).filter (fun n => n ≠ 0 ∧ Nat.Coprime n B) with hdom
  have hmaps : ∀ n ∈ dom, rad n ∈ sqfCop x B := by
    intro n hn
    rw [hdom, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hn0, hncop⟩ := hn
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, rad_squarefree n, Nat.Coprime.coprime_dvd_left hdvd hncop⟩
    calc rad n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      _ < x := hnx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => ((n : ℝ))⁻¹)]
  unfold phiAtomSum
  simp_rw [one_div]
  apply Finset.sum_le_sum
  intro r hr
  rw [sqfCop, Finset.mem_filter] at hr
  refine fiber_sum_le_inv_totient (x := x) hr.2.1 _ (fun n hn => ?_)
  rw [Finset.mem_filter, hdom, Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨hn.1.2.1, hn.1.1, hn.2⟩
def copRes (B : ℕ) : Finset ℕ := (Finset.range B).filter (fun a => Nat.Coprime a B)
lemma coprime_mod_iff {n B : ℕ} : Nat.Coprime (n % B) B ↔ Nat.Coprime n B := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
lemma copRes_card (B : ℕ) : (copRes B).card = Nat.totient B := by
  rw [Nat.totient_eq_card_coprime]
  unfold copRes
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Nat.coprime_comm]
lemma block_coprime_card (B : ℕ) (hB : 0 < B) (j : ℕ) :
    ((Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B)).card
      = Nat.totient B := by
  have h := block_count B (copRes B) hB (j * B)
  have hfilter : (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => n % B ∈ copRes B)
      = (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B) := by
    apply Finset.filter_congr
    intro n _
    simp only [copRes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hc⟩; exact coprime_mod_iff.mp hc
    · intro hc; exact ⟨Nat.mod_lt _ hB, coprime_mod_iff.mpr hc⟩
  have hinter : copRes B ∩ Finset.range B = copRes B :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [hfilter, hinter, copRes_card] at h
  exact h
lemma block_sum_lower (B : ℕ) (hB : 0 < B) (j : ℕ) :
    (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) ≤
      ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n := by
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) * B := by positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / (((j : ℝ) + 1) * B) ≤ (1 : ℝ) / n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 0 < n := by omega
    have h2 : n ≤ (j + 1) * B := by
      have : (j + 1) * B = j * B + B := by ring
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast h1
    · exact_mod_cast h2
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B : ℝ) * ((1 : ℝ) / (((j : ℝ) + 1) * B)) := by ring
    _ ≤ _ := this
lemma block_sum_upper (B : ℕ) (hB : 0 < B) (j : ℕ) (hj : 1 ≤ j) :
    ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) / ((j : ℝ) * B) := by
  have hpos : (0 : ℝ) < (j : ℝ) * B := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    positivity
  have hle : ∀ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (1 : ℝ) / ((j : ℝ) * B) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : j * B < n := by omega
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast h1.le
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB j, nsmul_eq_mul] at this
  calc ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) * ((1 : ℝ) / ((j : ℝ) * B)) := this
    _ = (Nat.totient B : ℝ) / ((j : ℝ) * B) := by ring
lemma block_sum_upper_zero (B : ℕ) (hB : 0 < B) :
    ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter (fun n => Nat.Coprime n B),
        (1 : ℝ) / n ≤ (Nat.totient B : ℝ) := by
  have hle : ∀ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ 1 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have h1 : 1 ≤ n := by omega
    have h1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [div_le_one (by linarith)]
    exact h1R
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [block_coprime_card B hB 0, nsmul_eq_mul, mul_one] at this
  exact this
lemma sum_Icc_mul_eq_sum_blocks (B : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), f n
      = ∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico (j * B + 1) (j * B + 1 + B)).filter (fun n => Nat.Coprime n B),
            f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * B = q * B + B := by ring
    have hsplit : Finset.Icc 1 ((q + 1) * B)
        = Finset.Icc 1 (q * B) ∪ Finset.Ico (q * B + 1) (q * B + 1 + B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, hmul]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * B)) (Finset.Ico (q * B + 1) (q * B + 1 + B)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico] at hn'
      omega
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, Finset.sum_range_succ]
lemma harmonic_real (q : ℕ) :
    ((harmonic q : ℚ) : ℝ) = ∑ j ∈ Finset.range q, ((j : ℝ) + 1)⁻¹ := by
  unfold harmonic
  push_cast
  rfl
lemma sum_block_main (B : ℕ) (q : ℕ) :
    ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := by
  rw [harmonic_real, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
lemma copHarmonic_lower (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ copHarmonic x B := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ copHarmonic x B := by
    unfold copHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      have hqx : q * B ≤ x - 1 := Nat.div_mul_le_self (x - 1) B
      exact ⟨by omega, hn.2⟩
    · intro n _ _
      positivity
  have hB1 : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [sum_Icc_mul_eq_sum_blocks]
    exact Finset.sum_le_sum (fun j _ => block_sum_lower B hB0 j)
  have hC : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hD : Real.log x - Real.log B ≤ ((harmonic q : ℚ) : ℝ) := by
    have h1 : Real.log ((q : ℝ) + 1) ≤ ((harmonic q : ℚ) : ℝ) := by
      have h := log_add_one_le_harmonic q
      push_cast at h
      exact h
    have h2 : Real.log x - Real.log B ≤ Real.log ((q : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hBR)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hBR]
      have : (x : ℝ) ≤ ((q + 1) * B : ℕ) := by exact_mod_cast hxq
      push_cast at this
      linarith
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  calc (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      = (Nat.totient B / B : ℝ) * (Real.log x - Real.log B) := by ring
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hD hnn
    _ = ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := hC.symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 (q * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := hB1
    _ ≤ copHarmonic x B := hA
lemma sum_divisors_inv_totient_ge {r : ℕ} (hr : Squarefree r) :
    (r : ℝ) / (Nat.totient r) ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  have hprime : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
    rw [Nat.cast_prod]
  have hL : (r : ℝ) / (Nat.totient r) = ∏ p ∈ r.primeFactors, (((p : ℝ) - 1)⁻¹ + 1) := by
    rw [totient_squarefree_cast hr, hcast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hL, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  have hval : ∀ t ∈ r.primeFactors.powerset,
      ∏ p ∈ t, ((p : ℝ) - 1)⁻¹ = (1 : ℝ) / (Nat.totient (∏ p ∈ t, p)) := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hdvd : (∏ p ∈ t, p) ∣ r := by
      have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
      rwa [Nat.prod_primeFactors_of_squarefree hr] at h
    have hsq : Squarefree (∏ p ∈ t, p) := hr.squarefree_of_dvd hdvd
    have hpf : (∏ p ∈ t, p).primeFactors = t :=
      Nat.primeFactors_prod (fun p hp => hprime p (ht hp))
    rw [totient_squarefree_cast hsq, hpf, one_div, ← Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hval]
  have hinj : Set.InjOn (fun t => ∏ p ∈ t, p)
      (r.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 h1 t2 h2 h12
    simp only [Finset.mem_coe, Finset.mem_powerset] at h1 h2
    simp only at h12
    have k1 : (∏ p ∈ t1, p).primeFactors = t1 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h1 hp))
    have k2 : (∏ p ∈ t2, p).primeFactors = t2 :=
      Nat.primeFactors_prod (fun p hp => hprime p (h2 hp))
    rw [← k1, ← k2, h12]
  calc ∑ t ∈ r.primeFactors.powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ t, p))
      = ∑ d ∈ r.primeFactors.powerset.image (fun t => ∏ p ∈ t, p),
          (1 : ℝ) / (Nat.totient d) :=
        (Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj).symm
    _ ≤ ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [Finset.mem_image] at hd
          obtain ⟨t, ht, rfl⟩ := hd
          rw [Finset.mem_powerset] at ht
          rw [Nat.mem_divisors]
          refine ⟨?_, hr0⟩
          have h := Finset.prod_dvd_prod_of_subset t r.primeFactors (fun p => p) ht
          rwa [Nat.prod_primeFactors_of_squarefree hr] at h
        · intro d _ _
          positivity
lemma inv_totient_le_sum_antidiag {r : ℕ} (hr : Squarefree r) :
    (1 : ℝ) / (Nat.totient r) ≤
      ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hcongr : ∀ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) = 1 / r * (1 / Nat.totient de.1) := by
    intro de hde
    rw [Nat.mem_divisorsAntidiagonal] at hde
    have hprod : (de.1 : ℝ) * de.2 = (r : ℝ) := by exact_mod_cast congrArg Nat.cast hde.1
    rw [hprod, div_mul_div_comm, one_mul]
  have hinj : Set.InjOn Prod.fst (r.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro p1 h1 p2 h2 h12
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at h1 h2
    have h10 : p1.1 ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h1
      exact h1.2 h1.1.symm
    refine Prod.ext h12 ?_
    have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by
      rw [h1.1, h12, h2.1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h10) hmul
  have hsum_eq : ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d)
      = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
    rw [← Nat.image_fst_divisorsAntidiagonal,
      Finset.sum_image (f := fun d => (1 : ℝ) / (Nat.totient d)) hinj]
  have hφ : (0 : ℝ) < Nat.totient r := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)
  calc (1 : ℝ) / (Nat.totient r) = 1 / r * ((r : ℝ) / (Nat.totient r)) := by
        field_simp
    _ ≤ 1 / r * ∑ d ∈ r.divisors, (1 : ℝ) / (Nat.totient d) :=
        mul_le_mul_of_nonneg_left (sum_divisors_inv_totient_ge hr) (by positivity)
    _ = 1 / r * ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (Nat.totient de.1) := by
        rw [hsum_eq]
    _ = ∑ de ∈ r.divisorsAntidiagonal, 1 / (r : ℝ) * (1 / Nat.totient de.1) :=
        Finset.mul_sum _ _ _
    _ = ∑ de ∈ r.divisorsAntidiagonal, (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
        (Finset.sum_congr rfl hcongr).symm
lemma phiAtomSum_le_mul (x B : ℕ) :
    phiAtomSum x B ≤
      (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
  classical
  have hmem : ∀ r ∈ sqfCop x B, Squarefree r ∧ Nat.Coprime r B ∧ r < x := by
    intro r hr
    rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.2.1, hr.2.2, hr.1⟩
  have h1 : phiAtomSum x B ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
      (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) :=
    Finset.sum_le_sum (fun r hr => inv_totient_le_sum_antidiag (hmem r hr).1)
  have hdisj : (↑(sqfCop x B) : Set ℕ).PairwiseDisjoint
      (fun r => r.divisorsAntidiagonal) := by
    intro r1 _ r2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
    exact hne (hp1.1.symm.trans hp2.1)
  have h2 : ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := (Finset.sum_biUnion hdisj).symm
  have h3 : (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal)
      ⊆ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨r, hr, hpr⟩ := hp
    rw [Nat.mem_divisorsAntidiagonal] at hpr
    obtain ⟨hsqr, hcop, hrx⟩ := hmem r hr
    obtain ⟨hprod, hr0⟩ := hpr
    have hd1 : p.1 ∣ r := ⟨p.2, hprod.symm⟩
    have hd2 : p.2 ∣ r := ⟨p.1, by rw [← hprod, mul_comm]⟩
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [Finset.mem_product]
    constructor
    · rw [sqfCop, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd1) hrx, hsqr.squarefree_of_dvd hd1,
        Nat.Coprime.coprime_dvd_left hd1 hcop⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hrpos hd2) hrx,
        Nat.Coprime.coprime_dvd_left hd2 hcop⟩
  have h4 : ∑ de ∈ (sqfCop x B).biUnion (fun r => r.divisorsAntidiagonal),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      ≤ ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h3
    intro de _ _
    positivity
  have h5 : ∑ de ∈ (sqfCop x B) ×ˢ ((Finset.range x).filter (fun n => Nat.Coprime n B)),
        (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1)
      = (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := by
    rw [Finset.sum_product]
    unfold copHarmonic
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [div_mul_div_comm, one_mul]
    congr 1
    ring
  calc phiAtomSum x B
      ≤ ∑ r ∈ sqfCop x B, ∑ de ∈ r.divisorsAntidiagonal,
          (1 : ℝ) / (de.1 * de.2 * Nat.totient de.1) := h1
    _ = _ := h2
    _ ≤ _ := h4
    _ = _ := h5
lemma sum_inv_mul_sqrt_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with h1 | h1
    · interval_cases n
      simp [Real.sqrt_one]
    · have ihn := ih h1
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      set a := Real.sqrt n with ha
      set b := Real.sqrt ((n : ℝ) + 1) with hb
      have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
      have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
      have key : (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 / a - 2 / b := by
        have hba : (b - a) * (b + a) = 1 := by linear_combination hb2 - ha2
        have hd2 : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
          rw [div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb0)]
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (2 * a * b) * hba
        rw [hd2, ← hb2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) ha0.le) hb0.le,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hb0.le) hb0.le]
      have htop : (1 : ℝ) / ((((n + 1) : ℕ) : ℝ) * Real.sqrt (((n + 1) : ℕ) : ℝ))
          = (1 : ℝ) / (((n : ℝ) + 1) * b) := by
        rw [hb]
        push_cast
        rfl
      have hsqN : Real.sqrt (((n + 1) : ℕ) : ℝ) = b := by
        rw [hb]
        push_cast
        rfl
      rw [htop, hsqN]
      have hlast : 2 - 2 / a + (1 : ℝ) / (((n : ℝ) + 1) * b) ≤ 2 - 2 / b := by
        linarith [key]
      calc ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d * Real.sqrt d) + 1 / (((n : ℝ) + 1) * b)
          ≤ (2 - 2 / a) + 1 / (((n : ℝ) + 1) * b) := by linarith [ihn]
        _ ≤ 2 - 2 / b := hlast
lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d * Real.sqrt d) ≤ 2 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · interval_cases N
    simp
  · have h1 := sum_inv_mul_sqrt_aux N h
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    have h3 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
    have h4 : 0 < 2 / Real.sqrt N := by positivity
    linarith
lemma le_two_mul_totient_sq {d : ℕ} (hd : Squarefree d) :
    d ≤ 2 * Nat.totient d ^ 2 := by
  classical
  have hstep : ∀ p ∈ d.primeFactors, p ≠ 2 → p ≤ (p - 1) ^ 2 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have hk : 2 ≤ p - 1 := by omega
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hk
      _ = (p - 1) ^ 2 := (sq (p - 1)).symm
  rw [totient_squarefree hd]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [← Finset.prod_pow]
  by_cases h2 : 2 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ (fun p => (p - 1) ^ 2) h2]
    have h11 : (2 - 1 : ℕ) ^ 2 = 1 := rfl
    rw [h11, one_mul]
    have hprod : ∏ p ∈ d.primeFactors.erase 2, p
        ≤ ∏ p ∈ d.primeFactors.erase 2, (p - 1) ^ 2 :=
      Finset.prod_le_prod' (fun p hp =>
        hstep p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    exact Nat.mul_le_mul_left _ hprod
  · calc ∏ p ∈ d.primeFactors, p
        ≤ ∏ p ∈ d.primeFactors, (p - 1) ^ 2 :=
          Finset.prod_le_prod' (fun p hp => hstep p hp (fun h => h2 (h ▸ hp)))
      _ ≤ 2 * ∏ p ∈ d.primeFactors, (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
lemma inv_mul_totient_le {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    (1 : ℝ) / (d * Nat.totient d) ≤ Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hφR : (0 : ℝ) < Nat.totient d := by exact_mod_cast hφ
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : Real.sqrt d ≤ Real.sqrt 2 * Nat.totient d := by
    have h1 : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_totient_sq hd
    calc Real.sqrt d ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Nat.totient d := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hφR.le]
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1 : ℝ) * ((d : ℝ) * Real.sqrt d) = (d : ℝ) * Real.sqrt d := one_mul _
    _ ≤ (d : ℝ) * (Real.sqrt 2 * Nat.totient d) := mul_le_mul_of_nonneg_left hsq hdR.le
    _ = Real.sqrt 2 * ((d : ℝ) * Nat.totient d) := by ring
lemma sum_inv_mul_totient_le (x B : ℕ) :
    ∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d) ≤ 4 := by
  classical
  set f : ℕ → ℝ := fun d => (1 : ℝ) / (d * Nat.totient d) with hf
  have hf1 : f 1 = 1 := by simp [hf]
  have hnn : ∀ d, 0 ≤ f d := fun d => by rw [hf]; positivity
  have hsplit : ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := by
    by_cases h : 1 ∈ sqfCop x B
    · exact le_of_eq (Finset.add_sum_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h]
      linarith [hnn 1]
  have herase : ∑ d ∈ (sqfCop x B).erase 1, f d ≤ Real.sqrt 2 * 2 := by
    have hsub : (sqfCop x B).erase 1 ⊆ Finset.Icc 2 x := by
      intro d hd
      have hne := Finset.ne_of_mem_erase hd
      have hmem := Finset.mem_of_mem_erase hd
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hmem
      have h0 : d ≠ 0 := hmem.2.1.ne_zero
      rw [Finset.mem_Icc]
      omega
    calc ∑ d ∈ (sqfCop x B).erase 1, f d
        ≤ ∑ d ∈ (sqfCop x B).erase 1, Real.sqrt 2 * ((1 : ℝ) / (d * Real.sqrt d)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hne := Finset.ne_of_mem_erase hd
          have hmem := Finset.mem_of_mem_erase hd
          rw [sqfCop, Finset.mem_filter] at hmem
          have h0 : d ≠ 0 := hmem.2.1.ne_zero
          exact inv_mul_totient_le hmem.2.1 (by omega)
      _ = Real.sqrt 2 * ∑ d ∈ (sqfCop x B).erase 1, (1 : ℝ) / (d * Real.sqrt d) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d * Real.sqrt d) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          positivity
      _ ≤ Real.sqrt 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le x) (Real.sqrt_nonneg 2)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  calc ∑ d ∈ sqfCop x B, f d ≤ f 1 + ∑ d ∈ (sqfCop x B).erase 1, f d := hsplit
    _ ≤ 1 + Real.sqrt 2 * 2 := by rw [hf1]; linarith [herase]
    _ ≤ 4 := by linarith
lemma copHarmonic_upper (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    copHarmonic x B ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  set q := (x - 1) / B with hq
  have hxq : x ≤ (q + 1) * B := by
    have h1 : B * q + (x - 1) % B = x - 1 := Nat.div_add_mod (x - 1) B
    have h2 : (x - 1) % B < B := Nat.mod_lt _ hB0
    have h3 : (q + 1) * B = B * q + B := by ring
    omega
  have hA : copHarmonic x B ≤
      ∑ n ∈ (Finset.Icc 1 ((q + 1) * B)).filter (fun n => Nat.Coprime n B), (1 : ℝ) / n := by
    rw [copHarmonic_eq]
    simp_rw [one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hn.2.2⟩
    · intro n _ _
      positivity
  rw [sum_Icc_mul_eq_sum_blocks B _ (q + 1)] at hA
  rw [Finset.sum_range_succ'] at hA
  have hb0 : ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
      (fun n => Nat.Coprime n B), (1 : ℝ) / n ≤ (Nat.totient B : ℝ) :=
    block_sum_upper_zero B hB0
  have hbj : ∑ j ∈ Finset.range q,
        ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
          (fun n => Nat.Coprime n B), (1 : ℝ) / n
      ≤ ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B) := by
    apply Finset.sum_le_sum
    intro j _
    have h := block_sum_upper B hB0 (j + 1) (by omega)
    push_cast at h
    exact h
  have hharm : ∑ j ∈ Finset.range q, (Nat.totient B : ℝ) / (((j : ℝ) + 1) * B)
      = (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) := sum_block_main B q
  have hlog : ((harmonic q : ℚ) : ℝ) ≤ 1 + Real.log x := by
    have h1 := harmonic_le_one_add_log q
    have h2 : Real.log q ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h]
        norm_num
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      · apply Real.log_le_log (by exact_mod_cast h)
        have hqx : q ≤ x := by
          have := Nat.div_le_self (x - 1) B
          omega
        exact_mod_cast hqx
    linarith
  have hratio : (Nat.totient B / B : ℝ) ≤ 1 := by
    rw [div_le_one hBR]
    exact_mod_cast Nat.totient_le B
  have hratio0 : (0 : ℝ) ≤ (Nat.totient B / B : ℝ) := by positivity
  have hmain : (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ)
      ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left hlog hratio0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  calc copHarmonic x B
      ≤ (∑ j ∈ Finset.range q,
          ∑ n ∈ (Finset.Ico ((j + 1) * B + 1) ((j + 1) * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n)
        + ∑ n ∈ (Finset.Ico (0 * B + 1) (0 * B + 1 + B)).filter
            (fun n => Nat.Coprime n B), (1 : ℝ) / n := hA
    _ ≤ (Nat.totient B / B : ℝ) * ((harmonic q : ℚ) : ℝ) + (Nat.totient B : ℝ) := by
        rw [← hharm]
        linarith [hbj, hb0]
    _ ≤ (Nat.totient B / B : ℝ) * (1 + Real.log x) + (Nat.totient B : ℝ) := by
        linarith [hmain]
    _ ≤ (Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1) := by
        have : (Nat.totient B / B : ℝ) * (1 + Real.log x)
            = (Nat.totient B / B : ℝ) + (Nat.totient B / B : ℝ) * Real.log x := by ring
        linarith [hratio]
end Salt.Maynard
end

-- Salt.Maynard
section
open Filter Asymptotics
def primesCount (x q a : ℕ) : ℕ :=
  Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)
@[simp]
theorem primesCount_one_zero (x : ℕ) :
    primesCount x 1 0 = Nat.count Nat.Prime (x + 1) := by
  unfold primesCount
  congr 1
  funext p
  simp [Nat.mod_one]
theorem primesCount_le (x q a : ℕ) (_hq : q ≠ 0) :
    primesCount x q a ≤ x / q + 1 := by
  unfold primesCount
  rw [Nat.count_eq_card_filter_range]
  have hsub :
      (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % q = a)
        ⊆ (Finset.range (x + 1)).filter (fun n => n % q = a) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : ((Finset.range (x + 1)).filter (fun n => n % q = a)).card
      ≤ (Finset.range (x / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (· / q) ?_ ?_
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have hnx : n ≤ x := by omega
      have := Nat.div_le_div_right (c := q) hnx
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn1 hn2
      have e1 : n1 = q * (n1 / q) + n1 % q := (Nat.div_add_mod n1 q).symm
      have e2 : n2 = q * (n2 / q) + n2 % q := (Nat.div_add_mod n2 q).symm
      have heq' : n1 / q = n2 / q := heq
      rw [heq'] at e1
      rw [hn1.2] at e1
      rw [hn2.2] at e2
      omega
  rwa [Finset.card_range] at hcard
theorem exists_coprime_lt {q : ℕ} (hq : q ≠ 0) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).Nonempty := by
  by_cases hq1 : q = 1
  · exact ⟨0, by subst hq1; decide⟩
  · have hq2 : 1 < q := by omega
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, Nat.coprime_one_left q⟩⟩
noncomputable def maxDiscrepancy (x q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
    (exists_coprime_lt hq)
    (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|)
theorem maxDiscrepancy_nonneg (x q : ℕ) : 0 ≤ maxDiscrepancy x q := by
  unfold maxDiscrepancy
  split
  · exact le_refl 0
  · rename_i hq
    obtain ⟨a0, ha0⟩ := exists_coprime_lt hq
    refine le_trans (abs_nonneg
      ((primesCount x q a0 : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ))) ?_
    exact Finset.le_sup'
      (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|) ha0
end

-- Salt.Maynard.Level
section
open Finset
def HasLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ / (Real.log x) ^ B⌋₊, maxDiscrepancy x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A
end

-- Salt.Maynard.Rankin
section
open Finset
namespace Salt.Maynard
noncomputable def rFac (L p : ℕ) : ℝ := (L : ℝ) / ((p : ℝ) - 1)
lemma rFac_nonneg (L : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ rFac L p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  refine div_nonneg (by positivity) (by linarith)
lemma rankin_term_eq (L : ℕ) {q : ℕ} (hq : Squarefree q) :
    (L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
      = ∏ p ∈ q.primeFactors, rFac L p := by
  simp only [rFac]
  rw [totient_squarefree_cast hq, Finset.prod_div_distrib, Finset.prod_const]
theorem rankin_bound (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∑ q ∈ (Finset.range Q).filter Squarefree,
          ((L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ))
        ≤ (C * Real.log Q) ^ L := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_prime_sub_one_le
  set C₀' : ℝ := max C₀ 0 with hC₀'def
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  have hC₀'ge : C₀ ≤ C₀' := le_max_left _ _
  refine ⟨Real.exp C₀', ?_, ?_⟩
  · calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp C₀' := Real.exp_le_exp.mpr hC₀'0
  intro Q hQ
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  set SF := (Finset.range Q).filter Squarefree with hSF
  set P := (Finset.range Q).filter Nat.Prime with hP
  have hstep1 : ∑ q ∈ SF, ((L : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ))
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hSF, Finset.mem_filter] at hq
    exact rankin_term_eq L hq.2
  rw [hstep1]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2]
  have hsub : SF.image Nat.primeFactors ⊆ P.powerset := by
    refine Finset.forall_mem_image.2 fun q hq => ?_
    rw [hSF, Finset.mem_filter] at hq
    rw [Finset.mem_powerset]
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hqr : q < Q := by have := hq.1; rwa [Finset.mem_range] at this
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq.2.ne_zero
    have hpq : p ≤ q := Nat.le_of_dvd hq0 hpd
    exact ⟨by omega, hpp⟩
  have hprodadd : ∏ p ∈ P, (1 + rFac L p)
      = ∑ t ∈ P.powerset, ∏ p ∈ t, rFac L p := by
    have h := Finset.prod_add (fun p => rFac L p) (fun _ => (1 : ℝ)) P
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  have hnonneg : ∀ t ∈ P.powerset, t ∉ SF.image Nat.primeFactors →
      0 ≤ ∏ p ∈ t, rFac L p := by
    intro t ht _
    rw [Finset.mem_powerset] at ht
    refine Finset.prod_nonneg (fun p hp => rFac_nonneg L ?_)
    have := ht hp
    rw [hP, Finset.mem_filter] at this
    exact this.2
  have himg : ∑ t ∈ SF.image Nat.primeFactors, (∏ p ∈ t, rFac L p)
      = ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p := Finset.sum_image hinj
  have hstep2 : ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p
      ≤ ∏ p ∈ P, (1 + rFac L p) := by
    rw [hprodadd, ← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hfacpos : ∀ p ∈ P, 0 < 1 + rFac L p := by
    intro p hp
    have hpp : p.Prime := by rw [hP, Finset.mem_filter] at hp; exact hp.2
    have := rFac_nonneg L hpp
    linarith
  have hprodpos : 0 < ∏ p ∈ P, (1 + rFac L p) := Finset.prod_pos hfacpos
  have hlogprod : Real.log (∏ p ∈ P, (1 + rFac L p))
      ≤ (L : ℝ) * (Real.log (Real.log Q) + C₀') := by
    rw [Real.log_prod (fun p hp => (hfacpos p hp).ne')]
    have h1 : ∑ p ∈ P, Real.log (1 + rFac L p) ≤ ∑ p ∈ P, rFac L p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      linarith [Real.log_le_sub_one_of_pos (hfacpos p hp)]
    have h2 : ∑ p ∈ P, rFac L p = (L : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by simp only [rFac]; ring)
    have h3 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (Real.log Q) + C₀' := by
      have hrange : Finset.range Q ⊆ Finset.range (Q + 1) := by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      have hsubP : P ⊆ (Finset.range (Q + 1)).filter Nat.Prime := by
        rw [hP]; exact Finset.filter_subset_filter _ hrange
      have hnn : ∀ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, p ∉ P →
          0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
        intro p hp _
        rw [Finset.mem_filter] at hp
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
        exact div_nonneg (by norm_num) (by linarith)
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubP hnn
        _ ≤ Real.log (Real.log Q) + C₀ := hC₀ Q hQ
        _ ≤ Real.log (Real.log Q) + C₀' := by linarith
    calc ∑ p ∈ P, Real.log (1 + rFac L p)
        ≤ ∑ p ∈ P, rFac L p := h1
      _ = (L : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := h2
      _ ≤ (L : ℝ) * (Real.log (Real.log Q) + C₀') :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hRHSeq : Real.exp ((L : ℝ) * (Real.log (Real.log Q) + C₀'))
      = (Real.exp C₀' * Real.log Q) ^ L := by
    rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hlogQ]
    ring
  calc ∑ q ∈ SF, ∏ p ∈ q.primeFactors, rFac L p
      ≤ ∏ p ∈ P, (1 + rFac L p) := hstep2
    _ = Real.exp (Real.log (∏ p ∈ P, (1 + rFac L p))) := (Real.exp_log hprodpos).symm
    _ ≤ Real.exp ((L : ℝ) * (Real.log (Real.log Q) + C₀')) := Real.exp_le_exp.mpr hlogprod
    _ = (Real.exp C₀' * Real.log Q) ^ L := hRHSeq
end Salt.Maynard
end

-- Salt.Maynard.EHConsume
section
open Finset
namespace Salt.Maynard
theorem maxDiscrepancy_le_trivial (N q : ℕ) :
    maxDiscrepancy N q ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
  unfold maxDiscrepancy
  split
  · positivity
  · rename_i hq
    rw [Finset.sup'_le_iff]
    intro a ha
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hφ1N : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hqpos
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hφ1N
    have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφ1N
    have hA1 : (primesCount N q a : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
      have h := primesCount_le N q a hq
      have hcast : (primesCount N q a : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by exact_mod_cast h
      have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hqle : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) := by
        rw [div_eq_mul_one_div, div_eq_mul_one_div (N : ℝ) (Nat.totient q : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le hφpos (by exact_mod_cast Nat.totient_le q)
      linarith [hcast, hdiv, hqle]
    have hA0 : (0 : ℝ) ≤ (primesCount N q a : ℝ) := by positivity
    have hB1 : (primesCount N 1 0 : ℝ) / (Nat.totient q : ℝ)
        ≤ (N : ℝ) / (Nat.totient q : ℝ) + 1 := by
      have h := primesCount_le N 1 0 (by norm_num)
      have hcast : (primesCount N 1 0 : ℝ) ≤ (N : ℝ) + 1 := by
        have h' : primesCount N 1 0 ≤ N / 1 + 1 := h
        simp only [Nat.div_one] at h'
        exact_mod_cast h'
      rw [div_le_iff₀ hφpos]
      have heq : ((N : ℝ) / (Nat.totient q : ℝ) + 1) * (Nat.totient q : ℝ)
          = (N : ℝ) + (Nat.totient q : ℝ) := by field_simp
      rw [heq]
      linarith [hcast, hφ1]
    have hB0 : (0 : ℝ) ≤ (primesCount N 1 0 : ℝ) / (Nat.totient q : ℝ) := by positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
end Salt.Maynard
end

-- Salt.Maynard.Tuple
section
namespace Salt.Maynard
open Finset
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a
theorem Admissible.mono {H H' : Finset ℕ} (hH' : H' ⊆ H) (h : Admissible H) :
    Admissible H' := by
  intro p hp
  obtain ⟨a, ha⟩ := h p hp
  exact ⟨a, fun h hh => ha h (hH' hh)⟩
theorem admissible_of_small_primes {S : Finset ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ S.card → ∃ a : ZMod p, ∀ h ∈ S, (h : ZMod p) ≠ a) :
    Admissible S := by
  intro p hp
  by_cases hpk : p ≤ S.card
  · exact hsmall p hp hpk
  · push Not at hpk
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    have hcard : (S.image (fun h : ℕ => (h : ZMod p))).card < Fintype.card (ZMod p) := by
      calc (S.image (fun h : ℕ => (h : ZMod p))).card ≤ S.card := Finset.card_image_le
        _ < p := hpk
        _ = Fintype.card (ZMod p) := (ZMod.card p).symm
    obtain ⟨a, ha⟩ : ∃ a : ZMod p, a ∉ S.image (fun h : ℕ => (h : ZMod p)) := by
      by_contra hc
      push Not at hc
      have : S.image (fun h : ℕ => (h : ZMod p)) = Finset.univ :=
        Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    exact ⟨a, fun h hh hcontra => ha (hcontra ▸ Finset.mem_image_of_mem _ hh)⟩
def firstIdxAboveK (k : ℕ) : ℕ := Nat.count Nat.Prime (k + 1)
noncomputable def stdSeq (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ))
theorem stdSeq_prime (k : ℕ) (i : Fin k) : (stdSeq k i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
theorem stdSeq_injective (k : ℕ) : Function.Injective (stdSeq k) := by
  intro i j hij
  unfold stdSeq at hij
  have := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective hij
  exact Fin.ext (by omega)
theorem firstIdxAboveK_gt (k : ℕ) : k < Nat.nth Nat.Prime (firstIdxAboveK k) := by
  unfold firstIdxAboveK
  by_contra hle
  push Not at hle
  have hmem : Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1))) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1 ≤ k + 1 := by omega
  have hcount_le : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      ≤ Nat.count Nat.Prime (k + 1) := Nat.count_monotone Nat.Prime hle'
  have heq : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (k+1)) + 1)
      = Nat.count Nat.Prime (k+1) + 1 := by
    rw [Nat.count_succ, if_pos hmem]
    congr 1
    exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime _
  omega
theorem stdSeq_gt_k (k : ℕ) (i : Fin k) : k < stdSeq k i := by
  unfold stdSeq
  have hbase := firstIdxAboveK_gt k
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [hi0, Nat.add_zero]; exact hbase
  · have : Nat.nth Nat.Prime (firstIdxAboveK k)
        < Nat.nth Nat.Prime (firstIdxAboveK k + (i : ℕ)) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime) (by omega)
    omega
theorem std_admissible (k : ℕ) : Admissible ((Finset.univ : Finset (Fin k)).image (stdSeq k)) := by
  apply admissible_of_small_primes
  intro p hp hpS
  have hpk : p ≤ k :=
    hpS.trans (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
  refine ⟨0, fun h hh hcontra => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  have hhp := stdSeq_prime k i
  have hhk := stdSeq_gt_k k i
  have hdvd : p ∣ stdSeq k i := (ZMod.natCast_eq_zero_iff _ p).mp hcontra
  have := (Nat.prime_dvd_prime_iff_eq hp hhp).mp hdvd
  omega
private lemma count_le_count_cube (k : ℕ) (hk : 20 ≤ k) :
    Nat.count Nat.Prime (k + 1) + k ≤ Nat.count Nat.Prime (k ^ 3 + 1) := by
  have hk1 : 1 < k := by omega
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk20R : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : 0 < Real.log k := Real.log_pos hkR
  have hlogcube : Real.log ((k:ℝ)^3) = 3 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL : Real.log k ≤ (k:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (k:ℝ) by linarith); linarith
  have hk3nn : (0:ℝ) ≤ (k:ℝ)^3 := by positivity
  have hk3one : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ (by linarith)
  have hlogcube1 : Real.log ((k:ℝ)^3 + 1) ≤ Real.log 2 + 3 * Real.log k := by
    have h1 : (k:ℝ)^3 + 1 ≤ 2 * (k:ℝ)^3 := by linarith [hk3one]
    calc Real.log ((k:ℝ)^3+1) ≤ Real.log (2 * (k:ℝ)^3) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log ((k:ℝ)^3) := by rw [Real.log_mul (by norm_num) (by positivity)]
      _ = Real.log 2 + 3 * Real.log k := by rw [hlogcube]
  have hcubic : 6*(k:ℝ)^2 + 6*(k:ℝ) + 1 ≤ (k:ℝ)^3 / 2 := by
    nlinarith only [hk20R, mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 20 by linarith)
        (sq_nonneg (k : ℝ)), (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e2 : 6*(k:ℝ)*Real.log k ≤ 6*(k:ℝ)^2 := by nlinarith only [hL, (Nat.cast_nonneg _ : 0 ≤ ↑k)]
  have e4 : Real.log ((k:ℝ)^3+1) ≤ 1 + 3*(k:ℝ) := by linarith only [hlogcube1, hL, hlog2le]
  have hk3log2 : (k:ℝ)^3/2 ≤ (k:ℝ)^3 * Real.log 2 := by nlinarith only [hlog2, hk3nn]
  have hkey : (2*(k:ℝ)+1)*(3*Real.log k) ≤ (k:ℝ)^3 * Real.log 2 - Real.log ((k:ℝ)^3+1) := by
    linarith only [hk3log2, e2, hcubic, hlogcube1, hL, hlog2le]
  have hpi := Chebyshev.pi_ge (k ^ 3)
  rw [show ((k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 3 by norm_cast] at hpi
  rw [hlogcube] at hpi
  have h3logk : 0 < 3 * Real.log k := by linarith
  have hpi2 : 2*(k:ℝ)+1 ≤ (Nat.primeCounting (k^3):ℝ) := by
    refine le_trans ?_ hpi
    rw [le_div_iff₀ h3logk]; exact hkey
  have hpc : Nat.primeCounting (k ^ 3) = Nat.count Nat.Prime (k ^ 3 + 1) := rfl
  have hnat : 2 * k + 1 ≤ Nat.primeCounting (k^3) := by
    have : (2*k+1 : ℝ) ≤ (Nat.primeCounting (k^3):ℝ) := by linarith [hpi2]
    exact_mod_cast this
  have hcnt : Nat.count Nat.Prime (k + 1) ≤ k + 1 := Nat.count_le Nat.Prime
  rw [← hpc]; omega
theorem std_sup_le_cube (k : ℕ) (hk : 20 ≤ k) :
    ((Finset.univ : Finset (Fin k)).image (stdSeq k)).sup id ≤ k ^ 3 := by
  have hcnt := count_le_count_cube k hk
  apply Finset.sup_le
  intro h hh
  simp only [id_eq]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
  rw [← Nat.lt_succ_iff]
  refine (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp ?_
  change firstIdxAboveK k + (i : ℕ) < Nat.count Nat.Prime (k ^ 3 + 1)
  unfold firstIdxAboveK
  have := i.isLt
  omega
class TupleChoice where
  tup : (k : ℕ) → Fin k → ℕ
  inj : ∀ k, Function.Injective (tup k)
  admissible : ∀ k, Admissible ((Finset.univ : Finset (Fin k)).image (tup k))
  sup_cube : ∀ k, 20 ≤ k → ((Finset.univ : Finset (Fin k)).image (tup k)).sup id ≤ k ^ 3
noncomputable instance (priority := low) stdTuple : TupleChoice :=
  ⟨stdSeq, stdSeq_injective, std_admissible, std_sup_le_cube⟩
section Tuple
variable [TupleChoice]
noncomputable def hSeq (k : ℕ) (i : Fin k) : ℕ := TupleChoice.tup k i
noncomputable def H (k : ℕ) : Finset ℕ := (Finset.univ : Finset (Fin k)).image (hSeq k)
theorem hSeq_injective (k : ℕ) : Function.Injective (hSeq k) := TupleChoice.inj k
theorem hSeq_mem_H (k : ℕ) (i : Fin k) : hSeq k i ∈ H k :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)
theorem H_admissible (k : ℕ) : Admissible (H k) := TupleChoice.admissible k
noncomputable def D₀ (k : ℕ) : ℕ := max (k ^ 3) ((H k).sup id)
noncomputable def W (k : ℕ) : ℕ := primorial (D₀ k)
omit [TupleChoice] in
lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq))
    (fun p hp => (hs p hp).squarefree)
theorem W_squarefree (k : ℕ) : Squarefree (W k) := by
  unfold W primorial
  exact prod_primes_squarefree (fun _p hp => (Finset.mem_filter.mp hp).2)
theorem exists_nu0W (k W' : ℕ) (hW' : W' ≠ 0) :
    ∃ ν₀ : ℕ, ∀ h ∈ H k, Nat.Coprime (ν₀ + h) W' := by
  have hex : ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H k, ¬ p ∣ (r + h) := by
    intro p hp
    obtain ⟨a, ha⟩ := H_admissible k p hp
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    refine ⟨(-a).val, fun h hh hdvd => ?_⟩
    have : ((-a).val + h : ZMod p) = 0 := by
      have := (ZMod.natCast_eq_zero_iff ((-a).val + h) p).mpr hdvd
      exact_mod_cast this
    rw [ZMod.natCast_val, ZMod.cast_id] at this
    have haux : (h : ZMod p) = a := by linear_combination this
    exact ha h hh haux
  suffices hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∃ ν₀ : ℕ, ∀ h ∈ H k, ∀ p ∈ s, ¬ p ∣ (ν₀ + h) by
    obtain ⟨ν₀, hν₀⟩ := hgen W'.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine ⟨ν₀, fun h hh => ?_⟩
    apply Nat.coprime_of_dvd
    intro p hpp hpdvd hpdvdW
    exact hν₀ h hh p (Nat.mem_primeFactors.mpr ⟨hpp, hpdvdW, hW'⟩) hpdvd
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨0, fun _ _ p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert p s hps ih =>
    intro hprimes
    have hpp : p.Prime := hprimes p (Finset.mem_insert_self p s)
    have hsprimes : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    obtain ⟨ν₁, hν₁⟩ := ih hsprimes
    obtain ⟨r, hr⟩ := hex p hpp
    set M := ∏ q ∈ s, q with hM
    have hMcop : p.Coprime M := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpp (hsprimes q hq)).mpr (by rintro rfl; exact hps hq)
    obtain ⟨ν₀, hν₀p, hν₀M⟩ := Nat.chineseRemainder hMcop r ν₁
    refine ⟨ν₀, fun h hh q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with hqp | hqs
    · intro hdvd
      rw [hqp] at hdvd
      have h1 : ν₀ + h ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
      have h2 : ν₀ + h ≡ r + h [MOD p] := hν₀p.add_right h
      exact hr h hh (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans h1))
    · intro hdvd
      have hqM : q ∣ M := Finset.dvd_prod_of_mem _ hqs
      have h1 : ν₀ + h ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hdvd
      have h2 : ν₀ + h ≡ ν₁ + h [MOD q] := (hν₀M.of_dvd hqM).add_right h
      exact hν₁ h hh q hqs (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans h1))
theorem exists_nu0 (k : ℕ) :
    ∃ ν₀ : ℕ, ∀ h ∈ H k, Nat.Coprime (ν₀ + h) (W k) :=
  exists_nu0W k (W k) (W_squarefree k).ne_zero
theorem hSeq_le_D₀ (k : ℕ) (i : Fin k) : hSeq k i ≤ D₀ k :=
  le_trans (Finset.le_sup (f := id) (hSeq_mem_H k i)) (le_max_right _ _)
end Tuple
end Salt.Maynard
end

-- Salt.Maynard.Compat
section
namespace Salt.Maynard
variable [TupleChoice]
theorem D₀_lt_of_prime_dvd_coprime {k m : ℕ} (hm : Nat.Coprime m (W k))
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : D₀ k < p := by
  by_contra hle
  push Not at hle
  have hpW : p ∣ W k := by
    unfold W
    exact hp.dvd_primorial_iff.mpr hle
  have hp1 : p ∣ 1 := hm ▸ Nat.dvd_gcd hpm hpW
  exact Nat.Prime.one_lt hp |>.ne' (Nat.dvd_one.mp hp1)
theorem not_common_prime_cross {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    {n p : ℕ} (hp : p.Prime) (hpD : D₀ k < p)
    (h1 : p ∣ (n + hSeq k i)) (h2 : p ∣ (n + hSeq k j)) : False := by
  have _hp_pos : 0 < p := hp.pos
  have h1' : (p : ℤ) ∣ ((n : ℤ) + (hSeq k i : ℤ)) := by exact_mod_cast h1
  have h2' : (p : ℤ) ∣ ((n : ℤ) + (hSeq k j : ℤ)) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ ((hSeq k i : ℤ) - (hSeq k j : ℤ)) := by
    have := dvd_sub h1' h2'
    simpa using this
  have hne : ((hSeq k i : ℤ) - (hSeq k j : ℤ)) ≠ 0 := by
    have : hSeq k i ≠ hSeq k j := fun h => hij (hSeq_injective k h)
    intro hz
    apply this
    have : (hSeq k i : ℤ) = (hSeq k j : ℤ) := by linarith [sub_eq_zero.mp hz]
    exact_mod_cast this
  have hle : (p : ℤ).natAbs ≤ ((hSeq k i : ℤ) - (hSeq k j : ℤ)).natAbs :=
    Int.natAbs_le_of_dvd_ne_zero hdvd hne
  have hiD : hSeq k i ≤ D₀ k := hSeq_le_D₀ k i
  have hjD : hSeq k j ≤ D₀ k := hSeq_le_D₀ k j
  have hbound : ((hSeq k i : ℤ) - (hSeq k j : ℤ)).natAbs ≤ D₀ k := by
    omega
  rw [Int.natAbs_natCast] at hle
  omega
end Salt.Maynard
end

-- Salt.Maynard.CongCount
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
omit [TupleChoice] in
lemma modEq_prod_of_pairwise_coprime {ι : Type*} {a b : ℕ}
    (m : ι → ℕ) :
    ∀ (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) →
      (∀ i ∈ s, a ≡ b [MOD m i]) →
      a ≡ b [MOD ∏ i ∈ s, m i] := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro _ _; simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | insert x s hx ih =>
    intro hcop h
    rw [Finset.prod_insert hx]
    have hxmod : a ≡ b [MOD m x] := h x (Finset.mem_insert_self x s)
    have hrest : a ≡ b [MOD ∏ i ∈ s, m i] := by
      refine ih (fun i hi j hj hij => ?_) (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcopr : Nat.Coprime (m x) (∏ i ∈ s, m i) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hx hj)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcopr).mp ⟨hxmod, hrest⟩
noncomputable def congCountTuple (k K₀ N : ℕ) (ν₀ : ℕ) (d e : Fin k → ℕ) : ℕ :=
  ((Finset.Ioc N (K₀ * N)).filter
    (fun n => n % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))).card
theorem congCountTuple_collision (k K₀ N ν₀ : ℕ) (d e : Fin k → ℕ)
    (hd : ∀ i, Nat.Coprime (d i) (W k)) (_he : ∀ i, Nat.Coprime (e i) (W k))
    {i j : Fin k} (hij : i ≠ j) (hcol : ¬ Nat.Coprime (d i) (e j)) :
    congCountTuple k K₀ N ν₀ d e = 0 := by
  unfold congCountTuple
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _hn
  rintro ⟨_hnW, hdvd⟩
  obtain ⟨p, hp, hpdi, hpej⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcol
  have hpNat : p.Prime := hp
  have hpD : D₀ k < p := D₀_lt_of_prime_dvd_coprime (hd i) hpNat hpdi
  have h1 : p ∣ (n + hSeq k i) :=
    (dvd_trans hpdi (Nat.dvd_lcm_left (d i) (e i))).trans (hdvd i)
  have h2 : p ∣ (n + hSeq k j) :=
    (dvd_trans hpej (Nat.dvd_lcm_right (d j) (e j))).trans (hdvd j)
  exact not_common_prime_cross hij hpNat hpD h1 h2
theorem congCountTuple_approx (k K₀ N ν₀ : ℕ) (d e : Fin k → ℕ)
    (hK₀ : 1 ≤ K₀)
    (hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i))
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)))
    (hsol : ∃ c : ℕ, c % W k = ν₀ % W k ∧
      ∀ i, Nat.lcm (d i) (e i) ∣ (c + hSeq k i)) :
    |(congCountTuple k K₀ N ν₀ d e : ℝ)
       - ((K₀ - 1) * N : ℝ) / (W k * ∏ i, Nat.lcm (d i) (e i) : ℕ)|
      ≤ 2 ^ (k + 1) := by
  set M : ℕ := W k * ∏ i, Nat.lcm (d i) (e i) with hMdef
  obtain ⟨c, hcW, hclcm⟩ := hsol
  have hWpos : 0 < W k := Nat.pos_of_ne_zero (W_squarefree k).ne_zero
  have hprodpos : 0 < ∏ i, Nat.lcm (d i) (e i) := Finset.prod_pos (fun i _ => hlcmpos i)
  have hMpos : 0 < M := by rw [hMdef]; exact Nat.mul_pos hWpos hprodpos
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hcopWprod : Nat.Coprime (W k) (∏ i, Nat.lcm (d i) (e i)) :=
    Nat.Coprime.prod_right (fun i _ => hcopW i)
  have hPiff : ∀ n : ℕ,
      (n % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))
        ↔ n ≡ c [MOD M] := by
    intro n
    constructor
    · rintro ⟨hnW, hnlcm⟩
      have h1 : n ≡ c [MOD W k] := hnW.trans hcW.symm
      have h2 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          n ≡ c [MOD Nat.lcm (d i) (e i)] := by
        intro i _
        have hn0 : n + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
          Nat.modEq_zero_iff_dvd.mpr (hnlcm i)
        have hc0 : c + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
          Nat.modEq_zero_iff_dvd.mpr (hclcm i)
        exact Nat.ModEq.add_right_cancel' (hSeq k i) (hn0.trans hc0.symm)
      have h2prod : n ≡ c [MOD ∏ i, Nat.lcm (d i) (e i)] :=
        modEq_prod_of_pairwise_coprime _ Finset.univ
          (fun i _ j _ hij => hcoplcm i j hij) h2
      rw [hMdef]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcopWprod).mp ⟨h1, h2prod⟩
    · intro hn
      have hWdvd : W k ∣ M := by rw [hMdef]; exact dvd_mul_right (W k) _
      have h1 : n ≡ c [MOD W k] := hn.of_dvd hWdvd
      refine ⟨(h1 : n % W k = c % W k).trans hcW, fun i => ?_⟩
      have hlcmdvdM : Nat.lcm (d i) (e i) ∣ M := by
        rw [hMdef]
        exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ (W k))
      have hi : n ≡ c [MOD Nat.lcm (d i) (e i)] := hn.of_dvd hlcmdvdM
      have hc0 : c + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
        Nat.modEq_zero_iff_dvd.mpr (hclcm i)
      exact Nat.modEq_zero_iff_dvd.mp ((hi.add_right (hSeq k i)).trans hc0)
  have hfilter : ∀ n : ℕ,
      (n % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))
        ↔ n % M ∈ ({c % M} : Finset ℕ) := by
    intro n
    rw [Finset.mem_singleton]
    exact hPiff n
  have hCT : congCountTuple k K₀ N ν₀ d e
      = ((Finset.Ioc N (K₀ * N)).filter
          (fun n => n % M ∈ ({c % M} : Finset ℕ))).card := by
    unfold congCountTuple
    congr 1
    exact Finset.filter_congr (fun n _ => hfilter n)
  have hNle : N ≤ K₀ * N := Nat.le_mul_of_pos_left N hK₀
  have hsplit : Finset.Icc 1 (K₀ * N) = Finset.Icc 1 N ∪ Finset.Ioc N (K₀ * N) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N (K₀ * N)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_Ioc] at hx'; omega
  have hadd : congCount M ({c % M}) (K₀ * N)
      = ((Finset.Ioc N (K₀ * N)).filter
          (fun n => n % M ∈ ({c % M} : Finset ℕ))).card
        + congCount M ({c % M}) N := by
    unfold congCount
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    omega
  have hcteq : (congCountTuple k K₀ N ν₀ d e : ℝ)
      = (congCount M ({c % M}) (K₀ * N) : ℝ) - (congCount M ({c % M}) N : ℝ) := by
    rw [hCT]
    have hcast : (congCount M ({c % M}) (K₀ * N) : ℝ)
        = (((Finset.Ioc N (K₀ * N)).filter
              (fun n => n % M ∈ ({c % M} : Finset ℕ))).card : ℝ)
          + (congCount M ({c % M}) N : ℝ) := by exact_mod_cast hadd
    linarith
  have hcardR : ((({c % M} : Finset ℕ) ∩ Finset.range M).card : ℝ) = 1 := by
    have hmem : c % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt _ hMpos)
    rw [Finset.singleton_inter_of_mem hmem, Finset.card_singleton]; norm_num
  have hb1 := congCount_bound M ({c % M}) hMpos (K₀ * N)
  have hb2 := congCount_bound M ({c % M}) hMpos N
  rw [hcardR] at hb1 hb2
  set X : ℝ := (congCount M ({c % M}) (K₀ * N) : ℝ) - ↑(K₀ * N) * 1 / ↑M with hXdef
  set Y : ℝ := (congCount M ({c % M}) N : ℝ) - ↑N * 1 / ↑M with hYdef
  have hbound : |X - Y| ≤ 2 :=
    calc |X - Y| ≤ |X - 0| + |0 - Y| := abs_sub_le X 0 Y
      _ = |X| + |Y| := by rw [sub_zero, zero_sub, abs_neg]
      _ ≤ 1 + 1 := add_le_add hb1 hb2
      _ = 2 := by norm_num
  have hgoaleq : (congCountTuple k K₀ N ν₀ d e : ℝ) - ((K₀ - 1) * N : ℝ) / ↑M
      = X - Y := by
    rw [hcteq, hXdef, hYdef]
    push_cast
    field_simp
    ring
  rw [hgoaleq]
  have h2pow : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) 2
  exact hbound.trans h2pow
end Salt.Maynard
end

-- Salt.Maynard.KSieve
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
def kSieveIndex (k R W : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range R)).filter
    (fun r => (∀ i, Squarefree (r i)) ∧
              (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
              (∀ i, Nat.Coprime (r i) W) ∧
              (∏ i, r i < R))
omit [TupleChoice] in
theorem Squarefree.pos {n : ℕ} (hn : Squarefree n) : 0 < n :=
  Nat.pos_of_ne_zero hn.ne_zero
omit [TupleChoice] in
theorem mem_kSieveIndex_iff {k R W : ℕ} (r : Fin k → ℕ) :
    r ∈ kSieveIndex k R W ↔
      (∀ i, Squarefree (r i)) ∧ (∀ i j, i ≠ j → Nat.Coprime (r i) (r j)) ∧
      (∀ i, Nat.Coprime (r i) W) ∧ (∏ i, r i < R) := by
  unfold kSieveIndex
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hpred⟩
    exact hpred
  · intro hpred
    refine ⟨?_, hpred⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hprod : r i ≤ ∏ j, r j :=
      Finset.single_le_prod' (fun j _ => Squarefree.pos (hpred.1 j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt hprod hpred.2.2.2
omit [TupleChoice] in
theorem kSieveIndex_coord_lt {k R W : ℕ} {r} (hr : r ∈ kSieveIndex k R W)
    (i : Fin k) : r i < R := by
  rw [mem_kSieveIndex_iff] at hr
  have hprod : r i ≤ ∏ j, r j :=
    Finset.single_le_prod' (fun j _ => Squarefree.pos (hr.1 j)) (Finset.mem_univ i)
  exact lt_of_le_of_lt hprod hr.2.2.2
omit [TupleChoice] in
theorem kSieveIndex_coord_pos {k R W : ℕ} {r} (hr : r ∈ kSieveIndex k R W)
    (i : Fin k) : 0 < r i := by
  rw [mem_kSieveIndex_iff] at hr
  exact Squarefree.pos (hr.1 i)
end Salt.Maynard
end

-- Salt.Brun.SelbergPort
section
open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.omega
namespace Salt.SelbergPort
variable (s : SelbergSieve)
theorem sum_over_dvd_ite {α} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 := by
  rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm; revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on {n | Squarefree n}
    (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, Finset.sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime,
        hmul]
      apply Nat.coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw [Nat.mem_divisors] at h; exact absurd ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩ h
  · rw [if_neg hl, Finset.sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]; by_contra h; rw [← h] at hd; exact hl (Nat.dvd_of_mem_divisors hd)
end Salt.SelbergPort
end

-- Salt.Maynard.Diagonal
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
theorem sum_move3 {α β γ δ : Type*} [AddCommMonoid δ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (F : α → β → γ → δ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c)
      = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, F a b c := by
  rw [← Finset.sum_product']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  exact Finset.sum_product' A B (fun a b => F a b c)
private theorem sum_move4 {α δ : Type*} [AddCommMonoid δ] (A : Finset α)
    (F : α → α → α → α → δ) :
    (∑ d ∈ A, ∑ e ∈ A, ∑ r ∈ A, ∑ s ∈ A, F d e r s)
      = ∑ r ∈ A, ∑ s ∈ A, ∑ d ∈ A, ∑ e ∈ A, F d e r s := by
  calc (∑ d ∈ A, ∑ e ∈ A, ∑ r ∈ A, ∑ s ∈ A, F d e r s)
      = ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A, F p.1 p.2 q.1 q.2 := by
        rw [← Finset.sum_product']
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_product']
    _ = ∑ q ∈ A ×ˢ A, ∑ p ∈ A ×ˢ A, F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ r ∈ A, ∑ s ∈ A, ∑ d ∈ A, ∑ e ∈ A, F d e r s := by
        rw [Finset.sum_product' A A (fun a b => ∑ p ∈ A ×ˢ A, F p.1 p.2 a b)]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        exact Finset.sum_product' A A (fun d e => F d e r s)
omit [TupleChoice] in
theorem kernel1 {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) :
    (∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
        ((μ d : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) * (Nat.gcd d e : ℝ))
      = if r = s then (Nat.totient r : ℝ) else 0 := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hs0 : s ≠ 0 := hs.ne_zero
  have hgcd : ∀ d ∈ r.divisors, ∀ e ∈ s.divisors,
      (Nat.gcd d e : ℝ)
        = ∑ u ∈ r.divisors, if u ∣ d ∧ u ∣ e then (Nat.totient u : ℝ) else 0 := by
    intro d hd e _
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hgr : Nat.gcd d e ∣ r := (Nat.gcd_dvd_left d e).trans hdr
    have hsum : (∑ u ∈ (Nat.gcd d e).divisors, (Nat.totient u : ℝ)) = (Nat.gcd d e : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Nat.sum_totient _
    rw [← hsum, Salt.SelbergPort.sum_over_dvd_ite hr0 hgr]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Nat.dvd_gcd_iff]
  have hsub : (∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
          ((μ d : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) * (Nat.gcd d e : ℝ))
        = ∑ d ∈ r.divisors, ∑ e ∈ s.divisors, ∑ u ∈ r.divisors,
            if u ∣ d ∧ u ∣ e then
              ((μ d : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) * (Nat.totient u : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro e he
    rw [hgcd d hd e he, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [mul_ite_zero]
  calc
    (∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
          ((μ d : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) * (Nat.gcd d e : ℝ))
        = ∑ u ∈ r.divisors, ∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
            if u ∣ d ∧ u ∣ e then
              ((μ d : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) * (Nat.totient u : ℝ) else 0 := by
        rw [hsub, sum_move3]
    _ = ∑ u ∈ r.divisors,
          (Nat.totient u : ℝ)
            * (∑ d ∈ r.divisors, if u ∣ d then ((μ d : ℤ) : ℝ) else 0)
            * (∑ e ∈ s.divisors, if u ∣ e then ((μ e : ℤ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro u _
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        rw [ite_zero_mul_ite_zero, mul_ite_zero]
        split_ifs with h <;> ring
    _ = ∑ u ∈ r.divisors,
          (Nat.totient u : ℝ)
            * (if u = r then ((μ u : ℤ) : ℝ) else 0)
            * (if u = s then ((μ u : ℤ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro u _
        have h1 : (∑ d ∈ r.divisors, if u ∣ d then ((μ d : ℤ) : ℝ) else 0)
            = if u = r then ((μ u : ℤ) : ℝ) else 0 := by
          exact_mod_cast Salt.SelbergPort.moebius_inv_dvd_lower_bound u r hr
        have h2 : (∑ e ∈ s.divisors, if u ∣ e then ((μ e : ℤ) : ℝ) else 0)
            = if u = s then ((μ u : ℤ) : ℝ) else 0 := by
          exact_mod_cast Salt.SelbergPort.moebius_inv_dvd_lower_bound u s hs
        rw [h1, h2]
    _ = if r = s then (Nat.totient r : ℝ) else 0 := by
        by_cases hrs : r = s
        · subst hrs
          rw [if_pos rfl]
          rw [Finset.sum_eq_single r]
          · rw [if_pos rfl]
            have hμ : ((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) = 1 := by
              have : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
                rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr,
                  Int.cast_one]
              nlinarith [this]
            rw [show (Nat.totient r : ℝ) * ((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ)
                  = (Nat.totient r : ℝ) * (((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ)) from by ring,
              hμ, mul_one]
          · intro u _ hur
            simp [hur]
          · intro hr'
            exact absurd (Nat.mem_divisors_self r hr0) hr'
        · rw [if_neg hrs]
          apply Finset.sum_eq_zero
          intro u _
          rcases eq_or_ne u r with hur | hur
          · subst hur; simp [hrs]
          · simp [hur]
omit [TupleChoice] in
theorem kernelK {k : ℕ} {r s : Fin k → ℕ}
    (hr : ∀ i, Squarefree (r i)) (hs : ∀ i, Squarefree (s i)) :
    (∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
        ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
          ∏ i, ((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ))
      = if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0 := by
  calc
    (∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
        ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
          ∏ i, ((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ))
        = ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
            ∏ i, ∑ e_i ∈ (s i).divisors,
              ((μ (d i) : ℤ) : ℝ) * ((μ e_i : ℤ) : ℝ) * (Nat.gcd (d i) e_i : ℝ) := by
        apply Finset.sum_congr rfl; intro d _
        exact (Finset.prod_univ_sum (fun i => (s i).divisors)
          (fun i e_i => ((μ (d i) : ℤ) : ℝ) * ((μ e_i : ℤ) : ℝ) * (Nat.gcd (d i) e_i : ℝ))).symm
    _ = ∏ i, ∑ d_i ∈ (r i).divisors, ∑ e_i ∈ (s i).divisors,
          ((μ d_i : ℤ) : ℝ) * ((μ e_i : ℤ) : ℝ) * (Nat.gcd d_i e_i : ℝ) := by
        exact (Finset.prod_univ_sum (fun i => (r i).divisors)
          (fun i d_i => ∑ e_i ∈ (s i).divisors,
            ((μ d_i : ℤ) : ℝ) * ((μ e_i : ℤ) : ℝ) * (Nat.gcd d_i e_i : ℝ))).symm
    _ = ∏ i, (if r i = s i then (Nat.totient (r i) : ℝ) else 0) := by
        apply Finset.prod_congr rfl; intro i _
        exact kernel1 (hr i) (hs i)
    _ = if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0 := by
        by_cases hrs : r = s
        · rw [if_pos hrs]
          apply Finset.prod_congr rfl; intro i _
          rw [if_pos (congrFun hrs i)]
        · rw [if_neg hrs]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hrs
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
omit [TupleChoice] in
theorem sum_ksieve_guarded_eq {k R W : ℕ} {r : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R W) (F : (Fin k → ℕ) → ℝ) :
    (∑ d ∈ kSieveIndex k R W, if ∀ i, d i ∣ r i then F d else 0)
      = ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors), F d := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  obtain ⟨hrsq, hrcop, hrcopW, hrprod⟩ := (mem_kSieveIndex_iff r).mp hr
  ext d
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hdvd⟩ i
    exact ⟨hdvd i, (kSieveIndex_coord_pos hr i).ne'⟩
  · intro h
    refine ⟨?_, fun i => (h i).1⟩
    rw [mem_kSieveIndex_iff]
    refine ⟨fun i => (hrsq i).squarefree_of_dvd (h i).1, ?_, ?_, ?_⟩
    · intro i j hij
      exact ((hrcop i j hij).coprime_dvd_left (h i).1).coprime_dvd_right (h j).1
    · intro i
      exact (hrcopW i).coprime_dvd_left (h i).1
    · have hdvd : (∏ i, d i) ∣ ∏ i, r i :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => (h i).1)
      have hpos : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => kSieveIndex_coord_pos hr i)
      exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hrprod
noncomputable def wSum (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ r ∈ kSieveIndex k R W,
    (if ∀ i, u i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
noncomputable def lam (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)) * wSum k R W y d
omit [TupleChoice] in
theorem s1_diagonalisation (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (_hy : ∀ r, r ∉ kSieveIndex k R W → y r = 0) :
    ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
      = ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  have hΦpos : ∀ {v : Fin k → ℕ}, v ∈ kSieveIndex k R W →
      (0 : ℝ) < ∏ i, (Nat.totient (v i) : ℝ) := by
    intro v hv
    apply Finset.prod_pos; intro i _
    exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos hv i)
  have stepA : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
        = wSum k R W y d * wSum k R W y e *
            ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)) := by
    intro d hd e he
    have hlcmprod : (∏ i, (Nat.lcm (d i) (e i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      have hpos : 0 < Nat.lcm (d i) (e i) :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (kSieveIndex_coord_pos hd i).ne'
          (kSieveIndex_coord_pos he i).ne')
      exact_mod_cast hpos.ne'
    have hcoord : (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ))
          * (∏ i, ((μ (e i) : ℤ) : ℝ) * (e i : ℝ))
        = (∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
          * (∏ i, (Nat.lcm (d i) (e i) : ℝ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      have hgl : (Nat.gcd (d i) (e i) : ℝ) * (Nat.lcm (d i) (e i) : ℝ)
          = (d i : ℝ) * (e i : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.gcd_mul_lcm]
      calc ((μ (d i) : ℤ) : ℝ) * (d i : ℝ) * (((μ (e i) : ℤ) : ℝ) * (e i : ℝ))
          = ((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * ((d i : ℝ) * (e i : ℝ)) := by ring
        _ = ((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ)
              * ((Nat.gcd (d i) (e i) : ℝ) * (Nat.lcm (d i) (e i) : ℝ)) := by rw [hgl]
        _ = ((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)
              * (Nat.lcm (d i) (e i) : ℝ) := by ring
    rw [lam, lam, div_eq_iff hlcmprod]
    rw [show (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)) * wSum k R W y d
            * ((∏ i, ((μ (e i) : ℤ) : ℝ) * (e i : ℝ)) * wSum k R W y e)
          = wSum k R W y d * wSum k R W y e
            * ((∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ))
               * (∏ i, ((μ (e i) : ℤ) : ℝ) * (e i : ℝ))) from by ring]
    rw [hcoord]; ring
  have hL : (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ))
      = ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
          wSum k R W y d * wSum k R W y e *
            ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)) := by
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro e he
    exact stepA d hd e he
  have hExpand : (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        wSum k R W y d * wSum k R W y e *
          ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
      = ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
          ∑ r ∈ kSieveIndex k R W, ∑ s ∈ kSieveIndex k R W,
            (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
            * (if ∀ i, e i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0)
            * ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)) := by
    apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro e _
    rw [wSum, wSum, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul]
  have hInner : ∀ r ∈ kSieveIndex k R W, ∀ s ∈ kSieveIndex k R W,
      (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
        * (if ∀ i, e i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0)
        * ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
        = (y r / ∏ i, (Nat.totient (r i) : ℝ)) * (y s / ∏ i, (Nat.totient (s i) : ℝ))
            * (if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0) := by
    intro r hr s hs
    have hrsq : ∀ i, Squarefree (r i) := fun i => ((mem_kSieveIndex_iff r).mp hr).1 i
    have hssq : ∀ i, Squarefree (s i) := fun i => ((mem_kSieveIndex_iff s).mp hs).1 i
    calc
      (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
        * (if ∀ i, e i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0)
        * ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
          = ∑ d ∈ kSieveIndex k R W,
              (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0) *
                ((y s / ∏ i, (Nat.totient (s i) : ℝ)) *
                  ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
                    ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ)
                      * (Nat.gcd (d i) (e i) : ℝ))) := by
            apply Finset.sum_congr rfl; intro d _
            have hin : (∑ e ∈ kSieveIndex k R W,
                  (if ∀ i, e i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0)
                  * ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
                = (y s / ∏ i, (Nat.totient (s i) : ℝ)) *
                    ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
                      ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ)
                        * (Nat.gcd (d i) (e i) : ℝ)) := by
              rw [← sum_ksieve_guarded_eq hs (fun e =>
                ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro e _
              split_ifs with h <;> ring
            rw [← hin, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            ring
      _ = (y s / ∏ i, (Nat.totient (s i) : ℝ)) *
            ∑ d ∈ kSieveIndex k R W,
              (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0) *
                ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
                  ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ)
                    * (Nat.gcd (d i) (e i) : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ = (y s / ∏ i, (Nat.totient (s i) : ℝ)) *
            ((y r / ∏ i, (Nat.totient (r i) : ℝ)) *
              ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
                ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
                  ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ)
                    * (Nat.gcd (d i) (e i) : ℝ))) := by
            congr 1
            rw [← sum_ksieve_guarded_eq hr (fun d =>
              ∑ e ∈ Fintype.piFinset (fun i => (s i).divisors),
                ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _
            split_ifs with h <;> ring
      _ = (y r / ∏ i, (Nat.totient (r i) : ℝ)) * (y s / ∏ i, (Nat.totient (s i) : ℝ))
            * (if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0) := by
            rw [kernelK hrsq hssq]; ring
  rw [hL, hExpand, sum_move4]
  have hRS : (∑ r ∈ kSieveIndex k R W, ∑ s ∈ kSieveIndex k R W,
        ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
          (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0)
          * (if ∀ i, e i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0)
          * ∏ i, (((μ (d i) : ℤ) : ℝ) * ((μ (e i) : ℤ) : ℝ) * (Nat.gcd (d i) (e i) : ℝ)))
      = ∑ r ∈ kSieveIndex k R W, ∑ s ∈ kSieveIndex k R W,
          (y r / ∏ i, (Nat.totient (r i) : ℝ)) * (y s / ∏ i, (Nat.totient (s i) : ℝ))
            * (if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs
    exact hInner r hr s hs
  rw [hRS]
  apply Finset.sum_congr rfl; intro r hr
  have hΦr : (∏ i, (Nat.totient (r i) : ℝ)) ≠ 0 := (hΦpos hr).ne'
  have hcollapse : (∑ s ∈ kSieveIndex k R W,
        (y r / ∏ i, (Nat.totient (r i) : ℝ)) * (y s / ∏ i, (Nat.totient (s i) : ℝ))
          * (if r = s then ∏ i, (Nat.totient (r i) : ℝ) else 0))
      = ∑ s ∈ kSieveIndex k R W, if r = s then
          (y r / ∏ i, (Nat.totient (r i) : ℝ)) * (y s / ∏ i, (Nat.totient (s i) : ℝ))
            * (∏ i, (Nat.totient (r i) : ℝ)) else 0 := by
    apply Finset.sum_congr rfl; intro s _; rw [mul_ite_zero]
  rw [hcollapse, Finset.sum_ite_eq, if_pos hr]
  field_simp
end Salt.Maynard
end

-- Salt.Maynard.CrossCollision
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
def IsCollisionPair {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ ¬ Nat.Coprime (d i) (e j)
instance {k : ℕ} (d e : Fin k → ℕ) : Decidable (IsCollisionPair d e) := by
  unfold IsCollisionPair; infer_instance
noncomputable def s1Summand (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (d e : Fin k → ℕ) : ℝ :=
  lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
noncomputable def s1FullForm (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W, s1Summand k R W y d e
noncomputable def s1CollisionForm (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
    if IsCollisionPair d e then s1Summand k R W y d e else 0
noncomputable def s1CompatForm (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
    if IsCollisionPair d e then 0 else s1Summand k R W y d e
omit [TupleChoice] in
theorem s1_full_split (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) :
    s1CollisionForm k R W y + s1CompatForm k R W y = s1FullForm k R W y := by
  unfold s1CollisionForm s1CompatForm s1FullForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring
omit [TupleChoice] in
theorem s1_full_eq_yside (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hy : ∀ r, r ∉ kSieveIndex k R W → y r = 0) :
    s1FullForm k R W y
      = ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  unfold s1FullForm s1Summand
  exact s1_diagonalisation k R W y hy
omit [TupleChoice] in
theorem s1_compat_eq (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hy : ∀ r, r ∉ kSieveIndex k R W → y r = 0) :
    s1CompatForm k R W y
      = (∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
        - s1CollisionForm k R W y := by
  have hsplit := s1_full_split k R W y
  have hfull := s1_full_eq_yside k R W y hy
  rw [hfull] at hsplit
  linarith [hsplit]
omit [TupleChoice] in
theorem s1_yside_nonneg (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) :
    0 ≤ ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  apply Finset.sum_nonneg
  intro r hr
  apply div_nonneg (sq_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  exact_mod_cast (Nat.totient_pos.mpr (kSieveIndex_coord_pos hr i)).le
end Salt.Maynard
end

-- Salt.Maynard.CollisionQuant
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem mem_kSieveIndex_of_dvd {k R W : ℕ} {r d : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R W) (h : ∀ i, d i ∣ r i) : d ∈ kSieveIndex k R W := by
  obtain ⟨hrsq, hrcop, hrcopW, hrprod⟩ := (mem_kSieveIndex_iff r).mp hr
  rw [mem_kSieveIndex_iff]
  refine ⟨fun i => (hrsq i).squarefree_of_dvd (h i), ?_,
    fun i => (hrcopW i).coprime_dvd_left (h i), ?_⟩
  · intro i j hij
    exact ((hrcop i j hij).coprime_dvd_left (h i)).coprime_dvd_right (h j)
  · have hdvd : (∏ i, d i) ∣ ∏ i, r i :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => h i)
    have hpos : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => kSieveIndex_coord_pos hr i)
    exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hrprod
theorem D₀_lt_of_prime_dvd_coord {k R : ℕ} {r : Fin k → ℕ}
    (hr : r ∈ kSieveIndex k R (W k)) {p : ℕ} (hp : p.Prime) {i : Fin k}
    (hpi : p ∣ r i) : D₀ k < p :=
  D₀_lt_of_prime_dvd_coprime (((mem_kSieveIndex_iff r).mp hr).2.2.1 i) hp hpi
omit [TupleChoice] in
theorem prime_dvd_coord_unique {k R W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) {p : ℕ} (hp : p.Prime) {i i' : Fin k}
    (h1 : p ∣ d i) (h2 : p ∣ d i') : i = i' := by
  by_contra hne
  have hcop : Nat.Coprime (d i) (d i') := ((mem_kSieveIndex_iff d).mp hd).2.1 i i' hne
  have hone : p ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp hone)
private theorem prod_ite_mul {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (f : Fin k → ℝ) :
    (∏ i, if P i then f i else 0) = if ∀ i, P i then ∏ i, f i else 0 := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun i _ => if_pos (h i)
  · rw [if_neg h]
    obtain ⟨i, hPi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hPi)
private theorem prod_ite_one {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∏ x ∈ s, if P x then (1 : ℝ) else 0) = if ∀ x ∈ s, P x then 1 else 0 := by
  by_cases h : ∀ x ∈ s, P x
  · rw [if_pos h]
    exact Finset.prod_eq_one fun x hx => if_pos (h x hx)
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨hxs, hPx⟩ := Classical.not_imp.mp hx
    exact Finset.prod_eq_zero hxs (if_neg hPx)
omit [TupleChoice] in
theorem abs_moebius_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  have h : |μ n| ≤ 1 := by
    rw [ArithmeticFunction.abs_moebius]
    split_ifs <;> norm_num
  exact_mod_cast h
omit [TupleChoice] in
theorem sum_divisors_moebius_eq (n : ℕ) :
    (∑ t ∈ n.divisors, ((μ t : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ t ∈ n.divisors, μ t) = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.one_apply (R := ℤ) (x := n),
      ← ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.coe_mul_zeta_apply]
  calc (∑ t ∈ n.divisors, ((μ t : ℤ) : ℝ))
      = ((∑ t ∈ n.divisors, μ t : ℤ) : ℝ) := by push_cast; ring
    _ = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
    _ = if n = 1 then 1 else 0 := by split_ifs <;> simp
omit [TupleChoice] in
theorem sum_divisors_eq_sum_range {n M : ℕ} (hn : n ≠ 0) (hnM : n ≤ M)
    (f : ℕ → ℝ) :
    ∑ t ∈ n.divisors, f t
      = ∑ t ∈ Finset.range (M + 1), if t ∣ n then f t else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext t
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨htn, -⟩
    exact ⟨Nat.lt_succ_of_le (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htn) hnM), htn⟩
  · rintro ⟨-, htn⟩
    exact ⟨htn, hn⟩
def cRad {k : ℕ} (d e : Fin k → ℕ) : ℕ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, Nat.gcd (d ij.1) (e ij.2)
omit [TupleChoice] in
theorem cRad_pos {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    0 < cRad d e :=
  Finset.prod_pos fun ij _ =>
    Nat.gcd_pos_of_pos_left _ (kSieveIndex_coord_pos hd ij.1)
omit [TupleChoice] in
theorem cRad_eq_one_iff {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    cRad d e = 1 ↔ ¬ IsCollisionPair d e := by
  have hone : ∀ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
      1 ≤ Nat.gcd (d ij.1) (e ij.2) := fun ij _ =>
    Nat.gcd_pos_of_pos_left _ (kSieveIndex_coord_pos hd ij.1)
  rw [cRad, Finset.prod_eq_one_iff_of_one_le' hone]
  constructor
  · rintro h ⟨i, j, hij, hnc⟩
    exact hnc (h (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩))
  · intro h ij hij
    rw [Finset.mem_offDiag] at hij
    by_contra hnc
    exact h ⟨ij.1, ij.2, hij.2.2, hnc⟩
omit [TupleChoice] in
theorem prime_dvd_cRad_iff {k : ℕ} {d e : Fin k → ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ cRad d e
      ↔ ∃ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, p ∣ d ij.1 ∧ p ∣ e ij.2 := by
  rw [cRad, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨ij, hij, hdvd⟩
    exact ⟨ij, hij, Nat.dvd_gcd_iff.mp hdvd⟩
  · rintro ⟨ij, hij, h1, h2⟩
    exact ⟨ij, hij, Nat.dvd_gcd h1 h2⟩
omit [TupleChoice] in
theorem collision_indicator {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (he : e ∈ kSieveIndex k R W) {p : ℕ}
    (hp : p.Prime) :
    (if p ∣ cRad d e then (1 : ℝ) else 0)
      = ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          if p ∣ d ij.1 ∧ p ∣ e ij.2 then 1 else 0 := by
  by_cases hcol : p ∣ cRad d e
  · rw [if_pos hcol]
    obtain ⟨ij₀, hij₀, hdvd₀⟩ := (prime_dvd_cRad_iff hp).mp hcol
    rw [Finset.sum_eq_single_of_mem ij₀ hij₀ ?uniq, if_pos hdvd₀]
    case uniq =>
      intro ij _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext (prime_dvd_coord_unique hd hp h1 hdvd₀.1)
        (prime_dvd_coord_unique he hp h2 hdvd₀.2))
  · rw [if_neg hcol]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hcol ((prime_dvd_cRad_iff hp).mpr ⟨ij, hij, h1, h2⟩)
omit [TupleChoice] in
theorem lam_div_prod {k R W : ℕ} (y : (Fin k → ℕ) → ℝ) {d : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) :
    lam k R W y d / ∏ i, (d i : ℝ)
      = (∏ i, ((μ (d i) : ℤ) : ℝ)) * wSum k R W y d := by
  have hne : (∏ i, (d i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      exact_mod_cast (kSieveIndex_coord_pos hd i).ne'
  rw [lam, Finset.prod_mul_distrib, div_eq_iff hne]
  ring
omit [TupleChoice] in
theorem T_forced (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hy0 : ∀ r, r ∉ kSieveIndex k R W → y r = 0) (v : Fin k → ℕ) :
    ∑ d ∈ (kSieveIndex k R W).filter (fun d => ∀ i, v i ∣ d i),
        lam k R W y d / ∏ i, (d i : ℝ)
      = (∏ i, ((μ (v i) : ℤ) : ℝ)) * y v / ∏ i, (Nat.totient (v i) : ℝ) := by
  rw [Finset.sum_filter]
  calc ∑ d ∈ kSieveIndex k R W,
        (if ∀ i, v i ∣ d i then lam k R W y d / ∏ i, (d i : ℝ) else 0)
      = ∑ d ∈ kSieveIndex k R W, (if ∀ i, v i ∣ d i then
          (∏ i, ((μ (d i) : ℤ) : ℝ)) * wSum k R W y d else 0) := by
        apply Finset.sum_congr rfl; intro d hd
        split_ifs with h
        · exact lam_div_prod y hd
        · rfl
    _ = ∑ d ∈ kSieveIndex k R W, ∑ r ∈ kSieveIndex k R W,
          (if ∀ i, v i ∣ d i then (∏ i, ((μ (d i) : ℤ) : ℝ)) *
            (if ∀ i, d i ∣ r i then y r / ∏ i, (Nat.totient (r i) : ℝ) else 0) else 0) := by
        apply Finset.sum_congr rfl; intro d _
        split_ifs with h
        · rw [wSum, Finset.mul_sum]
        · rw [Finset.sum_const_zero]
    _ = ∑ r ∈ kSieveIndex k R W, ∑ d ∈ kSieveIndex k R W,
          (if ∀ i, d i ∣ r i then
            (if ∀ i, v i ∣ d i then ∏ i, ((μ (d i) : ℤ) : ℝ) else 0)
              * (y r / ∏ i, (Nat.totient (r i) : ℝ)) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro d _
        split_ifs <;> ring
    _ = ∑ r ∈ kSieveIndex k R W,
          ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
            (if ∀ i, v i ∣ d i then ∏ i, ((μ (d i) : ℤ) : ℝ) else 0)
              * (y r / ∏ i, (Nat.totient (r i) : ℝ)) := by
        apply Finset.sum_congr rfl; intro r hr
        exact sum_ksieve_guarded_eq hr (fun d =>
          (if ∀ i, v i ∣ d i then ∏ i, ((μ (d i) : ℤ) : ℝ) else 0)
            * (y r / ∏ i, (Nat.totient (r i) : ℝ)))
    _ = ∑ r ∈ kSieveIndex k R W,
          (if v = r then ∏ i, ((μ (v i) : ℤ) : ℝ) else 0)
            * (y r / ∏ i, (Nat.totient (r i) : ℝ)) := by
        apply Finset.sum_congr rfl; intro r hr
        have hrsq : ∀ i, Squarefree (r i) := fun i =>
          ((mem_kSieveIndex_iff r).mp hr).1 i
        rw [← Finset.sum_mul]
        congr 1
        calc ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
              (if ∀ i, v i ∣ d i then ∏ i, ((μ (d i) : ℤ) : ℝ) else 0)
            = ∑ d ∈ Fintype.piFinset (fun i => (r i).divisors),
                ∏ i, (if v i ∣ d i then ((μ (d i) : ℤ) : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro d _
              rw [prod_ite_mul]
          _ = ∏ i, ∑ d_i ∈ (r i).divisors,
                (if v i ∣ d_i then ((μ d_i : ℤ) : ℝ) else 0) :=
              (Finset.prod_univ_sum (fun i => (r i).divisors)
                (fun i d_i => if v i ∣ d_i then ((μ d_i : ℤ) : ℝ) else 0)).symm
          _ = ∏ i, (if v i = r i then ((μ (v i) : ℤ) : ℝ) else 0) := by
              apply Finset.prod_congr rfl; intro i _
              exact_mod_cast Salt.SelbergPort.moebius_inv_dvd_lower_bound (v i) (r i) (hrsq i)
          _ = if ∀ i, v i = r i then ∏ i, ((μ (v i) : ℤ) : ℝ) else 0 :=
              prod_ite_mul _ _
          _ = if v = r then ∏ i, ((μ (v i) : ℤ) : ℝ) else 0 := by
              congr 1
              rw [eq_iff_iff, ← funext_iff]
    _ = (∏ i, ((μ (v i) : ℤ) : ℝ)) * y v / ∏ i, (Nat.totient (v i) : ℝ) := by
        have hpt : ∀ r ∈ kSieveIndex k R W,
            (if v = r then ∏ i, ((μ (v i) : ℤ) : ℝ) else 0)
              * (y r / ∏ i, (Nat.totient (r i) : ℝ))
            = if v = r then (∏ i, ((μ (v i) : ℤ) : ℝ))
                * (y r / ∏ i, (Nat.totient (r i) : ℝ)) else 0 := by
          intro r _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq]
        by_cases hv : v ∈ kSieveIndex k R W
        · rw [if_pos hv, mul_div_assoc]
        · rw [if_neg hv, hy0 v hv, mul_zero, zero_div]
omit [TupleChoice] in
theorem prod_gcd_expand {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    (∏ i, (Nat.gcd (d i) (e i) : ℝ))
      = ∑ u ∈ kSieveIndex k R W,
          if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
            ∏ i, (Nat.totient (u i) : ℝ) else 0 := by
  set g : Fin k → ℕ := fun i => Nat.gcd (d i) (e i) with hg
  have hgd : ∀ i, g i ∣ d i := fun i => Nat.gcd_dvd_left _ _
  have hgmem : g ∈ kSieveIndex k R W := mem_kSieveIndex_of_dvd hd hgd
  have hguard : ∀ u : Fin k → ℕ,
      ((∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i)) ↔ (∀ i, u i ∣ g i) := by
    intro u
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Nat.dvd_gcd (h1 i) (h2 i)
    · intro h
      exact ⟨fun i => (h i).trans (Nat.gcd_dvd_left _ _),
        fun i => (h i).trans (Nat.gcd_dvd_right _ _)⟩
  calc (∏ i, (g i : ℝ))
      = ∏ i, ∑ u_i ∈ (g i).divisors, (Nat.totient u_i : ℝ) := by
        apply Finset.prod_congr rfl; intro i _
        symm
        rw [← Nat.cast_sum]
        exact_mod_cast Nat.sum_totient (g i)
    _ = ∑ u ∈ Fintype.piFinset (fun i => (g i).divisors),
          ∏ i, (Nat.totient (u i) : ℝ) :=
        Finset.prod_univ_sum (fun i => (g i).divisors)
          (fun _ u_i => (Nat.totient u_i : ℝ))
    _ = ∑ u ∈ kSieveIndex k R W,
          if ∀ i, u i ∣ g i then ∏ i, (Nat.totient (u i) : ℝ) else 0 :=
        (sum_ksieve_guarded_eq hgmem (fun u => ∏ i, (Nat.totient (u i) : ℝ))).symm
    _ = ∑ u ∈ kSieveIndex k R W,
          if (∀ i, u i ∣ d i) ∧ (∀ i, u i ∣ e i) then
            ∏ i, (Nat.totient (u i) : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro u _
        congr 1
        rw [eq_iff_iff]
        exact (hguard u).symm
private theorem ite_one_mul_ite_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0)
      = if P ∧ Q then (1 : ℝ) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
omit [TupleChoice] in
theorem inner_exact (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hy0 : ∀ r, r ∉ kSieveIndex k R W → y r = 0) (σ τ : Fin k → ℕ) :
    ∑ d ∈ (kSieveIndex k R W).filter (fun d => ∀ i, σ i ∣ d i),
      ∑ e ∈ (kSieveIndex k R W).filter (fun e => ∀ i, τ i ∣ e i),
        lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
      = ∑ u ∈ kSieveIndex k R W, (∏ i, (Nat.totient (u i) : ℝ))
          * ((∏ i, ((μ (Nat.lcm (u i) (σ i)) : ℤ) : ℝ))
              * y (fun i => Nat.lcm (u i) (σ i))
              / ∏ i, (Nat.totient (Nat.lcm (u i) (σ i)) : ℝ))
          * ((∏ i, ((μ (Nat.lcm (u i) (τ i)) : ℤ) : ℝ))
              * y (fun i => Nat.lcm (u i) (τ i))
              / ∏ i, (Nat.totient (Nat.lcm (u i) (τ i)) : ℝ)) := by
  classical
  have halg : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
        = (lam k R W y d / ∏ i, (d i : ℝ)) * (lam k R W y e / ∏ i, (e i : ℝ))
            * ∏ i, (Nat.gcd (d i) (e i) : ℝ) := by
    intro d hd e he
    have hdne : (∏ i, (d i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast (kSieveIndex_coord_pos hd i).ne'
    have hene : (∏ i, (e i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast (kSieveIndex_coord_pos he i).ne'
    have hlne : (∏ i, (Nat.lcm (d i) (e i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by
        have hpos : 0 < Nat.lcm (d i) (e i) := Nat.pos_of_ne_zero
          (Nat.lcm_ne_zero (kSieveIndex_coord_pos hd i).ne'
            (kSieveIndex_coord_pos he i).ne')
        exact_mod_cast hpos.ne'
    have hkey : (∏ i, (Nat.gcd (d i) (e i) : ℝ)) * (∏ i, (Nat.lcm (d i) (e i) : ℝ))
        = (∏ i, (d i : ℝ)) * (∏ i, (e i : ℝ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.gcd_mul_lcm]
    rw [div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff hlne (mul_ne_zero hdne hene)]
    linear_combination (-(lam k R W y d * lam k R W y e)) * hkey
  calc ∑ d ∈ (kSieveIndex k R W).filter (fun d => ∀ i, σ i ∣ d i),
      ∑ e ∈ (kSieveIndex k R W).filter (fun e => ∀ i, τ i ∣ e i),
        lam k R W y d * lam k R W y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)
      = ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W, ∑ u ∈ kSieveIndex k R W,
          (∏ i, (Nat.totient (u i) : ℝ))
            * ((if ∀ i, Nat.lcm (u i) (σ i) ∣ d i then (1:ℝ) else 0)
                * (lam k R W y d / ∏ i, (d i : ℝ)))
            * ((if ∀ i, Nat.lcm (u i) (τ i) ∣ e i then (1:ℝ) else 0)
                * (lam k R W y e / ∏ i, (e i : ℝ))) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d hd
        by_cases hσd : ∀ i, σ i ∣ d i
        · rw [if_pos hσd, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro e he
          by_cases hτe : ∀ i, τ i ∣ e i
          · rw [if_pos hτe, halg d hd e he, prod_gcd_expand hd he, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            by_cases hud : ∀ i, u i ∣ d i
            · by_cases hue : ∀ i, u i ∣ e i
              · rw [if_pos ⟨hud, hue⟩,
                  if_pos (fun i => Nat.lcm_dvd (hud i) (hσd i)),
                  if_pos (fun i => Nat.lcm_dvd (hue i) (hτe i))]
                ring
              · obtain ⟨i₀, hi₀⟩ := not_forall.mp hue
                rw [if_neg (fun h => hue h.2),
                  if_neg (fun h : ∀ i, Nat.lcm (u i) (τ i) ∣ e i =>
                    hi₀ ((Nat.dvd_lcm_left _ _).trans (h i₀)))]
                ring
            · obtain ⟨i₀, hi₀⟩ := not_forall.mp hud
              rw [if_neg (fun h => hud h.1),
                if_neg (fun h : ∀ i, Nat.lcm (u i) (σ i) ∣ d i =>
                  hi₀ ((Nat.dvd_lcm_left _ _).trans (h i₀)))]
              ring
          · rw [if_neg hτe]
            symm; apply Finset.sum_eq_zero; intro u _
            obtain ⟨i₀, hi₀⟩ := not_forall.mp hτe
            rw [if_neg (fun h : ∀ i, Nat.lcm (u i) (τ i) ∣ e i =>
              hi₀ ((Nat.dvd_lcm_right _ _).trans (h i₀)))]
            ring
        · rw [if_neg hσd]
          symm; apply Finset.sum_eq_zero; intro e _
          apply Finset.sum_eq_zero; intro u _
          obtain ⟨i₀, hi₀⟩ := not_forall.mp hσd
          rw [if_neg (fun h : ∀ i, Nat.lcm (u i) (σ i) ∣ d i =>
            hi₀ ((Nat.dvd_lcm_right _ _).trans (h i₀)))]
          ring
    _ = ∑ u ∈ kSieveIndex k R W, (∏ i, (Nat.totient (u i) : ℝ))
          * (∑ d ∈ kSieveIndex k R W,
              (if ∀ i, Nat.lcm (u i) (σ i) ∣ d i then (1:ℝ) else 0)
                * (lam k R W y d / ∏ i, (d i : ℝ)))
          * (∑ e ∈ kSieveIndex k R W,
              (if ∀ i, Nat.lcm (u i) (τ i) ∣ e i then (1:ℝ) else 0)
                * (lam k R W y e / ∏ i, (e i : ℝ))) := by
        rw [sum_move3]
        apply Finset.sum_congr rfl; intro u _
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        ring
    _ = _ := by
        apply Finset.sum_congr rfl; intro u _
        have hσ_eval := T_forced k R W y hy0 (fun i => Nat.lcm (u i) (σ i))
        have hτ_eval := T_forced k R W y hy0 (fun i => Nat.lcm (u i) (τ i))
        rw [Finset.sum_filter] at hσ_eval hτ_eval
        rw [← hσ_eval, ← hτ_eval]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl; intro d _
          split_ifs <;> ring
        · apply Finset.sum_congr rfl; intro e _
          split_ifs <;> ring
private theorem inv_sq_tele_collision (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Icc (a + 1) b, (((n : ℝ) - 1)⁻¹) ^ 2)
        ≤ ((a : ℝ) - 1)⁻¹ - ((b : ℝ) - 1)⁻¹ := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
      have hstep : (((b + 1 : ℕ) : ℝ) - 1)⁻¹ ^ 2
          ≤ ((b : ℝ) - 1)⁻¹ - (((b + 1 : ℕ) : ℝ) - 1)⁻¹ := by
        push_cast
        have h1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (b : ℝ) := by linarith
        rw [show ((b : ℝ) + 1 - 1) = (b : ℝ) by ring, ← sub_nonneg]
        have hexp : ((b : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ - ((b : ℝ)⁻¹) ^ 2
            = (((b : ℝ)) ^ 2 * ((b : ℝ) - 1))⁻¹ := by
          field_simp
          ring
        rw [hexp]
        have hposm : (0 : ℝ) < ((b : ℝ)) ^ 2 * ((b : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr hposm.le
      linarith [ih]
private theorem prod_one_add_le_collision {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) (hs : ∑ x ∈ s, a x ≤ 1 / 2) :
    ∏ x ∈ s, (1 + a x) ≤ 1 + 2 * ∑ x ∈ s, a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have has : ∀ z ∈ s, 0 ≤ a z := fun z hz =>
        ha z (Finset.mem_insert_of_mem hz)
      have hsum_nonneg : 0 ≤ ∑ z ∈ s, a z := Finset.sum_nonneg has
      have hss : ∑ z ∈ s, a z ≤ 1 / 2 := by
        rw [Finset.sum_insert hx] at hs
        linarith
      have hih := ih has hss
      have hprod_nonneg : (0 : ℝ) ≤ ∏ z ∈ s, (1 + a z) :=
        Finset.prod_nonneg fun z hz => by linarith [has z hz]
      nlinarith [hih, hax, hss, hsum_nonneg]
theorem euler_tail (k M : ℕ) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    ∑ t ∈ ((Finset.range M).filter
        (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1,
      (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
        * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
  classical
  have hD12 : 12 ≤ D₀ k := le_trans (by nlinarith) hD
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by
    have : 0 < D₀ k := by omega
    exact_mod_cast this
  set L : ℝ := 3 * (k : ℝ) ^ 2 with hL
  have hLpos : 0 < L := by positivity
  set a : ℕ → ℝ := fun p => L * (((p : ℝ) - 1)⁻¹) ^ 2 with haDef
  have ha_nonneg : ∀ p, 0 ≤ a p := fun p => by positivity
  set SF := ((Finset.range M).filter
      (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1 with hSF
  set PP := (Finset.range M).filter (fun p => p.Prime ∧ D₀ k < p) with hPP
  have hterm : ∀ t ∈ SF,
      (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
        = ∏ p ∈ t.primeFactors, a p := by
    intro t _
    rw [haDef, Finset.prod_mul_distrib, Finset.prod_const, hL]
  have hinj : Set.InjOn Nat.primeFactors ↑SF := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hSF, Finset.mem_erase, Finset.mem_filter] at hx hy
    have hx' := Nat.prod_primeFactors_of_squarefree hx.2.2.1
    rw [← hx', hxy, Nat.prod_primeFactors_of_squarefree hy.2.2.1]
  have hsub : SF.image Nat.primeFactors ⊆ PP.powerset.erase ∅ := by
    refine Finset.forall_mem_image.2 fun t ht => ?_
    rw [hSF, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨hne1, htM, hsq, hbig⟩ := ht
    rw [Finset.mem_erase, Finset.mem_powerset]
    constructor
    ·
      have ht2 : 1 < t := by
        rcases Nat.lt_or_ge t 2 with h | h
        · interval_cases t
          · exact absurd hsq not_squarefree_zero
          · exact absurd rfl hne1
        · omega
      have : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ht2
      exact Finset.nonempty_iff_ne_empty.mp this
    · intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range]
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ t := Nat.dvd_of_mem_primeFactors hp
      have ht0 : 0 < t := Nat.pos_of_ne_zero hsq.ne_zero
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd ht0 hpd) htM, hpp, hbig p hp⟩
  have hprodadd : ∏ p ∈ PP, (1 + a p)
      = ∑ S ∈ PP.powerset, ∏ p ∈ S, a p := by
    have h := Finset.prod_add (fun p => a p) (fun _ => (1 : ℝ)) PP
    simp only [Finset.prod_const_one, mul_one] at h
    rw [← h]
    exact Finset.prod_congr rfl fun p _ => by ring
  have hsplit : ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p
      = (∏ p ∈ PP, (1 + a p)) - 1 := by
    have h := Finset.sum_erase_add PP.powerset (fun S => ∏ p ∈ S, a p)
      (Finset.empty_mem_powerset PP)
    rw [Finset.prod_empty] at h
    rw [hprodadd]
    linarith
  have htailsum : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ 2 / (D₀ k : ℝ) := by
    have hPPsub : PP ⊆ Finset.Icc (D₀ k + 1) M := by
      intro p hp
      rw [hPP, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    have hmono : ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2
        ≤ ∑ n ∈ Finset.Icc (D₀ k + 1) M, (((n : ℝ) - 1)⁻¹) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hPPsub fun n _ _ => by positivity
    rcases Nat.lt_or_ge M (D₀ k) with hM | hM
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hmono
      exact le_trans hmono (by positivity)
    · have htele := inv_sq_tele_collision (D₀ k) (by omega) M hM
      have hlast : (0 : ℝ) < (M : ℝ) - 1 ∨ ((M : ℝ) - 1)⁻¹ = ((M : ℝ) - 1)⁻¹ :=
        Or.inr rfl
      have hMinv : 0 ≤ ((M : ℝ) - 1)⁻¹ := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
          have : 12 ≤ M := by omega
          exact_mod_cast (by omega : 2 ≤ M)
        rw [inv_nonneg]
        linarith
      have hfrac : ((D₀ k : ℝ) - 1)⁻¹ ≤ 2 / (D₀ k : ℝ) := by
        have h1 : (0 : ℝ) < (D₀ k : ℝ) - 1 := by
          have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
          linarith
        rw [inv_eq_one_div, div_le_div_iff₀ h1 hDpos]
        have : (12 : ℝ) ≤ (D₀ k : ℝ) := by exact_mod_cast hD12
        linarith
      linarith
  have hasum : ∑ p ∈ PP, a p ≤ 1 / 2 := by
    have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
      simp only [haDef, Finset.mul_sum]
    rw [h1]
    have h2 : L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 ≤ L * (2 / (D₀ k : ℝ)) :=
      mul_le_mul_of_nonneg_left htailsum hLpos.le
    have h3 : L * (2 / (D₀ k : ℝ)) ≤ 1 / 2 := by
      have hcast : (12 : ℝ) * (k : ℝ) ^ 2 ≤ (D₀ k : ℝ) := by exact_mod_cast hD
      have heq : L * (2 / (D₀ k : ℝ)) = 6 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
        rw [hL]; ring
      rw [heq, div_le_div_iff₀ hDpos (by norm_num : (0:ℝ) < 2)]
      nlinarith
    linarith
  calc ∑ t ∈ SF, (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
          * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2
      = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_congr rfl hterm
    _ = ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p := by
        have himg : ∑ S ∈ SF.image Nat.primeFactors, ∏ p ∈ S, a p
            = ∑ t ∈ SF, ∏ p ∈ t.primeFactors, a p := Finset.sum_image hinj
        rw [himg]
    _ ≤ ∑ S ∈ PP.powerset.erase ∅, ∏ p ∈ S, a p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
          Finset.prod_nonneg fun p _ => ha_nonneg p
    _ = (∏ p ∈ PP, (1 + a p)) - 1 := hsplit
    _ ≤ (1 + 2 * ∑ p ∈ PP, a p) - 1 := by
        have := prod_one_add_le_collision PP a (fun p _ => ha_nonneg p) hasum
        linarith
    _ = 2 * ∑ p ∈ PP, a p := by ring
    _ ≤ 2 * (L * (2 / (D₀ k : ℝ))) := by
        have h1 : ∑ p ∈ PP, a p = L * ∑ p ∈ PP, (((p : ℝ) - 1)⁻¹) ^ 2 := by
          simp only [haDef, Finset.mul_sum]
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left htailsum hLpos.le
        linarith
    _ = 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by
        rw [hL]
        field_simp
        ring
omit [TupleChoice] in
theorem lcm_split {a b : ℕ} (ha : Squarefree a) :
    Nat.lcm b a = b * (a / Nat.gcd a b) ∧ Nat.Coprime b (a / Nat.gcd a b) := by
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  constructor
  · rw [Nat.lcm, Nat.gcd_comm b a, Nat.mul_div_assoc b hga]
  ·
    have hsq_split : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by
      rwa [Nat.mul_div_cancel' hga]
    have hcop_g : Nat.Coprime (Nat.gcd a b) (a / Nat.gcd a b) :=
      Nat.coprime_of_squarefree_mul hsq_split
    have h1 : Nat.gcd (a / Nat.gcd a b) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hga))
        (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (a / Nat.gcd a b) b ∣
        Nat.gcd (Nat.gcd a b) (a / Nat.gcd a b) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_left _ _)
    rw [hcop_g] at h2
    exact Nat.Coprime.symm (Nat.dvd_one.mp h2)
omit [TupleChoice] in
theorem totient_lcm_split {a b : ℕ} (ha : Squarefree a) (_hb : 0 < b) :
    (Nat.totient (Nat.lcm b a) : ℝ)
      = (Nat.totient b : ℝ)
          * ∏ p ∈ (a / Nat.gcd a b).primeFactors, ((p : ℝ) - 1) := by
  obtain ⟨heq, hcop⟩ := lcm_split (a := a) (b := b) ha
  have hcsq : Squarefree (a / Nat.gcd a b) :=
    ha.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  rw [heq, Nat.totient_mul hcop, Nat.cast_mul, totient_squarefree_cast hcsq]
omit [TupleChoice] in
theorem prime_dvd_cofactor_iff {a b : ℕ} (ha : Squarefree a) {p : ℕ}
    (hp : p.Prime) :
    p ∣ a / Nat.gcd a b ↔ p ∣ a ∧ ¬ p ∣ b := by
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have heq : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hga
  constructor
  · intro hpc
    have hpa : p ∣ a := hpc.trans (Nat.div_dvd_of_dvd hga)
    refine ⟨hpa, fun hpb => ?_⟩
    have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    have hsq : p * p ∣ a := heq ▸ mul_dvd_mul hpg hpc
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (ha p hsq))
  · rintro ⟨hpa, hpb⟩
    have hpg : ¬ p ∣ Nat.gcd a b := fun h => hpb (h.trans (Nat.gcd_dvd_right a b))
    have hpm : p ∣ Nat.gcd a b * (a / Nat.gcd a b) := by rw [heq]; exact hpa
    rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
    · exact absurd h hpg
    · exact h
def assignments (k s : ℕ) :
    Finset ((p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k) :=
  s.primeFactors.pi (fun _ => (Finset.univ : Finset (Fin k)).offDiag)
def slotProd {k : ℕ} (s : ℕ)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (i : Fin k) : ℕ :=
  ∏ q ∈ s.primeFactors.attach.filter (fun q => sel (α q.1 q.2) = i), (q : ℕ)
omit [TupleChoice] in
theorem slotProd_dvd {k s : ℕ} (hs : Squarefree s)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (i : Fin k) : slotProd s α sel i ∣ s := by
  have h1 : slotProd s α sel i ∣ ∏ q ∈ s.primeFactors.attach, (q : ℕ) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [Finset.prod_attach s.primeFactors (fun p => p),
    Nat.prod_primeFactors_of_squarefree hs] at h1
omit [TupleChoice] in
theorem prime_dvd_slotProd_iff {k s : ℕ}
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) {p : ℕ} (hp : p.Prime) (i : Fin k) :
    p ∣ slotProd s α sel i ↔ ∃ h : p ∈ s.primeFactors, sel (α p h) = i := by
  constructor
  · intro hdvd
    rw [slotProd] at hdvd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter] at hq
    have hqprime : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
    have hpe : p = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    subst hpe
    exact ⟨q.2, hq.2⟩
  · rintro ⟨h, hsel⟩
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, h⟩, hsel⟩)
private theorem yterm_nonneg {k : ℕ} (f₀ : ℕ → ℝ) (u : Fin k → ℕ) :
    0 ≤ (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
  div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
private theorem erase_branch {k R W : ℕ} {f₀ : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f₀ n)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    {q₀ : ℕ} (hq₀ : q₀.Prime) (i₀ : Fin k)
    (C : (Fin k → ℕ) → Prop) [DecidablePred C]
    (hC : ∀ u ∈ kSieveIndex k R W, q₀ ∣ u i₀ → C u →
      C (Function.update u i₀ (u i₀ / q₀))) :
    ∑ u ∈ (kSieveIndex k R W).filter (fun u => q₀ ∣ u i₀ ∧ C u),
        (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
      ≤ ((q₀ : ℝ) - 1)⁻¹
          * ∑ u ∈ (kSieveIndex k R W).filter C,
              (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
  classical
  have hq₀R : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.one_lt
  have hq₀inv : (0 : ℝ) ≤ ((q₀ : ℝ) - 1)⁻¹ := by
    rw [inv_nonneg]; linarith
  set A := (kSieveIndex k R W).filter (fun u => q₀ ∣ u i₀ ∧ C u) with hA
  have hgdvd : ∀ u : Fin k → ℕ, q₀ ∣ u i₀ →
      ∀ i, Function.update u i₀ (u i₀ / q₀) i ∣ u i := by
    intro u hq i
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [Function.update_self]
      exact Nat.div_dvd_of_dvd hq
    · rw [Function.update_of_ne hne]
  have hgmem : ∀ u ∈ A, Function.update u i₀ (u i₀ / q₀)
      ∈ (kSieveIndex k R W).filter C := by
    intro u hu
    rw [hA, Finset.mem_filter] at hu
    obtain ⟨hu𝒟, hq, hCu⟩ := hu
    rw [Finset.mem_filter]
    exact ⟨mem_kSieveIndex_of_dvd hu𝒟 (hgdvd u hq), hC u hu𝒟 hq hCu⟩
  have hterm : ∀ u ∈ A,
      (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
        ≤ ((q₀ : ℝ) - 1)⁻¹
            * ((∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
                / ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)) := by
    intro u hu
    rw [hA, Finset.mem_filter] at hu
    obtain ⟨hu𝒟, hq, _hCu⟩ := hu
    have hupos : 0 < u i₀ := kSieveIndex_coord_pos hu𝒟 i₀
    have husq : Squarefree (u i₀) := ((mem_kSieveIndex_iff u).mp hu𝒟).1 i₀
    have hmpos : 0 < u i₀ / q₀ := Nat.div_pos (Nat.le_of_dvd hupos hq) hq₀.pos
    have hsplit : u i₀ = q₀ * (u i₀ / q₀) := (Nat.mul_div_cancel' hq).symm
    have hcop : Nat.Coprime q₀ (u i₀ / q₀) :=
      Nat.coprime_of_squarefree_mul (hsplit ▸ husq)
    have hgu𝒟 : Function.update u i₀ (u i₀ / q₀) ∈ kSieveIndex k R W :=
      mem_kSieveIndex_of_dvd hu𝒟 (hgdvd u hq)
    have hφeq : (∏ i, (Nat.totient (u i) : ℝ))
        = ((q₀ : ℝ) - 1)
            * ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i => (Nat.totient (u i) : ℝ)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ))
          (Finset.mem_univ i₀)]
      have h1 : (Nat.totient (u i₀) : ℝ)
          = ((q₀ : ℝ) - 1)
              * (Nat.totient (Function.update u i₀ (u i₀ / q₀) i₀) : ℝ) := by
        rw [Function.update_self]
        conv_lhs => rw [hsplit]
        rw [Nat.totient_mul hcop, Nat.totient_prime hq₀, Nat.cast_mul,
          Nat.cast_sub hq₀.one_lt.le, Nat.cast_one]
      have h2 : ∀ i ∈ Finset.univ.erase i₀,
          (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)
            = (Nat.totient (u i) : ℝ) := by
        intro i hi
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [h1, Finset.prod_congr rfl h2]
      ring
    have hfle : (∏ i, f₀ (u i))
        ≤ ∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i) := by
      apply Finset.prod_le_prod (fun i _ => hf0 _)
      intro i _
      rcases eq_or_ne i i₀ with rfl | hne
      · rw [Function.update_self]
        exact hfmono _ _ (Nat.div_dvd_of_dvd hq) hmpos
      · rw [Function.update_of_ne hne]
    have hf0u : 0 ≤ ∏ i, f₀ (u i) := Finset.prod_nonneg fun i _ => hf0 _
    have hφgpos : 0 < ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ) := by
      apply Finset.prod_pos
      intro i _
      exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos hgu𝒟 i)
    have hsq : (∏ i, f₀ (u i)) ^ 2
        ≤ (∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2 :=
      pow_le_pow_left₀ hf0u hfle 2
    calc (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
        = (∏ i, f₀ (u i)) ^ 2
            / (((q₀ : ℝ) - 1)
                * ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)) := by
          rw [hφeq]
      _ ≤ (∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
            / (((q₀ : ℝ) - 1)
                * ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)) :=
          div_le_div₀ (sq_nonneg _) hsq
            (by nlinarith) (le_refl _)
      _ = ((q₀ : ℝ) - 1)⁻¹
            * ((∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
                / ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)) := by
          rw [inv_mul_eq_div, div_div]
          ring_nf
  have hginj : ∀ x ∈ A, ∀ y ∈ A,
      Function.update x i₀ (x i₀ / q₀) = Function.update y i₀ (y i₀ / q₀)
        → x = y := by
    intro x hx y hy hxy
    rw [hA, Finset.mem_filter] at hx hy
    funext i
    rcases eq_or_ne i i₀ with hii | hne
    · rw [hii]
      have h3 : x i₀ / q₀ = y i₀ / q₀ := by
        have := congrFun hxy i₀
        rwa [Function.update_self, Function.update_self] at this
      have h1 : x i₀ = q₀ * (x i₀ / q₀) := (Nat.mul_div_cancel' hx.2.1).symm
      have h2 : y i₀ = q₀ * (y i₀ / q₀) := (Nat.mul_div_cancel' hy.2.1).symm
      rw [h1, h3, ← h2]
    · have := congrFun hxy i
      rwa [Function.update_of_ne hne, Function.update_of_ne hne] at this
  calc ∑ u ∈ A, (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
      ≤ ∑ u ∈ A, ((q₀ : ℝ) - 1)⁻¹
          * ((∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
              / ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((q₀ : ℝ) - 1)⁻¹
          * ∑ u ∈ A, (∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
              / ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ) := by
        rw [Finset.mul_sum]
    _ = ((q₀ : ℝ) - 1)⁻¹
          * ∑ v ∈ A.image (fun u => Function.update u i₀ (u i₀ / q₀)),
              (∏ i, f₀ (v i)) ^ 2 / ∏ i, (Nat.totient (v i) : ℝ) := by
        have himg : ∑ v ∈ A.image (fun u => Function.update u i₀ (u i₀ / q₀)),
            (∏ i, f₀ (v i)) ^ 2 / ∏ i, (Nat.totient (v i) : ℝ)
            = ∑ u ∈ A, (∏ i, f₀ (Function.update u i₀ (u i₀ / q₀) i)) ^ 2
                / ∏ i, (Nat.totient (Function.update u i₀ (u i₀ / q₀) i) : ℝ) :=
          Finset.sum_image hginj
        rw [himg]
    _ ≤ ((q₀ : ℝ) - 1)⁻¹
          * ∑ v ∈ (kSieveIndex k R W).filter C,
              (∏ i, f₀ (v i)) ^ 2 / ∏ i, (Nat.totient (v i) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hq₀inv
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨u, hu, rfl⟩ := hv
          exact hgmem u hu
        · intro v _ _
          exact yterm_nonneg f₀ v
private theorem erasure_bound {k R W : ℕ} {f₀ : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f₀ n)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (sl1 sl2 : {x // x ∈ P} → Fin k) (Q : Finset {x // x ∈ P}) :
    ∑ u ∈ (kSieveIndex k R W).filter
        (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
      (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
      ≤ 2 ^ Q.card * (∏ q ∈ Q, (((q : ℕ) : ℝ) - 1)⁻¹)
          * ∑ u ∈ kSieveIndex k R W,
              (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
  induction Q using Finset.induction with
  | empty =>
      have hfilter : (kSieveIndex k R W).filter
          (fun u => ∀ q ∈ (∅ : Finset {x // x ∈ P}),
            (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))
          = kSieveIndex k R W :=
        Finset.filter_true_of_mem (fun u _ => fun q hq =>
          absurd hq (Finset.notMem_empty q))
      rw [hfilter, Finset.card_empty, pow_zero, Finset.prod_empty, one_mul,
        one_mul]
  | insert q₀ Q hq₀Q ih =>
      have hq₀prime : (q₀ : ℕ).Prime := hP _ q₀.2
      have hq₀R : (1 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast hq₀prime.one_lt
      have hq₀inv : (0 : ℝ) ≤ (((q₀ : ℕ) : ℝ) - 1)⁻¹ := by
        rw [inv_nonneg]; linarith
      have hstable : ∀ i₀ : Fin k, ∀ u ∈ kSieveIndex k R W, (q₀ : ℕ) ∣ u i₀ →
          (∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)) →
          (∀ q ∈ Q, (q : ℕ) ∣ (Function.update u i₀ (u i₀ / (q₀ : ℕ))) (sl1 q)
            ∨ (q : ℕ) ∣ (Function.update u i₀ (u i₀ / (q₀ : ℕ))) (sl2 q)) := by
        intro i₀ u _hu hdvd hCu q hq
        have hqne : (q : ℕ) ≠ (q₀ : ℕ) := by
          intro h
          exact hq₀Q (by rwa [Subtype.ext h] at hq)
        have hqprime : (q : ℕ).Prime := hP _ q.2
        have hpres : ∀ j, (q : ℕ) ∣ u j →
            (q : ℕ) ∣ Function.update u i₀ (u i₀ / (q₀ : ℕ)) j := by
          intro j hj
          rcases eq_or_ne j i₀ with hji | hne
          · rw [hji, Function.update_self]
            have hsplit : u i₀ = (q₀ : ℕ) * (u i₀ / (q₀ : ℕ)) :=
              (Nat.mul_div_cancel' hdvd).symm
            have hcop : Nat.Coprime (q : ℕ) (q₀ : ℕ) :=
              (Nat.coprime_primes hqprime hq₀prime).mpr hqne
            have hqm : (q : ℕ) ∣ (q₀ : ℕ) * (u i₀ / (q₀ : ℕ)) := by
              rw [← hsplit, ← hji]
              exact hj
            exact hcop.dvd_of_dvd_mul_left hqm
          · rw [Function.update_of_ne hne]
            exact hj
        rcases hCu q hq with h | h
        · exact Or.inl (hpres _ h)
        · exact Or.inr (hpres _ h)
      have hsub : (kSieveIndex k R W).filter
          (fun u => ∀ q ∈ insert q₀ Q,
            (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))
          ⊆ ((kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl1 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)))
            ∪ ((kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl2 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨hu𝒟, hcondu⟩ := hu
        rw [Finset.forall_mem_insert] at hcondu
        obtain ⟨h0, hQ⟩ := hcondu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases h0 with h | h
        · exact Or.inl ⟨hu𝒟, h, hQ⟩
        · exact Or.inr ⟨hu𝒟, h, hQ⟩
      have hbr1 := erase_branch (R := R) (W := W) hf0 hfmono hq₀prime (sl1 q₀)
        (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))
        (hstable (sl1 q₀))
      have hbr2 := erase_branch (R := R) (W := W) hf0 hfmono hq₀prime (sl2 q₀)
        (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))
        (hstable (sl2 q₀))
      calc ∑ u ∈ (kSieveIndex k R W).filter
            (fun u => ∀ q ∈ insert q₀ Q,
              (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
            (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
          ≤ ∑ u ∈ ((kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl1 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)))
              ∪ ((kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl2 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))),
              (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun u _ _ => yterm_nonneg f₀ u)
        _ ≤ (∑ u ∈ (kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl1 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              + ∑ u ∈ (kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl2 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
            have hui := Finset.sum_union_inter
              (s₁ := (kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl1 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)))
              (s₂ := (kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl2 q₀)
                ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)))
              (f := fun u => (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            have hint : 0 ≤ ∑ u ∈ ((kSieveIndex k R W).filter
                (fun u => (q₀ : ℕ) ∣ u (sl1 q₀)
                  ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)))
                ∩ ((kSieveIndex k R W).filter (fun u => (q₀ : ℕ) ∣ u (sl2 q₀)
                  ∧ ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q))),
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
              Finset.sum_nonneg (fun u _ => yterm_nonneg f₀ u)
            linarith
        _ ≤ ((((q₀ : ℕ) : ℝ) - 1)⁻¹
              * ∑ u ∈ (kSieveIndex k R W).filter
                  (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              + (((q₀ : ℕ) : ℝ) - 1)⁻¹
              * ∑ u ∈ (kSieveIndex k R W).filter
                  (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u (sl1 q) ∨ (q : ℕ) ∣ u (sl2 q)),
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
            add_le_add hbr1 hbr2
        _ ≤ 2 * ((((q₀ : ℕ) : ℝ) - 1)⁻¹
              * (2 ^ Q.card * (∏ q ∈ Q, (((q : ℕ) : ℝ) - 1)⁻¹)
                  * ∑ u ∈ kSieveIndex k R W,
                      (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))) := by
            have hstep := mul_le_mul_of_nonneg_left ih hq₀inv
            linarith
        _ = 2 ^ (insert q₀ Q).card
              * (∏ q ∈ insert q₀ Q, (((q : ℕ) : ℝ) - 1)⁻¹)
              * ∑ u ∈ kSieveIndex k R W,
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
            rw [Finset.card_insert_of_notMem hq₀Q, Finset.prod_insert hq₀Q,
              pow_succ]
            ring
private theorem yhat_side_le {k R W : ℕ} {y : (Fin k → ℕ) → ℝ} {f₀ : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f₀ n)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    (hy : ∀ r, y r = if r ∈ kSieveIndex k R W then ∏ i, f₀ (r i) else 0)
    {σv : Fin k → ℕ} (hσsq : ∀ i, Squarefree (σv i))
    {u : Fin k → ℕ} (hu : u ∈ kSieveIndex k R W) :
    y (fun i => Nat.lcm (u i) (σv i))
        / ∏ i, (Nat.totient (Nat.lcm (u i) (σv i)) : ℝ)
      ≤ (∏ i, f₀ (u i))
          / ((∏ i, (Nat.totient (u i) : ℝ))
              * ∏ i, ∏ p ∈ (σv i / Nat.gcd (σv i) (u i)).primeFactors,
                  ((p : ℝ) - 1)) := by
  have hden : (∏ i, (Nat.totient (Nat.lcm (u i) (σv i)) : ℝ))
      = (∏ i, (Nat.totient (u i) : ℝ))
          * ∏ i, ∏ p ∈ (σv i / Nat.gcd (σv i) (u i)).primeFactors,
              ((p : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact totient_lcm_split (hσsq i) (kSieveIndex_coord_pos hu i)
  have hdpos : 0 < (∏ i, (Nat.totient (u i) : ℝ))
      * ∏ i, ∏ p ∈ (σv i / Nat.gcd (σv i) (u i)).primeFactors, ((p : ℝ) - 1) := by
    apply mul_pos
    · apply Finset.prod_pos; intro i _
      exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos hu i)
    · apply Finset.prod_pos; intro i _
      apply Finset.prod_pos
      intro p hp
      have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have h2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      linarith
  have hnum : y (fun i => Nat.lcm (u i) (σv i)) ≤ ∏ i, f₀ (u i) := by
    rw [hy]
    split_ifs with hmem
    · apply Finset.prod_le_prod (fun i _ => hf0 _)
      intro i _
      exact hfmono _ _ (Nat.dvd_lcm_left _ _) (kSieveIndex_coord_pos hu i)
    · exact Finset.prod_nonneg fun i _ => hf0 _
  rw [hden]
  exact div_le_div₀ (Finset.prod_nonneg fun i _ => hf0 _) hnum hdpos (le_refl _)
omit [TupleChoice] in
theorem inner_abs_le (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (f₀ : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f₀ n)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    (hy : ∀ r, y r = if r ∈ kSieveIndex k R W then ∏ i, f₀ (r i) else 0)
    {s : ℕ} (hs : Squarefree s)
    (α : (p : ℕ) → p ∈ s.primeFactors → Fin k × Fin k)
    (hα : α ∈ assignments k s) :
    |∑ u ∈ kSieveIndex k R W, (∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))|
      ≤ 3 ^ s.primeFactors.card
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
          * ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  classical
  have hPprime : ∀ p ∈ s.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hslots : ∀ (q : {x // x ∈ s.primeFactors}),
      (α q.1 q.2).1 ≠ (α q.1 q.2).2 := by
    intro q
    have hmem := (Finset.mem_pi.mp hα) q.1 q.2
    rw [Finset.mem_offDiag] at hmem
    exact hmem.2.2
  have hqR : ∀ q : {x // x ∈ s.primeFactors}, (1 : ℝ) < ((q : ℕ) : ℝ) := by
    intro q
    exact_mod_cast (hPprime _ q.2).one_lt
  have hqne0 : ∀ q : {x // x ∈ s.primeFactors}, (((q : ℕ) : ℝ) - 1) ≠ 0 := by
    intro q
    have := hqR q
    intro h
    linarith
  have hσsq : ∀ (sel : Fin k × Fin k → Fin k) i,
      Squarefree (slotProd s α sel i) :=
    fun sel i => hs.squarefree_of_dvd (slotProd_dvd hs α sel i)
  have hynn : ∀ v : Fin k → ℕ, 0 ≤ y v := by
    intro v
    rw [hy]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hf0 _
    · exact le_refl 0
  have hT : (0 : ℝ) < ∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1) := by
    apply Finset.prod_pos
    intro q _
    have := hqR q
    linarith
  have hreindex : ∀ (sel : Fin k × Fin k → Fin k), ∀ u : Fin k → ℕ,
      (∏ i, ∏ p ∈ (slotProd s α sel i
            / Nat.gcd (slotProd s α sel i) (u i)).primeFactors, ((p : ℝ) - 1))
        = ∏ q ∈ s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (sel (α q.1 q.2))),
            (((q : ℕ) : ℝ) - 1) := by
    intro sel u
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun q : {x // x ∈ s.primeFactors} => sel (α q.1 q.2))
      (t := (Finset.univ : Finset (Fin k)))
      (fun q _ => Finset.mem_univ _)
      (fun q : {x // x ∈ s.primeFactors} => (((q : ℕ) : ℝ) - 1))]
    apply Finset.prod_congr rfl
    intro i _
    have hcne : slotProd s α sel i / Nat.gcd (slotProd s α sel i) (u i) ≠ 0 := by
      have hσpos : 0 < slotProd s α sel i := Squarefree.pos (hσsq sel i)
      have hgpos : 0 < Nat.gcd (slotProd s α sel i) (u i) :=
        Nat.gcd_pos_of_pos_left _ hσpos
      have hgle : Nat.gcd (slotProd s α sel i) (u i) ≤ slotProd s α sel i :=
        Nat.le_of_dvd hσpos (Nat.gcd_dvd_left _ _)
      exact (Nat.div_pos hgle hgpos).ne'
    have hset : (slotProd s α sel i
          / Nat.gcd (slotProd s α sel i) (u i)).primeFactors
        = ((s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u (sel (α q.1 q.2)))).filter
            (fun q => sel (α q.1 q.2) = i)).image
              (fun q : {x // x ∈ s.primeFactors} => (q : ℕ)) := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and]
      constructor
      · rintro ⟨hp, hpc, -⟩
        obtain ⟨hpσ, hpu⟩ := (prime_dvd_cofactor_iff (hσsq sel i) hp).mp hpc
        obtain ⟨hmem, hsel⟩ := (prime_dvd_slotProd_iff α sel hp i).mp hpσ
        refine ⟨⟨p, hmem⟩, ⟨?_, hsel⟩, rfl⟩
        simp only
        rw [hsel]
        exact hpu
      · rintro ⟨q, ⟨hqnot, hqsel⟩, rfl⟩
        have hqp : (q : ℕ).Prime := hPprime _ q.2
        refine ⟨hqp, ?_, hcne⟩
        apply (prime_dvd_cofactor_iff (hσsq sel i) hqp).mpr
        refine ⟨(prime_dvd_slotProd_iff α sel hqp i).mpr ⟨q.2, hqsel⟩, ?_⟩
        rw [← hqsel]
        exact hqnot
    rw [hset, Finset.prod_image]
    intro q₁ _ q₂ _ h
    exact Subtype.ext h
  have hterm : ∀ u ∈ kSieveIndex k R W,
      |(∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))|
      ≤ (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
          * (((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                  ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 1)) := by
    intro u hu
    have hΦu_pos : 0 < ∏ i, (Nat.totient (u i) : ℝ) := by
      apply Finset.prod_pos; intro i _
      exact_mod_cast Nat.totient_pos.mpr (kSieveIndex_coord_pos hu i)
    have hΦcast : ∀ v : Fin k → ℕ, 0 ≤ ∏ i, (Nat.totient (v i) : ℝ) :=
      fun v => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have habsμ : ∀ v : Fin k → ℕ, |∏ i, ((μ (v i) : ℤ) : ℝ)| ≤ 1 := by
      intro v
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _)
        (fun i _ => abs_moebius_real_le_one _)
    have hΦlcm_pos : ∀ (sel : Fin k × Fin k → Fin k),
        0 < ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α sel i)) : ℝ) := by
      intro sel
      apply Finset.prod_pos; intro i _
      have hpos : 0 < Nat.lcm (u i) (slotProd s α sel i) :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (kSieveIndex_coord_pos hu i).ne' (Squarefree.pos (hσsq sel i)).ne')
      exact_mod_cast Nat.totient_pos.mpr hpos
    have hside : ∀ (sel : Fin k × Fin k → Fin k),
        |(∏ i, ((μ (Nat.lcm (u i) (slotProd s α sel i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α sel i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α sel i)) : ℝ)|
          ≤ y (fun i => Nat.lcm (u i) (slotProd s α sel i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α sel i)) : ℝ) := by
      intro sel
      rw [abs_div, abs_mul, abs_of_nonneg (hynn _),
        abs_of_nonneg (hΦcast _)]
      exact div_le_div₀ (hynn _)
        (mul_le_of_le_one_left (hynn _) (habsμ _)) (hΦlcm_pos sel) (le_refl _)
    have hyhatσ := yhat_side_le hf0 hfmono hy (hσsq Prod.fst) hu
    have hyhatτ := yhat_side_le hf0 hfmono hy (hσsq Prod.snd) hu
    set Wσ : ℝ := ∏ i, ∏ p ∈ (slotProd s α Prod.fst i
        / Nat.gcd (slotProd s α Prod.fst i) (u i)).primeFactors,
        ((p : ℝ) - 1) with hWσ
    set Wτ : ℝ := ∏ i, ∏ p ∈ (slotProd s α Prod.snd i
        / Nat.gcd (slotProd s α Prod.snd i) (u i)).primeFactors,
        ((p : ℝ) - 1) with hWτ
    have hWpos : ∀ (sel : Fin k × Fin k → Fin k),
        (0:ℝ) < ∏ i, ∏ p ∈ (slotProd s α sel i
          / Nat.gcd (slotProd s α sel i) (u i)).primeFactors, ((p : ℝ) - 1) := by
      intro sel
      apply Finset.prod_pos; intro i _
      apply Finset.prod_pos; intro p hp
      have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have h2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      linarith
    have hWσ_pos : 0 < Wσ := hWpos Prod.fst
    have hWτ_pos : 0 < Wτ := hWpos Prod.snd
    have hchain : |(∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))|
      ≤ (∏ i, (Nat.totient (u i) : ℝ))
          * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wσ))
          * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wτ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hΦcast u)]
      have hNσ_nonneg : 0 ≤ (∏ i, f₀ (u i))
          / ((∏ i, (Nat.totient (u i) : ℝ)) * Wσ) :=
        div_nonneg (Finset.prod_nonneg fun i _ => hf0 _)
          (mul_nonneg (hΦcast u) hWσ_pos.le)
      have hbσ : |(∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ)|
          ≤ (∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wσ) :=
        le_trans (hside Prod.fst) hyhatσ
      have hbτ : |(∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ)|
          ≤ (∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wτ) :=
        le_trans (hside Prod.snd) hyhatτ
      apply mul_le_mul _ hbτ (abs_nonneg _)
        (mul_nonneg (hΦcast u) hNσ_nonneg)
      exact mul_le_mul_of_nonneg_left hbσ (hΦcast u)
    have halg : (∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wσ))
        * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wτ))
        = ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * (Wσ⁻¹ * Wτ⁻¹) := by
      field_simp
    set Bσ := s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)) with hBσ
    set Bτ := s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).2)) with hBτ
    have hWσ_eq : Wσ = ∏ q ∈ s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u ((α q.1 q.2).1)), (((q : ℕ) : ℝ) - 1) :=
      hreindex Prod.fst u
    have hWτ_eq : Wτ = ∏ q ∈ s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => ¬ (q : ℕ) ∣ u ((α q.1 q.2).2)), (((q : ℕ) : ℝ) - 1) :=
      hreindex Prod.snd u
    have hsplitσ : (∏ q ∈ Bσ, (((q : ℕ) : ℝ) - 1)) * Wσ
        = ∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1) := by
      rw [hWσ_eq, hBσ]
      exact Finset.prod_filter_mul_prod_filter_not _ _ _
    have hsplitτ : (∏ q ∈ Bτ, (((q : ℕ) : ℝ) - 1)) * Wτ
        = ∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1) := by
      rw [hWτ_eq, hBτ]
      exact Finset.prod_filter_mul_prod_filter_not _ _ _
    have hdisj : Disjoint Bσ Bτ := by
      rw [Finset.disjoint_left]
      intro q hqσ hqτ
      rw [hBσ, Finset.mem_filter] at hqσ
      rw [hBτ, Finset.mem_filter] at hqτ
      exact hslots q (prime_dvd_coord_unique hu (hPprime _ q.2) hqσ.2 hqτ.2)
    have hunion : s.primeFactors.attach.filter
        (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
          ∨ (q : ℕ) ∣ u ((α q.1 q.2).2))
        = Bσ ∪ Bτ := by
      rw [hBσ, hBτ, Finset.filter_or]
    have hcompl : Wσ⁻¹ * Wτ⁻¹
        = (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                  ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 1) := by
      have hKinv : (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
          = ((∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1))⁻¹) ^ 2 := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_pow]
      rw [hunion, Finset.prod_union hdisj, hKinv]
      have h1 : Wσ⁻¹ = (∏ q ∈ Bσ, (((q : ℕ) : ℝ) - 1))
          / ∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1) := by
        rw [eq_div_iff hT.ne', ← hsplitσ]
        field_simp
      have h2 : Wτ⁻¹ = (∏ q ∈ Bτ, (((q : ℕ) : ℝ) - 1))
          / ∏ q ∈ s.primeFactors.attach, (((q : ℕ) : ℝ) - 1) := by
        rw [eq_div_iff hT.ne', ← hsplitτ]
        field_simp
      rw [h1, h2]
      ring
    calc |(∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))|
        ≤ (∏ i, (Nat.totient (u i) : ℝ))
            * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wσ))
            * ((∏ i, f₀ (u i)) / ((∏ i, (Nat.totient (u i) : ℝ)) * Wτ)) := hchain
      _ = ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * (Wσ⁻¹ * Wτ⁻¹) := halg
      _ = ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ((∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                    ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                  (((q : ℕ) : ℝ) - 1)) := by rw [hcompl]
      _ = (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
            * (((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                    ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                  (((q : ℕ) : ℝ) - 1)) := by ring
  have hpart : ∑ u ∈ kSieveIndex k R W,
      (((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
        * ∏ q ∈ s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
              ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
            (((q : ℕ) : ℝ) - 1))
      ≤ 3 ^ s.primeFactors.card
          * ∑ u ∈ kSieveIndex k R W,
              (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
    have hmaps : ∀ u ∈ kSieveIndex k R W,
        s.primeFactors.attach.filter
          (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
            ∨ (q : ℕ) ∣ u ((α q.1 q.2).2))
          ∈ s.primeFactors.attach.powerset :=
      fun u _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun u => ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
        * ∏ q ∈ s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
              ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
            (((q : ℕ) : ℝ) - 1))]
    have hQterm : ∀ Q ∈ s.primeFactors.attach.powerset,
        (∑ u ∈ (kSieveIndex k R W).filter
            (fun u => s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) = Q),
          ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                  ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 1))
        ≤ (2 : ℝ) ^ Q.card
            * ∑ u ∈ kSieveIndex k R W,
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
      intro Q hQ
      have hQprim : 0 ≤ ∏ q ∈ Q, (((q : ℕ) : ℝ) - 1) := by
        apply Finset.prod_nonneg
        intro q _
        have := hqR q
        linarith
      have hcongr : ∀ u ∈ (kSieveIndex k R W).filter
          (fun u => s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
              ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) = Q),
          ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                  ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 1)
          = ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              * ∏ q ∈ Q, (((q : ℕ) : ℝ) - 1) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [hu.2]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hsub2 : (kSieveIndex k R W).filter
          (fun u => s.primeFactors.attach.filter
            (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
              ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) = Q)
          ⊆ (kSieveIndex k R W).filter
            (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u ((α q.1 q.2).1)
              ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, fun q hq => ?_⟩
        rw [← hu.2, Finset.mem_filter] at hq
        exact hq.2
      have herasure := erasure_bound (R := R) (W := W) hf0 hfmono hPprime
        (fun q => (α q.1 q.2).1) (fun q => (α q.1 q.2).2) Q
      have hQpair : (∏ q ∈ Q, ((((q : ℕ) : ℝ) - 1)⁻¹))
          * (∏ q ∈ Q, (((q : ℕ) : ℝ) - 1)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro q _
        exact inv_mul_cancel₀ (hqne0 q)
      calc (∑ u ∈ (kSieveIndex k R W).filter
            (fun u => s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) = Q),
            (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ∏ q ∈ Q, (((q : ℕ) : ℝ) - 1)
          ≤ (∑ u ∈ (kSieveIndex k R W).filter
              (fun u => ∀ q ∈ Q, (q : ℕ) ∣ u ((α q.1 q.2).1)
                ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
              (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              * ∏ q ∈ Q, (((q : ℕ) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub2
                (fun u _ _ => yterm_nonneg f₀ u)) hQprim
        _ ≤ (2 ^ Q.card * (∏ q ∈ Q, ((((q : ℕ) : ℝ) - 1)⁻¹))
              * ∑ u ∈ kSieveIndex k R W,
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              * ∏ q ∈ Q, (((q : ℕ) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right herasure hQprim
        _ = (2 : ℝ) ^ Q.card
              * ∑ u ∈ kSieveIndex k R W,
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
            linear_combination (2 ^ Q.card
              * ∑ u ∈ kSieveIndex k R W,
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)) * hQpair
    have hbinom : ∑ Q ∈ s.primeFactors.attach.powerset, (2 : ℝ) ^ Q.card
        = 3 ^ s.primeFactors.card := by
      have h := Finset.prod_add (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ))
        s.primeFactors.attach
      simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at h
      rw [Finset.card_attach] at h
      norm_num at h
      rw [← h]
    calc ∑ Q ∈ s.primeFactors.attach.powerset,
          ∑ u ∈ (kSieveIndex k R W).filter
            (fun u => s.primeFactors.attach.filter
              (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)) = Q),
            ((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
              * ∏ q ∈ s.primeFactors.attach.filter
                  (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                    ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                  (((q : ℕ) : ℝ) - 1)
        ≤ ∑ Q ∈ s.primeFactors.attach.powerset, (2 : ℝ) ^ Q.card
            * ∑ u ∈ kSieveIndex k R W,
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
          Finset.sum_le_sum hQterm
      _ = (∑ Q ∈ s.primeFactors.attach.powerset, (2 : ℝ) ^ Q.card)
            * ∑ u ∈ kSieveIndex k R W,
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = 3 ^ s.primeFactors.card
            * ∑ u ∈ kSieveIndex k R W,
                (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) := by
          rw [hbinom]
  have hSy : ∑ u ∈ kSieveIndex k R W,
      (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)
      = ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hy r, if_pos hr]
  have hKattach : (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
      = ∏ p ∈ s.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 :=
    Finset.prod_attach s.primeFactors (fun p => (((p : ℝ) - 1)⁻¹) ^ 2)
  have hKnonneg : 0 ≤ ∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2 :=
    Finset.prod_nonneg fun q _ => sq_nonneg _
  calc |∑ u ∈ kSieveIndex k R W, (∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))|
      ≤ ∑ u ∈ kSieveIndex k R W, |(∏ i, (Nat.totient (u i) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.fst i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.fst i)) : ℝ))
        * ((∏ i, ((μ (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℤ) : ℝ))
            * y (fun i => Nat.lcm (u i) (slotProd s α Prod.snd i))
            / ∏ i, (Nat.totient (Nat.lcm (u i) (slotProd s α Prod.snd i)) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ kSieveIndex k R W,
          (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
          * (((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
            * ∏ q ∈ s.primeFactors.attach.filter
                (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                  ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                (((q : ℕ) : ℝ) - 1)) :=
      Finset.sum_le_sum hterm
    _ = (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
          * ∑ u ∈ kSieveIndex k R W,
              (((∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ))
                * ∏ q ∈ s.primeFactors.attach.filter
                    (fun q : {x // x ∈ s.primeFactors} => (q : ℕ) ∣ u ((α q.1 q.2).1)
                      ∨ (q : ℕ) ∣ u ((α q.1 q.2).2)),
                    (((q : ℕ) : ℝ) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ (∏ q ∈ s.primeFactors.attach, ((((q : ℕ) : ℝ) - 1)⁻¹) ^ 2)
          * (3 ^ s.primeFactors.card
              * ∑ u ∈ kSieveIndex k R W,
                  (∏ i, f₀ (u i)) ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpart hKnonneg
    _ = 3 ^ s.primeFactors.card
          * (∏ p ∈ s.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
          * ∑ r ∈ kSieveIndex k R W, (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
        rw [hKattach, hSy]
        ring
def collisionModuli (k R : ℕ) : Finset ℕ := Finset.range (R ^ k + 1)
omit [TupleChoice] in
theorem squarefree_dvd_iff_primes {t n : ℕ} (ht : Squarefree t) :
    t ∣ n ↔ ∀ p ∈ t.primeFactors, p ∣ n := by
  constructor
  · intro h p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans h
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree ht]
    exact Finset.prod_primes_dvd n
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
omit [TupleChoice] in
theorem cRad_le {k R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R W) (_he : e ∈ kSieveIndex k R W) :
    cRad d e ≤ R ^ k := by
  have h1 : cRad d e ≤ ∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, d ij.1 := by
    apply Finset.prod_le_prod'
    intro ij _
    exact Nat.gcd_le_left _ (kSieveIndex_coord_pos hd ij.1)
  have h2 : (∏ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, d ij.1)
      ≤ ∏ ij ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
          d ij.1 := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro ij _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro ij _ _
      exact kSieveIndex_coord_pos hd ij.1
  have h3 : (∏ ij ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
        d ij.1) = (∏ i, d i) ^ k := by
    rw [Finset.prod_product]
    calc ∏ i, ∏ _j : Fin k, d i
        = ∏ i, (d i) ^ k := by
          apply Finset.prod_congr rfl
          intro i _
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∏ i, d i) ^ k := Finset.prod_pow _ _ _
  have h4 : (∏ i, d i) ^ k ≤ R ^ k := by
    apply Nat.pow_le_pow_left
    exact le_of_lt ((mem_kSieveIndex_iff d).mp hd).2.2.2
  omega
omit [TupleChoice] in
theorem compat_moebius_expansion (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) :
    s1CompatForm k R W y
      = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
              (if t ∣ cRad d e then s1Summand k R W y d e else 0) := by
  unfold s1CompatForm
  have hpt : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      (if IsCollisionPair d e then 0 else s1Summand k R W y d e)
        = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s1Summand k R W y d e else 0) := by
    intro d hd e he
    have hmoeb : (∑ t ∈ collisionModuli k R,
        if t ∣ cRad d e then ((μ t : ℤ) : ℝ) else 0)
        = if cRad d e = 1 then 1 else 0 := by
      rw [← sum_divisors_moebius_eq (cRad d e), collisionModuli]
      exact (sum_divisors_eq_sum_range (cRad_pos hd he).ne' (cRad_le hd he)
        (fun t => ((μ t : ℤ) : ℝ))).symm
    calc (if IsCollisionPair d e then 0 else s1Summand k R W y d e)
        = (if cRad d e = 1 then 1 else 0) * s1Summand k R W y d e := by
          by_cases hc : IsCollisionPair d e
          · rw [if_pos hc,
              if_neg (fun h1 => ((cRad_eq_one_iff hd he).mp h1) hc), zero_mul]
          · rw [if_neg hc, if_pos ((cRad_eq_one_iff hd he).mpr hc), one_mul]
      _ = (∑ t ∈ collisionModuli k R,
            if t ∣ cRad d e then ((μ t : ℤ) : ℝ) else 0)
            * s1Summand k R W y d e := by rw [hmoeb]
      _ = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s1Summand k R W y d e else 0) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
  calc ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        (if IsCollisionPair d e then 0 else s1Summand k R W y d e)
      = ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
          ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s1Summand k R W y d e else 0) := by
        apply Finset.sum_congr rfl; intro d hd
        apply Finset.sum_congr rfl; intro e he
        exact hpt d hd e he
    _ = ∑ t ∈ collisionModuli k R, ∑ d ∈ kSieveIndex k R W,
          ∑ e ∈ kSieveIndex k R W, ((μ t : ℤ) : ℝ)
            * (if t ∣ cRad d e then s1Summand k R W y d e else 0) :=
        sum_move3 _ _ _ _
    _ = ∑ t ∈ collisionModuli k R, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
              (if t ∣ cRad d e then s1Summand k R W y d e else 0) := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
omit [TupleChoice] in
theorem slotProd_dvd_iff {k t : ℕ} (ht : Squarefree t)
    (α : (p : ℕ) → p ∈ t.primeFactors → Fin k × Fin k)
    (sel : Fin k × Fin k → Fin k) (d : Fin k → ℕ) :
    (∀ i, slotProd t α sel i ∣ d i)
      ↔ ∀ q : {x // x ∈ t.primeFactors}, (q : ℕ) ∣ d (sel (α q.1 q.2)) := by
  constructor
  · intro h q
    have hmem : q ∈ t.primeFactors.attach.filter
        (fun q' => sel (α q'.1 q'.2) = sel (α q.1 q.2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ q, rfl⟩
    have hdvd : (q : ℕ) ∣ slotProd t α sel (sel (α q.1 q.2)) := by
      rw [slotProd]
      exact Finset.dvd_prod_of_mem
        (fun q' : {x // x ∈ t.primeFactors} => (q' : ℕ)) hmem
    exact hdvd.trans (h (sel (α q.1 q.2)))
  · intro h i
    have hsq : Squarefree (slotProd t α sel i) :=
      ht.squarefree_of_dvd (slotProd_dvd ht α sel i)
    rw [squarefree_dvd_iff_primes hsq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨hmem, hsel⟩ := (prime_dvd_slotProd_iff α sel hpp i).mp
      (Nat.dvd_of_mem_primeFactors hp)
    have hq := h ⟨p, hmem⟩
    rwa [hsel] at hq
omit [TupleChoice] in
theorem inner_collision_expand (k R W : ℕ) (y : (Fin k → ℕ) → ℝ)
    {t : ℕ} (ht : Squarefree t) :
    (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        if t ∣ cRad d e then s1Summand k R W y d e else 0)
      = ∑ α ∈ assignments k t,
          ∑ d ∈ (kSieveIndex k R W).filter
              (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
            ∑ e ∈ (kSieveIndex k R W).filter
              (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
              s1Summand k R W y d e := by
  classical
  have hind : ∀ d ∈ kSieveIndex k R W, ∀ e ∈ kSieveIndex k R W,
      (if t ∣ cRad d e then (1 : ℝ) else 0)
        = ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0) := by
    intro d hd e he
    calc (if t ∣ cRad d e then (1 : ℝ) else 0)
        = if ∀ p ∈ t.primeFactors, p ∣ cRad d e then (1 : ℝ) else 0 := by
          congr 1
          rw [eq_iff_iff]
          exact squarefree_dvd_iff_primes ht
      _ = ∏ p ∈ t.primeFactors, (if p ∣ cRad d e then (1 : ℝ) else 0) :=
          (prod_ite_one _ _).symm
      _ = ∏ p ∈ t.primeFactors, ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
            (if p ∣ d ij.1 ∧ p ∣ e ij.2 then (1 : ℝ) else 0) := by
          apply Finset.prod_congr rfl; intro p hp
          exact collision_indicator hd he (Nat.prime_of_mem_primeFactors hp)
      _ = ∑ α ∈ assignments k t, ∏ q ∈ t.primeFactors.attach,
            (if (q : ℕ) ∣ d ((α q.1 q.2).1) ∧ (q : ℕ) ∣ e ((α q.1 q.2).2)
              then (1 : ℝ) else 0) := by
          rw [assignments]
          exact Finset.prod_sum _ _ _
      _ = ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro α _
          have hsplit : ∀ q ∈ t.primeFactors.attach,
              (if (q : ℕ) ∣ d ((α q.1 q.2).1) ∧ (q : ℕ) ∣ e ((α q.1 q.2).2)
                then (1 : ℝ) else 0)
              = (if (q : ℕ) ∣ d ((α q.1 q.2).1) then (1 : ℝ) else 0)
                  * (if (q : ℕ) ∣ e ((α q.1 q.2).2) then (1 : ℝ) else 0) := by
            intro q _
            rw [ite_one_mul_ite_one]
          rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib,
            prod_ite_one, prod_ite_one]
          have h1 : (∀ q ∈ t.primeFactors.attach, (q : ℕ) ∣ d ((α q.1 q.2).1))
              ↔ ∀ i, slotProd t α Prod.fst i ∣ d i := by
            constructor
            · intro h
              apply (slotProd_dvd_iff ht α Prod.fst d).mpr
              intro q
              exact h q (Finset.mem_attach _ q)
            · intro h q _
              exact (slotProd_dvd_iff ht α Prod.fst d).mp h q
          have h2 : (∀ q ∈ t.primeFactors.attach, (q : ℕ) ∣ e ((α q.1 q.2).2))
              ↔ ∀ i, slotProd t α Prod.snd i ∣ e i := by
            constructor
            · intro h
              apply (slotProd_dvd_iff ht α Prod.snd e).mpr
              intro q
              exact h q (Finset.mem_attach _ q)
            · intro h q _
              exact (slotProd_dvd_iff ht α Prod.snd e).mp h q
          congr 1
          · congr 1
            rw [eq_iff_iff]
            exact h1
          · congr 1
            rw [eq_iff_iff]
            exact h2
  calc (∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
        if t ∣ cRad d e then s1Summand k R W y d e else 0)
      = ∑ d ∈ kSieveIndex k R W, ∑ e ∈ kSieveIndex k R W,
          ∑ α ∈ assignments k t,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0)
              * s1Summand k R W y d e := by
        apply Finset.sum_congr rfl; intro d hd
        apply Finset.sum_congr rfl; intro e he
        have hstep : (if t ∣ cRad d e then s1Summand k R W y d e else 0)
            = (if t ∣ cRad d e then (1 : ℝ) else 0) * s1Summand k R W y d e := by
          split_ifs <;> ring
        rw [hstep, hind d hd e he, Finset.sum_mul]
    _ = ∑ α ∈ assignments k t, ∑ d ∈ kSieveIndex k R W,
          ∑ e ∈ kSieveIndex k R W,
            (if ∀ i, slotProd t α Prod.fst i ∣ d i then (1 : ℝ) else 0)
              * (if ∀ i, slotProd t α Prod.snd i ∣ e i then (1 : ℝ) else 0)
              * s1Summand k R W y d e :=
        sum_move3 _ _ _ _
    _ = ∑ α ∈ assignments k t,
          ∑ d ∈ (kSieveIndex k R W).filter
              (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
            ∑ e ∈ (kSieveIndex k R W).filter
              (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
              s1Summand k R W y d e := by
        apply Finset.sum_congr rfl; intro α _
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_filter]
        by_cases h1 : ∀ i, slotProd t α Prod.fst i ∣ d i
        · rw [if_pos h1]
          apply Finset.sum_congr rfl; intro e _
          by_cases h2 : ∀ i, slotProd t α Prod.snd i ∣ e i
          · rw [if_pos h2, if_pos h1, if_pos h2]
            ring
          · rw [if_neg h2, if_neg h2]
            ring
        · rw [if_neg h1]
          symm
          apply Finset.sum_eq_zero; intro e _
          rw [if_neg h1]
          ring
theorem inner_collision_zero (k R : ℕ) (y : (Fin k → ℕ) → ℝ)
    {t p : ℕ} (hp : p.Prime) (hpt : p ∣ t) (hpD : p ≤ D₀ k) :
    (∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
        if t ∣ cRad d e then s1Summand k R (W k) y d e else 0) = 0 := by
  apply Finset.sum_eq_zero; intro d hd
  apply Finset.sum_eq_zero; intro e he
  rw [if_neg]
  intro hdvd
  have hpc : p ∣ cRad d e := hpt.trans hdvd
  obtain ⟨ij, _, h1, _⟩ := (prime_dvd_cRad_iff hp).mp hpc
  exact absurd (D₀_lt_of_prime_dvd_coord hd hp h1) (not_lt.mpr hpD)
theorem collision_lower_order (k R W' : ℕ) (y : (Fin k → ℕ) → ℝ) (f₀ : ℕ → ℝ)
    (hf01 : ∀ n, 0 ≤ f₀ n ∧ f₀ n ≤ 1)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    (hy : ∀ r, y r = if r ∈ kSieveIndex k R W' then ∏ i, f₀ (r i) else 0)
    (hW : W' = W k) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    |s1CollisionForm k R W' y|
      ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
          * ∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  classical
  subst hW
  have hf0 : ∀ n, 0 ≤ f₀ n := fun n => (hf01 n).1
  have hy0 : ∀ r, r ∉ kSieveIndex k R (W k) → y r = 0 := by
    intro r hr
    rw [hy r, if_neg hr]
  have hyside : 0 ≤ ∑ r ∈ kSieveIndex k R (W k),
      (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := s1_yside_nonneg k R (W k) y
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have hDposN : 0 < D₀ k := by omega
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hDposN
  have hκ : (0 : ℝ) ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos R with hR0 | hRpos
  · subst hR0
    have hempty : kSieveIndex k 0 (W k) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      exact absurd ((mem_kSieveIndex_iff r).mp hr).2.2.2 (Nat.not_lt_zero _)
    unfold s1CollisionForm
    rw [hempty]
    simp
  have h1mem : (1 : ℕ) ∈ collisionModuli k R := by
    rw [collisionModuli, Finset.mem_range]
    have := Nat.one_le_pow k R hRpos
    omega
  have hcompat := compat_moebius_expansion k R (W k) y
  have herase := Finset.add_sum_erase (collisionModuli k R)
    (fun t => ((μ t : ℤ) : ℝ)
      * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
          (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)) h1mem
  have hG1 : (∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
      (if (1 : ℕ) ∣ cRad d e then s1Summand k R (W k) y d e else 0))
      = s1FullForm k R (W k) y := by
    unfold s1FullForm
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    rw [if_pos (one_dvd _)]
  have hμ1 : ((μ 1 : ℤ) : ℝ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]
    norm_num
  have hkey : s1CollisionForm k R (W k) y
      = - ∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
              (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0) := by
    have hsplit0 := s1_full_split k R (W k) y
    have hfull := s1_full_eq_yside k R (W k) y hy0
    simp only [hμ1, one_mul, hG1] at herase
    have e1 : s1CompatForm k R (W k) y
        = s1FullForm k R (W k) y
          + ∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
              * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
                  (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0) := by
      rw [hcompat, ← herase]
    linarith
  have hbound : ∀ t ∈ (collisionModuli k R).erase 1,
      |((μ t : ℤ) : ℝ)
        * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
            (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)|
      ≤ (if Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p then
          (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
            * ∑ r ∈ kSieveIndex k R (W k),
                (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)
        else 0) := by
    intro t _
    by_cases hgood : Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p
    · rw [if_pos hgood]
      obtain ⟨hsq, _⟩ := hgood
      have hcard : (assignments k t).card
          = (k * k - k) ^ t.primeFactors.card := by
        rw [assignments, Finset.card_pi, Finset.prod_const,
          Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have hinvsq_nonneg : 0 ≤ ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2 :=
        Finset.prod_nonneg fun p _ => sq_nonneg _
      have hGabs : |∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
          (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)|
          ≤ ((assignments k t).card : ℝ)
              * ((3 : ℝ) ^ t.primeFactors.card
                * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                * ∑ r ∈ kSieveIndex k R (W k),
                    (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) := by
        rw [inner_collision_expand k R (W k) y hsq]
        calc |∑ α ∈ assignments k t,
              ∑ d ∈ (kSieveIndex k R (W k)).filter
                  (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
                ∑ e ∈ (kSieveIndex k R (W k)).filter
                    (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
                  s1Summand k R (W k) y d e|
            ≤ ∑ α ∈ assignments k t,
                |∑ d ∈ (kSieveIndex k R (W k)).filter
                    (fun d => ∀ i, slotProd t α Prod.fst i ∣ d i),
                  ∑ e ∈ (kSieveIndex k R (W k)).filter
                      (fun e => ∀ i, slotProd t α Prod.snd i ∣ e i),
                    s1Summand k R (W k) y d e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α ∈ assignments k t,
                ((3 : ℝ) ^ t.primeFactors.card
                  * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                  * ∑ r ∈ kSieveIndex k R (W k),
                      (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) := by
              apply Finset.sum_le_sum
              intro α hα
              have hinner := inner_exact k R (W k) y hy0
                (slotProd t α Prod.fst) (slotProd t α Prod.snd)
              unfold s1Summand
              rw [hinner]
              exact inner_abs_le k R (W k) y f₀ hf0 hfmono hy hsq α hα
          _ = ((assignments k t).card : ℝ)
                * ((3 : ℝ) ^ t.primeFactors.card
                  * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                  * ∑ r ∈ kSieveIndex k R (W k),
                      (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcast : ((assignments k t).card : ℝ) * (3 : ℝ) ^ t.primeFactors.card
          ≤ (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card := by
        rw [hcard]
        push_cast
        rw [← mul_pow]
        apply pow_le_pow_left₀
        · positivity
        · have hle : ((k * k - k : ℕ) : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
            have h1 : (k * k - k : ℕ) ≤ k * k := Nat.sub_le _ _
            calc ((k * k - k : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
              _ = (k : ℝ) * (k : ℝ) := by push_cast; ring
          nlinarith
      calc |((μ t : ℤ) : ℝ)
            * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
                (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)|
          ≤ |∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
              (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)| := by
            rw [abs_mul]
            have h1 := abs_moebius_real_le_one t
            have h2 := abs_nonneg (∑ d ∈ kSieveIndex k R (W k),
              ∑ e ∈ kSieveIndex k R (W k),
                (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0))
            nlinarith
        _ ≤ ((assignments k t).card : ℝ)
              * ((3 : ℝ) ^ t.primeFactors.card
                * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                * ∑ r ∈ kSieveIndex k R (W k),
                    (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) := hGabs
        _ ≤ (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
              * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
              * ∑ r ∈ kSieveIndex k R (W k),
                  (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
            have hrest : 0 ≤ (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                * ∑ r ∈ kSieveIndex k R (W k),
                    (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) :=
              mul_nonneg hinvsq_nonneg hyside
            calc ((assignments k t).card : ℝ)
                  * ((3 : ℝ) ^ t.primeFactors.card
                    * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                    * ∑ r ∈ kSieveIndex k R (W k),
                        (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
                = (((assignments k t).card : ℝ) * (3 : ℝ) ^ t.primeFactors.card)
                    * ((∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                      * ∑ r ∈ kSieveIndex k R (W k),
                          (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) := by ring
              _ ≤ (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
                    * ((∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                      * ∑ r ∈ kSieveIndex k R (W k),
                          (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcast hrest
              _ = (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
                    * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
                    * ∑ r ∈ kSieveIndex k R (W k),
                        (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by ring
    · rw [if_neg hgood]
      by_cases hsq : Squarefree t
      · have hsmall : ∃ p ∈ t.primeFactors, ¬ D₀ k < p := by
          by_contra hall
          push Not at hall
          exact hgood ⟨hsq, hall⟩
        obtain ⟨p, hp, hple⟩ := hsmall
        have hzero := inner_collision_zero k R y
          (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) (not_lt.mp hple)
        rw [hzero, mul_zero, abs_zero]
      · have hμ0 : ((μ t : ℤ) : ℝ) = 0 := by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          norm_num
        rw [hμ0, zero_mul, abs_zero]
  have htail := euler_tail k (R ^ k + 1) hk hD
  calc |s1CollisionForm k R (W k) y|
      = |∑ t ∈ (collisionModuli k R).erase 1, ((μ t : ℤ) : ℝ)
          * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
              (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)| := by
        rw [hkey, abs_neg]
    _ ≤ ∑ t ∈ (collisionModuli k R).erase 1,
          |((μ t : ℤ) : ℝ)
            * ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
                (if t ∣ cRad d e then s1Summand k R (W k) y d e else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ (collisionModuli k R).erase 1,
          (if Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p then
            (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
              * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
              * ∑ r ∈ kSieveIndex k R (W k),
                  (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)
          else 0) :=
        Finset.sum_le_sum hbound
    _ = ∑ t ∈ (((collisionModuli k R).filter
          (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1),
          (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * (∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
            * ∑ r ∈ kSieveIndex k R (W k),
                (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_erase]
    _ = (∑ t ∈ (((collisionModuli k R).filter
          (fun t => Squarefree t ∧ ∀ p ∈ t.primeFactors, D₀ k < p)).erase 1),
          (3 * (k : ℝ) ^ 2) ^ t.primeFactors.card
            * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1)⁻¹) ^ 2)
          * ∑ r ∈ kSieveIndex k R (W k),
              (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
        rw [Finset.sum_mul]
    _ ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
          * ∑ r ∈ kSieveIndex k R (W k),
              (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) :=
        mul_le_mul_of_nonneg_right htail hyside
theorem compat_le_two_yside (k R W' : ℕ) (y : (Fin k → ℕ) → ℝ) (f₀ : ℕ → ℝ)
    (hf01 : ∀ n, 0 ≤ f₀ n ∧ f₀ n ≤ 1)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    (hy : ∀ r, y r = if r ∈ kSieveIndex k R W' then ∏ i, f₀ (r i) else 0)
    (hW : W' = W k) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    s1CompatForm k R W' y
      ≤ 2 * ∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
  have hy0 : ∀ r, r ∉ kSieveIndex k R W' → y r = 0 := by
    intro r hr
    rw [hy r, if_neg hr]
  have hcoll := collision_lower_order k R W' y f₀ hf01 hfmono hy hW hk hD
  have hyside := s1_yside_nonneg k R W' y
  have heq := s1_compat_eq k R W' y hy0
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have hDposN : 0 < D₀ k := by omega
  have hDpos : (0 : ℝ) < (D₀ k : ℝ) := by exact_mod_cast hDposN
  have hratio : 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ) ≤ 1 := by
    rw [div_le_one hDpos]
    exact_mod_cast hD
  have habs := neg_le_abs (s1CollisionForm k R W' y)
  have hcoll2 : |s1CollisionForm k R W' y|
      ≤ ∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := by
    calc |s1CollisionForm k R W' y|
        ≤ 12 * (k : ℝ) ^ 2 / (D₀ k : ℝ)
            * ∑ r ∈ kSieveIndex k R W',
                (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := hcoll
      _ ≤ 1 * ∑ r ∈ kSieveIndex k R W',
            (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) :=
          mul_le_mul_of_nonneg_right hratio hyside
      _ = ∑ r ∈ kSieveIndex k R W',
            (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ) := one_mul _
  linarith
end Salt.Maynard
end

-- Salt.Maynard.LamBound
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem abs_prod_moebius_mul_le {k : ℕ} (d : Fin k → ℕ) :
    |∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)| ≤ ∏ i, (d i : ℝ) := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro i _; exact abs_nonneg _
  · intro i _
    rw [abs_mul]
    have hμ : |((μ (d i) : ℤ) : ℝ)| ≤ 1 := by
      have : |((μ (d i) : ℤ) : ℝ)| = ((|μ (d i)| : ℤ) : ℝ) := by
        rw [← Int.cast_abs]
      rw [this]
      have := ArithmeticFunction.abs_moebius_le_one (n := d i)
      exact_mod_cast this
    have hd : |(d i : ℝ)| = (d i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hd]
    calc |((μ (d i) : ℤ) : ℝ)| * (d i : ℝ)
        ≤ 1 * (d i : ℝ) := by
          apply mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)
      _ = (d i : ℝ) := one_mul _
end Salt.Maynard
end

-- Salt.Maynard.LamBoundSharp
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem prod_totient_coprime {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Nat.totient (∏ i ∈ s, d i) = ∏ i ∈ s, Nat.totient (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hca : Nat.Coprime (d a) (∏ i ∈ s, d i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact has hi)
    rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul hca,
      ih (fun i hi j hj hij =>
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
omit [TupleChoice] in
theorem squarefree_prod_coprime {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hsf : ∀ i ∈ s, Squarefree (d i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Squarefree (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact squarefree_one
  | @insert a s has ih =>
    have hca : Nat.Coprime (d a) (∏ i ∈ s, d i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact has hi)
    rw [Finset.prod_insert has, Nat.squarefree_mul hca]
    exact ⟨hsf a (Finset.mem_insert_self a s),
      ih (fun i hi => hsf i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)⟩
omit [TupleChoice] in
theorem phi_ratio_le :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ {D R : ℕ}, Squarefree D → D < R → 2 ≤ R →
      (D : ℝ) / (Nat.totient D : ℝ) ≤ C₃ * (1 + Real.log R) := by
  obtain ⟨C₂, hC₂⟩ := sum_inv_prime_sub_one_le
  refine ⟨max (Real.exp C₂) 1, le_max_right _ _, ?_⟩
  intro D R hD hDR hR
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hR
  have hlogR : 0 ≤ Real.log R := (Real.log_pos hR1).le
  have hlogR1 : (0 : ℝ) ≤ 1 + Real.log R := by linarith
  set C₃ : ℝ := max (Real.exp C₂) 1 with hC₃def
  have hC₃1 : (1 : ℝ) ≤ C₃ := le_max_right _ _
  by_cases hD1 : D = 1
  ·
    subst hD1
    simp only [Nat.totient_one, Nat.cast_one, div_one]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ C₃ * (1 + Real.log R) := by
          apply mul_le_mul hC₃1 (by linarith) zero_le_one (le_trans zero_le_one hC₃1)
  ·
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
    have hD2 : 2 ≤ D := by
      have h0 : D ≠ 0 := hD.ne_zero
      omega
    have hDR2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD2)
    have hnum : (D : ℝ) = ∏ p ∈ D.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hD]
    have hden : (Nat.totient D : ℝ) = ∏ p ∈ D.primeFactors, ((p : ℝ) - 1) :=
      totient_squarefree_cast hD
    have ratio_eq : (D : ℝ) / (Nat.totient D : ℝ)
        = ∏ p ∈ D.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      rw [hnum, hden, ← Finset.prod_div_distrib]
    have hStepB : ∏ p ∈ D.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ p ∈ D.primeFactors, Real.exp (1 / ((p : ℝ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        apply div_nonneg <;> linarith
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hsplit : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
          field_simp; ring
        rw [hsplit]
        linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
    have hStepC : ∏ p ∈ D.primeFactors, Real.exp (1 / ((p : ℝ) - 1))
        = Real.exp (∑ p ∈ D.primeFactors, 1 / ((p : ℝ) - 1)) :=
      (Real.exp_sum _ _).symm
    have hsub : D.primeFactors ⊆ (Finset.range (D + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hDpos hp.2.1), hp.1⟩
    have hStepD : ∑ p ∈ D.primeFactors, 1 / ((p : ℝ) - 1)
        ≤ ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, 1 / ((p : ℝ) - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      apply div_nonneg <;> linarith
    have hMert := hC₂ D hD2
    have hlogDR : Real.log D ≤ 1 + Real.log R := by
      have : Real.log D ≤ Real.log R :=
        Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hDR.le)
      linarith
    have hexpC₂ : Real.exp C₂ ≤ C₃ := le_max_left _ _
    calc (D : ℝ) / (Nat.totient D : ℝ)
        = ∏ p ∈ D.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := ratio_eq
      _ ≤ ∏ p ∈ D.primeFactors, Real.exp (1 / ((p : ℝ) - 1)) := hStepB
      _ = Real.exp (∑ p ∈ D.primeFactors, 1 / ((p : ℝ) - 1)) := hStepC
      _ ≤ Real.exp (∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, 1 / ((p : ℝ) - 1)) :=
          Real.exp_le_exp.mpr hStepD
      _ ≤ Real.exp (Real.log (Real.log D) + C₂) := Real.exp_le_exp.mpr hMert
      _ = Real.log D * Real.exp C₂ := by
          rw [Real.exp_add, Real.exp_log hlogD]
      _ ≤ (1 + Real.log R) * C₃ := by
          apply mul_le_mul hlogDR hexpC₂ (Real.exp_pos _).le hlogR1
      _ = C₃ * (1 + Real.log R) := mul_comm _ _
omit [TupleChoice] in
theorem coord_sum_le {a R : ℕ} (_ha : Squarefree a) :
    ∑ s ∈ (Finset.range R).filter (fun s => Squarefree s ∧ a ∣ s), 1 / (Nat.totient s : ℝ)
      ≤ (1 / (Nat.totient a : ℝ)) *
          ∑ t ∈ (Finset.range R).filter Squarefree, 1 / (Nat.totient t : ℝ) := by
  set T := (Finset.range R).filter (fun s => Squarefree s ∧ a ∣ s) with hT
  set U := (Finset.range R).filter Squarefree with hU
  have hinj : Set.InjOn (fun s => s / a) (↑T : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hT, Finset.mem_filter] at hx hy
    obtain ⟨_, _, hxa⟩ := hx
    obtain ⟨_, _, hya⟩ := hy
    have hxy' : x / a = y / a := hxy
    calc x = a * (x / a) := (Nat.mul_div_cancel' hxa).symm
      _ = a * (y / a) := by rw [hxy']
      _ = y := Nat.mul_div_cancel' hya
  have himg : T.image (fun s => s / a) ⊆ U := by
    refine Finset.forall_mem_image.2 fun s hs => ?_
    rw [hT, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsR, hssf, hadvd⟩ := hs
    rw [hU, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_le_of_lt (Nat.div_le_self s a) hsR, ?_⟩
    exact hssf.squarefree_of_dvd ⟨a, (Nat.div_mul_cancel hadvd).symm⟩
  have hterm : ∀ s ∈ T, (1 : ℝ) / (Nat.totient s : ℝ)
      = (1 / (Nat.totient a : ℝ)) * (1 / (Nat.totient (s / a) : ℝ)) := by
    intro s hs
    rw [hT, Finset.mem_filter] at hs
    obtain ⟨_, hssf, hadvd⟩ := hs
    have hsa : a * (s / a) = s := Nat.mul_div_cancel' hadvd
    have hcop : Nat.Coprime a (s / a) := by
      apply Nat.coprime_of_squarefree_mul; rw [hsa]; exact hssf
    have hφ : (Nat.totient s : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (s / a) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.totient_mul hcop, hsa]
    rw [hφ, one_div_mul_one_div]
  calc ∑ s ∈ T, 1 / (Nat.totient s : ℝ)
      = (1 / (Nat.totient a : ℝ)) * ∑ s ∈ T, 1 / (Nat.totient (s / a) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    _ = (1 / (Nat.totient a : ℝ)) *
          ∑ t ∈ T.image (fun s => s / a), 1 / (Nat.totient t : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ (1 / (Nat.totient a : ℝ)) * ∑ t ∈ U, 1 / (Nat.totient t : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun t _ _ => by positivity)
omit [TupleChoice] in
theorem abs_wSum_le_guarded {k R W : ℕ} (y : (Fin k → ℕ) → ℝ)
    (hy1 : ∀ r, |y r| ≤ 1) (d : Fin k → ℕ) :
    |wSum k R W y d|
      ≤ ∑ r ∈ kSieveIndex k R W,
          (if ∀ i, d i ∣ r i then (1 : ℝ) / ∏ i, (Nat.totient (r i) : ℝ) else 0) := by
  rw [wSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro r hr
  have hΦpos : (0 : ℝ) < ∏ i, (Nat.totient (r i) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have : 0 < Nat.totient (r i) := Nat.totient_pos.mpr (kSieveIndex_coord_pos hr i)
    exact_mod_cast this
  by_cases h : ∀ i, d i ∣ r i
  · rw [if_pos h, if_pos h, abs_div, abs_of_nonneg hΦpos.le]
    gcongr
    exact hy1 r
  · rw [if_neg h, if_neg h, abs_zero]
omit [TupleChoice] in
theorem guarded_sum_le_prod {k R W : ℕ} (d : Fin k → ℕ) :
    ∑ r ∈ kSieveIndex k R W,
        (if ∀ i, d i ∣ r i then (1 : ℝ) / ∏ i, (Nat.totient (r i) : ℝ) else 0)
      ≤ ∏ i, ∑ s ∈ (Finset.range R).filter (fun s => Squarefree s ∧ d i ∣ s),
          1 / (Nat.totient s : ℝ) := by
  classical
  set T := fun i => (Finset.range R).filter (fun s => Squarefree s ∧ d i ∣ s) with hT
  rw [Finset.prod_univ_sum T (fun _ s => 1 / (Nat.totient s : ℝ))]
  rw [← Finset.sum_filter]
  have hrw : ∀ r ∈ (kSieveIndex k R W).filter (fun r => ∀ i, d i ∣ r i),
      (1 : ℝ) / ∏ i, (Nat.totient (r i) : ℝ) = ∏ i, 1 / (Nat.totient (r i) : ℝ) := by
    intro r _
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl hrw]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hr𝒟, hguard⟩ := hr
    rw [Fintype.mem_piFinset]
    intro i
    rw [hT, Finset.mem_filter, Finset.mem_range]
    rw [mem_kSieveIndex_iff] at hr𝒟
    exact ⟨kSieveIndex_coord_lt (mem_kSieveIndex_iff r |>.mpr hr𝒟) i, hr𝒟.1 i, hguard i⟩
  · intro r _ _
    exact Finset.prod_nonneg (fun i _ => by positivity)
omit [TupleChoice] in
theorem lam_abs_le_sharp_uniform (k W : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℕ), 2 ≤ R → ∀ (y : (Fin k → ℕ) → ℝ),
      (∀ r, |y r| ≤ 1) → ∀ d ∈ kSieveIndex k R W,
        |lam k R W y d| ≤ C * (1 + Real.log R) ^ (k + 1) := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := rankin_bound 1
  obtain ⟨C₃, hC₃1, hC₃⟩ := phi_ratio_le
  refine ⟨C₃ * C₁ ^ k, ?_, ?_⟩
  · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ C₃ * C₁ ^ k := by
          exact mul_le_mul hC₃1 (one_le_pow₀ hC₁1) zero_le_one (le_trans zero_le_one hC₃1)
  intro R hR y hy1 d hd
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hR
  have hlogR : 0 ≤ Real.log R := (Real.log_pos hR1).le
  have hlogR1 : (0 : ℝ) ≤ 1 + Real.log R := by linarith
  have hRankin : ∑ q ∈ (Finset.range R).filter Squarefree, 1 / (Nat.totient q : ℝ)
      ≤ C₁ * Real.log R := by
    have h := hC₁ R hR
    simpa using h
  rw [mem_kSieveIndex_iff] at hd
  obtain ⟨hsf, hpair, _hcopW, hprodR⟩ := hd
  set D := ∏ i, d i with hDdef
  have hd𝒟 : d ∈ kSieveIndex k R W := (mem_kSieveIndex_iff d).mpr ⟨hsf, hpair, _hcopW, hprodR⟩
  have hDsf : Squarefree D :=
    squarefree_prod_coprime Finset.univ d (fun i _ => hsf i)
      (fun i _ j _ hij => hpair i j hij)
  have hDR : D < R := hprodR
  have hphiD : (Nat.totient D : ℝ) = ∏ i, (Nat.totient (d i) : ℝ) := by
    rw [hDdef, prod_totient_coprime Finset.univ d (fun i _ j _ hij => hpair i j hij),
      Nat.cast_prod]
  have hφpos : ∀ i, (0 : ℝ) < (Nat.totient (d i) : ℝ) := by
    intro i
    have : 0 < Nat.totient (d i) := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsf i).ne_zero)
    exact_mod_cast this
  have hlam : |lam k R W y d| ≤ (∏ i, (d i : ℝ)) * |wSum k R W y d| := by
    rw [lam, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_prod_moebius_mul_le d) (abs_nonneg _)
  have hwsum : |wSum k R W y d|
      ≤ (∏ i, 1 / (Nat.totient (d i) : ℝ)) * (C₁ * Real.log R) ^ k := by
    refine (abs_wSum_le_guarded y hy1 d).trans ((guarded_sum_le_prod d).trans ?_)
    calc ∏ i, ∑ s ∈ (Finset.range R).filter (fun s => Squarefree s ∧ d i ∣ s),
            1 / (Nat.totient s : ℝ)
        ≤ ∏ i, (1 / (Nat.totient (d i) : ℝ)) * (C₁ * Real.log R) := by
          apply Finset.prod_le_prod
          · intro i _
            exact Finset.sum_nonneg (fun s _ => by positivity)
          · intro i _
            refine (coord_sum_le (hsf i)).trans ?_
            exact mul_le_mul_of_nonneg_left hRankin (by positivity)
      _ = (∏ i, 1 / (Nat.totient (d i) : ℝ)) * (C₁ * Real.log R) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
  have hDphi : (∏ i, (d i : ℝ)) * (∏ i, 1 / (Nat.totient (d i) : ℝ))
      = (D : ℝ) / (Nat.totient D : ℝ) := by
    rw [hphiD, hDdef, Nat.cast_prod]
    rw [show (∏ i, 1 / (Nat.totient (d i) : ℝ))
          = (∏ i, (Nat.totient (d i) : ℝ))⁻¹ by
        simp_rw [one_div]; rw [Finset.prod_inv_distrib]]
    rw [div_eq_mul_inv]
  have hprodd_nn : (0 : ℝ) ≤ ∏ i, (d i : ℝ) := Finset.prod_nonneg (fun i _ => by positivity)
  have hClogR_nn : (0 : ℝ) ≤ (C₁ * Real.log R) ^ k := by
    apply pow_nonneg; positivity
  calc |lam k R W y d|
      ≤ (∏ i, (d i : ℝ)) * |wSum k R W y d| := hlam
    _ ≤ (∏ i, (d i : ℝ)) *
          ((∏ i, 1 / (Nat.totient (d i) : ℝ)) * (C₁ * Real.log R) ^ k) :=
        mul_le_mul_of_nonneg_left hwsum hprodd_nn
    _ = ((D : ℝ) / (Nat.totient D : ℝ)) * (C₁ * Real.log R) ^ k := by
        rw [← mul_assoc, hDphi]
    _ ≤ (C₃ * (1 + Real.log R)) * (C₁ * Real.log R) ^ k :=
        mul_le_mul_of_nonneg_right (hC₃ hDsf hDR hR) hClogR_nn
    _ ≤ (C₃ * (1 + Real.log R)) * (C₁ ^ k * (1 + Real.log R) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hlogR (by linarith) k
    _ = (C₃ * C₁ ^ k) * (1 + Real.log R) ^ (k + 1) := by ring
end Salt.Maynard
end

-- Salt.Maynard.DivisorCount
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
def prodTuples (k N B : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 N).filter (fun d => ∏ i, d i ≤ B)
omit [TupleChoice] in
theorem mem_prodTuples {k N B : ℕ} {d : Fin k → ℕ} :
    d ∈ prodTuples k N B ↔ (∀ i, 1 ≤ d i ∧ d i ≤ N) ∧ ∏ i, d i ≤ B := by
  rw [prodTuples, Finset.mem_filter, Fintype.mem_piFinset]
  simp_rw [Finset.mem_Icc]
private theorem fiber_card (k N B m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((prodTuples (k + 1) N B).filter (fun d => d 0 = m)).card
      = (prodTuples k N (B / m)).card := by
  apply Finset.card_nbij' (fun d => Fin.tail d) (fun e => Fin.cons m e)
  ·
    intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, mem_prodTuples] at hd
    obtain ⟨⟨hcoord, hprod⟩, hd0⟩ := hd
    rw [Finset.mem_coe, mem_prodTuples]
    refine ⟨fun i => hcoord i.succ, ?_⟩
    rw [Nat.le_div_iff_mul_le hm1]
    have hsplit : ∏ i, d i = m * ∏ i, Fin.tail d i := by
      rw [Fin.prod_univ_succ, hd0]; rfl
    calc (∏ i, Fin.tail d i) * m = m * ∏ i, Fin.tail d i := by ring
      _ = ∏ i, d i := hsplit.symm
      _ ≤ B := hprod
  ·
    intro e he
    rw [Finset.mem_coe, mem_prodTuples] at he
    obtain ⟨hcoord, hprod⟩ := he
    rw [Finset.mem_coe, Finset.mem_filter, mem_prodTuples]
    dsimp only
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [Fin.cons_zero]; exact ⟨hm1, hmN⟩
      · rw [Fin.cons_succ]; exact hcoord j
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      calc m * ∏ i, e i ≤ m * (B / m) := Nat.mul_le_mul (le_refl m) hprod
        _ ≤ B := Nat.mul_div_le B m
    · rw [Fin.cons_zero]
  ·
    intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    dsimp only
    rw [← hd.2]
    exact Fin.cons_self_tail d
  ·
    intro e _
    dsimp only
    rw [Fin.tail_cons]
omit [TupleChoice] in
theorem prodTuples_card_le (k : ℕ) : ∀ N B : ℕ, B ≤ N →
    ((prodTuples k N B).card : ℝ) ≤ (B : ℝ) * (1 + Real.log B) ^ k := by
  induction k with
  | zero =>
    intro N B _
    rw [pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos B with rfl | hBpos
    ·
      have hempty : prodTuples 0 N 0 = ∅ := by
        rw [prodTuples, Finset.filter_eq_empty_iff]
        intro d _
        rw [Fin.prod_univ_zero]
        exact Nat.not_succ_le_zero 0
      rw [hempty]
      simp
    ·
      have hcard : (prodTuples 0 N B).card ≤ 1 := by
        refine le_trans (Finset.card_filter_le _ _) ?_
        rw [Fintype.card_piFinset]
        simp
      calc ((prodTuples 0 N B).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        _ ≤ (B : ℝ) := by exact_mod_cast hBpos
  | succ k ih =>
    intro N B hB
    have hmaps : Set.MapsTo (fun d : Fin (k + 1) → ℕ => d 0)
        ↑(prodTuples (k + 1) N B) ↑(Finset.Icc 1 B) := by
      intro d hd
      rw [Finset.mem_coe, mem_prodTuples] at hd
      rw [Finset.mem_coe, Finset.mem_Icc]
      obtain ⟨hcoord, hprod⟩ := hd
      refine ⟨(hcoord 0).1, ?_⟩
      calc d 0 ≤ ∏ i, d i := Finset.single_le_prod' (fun i _ => (hcoord i).1) (Finset.mem_univ 0)
        _ ≤ B := hprod
    have hfib : (prodTuples (k + 1) N B).card
        = ∑ m ∈ Finset.Icc 1 B, (prodTuples k N (B / m)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      exact fiber_card k N B m hm.1 (le_trans hm.2 hB)
    rw [hfib, Nat.cast_sum]
    have hlogB : (0 : ℝ) ≤ 1 + Real.log B := by
      have := Real.log_natCast_nonneg B; linarith
    calc ∑ m ∈ Finset.Icc 1 B, ((prodTuples k N (B / m)).card : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 B, (B : ℝ) / m * (1 + Real.log B) ^ k := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rw [Finset.mem_Icc] at hm
          have hlogdiv : (0 : ℝ) ≤ Real.log ((B / m : ℕ) : ℝ) := Real.log_natCast_nonneg _
          have hle : Real.log ((B / m : ℕ) : ℝ) ≤ Real.log (B : ℝ) := by
            rcases Nat.eq_zero_or_pos (B / m) with h0 | hpos
            · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
              exact Real.log_natCast_nonneg B
            · exact Real.log_le_log (by exact_mod_cast hpos)
                (by exact_mod_cast Nat.div_le_self B m)
          calc ((prodTuples k N (B / m)).card : ℝ)
              ≤ ((B / m : ℕ) : ℝ) * (1 + Real.log ((B / m : ℕ) : ℝ)) ^ k :=
                ih N (B / m) (le_trans (Nat.div_le_self B m) hB)
            _ ≤ (B : ℝ) / m * (1 + Real.log B) ^ k := by
                apply mul_le_mul Nat.cast_div_le
                · exact pow_le_pow_left₀ (by linarith) (by linarith) k
                · exact pow_nonneg (by linarith) k
                · positivity
      _ = (B : ℝ) * (1 + Real.log B) ^ k * ∑ m ∈ Finset.Icc 1 B, (m : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => by ring)
      _ ≤ (B : ℝ) * (1 + Real.log B) ^ k * (1 + Real.log B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hharm : ∑ m ∈ Finset.Icc 1 B, (m : ℝ)⁻¹ = ((harmonic B : ℚ) : ℝ) := by
            rw [harmonic_eq_sum_Icc]; push_cast; rfl
          rw [hharm]
          exact harmonic_le_one_add_log B
      _ = (B : ℝ) * (1 + Real.log B) ^ (k + 1) := by ring
omit [TupleChoice] in
theorem kSieveIndex_card_le (k R W : ℕ) (hR : 2 ≤ R) :
    ((kSieveIndex k R W).card : ℝ) ≤ (R : ℝ) * (1 + Real.log R) ^ k := by
  have hsub : kSieveIndex k R W ⊆ prodTuples k (R - 1) (R - 1) := by
    intro r hr
    rw [mem_kSieveIndex_iff] at hr
    rw [mem_prodTuples]
    obtain ⟨hsf, -, -, hprod⟩ := hr
    have hle : ∀ i, r i ≤ ∏ j, r j := fun i =>
      Finset.single_le_prod' (fun j _ => Squarefree.pos (hsf j)) (Finset.mem_univ i)
    refine ⟨fun i => ⟨Squarefree.pos (hsf i), ?_⟩, ?_⟩
    · have := hle i; omega
    · omega
  have hcard : ((kSieveIndex k R W).card : ℝ) ≤ ((prodTuples k (R - 1) (R - 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hcard.trans ((prodTuples_card_le k (R - 1) (R - 1) le_rfl).trans ?_)
  have h1R : (1 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
    have : 1 ≤ R - 1 := by omega
    exact_mod_cast this
  have hleR : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
  have hlognn : (0 : ℝ) ≤ Real.log ((R - 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  apply mul_le_mul hleR
  · exact pow_le_pow_left₀ (by linarith)
      (by have := Real.log_le_log (by linarith : (0:ℝ) < ((R - 1 : ℕ) : ℝ)) hleR; linarith) k
  · exact pow_nonneg (by linarith) k
  · positivity
end Salt.Maynard
end

-- Salt.Maynard.S1Bound
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
noncomputable def windowSet (K₀ N W ν₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc N (K₀ * N)).filter (fun n => n % W = ν₀ % W)
noncomputable def weightSq (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ (kSieveIndex k R W).filter (fun d => ∀ i, d i ∣ (n + hSeq k i)),
      lam k R W y d) ^ 2
noncomputable def S1 (k K₀ N R W ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ windowSet K₀ N W ν₀, weightSq k R W y n
private theorem nat_lcm_dvd_iff (a b c : ℕ) : Nat.lcm a b ∣ c ↔ a ∣ c ∧ b ∣ c :=
  ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
    fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2⟩
theorem S1_eq_sum_dd (k K₀ N R W' ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ) (hW : W' = W k) :
    S1 k K₀ N R W' ν₀ y
      = ∑ d ∈ kSieveIndex k R W', ∑ e ∈ kSieveIndex k R W',
          lam k R W' y d * lam k R W' y e * (congCountTuple k K₀ N ν₀ d e : ℝ) := by
  classical
  subst hW
  unfold S1 weightSq
  have step1 : ∀ n,
      (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => ∀ i, d i ∣ (n + hSeq k i)),
          lam k R (W k) y d) ^ 2
        = ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
            (if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
            (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0) := by
    intro n
    rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun n _ => step1 n)]
  have swap :
      (∑ n ∈ windowSet K₀ N (W k) ν₀, ∑ d ∈ kSieveIndex k R (W k),
          ∑ e ∈ kSieveIndex k R (W k),
            (if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
            (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0))
        = ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
            ∑ n ∈ windowSet K₀ N (W k) ν₀,
              (if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
              (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]
  rw [swap]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro e _
  have inner_eq : ∀ n,
      (if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
        (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0)
        = if ((∀ i, d i ∣ (n + hSeq k i)) ∧ (∀ i, e i ∣ (n + hSeq k i)))
            then lam k R (W k) y d * lam k R (W k) y e else 0 := by
    intro n
    by_cases hd' : ∀ i, d i ∣ (n + hSeq k i) <;>
      by_cases he' : ∀ i, e i ∣ (n + hSeq k i) <;>
      simp [hd', he']
  rw [Finset.sum_congr rfl (fun n _ => inner_eq n), ← Finset.sum_filter]
  rw [Finset.sum_const]
  have hcard :
      ((windowSet K₀ N (W k) ν₀).filter
          (fun n => (∀ i, d i ∣ (n + hSeq k i)) ∧ (∀ i, e i ∣ (n + hSeq k i)))).card
        = congCountTuple k K₀ N ν₀ d e := by
    unfold windowSet congCountTuple
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨hmod, hd', he'⟩
      exact ⟨hmod, fun i => (nat_lcm_dvd_iff _ _ _).mpr ⟨hd' i, he' i⟩⟩
    · rintro ⟨hmod, hlcm⟩
      refine ⟨hmod, fun i => ((nat_lcm_dvd_iff _ _ _).mp (hlcm i)).1,
        fun i => ((nat_lcm_dvd_iff _ _ _).mp (hlcm i)).2⟩
  rw [hcard, nsmul_eq_mul]
  ring
theorem S1_le_main_add_error (k K₀ N R W' ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hW : W' = W k) (hK₀ : 1 ≤ K₀)
    (hsol : ∀ d ∈ kSieveIndex k R W', ∀ e ∈ kSieveIndex k R W', ¬ IsCollisionPair d e →
      ∃ c : ℕ, c % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (c + hSeq k i)) :
    S1 k K₀ N R W' ν₀ y
      ≤ ((K₀ - 1) * N / W' : ℝ) * s1CompatForm k R W' y
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2 := by
  classical
  subst hW
  rw [S1_eq_sum_dd k K₀ N R (W k) ν₀ y rfl]
  set 𝒟 := kSieveIndex k R (W k) with h𝒟
  have hWpos : 0 < W k := Nat.pos_of_ne_zero (W_squarefree k).ne_zero
  have hWR : (W k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWpos.ne'
  have hterm : ∀ d ∈ 𝒟, ∀ e ∈ 𝒟,
      lam k R (W k) y d * lam k R (W k) y e * (congCountTuple k K₀ N ν₀ d e : ℝ)
        ≤ (if IsCollisionPair d e then 0 else
              ((K₀ - 1) * N / W k : ℝ) * s1Summand k R (W k) y d e)
          + 2 ^ (k + 1) * (|lam k R (W k) y d| * |lam k R (W k) y e|) := by
    intro d hd e he
    have hdpos : ∀ i, 0 < d i := fun i => kSieveIndex_coord_pos hd i
    have hepos : ∀ i, 0 < e i := fun i => kSieveIndex_coord_pos he i
    have hmemd := (mem_kSieveIndex_iff d).mp hd
    have hmeme := (mem_kSieveIndex_iff e).mp he
    by_cases hcol : IsCollisionPair d e
    ·
      obtain ⟨i, j, hij, hnc⟩ := id hcol
      have hzero : congCountTuple k K₀ N ν₀ d e = 0 :=
        congCountTuple_collision k K₀ N ν₀ d e hmemd.2.2.1 hmeme.2.2.1 hij hnc
      rw [if_pos hcol, hzero]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    ·
      rw [if_neg hcol]
      have hcompat : ∀ a b, a ≠ b → Nat.Coprime (d a) (e b) := by
        intro a b hab; by_contra h; exact hcol ⟨a, b, hab, h⟩
      have hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hdpos i).ne' (hepos i).ne')
      have hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)) := by
        intro i
        have hld : Nat.lcm (d i) (e i) ∣ d i * e i :=
          Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        exact Nat.Coprime.coprime_dvd_right hld
          ((hmemd.2.2.1 i).symm.mul_right (hmeme.2.2.1 i).symm)
      have hcoplcm : ∀ i j, i ≠ j →
          Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
        intro i j hij
        have hcop_prod : Nat.Coprime (d i * e i) (d j * e j) := by
          apply Nat.Coprime.mul_left
          · exact (hmemd.2.1 i j hij).mul_right (hcompat i j hij)
          · exact (hcompat j i (Ne.symm hij)).symm.mul_right (hmeme.2.1 i j hij)
        have hld : Nat.lcm (d i) (e i) ∣ d i * e i :=
          Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        have hle : Nat.lcm (d j) (e j) ∣ d j * e j :=
          Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        exact (hcop_prod.coprime_dvd_left hld).coprime_dvd_right hle
      have happrox := congCountTuple_approx k K₀ N ν₀ d e hK₀ hlcmpos hcopW hcoplcm
        (hsol d hd e he hcol)
      have hcast : ((W k * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
          = (W k : ℝ) * ∏ i, (Nat.lcm (d i) (e i) : ℝ) := by push_cast; ring
      rw [hcast] at happrox
      have hmaineq : ((K₀ - 1) * N / W k : ℝ) * s1Summand k R (W k) y d e
          = lam k R (W k) y d * lam k R (W k) y e
              * (((K₀ - 1) * N : ℝ) / ((W k : ℝ) * ∏ i, (Nat.lcm (d i) (e i) : ℝ))) := by
        unfold s1Summand
        ring
      rw [hmaineq]
      set CT : ℝ := (congCountTuple k K₀ N ν₀ d e : ℝ) with hCT
      set main : ℝ := ((K₀ - 1) * N : ℝ) / ((W k : ℝ) * ∏ i, (Nat.lcm (d i) (e i) : ℝ))
        with hmain
      have hdisc : lam k R (W k) y d * lam k R (W k) y e * (CT - main)
          ≤ |lam k R (W k) y d| * |lam k R (W k) y e| * 2 ^ (k + 1) := by
        calc lam k R (W k) y d * lam k R (W k) y e * (CT - main)
            ≤ |lam k R (W k) y d * lam k R (W k) y e * (CT - main)| := le_abs_self _
          _ = |lam k R (W k) y d| * |lam k R (W k) y e| * |CT - main| := by
              rw [abs_mul, abs_mul]
          _ ≤ |lam k R (W k) y d| * |lam k R (W k) y e| * 2 ^ (k + 1) :=
              mul_le_mul_of_nonneg_left happrox
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hexp : lam k R (W k) y d * lam k R (W k) y e * (CT - main)
          = lam k R (W k) y d * lam k R (W k) y e * CT
            - lam k R (W k) y d * lam k R (W k) y e * main := by ring
      linarith only [hdisc]
  refine (Finset.sum_le_sum (fun d hd =>
    Finset.sum_le_sum (fun e he => hterm d hd e he))).trans ?_
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  apply add_le_add
  ·
    apply le_of_eq
    unfold s1CompatForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    split_ifs <;> ring
  ·
    apply le_of_eq
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
theorem S1_le (k K₀ N R W' ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ) (f₀ : ℕ → ℝ)
    (hf01 : ∀ n, 0 ≤ f₀ n ∧ f₀ n ≤ 1)
    (hfmono : ∀ d m : ℕ, d ∣ m → 0 < d → f₀ m ≤ f₀ d)
    (hy : ∀ r, y r = if r ∈ kSieveIndex k R W' then ∏ i, f₀ (r i) else 0)
    (hW : W' = W k) (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) (hK₀ : 1 ≤ K₀)
    (hsol : ∀ d ∈ kSieveIndex k R W', ∀ e ∈ kSieveIndex k R W', ¬ IsCollisionPair d e →
      ∃ c : ℕ, c % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (c + hSeq k i)) :
    S1 k K₀ N R W' ν₀ y
      ≤ 2 * ((K₀ - 1) * N / W' : ℝ)
          * (∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2 := by
  have hL2 := S1_le_main_add_error k K₀ N R W' ν₀ y hW hK₀ hsol
  have hcompat := compat_le_two_yside k R W' y f₀ hf01 hfmono hy hW hk hD
  have hcoeff_nonneg : (0 : ℝ) ≤ ((K₀ - 1) * N / W' : ℝ) := by
    have h1 : (0 : ℝ) ≤ (K₀ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
      linarith
    exact div_nonneg (mul_nonneg h1 (by positivity)) (by positivity)
  calc S1 k K₀ N R W' ν₀ y
      ≤ ((K₀ - 1) * N / W' : ℝ) * s1CompatForm k R W' y
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2 := hL2
    _ ≤ ((K₀ - 1) * N / W' : ℝ)
          * (2 * ∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hcompat hcoeff_nonneg) (le_refl _)
    _ = 2 * ((K₀ - 1) * N / W' : ℝ)
          * (∑ r ∈ kSieveIndex k R W', (y r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2 := by ring
omit [TupleChoice] in
theorem S1_trivial_error_le'_uniform (k W' : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ), 2 ≤ R → ∀ (y : (Fin k → ℕ) → ℝ), (∀ r, |y r| ≤ 1) →
      (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2
        ≤ C * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2) := by
  obtain ⟨Cl, hCl1, hCl⟩ := lam_abs_le_sharp_uniform k W'
  have hCl0 : (0 : ℝ) ≤ Cl := le_trans zero_le_one hCl1
  refine ⟨Cl ^ 2, by positivity, ?_⟩
  intro R hR y hy1
  have hlog0 : (0 : ℝ) ≤ 1 + Real.log R := by
    have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hR
    have := Real.log_pos hR1; linarith
  have hsum : ∑ d ∈ kSieveIndex k R W', |lam k R W' y d|
      ≤ (kSieveIndex k R W').card • (Cl * (1 + Real.log R) ^ (k + 1)) :=
    Finset.sum_le_card_nsmul _ _ _ (fun d hd => hCl R hR y hy1 d hd)
  rw [nsmul_eq_mul] at hsum
  have hcard := kSieveIndex_card_le k R W' hR
  have hsum0 : (0 : ℝ) ≤ ∑ d ∈ kSieveIndex k R W', |lam k R W' y d| :=
    Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have hchain : ∑ d ∈ kSieveIndex k R W', |lam k R W' y d|
      ≤ Cl * (R : ℝ) * (1 + Real.log R) ^ (2 * k + 1) := by
    have hexp : k + (k + 1) = 2 * k + 1 := by ring
    calc ∑ d ∈ kSieveIndex k R W', |lam k R W' y d|
        ≤ ((kSieveIndex k R W').card : ℝ) * (Cl * (1 + Real.log R) ^ (k + 1)) := hsum
      _ ≤ ((R : ℝ) * (1 + Real.log R) ^ k) * (Cl * (1 + Real.log R) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hCl0 (pow_nonneg hlog0 _))
      _ = Cl * (R : ℝ) * ((1 + Real.log R) ^ k * (1 + Real.log R) ^ (k + 1)) := by ring
      _ = Cl * (R : ℝ) * (1 + Real.log R) ^ (k + (k + 1)) := by rw [← pow_add]
      _ = Cl * (R : ℝ) * (1 + Real.log R) ^ (2 * k + 1) := by rw [hexp]
  have hee : (2 * k + 1) * 2 = 4 * k + 2 := by ring
  calc (∑ d ∈ kSieveIndex k R W', |lam k R W' y d|) ^ 2
      ≤ (Cl * (R : ℝ) * (1 + Real.log R) ^ (2 * k + 1)) ^ 2 :=
        pow_le_pow_left₀ hsum0 hchain 2
    _ = Cl ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, hee]
end Salt.Maynard
end

-- Salt.Maynard.S2Decomp
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
noncomputable def s2PrimeCount (k K₀ N ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ) : ℕ :=
  ((Finset.Ioc N (K₀ * N)).filter
    (fun n => n % W k = ν₀ % W k ∧ (n + hSeq k m).Prime ∧
      ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))).card
noncomputable def phiLcmProd {k : ℕ} (d e : Fin k → ℕ) : ℝ :=
  ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
end Salt.Maynard
end

-- Salt.Maynard.Transfer
section
open Finset
namespace Salt.Maynard
noncomputable def uVal (k R r : ℕ) : ℝ := (k : ℝ) * Real.log r / Real.log R
noncomputable def fWt (k R r : ℕ) : ℝ := 1 / (1 + Real.log (k : ℝ) * uVal k R r)
noncomputable def R0 (k R : ℕ) (T : ℝ) : ℕ := ⌊(R : ℝ) ^ (T / (k : ℝ))⌋₊
noncomputable def A1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) ^ 2 / (Nat.totient r)
noncomputable def B1 (k R W : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ sqfCop (R0 k R T) W, (fWt k R r) / (Nat.totient r)
lemma uVal_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ uVal k R r := by
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  unfold uVal
  positivity
lemma fWt_denom_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    1 ≤ 1 + Real.log (k : ℝ) * uVal k R r := by
  have hu : 0 ≤ uVal k R r := uVal_nonneg hr hR
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  nlinarith [mul_nonneg hlk hu]
lemma fWt_pos {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 < fWt k R r := by
  unfold fWt
  have := fWt_denom_pos (k := k) (R := R) (r := r) hr hR
  positivity
lemma fWt_le_one {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : fWt k R r ≤ 1 := by
  unfold fWt
  have h := fWt_denom_pos (k := k) (R := R) (r := r) hr hR
  rw [div_le_one (by linarith)]
  linarith
lemma fWt_nonneg {k R r : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : 0 ≤ fWt k R r :=
  (fWt_pos hr hR).le
lemma log_R0_le {k R : ℕ} {T : ℝ} (hR : 2 ≤ R) (hR0 : 1 ≤ R0 k R T) :
    Real.log (R0 k R T) ≤ (T / (k : ℝ)) * Real.log R := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith [show (2 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
  have hy0 : (0 : ℝ) ≤ (R : ℝ) ^ (T / (k : ℝ)) := (Real.rpow_pos_of_pos hRpos _).le
  have hR0pos : (0 : ℝ) < (R0 k R T : ℕ) := by exact_mod_cast hR0
  have hle : ((R0 k R T : ℕ) : ℝ) ≤ (R : ℝ) ^ (T / (k : ℝ)) := by
    rw [R0]; exact Nat.floor_le hy0
  have := Real.log_le_log hR0pos hle
  rwa [Real.log_rpow hRpos] at this
lemma phiAtomSum_lower_explicit (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    (Nat.totient B / B : ℝ) * Real.log x - (Nat.totient B / B : ℝ) * Real.log B
      ≤ phiAtomSum x B :=
  le_trans (copHarmonic_lower B hB x hx) (copHarmonic_le_phiAtomSum x B)
lemma phiAtomSum_upper_explicit (B : ℕ) (hB : B ≠ 0) (x : ℕ) (hx : 2 ≤ x) :
    phiAtomSum x B
      ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by
  have h1 := phiAtomSum_le_mul x B
  have h2 := sum_inv_mul_totient_le x B
  have h3 := copHarmonic_upper B hB x hx
  have hch : 0 ≤ copHarmonic x B := by
    unfold copHarmonic; apply Finset.sum_nonneg; intro n _; positivity
  calc phiAtomSum x B
      ≤ (∑ d ∈ sqfCop x B, (1 : ℝ) / (d * Nat.totient d)) * copHarmonic x B := h1
    _ ≤ 4 * copHarmonic x B := mul_le_mul_of_nonneg_right h2 hch
    _ ≤ 4 * ((Nat.totient B / B : ℝ) * Real.log x + ((Nat.totient B : ℝ) + 1)) := by
        linarith [h3]
    _ = 4 * ((Nat.totient B / B : ℝ) * Real.log x) + 4 * ((Nat.totient B : ℝ) + 1) := by ring
end Salt.Maynard
end

-- Salt.Maynard.TensorA1
section
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def fTilde (k R : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  if r ∈ sqfCop (R0 k R T) (W k) then fWt k R r else 0
noncomputable def yTensor (k R : ℕ) (T : ℝ) (r : Fin k → ℕ) : ℝ :=
  if r ∈ kSieveIndex k R (W k) then ∏ i, fTilde k R T (r i) else 0
theorem tensor_box_eq_A1pow (k R : ℕ) (T : ℝ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin k => sqfCop (R0 k R T) (W k)),
        ∏ i, (fWt k R (r i)) ^ 2 / (Nat.totient (r i) : ℝ))
      = (A1 k R (W k) T) ^ k := by
  rw [Finset.sum_prod_piFinset (sqfCop (R0 k R T) (W k))
        (fun _ r => (fWt k R r) ^ 2 / (Nat.totient r : ℝ))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
theorem yside_le_A1pow (k R : ℕ) (T : ℝ) :
    (∑ r ∈ kSieveIndex k R (W k),
        (yTensor k R T r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
      ≤ (A1 k R (W k) T) ^ k := by
  have hterm : ∀ r ∈ kSieveIndex k R (W k),
      (yTensor k R T r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)
        = if (∀ i, r i ∈ sqfCop (R0 k R T) (W k)) then
            ∏ i, (fWt k R (r i)) ^ 2 / (Nat.totient (r i) : ℝ) else 0 := by
    intro r hr
    simp only [yTensor, if_pos hr]
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    by_cases hall : ∀ i, r i ∈ sqfCop (R0 k R T) (W k)
    · rw [if_pos hall]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [fTilde, if_pos (hall i)]
    · rw [if_neg hall]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp only [fTilde, if_neg hi₀]
      norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← tensor_box_eq_A1pow]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Fintype.mem_piFinset]
    exact hr.2
  · intro r _ _
    exact Finset.prod_nonneg (fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
end Salt.Maynard
end

-- Salt.Maynard.S2Tensor
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
lemma fTilde_nonneg (k R : ℕ) (T : ℝ) (r : ℕ) (hR : 2 ≤ R) : 0 ≤ fTilde k R T r := by
  unfold fTilde
  split_ifs with h
  · have hr : 1 ≤ r := by
      rw [sqfCop, Finset.mem_filter] at h
      exact Nat.one_le_iff_ne_zero.mpr h.2.1.ne_zero
    exact fWt_nonneg hr hR
  · exact le_refl 0
end Salt.Maynard
end

-- Salt.Maynard.HOmit
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
lemma fWt_anti (k R : ℕ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → fWt k R b ≤ fWt k R a := by
  intro a b hb hab
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hab hb
  have hab_le : a ≤ b := Nat.le_of_dvd hb hab
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hloga_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab_le)
  have hu_le : uVal k R a ≤ uVal k R b := by
    unfold uVal
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hloga_le (Nat.cast_nonneg k)) (inv_nonneg.mpr hlogR.le)
  have hden_le : 1 + Real.log (k : ℝ) * uVal k R a ≤ 1 + Real.log (k : ℝ) * uVal k R b := by
    have := mul_le_mul_of_nonneg_left hu_le hlk; linarith
  have hua : 0 ≤ uVal k R a := by
    unfold uVal
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg a)) hlogR.le
  have hden_a_pos : (0 : ℝ) < 1 + Real.log (k : ℝ) * uVal k R a := by
    linarith only [mul_nonneg hlk hua]
  unfold fWt
  exact one_div_le_one_div_of_le hden_a_pos hden_le
end Salt.Maynard
end

-- Salt.Maynard.VAbs
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
lemma fTilde_anti (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) :
    ∀ a b : ℕ, 0 < b → a ∣ b → fTilde k R T b ≤ fTilde k R T a := by
  intro a b hb hab
  by_cases hbmem : b ∈ sqfCop (R0 k R T) (W k)
  · have hamem : a ∈ sqfCop (R0 k R T) (W k) := by
      rw [sqfCop, Finset.mem_filter, Finset.mem_range] at hbmem ⊢
      obtain ⟨hblt, hbsq, hbcop⟩ := hbmem
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hb hab) hblt,
        hbsq.squarefree_of_dvd hab, hbcop.coprime_dvd_left hab⟩
    simp only [fTilde]
    rw [if_pos hbmem, if_pos hamem]
    exact fWt_anti k R hR a b hb hab
  · calc fTilde k R T b = 0 := by simp only [fTilde]; rw [if_neg hbmem]
      _ ≤ fTilde k R T a := fTilde_nonneg k R T a hR
end Salt.Maynard
end

-- Salt.Maynard.S2Collision
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Salt.Maynard
variable [TupleChoice]
noncomputable def Cs : ℝ := 12
noncomputable def s2Summand (k R W : ℕ) (y : (Fin k → ℕ) → ℝ) (d e : Fin k → ℕ) : ℝ :=
  lam k R W y d * lam k R W y e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)
noncomputable def s2CompatFormM (k R W : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (kSieveIndex k R W).filter (fun d => d m = 1),
    ∑ e ∈ (kSieveIndex k R W).filter (fun e => e m = 1),
      if IsCollisionPair d e then 0 else s2Summand k R W y d e
end Salt.Maynard
end

-- Salt.Maynard.CongSolvable
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
theorem cong_solvable (k : ℕ) (d e : Fin k → ℕ) (ν₀ : ℕ)
    (hWpos : 0 < W k) (hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i))
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j))) :
    ∃ c : ℕ, c % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (c + hSeq k i) := by
  classical
  have _ := hWpos
  set a : Fin k → ℕ :=
    fun i => Nat.lcm (d i) (e i) * (hSeq k i / Nat.lcm (d i) (e i) + 1) - hSeq k i
    with ha
  have haZero : ∀ i, Nat.lcm (d i) (e i) ∣ (a i + hSeq k i) := by
    intro i
    have hLpos : 0 < Nat.lcm (d i) (e i) := hlcmpos i
    have hdm := Nat.div_add_mod (hSeq k i) (Nat.lcm (d i) (e i))
    have hmlt := Nat.mod_lt (hSeq k i) hLpos
    have hXY : Nat.lcm (d i) (e i) * (hSeq k i / Nat.lcm (d i) (e i) + 1)
        = Nat.lcm (d i) (e i) * (hSeq k i / Nat.lcm (d i) (e i)) + Nat.lcm (d i) (e i) := by
      ring
    have key : a i + hSeq k i
        = Nat.lcm (d i) (e i) * (hSeq k i / Nat.lcm (d i) (e i) + 1) := by
      simp only [ha]
      omega
    rw [key]
    exact dvd_mul_right _ _
  have haModEq : ∀ i, a i + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
    fun i => Nat.modEq_zero_iff_dvd.mpr (haZero i)
  suffices hgen : ∀ s : Finset (Fin k), ∃ c : ℕ,
      c % W k = ν₀ % W k ∧ ∀ i ∈ s, Nat.lcm (d i) (e i) ∣ (c + hSeq k i) by
    obtain ⟨c, hcW, hc⟩ := hgen Finset.univ
    exact ⟨c, hcW, fun i => hc i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨ν₀, rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert x s hx ih =>
    obtain ⟨c₁, hc₁W, hc₁⟩ := ih
    set M : ℕ := W k * ∏ j ∈ s, Nat.lcm (d j) (e j) with hM
    have hcopx : Nat.Coprime (Nat.lcm (d x) (e x)) M := by
      rw [hM]
      apply Nat.Coprime.mul_right
      · exact (hcopW x).symm
      · apply Nat.Coprime.prod_right
        intro j hj
        exact hcoplcm x j (by rintro rfl; exact hx hj)
    obtain ⟨c, hcx, hcM⟩ := Nat.chineseRemainder hcopx (a x) c₁
    refine ⟨c, ?_, ?_⟩
    ·
      have hWdvd : W k ∣ M := by rw [hM]; exact dvd_mul_right (W k) _
      have hcWk : c % W k = c₁ % W k := hcM.of_dvd hWdvd
      exact hcWk.trans hc₁W
    · intro i hi
      rcases Finset.mem_insert.mp hi with hix | his
      ·
        subst hix
        exact Nat.modEq_zero_iff_dvd.mp ((hcx.add_right (hSeq k i)).trans (haModEq i))
      ·
        have hdvdM : Nat.lcm (d i) (e i) ∣ M := by
          rw [hM]
          exact (Finset.dvd_prod_of_mem _ his).trans (dvd_mul_left _ (W k))
        have hci : c ≡ c₁ [MOD Nat.lcm (d i) (e i)] := hcM.of_dvd hdvdM
        have hc₁0 : c₁ + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
          Nat.modEq_zero_iff_dvd.mpr (hc₁ i his)
        exact Nat.modEq_zero_iff_dvd.mp ((hci.add_right (hSeq k i)).trans hc₁0)
end Salt.Maynard
end

-- Salt.Maynard.S2Eh
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
noncomputable def S2m (k K₀ N R ν₀ : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ windowSet K₀ N (W k) ν₀,
    (if (n + hSeq k m).Prime then (1 : ℝ) else 0) * weightSq k R (W k) y n
noncomputable def deltaPi (k K₀ N : ℕ) (m : Fin k) : ℝ :=
  (primesCount (K₀ * N + hSeq k m) 1 0 : ℝ) - (primesCount (N + hSeq k m) 1 0 : ℝ)
noncomputable def qMod (k : ℕ) (d e : Fin k → ℕ) : ℕ :=
  W k * ∏ i, Nat.lcm (d i) (e i)
private theorem nat_lcm_dvd_iff' (a b c : ℕ) : Nat.lcm a b ∣ c ↔ a ∣ c ∧ b ∣ c :=
  ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
    fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2⟩
theorem S2m_eq_sum_dd (k K₀ N R ν₀ : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    S2m k K₀ N R ν₀ m y
      = ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
          lam k R (W k) y d * lam k R (W k) y e
            * (s2PrimeCount k K₀ N ν₀ m d e : ℝ) := by
  classical
  unfold S2m weightSq
  have step1 : ∀ n,
      (if (n + hSeq k m).Prime then (1 : ℝ) else 0) *
        (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => ∀ i, d i ∣ (n + hSeq k i)),
            lam k R (W k) y d) ^ 2
        = ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
            (if (n + hSeq k m).Prime then (1 : ℝ) else 0) *
              ((if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
               (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0)) := by
    intro n
    rw [Finset.sum_filter, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun n _ => step1 n)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have inner_eq : ∀ n,
      (if (n + hSeq k m).Prime then (1 : ℝ) else 0) *
        ((if ∀ i, d i ∣ (n + hSeq k i) then lam k R (W k) y d else 0) *
         (if ∀ i, e i ∣ (n + hSeq k i) then lam k R (W k) y e else 0))
        = if ((n + hSeq k m).Prime ∧ (∀ i, d i ∣ (n + hSeq k i)) ∧
                (∀ i, e i ∣ (n + hSeq k i)))
            then lam k R (W k) y d * lam k R (W k) y e else 0 := by
    intro n
    by_cases hp : (n + hSeq k m).Prime <;>
      by_cases hd' : ∀ i, d i ∣ (n + hSeq k i) <;>
      by_cases he' : ∀ i, e i ∣ (n + hSeq k i) <;>
      simp [hp, hd', he']
  rw [Finset.sum_congr rfl (fun n _ => inner_eq n), ← Finset.sum_filter, Finset.sum_const]
  have hcard :
      ((windowSet K₀ N (W k) ν₀).filter
          (fun n => (n + hSeq k m).Prime ∧ (∀ i, d i ∣ (n + hSeq k i)) ∧
              (∀ i, e i ∣ (n + hSeq k i)))).card
        = s2PrimeCount k K₀ N ν₀ m d e := by
    unfold windowSet s2PrimeCount
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨hmod, hp, hd', he'⟩
      exact ⟨hmod, hp, fun i => (nat_lcm_dvd_iff' _ _ _).mpr ⟨hd' i, he' i⟩⟩
    · rintro ⟨hmod, hp, hlcm⟩
      refine ⟨hmod, hp, fun i => ((nat_lcm_dvd_iff' _ _ _).mp (hlcm i)).1,
        fun i => ((nat_lcm_dvd_iff' _ _ _).mp (hlcm i)).2⟩
  rw [hcard, nsmul_eq_mul]
  ring
theorem s2PrimeCount_eq_zero_of_dm (k K₀ N R ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (hd : d ∈ kSieveIndex k R (W k)) (hRN : R ≤ N) (hdm : d m ≠ 1) :
    s2PrimeCount k K₀ N ν₀ m d e = 0 := by
  unfold s2PrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rintro ⟨_, hp, hlcm⟩
  have hdvd : d m ∣ (n + hSeq k m) := (Nat.dvd_lcm_left (d m) (e m)).trans (hlcm m)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp (d m) hdvd) with h1 | hself
  · exact hdm h1
  ·
    have hlt : d m < R := kSieveIndex_coord_lt hd m
    have : d m < n + hSeq k m := by omega
    omega
theorem s2PrimeCount_eq_zero_of_em (k K₀ N R ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (he : e ∈ kSieveIndex k R (W k)) (hRN : R ≤ N) (hem : e m ≠ 1) :
    s2PrimeCount k K₀ N ν₀ m d e = 0 := by
  unfold s2PrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rintro ⟨_, hp, hlcm⟩
  have hdvd : e m ∣ (n + hSeq k m) := (Nat.dvd_lcm_right (d m) (e m)).trans (hlcm m)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp (e m) hdvd) with h1 | hself
  · exact hem h1
  · have hlt : e m < R := kSieveIndex_coord_lt he m
    have : e m < n + hSeq k m := by omega
    omega
theorem s2PrimeCount_collision (k K₀ N ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (hd : ∀ i, Nat.Coprime (d i) (W k))
    {i j : Fin k} (hij : i ≠ j) (hcol : ¬ Nat.Coprime (d i) (e j)) :
    s2PrimeCount k K₀ N ν₀ m d e = 0 := by
  unfold s2PrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _hn
  rintro ⟨_hnW, _hprime, hdvd⟩
  obtain ⟨p, hp, hpdi, hpej⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcol
  have hpD : D₀ k < p := D₀_lt_of_prime_dvd_coprime (hd i) hp hpdi
  have h1 : p ∣ (n + hSeq k i) :=
    (dvd_trans hpdi (Nat.dvd_lcm_left (d i) (e i))).trans (hdvd i)
  have h2 : p ∣ (n + hSeq k j) :=
    (dvd_trans hpej (Nat.dvd_lcm_right (d j) (e j))).trans (hdvd j)
  exact not_common_prime_cross hij hp hpD h1 h2
theorem s2CompatMain_eq (k K₀ N R : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ) :
    (deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)) * s2CompatFormM k R (W k) m y
      = ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
            (if IsCollisionPair d e then 0
             else lam k R (W k) y d * lam k R (W k) y e
                    * (deltaPi k K₀ N m
                        / ((Nat.totient (W k) : ℝ)
                            * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)))) := by
  unfold s2CompatFormM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases h : IsCollisionPair d e
  · rw [if_pos h, if_pos h, mul_zero]
  · rw [if_neg h, if_neg h, s2Summand]; ring
theorem S2m_eq_guarded (k K₀ N R ν₀ : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (hRN : R ≤ N) :
    S2m k K₀ N R ν₀ m y
      = ∑ d ∈ kSieveIndex k R (W k), ∑ e ∈ kSieveIndex k R (W k),
          (if d m = 1 ∧ e m = 1 then
            lam k R (W k) y d * lam k R (W k) y e
              * (s2PrimeCount k K₀ N ν₀ m d e : ℝ)
           else 0) := by
  rw [S2m_eq_sum_dd]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  refine Finset.sum_congr rfl (fun e he => ?_)
  by_cases h : d m = 1 ∧ e m = 1
  · rw [if_pos h]
  · rw [if_neg h]
    rw [not_and_or] at h
    rcases h with hdm | hem
    · rw [s2PrimeCount_eq_zero_of_dm k K₀ N R ν₀ m d e hd hRN hdm]; simp
    ·
      rw [s2PrimeCount_eq_zero_of_em k K₀ N R ν₀ m d e he hRN hem]; simp
private theorem totient_prod_coprime {ι : Type*} (f : ι → ℕ) :
    ∀ (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) →
      Nat.totient (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.totient (f i) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    intro hcop
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hcopr : Nat.Coprime (f x) (∏ i ∈ s, f i) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hx hj)
    rw [Nat.totient_mul hcopr]
    congr 1
    exact ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hij)
theorem totient_qMod_eq (k : ℕ) (d e : Fin k → ℕ)
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j))) :
    (Nat.totient (qMod k d e) : ℝ)
      = (Nat.totient (W k) : ℝ) * phiLcmProd d e := by
  unfold qMod phiLcmProd
  have hcopWprod : Nat.Coprime (W k) (∏ i, Nat.lcm (d i) (e i)) :=
    Nat.Coprime.prod_right (fun i _ => hcopW i)
  rw [Nat.totient_mul hcopWprod,
    totient_prod_coprime (fun i => Nat.lcm (d i) (e i)) Finset.univ
      (fun i _ j _ hij => hcoplcm i j hij)]
  push_cast
  ring
omit [TupleChoice] in
theorem disc_le_maxDiscrepancy (x q a : ℕ) (hq : q ≠ 0) (ha : a < q)
    (hcop : Nat.Coprime a q) :
    |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|
      ≤ maxDiscrepancy x q := by
  unfold maxDiscrepancy
  rw [dif_neg hq]
  exact Finset.le_sup'
    (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩)
theorem s2PrimeCount_approx (k K₀ N ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i))
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)))
    (hbij : ∃ a : ℕ, a < qMod k d e ∧ Nat.Coprime a (qMod k d e) ∧
      (s2PrimeCount k K₀ N ν₀ m d e : ℝ)
        = (primesCount (K₀ * N + hSeq k m) (qMod k d e) a : ℝ)
          - (primesCount (N + hSeq k m) (qMod k d e) a : ℝ)) :
    |(s2PrimeCount k K₀ N ν₀ m d e : ℝ)
        - deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ) * phiLcmProd d e)|
      ≤ maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
        + maxDiscrepancy (N + hSeq k m) (qMod k d e) := by
  obtain ⟨a, haq, hacop, hcount⟩ := hbij
  set q := qMod k d e with hqdef
  have hWpos : 0 < W k := Nat.pos_of_ne_zero (W_squarefree k).ne_zero
  have hprodpos : 0 < ∏ i, Nat.lcm (d i) (e i) := Finset.prod_pos (fun i _ => hlcmpos i)
  have hqpos : 0 < q := by rw [hqdef, qMod]; exact Nat.mul_pos hWpos hprodpos
  have hq0 : q ≠ 0 := hqpos.ne'
  have hφq : (Nat.totient q : ℝ) = (Nat.totient (W k) : ℝ) * phiLcmProd d e :=
    totient_qMod_eq k d e hcopW hcoplcm
  have hφqpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hdens : deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ) * phiLcmProd d e)
      = deltaPi k K₀ N m / (Nat.totient q : ℝ) := by rw [hφq]
  rw [hdens, hcount, deltaPi]
  set A := (primesCount (K₀ * N + hSeq k m) q a : ℝ) with hA
  set B := (primesCount (N + hSeq k m) q a : ℝ) with hB
  set PA := (primesCount (K₀ * N + hSeq k m) 1 0 : ℝ) with hPA
  set PB := (primesCount (N + hSeq k m) 1 0 : ℝ) with hPB
  have hsplit : (A - B) - (PA - PB) / (Nat.totient q : ℝ)
      = (A - PA / (Nat.totient q : ℝ)) - (B - PB / (Nat.totient q : ℝ)) := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact disc_le_maxDiscrepancy (K₀ * N + hSeq k m) q a hq0 haq hacop
  · exact disc_le_maxDiscrepancy (N + hSeq k m) q a hq0 haq hacop
private theorem coprime_of_modEq {x y n : ℕ} (h : x ≡ y [MOD n]) :
    Nat.Coprime x n ↔ Nat.Coprime y n := by
  have h' : x % n = y % n := h
  unfold Nat.Coprime
  rw [Nat.gcd_comm x n, Nat.gcd_comm y n, Nat.gcd_rec n x, Nat.gcd_rec n y, h']
private theorem primesCount_diff_eq_interval (x y q a : ℕ) (hyx : y ≤ x) :
    (primesCount x q a : ℝ) - (primesCount y q a : ℝ)
      = (((Finset.Ioc y x).filter (fun p => p.Prime ∧ p % q = a)).card : ℝ) := by
  have hset : Finset.range (x + 1) = Finset.range (y + 1) ∪ Finset.Ioc y x := by
    ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (y + 1)) (Finset.Ioc y x) := by
    rw [Finset.disjoint_left]; intro n hn hn'
    simp only [Finset.mem_range] at hn; simp only [Finset.mem_Ioc] at hn'; omega
  have key : primesCount x q a
      = primesCount y q a
        + ((Finset.Ioc y x).filter (fun p => p.Prime ∧ p % q = a)).card := by
    unfold primesCount
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, hset,
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [key]; push_cast; ring
theorem s2PrimeCount_crt (k K₀ N ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (hdm : d m = 1) (hem : e m = 1)
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)))
    (hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i))
    (hν₀ : ∀ h ∈ H k, Nat.Coprime (ν₀ + h) (W k))
    (hNK : 1 ≤ K₀) :
    ∃ a : ℕ, a < qMod k d e ∧ Nat.Coprime a (qMod k d e) ∧
      (s2PrimeCount k K₀ N ν₀ m d e : ℝ)
        = (primesCount (K₀ * N + hSeq k m) (qMod k d e) a : ℝ)
          - (primesCount (N + hSeq k m) (qMod k d e) a : ℝ) := by
  classical
  have hWpos : 0 < W k := Nat.pos_of_ne_zero (W_squarefree k).ne_zero
  obtain ⟨c, hcW, hclcm⟩ := cong_solvable k d e ν₀ hWpos hlcmpos hcopW hcoplcm
  set q := qMod k d e with hqdef
  have hqM : q = W k * ∏ i, Nat.lcm (d i) (e i) := by rw [hqdef]; rfl
  have hprodpos : 0 < ∏ i, Nat.lcm (d i) (e i) := Finset.prod_pos (fun i _ => hlcmpos i)
  have hqpos : 0 < q := by rw [hqM]; exact Nat.mul_pos hWpos hprodpos
  have hcopWprod : Nat.Coprime (W k) (∏ i, Nat.lcm (d i) (e i)) :=
    Nat.Coprime.prod_right (fun i _ => hcopW i)
  set a := (c + hSeq k m) % q with ha
  refine ⟨a, by rw [ha]; exact Nat.mod_lt _ hqpos, ?_, ?_⟩
  ·
    have hcopW' : Nat.Coprime (c + hSeq k m) (W k) := by
      have hcWmod : c ≡ ν₀ [MOD W k] := hcW
      have hmod : (c + hSeq k m) ≡ (ν₀ + hSeq k m) [MOD W k] :=
        hcWmod.add_right (hSeq k m)
      exact (coprime_of_modEq hmod).mpr (hν₀ (hSeq k m) (hSeq_mem_H k m))
    have hcopL : ∀ i, Nat.Coprime (c + hSeq k m) (Nat.lcm (d i) (e i)) := by
      intro i
      by_cases him : i = m
      · subst him
        rw [hdm, hem, Nat.lcm_one_left]
        exact Nat.coprime_one_right _
      · apply Nat.coprime_of_dvd
        intro p hpp hp_cm hp_lcm
        have hpD : D₀ k < p := D₀_lt_of_prime_dvd_coprime (hcopW i).symm hpp hp_lcm
        have hp_ci : p ∣ (c + hSeq k i) := hp_lcm.trans (hclcm i)
        exact not_common_prime_cross (Ne.symm him) hpp hpD hp_cm hp_ci
    have hcopfull : Nat.Coprime (c + hSeq k m) q := by
      rw [hqM]
      exact Nat.Coprime.mul_right hcopW'
        (Nat.Coprime.prod_right (fun i _ => hcopL i))
    exact (coprime_of_modEq (Nat.mod_modEq (c + hSeq k m) q)).mpr hcopfull
  ·
    have hPiff : ∀ n : ℕ,
        (n % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))
          ↔ n ≡ c [MOD q] := by
      intro n
      constructor
      · rintro ⟨hnW, hnlcm⟩
        have h1 : n ≡ c [MOD W k] := hnW.trans hcW.symm
        have h2 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            n ≡ c [MOD Nat.lcm (d i) (e i)] := by
          intro i _
          have hn0 : n + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
            Nat.modEq_zero_iff_dvd.mpr (hnlcm i)
          have hc0 : c + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
            Nat.modEq_zero_iff_dvd.mpr (hclcm i)
          exact Nat.ModEq.add_right_cancel' (hSeq k i) (hn0.trans hc0.symm)
        have h2prod : n ≡ c [MOD ∏ i, Nat.lcm (d i) (e i)] :=
          modEq_prod_of_pairwise_coprime _ Finset.univ
            (fun i _ j _ hij => hcoplcm i j hij) h2
        rw [hqM]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcopWprod).mp ⟨h1, h2prod⟩
      · intro hn
        have hWdvd : W k ∣ q := by rw [hqM]; exact dvd_mul_right (W k) _
        have h1 : n ≡ c [MOD W k] := hn.of_dvd hWdvd
        refine ⟨(h1 : n % W k = c % W k).trans hcW, fun i => ?_⟩
        have hlcmdvd : Nat.lcm (d i) (e i) ∣ q := by
          rw [hqM]
          exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ (W k))
        have hi : n ≡ c [MOD Nat.lcm (d i) (e i)] := hn.of_dvd hlcmdvd
        have hc0 : c + hSeq k i ≡ 0 [MOD Nat.lcm (d i) (e i)] :=
          Nat.modEq_zero_iff_dvd.mpr (hclcm i)
        exact Nat.modEq_zero_iff_dvd.mp ((hi.add_right (hSeq k i)).trans hc0)
    have hcrt : ∀ n : ℕ,
        (n % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (n + hSeq k i))
          ↔ (n + hSeq k m) % q = a := by
      intro n
      rw [hPiff n]
      constructor
      · intro hn
        have := hn.add_right (hSeq k m)
        rw [ha]; exact this
      · intro hn
        rw [ha] at hn
        exact Nat.ModEq.add_right_cancel' (hSeq k m) hn
    have hbijcard : s2PrimeCount k K₀ N ν₀ m d e
        = ((Finset.Ioc (N + hSeq k m) (K₀ * N + hSeq k m)).filter
            (fun p => p.Prime ∧ p % q = a)).card := by
      unfold s2PrimeCount
      apply Finset.card_nbij' (fun n => n + hSeq k m) (fun p => p - hSeq k m)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
        obtain ⟨⟨hN1, hN2⟩, hmod, hprime, hlcm⟩ := hn
        exact ⟨⟨by omega, by omega⟩, hprime, (hcrt n).mp ⟨hmod, hlcm⟩⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        obtain ⟨⟨hN1, hN2⟩, hprime, hpmod⟩ := hp
        have hpeq : p - hSeq k m + hSeq k m = p := by omega
        have hpred := (hcrt (p - hSeq k m)).mpr (by rw [hpeq]; exact hpmod)
        exact ⟨⟨by omega, by omega⟩, hpred.1, by rw [hpeq]; exact hprime, hpred.2⟩
      · intro n _
        dsimp only
        omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp
        dsimp only
        omega
    rw [hbijcard,
      ← primesCount_diff_eq_interval (K₀ * N + hSeq k m) (N + hSeq k m) q a
        (by have : N ≤ K₀ * N := Nat.le_mul_of_pos_left N hNK; omega)]
theorem s2PrimeCount_approx' (k K₀ N ν₀ : ℕ) (m : Fin k) (d e : Fin k → ℕ)
    (hdm : d m = 1) (hem : e m = 1)
    (hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i))
    (hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)))
    (hcoplcm : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)))
    (hν₀ : ∀ h ∈ H k, Nat.Coprime (ν₀ + h) (W k))
    (hNK : 1 ≤ K₀) :
    |(s2PrimeCount k K₀ N ν₀ m d e : ℝ)
        - deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ) * phiLcmProd d e)|
      ≤ maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
        + maxDiscrepancy (N + hSeq k m) (qMod k d e) :=
  s2PrimeCount_approx k K₀ N ν₀ m d e hlcmpos hcopW hcoplcm
    (s2PrimeCount_crt k K₀ N ν₀ m d e hdm hem hcopW hcoplcm hlcmpos hν₀ hNK)
omit [TupleChoice] in
theorem guarded_double_sum {k : ℕ} (s : Finset (Fin k → ℕ)) (m : Fin k)
    (F : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) :
    ∑ d ∈ s, ∑ e ∈ s, (if d m = 1 ∧ e m = 1 then F d e else 0)
      = ∑ d ∈ s.filter (fun d => d m = 1),
          ∑ e ∈ s.filter (fun e => e m = 1), F d e := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : d m = 1
  · simp only [hd, true_and, if_true, Finset.sum_filter]
  · simp only [hd, false_and, if_false, Finset.sum_const_zero]
end Salt.Maynard
end

-- Salt.Maynard.Lemma53Rel
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset ArithmeticFunction
lemma fTilde_le_one (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) (n : ℕ) : fTilde k R T n ≤ 1 := by
  simp only [fTilde]
  split_ifs with hn
  · have hsq : Squarefree n := by
      rw [sqfCop, Finset.mem_filter] at hn; exact hn.2.1
    exact fWt_le_one (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) hR
  · exact zero_le_one
end Salt.Maynard
end

-- Salt.Maynard.S2CompatEH
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
omit [TupleChoice] in
theorem prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    exact (Nat.Prime.dvd_mul hp).mp (h.trans (Nat.lcm_dvd_mul a b))
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)
theorem compat_lcm_coprime (k R : ℕ) {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {i j : Fin k} (hij : i ≠ j) :
    Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
  obtain ⟨hdsq, hdcop, -, -⟩ := (mem_kSieveIndex_iff d).mp hd
  obtain ⟨hesq, hecop, -, -⟩ := (mem_kSieveIndex_iff e).mp he
  by_contra hnc
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  rcases (prime_dvd_lcm_iff hp).mp hpi with hpdi | hpei <;>
    rcases (prime_dvd_lcm_iff hp).mp hpj with hpdj | hpej
  · exact absurd (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpdi, hpdj⟩)
      (not_not.mpr (hdcop i j hij))
  · exact hcompat ⟨i, j, hij, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpdi, hpej⟩⟩
  · exact hcompat ⟨j, i, hij.symm, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpdj, hpei⟩⟩
  · exact absurd (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpei, hpej⟩)
      (not_not.mpr (hecop i j hij))
theorem yTensor_abs_le_one (k R : ℕ) (T : ℝ) (hR : 2 ≤ R) (r : Fin k → ℕ) :
    |yTensor k R T r| ≤ 1 := by
  simp only [yTensor]
  split_ifs
  · rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => fTilde_nonneg k R T _ hR))]
    calc ∏ i, fTilde k R T (r i) ≤ ∏ _i : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod (fun i _ => fTilde_nonneg k R T _ hR)
            (fun i _ => fTilde_le_one k R T hR _)
      _ = 1 := by simp
  · simp
theorem abs_S2m_sub_compatMain_le (k K₀ N R ν₀ : ℕ) (m : Fin k) (T : ℝ) (hRN : R ≤ N) :
    |S2m k K₀ N R ν₀ m (yTensor k R T)
        - deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)
            * s2CompatFormM k R (W k) m (yTensor k R T)|
      ≤ ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
            (if IsCollisionPair d e then 0
             else |lam k R (W k) (yTensor k R T) d| * |lam k R (W k) (yTensor k R T) e|
                    * |(s2PrimeCount k K₀ N ν₀ m d e : ℝ)
                        - deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ)
                            * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))|) := by
  classical
  have hS2m : S2m k K₀ N R ν₀ m (yTensor k R T)
      = ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
            (if IsCollisionPair d e then 0
             else lam k R (W k) (yTensor k R T) d * lam k R (W k) (yTensor k R T) e
                    * (s2PrimeCount k K₀ N ν₀ m d e : ℝ)) := by
    rw [S2m_eq_guarded k K₀ N R ν₀ m (yTensor k R T) hRN, guarded_double_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.mem_filter] at hd
    by_cases hcol : IsCollisionPair d e
    · rw [if_pos hcol]
      obtain ⟨i, j, hij, hcolij⟩ := hcol
      have hdcop : ∀ i, Nat.Coprime (d i) (W k) := ((mem_kSieveIndex_iff d).mp hd.1).2.2.1
      rw [s2PrimeCount_collision k K₀ N ν₀ m d e hdcop hij hcolij]
      simp
    · rw [if_neg hcol]
  have hcombine : S2m k K₀ N R ν₀ m (yTensor k R T)
        - deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)
            * s2CompatFormM k R (W k) m (yTensor k R T)
      = ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
            (if IsCollisionPair d e then 0
             else lam k R (W k) (yTensor k R T) d * lam k R (W k) (yTensor k R T) e
                    * ((s2PrimeCount k K₀ N ν₀ m d e : ℝ)
                        - deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ)
                            * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)))) := by
    rw [hS2m, s2CompatMain_eq k K₀ N R m (yTensor k R T), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hcol : IsCollisionPair d e
    · simp only [if_pos hcol, sub_zero]
    · rw [if_neg hcol, if_neg hcol, if_neg hcol]; ring
  rw [hcombine]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e _ => ?_))
  by_cases hcol : IsCollisionPair d e
  · rw [if_pos hcol, if_pos hcol, abs_zero]
  · rw [if_neg hcol, if_neg hcol, abs_mul, abs_mul]
end Salt.Maynard
end

-- Salt.Maynard.ChebyshevInterval
section
open Filter Asymptotics Real Topology
open scoped Nat.Prime
namespace Salt.Maynard
private theorem tendsto_logNat_div_sqrt :
    Tendsto (fun N : ℕ => Real.log N / Real.sqrt N) atTop (𝓝 0) := by
  have h : (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) =
      (fun x : ℝ => Real.log x / Real.sqrt x) := by
    funext x; rw [Real.sqrt_eq_rpow]
  have hlo : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).tendsto_div_nhds_zero
  rw [h] at hlo
  exact hlo.comp tendsto_natCast_atTop_atTop
private theorem tendsto_logNat_succ_div :
    Tendsto (fun N : ℕ => Real.log (64 * N + 1) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.log (64 * (N:ℝ) + 1) / (64 * (N:ℝ) + 1))
      atTop (𝓝 0) := by
    have hlo : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hg : Tendsto (fun N : ℕ => 64 * (N:ℝ) + 1) atTop atTop := by
      apply Filter.tendsto_atTop_add_const_right
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 64))
    exact hlo.comp hg
  have h2 : Tendsto (fun N : ℕ => (64 * (N:ℝ) + 1) / (N:ℝ)) atTop (𝓝 64) := by
    have : (fun N : ℕ => (64 * (N:ℝ) + 1) / (N:ℝ))
        =ᶠ[atTop] (fun N : ℕ => 64 + 1 / (N:ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N:ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' this]
    have : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add this)
  have := h1.mul h2
  simp only [zero_mul] at this
  refine (tendsto_congr' ?_).mp this
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hb : 64 * (N:ℝ) + 1 ≠ 0 := by positivity
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
theorem primes_in_interval_ge :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) / Real.log N ≤
        ((Nat.primeCounting (64 * N) : ℝ) - (Nat.primeCounting N : ℝ)) := by
  have key : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) * (N : ℝ) / Real.log N ≤
        ((Nat.primeCounting (64 * N) : ℝ) - (Nat.primeCounting N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 64,
        tendsto_logNat_div_sqrt.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
        tendsto_logNat_succ_div.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
      with N hN64 hsqrt hsucc
    have hN1 : (1 : ℝ) < (N : ℝ) := by linarith [show (64 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN64]
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    set L := Real.log (N : ℝ) with hLdef
    have hL : 0 < L := Real.log_pos hN1
    set s := Real.sqrt (N : ℝ) with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.mpr hN0
    have hss : s * s = (N : ℝ) := Real.mul_self_sqrt hN0.le
    have hlogs : Real.log s = L / 2 := by
      rw [hsdef, Real.log_sqrt hN0.le, hLdef]
    have hLs : L < s := by
      have h := hsqrt; rw [div_lt_one hs0] at h; exact h
    have hsL : s * L ≤ (N : ℝ) := by nlinarith only [hs0, hLs, hss]
    have hsucc' : Real.log (64 * (N : ℝ) + 1) < (N : ℝ) := by
      have h := hsucc; rw [div_lt_one hN0] at h; exact h
    have h64N1 : (1 : ℝ) < 64 * (N : ℝ) := by linarith only [hN1]
    have hD : 0 < Real.log (64 * (N : ℝ)) := Real.log_pos h64N1
    have hD2 : Real.log (64 * (N : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), hLdef]
      have hlog64 : Real.log 64 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN64)
      linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hpi64 := Chebyshev.pi_ge (64 * N)
    push_cast at hpi64
    rw [div_le_iff₀ hD] at hpi64
    have hc64 : (0 : ℝ) ≤ (Nat.primeCounting (64 * N) : ℝ) := by positivity
    have hπ64L : 64 * (N : ℝ) * Real.log 2 - Real.log (64 * (N : ℝ) + 1)
        ≤ (Nat.primeCounting (64 * N) : ℝ) * (2 * L) :=
      hpi64.trans (mul_le_mul_of_nonneg_left hD2 hc64)
    have hpiN := Chebyshev.pi_le_log4_mul_div hN1
    rw [Nat.floor_natCast, hlogs] at hpiN
    have hLne : L ≠ 0 := ne_of_gt hL
    have haux : Real.log 4 * (N : ℝ) / (L / 2) * L = 2 * Real.log 4 * (N : ℝ) := by
      field_simp
    have hpiN' : (Nat.primeCounting N : ℝ) * L
        ≤ 2 * Real.log 4 * (N : ℝ) + s * L := by
      have h := mul_le_mul_of_nonneg_right hpiN hL.le
      rw [add_mul, haux] at h
      linarith
    rw [one_mul, div_le_iff₀ hL]
    nlinarith only [hlog4, hpiN', hπ64L, hsucc', hsL, hN1,
        mul_le_mul_of_nonneg_right hlog2.le hN0.le, (Nat.cast_nonneg _ : 0 ≤ ↑N)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp key
  exact ⟨1, N₀, one_pos, hN₀⟩
end Salt.Maynard
end

-- Salt.Maynard.Endgame
section
namespace Salt.Maynard
variable [TupleChoice]
open Finset
omit [TupleChoice] in
theorem count_le_count_add (p : ℕ → Prop) [DecidablePred p] (a h : ℕ) :
    Nat.count p (a + h) ≤ Nat.count p a + h := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ]
    split_ifs <;> omega
omit [TupleChoice] in
theorem primeCounting_mono : Monotone Nat.primeCounting := by
  intro a b hab
  unfold Nat.primeCounting Nat.primeCounting'
  exact Nat.count_monotone _ (Nat.succ_le_succ hab)
omit [TupleChoice] in
theorem primeCounting_shift_le (N h : ℕ) :
    Nat.primeCounting (N + h) ≤ Nat.primeCounting N + h := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show N + h + 1 = (N + 1) + h by ring]
  exact count_le_count_add _ (N + 1) h
omit [TupleChoice] in
theorem primesCount_one_zero_eq (x : ℕ) : primesCount x 1 0 = Nat.primeCounting x := by
  rw [primesCount_one_zero]; rfl
theorem sum_S2m_eq (k K₀ N R ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ) :
    ∑ m : Fin k, S2m k K₀ N R ν₀ m y
      = ∑ n ∈ windowSet K₀ N (W k) ν₀,
          ((Finset.univ.filter (fun m : Fin k => (n + hSeq k m).Prime)).card : ℝ)
            * weightSq k R (W k) y n := by
  simp only [S2m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_boole]
theorem exists_window_two_primes (k K₀ N R ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hgt : S1 k K₀ N R (W k) ν₀ y < ∑ m : Fin k, S2m k K₀ N R ν₀ m y) :
    ∃ n ∈ windowSet K₀ N (W k) ν₀,
      2 ≤ (Finset.univ.filter (fun m : Fin k => (n + hSeq k m).Prime)).card := by
  by_contra hcon
  rw [sum_S2m_eq, S1] at hgt
  have hle : ∑ n ∈ windowSet K₀ N (W k) ν₀,
        ((Finset.univ.filter (fun m : Fin k => (n + hSeq k m).Prime)).card : ℝ)
          * weightSq k R (W k) y n
      ≤ ∑ n ∈ windowSet K₀ N (W k) ν₀, weightSq k R (W k) y n := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hcard : (Finset.univ.filter (fun m : Fin k => (n + hSeq k m).Prime)).card ≤ 1 := by
      by_contra hc; exact hcon ⟨n, hn, by omega⟩
    calc ((Finset.univ.filter (fun m : Fin k => (n + hSeq k m).Prime)).card : ℝ)
            * weightSq k R (W k) y n
        ≤ 1 * weightSq k R (W k) y n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (by rw [weightSq]; exact sq_nonneg _)
      _ = weightSq k R (W k) y n := one_mul _
  linarith [hgt, hle]
theorem bounded_gap_of_S2_gt_S1 (k K₀ N R ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ)
    (hgt : S1 k K₀ N R (W k) ν₀ y < ∑ m : Fin k, S2m k K₀ N R ν₀ m y) :
    ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(D₀ k : ℤ)) (D₀ k : ℤ) := by
  obtain ⟨n, hn, hcard⟩ := exists_window_two_primes k K₀ N R ν₀ y hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hcard)
  rw [Finset.mem_filter] at hi hj
  have hnN : N < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  refine ⟨n + hSeq k i, n + hSeq k j, by omega, by omega, ?_, hi.2, hj.2, ?_⟩
  · have : hSeq k i ≠ hSeq k j := fun h => hij (hSeq_injective k h)
    omega
  · have hiD : hSeq k i ≤ D₀ k := hSeq_le_D₀ k i
    have hjD : hSeq k j ≤ D₀ k := hSeq_le_D₀ k j
    simp only [Set.mem_Icc]
    constructor <;> push_cast <;> omega
theorem S1_lt_sum_S2m (k K₀ N R ν₀ : ℕ) (y : (Fin k → ℕ) → ℝ)
    (δ errEH cval : ℝ)
    (hφ : 0 < (Nat.totient (W k) : ℝ)) (hcval : 0 ≤ cval) (hδ0 : 0 ≤ δ)
    (hDpi : ∀ m : Fin k, δ ≤ deltaPi k K₀ N m)
    (hcompat : ∀ m : Fin k, cval ≤ s2CompatFormM k R (W k) m y)
    (hEHres : ∀ m : Fin k,
      deltaPi k K₀ N m / (Nat.totient (W k) : ℝ) * s2CompatFormM k R (W k) m y - errEH
        ≤ S2m k K₀ N R ν₀ m y)
    (hnum : S1 k K₀ N R (W k) ν₀ y
      < (k : ℝ) * (δ / (Nat.totient (W k) : ℝ) * cval) - (k : ℝ) * errEH) :
    S1 k K₀ N R (W k) ν₀ y < ∑ m : Fin k, S2m k K₀ N R ν₀ m y := by
  have hlow : ∀ m : Fin k,
      δ / (Nat.totient (W k) : ℝ) * cval - errEH ≤ S2m k K₀ N R ν₀ m y := by
    intro m
    refine le_trans ?_ (hEHres m)
    have hDpinn : 0 ≤ deltaPi k K₀ N m := le_trans hδ0 (hDpi m)
    have hdiv : δ / (Nat.totient (W k) : ℝ) ≤ deltaPi k K₀ N m / (Nat.totient (W k) : ℝ) := by
      gcongr
      exact hDpi m
    have hmain : δ / (Nat.totient (W k) : ℝ) * cval
        ≤ deltaPi k K₀ N m / (Nat.totient (W k) : ℝ) * s2CompatFormM k R (W k) m y :=
      mul_le_mul hdiv (hcompat m) hcval (div_nonneg hDpinn hφ.le)
    linarith
  calc S1 k K₀ N R (W k) ν₀ y
      < (k : ℝ) * (δ / (Nat.totient (W k) : ℝ) * cval) - (k : ℝ) * errEH := hnum
    _ = ∑ _m : Fin k, (δ / (Nat.totient (W k) : ℝ) * cval - errEH) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ m : Fin k, S2m k K₀ N R ν₀ m y := Finset.sum_le_sum (fun m _ => hlow m)
theorem bounded_gaps_reduces (k₀ : ℕ)
    (hwin : ∀ N : ℕ, ∃ (N' R ν₀ : ℕ) (y : (Fin k₀ → ℕ) → ℝ), N ≤ N' ∧
      S1 k₀ 64 N' R (W k₀) ν₀ y < ∑ m : Fin k₀, S2m k₀ 64 N' R ν₀ m y) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧
      p.Prime ∧ q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ) := by
  refine ⟨D₀ k₀, fun N => ?_⟩
  obtain ⟨N', R, ν₀, y, hNN', hwinN⟩ := hwin N
  obtain ⟨p, q, hp, hq, hpq, hpp, hqp, hgap⟩ :=
    bounded_gap_of_S2_gt_S1 k₀ 64 N' R ν₀ y hwinN
  exact ⟨p, q, by omega, by omega, hpq, hpp, hqp, hgap⟩
end Salt.Maynard
end

-- Salt.Maynard.TransferSharp
section
open Finset MeasureTheory intervalIntegral
namespace Salt.Maynard
noncomputable def bParam (k R : ℕ) : ℝ := (k : ℝ) * Real.log k / Real.log R
noncomputable def sF (k R : ℕ) (t : ℝ) : ℝ := 1 + bParam k R * Real.log t
noncomputable def g1F (k R : ℕ) (t : ℝ) : ℝ := (sF k R t)⁻¹
noncomputable def g2F (k R : ℕ) (t : ℝ) : ℝ := (sF k R t)⁻¹ ^ 2
noncomputable def g1D (k R : ℕ) (t : ℝ) : ℝ := -(bParam k R / t) * (sF k R t)⁻¹ ^ 2
noncomputable def g2D (k R : ℕ) (t : ℝ) : ℝ :=
  -(2 * bParam k R / t) * (sF k R t)⁻¹ ^ 3
noncomputable def G1F (k R : ℕ) (t : ℝ) : ℝ := (bParam k R)⁻¹ * Real.log (sF k R t)
noncomputable def G2F (k R : ℕ) (t : ℝ) : ℝ := -((bParam k R)⁻¹ * (sF k R t)⁻¹)
noncomputable def errB1 (_k W : ℕ) : ℝ :=
  (Nat.totient W / W : ℝ) * (Real.log 2 + Real.log W)
noncomputable def errA1 (_k W : ℕ) : ℝ :=
  1 + 8 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1)
lemma bParam_pos {k R : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R) : 0 < bParam k R := by
  have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h2 : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold bParam
  positivity
lemma fWt_eq_g1F (k R r : ℕ) : fWt k R r = g1F k R r := by
  unfold fWt g1F sF bParam uVal
  rw [one_div]
  congr 1
  ring
lemma fWt_sq_eq_g2F (k R r : ℕ) : fWt k R r ^ 2 = g2F k R r := by
  rw [fWt_eq_g1F]; rfl
lemma one_le_sF {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ sF k R t := by
  have h := mul_nonneg hB (Real.log_nonneg ht)
  unfold sF
  linarith
lemma sF_pos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 < sF k R t :=
  lt_of_lt_of_le one_pos (one_le_sF hB ht)
lemma g1F_nonneg {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ g1F k R t := by
  have := sF_pos hB ht
  unfold g1F
  positivity
lemma g1F_le_one {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1F k R t ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sF hB ht)
lemma g2F_nonneg (k R : ℕ) (t : ℝ) : 0 ≤ g2F k R t := by
  unfold g2F
  positivity
lemma g2F_le_one {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g2F k R t ≤ 1 := by
  have h0 := g1F_nonneg hB ht
  have h1 := g1F_le_one hB ht
  unfold g2F
  unfold g1F at h0 h1
  nlinarith only [h0, h1]
lemma hasDerivAt_sF (k R : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (sF k R) (bParam k R / t) t := by
  have h := ((Real.hasDerivAt_log ht).const_mul (bParam k R)).const_add 1
  rwa [div_eq_mul_inv]
lemma hasDerivAt_g1F {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (g1F k R) (g1D k R t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB ht).ne'
  have h := (hasDerivAt_sF k R ht0).inv hsne
  have hval : -(bParam k R / t) / sF k R t ^ 2 = g1D k R t := by
    unfold g1D
    rw [div_eq_mul_inv, inv_pow]
  rw [hval] at h
  exact h
lemma hasDerivAt_g2F {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (g2F k R) (g2D k R t) t := by
  have h := (hasDerivAt_g1F hB ht).pow 2
  have hval : (2 : ℕ) * g1F k R t ^ (2 - 1) * g1D k R t = g2D k R t := by
    unfold g1F g1D g2D
    ring
  rw [hval] at h
  exact h
lemma hasDerivAt_G1F {k R : ℕ} (hB : 0 < bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (G1F k R) (g1F k R t / t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hsne : sF k R t ≠ 0 := (sF_pos hB.le ht).ne'
  have h := ((Real.hasDerivAt_log hsne).comp t (hasDerivAt_sF k R ht0)).const_mul
    (bParam k R)⁻¹
  have hval : (bParam k R)⁻¹ * ((sF k R t)⁻¹ * (bParam k R / t)) = g1F k R t / t := by
    unfold g1F
    field_simp
  rw [hval] at h
  exact h
lemma hasDerivAt_G2F {k R : ℕ} (hB : 0 < bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (G2F k R) (g2F k R t / t) t := by
  have h := ((hasDerivAt_g1F hB.le ht).const_mul (bParam k R)⁻¹).neg
  have hval : -((bParam k R)⁻¹ * g1D k R t) = g2F k R t / t := by
    have ht0 : t ≠ 0 := by positivity
    unfold g1D g2F
    field_simp
  rw [hval] at h
  exact h
lemma continuousOn_sF (k R : ℕ) {s : Set ℝ} (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (sF k R) s :=
  continuousOn_const.add (continuousOn_const.mul (continuousOn_id.log hs))
lemma continuousOn_g1D {k R : ℕ} (hB : 0 ≤ bParam k R) {b : ℝ} :
    ContinuousOn (g1D k R) (Set.Icc 1 b) := by
  have hne0 : ∀ t ∈ Set.Icc (1 : ℝ) b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hsne : ∀ t ∈ Set.Icc (1 : ℝ) b, sF k R t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact (sF_pos hB ht.1).ne'
  exact ((continuousOn_const.div continuousOn_id hne0).neg).mul
    (((continuousOn_sF k R hne0).inv₀ hsne).pow 2)
lemma continuousOn_g2D {k R : ℕ} (hB : 0 ≤ bParam k R) {b : ℝ} :
    ContinuousOn (g2D k R) (Set.Icc 1 b) := by
  have hne0 : ∀ t ∈ Set.Icc (1 : ℝ) b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hsne : ∀ t ∈ Set.Icc (1 : ℝ) b, sF k R t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact (sF_pos hB ht.1).ne'
  exact ((continuousOn_const.div continuousOn_id hne0).neg).mul
    (((continuousOn_sF k R hne0).inv₀ hsne).pow 3)
lemma g1D_nonpos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g1D k R t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h : 0 ≤ bParam k R / t * (sF k R t)⁻¹ ^ 2 := by positivity
  unfold g1D
  linarith
lemma g2D_nonpos {k R : ℕ} (hB : 0 ≤ bParam k R) {t : ℝ} (ht : 1 ≤ t) :
    g2D k R t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h : 0 ≤ 2 * bParam k R / t * (sF k R t)⁻¹ ^ 3 := by
    have hs := (sF_pos hB ht).le
    positivity
  unfold g2D
  linarith
theorem byparts_transfer {w w' G : ℝ → ℝ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc a b)) (c₁ c₂ : ℝ) :
    ∫ t in a..b, -w' t * (c₁ * Real.log t - c₂)
      = (c₁ * (G b - w b * Real.log b) + c₂ * w b)
        - (c₁ * (G a - w a * Real.log a) + c₂ * w a) := by
  have hne0 : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => c₁ * (G t - w t * Real.log t) + c₂ * w t)
        (-w' t * (c₁ * Real.log t - c₂)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := hne0 t ht
    have h1 : HasDerivAt (fun t => w t * Real.log t)
        (w' t * Real.log t + w t * t⁻¹) t :=
      (hw t ht).mul (Real.hasDerivAt_log ht0)
    have h2 := (((hG t ht).sub h1).const_mul c₁).add ((hw t ht).const_mul c₂)
    have hval : c₁ * (w t / t - (w' t * Real.log t + w t * t⁻¹)) + c₂ * w' t
        = -w' t * (c₁ * Real.log t - c₂) := by
      rw [div_eq_mul_inv]
      ring
    rwa [hval] at h2
  have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (hw'c.neg).mul
      ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
  exact integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
noncomputable def aW (W r : ℕ) : ℝ :=
  if 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W then 1 / (Nat.totient r : ℝ) else 0
lemma aW_zero (W : ℕ) : aW W 0 = 0 := by simp [aW]
lemma aW_one (W : ℕ) : aW W 1 = 0 := by simp [aW]
lemma sum_mul_aW_eq (W X : ℕ) (hX : 2 ≤ X) (f : ℝ → ℝ) :
    ∑ r ∈ Finset.Icc 0 (X - 1), f r * aW W r
      = (∑ r ∈ sqfCop X W, f r / (Nat.totient r : ℝ)) - f 1 := by
  have hIcc : Finset.Icc 0 (X - 1) = Finset.range X := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have h1mem : 1 ∈ sqfCop X W := by
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, squarefree_one, Nat.coprime_one_left W⟩
  have herase : (Finset.range X).filter
        (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W)
      = (sqfCop X W).erase 1 := by
    ext r
    rw [sqfCop]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, h2, hsq, hcop⟩
      exact ⟨by omega, hlt, hsq, hcop⟩
    · rintro ⟨hne, hlt, hsq, hcop⟩
      have h0 : r ≠ 0 := hsq.ne_zero
      exact ⟨hlt, by omega, hsq, hcop⟩
  have hsum : ∑ r ∈ Finset.range X, f r * aW W r
      = ∑ r ∈ (Finset.range X).filter
          (fun r => 2 ≤ r ∧ Squarefree r ∧ Nat.Coprime r W),
            f r / (Nat.totient r : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    simp only [aW]
    split_ifs with h
    · rw [mul_one_div]
    · rw [mul_zero]
  rw [hIcc, hsum, herase, Finset.sum_erase_eq_sub h1mem, Nat.totient_one,
    Nat.cast_one, div_one]
lemma B1_bridge (k R W : ℕ) (T : ℝ) (hX : 2 ≤ R0 k R T) :
    B1 k R W T
      = (∑ r ∈ Finset.Icc 0 (R0 k R T - 1), g1F k R r * aW W r) + 1 := by
  rw [sum_mul_aW_eq W (R0 k R T) hX (g1F k R)]
  have hsum : ∑ r ∈ sqfCop (R0 k R T) W, g1F k R r / (Nat.totient r : ℝ)
      = B1 k R W T := by
    unfold B1
    exact Finset.sum_congr rfl (fun r _ => by rw [← fWt_eq_g1F])
  have h1 : g1F k R (1 : ℝ) = 1 := by
    simp [g1F, sF, Real.log_one]
  rw [hsum, h1]
  ring
lemma A1_bridge (k R W : ℕ) (T : ℝ) (hX : 2 ≤ R0 k R T) :
    A1 k R W T
      = (∑ r ∈ Finset.Icc 0 (R0 k R T - 1), g2F k R r * aW W r) + 1 := by
  rw [sum_mul_aW_eq W (R0 k R T) hX (g2F k R)]
  have hsum : ∑ r ∈ sqfCop (R0 k R T) W, g2F k R r / (Nat.totient r : ℝ)
      = A1 k R W T := by
    unfold A1
    exact Finset.sum_congr rfl (fun r _ => by rw [← fWt_sq_eq_g2F])
  have h1 : g2F k R (1 : ℝ) = 1 := by
    simp [g2F, sF, Real.log_one]
  rw [hsum, h1]
  ring
lemma sum_aW_eq_phiAtomSum (W n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 0 n, aW W r = phiAtomSum (n + 1) W - 1 := by
  have h := sum_mul_aW_eq W (n + 1) (by omega) (fun _ => (1 : ℝ))
  simp only [one_mul, Nat.add_sub_cancel] at h
  rw [h]
  rfl
lemma sum_aW_floor_lower (W : ℕ) (hW : W ≠ 0) {t : ℝ} (ht : 2 ≤ t) :
    (Nat.totient W / W : ℝ) * Real.log t
        - ((Nat.totient W / W : ℝ) * Real.log W + 1)
      ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  rw [sum_aW_eq_phiAtomSum W ⌊t⌋₊ (by omega)]
  have hlow := phiAtomSum_lower_explicit W hW (⌊t⌋₊ + 1) (by omega)
  have hcast : ((⌊t⌋₊ + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by push_cast; ring
  have hlog : Real.log t ≤ Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    rw [hcast]
    exact Real.log_le_log ht0 (Nat.lt_floor_add_one t).le
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  linarith [hlow, mul_le_mul_of_nonneg_left hlog hφ0]
lemma sum_aW_floor_upper (W : ℕ) (hW : W ≠ 0) {t : ℝ} (ht : 2 ≤ t) :
    ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r
      ≤ 4 * (Nat.totient W / W : ℝ) * (Real.log t + Real.log 2)
        + 4 * ((Nat.totient W : ℝ) + 1) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  rw [sum_aW_eq_phiAtomSum W ⌊t⌋₊ (by omega)]
  have hup := phiAtomSum_upper_explicit W hW (⌊t⌋₊ + 1) (by omega)
  have hcast : ((⌊t⌋₊ + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by push_cast; ring
  have hle2t : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * t := by
    rw [hcast]
    have := Nat.floor_le ht0.le
    linarith
  have hpos : (0 : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos ⌊t⌋₊
  have hlog : Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log t :=
    calc Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * t) := Real.log_le_log hpos hle2t
      _ = Real.log 2 + Real.log t := Real.log_mul two_ne_zero ht0.ne'
  have hφ0 : (0 : ℝ) ≤ 4 * (Nat.totient W / W : ℝ) := by positivity
  linarith [hup, mul_le_mul_of_nonneg_left hlog hφ0]
lemma abel_aW_eq (W N : ℕ) (w w' : ℝ → ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ))) :
    ∑ r ∈ Finset.Icc 0 N, w r * aW W r
      = w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
        - ∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), DifferentiableAt ℝ w t :=
    fun t ht => (hw t ht).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), deriv w t = w' t :=
    fun t ht => (hw t ht).deriv
  have hint : IntegrableOn (deriv w) (Set.Icc 2 (N : ℝ)) := by
    apply (hw'c.integrableOn_compact isCompact_Icc).congr_fun _ measurableSet_Icc
    intro t ht
    exact (hderiv_eq t ht).symm
  have habel := sum_mul_eq_sub_integral_mul₁ (aW W) (aW_zero W) (aW_one W) (N : ℝ)
    hdiff hint
  rw [Nat.floor_natCast] at habel
  rw [habel]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only
  rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
lemma abel_aW_lower (W N : ℕ) (hN : 2 ≤ N) (w w' G : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ)))
    (hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), w' t ≤ 0)
    (hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
      c₁ * Real.log t - c₂ ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) :
    w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
      + ((c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2))
      ≤ ∑ r ∈ Finset.Icc 0 N, w r * aW W r := by
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heq := abel_aW_eq W N w w' hw hw'c
  have hbp := byparts_transfer (a := 2) (b := (N : ℝ)) one_le_two hle hw hG hw'c c₁ c₂
  rw [intervalIntegral.integral_of_le hle] at hbp
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hint1 : IntegrableOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.Ioc 2 (N : ℝ)) := by
    have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
        (Set.Icc 2 (N : ℝ)) :=
      (hw'c.neg).mul
        ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t => -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)) (Set.Ioc 2 (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc (aW W) (m := 0) (by norm_num)
      (hw'c.integrableOn_compact isCompact_Icc)).mono_set
        Set.Ioc_subset_Icc_self).neg
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -w' t * (c₁ * Real.log t - c₂))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc ?_
    intro t ht
    have hneg : 0 ≤ -w' t := by
      have := hw'neg t (Set.Ioc_subset_Icc_self ht)
      linarith
    linarith [mul_le_mul_of_nonneg_left (hΦ t ht) hneg]
  rw [MeasureTheory.integral_neg] at hmono
  have hfinal : (c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2)
      ≤ -∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r := by
    rw [← hbp]
    exact hmono
  rw [heq]
  linarith [hfinal]
lemma abel_aW_upper (W N : ℕ) (hN : 2 ≤ N) (w w' G : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hw : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt w (w' t) t)
    (hG : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt G (w t / t) t)
    (hw'c : ContinuousOn w' (Set.Icc (2 : ℝ) (N : ℝ)))
    (hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), w' t ≤ 0)
    (hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
      (∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r) ≤ c₁ * Real.log t - c₂) :
    ∑ r ∈ Finset.Icc 0 N, w r * aW W r
      ≤ w N * (∑ r ∈ Finset.Icc 0 N, aW W r)
        + ((c₁ * (G N - w N * Real.log N) + c₂ * w N)
          - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2)) := by
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have heq := abel_aW_eq W N w w' hw hw'c
  have hbp := byparts_transfer (a := 2) (b := (N : ℝ)) one_le_two hle hw hG hw'c c₁ c₂
  rw [intervalIntegral.integral_of_le hle] at hbp
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), t ≠ 0 := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    linarith [ht.1]
  have hint1 : IntegrableOn (fun t => -w' t * (c₁ * Real.log t - c₂))
      (Set.Ioc 2 (N : ℝ)) := by
    have hcont : ContinuousOn (fun t => -w' t * (c₁ * Real.log t - c₂))
        (Set.Icc 2 (N : ℝ)) :=
      (hw'c.neg).mul
        ((continuousOn_const.mul (continuousOn_id.log hne0)).sub continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t => -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)) (Set.Ioc 2 (N : ℝ)) :=
    ((integrableOn_mul_sum_Icc (aW W) (m := 0) (by norm_num)
      (hw'c.integrableOn_compact isCompact_Icc)).mono_set
        Set.Ioc_subset_Icc_self).neg
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -(w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), -w' t * (c₁ * Real.log t - c₂) := by
    refine setIntegral_mono_on hint2 hint1 measurableSet_Ioc ?_
    intro t ht
    have hneg : 0 ≤ -w' t := by
      have := hw'neg t (Set.Ioc_subset_Icc_self ht)
      linarith
    linarith [mul_le_mul_of_nonneg_left (hΦ t ht) hneg]
  rw [MeasureTheory.integral_neg] at hmono
  have hfinal : -(∫ t in Set.Ioc 2 (N : ℝ), w' t * ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)
      ≤ (c₁ * (G N - w N * Real.log N) + c₂ * w N)
        - (c₁ * (G 2 - w 2 * Real.log 2) + c₂ * w 2) := by
    rw [← hbp]
    exact hmono
  rw [heq]
  linarith [hfinal]
lemma inv_mul_log_sF_two_le {k R : ℕ} (hB : 0 < bParam k R) :
    (bParam k R)⁻¹ * Real.log (sF k R 2) ≤ Real.log 2 := by
  have hs2pos : (0 : ℝ) < sF k R 2 := sF_pos hB.le one_le_two
  have h1 : Real.log (sF k R 2) ≤ bParam k R * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos hs2pos
    have h2 : sF k R 2 - 1 = bParam k R * Real.log 2 := by
      unfold sF
      ring
    linarith
  calc (bParam k R)⁻¹ * Real.log (sF k R 2)
      ≤ (bParam k R)⁻¹ * (bParam k R * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB.le)
    _ = Real.log 2 := by field_simp
theorem B1_lower_sharp (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (_hT : 1 ≤ T) (hX : 4 ≤ R0 k R T) :
    (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * Real.log (1 + bParam k R * Real.log (R0 k R T - 1))
      - errB1 k W ≤ B1 k R W T := by
  have hB : 0 < bParam k R := bParam_pos (by omega) hR
  have hB0 : 0 ≤ bParam k R := hB.le
  have hN2 : 2 ≤ R0 k R T - 1 := by omega
  have hNr : (2 : ℝ) ≤ ((R0 k R T - 1 : ℕ) : ℝ) := by exact_mod_cast hN2
  have hcastN : ((R0 k R T - 1 : ℕ) : ℝ) = (R0 k R T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hcastN, B1_bridge k R W T (by omega)]
  have hw : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (g1F k R) (g1D k R t) t :=
    fun t ht => hasDerivAt_g1F hB0 (le_trans one_le_two ht.1)
  have hG : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (G1F k R) (g1F k R t / t) t :=
    fun t ht => hasDerivAt_G1F hB (le_trans one_le_two ht.1)
  have hw'c : ContinuousOn (g1D k R) (Set.Icc 2 ((R0 k R T - 1 : ℕ) : ℝ)) :=
    (continuousOn_g1D hB0).mono (Set.Icc_subset_Icc_left one_le_two)
  have hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ), g1D k R t ≤ 0 :=
    fun t ht => g1D_nonpos hB0 (le_trans one_le_two ht.1)
  have hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      (Nat.totient W / W : ℝ) * Real.log t
          - ((Nat.totient W / W : ℝ) * Real.log W + 1)
        ≤ ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r :=
    fun t ht => sum_aW_floor_lower W hW (le_of_lt ht.1)
  have hcore := abel_aW_lower W (R0 k R T - 1) hN2 (g1F k R) (g1D k R) (G1F k R)
    ((Nat.totient W / W : ℝ)) ((Nat.totient W / W : ℝ) * Real.log W + 1)
    hw hG hw'c hw'neg hΦ
  have hSN := sum_aW_floor_lower W hW (t := ((R0 k R T - 1 : ℕ) : ℝ)) hNr
  rw [Nat.floor_natCast] at hSN
  have hg1N0 : 0 ≤ g1F k R ((R0 k R T - 1 : ℕ) : ℝ) :=
    g1F_nonneg hB0 (by linarith)
  have hbdry := mul_le_mul_of_nonneg_left hSN hg1N0
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  have hg120 : 0 ≤ g1F k R 2 := g1F_nonneg hB0 one_le_two
  have hg121 : g1F k R 2 ≤ 1 := g1F_le_one hB0 one_le_two
  have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hclo0 : 0 ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 := by positivity
  have hclog12 : ((Nat.totient W / W : ℝ) * Real.log W + 1) * g1F k R 2
      ≤ (Nat.totient W / W : ℝ) * Real.log W + 1 :=
    mul_le_of_le_one_right hclo0 hg121
  have hprod0 : 0 ≤ (Nat.totient W / W : ℝ) * (g1F k R 2 * Real.log 2) :=
    mul_nonneg hφ0 (mul_nonneg hg120 hlog2)
  have hs2' := mul_le_mul_of_nonneg_left (inv_mul_log_sF_two_le hB) hφ0
  simp only [G1F, sF] at hcore
  simp only [sF] at hs2'
  simp only [errB1]
  linarith [hcore, hbdry, hs2', hclog12, hprod0]
theorem A1_upper_sharp (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k)
    (hR : 2 ≤ R) (_hT : 1 ≤ T) (hX : 4 ≤ R0 k R T) :
    A1 k R W T
      ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
            * (1 - (1 + bParam k R * Real.log (R0 k R T))⁻¹)
        + 4 * (Nat.totient W / W : ℝ)
            * Real.log (R0 k R T)
            * ((1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) ^ 2
        + errA1 k W := by
  have hB : 0 < bParam k R := bParam_pos (by omega) hR
  have hB0 : 0 ≤ bParam k R := hB.le
  have hN2 : 2 ≤ R0 k R T - 1 := by omega
  have hNr : (2 : ℝ) ≤ ((R0 k R T - 1 : ℕ) : ℝ) := by exact_mod_cast hN2
  have hcastN : ((R0 k R T - 1 : ℕ) : ℝ) = (R0 k R T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hcastN, A1_bridge k R W T (by omega)]
  have hw : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (g2F k R) (g2D k R t) t :=
    fun t ht => hasDerivAt_g2F hB0 (le_trans one_le_two ht.1)
  have hG : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      HasDerivAt (G2F k R) (g2F k R t / t) t :=
    fun t ht => hasDerivAt_G2F hB (le_trans one_le_two ht.1)
  have hw'c : ContinuousOn (g2D k R) (Set.Icc 2 ((R0 k R T - 1 : ℕ) : ℝ)) :=
    (continuousOn_g2D hB0).mono (Set.Icc_subset_Icc_left one_le_two)
  have hw'neg : ∀ t ∈ Set.Icc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ), g2D k R t ≤ 0 :=
    fun t ht => g2D_nonpos hB0 (le_trans one_le_two ht.1)
  have hΦ : ∀ t ∈ Set.Ioc (2 : ℝ) ((R0 k R T - 1 : ℕ) : ℝ),
      (∑ r ∈ Finset.Icc 0 ⌊t⌋₊, aW W r)
        ≤ 4 * (Nat.totient W / W : ℝ) * Real.log t
            - (-(4 * (Nat.totient W / W : ℝ) * Real.log 2
                + 4 * ((Nat.totient W : ℝ) + 1))) := by
    intro t ht
    have h := sum_aW_floor_upper W hW (le_of_lt ht.1)
    linarith
  have hcore := abel_aW_upper W (R0 k R T - 1) hN2 (g2F k R) (g2D k R) (G2F k R)
    (4 * (Nat.totient W / W : ℝ))
    (-(4 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1)))
    hw hG hw'c hw'neg hΦ
  have hSNu := sum_aW_floor_upper W hW (t := ((R0 k R T - 1 : ℕ) : ℝ)) hNr
  rw [Nat.floor_natCast] at hSNu
  have hg2N0 : 0 ≤ g2F k R ((R0 k R T - 1 : ℕ) : ℝ) := g2F_nonneg k R _
  have hbdry := mul_le_mul_of_nonneg_left hSNu hg2N0
  have hφ0 : (0 : ℝ) ≤ (Nat.totient W / W : ℝ) := by positivity
  have hg220 : 0 ≤ g2F k R 2 := g2F_nonneg k R 2
  have hg221 : g2F k R 2 ≤ 1 := g2F_le_one hB0 one_le_two
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hchi0 : (0 : ℝ) ≤ 4 * (Nat.totient W / W : ℝ) * Real.log 2
      + 4 * ((Nat.totient W : ℝ) + 1) := by positivity
  have hcg22 : (4 * (Nat.totient W / W : ℝ) * Real.log 2
        + 4 * ((Nat.totient W : ℝ) + 1)) * g2F k R 2
      ≤ 4 * (Nat.totient W / W : ℝ) * Real.log 2 + 4 * ((Nat.totient W : ℝ) + 1) :=
    mul_le_of_le_one_right hchi0 hg221
  have hprod2 : (Nat.totient W / W : ℝ) * (g2F k R 2 * Real.log 2)
      ≤ (Nat.totient W / W : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hlog2 hg221) hφ0
  have hs2prod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_le_one_of_one_le₀ (one_le_sF hB0 one_le_two)) (inv_nonneg.mpr hB0)) hφ0
  have hXpos : (0 : ℝ) < ((R0 k R T - 1 : ℕ) : ℝ) := by linarith
  have hNX : ((R0 k R T - 1 : ℕ) : ℝ) ≤ (R0 k R T : ℝ) := by
    exact_mod_cast (by omega : R0 k R T - 1 ≤ R0 k R T)
  have hsNpos : 0 < sF k R ((R0 k R T - 1 : ℕ) : ℝ) := sF_pos hB0 (by linarith)
  have hsFNX : sF k R ((R0 k R T - 1 : ℕ) : ℝ) ≤ sF k R (R0 k R T : ℝ) := by
    unfold sF
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hXpos hNX) hB0
    linarith
  have hinv : (sF k R (R0 k R T : ℝ))⁻¹ ≤ (sF k R ((R0 k R T - 1 : ℕ) : ℝ))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hsNpos hsFNX
  have hinv4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hB0)) hφ0
  have hbnd0 : 0 ≤ 4 * (Nat.totient W / W : ℝ) * Real.log (R0 k R T : ℝ)
      * ((1 + bParam k R * Real.log ((R0 k R T - 1 : ℕ) : ℝ))⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (sq_nonneg _)
  simp only [G2F, sF] at hcore
  simp only [sF] at hs2prod hinv4
  simp only [errA1]
  linarith [hcore, hbdry, hcg22, hprod2, hs2prod, hinv4, hbnd0]
end Salt.Maynard
end

-- Salt.Maynard.RatioCore
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
theorem B1_ratio_lower (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hbLo : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEB : errB1 k W ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * Real.log k / 18) :
    (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * Real.log k / 18 ≤ B1 k R W T := by
  have hbpos : 0 < bParam k R := bParam_pos (by omega) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hWpos : 0 < W := Nat.pos_of_ne_zero hW
  have hφWpos : (0 : ℝ) < (Nat.totient W / W : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  have hQ0 : 0 ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ :=
    (mul_pos hφWpos (inv_pos.mpr hbpos)).le
  have hsharp := B1_lower_sharp k R W T hW hk hR hT1 hX
  have hk19nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_nonneg hkpos.le _
  have hM : (1 / 9 : ℝ) * Real.log k
      ≤ Real.log (1 + bParam k R * Real.log (R0 k R T - 1)) := by
    have hk19pos : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_pos_of_pos hkpos _
    have hle : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ 1 + bParam k R * Real.log (R0 k R T - 1) := by
      linarith [hbLo]
    have h := Real.log_le_log hk19pos hle
    rwa [Real.log_rpow hkpos] at h
  have hQM := mul_le_mul_of_nonneg_left hM hQ0
  set Q := (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ with hQdef
  set L := Real.log k with hLdef
  set b := B1 k R W T with hbdef
  clear_value Q L b
  linarith only [hsharp, hQM, hEB]
omit [TupleChoice] in
theorem A1_ratio_upper (k R W : ℕ) (T : ℝ) (hW : W ≠ 0) (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T) (hX : 4 ≤ R0 k R T)
    (hbLo : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k W ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹) :
    A1 k R W T ≤ 9 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) := by
  have hbpos : 0 < bParam k R := bParam_pos (by omega) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hlogkpos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogkne : Real.log k ≠ 0 := ne_of_gt hlogkpos
  have hlogRpos : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hlogRne : Real.log R ≠ 0 := ne_of_gt hlogRpos
  have hR0_1 : 1 ≤ R0 k R T := by omega
  have hLR0nn : 0 ≤ Real.log (R0 k R T) := Real.log_nonneg (by exact_mod_cast hR0_1)
  have hk19nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_nonneg hkpos.le _
  have hPpos : 0 < 1 + bParam k R * Real.log (R0 k R T - 1) := by linarith [hbLo]
  have hP2 : 0 < (1 + bParam k R * Real.log (R0 k R T - 1)) ^ 2 := pow_pos hPpos 2
  have hlogR0 : Real.log (R0 k R T) ≤ (T / (k : ℝ)) * Real.log R := log_R0_le hR hR0_1
  have hbTk : bParam k R * ((T / (k : ℝ)) * Real.log R) = (k : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [hT]; unfold bParam; field_simp
  have hbU : bParam k R * Real.log (R0 k R T) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
    calc bParam k R * Real.log (R0 k R T)
        ≤ bParam k R * ((T / (k : ℝ)) * Real.log R) :=
          mul_le_mul_of_nonneg_left hlogR0 hbpos.le
      _ = (k : ℝ) ^ ((1 : ℝ) / 8) := hbTk
  have hk18le29 : (k : ℝ) ^ ((1 : ℝ) / 8) ≤ (k : ℝ) ^ ((2 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have hkey : bParam k R * Real.log (R0 k R T)
      ≤ (1 + bParam k R * Real.log (R0 k R T - 1)) ^ 2 := by
    calc bParam k R * Real.log (R0 k R T)
        ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := hbU
      _ ≤ (k : ℝ) ^ ((2 : ℝ) / 9) := hk18le29
      _ = ((k : ℝ) ^ ((1 : ℝ) / 9)) ^ 2 := by
          rw [pow_two, ← Real.rpow_add hkpos]; norm_num
      _ ≤ (1 + bParam k R * Real.log (R0 k R T - 1)) ^ 2 :=
          pow_le_pow_left₀ hk19nn (by linarith [hbLo]) 2
  have hstar : Real.log (R0 k R T)
        * ((1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) ^ 2 ≤ (bParam k R)⁻¹ := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hP2, inv_mul_eq_div, le_div_iff₀ hbpos]
    linarith only [hkey]
  have harg_pos : 0 < 1 + bParam k R * Real.log (R0 k R T) := by
    linarith [mul_nonneg hbpos.le hLR0nn]
  have hQ0 : 0 ≤ (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ := by
    have hWpos : 0 < W := Nat.pos_of_ne_zero hW
    have hφWpos : (0 : ℝ) < (Nat.totient W / W : ℝ) :=
      div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
    exact (mul_pos hφWpos (inv_pos.mpr hbpos)).le
  have hT1b : 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
        * (1 - (1 + bParam k R * Real.log (R0 k R T))⁻¹)
      ≤ 4 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) := by
    have hinv0 : 0 ≤ (1 + bParam k R * Real.log (R0 k R T))⁻¹ := inv_nonneg.mpr harg_pos.le
    have hle1 : 1 - (1 + bParam k R * Real.log (R0 k R T))⁻¹ ≤ 1 := by linarith
    have hC0 : 0 ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ := by linarith only [hQ0]
    calc 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹
            * (1 - (1 + bParam k R * Real.log (R0 k R T))⁻¹)
        ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle1 hC0
      _ = 4 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) := by ring
  have hT2b : 4 * (Nat.totient W / W : ℝ) * Real.log (R0 k R T)
        * ((1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) ^ 2
      ≤ 4 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) := by
    have h4φ : 0 ≤ 4 * (Nat.totient W / W : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstar h4φ
    calc 4 * (Nat.totient W / W : ℝ) * Real.log (R0 k R T)
            * ((1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) ^ 2
        = 4 * (Nat.totient W / W : ℝ)
            * (Real.log (R0 k R T)
              * ((1 + bParam k R * Real.log (R0 k R T - 1))⁻¹) ^ 2) := by ring
      _ ≤ 4 * (Nat.totient W / W : ℝ) * (bParam k R)⁻¹ := hmul
      _ = 4 * ((Nat.totient W / W : ℝ) * (bParam k R)⁻¹) := by ring
  have hsharp := A1_upper_sharp k R W T hW hk hR hT1 hX
  linarith [hsharp, add_le_add (add_le_add hT1b hT2b) hEA]
theorem ratio_core_lower (k R : ℕ) (T : ℝ)
    (hk : 3 ≤ k) (hR : 2 ≤ R)
    (hT : T = (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k) (hT1 : 1 ≤ T)
    (hX : 4 ≤ R0 k R T)
    (hbLo : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k R * Real.log (R0 k R T - 1))
    (hEA : errA1 k (W k) ≤ (Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹)
    (hEB : errB1 k (W k)
        ≤ (Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹ * Real.log k / 18) :
    (Nat.totient (W k) / W k : ℝ) * Real.log R * Real.log k / 2916
      ≤ (k : ℝ) * (B1 k R (W k) T) ^ 2 / (A1 k R (W k) T) := by
  have hW : W k ≠ 0 := (W_squarefree k).ne_zero
  have hbpos : 0 < bParam k R := bParam_pos (by omega) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hlogkpos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogkne : Real.log k ≠ 0 := ne_of_gt hlogkpos
  have hWpos : 0 < W k := Nat.pos_of_ne_zero hW
  have hWRne : (W k : ℝ) ≠ 0 := by exact_mod_cast hW
  have hφWpos : (0 : ℝ) < (Nat.totient (W k) / W k : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  have hQpos : 0 < (Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹ :=
    mul_pos hφWpos (inv_pos.mpr hbpos)
  have hBlo := B1_ratio_lower k R (W k) T hW hk hR hT1 hX hbLo hEB
  have hAup := A1_ratio_upper k R (W k) T hW hk hR hT hT1 hX hbLo hEA
  have ha0 : 0 < A1 k R (W k) T := by
    have h1mem : 1 ∈ sqfCop (R0 k R T) (W k) := by
      rw [sqfCop, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, squarefree_one, Nat.coprime_one_left (W k)⟩
    unfold A1
    apply Finset.sum_pos'
    · intro r _; positivity
    · refine ⟨1, h1mem, ?_⟩
      have hf : 0 < fWt k R 1 := fWt_pos (le_refl 1) hR
      have hφ1 : (Nat.totient 1 : ℝ) = 1 := by simp
      rw [hφ1, div_one]
      exact pow_pos hf 2
  have hbinv : (bParam k R)⁻¹ = Real.log R / ((k : ℝ) * Real.log k) := by
    unfold bParam; rw [inv_div]
  have hkey2 : (Nat.totient (W k) / W k : ℝ) * Real.log R * Real.log k
      = (k : ℝ) * ((Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹) * (Real.log k) ^ 2 := by
    rw [hbinv]; field_simp
  set Q := (Nat.totient (W k) / W k : ℝ) * (bParam k R)⁻¹ with hQdef
  set L := Real.log k with hLdef
  set a := A1 k R (W k) T with hadef
  set b := B1 k R (W k) T with hbdef
  clear_value Q L a b
  rw [hkey2, le_div_iff₀ ha0]
  have hbnn : 0 ≤ Q * L / 18 := div_nonneg (mul_nonneg hQpos.le hlogkpos.le) (by norm_num)
  have hbsq : (Q * L / 18) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hbnn hBlo 2
  have hVnn : 0 ≤ (k : ℝ) * Q * L ^ 2 / 2916 :=
    div_nonneg (mul_nonneg (mul_nonneg hkpos.le hQpos.le) (sq_nonneg L)) (by norm_num)
  calc (k : ℝ) * Q * L ^ 2 / 2916 * a
      ≤ (k : ℝ) * Q * L ^ 2 / 2916 * (9 * Q) := mul_le_mul_of_nonneg_left hAup hVnn
    _ = (k : ℝ) * (Q * L / 18) ^ 2 := by ring
    _ ≤ (k : ℝ) * b ^ 2 := mul_le_mul_of_nonneg_left hbsq hkpos.le
end Salt.Maynard
end

-- Salt.Maynard.S2FiberCount
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
private theorem lcm_dvd_mul (a b : ℕ) : Nat.lcm a b ∣ a * b :=
  ⟨Nat.gcd a b, by rw [← Nat.gcd_mul_lcm]; ring⟩
theorem lcm_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact sup_le (ha.natFactorization_le_one p) (hb.natFactorization_le_one p)
private theorem lcm_coprime_W {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k)) (i : Fin k) :
    Nat.Coprime (W k) (Nat.lcm (d i) (e i)) := by
  have hdW : Nat.Coprime (d i) (W k) := ((mem_kSieveIndex_iff d).mp hd).2.2.1 i
  have heW : Nat.Coprime (e i) (W k) := ((mem_kSieveIndex_iff e).mp he).2.2.1 i
  exact ((hdW.symm).mul_right (heW.symm)).coprime_dvd_right (lcm_dvd_mul _ _)
private theorem pair_coord_unique {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {p : ℕ} (hp : p.Prime) {i j : Fin k}
    (hi : p ∣ d i ∨ p ∣ e i) (hj : p ∣ d j ∨ p ∣ e j) : i = j := by
  by_contra hne
  rcases hi with hdi | hei <;> rcases hj with hdj | hej
  · exact hne (prime_dvd_coord_unique hd hp hdi hdj)
  · exact hcompat ⟨i, j, hne, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdi, hej⟩⟩
  · exact hcompat ⟨j, i, Ne.symm hne, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdj, hei⟩⟩
  · exact hne (prime_dvd_coord_unique he hp hei hej)
private theorem lcm_pairwise_coprime {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {i j : Fin k} (hij : i ≠ j) :
    Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hi : p ∣ d i ∨ p ∣ e i := (Nat.Prime.dvd_mul hp).mp (hpi.trans (lcm_dvd_mul _ _))
  have hj : p ∣ d j ∨ p ∣ e j := (Nat.Prime.dvd_mul hp).mp (hpj.trans (lcm_dvd_mul _ _))
  exact hij (pair_coord_unique hd he hcompat hp hi hj)
private theorem qMod_squarefree {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) : Squarefree (qMod k d e) := by
  have hdsq := ((mem_kSieveIndex_iff d).mp hd).1
  have hesq := ((mem_kSieveIndex_iff e).mp he).1
  have hprodsq : Squarefree (∏ i, Nat.lcm (d i) (e i)) :=
    squarefree_prod_coprime _ _ (fun i _ => lcm_squarefree (hdsq i) (hesq i))
      (fun i _ j _ hij => lcm_pairwise_coprime hd he hcompat hij)
  have hcopW : Nat.Coprime (W k) (∏ i, Nat.lcm (d i) (e i)) :=
    Nat.Coprime.prod_right (fun i _ => lcm_coprime_W hd he i)
  unfold qMod
  rw [Nat.squarefree_mul hcopW]
  exact ⟨W_squarefree k, hprodsq⟩
private theorem qMod_mem_range {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k)) :
    qMod k d e ∈ Finset.range (W k * R ^ 2 + 1) := by
  rw [Finset.mem_range]
  have hdprod : ∏ i, d i < R := ((mem_kSieveIndex_iff d).mp hd).2.2.2
  have heprod : ∏ i, e i < R := ((mem_kSieveIndex_iff e).mp he).2.2.2
  have hlcmdvd : (∏ i, Nat.lcm (d i) (e i)) ∣ (∏ i, d i) * (∏ i, e i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => lcm_dvd_mul _ _)
  have hprodpos : 0 < (∏ i, d i) * (∏ i, e i) :=
    Nat.mul_pos (Finset.prod_pos (fun i _ => kSieveIndex_coord_pos hd i))
      (Finset.prod_pos (fun i _ => kSieveIndex_coord_pos he i))
  have hlcmle : ∏ i, Nat.lcm (d i) (e i) ≤ (∏ i, d i) * (∏ i, e i) :=
    Nat.le_of_dvd hprodpos hlcmdvd
  have hbound : (∏ i, d i) * (∏ i, e i) ≤ R * R :=
    Nat.mul_le_mul (Nat.le_of_lt hdprod) (Nat.le_of_lt heprod)
  have hq : qMod k d e ≤ W k * (R * R) := by
    unfold qMod
    exact Nat.mul_le_mul (le_refl (W k)) (le_trans hlcmle hbound)
  rw [pow_two]
  exact Nat.lt_succ_of_le hq
private theorem dvd_qMod_of_dvd_lcm {k : ℕ} {d e : Fin k → ℕ} {p : ℕ} {i : Fin k}
    (h : p ∣ Nat.lcm (d i) (e i)) : p ∣ qMod k d e := by
  unfold qMod
  exact (h.trans (Finset.dvd_prod_of_mem (fun j => Nat.lcm (d j) (e j))
    (Finset.mem_univ i))).trans (dvd_mul_left _ _)
private def pairAssignSet (k q : ℕ) :
    Finset ((p : ℕ) → p ∈ q.primeFactors → Fin k × Fin 3) :=
  q.primeFactors.pi (fun _ => (Finset.univ : Finset (Fin k × Fin 3)))
private theorem pairAssignSet_card (k q : ℕ) :
    (pairAssignSet k q).card = (3 * k) ^ q.primeFactors.card := by
  rw [pairAssignSet, Finset.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
private def sideProd {k : ℕ} (q : ℕ)
    (θ : (p : ℕ) → p ∈ q.primeFactors → Fin k × Fin 3) (i : Fin k)
    (excl : Fin 3) : ℕ :=
  ∏ p ∈ q.primeFactors.attach.filter
      (fun p => (θ p.1 p.2).1 = i ∧ (θ p.1 p.2).2 ≠ excl), (p : ℕ)
private theorem sideProd_dvd {k q : ℕ} (hq : Squarefree q)
    (θ : (p : ℕ) → p ∈ q.primeFactors → Fin k × Fin 3) (i : Fin k) (excl : Fin 3) :
    sideProd q θ i excl ∣ q := by
  have h1 : sideProd q θ i excl ∣ ∏ p ∈ q.primeFactors.attach, (p : ℕ) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [Finset.prod_attach q.primeFactors (fun p => p),
    Nat.prod_primeFactors_of_squarefree hq] at h1
private theorem prime_dvd_sideProd_iff {k q : ℕ}
    (θ : (p : ℕ) → p ∈ q.primeFactors → Fin k × Fin 3) {p : ℕ} (hp : p.Prime)
    (i : Fin k) (excl : Fin 3) :
    p ∣ sideProd q θ i excl ↔
      ∃ h : p ∈ q.primeFactors, (θ p h).1 = i ∧ (θ p h).2 ≠ excl := by
  constructor
  · intro hdvd
    rw [sideProd] at hdvd
    obtain ⟨qp, hqp, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter] at hqp
    have hqprime : (qp : ℕ).Prime := Nat.prime_of_mem_primeFactors qp.2
    have hpe : p = (qp : ℕ) := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    subst hpe
    exact ⟨qp.2, hqp.2⟩
  · rintro ⟨h, hθ⟩
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, h⟩, hθ⟩)
open Classical in
private noncomputable def pairTheta {k : ℕ} (m : Fin k) (d e : Fin k → ℕ)
    (p : ℕ) : Fin k × Fin 3 :=
  if h : ∃ j, p ∣ d j ∨ p ∣ e j then
    (h.choose, if p ∣ d h.choose then (if p ∣ e h.choose then 2 else 0) else 1)
  else (m, 0)
private theorem pairTheta_coord {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) (m : Fin k) {p : ℕ} (hp : p.Prime)
    {i : Fin k} (hi : p ∣ d i ∨ p ∣ e i) :
    (pairTheta m d e p).1 = i := by
  have hex : ∃ j, p ∣ d j ∨ p ∣ e j := ⟨i, hi⟩
  unfold pairTheta
  rw [dif_pos hex]
  exact pair_coord_unique hd he hcompat hp hex.choose_spec hi
private theorem pairTheta_snd {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) (m : Fin k) {p : ℕ} (hp : p.Prime)
    {i : Fin k} (hi : p ∣ d i ∨ p ∣ e i) :
    (pairTheta m d e p).2 = if p ∣ d i then (if p ∣ e i then 2 else 0) else 1 := by
  have hex : ∃ j, p ∣ d j ∨ p ∣ e j := ⟨i, hi⟩
  have hci : hex.choose = i := pair_coord_unique hd he hcompat hp hex.choose_spec hi
  unfold pairTheta
  rw [dif_pos hex]
  dsimp only
  rw [hci]
private theorem pairTheta_dvd_d {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) (m : Fin k) {p : ℕ} (hp : p.Prime)
    {i : Fin k} (hi : p ∣ d i ∨ p ∣ e i) :
    (pairTheta m d e p).2 ≠ 1 ↔ p ∣ d i := by
  rw [pairTheta_snd hd he hcompat m hp hi]
  by_cases hpd : p ∣ d i
  · rw [if_pos hpd]
    exact ⟨fun _ => hpd, fun _ => by split_ifs <;> decide⟩
  · rw [if_neg hpd]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hpd⟩
private theorem pairTheta_dvd_e {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) (m : Fin k) {p : ℕ} (hp : p.Prime)
    {i : Fin k} (hi : p ∣ d i ∨ p ∣ e i) :
    (pairTheta m d e p).2 ≠ 0 ↔ p ∣ e i := by
  rw [pairTheta_snd hd he hcompat m hp hi]
  by_cases hpe : p ∣ e i
  · refine ⟨fun _ => hpe, fun _ => ?_⟩
    rw [if_pos hpe]; split_ifs <;> decide
  · have hpd : p ∣ d i := hi.resolve_right hpe
    rw [if_pos hpd, if_neg hpe]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hpe⟩
private theorem prime_of_qMod_coord {k R : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) (m : Fin k) {p : ℕ} (hp : p.Prime)
    (hpq : p ∈ (qMod k d e).primeFactors) {i : Fin k} (him : i ≠ m)
    (hcoord : (pairTheta m d e p).1 = i) : p ∣ d i ∨ p ∣ e i := by
  have hpdvd : p ∣ qMod k d e := Nat.dvd_of_mem_primeFactors hpq
  unfold qMod at hpdvd
  rcases (Nat.Prime.dvd_mul hp).mp hpdvd with hpW | hpprod
  · exfalso
    have hnex : ¬ ∃ j, p ∣ d j ∨ p ∣ e j := by
      rintro ⟨j, hjd | hje⟩
      · have h1 : p ∣ 1 :=
          ((mem_kSieveIndex_iff d).mp hd).2.2.1 j ▸ Nat.dvd_gcd hjd hpW
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
      · have h1 : p ∣ 1 :=
          ((mem_kSieveIndex_iff e).mp he).2.2.1 j ▸ Nat.dvd_gcd hje hpW
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hcm : (pairTheta m d e p).1 = m := by unfold pairTheta; rw [dif_neg hnex]
    exact him (hcoord.symm.trans hcm)
  · obtain ⟨j, -, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpprod
    have hj : p ∣ d j ∨ p ∣ e j :=
      (Nat.Prime.dvd_mul hp).mp (hpj.trans (lcm_dvd_mul _ _))
    have hcj : (pairTheta m d e p).1 = j := pairTheta_coord hd he hcompat m hp hj
    have hji : j = i := hcj.symm.trans hcoord
    rw [← hji]; exact hj
private theorem pair_recover_side {k R : ℕ} (m : Fin k) {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {i : Fin k} (him : i ≠ m)
    (f : Fin k → ℕ) (excl : Fin 3) (hfsq : Squarefree (f i))
    (hfdvd : ∀ p, p.Prime → p ∣ f i → p ∣ d i ∨ p ∣ e i)
    (hside : ∀ p, p.Prime → (p ∣ d i ∨ p ∣ e i) →
        ((pairTheta m d e p).2 ≠ excl ↔ p ∣ f i)) :
    sideProd (qMod k d e) (fun p _ => pairTheta m d e p) i excl = f i := by
  set θ : (p : ℕ) → p ∈ (qMod k d e).primeFactors → Fin k × Fin 3 :=
    fun p _ => pairTheta m d e p with hθ
  have hqsq : Squarefree (qMod k d e) := qMod_squarefree hd he hcompat
  have hqne : qMod k d e ≠ 0 := hqsq.ne_zero
  have hXsq : Squarefree (sideProd (qMod k d e) θ i excl) :=
    hqsq.squarefree_of_dvd (sideProd_dvd hqsq θ i excl)
  have d1 : f i ∣ sideProd (qMod k d e) θ i excl := by
    rw [squarefree_dvd_iff_primes hfsq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpfi : p ∣ f i := Nat.dvd_of_mem_primeFactors hp
    have hor : p ∣ d i ∨ p ∣ e i := hfdvd p hpp hpfi
    have hcoord : (pairTheta m d e p).1 = i := pairTheta_coord hd he hcompat m hpp hor
    have hsd : (pairTheta m d e p).2 ≠ excl := (hside p hpp hor).mpr hpfi
    have hplcm : p ∣ Nat.lcm (d i) (e i) :=
      hor.elim (fun h => h.trans (Nat.dvd_lcm_left _ _))
        (fun h => h.trans (Nat.dvd_lcm_right _ _))
    have hpq : p ∈ (qMod k d e).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, dvd_qMod_of_dvd_lcm hplcm, hqne⟩
    exact (prime_dvd_sideProd_iff θ hpp i excl).mpr ⟨hpq, hcoord, hsd⟩
  have d2 : sideProd (qMod k d e) θ i excl ∣ f i := by
    rw [squarefree_dvd_iff_primes hXsq]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpX : p ∣ sideProd (qMod k d e) θ i excl := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨hpq, hcoord, hsd⟩ := (prime_dvd_sideProd_iff θ hpp i excl).mp hpX
    have hor : p ∣ d i ∨ p ∣ e i :=
      prime_of_qMod_coord hd he hcompat m hpp hpq him hcoord
    exact (hside p hpp hor).mp hsd
  exact Nat.dvd_antisymm d2 d1
private theorem pair_recover_d {k R : ℕ} (m : Fin k) {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {i : Fin k} (him : i ≠ m) :
    sideProd (qMod k d e) (fun p _ => pairTheta m d e p) i 1 = d i :=
  pair_recover_side m hd he hcompat him d 1 (((mem_kSieveIndex_iff d).mp hd).1 i)
    (fun _ _ h => Or.inl h)
    (fun _p hp hor => pairTheta_dvd_d hd he hcompat m hp hor)
private theorem pair_recover_e {k R : ℕ} (m : Fin k) {d e : Fin k → ℕ}
    (hd : d ∈ kSieveIndex k R (W k)) (he : e ∈ kSieveIndex k R (W k))
    (hcompat : ¬ IsCollisionPair d e) {i : Fin k} (him : i ≠ m) :
    sideProd (qMod k d e) (fun p _ => pairTheta m d e p) i 0 = e i :=
  pair_recover_side m hd he hcompat him e 0 (((mem_kSieveIndex_iff e).mp he).1 i)
    (fun _ _ h => Or.inr h)
    (fun _p hp hor => pairTheta_dvd_e hd he hcompat m hp hor)
private theorem sideProd_congr {k q : ℕ}
    {θ θ' : (p : ℕ) → p ∈ q.primeFactors → Fin k × Fin 3}
    (h : ∀ r (hr : r ∈ q.primeFactors), θ r hr = θ' r hr) (i : Fin k) (excl : Fin 3) :
    sideProd q θ i excl = sideProd q θ' i excl := by
  unfold sideProd
  refine Finset.prod_congr (Finset.filter_congr (fun r _ => ?_)) (fun _ _ => rfl)
  rw [h r.1 r.2]
private theorem fiber_card_le {k R : ℕ} (m : Fin k) (q : ℕ)
    (S : Finset ((Fin k → ℕ) × (Fin k → ℕ)))
    (hS : ∀ p ∈ S,
        p.1 ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1)
      ∧ p.2 ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1)
      ∧ ¬ IsCollisionPair p.1 p.2 ∧ qMod k p.1 p.2 = q) :
    S.card ≤ (3 * k) ^ q.primeFactors.card := by
  classical
  have hmap : ∀ p ∈ S,
      (fun (r : ℕ) (_ : r ∈ q.primeFactors) => pairTheta m p.1 p.2 r) ∈ pairAssignSet k q :=
    fun p _ => Finset.mem_pi.mpr (fun r _ => Finset.mem_univ _)
  have hinj : Set.InjOn
      (fun p : (Fin k → ℕ) × (Fin k → ℕ) =>
        (fun (r : ℕ) (_ : r ∈ q.primeFactors) => pairTheta m p.1 p.2 r)) ↑S := by
    intro a ha b hb hab
    obtain ⟨haf1, haf2, hacompat, haq⟩ := hS a (Finset.mem_coe.mp ha)
    obtain ⟨hbf1, hbf2, hbcompat, hbq⟩ := hS b (Finset.mem_coe.mp hb)
    rw [Finset.mem_filter] at haf1 haf2 hbf1 hbf2
    have hthetaeq : ∀ r (hr : r ∈ q.primeFactors),
        pairTheta m a.1 a.2 r = pairTheta m b.1 b.2 r :=
      fun r hr => congrFun (congrFun hab r) hr
    have key1 : a.1 = b.1 := by
      funext i
      by_cases him : i = m
      · rw [him, haf1.2, hbf1.2]
      · have ra : a.1 i = sideProd q (fun p _ => pairTheta m a.1 a.2 p) i 1 := by
          rw [← haq]; exact (pair_recover_d m haf1.1 haf2.1 hacompat him).symm
        have rb : b.1 i = sideProd q (fun p _ => pairTheta m b.1 b.2 p) i 1 := by
          rw [← hbq]; exact (pair_recover_d m hbf1.1 hbf2.1 hbcompat him).symm
        rw [ra, rb]
        exact sideProd_congr hthetaeq i 1
    have key2 : a.2 = b.2 := by
      funext i
      by_cases him : i = m
      · rw [him, haf2.2, hbf2.2]
      · have ra : a.2 i = sideProd q (fun p _ => pairTheta m a.1 a.2 p) i 0 := by
          rw [← haq]; exact (pair_recover_e m haf1.1 haf2.1 hacompat him).symm
        have rb : b.2 i = sideProd q (fun p _ => pairTheta m b.1 b.2 p) i 0 := by
          rw [← hbq]; exact (pair_recover_e m hbf1.1 hbf2.1 hbcompat him).symm
        rw [ra, rb]
        exact sideProd_congr hthetaeq i 0
    exact Prod.ext key1 key2
  calc S.card ≤ (pairAssignSet k q).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = (3 * k) ^ q.primeFactors.card := pairAssignSet_card k q
theorem compat_pair_fiber_le (k R : ℕ) (m : Fin k) (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
      ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
        (if IsCollisionPair d e then 0 else F (qMod k d e))
      ≤ ∑ q ∈ (Finset.range (W k * R ^ 2 + 1)).filter Squarefree,
          (3 * k : ℝ) ^ q.primeFactors.card * F q := by
  classical
  set Dm := (kSieveIndex k R (W k)).filter (fun d => d m = 1) with hDm
  set SF := (Finset.range (W k * R ^ 2 + 1)).filter Squarefree with hSF
  set compatSet := (Dm ×ˢ Dm).filter (fun p => ¬ IsCollisionPair p.1 p.2) with hCS
  have hstep1 : (∑ d ∈ Dm, ∑ e ∈ Dm, (if IsCollisionPair d e then 0 else F (qMod k d e)))
      = ∑ p ∈ compatSet, F (qMod k p.1 p.2) := by
    rw [← Finset.sum_product']
    conv_rhs => rw [hCS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : IsCollisionPair p.1 p.2
    · rw [if_pos h, if_neg (not_not_intro h)]
    · rw [if_neg h, if_pos h]
  rw [hstep1]
  have hmaps : ∀ p ∈ compatSet, qMod k p.1 p.2 ∈ SF := by
    intro p hp
    rw [hCS] at hp
    obtain ⟨hprod, hpcol⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    rw [hDm, Finset.mem_filter] at hp1 hp2
    rw [hSF, Finset.mem_filter]
    exact ⟨qMod_mem_range hp1.1 hp2.1, qMod_squarefree hp1.1 hp2.1 hpcol⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => F (qMod k p.1 p.2))]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hqsf : Squarefree q := (Finset.mem_filter.mp hq).2
  set fiberq := compatSet.filter (fun p => qMod k p.1 p.2 = q) with hfib
  have hcongr : ∀ p ∈ fiberq, F (qMod k p.1 p.2) = F q :=
    fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : fiberq.card ≤ (3 * k) ^ q.primeFactors.card := by
    apply fiber_card_le (R := R) m q fiberq
    intro p hp
    rw [hfib] at hp
    obtain ⟨hpc, hpq⟩ := Finset.mem_filter.mp hp
    rw [hCS] at hpc
    obtain ⟨hprod, hpcol⟩ := Finset.mem_filter.mp hpc
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    rw [hDm] at hp1 hp2
    exact ⟨hp1, hp2, hpcol, hpq⟩
  apply mul_le_mul_of_nonneg_right _ (hF q)
  calc (fiberq.card : ℝ) ≤ (((3 * k) ^ q.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (3 * k : ℝ) ^ q.primeFactors.card := by push_cast; ring
end Salt.Maynard
end

-- Salt.Maynard.S2CompatEHFinal
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem abs_S2m_sub_compatMain_le_disc_R_uniform (k K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    ∃ Clam : ℝ, 0 ≤ Clam ∧ ∀ (R ν₀ : ℕ) (T : ℝ), 2 ≤ R →
      (∀ h ∈ H k, Nat.Coprime (ν₀ + h) (W k)) →
      ∀ (m : Fin k) (N : ℕ), R ≤ N →
        |S2m k K₀ N R ν₀ m (yTensor k R T)
            - deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)
                * s2CompatFormM k R (W k) m (yTensor k R T)|
          ≤ Clam ^ 2 * (1 + Real.log R) ^ (2 * k + 2)
              * ∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
                  ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
                    (if IsCollisionPair d e then 0
                     else maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
                          + maxDiscrepancy (N + hSeq k m) (qMod k d e)) := by
  classical
  obtain ⟨Clam, hClam1, hClam⟩ := lam_abs_le_sharp_uniform k (W k)
  refine ⟨Clam, le_trans zero_le_one hClam1, fun R ν₀ T hR hν₀ m N hRN => ?_⟩
  have hlogR : (0 : ℝ) ≤ Real.log R :=
    Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ R))
  set B := Clam * (1 + Real.log R) ^ (k + 1) with hBdef
  have hBnn : 0 ≤ B := by rw [hBdef]; positivity
  have hcoef : Clam ^ 2 * (1 + Real.log R) ^ (2 * k + 2) = B ^ 2 := by
    have he : (2 * k + 2) = (k + 1) * 2 := by omega
    rw [hBdef, mul_pow, ← pow_mul, he]
  rw [hcoef]
  refine le_trans (abs_S2m_sub_compatMain_le k K₀ N R ν₀ m T hRN) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  by_cases hcol : IsCollisionPair d e
  · rw [if_pos hcol, if_pos hcol, mul_zero]
  · rw [if_neg hcol, if_neg hcol]
    rw [Finset.mem_filter] at hd he
    obtain ⟨hdmem, hdm⟩ := hd
    obtain ⟨hemem, hem⟩ := he
    obtain ⟨hdsq, -, hdcopW, -⟩ := (mem_kSieveIndex_iff d).mp hdmem
    obtain ⟨hesq, -, hecopW, -⟩ := (mem_kSieveIndex_iff e).mp hemem
    have hlcmpos : ∀ i, 0 < Nat.lcm (d i) (e i) := fun i =>
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hdsq i).ne_zero (hesq i).ne_zero)
    have hcopW : ∀ i, Nat.Coprime (W k) (Nat.lcm (d i) (e i)) := fun i =>
      ((hdcopW i).symm.mul_right (hecopW i).symm).coprime_dvd_right
        (Nat.lcm_dvd_mul (d i) (e i))
    have hcoplcm : ∀ i j, i ≠ j →
        Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) :=
      fun i j hij => compat_lcm_coprime k R hdmem hemem hcol hij
    have happrox := s2PrimeCount_approx' k K₀ N ν₀ m d e hdm hem hlcmpos hcopW hcoplcm hν₀ hK₀
    simp only [phiLcmProd] at happrox
    set M := maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
      + maxDiscrepancy (N + hSeq k m) (qMod k d e) with hMdef
    calc |lam k R (W k) (yTensor k R T) d| * |lam k R (W k) (yTensor k R T) e|
            * |(s2PrimeCount k K₀ N ν₀ m d e : ℝ)
                - deltaPi k K₀ N m / ((Nat.totient (W k) : ℝ)
                    * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))|
          ≤ B * B * M := by
            refine mul_le_mul ?_ happrox (abs_nonneg _) (mul_nonneg hBnn hBnn)
            exact mul_le_mul
              (hClam R hR (yTensor k R T) (yTensor_abs_le_one k R T hR) d hdmem)
              (hClam R hR (yTensor k R T) (yTensor_abs_le_one k R T hR) e hemem)
              (abs_nonneg _) hBnn
      _ = B ^ 2 * M := by ring
end Salt.Maynard
end

-- Salt.Maynard.Final
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
theorem A1_ge_one (k R : ℕ) (T : ℝ) (hR0 : 2 ≤ R0 k R T) :
    1 ≤ A1 k R (W k) T := by
  have h1mem : (1 : ℕ) ∈ sqfCop (R0 k R T) (W k) := by
    rw [sqfCop, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, squarefree_one, Nat.coprime_one_left _⟩
  have huval : uVal k R 1 = 0 := by
    simp [uVal]
  have hterm : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) = 1 := by
    simp [fWt, huval]
  have hle : (fWt k R 1) ^ 2 / (Nat.totient 1 : ℝ) ≤ A1 k R (W k) T := by
    unfold A1
    refine Finset.single_le_sum (f := fun r => (fWt k R r) ^ 2 / (Nat.totient r : ℝ))
      (fun r _ => by positivity) h1mem
  rwa [hterm] at hle
theorem win_core (k₀ N' R ν₀ : ℕ) (T c C₀ Cs : ℝ)
    (hk1 : 1 ≤ k₀) (hNpos : 0 < N') (hlogNpos : 0 < Real.log N')
    (hcpos : 0 < c)
    (hδ0 : 0 ≤ c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ))
    (hA1ge1 : 1 ≤ A1 k₀ R (W k₀) T)
    (hDpi : ∀ m : Fin k₀,
      c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ) ≤ deltaPi k₀ 64 N' m)
    (hcompat : ∀ m : Fin k₀,
      (1 / 16 : ℝ) * (B1 k₀ R (W k₀) T) ^ 2 * (A1 k₀ R (W k₀) T) ^ (k₀ - 1)
        ≤ s2CompatFormM k₀ R (W k₀) m (yTensor k₀ R T))
    (hEHres : ∀ m : Fin k₀,
      deltaPi k₀ 64 N' m / (Nat.totient (W k₀) : ℝ)
          * s2CompatFormM k₀ R (W k₀) m (yTensor k₀ R T)
        - C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4)
          ≤ S2m k₀ 64 N' R ν₀ m (yTensor k₀ R T))
    (hS1 : S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
      ≤ 126 * (N' : ℝ) / (W k₀ : ℝ) * (A1 k₀ R (W k₀) T) ^ k₀
        + Cs * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2))
    (hratio : (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R * Real.log k₀ / 2916
      ≤ (k₀ : ℝ) * (B1 k₀ R (W k₀) T) ^ 2 / (A1 k₀ R (W k₀) T))
    (hδlb : c * (N' : ℝ) / (2 * Real.log N')
      ≤ c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ))
    (hlogR : Real.log N' / 6 ≤ Real.log R)
    (hdom : (282175488 : ℝ) ≤ c * Real.log k₀)
    (herr1 : Cs * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2)
      ≤ 126 * (N' : ℝ) / (W k₀ : ℝ))
    (herr2 : (k₀ : ℝ)
        * (C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4))
      ≤ 126 * (N' : ℝ) / (W k₀ : ℝ)) :
    S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
      < ∑ m : Fin k₀, S2m k₀ 64 N' R ν₀ m (yTensor k₀ R T) := by
  have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
  have hWr : (0 : ℝ) < (W k₀ : ℝ) := by exact_mod_cast hWpos
  have hφWpos : (0 : ℝ) < (Nat.totient (W k₀) : ℝ) := by
    have : 0 < Nat.totient (W k₀) := Nat.totient_pos.mpr hWpos
    exact_mod_cast this
  have hapos : (0 : ℝ) < A1 k₀ R (W k₀) T := lt_of_lt_of_le one_pos hA1ge1
  set a := A1 k₀ R (W k₀) T with ha
  set b := B1 k₀ R (W k₀) T with hb
  set φW := (Nat.totient (W k₀) : ℝ) with hφWe
  set Wr := (W k₀ : ℝ) with hWre
  set δ := c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ) with hδe
  set P := a ^ k₀ with hP
  set Q := a ^ (k₀ - 1) with hQ
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ hA1ge1
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le one_pos hP1
  have hQ0 : (0 : ℝ) ≤ Q := pow_nonneg hapos.le _
  have hpq : a * Q = P := by
    rw [hP, hQ, ← pow_succ']; congr 1; omega
  have hr2 : (φW / Wr) * Real.log R * Real.log k₀ / 2916 * a ≤ (k₀ : ℝ) * b ^ 2 :=
    (le_div_iff₀ hapos).mp hratio
  have hδR : c * (N' : ℝ) / 12 ≤ δ * Real.log R := by
    have h1 : c * (N' : ℝ) / (2 * Real.log N') * (Real.log N' / 6) ≤ δ * Real.log R := by
      refine mul_le_mul hδlb hlogR (by positivity) (le_trans (by positivity) hδlb)
    have h2 : c * (N' : ℝ) / (2 * Real.log N') * (Real.log N' / 6) = c * (N' : ℝ) / 12 := by
      field_simp; ring
    linarith [h1, h2.symm.le, h2.le]
  have hkey : (23514624 : ℝ) * (N' : ℝ) ≤ δ * Real.log R * Real.log k₀ := by
    have hLk0 : 0 ≤ Real.log k₀ := by
      have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk1
      exact Real.log_nonneg this
    have hstep : c * (N' : ℝ) / 12 * Real.log k₀ ≤ δ * Real.log R * Real.log k₀ :=
      mul_le_mul_of_nonneg_right hδR hLk0
    have hdom' : (282175488 : ℝ) * ((N' : ℝ) / 12) ≤ c * Real.log k₀ * ((N' : ℝ) / 12) :=
      mul_le_mul_of_nonneg_right hdom (by positivity)
    have heq : c * (N' : ℝ) / 12 * Real.log k₀ = c * Real.log k₀ * ((N' : ℝ) / 12) := by ring
    have heq2 : (282175488 : ℝ) * ((N' : ℝ) / 12) = 23514624 * (N' : ℝ) := by ring
    linarith [hstep, hdom', heq.le, heq.ge, heq2.le, heq2.ge]
  have hFnn : 0 ≤ δ * Q / (16 * φW) := by
    apply div_nonneg (mul_nonneg hδ0 hQ0); positivity
  have hmul := mul_le_mul_of_nonneg_left hr2 hFnn
  have hEqMain : δ * Q / (16 * φW) * ((k₀ : ℝ) * b ^ 2)
      = (k₀ : ℝ) * (δ / φW * ((1 / 16 : ℝ) * b ^ 2 * Q)) := by
    field_simp
  have hEqR : δ * Q / (16 * φW) * ((φW / Wr) * Real.log R * Real.log k₀ / 2916 * a)
      = δ * Real.log R * Real.log k₀ * P / (46656 * Wr) := by
    rw [← hpq]; field_simp; ring
  rw [hEqMain, hEqR] at hmul
  have hPWr : 0 ≤ P / Wr := by positivity
  have hchain : (504 : ℝ) * (N' : ℝ) * P / Wr
      ≤ (k₀ : ℝ) * (δ / φW * ((1 / 16 : ℝ) * b ^ 2 * Q)) := by
    refine le_trans ?_ hmul
    rw [div_le_div_iff₀ hWr (by positivity : (0:ℝ) < 46656 * Wr)]
    have hh := mul_le_mul_of_nonneg_right hkey (mul_nonneg hPpos.le hWr.le)
    calc (504 : ℝ) * (N' : ℝ) * P * (46656 * Wr)
        = 23514624 * (N' : ℝ) * (P * Wr) := by ring
      _ ≤ (δ * Real.log R * Real.log k₀) * (P * Wr) := hh
      _ = δ * Real.log R * Real.log k₀ * P * Wr := by ring
  have hS1dom_pos : 0 < 126 * (N' : ℝ) / Wr * P := by
    have : (0 : ℝ) < 126 * (N' : ℝ) / Wr := by positivity
    positivity
  have h126le : 126 * (N' : ℝ) / Wr ≤ 126 * (N' : ℝ) / Wr * P := by
    nlinarith [hP1, div_nonneg (by positivity : (0:ℝ) ≤ 126 * (N':ℝ)) hWr.le]
  have hnum : S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
      < (k₀ : ℝ) * (δ / φW * ((1 / 16 : ℝ) * b ^ 2 * Q)) - (k₀ : ℝ)
          * (C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4)) := by
    have hmul_err : (k₀ : ℝ)
        * (C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4))
        ≤ 126 * (N' : ℝ) / Wr := herr2
    have h4 : (504 : ℝ) * (N' : ℝ) * P / Wr = 4 * (126 * (N' : ℝ) / Wr * P) := by ring
    have hmain4 : 4 * (126 * (N' : ℝ) / Wr * P)
        ≤ (k₀ : ℝ) * (δ / φW * ((1 / 16 : ℝ) * b ^ 2 * Q)) := by rw [← h4]; exact hchain
    have hS1' : S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
        ≤ 126 * (N' : ℝ) / Wr * P + 126 * (N' : ℝ) / Wr := by
      have : 126 * (N' : ℝ) / (W k₀ : ℝ) * a ^ k₀ = 126 * (N' : ℝ) / Wr * P := by
        rw [hWre, hP, ha]
      linarith [hS1, herr1, this.le, this.ge]
    linarith [hS1', hmain4, hmul_err, h126le, hS1dom_pos]
  exact S1_lt_sum_S2m k₀ 64 N' R ν₀ (yTensor k₀ R T) δ
    (C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4))
    ((1 / 16 : ℝ) * b ^ 2 * Q)
    hφWpos (by positivity) hδ0 hDpi hcompat hEHres hnum
theorem deltaPi_lower_of (k : ℕ) (c : ℝ) (Nc : ℕ)
    (hkey : ∀ N : ℕ, Nc ≤ N →
      c * (N : ℝ) / Real.log N
        ≤ (Nat.primeCounting (64 * N) : ℝ) - (Nat.primeCounting N : ℝ))
    (m : Fin k) (N : ℕ) (hN : Nc ≤ N) :
    c * (N : ℝ) / Real.log N - (hSeq k m : ℝ) ≤ deltaPi k 64 N m := by
  have hkeyN := hkey N hN
  rw [deltaPi, primesCount_one_zero_eq, primesCount_one_zero_eq]
  have hlo : (Nat.primeCounting (64 * N) : ℝ)
      ≤ (Nat.primeCounting (64 * N + hSeq k m) : ℝ) := by
    exact_mod_cast primeCounting_mono (Nat.le_add_right _ _)
  have hhi : (Nat.primeCounting (N + hSeq k m) : ℝ)
      ≤ (Nat.primeCounting N : ℝ) + (hSeq k m : ℝ) := by
    exact_mod_cast primeCounting_shift_le N (hSeq k m)
  linarith [hkeyN, hlo, hhi]
end Salt.Maynard
end

-- Salt.Maynard.FrontierDischarge
section
open Finset
namespace Salt.Maynard
variable [TupleChoice]
open Filter Asymptotics in
omit [TupleChoice] in
theorem eventually_poly_beats_polylog (n : ℕ) (a K : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, K * (1 + Real.log x) ^ n ≤ x ^ a := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [pow_zero, mul_one]
    filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop K] with x hx using hx
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set r := a / (2 * n) with hr
    have hrpos : 0 < r := by rw [hr]; positivity
    have hlog := isLittleO_log_rpow_atTop hrpos
    have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ r := by
      filter_upwards [hlog.eventuallyLE, (eventually_gt_atTop (0 : ℝ))] with x hx hx0
      calc Real.log x ≤ |Real.log x| := le_abs_self _
        _ ≤ |x ^ r| := hx
        _ = x ^ r := abs_of_nonneg (Real.rpow_nonneg hx0.le r)
    have hev2 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x ^ r :=
      (tendsto_rpow_atTop hrpos).eventually_ge_atTop 1
    have hev3 : ∀ᶠ x : ℝ in atTop, K * 2 ^ n ≤ x ^ (a / 2) :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < a / 2)).eventually_ge_atTop (K * 2 ^ n)
    filter_upwards [hev1, hev2, hev3, (eventually_ge_atTop (1 : ℝ))]
      with x hlx h1x h3x hx1
    have hx0 : (0 : ℝ) < x := by linarith
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hbase_nn : 0 ≤ 1 + Real.log x := by linarith
    have hstep : 1 + Real.log x ≤ 2 * x ^ r := by linarith [hlx, h1x]
    have hpow : (x ^ r) ^ n = x ^ (a / 2) := by
      rw [← Real.rpow_natCast (x ^ r) n, ← Real.rpow_mul hx0.le]
      congr 1
      rw [hr]; field_simp
    have hxa2nn : (0 : ℝ) ≤ x ^ (a / 2) := Real.rpow_nonneg hx0.le _
    have hxann : (0 : ℝ) ≤ x ^ a := Real.rpow_nonneg hx0.le _
    by_cases hK : 0 ≤ K
    · calc K * (1 + Real.log x) ^ n
          ≤ K * (2 * x ^ r) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hstep n) hK
        _ = K * 2 ^ n * x ^ (a / 2) := by rw [mul_pow, hpow]; ring
        _ ≤ x ^ (a / 2) * x ^ (a / 2) := mul_le_mul_of_nonneg_right h3x hxa2nn
        _ = x ^ a := by rw [← Real.rpow_add hx0]; congr 1; ring
    · have hle0 : K * (1 + Real.log x) ^ n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hK)) (pow_nonneg hbase_nn n)
      linarith [hxann]
end Salt.Maynard
end

-- Salt.Maynard.FrontierFinal
section
open Finset Filter
namespace Salt.Maynard
variable [TupleChoice]
omit [TupleChoice] in
lemma le_exp_eighth {L : ℝ} (hL : 256 ≤ L) : L ≤ Real.exp (L / 8) := by
  have h16 : L / 16 ≤ Real.exp (L / 16) := by
    have := Real.add_one_le_exp (L / 16); linarith
  have hnn : (0 : ℝ) ≤ L / 16 := by linarith
  have hsq : (L / 16) ^ 2 ≤ (Real.exp (L / 16)) ^ 2 := pow_le_pow_left₀ hnn h16 2
  have hexp2 : (Real.exp (L / 16)) ^ 2 = Real.exp (L / 8) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hLsq : L ≤ (L / 16) ^ 2 := by nlinarith only [hL]
  calc L ≤ (L / 16) ^ 2 := hLsq
    _ ≤ (Real.exp (L / 16)) ^ 2 := hsq
    _ = Real.exp (L / 8) := hexp2
omit [TupleChoice] in
lemma logk_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 256 ≤ Real.log k) :
    Real.log k ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hre : (k : ℝ) ^ ((1 : ℝ) / 8) = Real.exp (Real.log k / 8) := by
    rw [Real.rpow_def_of_pos hkpos]; ring_nf
  rw [hre]; exact le_exp_eighth hlogk
omit [TupleChoice] in
lemma k19_ge_four {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 9 ≤ Real.log k * (1 / 9) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 9) ≤ Real.exp (Real.log k * (1 / 9)) := Real.exp_le_exp.mpr h1
  have h3 : (4 : ℝ) ≤ Real.exp ((300 : ℝ) / 9) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 9); linarith
  linarith
omit [TupleChoice] in
lemma k172_ge_two {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hkpos]
  have h1 : (300 : ℝ) / 72 ≤ Real.log k * (1 / 72) := by linarith
  have h2 : Real.exp ((300 : ℝ) / 72) ≤ Real.exp (Real.log k * (1 / 72)) := Real.exp_le_exp.mpr h1
  have h3 : (2 : ℝ) ≤ Real.exp ((300 : ℝ) / 72) := by
    have := Real.add_one_le_exp ((300 : ℝ) / 72); linarith
  linarith
omit [TupleChoice] in
lemma k18_eq_k19_k172 {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ ((1 : ℝ) / 8) = (k : ℝ) ^ ((1 : ℝ) / 9) * (k : ℝ) ^ ((1 : ℝ) / 72) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_add hkpos]; norm_num
omit [TupleChoice] in
lemma k19_add_one_le_k18 {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    (k : ℝ) ^ ((1 : ℝ) / 9) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have h9 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := k19_ge_four hk hlogk
  have h72 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 72) := k172_ge_two hk hlogk
  have hsplit := k18_eq_k19_k172 hk
  have h9nn : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) := by positivity
  nlinarith only [h9, h72, hsplit]
omit [TupleChoice] in
lemma T_ge_one {k : ℕ} (hk : 0 < k) (hlogk : 300 ≤ Real.log k) :
    1 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) / Real.log k := by
  have hlogkpos : (0 : ℝ) < Real.log k := by linarith
  rw [le_div_iff₀ hlogkpos, one_mul]
  exact logk_le_k18 hk (by linarith)
omit [TupleChoice] in
lemma logR_lower (N' : ℕ) (hN' : (2 : ℝ) ^ 30 ≤ (N' : ℝ)) :
    Real.log N' / 6 ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hN']
  have hxpos : (0 : ℝ) < x := by linarith
  set R := ⌊x ^ ((1 : ℝ) / 5)⌋₊ with hR
  have h30 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 30) := by
    have h2 : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) ≤ x ^ ((1 : ℝ) / 30) :=
      Real.rpow_le_rpow (by positivity) hN' (by norm_num)
    have he : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) = 2 := by
      rw [← Real.rpow_natCast 2 30, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  have hsplit : x ^ ((1 : ℝ) / 5) = x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 30) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hx6pos : (0 : ℝ) < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hxpos _
  have hx6ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx1 (by norm_num)
  have hbig : 2 * x ^ ((1 : ℝ) / 6) ≤ x ^ ((1 : ℝ) / 5) := by
    rw [hsplit]; nlinarith only [h30, hx6pos]
  have hfloor : x ^ ((1 : ℝ) / 5) - 1 ≤ (R : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 5)); rw [← hR] at this; linarith
  have hRge : x ^ ((1 : ℝ) / 6) ≤ (R : ℝ) := by linarith only [hfloor, hbig, hx6ge1]
  have hlog := Real.log_le_log hx6pos hRge
  rw [Real.log_rpow hxpos] at hlog
  linarith [hlog]
omit [TupleChoice] in
lemma logR_upper (N' : ℕ) (hN' : 1 ≤ N') :
    Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ Real.log N' / 5 := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hN'
  have hxpos : (0 : ℝ) < x := by linarith
  have hx5pos : (0 : ℝ) < x ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hxpos _
  have hx5ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Real.one_le_rpow hx1 (by norm_num)
  have hRle : (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le hx5pos.le
  have hRpos : (0 : ℝ) < (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
    have : 1 ≤ ⌊x ^ ((1 : ℝ) / 5)⌋₊ := Nat.le_floor (by exact_mod_cast hx5ge1)
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hlog := Real.log_le_log hRpos hRle
  rw [Real.log_rpow hxpos] at hlog
  linarith [hlog]
omit [TupleChoice] in
lemma R_ge_two (N' : ℕ) (hN' : (32 : ℝ) ≤ (N' : ℝ)) :
    2 ≤ ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
  set x := (N' : ℝ) with hx
  have hge : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    have h2 : ((32 : ℝ)) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hN' (by norm_num)
    have he : ((32 : ℝ)) ^ ((1 : ℝ) / 5) = 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast 2 5,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [he] at h2
  exact Nat.le_floor (by exact_mod_cast hge)
omit [TupleChoice] in
lemma R_le_N' (N' : ℕ) (hN' : 1 ≤ N') :
    ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ≤ N' := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hN'
  have hle : x ^ ((1 : ℝ) / 5) ≤ x := by
    calc x ^ ((1 : ℝ) / 5) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  calc ⌊x ^ ((1 : ℝ) / 5)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hle
    _ = N' := by rw [hx, Nat.floor_natCast]
omit [TupleChoice] in
lemma eventually_logR_ge (t : ℝ) :
    ∀ᶠ N' : ℕ in atTop, t ≤ Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have htend : Filter.Tendsto (fun N' : ℕ => Real.log (N' : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2 ^ 30 : ℕ)), htend.eventually_ge_atTop (6 * t)]
    with N' h30 hlog
  have hN30 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast h30
  have := logR_lower N' hN30
  linarith [this, hlog]
omit [TupleChoice] in
lemma eventually_rho_logR_ge (k₀ : ℕ) (T t : ℝ) (hρ : 0 < T / (k₀ : ℝ)) :
    ∀ᶠ N' : ℕ in atTop,
      t ≤ T / (k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  filter_upwards [eventually_logR_ge (t / (T / (k₀ : ℝ)))] with N' h
  rw [div_le_iff₀ hρ] at h
  rw [mul_comm]; exact h
lemma eventually_phiW_logR_ge (k₀ : ℕ) (C : ℝ) :
    ∀ᶠ N' : ℕ in atTop,
      C ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
  have hWpos : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
  have hφpos : (0 : ℝ) < (Nat.totient (W k₀) / W k₀ : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hWpos) (by exact_mod_cast hWpos)
  filter_upwards [eventually_logR_ge (C / (Nat.totient (W k₀) / W k₀ : ℝ))] with N' h
  rw [div_le_iff₀ hφpos] at h
  rw [mul_comm]; exact h
omit [TupleChoice] in
lemma bParam_rho_logR (k₀ R : ℕ) (T : ℝ) (hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀) :
    bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) = (k₀ : ℝ) ^ ((1 : ℝ) / 8) := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogR : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  rw [hT]; unfold bParam; field_simp
omit [TupleChoice] in
lemma R0_ge_four (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    4 ≤ R0 k₀ R T := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hexp : (R : ℝ) ^ (T / (k₀ : ℝ)) = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [Real.rpow_def_of_pos hRpos, mul_comm]
  have h8 : (8 : ℝ) ≤ (R : ℝ) ^ (T / (k₀ : ℝ)) := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (T / (k₀ : ℝ) * Real.log R) := Real.exp_le_exp.mpr hρR
  have h4 : 4 ≤ ⌊(R : ℝ) ^ (T / (k₀ : ℝ))⌋₊ := Nat.le_floor (by push_cast; linarith)
  rwa [R0]
omit [TupleChoice] in
lemma logR0m1_lower (k₀ R : ℕ) (T : ℝ) (hR : 2 ≤ R)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R) :
    T / (k₀ : ℝ) * Real.log R - Real.log 2 ≤ Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set Rρ := (R : ℝ) ^ (T / (k₀ : ℝ)) with hRρ
  have hexp : Rρ = Real.exp (T / (k₀ : ℝ) * Real.log R) := by
    rw [hRρ, Real.rpow_def_of_pos hRpos, mul_comm]
  have hRρ8 : (8 : ℝ) ≤ Rρ := by
    rw [hexp]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hρR
  have hlogRρ : Real.log Rρ = T / (k₀ : ℝ) * Real.log R := by rw [hexp, Real.log_exp]
  have hR0eq : R0 k₀ R T = ⌊Rρ⌋₊ := by rw [R0, hRρ]
  have hlt := Nat.lt_floor_add_one Rρ
  rw [← hR0eq] at hlt
  have hR0ge : Rρ - 1 ≤ (R0 k₀ R T : ℝ) := by linarith [hlt]
  have hpos : (0 : ℝ) < Rρ / 2 := by linarith
  have hle : Rρ / 2 ≤ (R0 k₀ R T : ℝ) - 1 := by linarith
  have hmono := Real.log_le_log hpos hle
  rw [Real.log_div (by linarith) (by norm_num), hlogRρ] at hmono
  linarith [hmono]
omit [TupleChoice] in
lemma bParam_log2_le (k₀ R : ℕ) (_hk : 2 ≤ k₀) (hR : 2 ≤ R)
    (hlogR : (k₀ : ℝ) * Real.log k₀ * Real.log 2 ≤ Real.log R) :
    bParam k₀ R * Real.log 2 ≤ 1 := by
  have hlogR0 : (0 : ℝ) < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  unfold bParam
  rw [div_mul_eq_mul_div, div_le_one hlogR0]
  linarith [hlogR]
omit [TupleChoice] in
lemma hbLo_of (k₀ R : ℕ) (T : ℝ) (hk : 3072 ≤ k₀) (hR : 2 ≤ R)
    (hlogk : 300 ≤ Real.log k₀)
    (hT : T = (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀)
    (hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log R)
    (hblog2 : bParam k₀ R * Real.log 2 ≤ 1) :
    (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) := by
  have hbpos := bParam_pos (show 2 ≤ k₀ by omega) hR
  have hlow := logR0m1_lower k₀ R T hR hρR
  have hmul := mul_le_mul_of_nonneg_left hlow hbpos.le
  have hid := bParam_rho_logR k₀ R T (by omega) hR hT
  have hk18 := k19_add_one_le_k18 (show 0 < k₀ by omega) hlogk
  have hexpand : bParam k₀ R * (T / (k₀ : ℝ) * Real.log R - Real.log 2)
      = bParam k₀ R * (T / (k₀ : ℝ) * Real.log R) - bParam k₀ R * Real.log 2 := by ring
  rw [hexpand, hid] at hmul
  linarith [hmul, hk18, hblog2]
omit [TupleChoice] in
lemma bParam_inv (k₀ R : ℕ) :
    (bParam k₀ R)⁻¹ = Real.log R / ((k₀ : ℝ) * Real.log k₀) := by
  unfold bParam; rw [inv_div]
lemma hEA_ratio_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : errA1 k₀ (W k₀) * ((k₀ : ℝ) * Real.log k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errA1 k₀ (W k₀) ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  rw [bParam_inv, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [hthr]
lemma hEB_ratio_of (k₀ R : ℕ) (hk : 2 ≤ k₀) (_hR : 2 ≤ R)
    (hthr : 18 * (k₀ : ℝ) * errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R) :
    errB1 k₀ (W k₀)
      ≤ (Nat.totient (W k₀) / W k₀ : ℝ) * (bParam k₀ R)⁻¹ * Real.log k₀ / 18 := by
  have hlogk : (0 : ℝ) < Real.log k₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < k₀))
  have hlogkne : Real.log k₀ ≠ 0 := ne_of_gt hlogk
  have hk0 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hk0ne : (k₀ : ℝ) ≠ 0 := ne_of_gt hk0
  rw [bParam_inv]
  have heq : (Nat.totient (W k₀) / W k₀ : ℝ) * (Real.log R / ((k₀ : ℝ) * Real.log k₀))
        * Real.log k₀ / 18
      = (Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R / (18 * (k₀ : ℝ)) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith [hthr]
omit [TupleChoice] in
lemma R_sq_le (N' : ℕ) (hN' : 1 ≤ N') :
    (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2 ≤ (N' : ℝ) ^ ((2 : ℝ) / 5) := by
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hN'
  have hxpos : (0 : ℝ) < x := by linarith
  have hx5pos : (0 : ℝ) < x ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hxpos _
  have hRle : (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le hx5pos.le
  have hRnn : (0 : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by positivity
  calc (⌊x ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hRnn hRle 2
    _ = x ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hxpos.le]; norm_num
lemma eventually_D0_le (k₀ : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N' : ℕ in atTop, (D₀ k₀ : ℝ) ≤ c * (N' : ℝ) / (2 * Real.log N') := by
  have hev := eventually_poly_beats_polylog 1 1 (2 * (D₀ k₀ : ℝ) / c) (by norm_num)
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  filter_upwards [hevN, eventually_ge_atTop 2] with N' hN' hN2
  have hlogpos : (0 : ℝ) < Real.log N' := Real.log_pos (by exact_mod_cast (by omega : 1 < N'))
  simp only [pow_one, Real.rpow_one] at hN'
  have hD0nn : (0 : ℝ) ≤ (D₀ k₀ : ℝ) := by positivity
  have hN'' : 2 * (D₀ k₀ : ℝ) * (1 + Real.log N') ≤ c * (N' : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hN'; linarith only [hN']
  rw [le_div_iff₀ (by positivity)]
  linarith only [hN'', (Nat.cast_nonneg _ : 0 ≤ ↑(D₀ k₀))]
lemma eventually_herr1 (k₀ : ℕ) (Cs : ℝ) (hCs : 0 ≤ Cs) :
    ∀ᶠ N' : ℕ in atTop,
      Cs * (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2
          * (1 + Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ)) ^ (4 * k₀ + 2)
        ≤ 126 * (N' : ℝ) / (W k₀ : ℝ) := by
  have hWpos : (0 : ℝ) < (W k₀ : ℝ) := by
    have : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
    exact_mod_cast this
  have hev := eventually_poly_beats_polylog (4 * k₀ + 2) (3 / 5)
    (Cs * (W k₀ : ℝ) / 126) (by norm_num)
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  filter_upwards [hevN, eventually_ge_atTop 2] with N' hpoly hN2
  set x := (N' : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ N')
  have hxpos : (0 : ℝ) < x := by linarith
  set R := ⌊x ^ ((1 : ℝ) / 5)⌋₊ with hR
  have hR1 : (1 : ℕ) ≤ R := by
    rw [hR]; exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hx1 (by norm_num))
  have hRr1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hLRnn : (0 : ℝ) ≤ Real.log (R : ℝ) := Real.log_nonneg hRr1
  have hR2 : (R : ℝ) ^ 2 ≤ x ^ ((2 : ℝ) / 5) := R_sq_le N' (by omega)
  have hLRle : Real.log (R : ℝ) ≤ Real.log x / 5 := logR_upper N' (by omega)
  have hpow : (1 + Real.log (R : ℝ)) ^ (4 * k₀ + 2) ≤ (1 + Real.log x) ^ (4 * k₀ + 2) := by
    apply pow_le_pow_left₀ (by linarith) (by linarith [hLRle])
  have hLNnn : (0 : ℝ) ≤ (1 + Real.log x) ^ (4 * k₀ + 2) := by positivity
  have hchain : Cs * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ (4 * k₀ + 2)
      ≤ Cs * x ^ ((2 : ℝ) / 5) * (1 + Real.log x) ^ (4 * k₀ + 2) := by
    have h1 : Cs * (R : ℝ) ^ 2 ≤ Cs * x ^ ((2 : ℝ) / 5) := mul_le_mul_of_nonneg_left hR2 hCs
    have h2 : (0 : ℝ) ≤ Cs * (R : ℝ) ^ 2 := by positivity
    calc Cs * (R : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) ^ (4 * k₀ + 2)
        ≤ Cs * (R : ℝ) ^ 2 * (1 + Real.log x) ^ (4 * k₀ + 2) :=
          mul_le_mul_of_nonneg_left hpow h2
      _ ≤ Cs * x ^ ((2 : ℝ) / 5) * (1 + Real.log x) ^ (4 * k₀ + 2) :=
          mul_le_mul_of_nonneg_right h1 hLNnn
  have hxx : x ^ ((2 : ℝ) / 5) * x ^ ((3 : ℝ) / 5) = x := by
    rw [← Real.rpow_add hxpos, show (2 : ℝ) / 5 + 3 / 5 = 1 by norm_num, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hpoly
    (show (0 : ℝ) ≤ 126 / (W k₀ : ℝ) * x ^ ((2 : ℝ) / 5) by positivity)
  have hfin : Cs * x ^ ((2 : ℝ) / 5) * (1 + Real.log x) ^ (4 * k₀ + 2) ≤ 126 * x / (W k₀ : ℝ) := by
    calc Cs * x ^ ((2 : ℝ) / 5) * (1 + Real.log x) ^ (4 * k₀ + 2)
        = 126 / (W k₀ : ℝ) * x ^ ((2 : ℝ) / 5)
            * (Cs * (W k₀ : ℝ) / 126 * (1 + Real.log x) ^ (4 * k₀ + 2)) := by
          field_simp
      _ ≤ 126 / (W k₀ : ℝ) * x ^ ((2 : ℝ) / 5) * x ^ ((3 : ℝ) / 5) := hmul
      _ = 126 * x / (W k₀ : ℝ) := by rw [mul_assoc, hxx]; ring
  linarith [hchain, hfin]
lemma eventually_herr2 (k₀ : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ N' : ℕ in atTop,
      (k₀ : ℝ) * (C₀ * (1 + Real.log (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ)) ^ (2 * k₀ + 2)
          * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4))
        ≤ 126 * (N' : ℝ) / (W k₀ : ℝ) := by
  have hWpos : (0 : ℝ) < (W k₀ : ℝ) := by
    have : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
    exact_mod_cast this
  set M : ℝ := (k₀ : ℝ) * C₀ * 2 ^ (2 * k₀ + 2) * (W k₀ : ℝ) / 126 with hM
  have hMnn : (0 : ℝ) ≤ M := by rw [hM]; positivity
  have htend : Filter.Tendsto (fun N' : ℕ => Real.log (N' : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (max (Real.sqrt M) 1), eventually_ge_atTop 3]
    with N' hmax hN3
  have hlogpos : (0 : ℝ) < Real.log N' := Real.log_pos (by exact_mod_cast (by omega : 1 < N'))
  have hsqrt : Real.sqrt M ≤ Real.log N' := le_trans (le_max_left _ _) hmax
  have hlog1 : (1 : ℝ) ≤ Real.log N' := le_trans (le_max_right _ _) hmax
  have hNpos : (0 : ℝ) < (N' : ℝ) := by positivity
  set x := (N' : ℝ) with hx
  set R := ⌊x ^ ((1 : ℝ) / 5)⌋₊ with hR
  have hR1 : (1 : ℕ) ≤ R := by
    rw [hR]; exact Nat.le_floor (by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by rw [hx]; exact_mod_cast (by omega : 1 ≤ N'))
        (by norm_num))
  have hRr1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hLRnn : (0 : ℝ) ≤ Real.log (R : ℝ) := Real.log_nonneg hRr1
  have hLRle : Real.log (R : ℝ) ≤ Real.log x / 5 := logR_upper N' (by omega)
  have hbound : (1 : ℝ) + Real.log (R : ℝ) ≤ 2 * Real.log x := by
    have hll : Real.log (R : ℝ) ≤ Real.log x := by linarith [hLRle, hlogpos]
    linarith [hll, hlog1]
  have hMsq : M ≤ (Real.log x) ^ 2 := by
    have h2 : (Real.sqrt M) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg M) hsqrt 2
    rwa [Real.sq_sqrt hMnn] at h2
  have hpow : (1 + Real.log (R : ℝ)) ^ (2 * k₀ + 2)
      ≤ 2 ^ (2 * k₀ + 2) * (Real.log x) ^ (2 * k₀ + 2) := by
    have hle : (1 + Real.log (R : ℝ)) ^ (2 * k₀ + 2) ≤ (2 * Real.log x) ^ (2 * k₀ + 2) :=
      pow_le_pow_left₀ (by linarith) hbound (2 * k₀ + 2)
    rwa [mul_pow] at hle
  have hlogxpos : (0 : ℝ) < Real.log x := by rw [hx]; exact hlogpos
  have hlogpow_pos : (0 : ℝ) < (Real.log x) ^ (2 * k₀ + 4) := by positivity
  have hden : (Real.log x) ^ (2 * k₀ + 4) = (Real.log x) ^ (2 * k₀ + 2) * (Real.log x) ^ 2 := by
    rw [show 2 * k₀ + 4 = (2 * k₀ + 2) + 2 by omega, pow_add]
  have hkey : (k₀ : ℝ) * (C₀ * (1 + Real.log (R : ℝ)) ^ (2 * k₀ + 2) * x
        / (Real.log x) ^ (2 * k₀ + 4)) ≤ 126 * x / (W k₀ : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlogpow_pos hWpos]
    have hlpp2 : (0 : ℝ) ≤ (Real.log x) ^ (2 * k₀ + 2) := by positivity
    have hstep : (k₀ : ℝ) * C₀ * (1 + Real.log (R : ℝ)) ^ (2 * k₀ + 2) * (W k₀ : ℝ)
        ≤ 126 * (Real.log x) ^ (2 * k₀ + 4) := by
      calc (k₀ : ℝ) * C₀ * (1 + Real.log (R : ℝ)) ^ (2 * k₀ + 2) * (W k₀ : ℝ)
          ≤ (k₀ : ℝ) * C₀ * (2 ^ (2 * k₀ + 2) * (Real.log x) ^ (2 * k₀ + 2)) * (W k₀ : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hWpos.le
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((k₀ : ℝ) * C₀ * 2 ^ (2 * k₀ + 2) * (W k₀ : ℝ) / 126) * 126
              * (Real.log x) ^ (2 * k₀ + 2) := by ring
        _ ≤ (Real.log x) ^ 2 * 126 * (Real.log x) ^ (2 * k₀ + 2) := by
            apply mul_le_mul_of_nonneg_right _ hlpp2
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            rw [← hM]; exact hMsq
        _ = 126 * (Real.log x) ^ (2 * k₀ + 4) := by rw [hden]; ring
    nlinarith [hstep, hNpos]
  exact hkey
lemma S1_conj_of (k K₀ N R ν₀ : ℕ) (T : ℝ) (C0 : ℝ)
    (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) (hK₀ : 1 ≤ K₀) (hR : 2 ≤ R) (_hC0 : 0 ≤ C0)
    (hC0le : ∀ (R : ℕ), 2 ≤ R → ∀ (y : (Fin k → ℕ) → ℝ), (∀ r, |y r| ≤ 1) →
      (∑ d ∈ kSieveIndex k R (W k), |lam k R (W k) y d|) ^ 2
        ≤ C0 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2)) :
    S1 k K₀ N R (W k) ν₀ (yTensor k R T)
      ≤ 2 * ((K₀ - 1) * N / (W k) : ℝ) * (A1 k R (W k) T) ^ k
        + 2 ^ (k + 1) * C0 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2) := by
  have hWpos : 0 < W k := Nat.pos_of_ne_zero (W_squarefree k).ne_zero
  have hsol : ∀ d ∈ kSieveIndex k R (W k), ∀ e ∈ kSieveIndex k R (W k),
      ¬ IsCollisionPair d e →
      ∃ c : ℕ, c % W k = ν₀ % W k ∧ ∀ i, Nat.lcm (d i) (e i) ∣ (c + hSeq k i) := by
    intro d hd e he hcompat
    obtain ⟨hdsq, -, hdcopW, -⟩ := (mem_kSieveIndex_iff d).mp hd
    obtain ⟨hesq, -, hecopW, -⟩ := (mem_kSieveIndex_iff e).mp he
    exact cong_solvable k d e ν₀ hWpos
      (fun i => Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hdsq i).ne_zero (hesq i).ne_zero))
      (fun i => ((hdcopW i).symm.mul_right (hecopW i).symm).coprime_dvd_right
        (Nat.lcm_dvd_mul (d i) (e i)))
      (fun i j hij => compat_lcm_coprime k R hd he hcompat hij)
  have hfmono : ∀ d n : ℕ, d ∣ n → 0 < d → fTilde k R T n ≤ fTilde k R T d := by
    intro d n hdn hd0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : (0 : ℕ) ∉ sqfCop (R0 k R T) (W k) := by
        rw [sqfCop, Finset.mem_filter]
        rintro ⟨-, hsq, -⟩
        exact hsq.ne_zero rfl
      rw [show fTilde k R T 0 = 0 by simp only [fTilde, if_neg h0]]
      exact fTilde_nonneg k R T d hR
    · exact fTilde_anti k R T hR d n hn hdn
  have hL3 := S1_le k K₀ N R (W k) ν₀ (yTensor k R T) (fTilde k R T)
    (fun n => ⟨fTilde_nonneg k R T n hR, fTilde_le_one k R T hR n⟩) hfmono (fun r => rfl) rfl
    hk hD hK₀ hsol
  have htriv := hC0le R hR (yTensor k R T) (yTensor_abs_le_one k R T hR)
  have hyside := yside_le_A1pow k R T
  have hcoef : (0 : ℝ) ≤ 2 * ((K₀ - 1) * N / (W k) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (K₀ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
      linarith
    have h2 : (0 : ℝ) ≤ ((K₀ - 1) * N / (W k) : ℝ) :=
      div_nonneg (mul_nonneg h1 (Nat.cast_nonneg N)) (Nat.cast_nonneg _)
    linarith
  calc S1 k K₀ N R (W k) ν₀ (yTensor k R T)
      ≤ 2 * ((K₀ - 1) * N / (W k) : ℝ)
          * (∑ r ∈ kSieveIndex k R (W k), (yTensor k R T r) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ))
        + 2 ^ (k + 1) * (∑ d ∈ kSieveIndex k R (W k), |lam k R (W k) (yTensor k R T) d|) ^ 2 :=
        hL3
    _ ≤ 2 * ((K₀ - 1) * N / (W k) : ℝ) * (A1 k R (W k) T) ^ k
        + 2 ^ (k + 1) * (C0 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hyside hcoef)
          (mul_le_mul_of_nonneg_left htriv (by positivity))
    _ = 2 * ((K₀ - 1) * N / (W k) : ℝ) * (A1 k R (W k) T) ^ k
        + 2 ^ (k + 1) * C0 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2) := by ring
def CompatFrontier (k₀ : ℕ) (T : ℝ) : Prop :=
  ∀ᶠ N' : ℕ in atTop, ∀ m : Fin k₀,
    (1 / 16 : ℝ) * (B1 k₀ (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊) (W k₀) T) ^ 2
        * (A1 k₀ (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊) (W k₀) T) ^ (k₀ - 1)
      ≤ s2CompatFormM k₀ (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊) (W k₀) m
          (yTensor k₀ (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊) T)
end Salt.Maynard
end

-- Salt.Maynard.LevelConsume
section
open Finset Filter
namespace Salt.Maynard
variable [Salt.Maynard.TupleChoice]
omit [Salt.Maynard.TupleChoice] in
theorem lod_error_pow (k B : ℕ) (hB : 1 ≤ B) (hLoD : HasLevel (1 / 2)) :
    ∃ (C B' : ℝ) (N₀ : ℕ), 0 ≤ B' ∧ ∀ N : ℕ, N₀ ≤ N →
      ∑ q ∈ (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'⌋₊ + 1)).filter Squarefree,
          ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        ≤ C * (N : ℝ) / (Real.log N) ^ B := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := rankin_bound (9 * k ^ 2)
  obtain ⟨B', CA, hB'0, hCA⟩ := hLoD ((9 * k ^ 2 + 2 * B : ℕ) : ℝ) (by
    have h : 0 < 9 * k ^ 2 + 2 * B := by omega
    exact_mod_cast h)
  refine ⟨Real.sqrt (2 * CA * C₁ ^ (9 * k ^ 2)), B', 3, hB'0, ?_⟩
  intro N hN3
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN1R : (1 : ℝ) < (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1R
  have hlog1 : 1 ≤ Real.log N := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    apply Real.log_le_log (Real.exp_pos 1)
    calc Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9; linarith
      _ ≤ (N : ℝ) := hNR
  have hlogB'pos : (0 : ℝ) < (Real.log N) ^ B' := Real.rpow_pos_of_pos hlogN B'
  have hlogB'ge1 : (1 : ℝ) ≤ (Real.log N) ^ B' := Real.one_le_rpow hlog1 hB'0
  set qmax := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'⌋₊ with hqmax
  set S := (Finset.range (qmax + 1)).filter Squarefree with hSdef
  set LHS := ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q) with hLHS
  have hsqrtN : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B' ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlogB'pos]
    nlinarith [Real.rpow_nonneg hNpos.le (1 / 2 : ℝ), hlogB'ge1]
  have hqmaxleN : qmax < N := by
    have h1 : qmax ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := Nat.floor_le_floor hsqrtN
    have h2 : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < N := by
      rw [Nat.floor_lt (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))]
      have h := Real.rpow_lt_rpow_of_exponent_lt hN1R (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [Real.rpow_one] at h
    omega
  by_cases hq0 : qmax = 0
  ·
    have hSempty : S = ∅ := by
      rw [hSdef, hq0]
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq
      rw [Finset.mem_range] at hq
      interval_cases q
      exact not_squarefree_zero
    rw [hLHS, hSempty, Finset.sum_empty]
    positivity
  · have hqmax1 : 1 ≤ qmax := Nat.one_le_iff_ne_zero.mpr hq0
    have hQ2 : 2 ≤ qmax + 1 := by omega
    have hQleN : qmax + 1 ≤ N := by omega
    have hQNreal : ((qmax + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQleN
    have hQ1r : (1 : ℝ) ≤ ((qmax + 1 : ℕ) : ℝ) := by
      have : 1 ≤ qmax + 1 := by omega
      exact_mod_cast this
    have hfg : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
          * Real.sqrt (maxDiscrepancy N q) = LHS := by
      rw [hLHS]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [mul_assoc, Real.mul_self_sqrt (maxDiscrepancy_nonneg N q)]
    have hff : ∑ q ∈ S, ((3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q)) ^ 2
          = ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [mul_pow, Real.sq_sqrt (maxDiscrepancy_nonneg N q)]
      congr 1
      rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]
      congr 1
      push_cast; ring
    have hgg : ∑ q ∈ S, (Real.sqrt (maxDiscrepancy N q)) ^ 2 = ∑ q ∈ S, maxDiscrepancy N q :=
      Finset.sum_congr rfl (fun q _ => Real.sq_sqrt (maxDiscrepancy_nonneg N q))
    have hLHSsq : LHS ^ 2
        ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
          * (∑ q ∈ S, maxDiscrepancy N q) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun q => (3 * k : ℝ) ^ q.primeFactors.card * Real.sqrt (maxDiscrepancy N q))
        (fun q => Real.sqrt (maxDiscrepancy N q))
      rw [hfg, hff, hgg] at hcs
      exact hcs
    have hsub : S ⊆ Finset.Icc 1 qmax := by
      intro q hq
      rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqlt, hqsf⟩ := hq
      rw [Finset.mem_Icc]
      exact ⟨Nat.one_le_iff_ne_zero.mpr hqsf.ne_zero, by omega⟩
    have hE : (∑ q ∈ S, maxDiscrepancy N q)
        ≤ CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) := by
      calc (∑ q ∈ S, maxDiscrepancy N q)
          ≤ ∑ q ∈ Finset.Icc 1 qmax, maxDiscrepancy N q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxDiscrepancy_nonneg N q)
        _ ≤ CA * (N : ℝ) / (Real.log N) ^ ((9 * k ^ 2 + 2 * B : ℕ) : ℝ) := hCA N (by omega)
        _ = CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) := by rw [Real.rpow_natCast]
    have hEnn : 0 ≤ ∑ q ∈ S, maxDiscrepancy N q :=
      Finset.sum_nonneg (fun q _ => maxDiscrepancy_nonneg N q)
    have hCAnn : 0 ≤ CA := by
      by_contra hcon
      rw [not_le] at hcon
      have hden : 0 < (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) :=
        div_pos hNpos (pow_pos hlogN _)
      have hbad : CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B) < 0 := by
        rw [mul_div_assoc]
        exact mul_neg_of_neg_of_pos hcon hden
      linarith [hE, hEnn]
    have hP : (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
        ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
      have hterm : ∀ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
          ≤ 2 * (N : ℝ) * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) := by
        intro q hq
        rw [hSdef, Finset.mem_filter, Finset.mem_range] at hq
        obtain ⟨hqlt, hqsf⟩ := hq
        set t := ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card with ht
        have htnn : 0 ≤ t := by positivity
        have hqpos : 0 < q := Nat.pos_of_ne_zero hqsf.ne_zero
        have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hqpos
        have hφN : (Nat.totient q : ℝ) ≤ (N : ℝ) := by
          have h1 : Nat.totient q ≤ q := Nat.totient_le q
          have h2 : q ≤ N := by omega
          exact_mod_cast le_trans h1 h2
        have hD := maxDiscrepancy_le_trivial N q
        have key1 : t * maxDiscrepancy N q ≤ t * ((N : ℝ) / (Nat.totient q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hD htnn
        have hstep : t ≤ (N : ℝ) * t / (Nat.totient q : ℝ) := by
          rw [le_div_iff₀ hφpos]
          nlinarith [mul_nonneg htnn (sub_nonneg.mpr hφN)]
        have key2 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
            ≤ 2 * (N : ℝ) * (t / (Nat.totient q : ℝ)) := by
          have e1 : t * ((N : ℝ) / (Nat.totient q : ℝ) + 1)
              = (N : ℝ) * t / (Nat.totient q : ℝ) + t := by ring
          have e2 : 2 * (N : ℝ) * (t / (Nat.totient q : ℝ))
              = (N : ℝ) * t / (Nat.totient q : ℝ) + (N : ℝ) * t / (Nat.totient q : ℝ) := by ring
          rw [e1, e2]; linarith [hstep]
        exact key1.trans key2
      have hRank : ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
          ≤ (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) := by
        have h := hC₁ (qmax + 1) hQ2
        rw [← hSdef] at h
        exact h
      have hbase : 0 ≤ C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) :=
        mul_nonneg (by linarith) (Real.log_nonneg hQ1r)
      have hmono : C₁ * Real.log ((qmax + 1 : ℕ) : ℝ) ≤ C₁ * Real.log N := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply (Real.log_le_log_iff (by positivity) hNpos).mpr hQNreal
      calc ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q
          ≤ ∑ q ∈ S, 2 * (N : ℝ)
              * (((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 * (N : ℝ)
              * ∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * (N : ℝ) * (C₁ * Real.log ((qmax + 1 : ℕ) : ℝ)) ^ (9 * k ^ 2) :=
            mul_le_mul_of_nonneg_left hRank (by positivity)
        _ ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ hbase hmono _
    have hbP : 0 ≤ 2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2) :=
      mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by linarith) (le_of_lt hlogN)) _)
    set Kc := 2 * CA * C₁ ^ (9 * k ^ 2) with hKc
    have hKcnn : 0 ≤ Kc := by
      rw [hKc]
      exact mul_nonneg (mul_nonneg (by norm_num) hCAnn) (pow_nonneg (by linarith) _)
    have hlogNne : Real.log N ≠ 0 := ne_of_gt hlogN
    have hchain : LHS ^ 2 ≤ Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
      calc LHS ^ 2
          ≤ (∑ q ∈ S, ((9 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card * maxDiscrepancy N q)
              * (∑ q ∈ S, maxDiscrepancy N q) := hLHSsq
        _ ≤ (2 * (N : ℝ) * (C₁ * Real.log N) ^ (9 * k ^ 2))
              * (CA * (N : ℝ) / (Real.log N) ^ (9 * k ^ 2 + 2 * B)) :=
            mul_le_mul hP hE hEnn hbP
        _ = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
            rw [hKc, mul_pow, pow_add]
            field_simp
    have hsq : (Real.sqrt Kc) ^ 2 = Kc := Real.sq_sqrt hKcnn
    have htgt : (Real.sqrt Kc * (N : ℝ) / (Real.log N) ^ B) ^ 2
        = Kc * (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
      rw [div_pow, mul_pow, hsq, ← pow_mul, mul_comm B 2]
    refine (abs_le_of_sq_le_sq' ?_ ?_).2
    · rw [htgt]; exact hchain
    · positivity
theorem EH_range_lod (k₀ : ℕ) (B' : ℝ) (hB'0 : 0 ≤ B') :
    ∃ Nr : ℕ, ∀ N' : ℕ, Nr ≤ N' →
      W k₀ * (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊) ^ 2
        ≤ ⌊(N' : ℝ) ^ (1 / 2 : ℝ) / (Real.log N') ^ B'⌋₊ := by
  have hWpos : (0 : ℝ) < (W k₀ : ℝ) := by
    have : 0 < W k₀ := Nat.pos_of_ne_zero (W_squarefree k₀).ne_zero
    exact_mod_cast this
  have hev := eventually_poly_beats_polylog ⌈B'⌉₊ ((1 : ℝ) / 10) (W k₀ : ℝ) (by norm_num)
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨Nr0, hNr0⟩ := eventually_atTop.mp hevN
  refine ⟨max Nr0 3, fun N' hN' => ?_⟩
  have hNr0le : Nr0 ≤ N' := le_trans (le_max_left _ _) hN'
  have hN3 : 3 ≤ N' := le_trans (le_max_right _ _) hN'
  have hpoly : (W k₀ : ℝ) * (1 + Real.log N') ^ ⌈B'⌉₊ ≤ (N' : ℝ) ^ ((1 : ℝ) / 10) :=
    hNr0 N' hNr0le
  have hx1 : (1 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 1 < N')
  have hxpos : (0 : ℝ) < (N' : ℝ) := by linarith
  have hlogx : 0 < Real.log N' := Real.log_pos hx1
  have hdom : (Real.log N') ^ B' ≤ (1 + Real.log N') ^ ⌈B'⌉₊ := by
    calc (Real.log N') ^ B' ≤ (1 + Real.log N') ^ B' :=
          Real.rpow_le_rpow hlogx.le (by linarith) hB'0
      _ ≤ (1 + Real.log N') ^ (⌈B'⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B')
      _ = (1 + Real.log N') ^ ⌈B'⌉₊ := Real.rpow_natCast _ _
  have hWlog : (W k₀ : ℝ) * (Real.log N') ^ B' ≤ (N' : ℝ) ^ ((1 : ℝ) / 10) := by
    calc (W k₀ : ℝ) * (Real.log N') ^ B'
        ≤ (W k₀ : ℝ) * (1 + Real.log N') ^ ⌈B'⌉₊ :=
          mul_le_mul_of_nonneg_left hdom hWpos.le
      _ ≤ (N' : ℝ) ^ ((1 : ℝ) / 10) := hpoly
  have hR2 : (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2 ≤ (N' : ℝ) ^ ((2 : ℝ) / 5) :=
    R_sq_le N' (by omega)
  have hmul : (W k₀ : ℝ) * (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2
      ≤ (N' : ℝ) ^ (1 / 2 : ℝ) / (Real.log N') ^ B' := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx B')]
    calc (W k₀ : ℝ) * (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2 * (Real.log N') ^ B'
        = (W k₀ : ℝ) * (Real.log N') ^ B' * (⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ^ 2 := by ring
      _ ≤ (N' : ℝ) ^ ((1 : ℝ) / 10) * (N' : ℝ) ^ ((2 : ℝ) / 5) :=
          mul_le_mul hWlog hR2 (by positivity) (by positivity)
      _ = (N' : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
  apply Nat.le_floor
  push_cast
  exact hmul
omit [Salt.Maynard.TupleChoice] in
lemma range_haircut_mono (B' : ℝ) (hB'0 : 0 ≤ B') (N x : ℕ)
    (hN2 : 2 ≤ N) (hNx : N ≤ x) (hN2B' : 2 * B' ≤ Real.log N) :
    (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'
      ≤ (x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B' := by
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hxNR : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hNx
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogNx : Real.log N ≤ Real.log x := Real.log_le_log hNpos hxNR
  have key : Real.log N / 2 - Real.log (Real.log N) * B'
      ≤ Real.log x / 2 - Real.log (Real.log x) * B' := by
    have hlogdiff : Real.log (Real.log x) - Real.log (Real.log N)
        ≤ (Real.log x - Real.log N) / Real.log N := by
      have hd : Real.log (Real.log x / Real.log N) ≤ Real.log x / Real.log N - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogx hlogN)
      rw [Real.log_div hlogx.ne' hlogN.ne'] at hd
      rw [sub_div, div_self hlogN.ne']
      linarith [hd]
    have hba : (0 : ℝ) ≤ Real.log x - Real.log N := by linarith
    have hstep : B' * (Real.log x - Real.log N) / Real.log N
        ≤ (Real.log x - Real.log N) / 2 := by
      rw [div_le_div_iff₀ hlogN (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hN2B', hba, mul_nonneg (show (0 : ℝ) ≤ Real.log N - 2 * B' by linarith) hba]
    have hchain : Real.log (Real.log x) * B' - Real.log (Real.log N) * B'
        ≤ (Real.log x - Real.log N) / 2 := by
      calc Real.log (Real.log x) * B' - Real.log (Real.log N) * B'
          = B' * (Real.log (Real.log x) - Real.log (Real.log N)) := by ring
        _ ≤ B' * ((Real.log x - Real.log N) / Real.log N) :=
            mul_le_mul_of_nonneg_left hlogdiff hB'0
        _ = B' * (Real.log x - Real.log N) / Real.log N := by ring
        _ ≤ (Real.log x - Real.log N) / 2 := hstep
    linarith [hchain]
  have hNe : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'
      = Real.exp (Real.log N / 2 - Real.log (Real.log N) * B') := by
    rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hlogN, ← Real.exp_sub]
    congr 1; ring
  have hxe : (x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B'
      = Real.exp (Real.log x / 2 - Real.log (Real.log x) * B') := by
    rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hlogx, ← Real.exp_sub]
    congr 1; ring
  rw [hNe, hxe]
  exact Real.exp_le_exp.mpr key
theorem S2m_ge_compatMain_lod_uniform (k K₀ : ℕ) (hk : 1 ≤ k) (hK₀ : 1 ≤ K₀)
    (hLoD : HasLevel (1 / 2)) :
    ∃ (C₀ B' : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 0 ≤ B' ∧ ∀ (R ν₀ : ℕ) (T : ℝ), 2 ≤ R →
      (∀ h ∈ H k, Nat.Coprime (ν₀ + h) (W k)) →
      ∀ N : ℕ, N₀ ≤ N → R ≤ N →
        (W k * R ^ 2 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'⌋₊) →
      ∀ m : Fin k,
        S2m k K₀ N R ν₀ m (yTensor k R T)
          ≥ deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)
              * s2CompatFormM k R (W k) m (yTensor k R T)
            - C₀ * (1 + Real.log R) ^ (2 * k + 2) * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by
  classical
  obtain ⟨Clam, hClam0, hdisc⟩ := abs_S2m_sub_compatMain_le_disc_R_uniform k K₀ hK₀
  obtain ⟨C, B', N₁, hB'0, hEHb⟩ := lod_error_pow k (2 * k + 4) (by omega) hLoD
  have hCnn : 0 ≤ C := by
    set x₀ := max N₁ 2 with hx₀
    have hmax2 : 2 ≤ x₀ := le_max_right N₁ 2
    have hb := hEHb x₀ (le_max_left N₁ 2)
    have hx0pos : 0 < x₀ := by omega
    have hlogx0 : 0 < Real.log x₀ :=
      Real.log_pos (by exact_mod_cast (show (1 : ℕ) < x₀ by omega))
    have hLHS0 : (0 : ℝ) ≤ ∑ q ∈ (Finset.range (⌊(x₀ : ℝ) ^ (1 / 2 : ℝ)
          / (Real.log x₀) ^ B'⌋₊ + 1)).filter Squarefree,
        (3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy x₀ q :=
      Finset.sum_nonneg (fun q _ => mul_nonneg (by positivity) (maxDiscrepancy_nonneg x₀ q))
    have hpos : 0 < (x₀ : ℝ) / (Real.log x₀) ^ (2 * k + 4) :=
      div_pos (by exact_mod_cast hx0pos) (pow_pos hlogx0 _)
    by_contra hCneg
    have hbad : C * (x₀ : ℝ) / (Real.log x₀) ^ (2 * k + 4) < 0 := by
      rw [mul_div_assoc]; exact mul_neg_of_neg_of_pos (not_le.mp hCneg) hpos
    linarith [hLHS0, hb, hbad]
  refine ⟨2 * Clam ^ 2 * C * ((K₀ : ℝ) + 1), B',
    max (max (max 2 N₁) (D₀ k)) ⌈Real.exp (2 * B')⌉₊, ?_, hB'0, ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 * Clam ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg h1 hCnn) (by positivity)
  intro R ν₀ T hR hν₀ N hN0 hRN hrange m
  have hlogR : (0 : ℝ) ≤ Real.log R :=
    Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ R))
  have hN0a : max (max 2 N₁) (D₀ k) ≤ N := le_trans (le_max_left _ _) hN0
  have hle2N1 : max 2 N₁ ≤ N := le_trans (le_max_left _ _) hN0a
  have hD0N : D₀ k ≤ N := le_trans (le_max_right _ _) hN0a
  have hexp2N : ⌈Real.exp (2 * B')⌉₊ ≤ N := le_trans (le_max_right _ _) hN0
  have h2N : 2 ≤ N := le_trans (le_max_left 2 N₁) hle2N1
  have hN1N : N₁ ≤ N := le_trans (le_max_right 2 N₁) hle2N1
  have hNpos : 0 < N := by omega
  have hhm : hSeq k m ≤ N := le_trans (hSeq_le_D₀ k m) hD0N
  have hNleK0N : N ≤ K₀ * N := Nat.le_mul_of_pos_left N (by omega)
  have hlogN0 : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast (show (1 : ℕ) < N by omega))
  have hlogN2B' : 2 * B' ≤ Real.log N := by
    have h1 : Real.exp (2 * B') ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hexp2N)
    calc 2 * B' = Real.log (Real.exp (2 * B')) := (Real.log_exp _).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) h1
  have endpoint : ∀ x : ℕ, N ≤ x → x ≤ (K₀ + 1) * N →
      ∑ q ∈ (Finset.range (W k * R ^ 2 + 1)).filter Squarefree,
          (3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy x q
        ≤ C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by
    intro x hNx hxub
    have hNxr : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hNx
    have hmono : ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B'⌋₊
        ≤ ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B'⌋₊ :=
      Nat.floor_mono (range_haircut_mono B' hB'0 N x h2N hNx hlogN2B')
    have hWRx : W k * R ^ 2 ≤ ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B'⌋₊ :=
      le_trans hrange hmono
    have hsub : (Finset.range (W k * R ^ 2 + 1)).filter Squarefree
        ⊆ (Finset.range (⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B'⌋₊ + 1)).filter Squarefree :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
    have hlogx0 : 0 < Real.log x :=
      Real.log_pos (by exact_mod_cast (show (1 : ℕ) < x by omega))
    have hlogxN : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast hNpos) hNxr
    have hd1pos : 0 < (Real.log x) ^ (2 * k + 4) := pow_pos hlogx0 _
    have hd2pos : 0 < (Real.log N) ^ (2 * k + 4) := pow_pos hlogN0 _
    have hd21 : (Real.log N) ^ (2 * k + 4) ≤ (Real.log x) ^ (2 * k + 4) :=
      pow_le_pow_left₀ hlogN0.le hlogxN _
    calc ∑ q ∈ (Finset.range (W k * R ^ 2 + 1)).filter Squarefree,
            (3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy x q
        ≤ ∑ q ∈ (Finset.range (⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B'⌋₊ + 1)).filter
            Squarefree, (3 * k : ℝ) ^ q.primeFactors.card * maxDiscrepancy x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q _ _ => mul_nonneg (by positivity) (maxDiscrepancy_nonneg x q))
      _ ≤ C * (x : ℝ) / (Real.log x) ^ (2 * k + 4) := hEHb x (le_trans hN1N hNx)
      _ ≤ C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by
          rw [div_le_div_iff₀ hd1pos hd2pos]
          have hxubr : (x : ℝ) ≤ ((K₀ : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hxub
          have step_num : C * (x : ℝ) ≤ C * ((K₀ : ℝ) + 1) * (N : ℝ) := by
            calc C * (x : ℝ) ≤ C * (((K₀ : ℝ) + 1) * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hxubr hCnn
              _ = C * ((K₀ : ℝ) + 1) * (N : ℝ) := by ring
          have hcnum : 0 ≤ C * ((K₀ : ℝ) + 1) * (N : ℝ) :=
            mul_nonneg (mul_nonneg hCnn (by positivity)) (by positivity)
          exact mul_le_mul step_num hd21 (pow_nonneg hlogN0.le _) hcnum
  have hexp : (K₀ + 1) * N = K₀ * N + N := by ring
  have hx1lb : N ≤ K₀ * N + hSeq k m := le_trans hNleK0N (Nat.le_add_right _ _)
  have hx1ub : K₀ * N + hSeq k m ≤ (K₀ + 1) * N := by rw [hexp]; omega
  have hx2ub : N + hSeq k m ≤ (K₀ + 1) * N := by rw [hexp]; omega
  have hEP1 := endpoint (K₀ * N + hSeq k m) hx1lb hx1ub
  have hEP2 := endpoint (N + hSeq k m) (Nat.le_add_right _ _) hx2ub
  have hfib1 := compat_pair_fiber_le k R m (fun q => maxDiscrepancy (K₀ * N + hSeq k m) q)
    (fun q => maxDiscrepancy_nonneg (K₀ * N + hSeq k m) q)
  have hfib2 := compat_pair_fiber_le k R m (fun q => maxDiscrepancy (N + hSeq k m) q)
    (fun q => maxDiscrepancy_nonneg (N + hSeq k m) q)
  have hsplit : (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
        ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
          (if IsCollisionPair d e then 0
           else maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
                + maxDiscrepancy (N + hSeq k m) (qMod k d e)))
      = (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
          ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
            (if IsCollisionPair d e then 0
             else maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)))
        + (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
            ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
              (if IsCollisionPair d e then 0
               else maxDiscrepancy (N + hSeq k m) (qMod k d e))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hcol : IsCollisionPair d e
    · simp only [if_pos hcol, add_zero]
    · simp only [if_neg hcol]
  have hDiscSum : (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
        ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
          (if IsCollisionPair d e then 0
           else maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
                + maxDiscrepancy (N + hSeq k m) (qMod k d e)))
      ≤ C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4)
        + C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by
    rw [hsplit]
    exact add_le_add (le_trans hfib1 hEP1) (le_trans hfib2 hEP2)
  have hLnn : 0 ≤ Clam ^ 2 * (1 + Real.log R) ^ (2 * k + 2) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
  have hfinal : |S2m k K₀ N R ν₀ m (yTensor k R T)
        - deltaPi k K₀ N m / (Nat.totient (W k) : ℝ)
            * s2CompatFormM k R (W k) m (yTensor k R T)|
      ≤ 2 * Clam ^ 2 * C * ((K₀ : ℝ) + 1) * (1 + Real.log R) ^ (2 * k + 2)
          * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by
    refine le_trans (hdisc R ν₀ T hR hν₀ m N hRN) ?_
    calc Clam ^ 2 * (1 + Real.log R) ^ (2 * k + 2)
          * (∑ d ∈ (kSieveIndex k R (W k)).filter (fun d => d m = 1),
              ∑ e ∈ (kSieveIndex k R (W k)).filter (fun e => e m = 1),
                (if IsCollisionPair d e then 0
                 else maxDiscrepancy (K₀ * N + hSeq k m) (qMod k d e)
                      + maxDiscrepancy (N + hSeq k m) (qMod k d e)))
        ≤ Clam ^ 2 * (1 + Real.log R) ^ (2 * k + 2)
            * (C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4)
              + C * ((K₀ : ℝ) + 1) * (N : ℝ) / (Real.log N) ^ (2 * k + 4)) :=
          mul_le_mul_of_nonneg_left hDiscSum hLnn
      _ = 2 * Clam ^ 2 * C * ((K₀ : ℝ) + 1) * (1 + Real.log R) ^ (2 * k + 2)
            * (N : ℝ) / (Real.log N) ^ (2 * k + 4) := by ring
  have := (abs_le.mp hfinal).1
  linarith
theorem analyticFrontier_lod (k₀ : ℕ) (c : ℝ) (Nc : ℕ) (hLoD : HasLevel (1 / 2))
    (hk3072 : 3072 ≤ k₀) (hlogk : 300 ≤ Real.log k₀) (hc0 : 0 < c)
    (_hdom : (282175488 : ℝ) ≤ c * Real.log k₀)
    (hckey : ∀ N : ℕ, Nc ≤ N → c * (N : ℝ) / Real.log N
      ≤ (Nat.primeCounting (64 * N) : ℝ) - (Nat.primeCounting N : ℝ))
    (hCompat : CompatFrontier k₀ ((k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀))
    (N : ℕ) :
    ∃ (N' R ν₀ : ℕ) (T C₀ Cs : ℝ), N ≤ N' ∧ 0 < N' ∧ 0 < Real.log N' ∧
      1 ≤ A1 k₀ R (W k₀) T ∧
      (∀ m : Fin k₀,
        c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ) ≤ deltaPi k₀ 64 N' m) ∧
      (∀ m : Fin k₀,
        (1 / 16 : ℝ) * (B1 k₀ R (W k₀) T) ^ 2 * (A1 k₀ R (W k₀) T) ^ (k₀ - 1)
          ≤ s2CompatFormM k₀ R (W k₀) m (yTensor k₀ R T)) ∧
      (∀ m : Fin k₀,
        deltaPi k₀ 64 N' m / (Nat.totient (W k₀) : ℝ)
            * s2CompatFormM k₀ R (W k₀) m (yTensor k₀ R T)
          - C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4)
            ≤ S2m k₀ 64 N' R ν₀ m (yTensor k₀ R T)) ∧
      (S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
        ≤ 126 * (N' : ℝ) / (W k₀ : ℝ) * (A1 k₀ R (W k₀) T) ^ k₀
          + Cs * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2)) ∧
      ((Nat.totient (W k₀) / W k₀ : ℝ) * Real.log R * Real.log k₀ / 2916
        ≤ (k₀ : ℝ) * (B1 k₀ R (W k₀) T) ^ 2 / (A1 k₀ R (W k₀) T)) ∧
      (c * (N' : ℝ) / (2 * Real.log N')
        ≤ c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ)) ∧
      (Real.log N' / 6 ≤ Real.log R) ∧
      (Cs * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2)
        ≤ 126 * (N' : ℝ) / (W k₀ : ℝ)) ∧
      ((k₀ : ℝ)
          * (C₀ * (1 + Real.log R) ^ (2 * k₀ + 2) * (N' : ℝ) / (Real.log N') ^ (2 * k₀ + 4))
        ≤ 126 * (N' : ℝ) / (W k₀ : ℝ)) := by
  classical
  have hk0pos : 0 < k₀ := by omega
  have hlogkpos : (0 : ℝ) < Real.log k₀ := by linarith
  have hkR : (1 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 1 < k₀)
  set T := (k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀ with hTdef
  have hTpos : (0 : ℝ) < T := by rw [hTdef]; positivity
  have hT1 : 1 ≤ T := T_ge_one hk0pos hlogk
  have hρpos : (0 : ℝ) < T / (k₀ : ℝ) := div_pos hTpos (by exact_mod_cast hk0pos)
  have hD : 12 * k₀ ^ 2 ≤ D₀ k₀ := by
    have h1 : (12 : ℕ) * k₀ ^ 2 ≤ k₀ ^ 3 := by
      calc 12 * k₀ ^ 2 ≤ k₀ * k₀ ^ 2 := by
            apply Nat.mul_le_mul_right; omega
        _ = k₀ ^ 3 := by ring
    exact le_trans h1 (le_max_left _ _)
  obtain ⟨ν₀, hν₀⟩ := exists_nu0 k₀
  obtain ⟨C₀, B', N₀eh, hC₀0, hB'0, hEHfun⟩ :=
    S2m_ge_compatMain_lod_uniform k₀ 64 (by omega) (by norm_num) hLoD
  obtain ⟨Nr, hEHrange⟩ := EH_range_lod k₀ B' hB'0
  obtain ⟨C0s, hC0s0, hC0sle⟩ := S1_trivial_error_le'_uniform k₀ (W k₀)
  set Cs := 2 ^ (k₀ + 1) * C0s with hCsdef
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; positivity
  set B : ℕ := max (2 ^ 30) (max N₀eh (max Nr Nc)) with hBdef
  have hcombined := hCompat.and ((eventually_D0_le k₀ c hc0).and ((eventually_herr1 k₀ Cs hCs0).and
    ((eventually_herr2 k₀ C₀ hC₀0).and ((eventually_rho_logR_ge k₀ T (Real.log 8) hρpos).and
    ((eventually_logR_ge ((k₀ : ℝ) * Real.log k₀ * Real.log 2)).and
    ((eventually_phiW_logR_ge k₀ (errA1 k₀ (W k₀) * ((k₀ : ℝ) * Real.log k₀))).and
    ((eventually_phiW_logR_ge k₀ (18 * (k₀ : ℝ) * errB1 k₀ (W k₀))).and
    (eventually_ge_atTop B))))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcombined
  set N' := max N₀ N with hN'def
  have hgeN₀ : N₀ ≤ N' := le_max_left _ _
  have hNleN' : N ≤ N' := le_max_right _ _
  obtain ⟨hcompat', hD0', herr1', herr2', hrho', hlogRbig, hthrA', hthrB', hgeB⟩ :=
    hN₀ N' hgeN₀
  have hB1 : (2 : ℕ) ^ 30 ≤ N' := le_trans (le_max_left _ _) hgeB
  have hBN₀eh : N₀eh ≤ N' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hgeB
  have hBinner : max Nr Nc ≤ N' :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hgeB
  have hBNr : Nr ≤ N' := le_trans (le_max_left _ _) hBinner
  have hBNc : Nc ≤ N' := le_trans (le_max_right _ _) hBinner
  have hN'2 : 2 ≤ N' := le_trans (by norm_num) hB1
  have hN'pos : 0 < N' := by omega
  have hN'r2 : (2 : ℝ) ^ 30 ≤ (N' : ℝ) := by exact_mod_cast hB1
  have h32 : (32 : ℝ) ≤ (N' : ℝ) := by
    have : (32 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    linarith [hN'r2]
  have hlogN'pos : 0 < Real.log N' := Real.log_pos (by exact_mod_cast (by omega : 1 < N'))
  set R := ⌊(N' : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hRdef
  have hR : 2 ≤ R := R_ge_two N' h32
  have hRleN' : R ≤ N' := R_le_N' N' (by omega)
  have hrange : W k₀ * R ^ 2 ≤ ⌊(N' : ℝ) ^ (1 / 2 : ℝ) / (Real.log N') ^ B'⌋₊ := by
    rw [hRdef]; exact hEHrange N' hBNr
  have hρR : Real.log 8 ≤ T / (k₀ : ℝ) * Real.log (R : ℝ) := hrho'
  have hX : 4 ≤ R0 k₀ R T := R0_ge_four k₀ R T hR hρR
  have hblog2 : bParam k₀ R * Real.log 2 ≤ 1 := bParam_log2_le k₀ R (by omega) hR hlogRbig
  have hbLo : (k₀ : ℝ) ^ ((1 : ℝ) / 9) ≤ bParam k₀ R * Real.log ((R0 k₀ R T : ℝ) - 1) :=
    hbLo_of k₀ R T hk3072 hR hlogk hTdef hρR hblog2
  have hEA_r := hEA_ratio_of k₀ R (by omega) hR hthrA'
  have hEB_r := hEB_ratio_of k₀ R (by omega) hR hthrB'
  refine ⟨N', R, ν₀, T, C₀, Cs, hNleN', hN'pos, hlogN'pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A1_ge_one k₀ R T (by omega)
  · intro m
    have hd := deltaPi_lower_of k₀ c Nc hckey m N' hBNc
    have hhs : (hSeq k₀ m : ℝ) ≤ (D₀ k₀ : ℝ) := by exact_mod_cast hSeq_le_D₀ k₀ m
    linarith [hd, hhs]
  · exact hcompat'
  · intro m
    exact hEHfun R ν₀ T hR hν₀ N' hBN₀eh hRleN' hrange m
  · have hS1' := S1_conj_of k₀ 64 N' R ν₀ T C0s (by omega) hD (by norm_num) hR hC0s0 hC0sle
    calc S1 k₀ 64 N' R (W k₀) ν₀ (yTensor k₀ R T)
        ≤ 2 * ((64 - 1) * N' / (W k₀) : ℝ) * (A1 k₀ R (W k₀) T) ^ k₀
            + 2 ^ (k₀ + 1) * C0s * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2) := hS1'
      _ = 126 * (N' : ℝ) / (W k₀ : ℝ) * (A1 k₀ R (W k₀) T) ^ k₀
            + Cs * (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k₀ + 2) := by rw [hCsdef]; ring
  · exact ratio_core_lower k₀ R T (by omega) hR hTdef hT1 hX hbLo hEA_r hEB_r
  · have hhalf : c * (N' : ℝ) / Real.log N' - c * (N' : ℝ) / (2 * Real.log N')
        = c * (N' : ℝ) / (2 * Real.log N') := by
      field_simp; ring
    linarith [hD0', hhalf.le, hhalf.ge]
  · exact logR_lower N' hN'r2
  · exact herr1'
  · exact herr2'
theorem bounded_gaps_from_level_final
    (hCompat : ∀ k₀ : ℕ, 3072 ≤ k₀ → 300 ≤ Real.log k₀ →
      CompatFrontier k₀ ((k₀ : ℝ) ^ ((1 : ℝ) / 8) / Real.log k₀)) :
    HasLevel (1 / 2) → ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧
      p.Prime ∧ q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ) := by
  intro hLoD
  obtain ⟨c, Nc, hc0, hckey⟩ := primes_in_interval_ge
  set k₀ := max (max 3072 ⌈Real.exp (282175488 / c)⌉₊) ⌈Real.exp 300⌉₊ with hk₀def
  have hk3072 : 3072 ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlogk : (300 : ℝ) ≤ Real.log k₀ := by
    have h1 : Real.exp 300 ≤ (k₀ : ℝ) := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast le_max_right _ _
    have h2 : Real.log (Real.exp 300) ≤ Real.log k₀ := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hdom : (282175488 : ℝ) ≤ c * Real.log k₀ := by
    have hM : (282175488 : ℝ) / c ≤ Real.log k₀ := by
      have h1 : Real.exp (282175488 / c) ≤ (k₀ : ℝ) := by
        refine le_trans (Nat.le_ceil _) ?_
        have : (⌈Real.exp (282175488 / c)⌉₊ : ℝ) ≤ (k₀ : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
        exact this
      have h2 : Real.log (Real.exp (282175488 / c)) ≤ Real.log k₀ :=
        Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have h := mul_le_mul_of_nonneg_left hM hc0.le
    have e : c * (282175488 / c) = 282175488 := by field_simp
    linarith [h, e.le, e.ge]
  refine bounded_gaps_reduces k₀ (fun N => ?_)
  obtain ⟨N', R, ν₀, T, C₀, Cs, hNleN', hNpos, hlogNpos, hA1ge1, hDpi, hcompat,
    hEHres, hS1, hratio, hδlb, hlogR, herr1, herr2⟩ :=
    analyticFrontier_lod k₀ c Nc hLoD hk3072 hlogk hc0 hdom hckey
      (hCompat k₀ hk3072 hlogk) N
  have hδ0 : 0 ≤ c * (N' : ℝ) / Real.log N' - (D₀ k₀ : ℝ) :=
    le_trans (by positivity) hδlb
  refine ⟨N', R, ν₀, yTensor k₀ R T, hNleN', ?_⟩
  exact win_core k₀ N' R ν₀ T c C₀ Cs (by omega) hNpos hlogNpos hc0 hδ0 hA1ge1
    hDpi hcompat hEHres hS1 hratio hδlb hlogR hdom herr1 herr2
end Salt.Maynard
end


theorem part3 : _root_.OMA_H3_H1_prop → OMA.R_mo_48669_c2_R1.H3 := by
  intro h
  exact Salt.Maynard.bounded_gaps_from_level_final (fun k hk hl => h k hk hl)

end OMA_H3_Part3
end

theorem OMA.solution : OMA.R_mo_48669_c2_R1.H3 := by
  apply OMA_H3_Part3.part3
  intro k hk hlog
  filter_upwards [OMA_H3_Part1.part1 k hk hlog, OMA_H3_Part2.part2 k hk hlog] with N hN hN'
  exact fun m => hN' m (hN m)
