import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H3.R1 of step Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H3_R1

open Finset Filter
open scoped BigOperators Topology

variable {Q S T D F : Finset ℕ} {y b s d t f q X : ℕ}

variable {m p n z r A N : ℕ} {v : ℕ → ℕ → ℝ} {w : Finset ℕ → ℕ → ℝ}

-- For the analytic inputs see Harman (2008), Theorem 1.2, and the
-- exceptional-conductor argument of Fan and Pollack, arXiv 2510.14167,
-- Proposition 3.1 and pages 8–9, citing Montgomery on zero density.
-- Here the prime subsets have fixed cardinality. The proof calculates
-- their exact sampling bound and proves the progression upper sieve
-- directly. The sole small exception is independent of the pool Q.

private lemma belongs {p : ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hp : p.Prime) (hd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp hd
  exact (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hdiv ▸ hq

private lemma support_dvd (hS : ∀ q ∈ S, q.Prime) (hd : f ∣ ∏ q ∈ S, q) :
    f ∣ ∏ q ∈ S.filter (fun q => q ∣ f), q := by
  let T := S.filter (fun q => q ∣ f)
  have hc : f.Coprime (∏ q ∈ S \ T, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hq
    exact ((hS q hs).coprime_iff_not_dvd.mpr fun h => hn (mem_filter.mpr ⟨hs,h⟩)).symm
  apply hc.dvd_of_dvd_mul_left
  rw [prod_sdiff (show T ⊆ S from filter_subset _ _)]
  exact hd

private lemma card_products (hQ : ∀ q ∈ Q, q.Prime) :
    ((Q.powersetCard s).image (fun S => ∏ q ∈ S, q)).card = (Q.powersetCard s).card := by
  apply card_image_iff.mpr
  intro S hS T hT he
  have hs := (mem_powersetCard.mp hS).1
  have ht := (mem_powersetCard.mp hT).1
  change (∏ q ∈ S, q) = ∏ q ∈ T, q at he
  ext p
  constructor
  · intro hp
    apply belongs (fun q hq => hQ q (ht hq)) (hQ p (hs hp))
    rw [← he]
    exact dvd_prod_of_mem _ hp
  · intro hp
    apply belongs (fun q hq => hQ q (hs hq)) (hQ p (ht hp))
    rw [he]
    exact dvd_prod_of_mem _ hp

private lemma squarefree_pool (hQ : ∀ q ∈ Q, q.Prime) : Squarefree (∏ q ∈ Q, q) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hmem := belongs hQ hp ((dvd_mul_right p p).trans hd)
  rw [← mul_prod_erase _ _ hmem] at hd
  have hdiv : p ∣ ∏ q ∈ Q.erase p, q := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hm := belongs (S:=Q.erase p) (fun q hq => hQ q (mem_erase.mp hq).2) hp hdiv
  exact notMem_erase p Q hm

-- A complete progression of length p hits precisely one forbidden residue.
private lemma one_hit (hp : p.Prime) (hm : ¬ p ∣ m) (hA : ¬ p ∣ A) (n : ℕ) :
    ∃ i ∈ range p, ∀ j ∈ range p, (p ∣ m*(n+A*j)+1 ↔ i = j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hma : (m:ZMod p)*A ≠ 0 := mul_ne_zero
    (mt (ZMod.natCast_eq_zero_iff m p).mp hm) (mt (ZMod.natCast_eq_zero_iff A p).mp hA)
  let a : ZMod p := -((m:ZMod p)*n+1)/((m:ZMod p)*A)
  refine ⟨a.val, mem_range.mpr (ZMod.val_lt _), ?_⟩
  intro j hj
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have he : ((m:ZMod p)*A)*a = -((m:ZMod p)*n+1) := by
    unfold a
    rw [mul_comm, div_mul_cancel₀ _ hma]
  constructor
  · intro h
    have h' : a = (j:ZMod p) := by
      apply mul_left_cancel₀ hma
      rw [he]
      linear_combination -h
    rw [h',ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
  · rintro rfl
    rw [ZMod.natCast_zmod_val]
    linear_combination he

private lemma local_moments (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hp : p.Prime) (hm : ¬ p ∣ m) (hA : ¬ p ∣ A) (n : ℕ) :
    (∑ j ∈ range p, v p (n+A*j)) = 0 ∧
    (∑ j ∈ range p, v p (n+A*j)^2) ≤ 1 := by
  obtain ⟨i,hi,hit⟩ := one_hit hp hm hA n
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hsum : (∑ j ∈ range p, v p (n+A*j)) = 0 := by
    calc
      _ = ∑ j ∈ range p, (1/(p:ℝ) - if i = j then 1 else 0) := by
        refine sum_congr rfl (fun j hj => ?_)
        simp only [hv,hit j hj]
      _ = 0 := by
        rw [sum_sub_distrib,sum_ite_eq, if_pos hi,sum_const,card_range,nsmul_eq_mul]
        field_simp
        ring
  refine ⟨hsum,?_⟩
  calc
    _ = ∑ j ∈ range p,
        ((2/(p:ℝ)-1)*v p (n+A*j)+(1/(p:ℝ)-1/(p:ℝ)^2)) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [hv]
      split <;> ring
    _ ≤ 1 := by
      rw [sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,zero_add,sum_const,card_range,
        nsmul_eq_mul]
      field_simp
      nlinarith

private lemma block_split (F : ℕ → ℝ) (n A p : ℕ) :
    ∑ i ∈ range (A*p), F (n+i) =
      ∑ i ∈ range A, ∑ j ∈ range p, F (n+i+A*j) := by
  rw [sum_comm]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih, sum_range_succ]
    congr 1
    exact sum_congr rfl (fun i _ => congrArg F (by omega))

private lemma unchanged (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n) (hA : ∀ p ∈ S, p ∣ A) (i j : ℕ) :
    w S (i+A*j) = w S i := by
  rw [hw,hw]
  refine prod_congr rfl (fun p hp => ?_)
  have hf : p ∣ m*(A*j) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hA p hp) j) m
  have he : p ∣ m*(i+A*j)+1 ↔ p ∣ m*i+1 := by
    rw [mul_add,add_right_comm]
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd hf,
      add_zero,Nat.mod_mod,← Nat.dvd_iff_mod_eq_zero]
  simp only [hv,he]

private lemma weight_bound (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) : |w S n| ≤ 1 := by
  rw [hw,Finset.abs_prod]
  have h : ∀ p ∈ S, |v p n| ≤ 1 := by
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    have h0 : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
    have h1 : (1:ℝ)/(p:ℝ) ≤ 1 := (div_le_one (by linarith : (0:ℝ) < p)).mpr hp1
    rw [hv,abs_le]
    split <;> constructor <;> linarith
  simpa only [prod_const_one] using prod_le_prod (fun p _ => abs_nonneg (v p n)) h

private lemma full_square (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ m) (n : ℕ) :
    ∑ i ∈ range (∏ p ∈ S, p), w S (n+i)^2 ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [hw]
  | @insert p S hp ih =>
    let A := ∏ r ∈ S, r
    obtain ⟨pr,nd⟩ := hS p (mem_insert_self _ _)
    have sub : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ m := fun r hr => hS r (mem_insert_of_mem hr)
    have hpA : ¬ p ∣ A := fun h => hp (belongs (fun r hr => (sub r hr).1) pr h)
    rw [prod_insert hp, mul_comm]
    rw [block_split (fun k => w (insert p S) k ^ 2) n A p]
    apply le_trans _ (ih sub)
    apply sum_le_sum
    intro i hi
    calc
      _ = ∑ j ∈ range p, v p (n+i+A*j)^2 * w S (n+i)^2 := by
        refine sum_congr rfl (fun j hj => ?_)
        have hz := unchanged (S:=S) (A:=A) hv hw (fun r hr => dvd_prod_of_mem _ hr) (n+i) j
        rw [hw,prod_insert hp,← hw, hz, mul_pow]
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (local_moments hv pr nd hpA (n+i)).2

private lemma full_mixed (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ m) (hT : ∀ p ∈ T, p.Prime)
    (hp : p ∈ S) (ht : p ∉ T) (n : ℕ) :
    ∑ i ∈ range (∏ r ∈ S ∪ T, r), w S (n+i)*w T (n+i) = 0 := by
  let U := S.erase p ∪ T
  let A := ∏ r ∈ U, r
  have hpU : p ∉ U := by simp [U,ht]
  have hU : ∀ r ∈ U, r.Prime := by
    intro r hr
    rcases mem_union.mp hr with hs|hr
    · exact (hS r (mem_erase.mp hs).2).1
    · exact hT r hr
  have hpA : ¬ p ∣ A := fun h => hpU (belongs hU (hS p hp).1 h)
  have e : (∏ r ∈ S ∪ T, r) = A*p := by
    have h : S ∪ T = insert p U := by
      unfold U
      rw [← insert_union, insert_erase hp]
    rw [h, prod_insert hpU, mul_comm]
  rw [e, block_split (fun k => w S k*w T k) n A p]
  apply sum_eq_zero
  intro i hi
  calc
    _ = ∑ j ∈ range p, v p (n+i+A*j) * (w (S.erase p) (n+i)*w T (n+i)) := by
      refine sum_congr rfl (fun j hj => ?_)
      have ha := unchanged (S:=S.erase p) (A:=A) hv hw
        (fun r hr => dvd_prod_of_mem _ (mem_union_left T hr)) (n+i) j
      have hb := unchanged (S:=T) (A:=A) hv hw
        (fun r hr => dvd_prod_of_mem _ (mem_union_right (S.erase p) hr)) (n+i) j
      rw [hb,hw S,← mul_prod_erase S _ hp,← hw,ha, mul_assoc]
    _ = 0 := by
      rw [← Finset.sum_mul,(local_moments hv (hS p hp).1 (hS p hp).2 hpA (n+i)).1,
        zero_mul]

private lemma short_tail (g : ℕ → ℝ) {R : ℝ} (hA : 0 < A) (hR : 0 ≤ R)
    (h : ∀ n, g n ≤ 1)
    (block : ∀ n, (∑ i ∈ range A, g (n+i)) ≤ (A:ℝ)*R) (n N : ℕ) :
    ∑ i ∈ range N, g (n+i) ≤ (N:ℝ)*R + A := by
  induction N using Nat.strong_induction_on generalizing n with
  | h N ih =>
    by_cases hN : N < A
    · have hsum := sum_le_sum (s:=range N) (fun i _ => h (n+i))
      rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hsum
      exact hsum.trans ((Nat.cast_le.mpr hN.le).trans (le_add_of_nonneg_left (by positivity)))
    have ha : A ≤ N := le_of_not_gt hN
    have ht := ih (N-A) (by omega) (n+A)
    have he : (∑ i ∈ range N, g (n+i)) =
        (∑ i ∈ range A, g (n+i)) + ∑ i ∈ range (N-A), g (n+A+i) := by
      have he := sum_range_add (fun i => g (n+i)) A (N-A)
      simpa only [Nat.add_sub_of_le ha,add_assoc] using he
    rw [he]
    rw [Nat.cast_sub ha] at ht
    linarith [block n]

private lemma sum_interval (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Icc 1 N, g i = ∑ i ∈ range N, g (1+i) := by
  have e : Icc 1 N = Ico 1 (N+1) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [e,sum_Ico_eq_sum_range, Nat.add_sub_cancel]

private lemma pair_bound (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n)
    (hsq : Squarefree q) (hsr : Squarefree r)
    (hq : ∀ p ∈ q.primeFactors, ¬ p ∣ m)
    (hr : ∀ p ∈ r.primeFactors, ¬ p ∣ m) (N : ℕ) :
    (∑ k ∈ Icc 1 N, w q.primeFactors k * w r.primeFactors k) ≤
      (if q = r then (N:ℝ)/q else 0) + (q:ℝ)*r := by
  let S := q.primeFactors
  let T := r.primeFactors
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ m :=
    fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,hq p hp⟩
  have hT : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ m :=
    fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,hr p hp⟩
  have qs : ∏ p ∈ S, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have rt : ∏ p ∈ T, p = r := Nat.prod_primeFactors_of_squarefree hsr
  have hpoint (i : ℕ) : w S i * w T i ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (weight_bound hv hw (fun p h => (hS p h).1) _) (abs_nonneg _)
      (weight_bound hv hw (fun p h => (hT p h).1) _)
  rw [sum_interval (fun k => w S k*w T k)]
  by_cases he : q = r
  · rw [if_pos he]
    have est : S = T := congrArg Nat.primeFactors he
    have hq0 : 0 < q := qs ▸ prod_pos (fun p hp => (hS p hp).1.pos)
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
    have block (n : ℕ) : ∑ i ∈ range q, w S (n+i)*w T (n+i) ≤ (q:ℝ)*(1/(q:ℝ)) := by
      rw [← est, mul_one_div,div_self (by positivity : (q:ℝ) ≠ 0)]
      simpa only [qs,sq] using full_square hv hw hS n
    apply (short_tail _ hq0 (by positivity) hpoint block 1 N).trans
    rw [mul_one_div,← he]
    exact add_le_add_right (le_mul_of_one_le_right (by positivity) hq1) _
  · rw [if_neg he]
    let A := ∏ p ∈ S ∪ T, p
    have hA : 0 < A := by
      refine prod_pos fun p hp => ?_
      rcases mem_union.mp hp with hp|hp
      · exact (hS p hp).1.pos
      · exact (hT p hp).1.pos
    have hab : A ≤ q*r := by
      have hi : 0 < ∏ p ∈ S ∩ T, p :=
        prod_pos (fun p hp => (hS p (mem_inter.mp hp).1).1.pos)
      apply (Nat.le_mul_of_pos_right A hi).trans
      exact (prod_union_inter (s₁:=S) (s₂:=T) (f:=fun p => p)).trans_le (by rw [qs,rt])
    have block (n : ℕ) : ∑ i ∈ range A, w S (n+i)*w T (n+i) ≤ (A:ℝ)*0 := by
      rw [mul_zero]
      by_cases sub : S ⊆ T
      · have hnot : ¬ T ⊆ S := by
          intro ht
          apply he
          rw [← qs, ← rt, Subset.antisymm sub ht]
        obtain ⟨p,hp,ht⟩ := not_subset.mp hnot
        have h := full_mixed hv hw hT (fun p hp => (hS p hp).1) hp ht n
        rw [union_comm] at h
        simp_rw [mul_comm (w T _) (w S _)] at h
        exact h.le
      · obtain ⟨p,hp,ht⟩ := not_subset.mp sub
        exact (full_mixed hv hw hS (fun p hp => (hT p hp).1) hp ht n).le
    apply (short_tail _ hA le_rfl hpoint block 1 N).trans
    rw [mul_zero,zero_add,zero_add]
    exact_mod_cast hab

private lemma sieve_variance {G : Finset ℕ} (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n) (hz : z^4 ≤ N)
    (hG : ∀ q ∈ G, q ∈ Icc 1 z ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, ¬ p ∣ m) :
    ∑ k ∈ Icc 1 N, (∑ q ∈ G, w q.primeFactors k)^2 ≤
      (N:ℝ)*(∑ q ∈ G, 1/(q:ℝ)) + N := by
  have hc : G.card ≤ z := by
    have h : G ⊆ Icc 1 z := fun q hq => (hG q hq).1
    simpa using card_le_card h
  have e (k : ℕ) : (∑ q ∈ G, w q.primeFactors k)^2 =
      ∑ q ∈ G, ∑ r ∈ G, w q.primeFactors k*w r.primeFactors k := by
    rw [sq,Finset.sum_mul]
    exact sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [e]
  rw [sum_comm]
  have hq' (q : ℕ) (hq : q ∈ G) :
      ∑ k ∈ Icc 1 N, ∑ r ∈ G, w q.primeFactors k*w r.primeFactors k ≤
        (N:ℝ)*(1/q) + G.card*((z:ℝ)*z) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ r ∈ G, ((if q = r then (N:ℝ)/q else 0)+(z:ℝ)*z) := by
        refine sum_le_sum fun r hr => ?_
        apply (pair_bound hv hw (hG q hq).2.1 (hG r hr).2.1
          (hG q hq).2.2 (hG r hr).2.2 N).trans
        have hy := (mem_Icc.mp (hG q hq).1).2
        have hz' := (mem_Icc.mp (hG r hr).1).2
        gcongr
      _ = _ := by rw [sum_add_distrib,sum_ite_eq,if_pos hq,sum_const,nsmul_eq_mul,mul_one_div]
  apply (sum_le_sum hq').trans
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  exact_mod_cast (show G.card*(G.card*(z*z)) ≤ N by
    calc
      _ ≤ z*(z*(z*z)) := by gcongr
      _ = z^4 := by ring
      _ ≤ N := hz)

private lemma weight_at_prime (hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0)
    (hw : ∀ S n, w S n = ∏ p ∈ S, v p n) (hp : (m*n+1).Prime) (hz : z < m*n+1)
    (hq : q ≤ z) (hs : Squarefree q) : w q.primeFactors n = 1/(q:ℝ) := by
  rw [hw]
  calc
    _ = ∏ p ∈ q.primeFactors, (1/(p:ℝ)) := by
      refine prod_congr rfl (fun p h => ?_)
      obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp h
      have hpq := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv
      have hnd : ¬ p ∣ m*n+1 := by
        intro hd
        have he := (Nat.prime_dvd_prime_iff_eq pr hp).mp hd
        omega
      rw [hv, if_neg hnd, sub_zero]
    _ = _ := by
      rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]

private lemma harmonic_multiples {a : ℕ} (ha : 0 < a) (z : ℕ) :
    ∑ n ∈ Icc 1 z, (if a ∣ n then 1/(n:ℝ) else 0) ≤
      (1/(a:ℝ)) * ∑ n ∈ Icc 1 z, 1/(n:ℝ) := by
  have sub : (Icc 1 z).filter (fun n => a ∣ n) ⊆ (Icc 1 z).image (fun j => a*j) := by
    intro n hn
    obtain ⟨hn,⟨j,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h1,hz⟩ := mem_Icc.mp hn
    refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨?_,(Nat.le_mul_of_pos_left j ha).trans hz⟩,rfl⟩
    by_contra! h
    rw [show j = 0 by omega,mul_zero] at h1
    omega
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  rw [sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left ha h),Finset.mul_sum]
  exact sum_le_sum (fun n _ => by rw [Nat.cast_mul,div_mul_div_comm, one_mul])

private lemma harmonic_lower (z : ℕ) :
    Real.log ((z:ℝ)+1) ≤ ∑ n ∈ Icc 1 z, 1/(n:ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have he : Icc 1 (z+1) = insert (z+1) (Icc 1 z) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hn : z+1 ∉ Icc 1 z := by simp
    rw [he,sum_insert hn,Nat.cast_add,Nat.cast_one]
    have ht := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < ((z:ℝ)+1+1)/(z+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
        add_div,div_self (by positivity : (z:ℝ)+1 ≠ 0)] at ht
    linarith

private lemma square_tail (z : ℕ) :
    ∑ p ∈ Icc 2 z, 1/((p:ℝ)*p) ≤ 3/4 := by
  by_cases h : 2 ≤ z
  · suffices h' : ∑ p ∈ Icc 2 z, 1/((p:ℝ)*p) ≤ 3/4 - 1/(z:ℝ) from
      h'.trans (sub_le_self _ (by positivity))
    induction z, h using Nat.le_induction with
    | base => norm_num
    | succ z h ih =>
      have he : Icc 2 (z+1) = insert (z+1) (Icc 2 z) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      have hn : z+1 ∉ Icc 2 z := by simp
      rw [he,sum_insert hn,Nat.cast_add,Nat.cast_one]
      have hp : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
      have hstep : (1:ℝ)/(((z:ℝ)+1)*(z+1)) ≤ 1/z - 1/((z:ℝ)+1) := by
        field_simp
        linarith
      linarith
  · rw [Icc_eq_empty_of_lt (by omega : z < 2),sum_empty]
    norm_num

private lemma harmonic_mass {G : Finset ℕ} (hy : 2 ≤ y)
    (hQ : ∀ p ∈ Q, y < p) (hsmall : (Q.card:ℝ) ≤ 1/8*y)
    (hG : G = (Icc 1 z).filter (fun q => Squarefree q ∧ ∀ p ∈ Q, ¬ p ∣ q)) :
    Real.log ((z:ℝ)+1) ≤ 8 * ∑ q ∈ G, 1/(q:ℝ) := by
  let H := ∑ q ∈ Icc 1 z, 1/(q:ℝ)
  let w := fun a n : ℕ => if a ∣ n then 1/(n:ℝ) else 0
  let good := fun q : ℕ => Squarefree q ∧ ∀ p ∈ Q, ¬ p ∣ q
  have hw : ∀ a n, 0 ≤ w a n := by
    intro a n
    unfold w
    split <;> positivity
  have hon (a n : ℕ) (h : a ∣ n) : w a n = 1/(n:ℝ) := if_pos h
  have hnon : (0:ℝ) ≤ H := sum_nonneg fun q _ => by positivity
  have cover (n : ℕ) (hn : n ∈ Icc 1 z) :
      1/(n:ℝ) ≤ (if good n then 1/(n:ℝ) else 0) +
        (∑ p ∈ Icc 2 z, w (p*p) n) + ∑ p ∈ Q, w p n := by
    have hs : 0 ≤ ∑ p ∈ Icc 2 z, w (p*p) n := sum_nonneg fun _ _ => hw _ _
    have ht : 0 ≤ ∑ p ∈ Q, w p n := sum_nonneg fun _ _ => hw _ _
    split
    · linarith
    · rename_i h
      rw [zero_add]
      by_cases hsf : Squarefree n
      · have hf : ¬∀ p ∈ Q, ¬ p ∣ n := fun hh => h ⟨hsf,hh⟩
        push Not at hf
        obtain ⟨p,hp,hd⟩ := hf
        apply le_trans _ (le_add_of_nonneg_left hs)
        rw [← hon p n hd]
        exact single_le_sum (f:=fun p => w p n) (fun _ _ => hw _ _) hp
      · rw [Nat.squarefree_iff_prime_squarefree] at hsf
        push Not at hsf
        obtain ⟨p,hp,hd⟩ := hsf
        obtain ⟨hn,hz⟩ := mem_Icc.mp hn
        have hd' : p ∈ Icc 2 z := mem_Icc.mpr ⟨hp.two_le,
          (Nat.le_of_dvd hn ((dvd_mul_right p p).trans hd)).trans hz⟩
        apply le_trans _ (le_add_of_nonneg_right ht)
        rw [← hon (p*p) n hd]
        exact single_le_sum (f:=fun p => w (p*p) n) (fun _ _ => hw _ _) hd'
  have htotal := sum_le_sum cover
  rw [sum_add_distrib,sum_add_distrib,← sum_filter, sum_comm (s:=Icc 1 z) (t:=Icc 2 z),
    sum_comm (s:=Icc 1 z) (t:=Q)] at htotal
  have hsq : (∑ p ∈ Icc 2 z, ∑ n ∈ Icc 1 z, w (p*p) n) ≤ 3/4*H := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (square_tail z) hnon)
    rw [Finset.sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' : 0 < p := by have := (mem_Icc.mp hp).1; omega
    simpa only [Nat.cast_mul] using harmonic_multiples (a:=p*p) (by positivity) z
  have hdy : (∑ p ∈ Q, ∑ n ∈ Icc 1 z, w p n) ≤ 1/8*H := by
    have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have hu : (∑ p ∈ Q, 1/(p:ℝ)) ≤ 1/8 := by
      apply le_trans (b:=(∑ _p ∈ Q, 1/(y:ℝ)))
      · refine sum_le_sum (fun p hp => one_div_le_one_div_of_le hy0 ?_)
        exact_mod_cast (hQ p hp).le
      · rw [sum_const,nsmul_eq_mul,mul_one_div]
        exact (div_le_iff₀ hy0).mpr hsmall
    apply le_trans _ (mul_le_mul_of_nonneg_right hu hnon)
    rw [Finset.sum_mul]
    refine sum_le_sum fun p hp => ?_
    exact harmonic_multiples (a:=p) (by have := hQ p hp; omega) z
  rw [hG]
  dsimp only [good] at htotal
  apply (harmonic_lower z).trans
  unfold H at *
  linarith

private lemma cut_sqrt (hN : 2 ≤ N) (hz : z = N.sqrt.sqrt) :
    1 ≤ z ∧ z^4 ≤ N ∧ Real.log N ≤ 4 * Real.log ((z:ℝ)+1) := by
  have h4 : z^4 ≤ N := by
    rw [hz,show (4:ℕ) = 2*2 by decide, pow_mul,sq,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)).trans (Nat.sqrt_le N)
  have hu : N < (z+1)^4 := by
    rw [hz,show (4:ℕ) = 2*2 by decide,pow_mul,sq,sq]
    have ht := Nat.lt_succ_sqrt N.sqrt
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul ht ht)
  have hz1 : 1 ≤ z := by
    by_contra! h
    rw [show z = 0 by omega] at hu
    norm_num at hu
    omega
  refine ⟨hz1,h4,?_⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht := Real.log_le_log hn (show (N:ℝ) ≤ ((z:ℝ)+1)^4 by exact_mod_cast hu.le)
  rw [Real.log_pow] at ht
  norm_num at ht
  exact ht

-- Elementary upper sieve. The constants suffice even when a prime divides
-- the progression modulus repeatedly. Only the support matters.
private lemma upper_sieve (hy : 2 ≤ y) (hQ : ∀ p ∈ Q, y < p)
    (hsmall : (Q.card:ℝ) ≤ 1/8*y) (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ Q) (hN : 2 ≤ N) :
    (((Icc 1 N).filter (fun j => (m*j+1).Prime)).card:ℝ) * Real.log N ≤ 96*N := by
  let z := N.sqrt.sqrt
  obtain ⟨hz,h4,hlog⟩ := cut_sqrt (z:=z) hN rfl
  let G := (Icc 1 z).filter (fun q => Squarefree q ∧ ∀ p ∈ Q, ¬ p ∣ q)
  let H := ∑ q ∈ G, 1/(q:ℝ)
  let v := fun p n : ℕ => 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0
  let w := fun (S : Finset ℕ) (n : ℕ) => ∏ p ∈ S, v p n
  have hv : ∀ p n, v p n = 1/(p:ℝ) - if p ∣ m*n+1 then 1 else 0 := fun _ _ => rfl
  have hw : ∀ S n, w S n = ∏ p ∈ S, v p n := fun _ _ => rfl
  have hg : ∀ q ∈ G, q ∈ Icc 1 z ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, ¬ p ∣ m := by
    intro q hq
    obtain ⟨hi,hsq,ha⟩ := mem_filter.mp hq
    refine ⟨hi,hsq,?_⟩
    intro p hp hd
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact ha p (hs p pr hd) dv
  have hmass : Real.log ((z:ℝ)+1) ≤ 8*H := harmonic_mass hy hQ hsmall rfl
  have h1 : 1 ≤ H := by
    have hone : 1 ∈ G := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩,squarefree_one,?_⟩
      intro p hp h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      have := hQ p hp
      omega
    simpa [H] using single_le_sum (f:=fun q : ℕ => 1/(q:ℝ)) (fun q _ => by positivity) hone
  have hH : H ≤ z := by
    have sub : G ⊆ Icc 1 z := filter_subset _ _
    calc
      _ ≤ ∑ _q ∈ G, (1:ℝ) := by
        apply sum_le_sum
        intro q hq
        have hlo : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp (sub hq)).1
        exact (div_le_one (by linarith : 0 < (q:ℝ))).mpr hlo
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show G.card ≤ z by simpa using card_le_card sub)
  have herr : (z:ℝ)*H^2 ≤ N := by
    have h0 : 0 ≤ H := by linarith
    calc
      _ ≤ (z:ℝ)*(z:ℝ)^2 := by gcongr
      _ = (z:ℝ)^3 := by ring
      _ ≤ (z:ℝ)^4 := by
        exact pow_le_pow_right₀ (by exact_mod_cast hz) (by decide)
      _ ≤ _ := by exact_mod_cast h4
  have major (k : ℕ) (_ : k ∈ Icc 1 N) :
      (if (m*k+1).Prime then H^2 else 0) ≤ (if k ≤ z then H^2 else 0) +
        (∑ q ∈ G, w q.primeFactors k)^2 := by
    split
    · rename_i hp
      split
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · rename_i hk
        have hval : z < m*k+1 := by have := Nat.le_mul_of_pos_left k hm; omega
        rw [zero_add]
        have he : ∑ q ∈ G, w q.primeFactors k = H :=
          sum_congr rfl (fun q hq => weight_at_prime hv hw hp hval
            (mem_Icc.mp (hg q hq).1).2 (hg q hq).2.1)
        rw [he]
    · exact add_nonneg (by split <;> positivity) (sq_nonneg _)
  have hsum := sum_le_sum major
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at hsum
  have hcut : ((Icc 1 N).filter (fun k => k ≤ z)).card ≤ z := by
    have sub : (Icc 1 N).filter (fun k => k ≤ z) ⊆ Icc 1 z := by
      intro k hk
      obtain ⟨hi,hz⟩ := mem_filter.mp hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hz⟩
    simpa using card_le_card sub
  have hcut' := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr hcut) (sq_nonneg H)).trans herr
  have hx := hsum.trans (add_le_add hcut' (sieve_variance hv hw h4 hg))
  let P := ((Icc 1 N).filter (fun k => (m*k+1).Prime)).card
  change (P:ℝ)*H^2 ≤ N + (N*H + N) at hx
  have hmain : (P:ℝ)*H ≤ 3*N := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < H)
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) N)]
  have hlog' : Real.log N ≤ 32*H := by linarith
  change (P:ℝ)*Real.log N ≤ 96*N
  linarith [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α:=ℝ) P)]

-- Under sampling without replacement, forcing t specified primes costs
-- at least a factor 2^t when the sample size is at most half the pool.
private lemma choose_ratio {n : ℕ} (hn : 2*s ≤ n) (ht : t ≤ s) :
    2^t * (n-t).choose (s-t) ≤ n.choose s := by
  induction t generalizing n s with
  | zero => simp
  | succ t ih =>
    obtain _ | s := s
    · omega
    obtain _ | n := n
    · omega
    have h := ih (n:=n) (s:=s) (by omega) (by omega)
    have h' : n.choose s ≤ n.choose (s+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ,
       mul_right_comm, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega

private lemma count_forced (hn : 2*s ≤ Q.card) (ht : T ⊆ Q) :
    2^T.card * ((Q.powersetCard s).filter (fun S => T ⊆ S)).card ≤
      (Q.powersetCard s).card := by
  by_cases small : T.card ≤ s
  · have bound : ((Q.powersetCard s).filter (fun S => T ⊆ S)).card ≤
        ((Q \ T).powersetCard (s-T.card)).card := by
      refine card_le_card_of_injOn (fun S => S \ T) ?_ ?_
      · intro S hS
        obtain ⟨hS,hT⟩ := mem_filter.mp hS
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff sub (Subset.refl _),
          by rw [card_sdiff_of_subset hT,sz]⟩
      · intro S hS S' hS' he
        have hT := (mem_filter.mp hS).2
        have hT' := (mem_filter.mp hS').2
        change S \ T = S' \ T at he
        rw [← sdiff_union_of_subset hT, he, sdiff_union_of_subset hT']
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [card_powersetCard, card_sdiff_of_subset ht, card_powersetCard]
    exact choose_ratio hn small
  · have he : (Q.powersetCard s).filter (fun S => T ⊆ S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hs,hts⟩ := mem_filter.mp hs
      exact small ((card_le_card hts).trans_eq (mem_powersetCard.mp hs).2)
    simp [he]

private lemma subset_product_dvd (h : S ⊆ Q) : (∏ q ∈ S, q) ∣ (∏ q ∈ Q, q) := by
  rw [← prod_sdiff (f:=fun q => q) h]
  exact dvd_mul_left _ _

private lemma forbidden_weight (hy : 2 ≤ y) (hn : 2*s ≤ Q.card)
    (hQ : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2*y)
    (hD : D = (Q.powersetCard s).image (fun S => ∏ q ∈ S, q))
    (hf : (2*y)^t ≤ f) :
    2^t * (D.filter (fun d => f ∣ d)).card ≤ D.card := by
  let T := Q.filter (fun q => q ∣ f)
  have ht : T ⊆ Q := filter_subset _ _
  have primes : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hsub : D.filter (fun d => f ∣ d) ⊆
      ((Q.powersetCard s).filter (fun S => T ⊆ S)).image (fun S => ∏ q ∈ S, q) := by
    intro d hd
    obtain ⟨hd,hf'⟩ := mem_filter.mp hd
    rw [hD] at hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    have sub := (mem_powersetCard.mp hS).1
    refine mem_image.mpr ⟨S,mem_filter.mpr ⟨hS,?_⟩,rfl⟩
    intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    exact belongs (fun r hr => primes r (sub hr)) (primes q hq) (hdq.trans hf')
  by_cases h : f ∣ ∏ q ∈ Q, q
  · have hpos : 0 < ∏ q ∈ T, q := prod_pos (fun q hq => (primes q (ht hq)).pos)
    have hcard : t ≤ T.card := by
      apply (Nat.pow_le_pow_iff_right (show 1 < 2*y by omega)).mp
      refine hf.trans ((Nat.le_of_dvd hpos (support_dvd primes h)).trans ?_)
      simpa only [prod_const] using
        (prod_le_prod' (s:=T) (f:=fun q => q) (g:=fun _ => 2*y)
          (fun q hq => (hQ q (ht hq)).2.2))
    have le := (card_le_card hsub).trans card_image_le
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hcard) le).trans
    rw [hD,card_products primes]
    exact count_forced hn ht
  · have he : D.filter (fun d => f ∣ d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hd,hf'⟩ := mem_filter.mp hd
      rw [hD] at hd
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
      exact h (hf'.trans (subset_product_dvd (mem_powersetCard.mp hS).1))
    simp [he]

private lemma keep_half (hsize : 2*F.card ≤ 2^t)
    (hbad : ∀ f ∈ F, 2^t * (D.filter (fun d => f ∣ d)).card ≤ D.card) :
    ∃ G ⊆ D, D.card ≤ 2*G.card ∧ ∀ d ∈ G, ∀ f ∈ F, ¬ f ∣ d := by
  let B := F.biUnion fun f => D.filter (fun d => f ∣ d)
  have h : 2^t * B.card ≤ F.card * D.card := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [Finset.mul_sum]
    simpa only [sum_const, smul_eq_mul] using sum_le_sum hbad
  have small : 2 * B.card ≤ D.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^t by positivity)
    calc
      _ = 2*(2^t*B.card) := by ring
      _ ≤ 2*(F.card*D.card) := Nat.mul_le_mul_left _ h
      _ = 2*F.card*D.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
  refine ⟨D \ B,sdiff_subset,?_,?_⟩
  · have sub : B ⊆ D := by
      intro d hd
      obtain ⟨f,_,hdf⟩ := mem_biUnion.mp hd
      exact (mem_filter.mp hdf).1
    rw [card_sdiff_of_subset sub]
    omega
  · intro d hd f hf hfd
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact hn (mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hd,hfd⟩⟩)

private lemma dyadic_card (hQ : ∀ q ∈ Q, y < q ∧ q ≤ 2*y) : Q.card ≤ y := by
  have sub : Q ⊆ Ioc y (2*y) := fun q hq => mem_Ioc.mpr (hQ q hq)
  have hm := card_le_card sub
  rw [Nat.card_Ioc] at hm
  omega

private lemma sizes_of_product (hQ : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2*y)
    (hD : D = (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)) (hd : d ∈ D) :
    D.card ≤ d ∧ d ≤ (2*y)^s ∧ d ∣ ∏ q ∈ Q, q ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q) := by
  rw [hD] at hd
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
  obtain ⟨sub,hs⟩ := mem_powersetCard.mp hS
  have lower : y^s ≤ ∏ q ∈ S, q := by
    rw [← hs,← Finset.prod_const]
    exact prod_le_prod' fun q hq => (hQ q (sub hq)).2.1.le
  have upper : (∏ q ∈ S, q) ≤ (2*y)^s := by
    rw [← hs,← Finset.prod_const]
    exact prod_le_prod' fun q hq => (hQ q (sub hq)).2.2
  refine ⟨?_,upper,subset_product_dvd sub,?_⟩
  · rw [hD,card_products (fun p hp => (hQ p hp).1),card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (dyadic_card (fun q hq => (hQ q hq).2)) s).trans lower)
  · intro p hp hd
    exact sub (belongs (fun q hq => (hQ q (sub hq)).1) hp hd)

private lemma half_sample (hy : 8 ≤ y) (hb : 2 ≤ b)
    (hD : D = (Q.powersetCard s).image (fun S => ∏ q ∈ S, q))
    (hsize : (b : ℝ) ^ (0.33 : ℝ) ≤ (D.card : ℝ))
    (hlevel : (2*y : ℝ)^s ≤ (b : ℝ) ^ (0.473595 : ℝ)) :
    2*s ≤ Q.card := by
  by_contra! small
  have hcard : D.card ≤ 2^Q.card := by
    rw [hD]
    apply card_image_le.trans
    rw [card_powersetCard]
    exact Nat.choose_le_two_pow _ _
  have hnat : D.card^2 ≤ (2*y)^s := by
    calc
      _ ≤ (2^(2*s))^2 := Nat.pow_le_pow_left (hcard.trans
        (Nat.pow_le_pow_right (by decide) small.le)) 2
      _ = 16^s := by rw [← pow_mul,mul_right_comm, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hreal : (D.card:ℝ)^2 ≤ (2*y:ℝ)^s := by exact_mod_cast hnat
  have hsq := (pow_le_pow_left₀ (by positivity) hsize 2).trans (hreal.trans hlevel)
  rw [← Real.rpow_mul_natCast (by positivity)] at hsq
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  exact (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hb' (by norm_num :
    (0.473595:ℝ) < 0.33 * ((2:ℕ):ℝ)))) hsq

private lemma quotient_size :
    ∀ᶠ b : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.log (b:ℝ)^4 →
      let X := ⌊(b:ℝ) ^ (0.526405 : ℝ)⌋₊
      2 ≤ X/q ∧ (0.2:ℝ)*Real.log (b:ℝ) ≤ Real.log ((X/q:ℕ):ℝ) := by
  have hlogs : ∀ᶠ x : ℝ in atTop, Real.log x ^ 4 ≤ x ^ (0.2 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<0.2)).bound
      (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with x h hx
    have hx0 : 0 ≤ x := by linarith
    have hn := Real.log_nonneg hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity),one_mul] at h
    norm_num at h ⊢
    exact h
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hlogs,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.126405)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4] with b hb hl hb4
  intro q hq hq'
  let X := ⌊(b:ℝ) ^ (0.526405 : ℝ)⌋₊
  have hp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hp0 : (0:ℝ) < b := by linarith
  have hq1 := hq'.trans hl
  change 4 ≤ (b:ℝ) ^ (0.126405:ℝ) at hb4
  have hpow : 4 * (b:ℝ)^(0.2:ℝ) * q ≤ (b:ℝ)^(0.526405:ℝ) := by
    calc
      _ ≤ (b:ℝ)^(0.126405:ℝ) * (b:ℝ)^(0.2:ℝ) * (b:ℝ)^(0.2:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hp0,← Real.rpow_add hp0]; norm_num
  have ht : (X:ℝ) < (((X/q:ℕ):ℝ)+1)*q := by
    exact_mod_cast (Nat.lt_mul_div_succ X hq).trans_eq (mul_comm _ _)
  have hf : (b:ℝ)^(0.526405:ℝ) < (X:ℝ)+1 := Nat.lt_floor_add_one _
  have hmain : (b:ℝ) ^ (0.2:ℝ) ≤ ((X/q:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ hq0
    have hq2 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hq3 : (q:ℝ) ≤ (b:ℝ)^(0.2:ℝ)*q := le_mul_of_one_le_left hq0.le (hq2.trans hq1)
    linarith
  have h2 : (1:ℝ) < ((X/q:ℕ):ℝ) :=
    lt_of_lt_of_le (Real.one_lt_rpow hp (by norm_num : (0:ℝ)<0.2)) hmain
  refine ⟨by exact_mod_cast h2,?_⟩
  rw [← Real.log_rpow hp0]
  exact Real.log_le_log (by positivity) hmain

private lemma pool_sparse {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2*y) → (Q.card:ℝ) ≤ δ*(y:ℝ) := by
  let u := fun y : ℕ => ((2*y:ℕ):ℝ)
  have hu : Tendsto u atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by omega) tendsto_id
  let C := Real.log 4 + 1
  filter_upwards [hu.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop (2*C/δ),
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1] with y hπ hlog hpos
  intro Q hQ
  have hc : Q.card ≤ (2*y).primeCounting := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    refine card_le_card fun q hq => mem_filter.mpr ⟨mem_range.mpr ?_,(hQ q hq).1⟩
    exact Nat.lt_succ_of_le (hQ q hq).2.2
  have hc' : (Q.card:ℝ) ≤ ((2*y:ℕ).primeCounting:ℝ) := by exact_mod_cast hc
  change 2*C/δ ≤ Real.log (u y) at hlog
  change (1:ℝ) ≤ Real.log (u y) at hpos
  change (⌊u y⌋₊.primeCounting:ℝ) ≤ C*u y / Real.log (u y) at hπ
  rw [show ⌊u y⌋₊ = 2*y by exact Nat.floor_natCast _] at hπ
  apply (hc'.trans hπ).trans
  apply (div_le_iff₀ (by linarith : 0 < Real.log (u y))).mpr
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlog) (Nat.cast_nonneg (α:=ℝ) y)
  rw [show u y = 2*(y:ℝ) by simp [u]] at *
  linarith

-- A non-coprime k is q*j. This count includes q even if q already divides d.
private lemma cover_progression (hQ : ∀ q ∈ Q, q.Prime) (d X : ℕ) :
    ((Icc 1 X).filter (fun k => (d*k+1).Prime)).card ≤
      ((Icc 1 X).filter
        (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d*k+1).Prime)).card +
      ∑ q ∈ Q, ((Icc 1 (X/q)).filter (fun j => (d*q*j+1).Prime)).card := by
  let good := (Icc 1 X).filter (fun k =>
    Nat.Coprime k (∏ q ∈ Q, q) ∧ (d*k+1).Prime)
  let P := fun q => (Icc 1 (X/q)).filter (fun j => (d*q*j+1).Prime)
  let bad := fun q => (P q).image (fun j => q*j)
  have cover : (Icc 1 X).filter (fun k => (d*k+1).Prime) ⊆ good ∪ Q.biUnion bad := by
    intro k hk
    obtain ⟨hi,hprime⟩ := mem_filter.mp hk
    by_cases h : Nat.Coprime k (∏ q ∈ Q, q)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h,hprime⟩)
    rw [Nat.coprime_prod_right_iff] at h
    push Not at h
    obtain ⟨q,hq,hn⟩ := h
    have div : q ∣ k := by
      by_contra hc
      exact hn ((hQ q hq).coprime_iff_not_dvd.mpr hc).symm
    obtain ⟨j,rfl⟩ := div
    refine mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨j,?_,rfl⟩⟩)
    obtain ⟨lo,hu⟩ := mem_Icc.mp hi
    apply mem_filter.mpr
    rw [mul_assoc]
    refine ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le (hQ q hq).pos).mpr
      ((mul_comm j q).trans_le hu)⟩,hprime⟩
    by_contra! hj
    rw [show j = 0 by omega, mul_zero] at lo
    omega
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)) _

private lemma lost_pairs (hy : 2 ≤ y) (hb : 2 ≤ b) (hd : 0 < d)
    (hQ : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2*y)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q)
    (hsparse : (Q.card:ℝ) ≤ 1/8*y)
    (hcut : ∀ q ∈ Q, 2 ≤ X/q ∧ (0.2:ℝ)*Real.log b ≤ Real.log ((X/q:ℕ):ℝ))
    {c : ℝ} (hδ : (Q.card:ℝ) ≤ c/960*y)
    (hmain : c * X / Real.log b ≤ (((Icc 1 X).filter (fun k => (d*k+1).Prime)).card:ℝ)) :
    (c/2)*X / Real.log b ≤ (((Icc 1 X).filter
      (fun k => k.Coprime (∏ q ∈ Q, q) ∧ (d*k+1).Prime)).card:ℝ) := by
  have hby : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hlog := Real.log_pos (show (1:ℝ) < b by exact_mod_cast (show 1 < b by omega))
  let P := fun q => ((Icc 1 (X/q)).filter (fun j => (d*q*j+1).Prime)).card
  have one (q : ℕ) (hq : q ∈ Q) :
      (P q:ℝ) * (y * Real.log b) ≤ 480 * X := by
    have hp := (hQ q hq).1
    have hmul : ∀ p : ℕ, p.Prime → p ∣ d*q → p ∈ Q := by
      intro p hpr hdiv
      rcases (hpr.dvd_mul.mp hdiv) with h|h
      · exact hs p hpr h
      · rwa [(Nat.prime_dvd_prime_iff_eq hpr hp).mp h]
    have hq0 := hp.pos
    have ha := upper_sieve hy (fun p h => (hQ p h).2.1) hsparse
      (Nat.mul_pos hd hq0) hmul (hcut q hq).1
    have hx : ((X/q:ℕ):ℝ)*y ≤ X := by
      exact_mod_cast (Nat.mul_le_mul_left (X/q) (hQ q hq).2.1.le).trans (Nat.div_mul_le_self X q)
    have hl := mul_le_mul_of_nonneg_left (hcut q hq).2 (Nat.cast_nonneg (α:=ℝ) (P q))
    have had : (P q:ℝ)*(0.2*Real.log b) ≤ 96*((X/q:ℕ):ℝ) := hl.trans ha
    linarith [mul_le_mul_of_nonneg_right had hby.le]
  have total := sum_le_sum one
  rw [← Finset.sum_mul,sum_const,nsmul_eq_mul] at total
  have hbad : (∑ q ∈ Q, (P q:ℝ))*Real.log b ≤ (c/2)*X := by
    apply le_of_mul_le_mul_right _ hby
    linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) X)]
  have cover := Nat.cast_le (α:=ℝ) |>.mpr (cover_progression (fun p hp => (hQ p hp).1) d X)
  rw [Nat.cast_add,Nat.cast_sum] at cover
  have he := (div_le_iff₀ hlog).mp (hmain.trans cover)
  rw [add_mul] at he
  apply (div_le_iff₀ hlog).mpr
  unfold P at hbad
  linarith

private lemma window_size {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∀ᶠ b : ℕ in atTop, (K:ℝ) ≤ (b:ℝ) ^ (0.33:ℝ) ∧
      Real.log (b:ℝ)^4 < ((b:ℝ)^(0.33:ℝ))^δ ∧
      (b:ℝ)^(0.5264:ℝ) ≤ (⌊(b:ℝ)^(0.526405:ℝ)⌋₊:ℝ) := by
  have hs : ∀ᶠ x : ℝ in atTop, Real.log x^4 < (x^(0.33:ℝ))^δ := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 4
      (show 0 < (0.33:ℝ)*δ by positivity)).bound (by norm_num : (0:ℝ)<1/2),
      eventually_ge_atTop 2] with x h hx
    have hx0 : 0 < x := by linarith
    have hn := Real.log_nonneg (show 1 ≤ x by linarith)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at h
    rw [← Real.rpow_mul hx0.le]
    have ht : 0 < x^((0.33:ℝ)*δ) := by positivity
    norm_num at h ht ⊢
    linarith
  apply tendsto_natCast_atTop_atTop.eventually
    (p:=fun x : ℝ => (K:ℝ) ≤ x^(0.33:ℝ) ∧ Real.log x^4 < (x^(0.33:ℝ))^δ ∧
      x^(0.5264:ℝ) ≤ (⌊x^(0.526405:ℝ)⌋₊:ℝ))
  filter_upwards [hs,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.33)).eventually_ge_atTop K,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.000005)).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with x hsm hk hg hx
  refine ⟨hk,hsm,?_⟩
  have hp : 0 < x := by linarith
  have he : x^(0.5264:ℝ)*2 ≤ x^(0.526405:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ x^(0.5264:ℝ))
    rw [← Real.rpow_add hp] at hl
    norm_num at hl ⊢
    exact hl
  have h1 := Real.one_le_rpow (show 1 ≤ x by linarith) (by norm_num : (0:ℝ)≤0.5264)
  linarith [Nat.lt_floor_add_one (x^(0.526405:ℝ))]

private lemma progress_range (hb : 2 ≤ b)
    (hd : (b:ℝ)^(0.33:ℝ) ≤ d) (hu : (d:ℝ) ≤ (b:ℝ)^(0.473595:ℝ))
    (hX : X = ⌊(b:ℝ)^(0.526405:ℝ)⌋₊)
    (hlo : (b:ℝ)^(0.5264:ℝ) ≤ X) :
    2 ≤ d ∧ 2 ≤ X ∧ d ≤ b ∧ (d:ℝ) < ((d:ℝ)*X)^(0.4736:ℝ) ∧
      0 < Real.log ((d:ℝ)*X) ∧ Real.log ((d:ℝ)*X) ≤ Real.log b ∧
      Real.log (b:ℝ) ≤ 4*Real.log d := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0:ℝ) < b := by linarith
  have hd1 : (1:ℝ) < d :=
    (Real.one_lt_rpow hb1 (by norm_num : (0:ℝ)<0.33)).trans_le hd
  have hx1 : (1:ℝ) < X :=
    (Real.one_lt_rpow hb1 (by norm_num : (0:ℝ)<0.5264)).trans_le hlo
  have hd0 : (0:ℝ) < d := by linarith
  have hx0 : (0:ℝ) < X := by linarith
  have hxh : (X:ℝ) ≤ (b:ℝ)^(0.526405:ℝ) := hX ▸ Nat.floor_le (by positivity)
  have h1 := Real.log_le_log (by positivity) hd
  have h2 := Real.log_le_log hd0 hu
  have h3 := Real.log_le_log (by positivity) hlo
  have h4 := Real.log_le_log hx0 hxh
  rw [Real.log_rpow hb0] at h1 h2 h3 h4
  have hp := Real.log_pos hb1
  have hd' := Real.log_pos hd1
  have hx' := Real.log_pos hx1
  have hb' : (d:ℝ) ≤ b := (Real.log_le_log_iff hd0 hb0).mp (by linarith)
  refine ⟨by exact_mod_cast hd1,by exact_mod_cast hx1,by exact_mod_cast hb',?_,?_,?_,?_⟩
  · apply (Real.log_lt_log_iff hd0 (by positivity)).mp
    rw [Real.log_rpow (by positivity),Real.log_mul hd0.ne' hx0.ne']
    linarith
  · rw [Real.log_mul hd0.ne' hx0.ne']
    linarith
  · rw [Real.log_mul hd0.ne' hx0.ne']
    linarith
  · linarith

private lemma strip_compare {η : ℝ} (hη : 0 < η)
    (hd : 2 ≤ d) (hdb : d ≤ b) (hs : Real.log b ≤ 4*Real.log d) :
    1-4/(Real.log b)^(0.75:ℝ) ≤ 1-1/(Real.log d)^(0.75:ℝ) ∧
    Real.exp (η*(Real.log d)^(0.75:ℝ)) ≤ Real.exp (η*(Real.log b)^(0.75:ℝ)) := by
  have hd1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hl := Real.log_pos hd1
  have hu := Real.log_le_log (show 0 < (d:ℝ) by linarith)
    (show (d:ℝ) ≤ b by exact_mod_cast hdb)
  have hb : 0 < Real.log b := hl.trans_le hu
  constructor
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (4*Real.log d)^(0.75:ℝ) := Real.rpow_le_rpow hb.le hs (by norm_num)
      _ = (4:ℝ)^(0.75:ℝ)*(Real.log d)^(0.75:ℝ) :=
        Real.mul_rpow (by norm_num) hl.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
          (by norm_num : (0.75:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hl.le hu (by norm_num)) hη.le)

private lemma sparse_scale {η C : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∃ t : ℕ,
      2 * Real.exp (C*(Real.log b)^(0.25:ℝ)) ≤ (2:ℝ)^t ∧
      (Real.log b^4)^t ≤ Real.exp (η*(Real.log b)^(0.75:ℝ)) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h : ∀ᶠ L : ℝ in atTop, ∃ t : ℕ,
      2 * Real.exp (C*L^(0.25:ℝ)) ≤ (2:ℝ)^t ∧
      (L^4)^t ≤ Real.exp (η*L^(0.75:ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, (tendsto_rpow_atTop
      (by norm_num : (0:ℝ)<0.25)).eventually_ge_atTop 4,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.25)).eventually_ge_atTop
        (2*C/Real.log 2),
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<0.25)).bound
        (show 0 < η/4 by positivity)] with L hL hu hc hl
    let u := L^(0.25:ℝ)
    let t := ⌊u^2⌋₊
    have hL0 : 0 < L := by linarith
    have hlog := Real.log_pos (show 1 < L by linarith)
    change 4 ≤ u at hu
    change 2*C/Real.log 2 ≤ u at hc
    have hu0 : 0 < u := by linarith
    have htl : u^2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
    have htu : (t:ℝ) ≤ u^2 := Nat.floor_le (by positivity)
    refine ⟨t,?_,?_⟩
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp,Real.log_pow]
      have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hc) hu0.le
      have hh : u^2/2+1 ≤ (t:ℝ) := by nlinarith
      have hhh := mul_le_mul_of_nonneg_right hh h2.le
      change Real.log 2 + C*u ≤ (t:ℝ)*Real.log 2
      linarith
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_exp,Real.log_pow,Real.log_pow]
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hu0] at hl
      have hstep : 4*Real.log L ≤ η*u := by
        change Real.log L ≤ η/4*u at hl
        linarith
      have he : u^2*u = L^(0.75:ℝ) := by
        unfold u
        rw [← Real.rpow_mul_natCast hL0.le,← Real.rpow_add hL0]
        norm_num
      rw [← he]
      push_cast
      calc
        _ ≤ u^2*(η*u) := mul_le_mul htu hstep (by positivity) (by positivity)
        _ = _ := by ring
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h

private lemma large_exceptions {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : ∀ᶠ b : ℕ in atTop,
      ∃ e : ℕ, 1 < e ∧ ∀ (f : ℕ) [NeZero f],
        Squarefree f → (f:ℝ) < Real.exp (η*(Real.log b)^(0.75:ℝ)) → f ≠ e →
        ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ z : ℂ, z.re < 1 →
          1-4/(Real.log b)^(0.75:ℝ) < z.re →
          |z.im| ≤ Real.exp (η*(Real.log b)^(0.75:ℝ)) → χ.LFunction z ≠ 0)
    (hl : ∀ᶠ b : ℕ in atTop,
      ∃ F : Finset ℕ, (F.card:ℝ) ≤ Real.exp (C*(Real.log b)^(0.25:ℝ)) ∧
        ∀ (f : ℕ) [NeZero f], Squarefree f → f ≤ b → f ∉ F →
        ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ z : ℂ, z.re < 1 →
          1-4/(Real.log b)^(0.75:ℝ) < z.re →
          |z.im| ≤ Real.exp ((Real.log b)^(0.75:ℝ)) → χ.LFunction z ≠ 0) :
    ∀ᶠ b : ℕ in atTop, ∃ (e t : ℕ) (F : Finset ℕ),
      1 < e ∧ 2*F.card ≤ 2^t ∧ (∀ f ∈ F, (Real.log b^4)^t ≤ (f:ℝ)) ∧
      ∀ d : ℕ, Squarefree d → 2 ≤ d → d ≤ b → Real.log b ≤ 4*Real.log d →
        ¬ e ∣ d → (∀ f ∈ F, ¬ f ∣ d) →
        ∀ (f : ℕ) [NeZero f], f ∣ d → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
        ∀ z : ℂ, z ≠ 1 → 1-1/(Real.log d)^(0.75:ℝ) < z.re →
          |z.im| ≤ Real.exp (η*(Real.log d)^(0.75:ℝ)) → χ.LFunction z ≠ 0 := by
  filter_upwards [hs,hl,sparse_scale (C:=C) hη, eventually_ge_atTop 2] with b hs' hl' ht hb
  obtain ⟨e,he,hs'⟩ := hs'
  obtain ⟨F,hF,hl'⟩ := hl'
  obtain ⟨t,ht,ht'⟩ := ht
  let G := F.filter (fun f : ℕ => Real.exp (η*(Real.log b)^(0.75:ℝ)) ≤ (f:ℝ))
  have hG : (G.card:ℝ) ≤ F.card := by exact_mod_cast (show G.card ≤ F.card from card_filter_le _ _)
  have htG : (2:ℝ)*G.card ≤ 2^t := (mul_le_mul_of_nonneg_left
    (hG.trans hF) (by norm_num : (0:ℝ) ≤ 2)).trans ht
  refine ⟨e,t,G,he,by exact_mod_cast htG,fun f hf => ht'.trans (mem_filter.mp hf).2,?_⟩
  intro d hsq hd hb' hlog he' hg f hf hfd χ hχ z hz hre him
  by_cases hu : z.re < 1
  swap
  · exact χ.LFunction_ne_zero_of_one_le_re (.inr hz) (le_of_not_gt hu)
  have hsf : Squarefree f := hsq.squarefree_of_dvd hfd
  obtain ⟨lo,hi⟩ := strip_compare hη hd hb' hlog
  have hh := him.trans hi
  have hh' := lo.trans_lt hre
  by_cases h : (f:ℝ) < Real.exp (η*(Real.log b)^(0.75:ℝ))
  · exact hs' f hsf h (fun heq => he' (heq ▸ hfd)) χ hχ z hu hh' hh
  · have hf' : f ∉ F := fun hf => hg f (mem_filter.mpr ⟨hf,le_of_not_gt h⟩) hfd
    have hb0 := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast (show 1 ≤ b by omega))
    apply hl' f hsf ((Nat.le_of_dvd (by omega) hfd).trans hb') hf' χ hχ z hu hh'
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity) hη1))

private lemma turn_sum {G : Finset ℕ} (P : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (hb : 2 ≤ b) (hP : ∀ d, 0 ≤ P d)
    (hsub : G ⊆ D) (hhalf : D.card ≤ 2 * G.card)
    (he : ∀ d ∈ G, (c/2)*X/Real.log b ≤ P d) :
    c/4*D.card*X/Real.log b ≤ ∑ d ∈ D, P d := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hP d))
  apply le_trans _ (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul]
  have hl := Real.log_pos (show (1:ℝ) < b by exact_mod_cast (show 1 < b by omega))
  have hcard : (D.card:ℝ) ≤ 2 * G.card := by exact_mod_cast hhalf
  calc
    _ ≤ c/4*(2*(G.card:ℝ))*X/Real.log b := by gcongr
    _ = _ := by ring

-- Harman, Watt's mean value theorem and Carmichael numbers, Thm 1.2,
-- in the case of residue 1 and endpoint dX. We use d in place of φ(d).
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ d X : ℕ, 2 ≤ d → K ≤ d → 2 ≤ X → Squarefree d →
      (d:ℝ) < ((d:ℝ)*X)^(0.4736:ℝ) →
      (∀ p : ℕ, p.Prime → p ∣ d → (p:ℝ) < (d:ℝ)^δ) →
      (∀ (f : ℕ) [NeZero f], f ∣ d → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
        ∀ z : ℂ, z ≠ 1 → 1-1/(Real.log d)^(0.75:ℝ) < z.re →
          |z.im| ≤ Real.exp (η*(Real.log d)^(0.75:ℝ)) → χ.LFunction z ≠ 0) →
      c * X / Real.log ((d:ℝ)*X) ≤
        (((Icc 1 X).filter (fun k => (d*k+1).Prime)).card:ℝ)

-- Small conductors in the Landau–Page region, allowing one exception.
def H2 : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ b : ℕ in atTop,
    ∃ e : ℕ, 1 < e ∧ ∀ (f : ℕ) [NeZero f],
      Squarefree f → (f:ℝ) < Real.exp (η*(Real.log b)^(0.75:ℝ)) → f ≠ e →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ z : ℂ, z.re < 1 →
        1-4/(Real.log b)^(0.75:ℝ) < z.re →
        |z.im| ≤ Real.exp (η*(Real.log b)^(0.75:ℝ)) → χ.LFunction z ≠ 0

-- Zero density, counting only distinct conductors, at the same real threshold.
def H3 : Prop :=
  ∃ C : ℝ, ∀ᶠ b : ℕ in atTop,
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ Real.exp (C*(Real.log b)^(0.25:ℝ)) ∧
      ∀ (f : ℕ) [NeZero f], Squarefree f → f ≤ b → f ∉ F →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ z : ℂ, z.re < 1 →
        1-4/(Real.log b)^(0.75:ℝ) < z.re →
        |z.im| ≤ Real.exp ((Real.log b)^(0.75:ℝ)) → χ.LFunction z ≠ 0

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2.H3 := by
  intro h₁ h₂ h₃
  obtain ⟨δ,hδ,lower⟩ := h₁
  obtain ⟨η,hη,hη1,small⟩ := h₂
  obtain ⟨C,density⟩ := h₃
  obtain ⟨c,hc,K,hK⟩ := lower η hη
  obtain ⟨B₁,good⟩ := eventually_atTop.mp (large_exceptions hη hη1 small density)
  obtain ⟨B₂,scales⟩ := eventually_atTop.mp ((window_size hδ K).and quotient_size)
  obtain ⟨Y,sparse⟩ := eventually_atTop.mp
    ((pool_sparse (by norm_num : (0:ℝ)<1/8)).and (pool_sparse (show 0 < c/960 by positivity)))
  let e := fun b => if h : B₁ ≤ b then (good b h).choose else 2
  refine ⟨c/4,max 8 Y,max 2 (max B₁ B₂),1,by positivity,by omega,by omega,
    fun b => {e b},?_,?_⟩
  · intro b
    refine ⟨by simp,?_⟩
    intro a ha
    rw [mem_singleton.mp ha]
    unfold e
    split
    · rename_i h
      obtain ⟨t,F,he,_⟩ := (good b h).choose_spec
      exact he
    · decide
  intro y b s Q hy hb _ hQ hall hlog hlevel
  let D := (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)
  let X := ⌊(b:ℝ)^(0.526405:ℝ)⌋₊
  let P := fun d : ℕ => (((Icc 1 X).filter (fun k =>
    k.Coprime (∏ q ∈ Q, q) ∧ (d*k+1).Prime)).card:ℝ)
  change (b:ℝ)^(0.33:ℝ) ≤ D.card → c/4*D.card*X/Real.log b ≤ ∑ d ∈ D, P d
  intro hcard
  have hy8 : 8 ≤ y := by omega
  have hb2 : 2 ≤ b := by omega
  have hb1 : B₁ ≤ b := by omega
  have he : ¬ (good b hb1).choose ∣ ∏ q ∈ Q, q := by
    simpa only [e,dif_pos hb1] using hall (e b) (mem_singleton_self _)
  obtain ⟨t,F,_,hcount,hbig,hzero⟩ := (good b hb1).choose_spec
  obtain ⟨⟨hk,hsm,hX⟩,hquot⟩ := scales b (by omega)
  obtain ⟨hQ1,hQ2⟩ := sparse y (by omega)
  have hratio := half_sample (Q:=Q) hy8 hb2 rfl hcard hlevel
  have hbad (f : ℕ) (hf : f ∈ F) :
      2^t * (D.filter (fun d => f ∣ d)).card ≤ D.card := by
    have hh : (2*(y:ℝ))^t ≤ (f:ℝ) :=
      (pow_le_pow_left₀ (by positivity) hlog t).trans (hbig f hf)
    exact forbidden_weight (by omega : 2 ≤ y) hratio hQ rfl (by exact_mod_cast hh)
  obtain ⟨G,hsub,hhalf,havoid⟩ := keep_half hcount hbad
  apply turn_sum P hc hb2 (fun d => Nat.cast_nonneg _) hsub hhalf
  intro d hd
  obtain ⟨hdlo,hdhi,hdL,hsupp⟩ := sizes_of_product hQ (s:=s) rfl (hsub hd)
  have hd1 : (b:ℝ)^(0.33:ℝ) ≤ d := hcard.trans (by exact_mod_cast hdlo)
  have hd2 : (d:ℝ) ≤ (b:ℝ)^(0.473595:ℝ) :=
    le_trans (by exact_mod_cast hdhi) hlevel
  obtain ⟨hd',hX',hdb,hpower,hpos,hle,hw⟩ :=
    progress_range (X:=X) hb2 hd1 hd2 rfl hX
  have prime_le (p : ℕ) (hp : p ∈ Q) : (p:ℝ) ≤ Real.log b^4 :=
    le_trans (by exact_mod_cast (hQ p hp).2.2) hlog
  have smooth (p : ℕ) (hp : p.Prime) (hdp : p ∣ d) : (p:ℝ) < (d:ℝ)^δ :=
    (prime_le p (hsupp p hp hdp)).trans_lt (hsm.trans_le
      (Real.rpow_le_rpow (by positivity) hd1 hδ.le))
  have hsqd : Squarefree d :=
    (squarefree_pool (fun q hq => (hQ q hq).1)).squarefree_of_dvd hdL
  have hclear := hzero d hsqd hd' hdb hw (fun h => he (h.trans hdL)) (havoid d hd)
  have hk' : K ≤ d := by exact_mod_cast hk.trans hd1
  have hbase := hK d X hd' hk' hX' hsqd hpower smooth hclear
  exact lost_pairs (by omega) hb2 (by omega) hQ hsupp (hQ1 Q hQ)
    (fun q hq => hquot q (hQ q hq).1.pos (prime_le q hq)) (hQ2 Q hQ)
    ((div_le_div_of_nonneg_left (by positivity) hpos hle).trans hbase)

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H3_R1
