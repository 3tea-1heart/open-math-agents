import OMAReductions.R_oeis_a261671_R1_H2_R1

-- Reduction oeis-a261671.R1.H2.R1.H1.R2 of step oeis-a261671.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a261671_R1_H2_R1_H1_R2

open OMA.S_oeis_a261671
open Finset

/-
Accelerating at d = 2x-1 gives the usual parity version T of the
3x-1 map. Five steps send the leased class to 81n+10.

The first estimate is about finite blocks. We prove a total parity
weight of 3^k on a complete dyadic block and the unconditional
sieve bound in sparse. A nonrepeating orbit supplies too much
uncovered weight for H1 via its successive suffix minima.

For a primitive period, take its least point x. The kernel checks
all x below 16384. Packing the distinct odd values gives a bound
on the sixth power of the ratio 3^r/2^p. A gap table then forces
r at least 359 and p at least 569 for any additional cycle.

For S the odd indices, C S is the constant lost from 3^r*x when
the p denominators are cleared. Proper prefixes satisfy strict
inequalities. If two phases agree except for the last n parity
decisions, their missing offsets lie in [0,3^n). These offsets
agree modulo the odd number D = 3^r-2^p, so D at least 3^n forces
the phases to be the same. H2 asks only for a divisibility test
on the sets passing these restrictions.
-/

/-- A finite covering estimate along an unbounded sequence of scales.
In the block below 2^(8s), count the weight covered by a return to or
below the starting value within k steps. The weight is 2 to the
number of odd entries in the first 8s steps, starting at time zero. -/
def H1 : Prop :=
  let T := (fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x-1)/2)
  ∀ N : ℕ, ∃ s k : ℕ, N ≤ s ∧
      3^(8*s) ≤ (∑ x ∈ range (2^(8*s)) with (∃ j ∈ range k, T^[j+1] x ≤ x),
        (2:ℕ)^(∑ i ∈ range (8*s), T^[i] x%2)) + 10*s*2^(5*s)

/-- A divisibility exclusion for sets of odd positions. Require a near
power of two, a strict record for the ratio of the offset to the gap,
and distinct sufficiently long cyclic blocks. -/
def H2 : Prop :=
  ∀ (p : ℕ) (S : Finset ℕ), 569 ≤ p → S ⊆ range p → 359 ≤ S.card →
    let D := 3^S.card-2^p
    let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
    0 < D → 16384*D ≤ C S →
    (3^S.card)^6*(C S-2*D) ≤ (2^p)^6*(C S-2*D+2*S.card*D) →
    (∀ k : ℕ, 0 < k → k < p →
      let A := S.filter (fun i => i<k)
      D*C A < (3^A.card-2^k)*C S) →
    (∀ l n : ℕ, l+n=p → 3^n ≤ D →
      Set.InjOn (fun i => (range l).filter (fun j => (j+i)%p ∈ S)) (↑(range p) : Set ℕ)) →
    ¬ D ∣ C S
section
variable (T : ℕ → ℕ) (rule : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x-1)/2)
include rule

lemma next_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  rw [rule]
  split <;> omega

lemma all_pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < T^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact next_pos T rule ih

lemma expand_one {x : ℕ} (hx : 0 < x) :
    ∃ k, f^[k] (2*x-1) = 2*T x-1 := by
  rw [rule]
  split
  · refine ⟨1, ?_⟩
    change f _ = _
    unfold f
    split <;> omega
  · refine ⟨2, ?_⟩
    change f (f _) = _
    have e : f (2*x-1) = 3*(2*x-1) := if_pos (by omega)
    rw [e]
    unfold f
    split <;> omega

lemma expand {x : ℕ} (hx : 0 < x) (i : ℕ) :
    ∃ k, f^[k] (2*x-1) = 2*T^[i] x-1 := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := expand_one T rule (all_pos T rule hx i)
    exact ⟨q+p,by rw [Function.iterate_add_apply,hp,Function.iterate_succ_apply',hq]⟩

lemma first_five (n : ℕ) : T^[5] (32*n+5) = 81*n+10 := by
  have a : T (32*n+5) = 48*n+7 := by rw [rule]; split <;> omega
  have b : T (48*n+7) = 72*n+10 := by rw [rule]; split <;> omega
  have c : T (72*n+10) = 36*n+5 := by rw [rule]; split <;> omega
  have d : T (36*n+5) = 54*n+7 := by rw [rule]; split <;> omega
  have e : T (54*n+7) = 81*n+10 := by rw [rule]; split <;> omega
  change T (T (T (T (T _)))) = _
  rw [a,b,c,d,e]

lemma transport (n j : ℕ) (h : T^[j] (81*n+10) ∈ ({1,5,17} : Finset ℕ)) :
    ∃ k, f^[k] (64*n+9) ∈ ({1,9,33} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := expand T rule (show 0 < 32*n+5 by omega) (j+5)
  rw [Function.iterate_add_apply, first_five T rule, show 2*(32*n+5)-1 = 64*n+9 by omega] at hk
  refine ⟨k, ?_⟩
  simp only [hk, mem_insert, mem_singleton] at *
  omega

/-- Increasing a start by a multiple of 2^k does not change its first
k parity decisions. The output shift is the same multiple of 3^a. -/
lemma lift_prefix (k x b : ℕ) :
    (∑ i ∈ range k, T^[i] (x+2^k*b) % 2) = (∑ i ∈ range k, T^[i] x % 2) ∧
    T^[k] (x+2^k*b) = T^[k] x + 3^(∑ i ∈ range k, T^[i] x % 2) * b := by
  induction k generalizing x b with
  | zero => simp
  | succ k ih =>
    have eq : T (x+2^(k+1)*b) = T x + 2^k*(3^(x%2)*b) := by
      rw [rule,rule,pow_succ]
      have e : (x+2^k*2*b)%2 = x%2 := by
        rw [show 2^k*2*b = 2*(2^k*b) by ring]; omega
      rw [e]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
      · rw [h]; simp only [if_true,pow_zero,one_mul]
        rw [show 2^k*2*b = 2*(2^k*b) by ring]; omega
      · rw [h]; simp
        rw [show 2^k*2*b = 2*(2^k*b) by ring,show 2^k*(3*b)=3*(2^k*b) by ring]
        omega
    have mod : (x+2^(k+1)*b)%2 = x%2 := by
      rw [show 2^(k+1)*b = 2*(2^k*b) by ring]; omega
    obtain ⟨h₁,h₂⟩ := ih (T x) (3^(x%2)*b)
    simp only [sum_range_succ',Function.iterate_succ_apply,Function.iterate_zero_apply,
      eq,mod,h₁,h₂]
    simp only [pow_add,mul_assoc,true_and]

lemma even_chain (x i : ℕ) : T^[i] (2^i*x)=x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,rule,pow_succ,mul_right_comm]
    simp [ih]

/-- Every residue prime to three occurs downstream from the leased
progression after at most 53 further halvings. -/
lemma unit_seed (y : ℕ) (hy : y%3≠0) :
    ∃ n j : ℕ, j<54 ∧ T^[j] (81*n+10)=y := by
  have table : ∀ i : Fin 81, i.val%3≠0 → ∃ j : Fin 54, (2^j.val*i.val)%81 = 10 := by
    decide +kernel
  obtain ⟨j,h⟩ := table ⟨y%81,by omega⟩ (by dsimp only; omega)
  change (2^j.val*(y%81))%81=10 at h
  rw [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod] at h
  refine ⟨(2^j.val*y)/81,j.val,j.isLt,?_⟩
  rw [show 81*(2^j.val*y/81)+10=2^j.val*y by omega]
  exact even_chain T rule _ _

/-- An unconditional infinite family that hits the middle cycle. -/
lemma infinite_cases (m : ℕ) :
    ∃ k, f^[k] (64*(10*2^(54*m)/81)+9) = 9 := by
  have b : 10*(2:ℕ)^(54*m)%81 = 10 := by
    rw [pow_mul,Nat.mul_mod,Nat.pow_mod]
    rw [show (2:ℕ)^54%81=1 by decide,one_pow]
    decide
  let n := 10*2^(54*m)/81
  obtain ⟨k,hk⟩ := expand T rule (show 0 < 32*n+5 by omega) ((1+54*m)+5)
  have q : 81*n+10=2^(54*m)*10 := by unfold n; rw [mul_comm _ 10];omega
  have z : T 10 = 5 := by rw [rule];decide
  rw [Function.iterate_add_apply,first_five T rule,q,Function.iterate_add_apply,
    even_chain T rule,Function.iterate_one,z,show 2*(32*n+5)-1=64*n+9 by omega] at hk
  exact ⟨k,hk⟩

lemma high_run (j t : ℕ) : T^[j] (1+2^j*t)=1+3^j*t := by
  have a (k : ℕ) : T^[k] 1=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,rule]; decide
  have z := (lift_prefix T rule j 1 t).2
  simpa [a] using z

/-- No fixed number of steps suffices to find a smaller start by
following the orbit forward and then pulling back by powers of two. -/
lemma no_fixed_limit (m : ℕ) :
    ∃ n : ℕ, ∀ j ≤ 6*m, ∀ e : ℕ, 81*n+10 ≤ 2^e*T^[j] (81*n+10) := by
  have b : (9*(2:ℕ)^(6*m)+1)%81=10 := by
    have w : (2:ℕ)^(6*m)%9=1 := by
      rw [pow_mul,Nat.pow_mod,show (2:ℕ)^6%9=1 by decide,one_pow]
      decide
    omega
  refine ⟨(9*2^(6*m)+1)/81,?_⟩
  rw [show 81*((9*2^(6*m)+1)/81)+10=1+2^(6*m)*9 by omega]
  intro j hj e
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hj
  rw [hr,pow_add,mul_assoc,high_run T rule]
  have h : (2:ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) ?_
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Exact total mass for the weight 2 per odd step, 1 per even step. -/
lemma mass (k : ℕ) :
    (∑ x ∈ range (2^k), (2:ℕ)^(∑ i ∈ range k, T^[i] x % 2)) = 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (2:ℕ)^(k+1) = 2^k + 2^k by ring,sum_range_add,←sum_add_distrib,
      pow_succ,←ih,sum_mul]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,b⟩ := lift_prefix T rule k x 1
    simp only [mul_one] at a b
    rw [add_comm (2^k) x,sum_range_succ,sum_range_succ,a,b]
    let z := 3^(∑ i ∈ range k, T^[i] x % 2)
    have odd : z % 2 = 1 := by
      unfold z
      rw [Nat.pow_mod]
      simp
    have c : (T^[k] x % 2 = 0 ∧ (T^[k] x + z)%2 = 1) ∨
        (T^[k] x % 2 = 1 ∧ (T^[k] x + z)%2 = 0) := by omega
    rcases c with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] <;> ring

lemma main_term (j x : ℕ) :
    2^j*T^[j] x ≤ 3^(∑ i ∈ range j, T^[i] x%2)*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    let y := T^[j] x
    have a : 2*T y ≤ 3^(y%2)*y := by
      rw [rule]
      rcases (show y%2=0 ∨ y%2=1 by omega) with h|h <;> rw [h] <;> simp <;> omega
    rw [Function.iterate_succ_apply',pow_succ,sum_range_succ,pow_add]
    calc
      _ = 2^j*(2*T y) := mul_assoc _ _ _
      _ ≤ 2^j*(3^(y%2)*y) := Nat.mul_le_mul_left _ a
      _ = 3^(y%2)*(2^j*T^[j] x) := by unfold y; ring
      _ ≤ _ := by
        rw [mul_comm (3^∑ i ∈ range j, T^[i] x%2),mul_assoc]
        exact Nat.mul_le_mul_left _ ih

lemma heavy {s x : ℕ} (hx : 0 < x) (stay : x ≤ T^[8*s] x) :
    (2:ℕ)^(5*s) ≤ 2^(∑ i ∈ range (8*s), T^[i] x%2) := by
  have h := (Nat.mul_le_mul_left (2^(8*s)) stay).trans (main_term T rule (8*s) x)
  have u := Nat.le_of_mul_le_mul_right h hx
  have l : (3:ℕ)^(5*s) ≤ 2^(8*s) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (l.trans u))

/-- A scale-wise bound for every set of starts that have not fallen at time 8s.
The fraction is at most (6561/8192)^s. -/
lemma sparse (s : ℕ) (A : Finset ℕ) (sub : A ⊆ range (2^(8*s)))
    (stay : ∀ x ∈ A, 0 < x ∧ x ≤ T^[8*s] x) :
    A.card * 2^(5*s) ≤ 3^(8*s) := by
  rw [←mass T rule (8*s),←smul_eq_mul,←sum_const]
  exact (sum_le_sum (fun i hi => heavy T rule (stay i hi).1 (stay i hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

end

/-- Pass to the least point on an orbit. For an injective orbit the least
point is strictly smaller than every one of its proper successors. -/
lemma tail_start (T : ℕ → ℕ) {x : ℕ} (inj : Function.Injective (fun j : ℕ => T^[j] x)) :
    ∃ y : ℕ, y ≤ x ∧ (∃ j, y = T^[j] x) ∧
      Function.Injective (fun j : ℕ => T^[j] y) ∧ ∀ i : ℕ, y < T^[i+1] y := by
  classical
  have h : ∃ y, ∃ j : ℕ, y = T^[j] x := ⟨x,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec h
  refine ⟨Nat.find h, Nat.find_min' h ⟨0,rfl⟩, ⟨j,hj⟩,?_,?_⟩
  · intro a b he
    change T^[a] (Nat.find h) = T^[b] (Nat.find h) at he
    rw [hj,←Function.iterate_add_apply,←Function.iterate_add_apply] at he
    exact Nat.add_right_cancel (inj he)
  · intro i
    have s : T^[i+1] (Nat.find h) = T^[i+1+j] x := by rw [hj,←Function.iterate_add_apply]
    refine lt_of_le_of_ne (Nat.find_min' h ⟨i+1+j,s⟩) ?_
    intro he
    have q := inj (hj.symm.trans (he.trans s))
    omega

section
variable (T : ℕ → ℕ) (rule : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x-1)/2)
include rule

/-- Successive suffix minima on an infinite nonrepeating path can grow
by a factor of at most 3/2 at each step. -/
lemma tail_chain {x : ℕ} (pos : 0 < x)
    (inj : Function.Injective (fun j : ℕ => T^[j] x)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ u 0 ≤ x ∧
      ∀ i, 0 < u i ∧ 2*u (i+1) ≤ 3*u i ∧ ∀ j, u i < T^[j+1] (u i) := by
  let A := {y : ℕ // 0 < y ∧ Function.Injective (fun j : ℕ => T^[j] y) ∧
    ∀ i, y < T^[i+1] y}
  obtain ⟨y,l,⟨j,hj⟩,jy,sy⟩ := tail_start T inj
  let a : A := ⟨y,hj.symm ▸ all_pos T rule pos j,jy,sy⟩
  have step (t : A) : ∃ s : A, t.val < s.val ∧ 2*s.val ≤ 3*t.val := by
    have in' : Function.Injective (fun i : ℕ => T^[i] (T t.val)) := by
      intro i j e
      change T^[i] (T t.val) = T^[j] (T t.val) at e
      rw [←Function.iterate_succ_apply,←Function.iterate_succ_apply] at e
      exact Nat.succ.inj (t.property.2.1 e)
    obtain ⟨z,lt,⟨k,hk⟩,iz,sz⟩ := tail_start T in'
    have low : t.val < z := by
      rw [hk,←Function.iterate_succ_apply]
      exact t.property.2.2 k
    refine ⟨⟨z,by omega,iz,sz⟩,low,?_⟩
    change 2*z ≤ 3*t.val
    rw [rule] at lt
    split at lt <;> omega
  choose f hf using step
  let u := fun i : ℕ => (f^[i] a).val
  have eq (i : ℕ) : u (i+1) = (f (f^[i] a)).val := by
    unfold u
    rw [Function.iterate_succ_apply']
  refine ⟨u, strictMono_nat_of_lt_succ (fun i => ?_),l,fun i => ?_⟩
  · rw [eq]
    exact (hf _).1
  · rw [eq]
    exact ⟨(f^[i] a).property.1,(hf _).2,(f^[i] a).property.2.2⟩

end

lemma growth_bound {u : ℕ → ℕ} (h : ∀ j, 2*u (j+1) ≤ 3*u j) (n : ℕ) :
    2^n*u n ≤ 3^n*u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (h n)).trans (by
      rw [mul_comm _ 3,mul_assoc,mul_left_comm]
      exact Nat.mul_le_mul_left _ ih)

lemma below_scale {u : ℕ → ℕ} (h : ∀ j, 2*u (j+1) ≤ 3*u j) {s : ℕ} (lo : u 0 ≤ s) :
    u (10*s) < 2^(8*s) := by
  have a : (3:ℕ)^(10*s) ≤ 2^(16*s) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : u 0 < 2^(2*s) :=
    (lo.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(10*s)))
  calc
    _ ≤ _ := growth_bound h _
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ < 2^(16*s)*2^(2*s) := Nat.mul_lt_mul_of_pos_left b (by positivity)
    _ = _ := by rw [←pow_add,←pow_add,show 16*s+2*s=10*s+8*s by omega]
section
variable (T : ℕ → ℕ) (rule : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x-1)/2)
include rule


lemma no_escape (cover : ∀ N : ℕ, ∃ s k : ℕ, N ≤ s ∧
      3^(8*s) ≤ (∑ x ∈ range (2^(8*s)) with (∃ j ∈ range k, T^[j+1] x ≤ x),
        (2:ℕ)^(∑ i ∈ range (8*s), T^[i] x%2)) + 10*s*2^(5*s))
    {x : ℕ} (pos : 0 < x) : ¬ Function.Injective (fun j : ℕ => T^[j] x) := by
  intro inj
  obtain ⟨u,strict,le,hu⟩ := tail_chain T rule pos inj
  obtain ⟨s,k,ls,H⟩ := cover x
  have limit := below_scale (fun j => (hu j).2.1) (le.trans ls)
  let S := range (2^(8*s))
  let A := (range (10*s+1)).image u
  let B := S.filter (fun x => ∃ j ∈ range k, T^[j+1] x ≤ x)
  let W := fun x : ℕ => (2:ℕ)^(∑ i ∈ range (8*s), T^[i] x%2)
  have ac : A.card = 10*s+1 := by
    unfold A
    rw [card_image_of_injective _ strict.injective,card_range]
  have sub : A ⊆ S := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((strict.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt limit)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hy by'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,hj⟩ := (mem_filter.mp by').2
    exact ((hu i).2.2 j).not_ge hj
  have gt (y) (hy : y ∈ A) : 2^(5*s) ≤ W y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply heavy T rule (hu i).1
    rcases Nat.eq_zero_or_pos (8*s) with e|e
    · simp [e]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
      rw [hj]
      exact ((hu i).2.2 j).le
  have l : (10*s+1)*2^(5*s) ≤ ∑ i ∈ A, W i := by
    rw [←ac,←smul_eq_mul,←sum_const]
    exact sum_le_sum gt
  have r : (∑ i ∈ A, W i) + ∑ i ∈ B, W i ≤ 3^(8*s) := by
    rw [←sum_union dis,←mass T rule (8*s)]
    exact sum_le_sum_of_subset_of_nonneg (union_subset sub (filter_subset _ _)) (by intros; omega)
  change 3^(8*s) ≤ (∑ i ∈ B, W i) + 10*s*2^(5*s) at H
  rw [add_mul,one_mul] at l
  have : 0 < (2:ℕ)^(5*s) := by positivity
  omega

end

lemma first_return (T : ℕ → ℕ) {z : ℕ}
    (hit : ¬Function.Injective (fun i : ℕ => T^[i] z)) :
    ∃ j p : ℕ, let x := T^[j] z
      0 < p ∧ T^[p] x = x ∧ (∀ i : ℕ, x ≤ T^[i] x) ∧
      Set.InjOn (fun i => T^[i] x) (↑(range p) : Set ℕ) := by
  classical
  let Q := fun x => ∃ j p : ℕ, T^[j] z=x ∧ 0<p ∧ T^[p] x=x
  have has : ∃ x, Q x := by
    have make (i j : ℕ) (e : T^[i] z=T^[j] z) (ij : i < j) : ∃ x, Q x := by
      refine ⟨T^[i] z,i,j-i,rfl,by omega,?_⟩
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel ij.le,e]
    unfold Function.Injective at hit
    push Not at hit
    obtain ⟨i,j,e,ne⟩ := hit
    rcases lt_or_gt_of_ne ne with h|h
    · exact make i j e h
    · exact make j i e.symm h
  let x := Nat.find has
  obtain ⟨j,w,hj,hw,cw⟩ := Nat.find_spec has
  have per : ∃ p : ℕ, 0<p ∧ T^[p] x=x := ⟨w,hw,cw⟩
  let p := Nat.find per
  obtain ⟨hp,cp⟩ : 0<p ∧ T^[p] x=x := Nat.find_spec per
  refine ⟨j,p,?_⟩
  rw [hj]
  refine ⟨hp,cp,?_,?_⟩
  · intro i
    apply Nat.find_min' has
    refine ⟨i+j,p,by rw [Function.iterate_add_apply,hj],hp,?_⟩
    change T^[p] (T^[i] x)=T^[i] x
    rw [←Function.iterate_add_apply,add_comm p,Function.iterate_add_apply,cp]
  · have no (a b : ℕ) (eq : T^[a] x=T^[b] x) (ab : a<b) (bp : b<p) : False := by
      have shorter : p-b+a < p := by omega
      apply Nat.find_min per shorter
      refine ⟨by omega,?_⟩
      rw [Function.iterate_add_apply,eq,←Function.iterate_add_apply,Nat.sub_add_cancel bp.le,cp]
    intro a ha b hb he
    change a ∈ range p at ha
    change b ∈ range p at hb
    exact le_antisymm (le_of_not_gt (fun g => no b a he.symm g (mem_range.mp ha)))
      (le_of_not_gt (fun g => no a b he g (mem_range.mp hb)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma short_certificate :
    let T := (fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x-1)/2)
    let D := (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ f y => decide (y < x) || f (T y)) 112 (T x))
    ∀ i : Fin 32, ∀ j : Fin 512, let x := i.val*512+j.val
      0 < x → x ≠ 1 → x ≠ 5 → x ≠ 17 → D x = true := by
  decide +kernel

lemma check_tail (T : ℕ → ℕ) (x k y : ℕ) (h : ∀ i, x ≤ T^[i] y) :
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ f z => decide (z < x) || f (T z)) k y = false := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have e : x ≤ y := h 0
    have z := ih (T y) (fun i => (Function.iterate_succ_apply T i y) ▸ h (i+1))
    simp only [decide_eq_false (not_lt.mpr e),Bool.false_or,z]

section
variable (T : ℕ → ℕ) (rule : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x-1)/2)
include rule

lemma high_minimum {x : ℕ} (pos : 0 < x) (low : ∀ i, x ≤ T^[i] x)
    (away : x ∉ ({1,5,17} : Finset ℕ)) : 16384 ≤ x := by
  by_contra! h
  have bad := short_certificate ⟨x/512,by omega⟩ ⟨x%512,by omega⟩
  dsimp only at bad
  rw [show x/512*512+x%512=x by omega] at bad
  simp only [mem_insert,mem_singleton] at away
  have eq : (fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x-1)/2) = T := funext (fun t => (rule t).symm)
  specialize bad pos (by omega) (by omega) (by omega)
  have clear := check_tail T x 112 (T x) (fun i => (Function.iterate_succ_apply T i x) ▸ low (i+1))
  rw [←eq] at clear
  exact Bool.false_ne_true (clear.symm.trans bad)
end
lemma bern_lower (a n : ℕ) :
    (a+1)^n*(a+1) ≤ a^n*(a+1)+n*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((a+1)^n*(a+1))*a+(a+1)^(n+1) := by ring
      _ ≤ (a^n*(a+1)+n*(a+1)^n)*a+(a+1)^(n+1) := by gcongr
      _ ≤ a^(n+1)*(a+1)+(n+1)*(a+1)^(n+1) := by
        rw [show a^(n+1)*(a+1)+(n+1)*(a+1)^(n+1) =
          (a^n*(a+1)+n*(a+1)^n)*a+(a+1)^(n+1)+n*(a+1)^n by ring]
        omega

lemma factor_six {y : ℕ} (h : 2 ≤ y) :
    (3*y)^6*(y-2) ≤ (3*y-1)^6*y := by
  have b := bern_lower (3*y-1) 6
  rw [Nat.sub_add_cancel (by omega)] at b
  have e : (3*y)^6*(y-2) + (3*y)^6*2 = (3*y)^6*y := by
    rw [←mul_add,Nat.sub_add_cancel h]
  linarith only [b,e]

/-- Distinct odd entries are spaced at least two apart. The sixth powers
of the loss factors are bounded by a telescoping product. -/
lemma packed (S : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (odd : ∀ y ∈ S, x ≤ y ∧ y%2=1) :
    (∏ y ∈ S, 3*y)^6*(x-2) ≤ (∏ y ∈ S, (3*y-1))^6*(x-2+2*S.card) := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => simp
  | insert a S lo ih =>
    obtain ⟨xa,oa⟩ := odd a (mem_insert_self _ _)
    have ha : a ∉ S := fun h => lt_irrefl a (lo a h)
    have h := ih (x := a+2) (by omega) (by
      intro y hy
      obtain ⟨_,oy⟩ := odd y (mem_insert_of_mem hy)
      have l := lo y hy
      exact ⟨by omega,oy⟩)
    rw [Nat.add_sub_cancel] at h
    rw [prod_insert ha,prod_insert ha,mul_pow (3*a),mul_pow (3*a-1),card_insert_of_notMem ha]
    have z : (3*a)^6*(∏ y ∈ S, 3*y)^6*(a-2) ≤
        (3*a-1)^6*(∏ y ∈ S, (3*y-1))^6*(a+2*S.card) := by
      calc
        _ = ((3*a)^6*(a-2))*(∏ y ∈ S, 3*y)^6 := by ring
        _ ≤ ((3*a-1)^6*a)*(∏ y ∈ S, 3*y)^6 := Nat.mul_le_mul_right _ (factor_six (by omega))
        _ = (3*a-1)^6*((∏ y ∈ S, 3*y)^6*a) := by ring
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a-2 by omega)
    rw [mul_right_comm _ (x-2),mul_assoc ((3*a-1)^6*_)]
    refine (Nat.mul_le_mul_right _ z).trans ?_
    rw [mul_assoc ((3*a-1)^6*_)]
    apply Nat.mul_le_mul_left
    rw [show x-2+2*(S.card+1) = x+2*S.card by omega]
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
    obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le xa
    rw [ec,eb,show 2+b+c-2 = b+c by omega,show 2+b-2=b by omega]
    nlinarith

/- The gap test alone rules out odd counts below 359. Use the
largest power of two below 3^r to check only one exponent per r. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma small_gap_table :
    ∀ j : Fin 358, let r := j.val+1
      ((2:ℕ)^((3^r:ℕ).log2))^6*(16382+2*r) < (3^r)^6*16382 := by
  decide +kernel

lemma many_odd {p r : ℕ} (h : 2^p < 3^r)
    (gap : (3^r)^6*16382 ≤ (2^p)^6*(16382+2*r)) :
    359 ≤ r := by
  by_contra! hr
  have pr : 0 < r := by
    by_contra! l
    rw [show r=0 by omega,pow_zero] at h
    have : 0 < (2:ℕ)^p := by positivity
    omega
  have b := small_gap_table ⟨r-1,by omega⟩
  dsimp only at b
  rw [Nat.sub_add_cancel pr] at b
  have pl : p ≤ (3^r:ℕ).log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) h.le
  exact (not_lt_of_ge (gap.trans (by gcongr; decide))) b

lemma long_period {p r : ℕ} (rp : r ≤ p) (hr : 359 ≤ r)
    (gap : (3^r)^6*16382 ≤ (2^p)^6*(16382+2*r)) :
    569 ≤ p := by
  by_contra! h
  have a : (3^359:ℕ)^6*16382 ≤ (3^r)^6*16382 := by gcongr;decide
  have b (v : ℕ) (pv : p ≤ v) : (2:ℕ)^p ≤ 2^v := Nat.pow_le_pow_right (by decide) pv
  have c : 16382+2*r ≤ 16382+2*568 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (rp.trans (Nat.le_of_lt_succ h))) _
  have z : ((2:ℕ)^568)^6*(16382+2*568) < (3^359)^6*16382 := by decide +kernel
  exact (not_le_of_gt z) (a.trans (gap.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (b 568 (Nat.le_of_lt_succ h)) _) c)))

lemma extend_support (A : Finset ℕ) (k : ℕ) (hi : ∀ i ∈ A, i<k) :
    let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
    C (insert k A) = 3*C A + 2^k := by
  have fresh : k ∉ A := fun h => lt_irrefl _ (hi k h)
  have z : ((insert k A).filter (fun j => k<j)) = ∅ := by
    ext x
    simp only [mem_filter,mem_insert,notMem_empty,iff_false]
    rintro ⟨h|h,w⟩
    · exact (ne_of_gt w) h
    · exact (hi x h).not_ge w.le
  dsimp only
  rw [sum_insert fresh,z,card_empty,pow_zero,mul_one,add_comm,mul_sum]
  apply congrArg (fun n => n + 2^k)
  apply sum_congr rfl
  intro i hs
  have u : k ∉ A.filter (fun j => i<j) := fun h => fresh (mem_filter.mp h).1
  rw [filter_insert, if_pos (hi i hs),card_insert_of_notMem u, pow_succ]
  ring
lemma offset_bound (A : Finset ℕ) (k : ℕ) (sub : A ⊆ range k) :
    (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card) A + 2^k ≤ 3^k := by
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  suffices stronger : ∀ j : ℕ, ∀ S : Finset ℕ, S ⊆ range j → C S + 2^j ≤ 3^j from
    stronger k A sub
  intro j S l
  induction j generalizing S with
  | zero =>
    have e : S = ∅ := by simpa using l
    simp [e,C]
  | succ j ih' =>
    have small : S.erase j ⊆ range j := by
      intro i hi
      have lt := mem_range.mp (l (mem_erase.mp hi).2)
      have ne := (mem_erase.mp hi).1
      exact mem_range.mpr (by omega)
    have a := ih' _ small
    rw [pow_succ,pow_succ]
    by_cases h : j ∈ S
    · have u : C (insert j (S.erase j)) = 3*C (S.erase j)+2^j :=
        extend_support _ _ (fun _ hd => mem_range.mp (small hd))
      rw [insert_erase h] at u
      omega
    · rw [erase_eq_of_notMem h] at a
      omega

lemma split_count (T : ℕ → ℕ) (x l n : ℕ) :
    ((range (l+n)).filter (fun i => T^[i] x%2=1)).card =
    ((range l).filter (fun i => T^[i] x%2=1)).card +
    ((range n).filter (fun i => T^[i] (T^[l] x)%2=1)).card := by
  rw [card_filter,card_filter,card_filter,sum_range_add]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  rw [add_comm l,Function.iterate_add_apply]

lemma rotate_count (T : ℕ → ℕ) {x p : ℕ} (cp : T^[p] x = x) (s : ℕ) :
    ((range p).filter (fun i => T^[i] (T^[s] x)%2=1)).card =
    ((range p).filter (fun i => T^[i] x%2=1)).card := by
  have b := split_count T x p s
  rw [cp,add_comm p,split_count] at b
  omega

lemma recover_small {D m v u c a b : ℕ} (cop : D.Coprime m)
    (h : c+m*v = D*a) (g : c+m*u = D*b) (lv : v < D) (lu : u < D) : a=b := by
  have f : c+m*v ≡ c+m*u [MOD D] := by
    rw [h,g]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have eq : v = u :=
    (Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' c f)).eq_of_lt_of_lt lv lu
  rw [eq] at h
  exact Nat.mul_left_cancel (by omega : 0<D) (h.symm.trans g)
section
variable (T : ℕ → ℕ) (rule : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x-1)/2)
include rule


lemma balance (x p : ℕ) :
    let y := fun i => T^[i] x
    let S := (range p).filter (fun i => y i%2 = 1)
    (∏ i ∈ S, (3*y i-1))*x = 2^p*y p*(∏ i ∈ S, y i) := by
  let y := fun i : ℕ => T^[i] x
  let S := fun p => (range p).filter (fun i => y i%2 = 1)
  change (∏ i ∈ S p, (3*y i-1))*x = 2^p*y p*(∏ i ∈ S p, y i)
  induction p with
  | zero => simp [S,y]
  | succ p ih =>
    have step : y (p+1) = T (y p) := Function.iterate_succ_apply' _ _ _
    have new : p ∉ S p := fun h => (lt_irrefl p) (mem_range.mp (mem_filter.mp h).1)
    have e : S (p+1) = if y p%2=1 then insert p (S p) else S p := by
      unfold S
      rw [range_add_one,filter_insert]
    rw [e,pow_succ]
    rw [rule] at step
    split
    · have odd : 3*y p-1=2*y (p+1) := by split at step <;> omega
      rw [prod_insert new,prod_insert new,odd,mul_assoc _ _ x,ih]
      ring
    · have even : y p=2*y (p+1) := by split at step <;> omega
      rw [ih,even]
      ring

lemma period_loss {x p B : ℕ} (hb : 2 < B) (low : ∀ i, B ≤ T^[i] x)
    (cl : T^[p] x = x) (inj : Set.InjOn (fun i => T^[i] x) (↑(range p) : Set ℕ)) :
    let S := (range p).filter (fun i => T^[i] x % 2 = 1)
    (3^S.card)^6*(B-2) ≤ (2^p)^6*(B-2+2*S.card) := by
  let y := fun i => T^[i] x
  let S := (range p).filter (fun i => y i%2=1)
  have sub : S ⊆ range p := filter_subset _ _
  have ji : Set.InjOn y (↑S : Set ℕ) := inj.mono sub
  have ok : ∀ a ∈ S.image y, B ≤ a ∧ a%2=1 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨low i,(mem_filter.mp hi).2⟩
  have z := packed (S.image y) hb ok
  rw [prod_image ji,prod_image ji,card_image_of_injOn ji,prod_mul_distrib,prod_const] at z
  have pos : 0 < x := lt_of_lt_of_le (by omega : 0 < B) (low 0)
  have q := balance T rule x p
  change (∏ i ∈ S, (3*y i-1))*x = 2^p*T^[p] x*(∏ i ∈ S,y i) at q
  rw [cl,mul_right_comm _ x] at q
  have he := Nat.eq_of_mul_eq_mul_right pos q
  rw [he,mul_pow,mul_pow,mul_right_comm,mul_right_comm (((2:ℕ)^p)^6)] at z
  have pp : 0 < (∏ i ∈ S, y i)^6 := by
    have a : 0 < ∏ i ∈ S, y i :=
      prod_pos (fun i _ => lt_of_lt_of_le (by omega : 0 < B) (low i))
    exact pow_pos a _
  exact Nat.le_of_mul_le_mul_right z pp

lemma affine_support (x k : ℕ) :
    let A := (range k).filter (fun i => T^[i] x % 2=1)
    let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
    2^k*T^[k] x + C A = 3^A.card*x := by
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  let A := fun n => (range n).filter (fun i => T^[i] x % 2=1)
  change 2^k*T^[k] x + C (A k) = 3^(A k).card*x
  induction k with
  | zero => simp [A,C]
  | succ k ih =>
    have lt (i) (hi : i ∈ A k) : i<k := mem_range.mp (mem_filter.mp hi).1
    have nf : k ∉ A k := fun h => lt_irrefl k (lt k h)
    have e : A (k+1) = if T^[k] x%2=1 then insert k (A k) else A k := by
      unfold A
      rw [range_add_one,filter_insert]
    rw [e,pow_succ,mul_assoc]
    have step : T^[k+1] x = T (T^[k] x) := Function.iterate_succ_apply' _ _ _
    rw [rule] at step
    split
    · have odd : 2*T^[k+1] x + 1 = 3*T^[k] x := by split at step <;> omega
      have a : C (insert k (A k)) = 3*C (A k)+2^k := extend_support (A k) k lt
      rw [card_insert_of_notMem nf,pow_succ,a]
      linear_combination (norm := ring) (2:ℕ)^k * odd + 3 * ih
    · have even : 2*T^[k+1] x = T^[k] x := by split at step <;> omega
      rw [even,ih]

lemma full_block {x p r l n : ℕ} (cp : T^[p] x=x)
    (hr : ((range p).filter (fun i => T^[i] x%2=1)).card = r)
    (split : l+n=p) (room : 3^n ≤ 3^r-2^p) :
    let A := (range l).filter (fun i => T^[i] x % 2=1)
    let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
    ∃ w < 3^r-2^p, 3^(r-A.card)*C A + 2^l*w = (3^r-2^p)*x := by
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  let A := (range l).filter (fun i => T^[i] x%2=1)
  let B := (range n).filter (fun i => T^[i] (T^[l] x)%2=1)
  have e : A.card+B.card = r := by
    rw [←hr,←split,split_count]
  have cA : 2^l*T^[l] x+C A=3^A.card*x := affine_support T rule x l
  have cB : 2^n*T^[n] (T^[l] x)+C B=3^B.card*T^[l] x := affine_support T rule _ _
  rw [←Function.iterate_add_apply,add_comm n,split,cp] at cB
  have small : C B + 2^n ≤ 3^n := offset_bound B n (filter_subset _ _)
  have pos : 0 < (2:ℕ)^n := by positivity
  change ∃ w < 3^r-2^p, 3^(r-A.card)*C A + 2^l*w = (3^r-2^p)*x
  refine ⟨C B,by omega,?_⟩
  rw [show r-A.card=B.card by omega,Nat.sub_mul]
  have u : 2^p*x + (3^B.card*C A + 2^l*C B) = 3^r*x := by
    calc
      _ = 2^l*(2^n*x+C B) + 3^B.card*C A := by rw [←split,pow_add];ring
      _ = 3^B.card*(2^l*T^[l] x+C A) := by rw [cB];ring
      _ = _ := by rw [cA,←e,pow_add];ring
  omega

/-- Distinct phases of a primitive period have different length-l cyclic
blocks whenever the missing n positions satisfy 3^n ≤ 3^r − 2^p. -/
lemma block_separation {x p : ℕ} (hp : 0 < p) (cp : T^[p] x = x)
    (inj : Set.InjOn (fun i => T^[i] x) (↑(range p) : Set ℕ)) :
    let S := (range p).filter (fun i => T^[i] x%2=1)
    ∀ l n : ℕ, l+n=p → 3^n ≤ 3^S.card-2^p →
      Set.InjOn (fun i => (range l).filter (fun j => (j+i)%p ∈ S)) (↑(range p) : Set ℕ) := by
  let S := (range p).filter (fun i => T^[i] x%2=1)
  let r := S.card
  let D := 3^r-2^p
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  dsimp only
  intro l n split room
  change 3^n ≤ D at room
  let U := fun i => (range l).filter (fun j => (j+i)%p ∈ S)
  have per : Function.IsPeriodicPt T p x := cp
  have recov (i : ℕ) : ∃ w < D, 3^(r-(U i).card)*C (U i)+2^l*w=D*T^[i] x := by
    have block : U i = (range l).filter (fun j => T^[j] (T^[i] x)%2=1) := by
      ext j
      simp only [U,S,mem_filter,mem_range,Nat.mod_lt _ hp,true_and,
        per.iterate_mod_apply,Function.iterate_add_apply]
    rw [block]
    exact full_block T rule (x := T^[i] x) (p := p) (per.apply_iterate i)
      (rotate_count T cp i) split room
  have odd : Odd D := by
    have a : (3:ℕ)^r%2 = 1 := by rw [Nat.pow_mod];simp
    have b : (2:ℕ)^p%2 = 0 := by
      obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hq,pow_succ];omega
    have : 0 < (3:ℕ)^n := by positivity
    rw [Nat.odd_iff]
    unfold D at *
    omega
  intro i hi j hj he
  change U i = U j at he
  obtain ⟨v,hv,h⟩ := recov i
  obtain ⟨u,hu,g⟩ := recov j
  rw [he] at h
  exact inj hi hj (recover_small ((Nat.coprime_two_right.mpr odd).pow_right l) h g hv hu)

lemma proper_prefix {x p : ℕ} (low : ∀ k, x ≤ T^[k] x)
    (inj : Set.InjOn (fun i => T^[i] x) (↑(range p) : Set ℕ)) {k : ℕ}
    (hk : 0 < k) (kp : k<p) :
    let S := (range p).filter (fun i => T^[i] x%2=1)
    let A := S.filter (fun i => i<k)
    let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
    C A < (3^A.card-2^k)*x := by
  have e : x < T^[k] x := by
    apply lt_of_le_of_ne (low k)
    intro he
    have : 0=k := inj (show 0 ∈ range p from mem_range.mpr (hk.trans kp))
      (show k ∈ range p from mem_range.mpr kp) he
    omega
  let A := (range k).filter (fun i => T^[i] x%2=1)
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  have z : (((range p).filter (fun i => T^[i] x%2=1)).filter (fun i => i<k)) = A := by
    ext i
    simp only [A,mem_filter,mem_range]
    omega
  dsimp only
  rw [z,Nat.sub_mul]
  have a : 2^k*T^[k] x+C A=3^A.card*x := affine_support T rule x k
  have b : 2^k*x < 2^k*T^[k] x := Nat.mul_lt_mul_of_pos_left e (by positivity)
  change C A < _
  omega

lemma exclude_period (ob : H2) {x p : ℕ} (bound : 16384 ≤ x)
    (hp : 0 < p) (cp : T^[p] x=x) (low : ∀ k, x ≤ T^[k] x)
    (inj : Set.InjOn (fun i => T^[i] x) (↑(range p) : Set ℕ)) : False := by
  let S := (range p).filter (fun i => T^[i] x%2=1)
  let D := 3^S.card-2^p
  let C := (fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i * 3^(A.filter (fun j => i<j)).card)
  have sub : S ⊆ range p := filter_subset _ _
  have odd : x%2=1 := by
    have e : x ≤ T x := low 1
    rw [rule] at e
    split at e <;> omega
  have nz : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hp,odd⟩⟩
  have pos : 0 < C S := sum_pos (fun _ _ => by positivity) nz
  have a : 2^p*T^[p] x + C S = 3^S.card*x := affine_support T rule x p
  rw [cp] at a
  have h : 2^p < 3^S.card := by
    by_contra! e
    have z := Nat.mul_le_mul_right x e
    omega
  have pd : 0 < D := Nat.sub_pos_of_lt h
  have eq : C S = D*x := by unfold D; rw [Nat.sub_mul];omega
  have est : (3^S.card)^6*16382 ≤ (2^p)^6*(16382+2*S.card) :=
    period_loss T rule (B := 16384) (by decide) (fun i => bound.trans (low i)) cp inj
  have num := many_odd h est
  have len := long_period ((card_le_card sub).trans (card_range p).le) num est
  apply ob p S len sub num pd
  · change 16384*D ≤ C S
    rw [eq,mul_comm D]
    exact Nat.mul_le_mul_right _ bound
  · change (3^S.card)^6*(C S-2*D) ≤ (2^p)^6*(C S-2*D+2*S.card*D)
    have z : (3^S.card)^6*(x-2) ≤ (2^p)^6*(x-2+2*S.card) :=
      period_loss T rule (by omega : 2<x) low cp inj
    rw [eq,mul_comm D,←Nat.sub_mul,←add_mul,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ z
  · intro k hk kp
    let A := S.filter (fun i => i<k)
    change D*C A < (3^A.card-2^k)*C S
    rw [eq,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (proper_prefix T rule low inj hk kp) pd
  · exact block_separation T rule hp cp inj
  · exact ⟨x,eq⟩
end

theorem main : H1 → H2 → OMA.R_oeis_a261671_R1_H2_R1.H1 := by
  intro h₁ h₂ d hd
  let T := (fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x-1)/2)
  have rule : ∀ x, T x = if x%2=0 then x/2 else (3*x-1)/2 := fun _ => rfl
  let n := d / 64
  have eq : d = 64*n+9 := by unfold n; omega
  let z := 81*n+10
  have pos : 0 < z := by unfold z; omega
  obtain ⟨j,p,hp,cp,low,inj⟩ := first_return T (no_escape T rule h₁ pos)
  rw [eq]
  refine transport T rule n j ?_
  by_contra bad
  have bound := high_minimum T rule (all_pos T rule pos j) low bad
  exact exclude_period T rule h₂ bound hp cp low inj

end OMA.R_oeis_a261671_R1_H2_R1_H1_R2
