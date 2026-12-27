import OMAReductions.R_oeis_a205798_R1

/-
Source: https://oeis.org/A205798
Schmidt and White, Conjecture 4.4 and Table 1, https://doi.org/10.1006/ffta.2000.0293
Credit: @Deldor14 for reduction R1 and the thirteen-pair target.

Justin Dehorty (@jdehorty), with OpenAI Codex assistance.
Number Rosette framework: https://doi.org/10.5281/zenodo.24490947
One turn of the multiplication-by-p orbit gives a short digit block.
Repeating it produces a multiple of the orbit length with low digit sum.
The corresponding power sum must both vanish and equal the nonzero orbit length.
-/

/-!
OEIS A205798, odd-degree small indices.

Suppose every trace word has weight divisible by p^z. Restricting to the support
of one word loses at most one power of p. Polarizing the degree p-1 indicator
of nonzero elements then kills every moment whose exponent is a sum of z*(p-1)
powers of p. On the cyclic orbit a multiple of the length cannot have zero
moment. The last part supplies such a multiple by repeating a short digit block.
The two given weight equations force the required divisibility.

This power-sum argument uses neither a classification of two-weight codes
nor a Gauss-sum valuation theorem.
-/

namespace TraceOrbit
open Finset
open OMA.S_oeis_a205798
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [Algebra (ZMod p) K]
variable {ι : Type}

def nz (t : ZMod p) : ℕ := if t = 0 then 0 else 1

theorem scalar (a b : ZMod p) :
    (∑ r : ZMod p, nz (a + r*b)) + p * (if b ≠ 0 then nz a else 0) =
    p * nz a + (p-1) * nz b := by
  classical
  by_cases hb : b = 0
  · simp [hb,nz,ZMod.card]
  have eq : (∑ r : ZMod p, nz (a + r*b)) = p - 1 := by
    have ident : ∀ r : ZMod p, nz (a + r*b) = if r ≠ (-a)/b then 1 else 0 := by
      intro r
      have he : a + r*b = 0 ↔ r = (-a)/b := by
        rw [eq_div_iff hb, add_comm, add_eq_zero_iff_eq_neg]
      simp only [nz,he,Ne,ite_not]
    simp_rw [ident]
    rw [← Finset.sum_filter]
    simp only [filter_ne', sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
  rw [eq, if_pos hb, show nz b = 1 by simp [nz,hb], mul_one, add_comm]

def wt (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (x : ι → K) (s : Finset ι) (a : K) : ℕ :=
  ∑ i ∈ s, nz (Algebra.trace (ZMod p) K (a * x i))

theorem slice (x : ι → K) (s : Finset ι) (a b : K) :
    (∑ r : ZMod p, wt p x s (a + r • b)) +
      p * wt p x (s.filter fun i => Algebra.trace (ZMod p) K (b * x i) ≠ 0) a =
    p * wt p x s a + (p-1) * wt p x s b := by
  unfold wt
  rw [sum_comm, sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  exact scalar _ _

theorem slice_dvd (x : ι → K) (s : Finset ι) (b : K) (d : ℕ)
    (h : ∀ a : K, p^(d+1) ∣ wt p x s a) (a : K) :
    p^d ∣ wt p x (s.filter fun i => Algebra.trace (ZMod p) K (b * x i) ≠ 0) a := by
  apply Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos
  rw [← pow_succ']
  have hs : p^(d+1) ∣ ∑ r : ZMod p, wt p x s (a + r • b) := dvd_sum fun _ _ => h _
  rw [← Nat.dvd_add_right hs, slice]
  exact dvd_add (dvd_mul_of_dvd_right (h a) p) (dvd_mul_of_dvd_right (h b) (p-1))

theorem wt_count (x : ι → K) (s : Finset ι) (b : K) :
    wt p x s b = (s.filter fun i => Algebra.trace (ZMod p) K (b*x i) ≠ 0).card := by
  rw [Finset.card_eq_sum_ones, sum_filter]
  simp only [wt, nz, Ne, ite_not]


def ev (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (a x : K) : K :=
  algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (a*x))

theorem ev_add_smul (a b x : K) (r : ZMod p) :
    ev p (a + r • b) x = ev p a x + (algebraMap (ZMod p) K r) * ev p b x := by
  simp only [ev, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, map_mul]

variable [CharP K p]

open Polynomial in
theorem polar (x u : ι → K) (s : Finset ι) {e : ℕ} (he : e+1 < p)
    (h : ∀ a : K, ∑ i ∈ s, u i * ev p a (x i) ^ (e+1) = 0) (a b : K) :
    ∑ i ∈ s, u i * ev p a (x i) ^ e * ev p b (x i) = 0 := by
  classical
  let f (i : ι) : K[X] := C (ev p a (x i)) + X * C (ev p b (x i))
  let P : K[X] := ∑ i ∈ s, C (u i) * (f i)^(e+1)
  have hz : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (algebraMap (ZMod p) K).injective ?_ ?_
    · intro r
      simpa only [P,f,eval_finsetSum,eval_pow,eval_C,eval_mul,eval_add,eval_X,ev_add_smul]
         using h (a+r • b)
    · rw [ZMod.card]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) he
      intro i _
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_pow]
      have hdeg : (f i).natDegree ≤ 1 := by
        apply natDegree_add_le_of_degree_le
        · simp
        · apply (natDegree_mul_le).trans
          simp
      simpa using Nat.mul_le_mul_left (e+1) hdeg
  have hd : eval 0 (derivative P) = 0 := by rw [hz]; simp
  simp only [P,f,derivative_sum,derivative_pow,derivative_add,derivative_C,
    derivative_mul,derivative_X,mul_zero,zero_add,add_zero,one_mul,Nat.add_sub_cancel,
    eval_finsetSum,eval_mul,eval_pow,eval_C,eval_add,eval_X,zero_mul] at hd
  have he0 : ((e+1:ℕ):K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) he
  apply (mul_eq_zero.mp (show ((e+1:ℕ):K) *
    ∑ i ∈ s, u i * ev p a (x i)^e * ev p b (x i) = 0 from ?_)).resolve_left he0
  rw [mul_sum]
  convert hd using 1
  refine sum_congr rfl fun i _ => ?_
  ring

variable [FiniteDimensional (ZMod p) K]

theorem trace_extract (x u : ι → K) (s : Finset ι) (j : ℕ)
    (h : ∀ b : K, ∑ i ∈ s, u i * ev p b (x i) = 0) :
    ∑ i ∈ s, u i * x i ^ (p^j) = 0 := by
  classical
  let B := Module.finBasis (ZMod p) K
  have expand (z : K) :
      z ^ (p^j) = ∑ k, ev p (B k) z * (B.traceDual k) ^ (p^j) := by
    have hh := congrArg (iterateFrobenius K p j) (B.traceDual.sum_repr z).symm
    rw [map_sum, iterateFrobenius_def] at hh
    refine hh.trans (sum_congr rfl fun k _ => ?_)
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def, map_mul,
      iterateFrobenius_def, iterateFrobenius_def, ← map_pow, show z * B k = B k * z by ring]
    have hp (a : ZMod p) : a^(p^j) = a := by
      have hq := FiniteField.pow_card_pow j a
      rw [ZMod.card] at hq
      exact hq
    rw [hp]
    rfl
  simp_rw [fun i => expand (x i), mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp_rw [← mul_assoc, ← sum_mul, h, zero_mul]


theorem pull (x u : ι → K) (s : Finset ι) (L : List ℕ) (hL : L.length < p)
    (h : ∀ a : K, ∑ i ∈ s, u i * ev p a (x i) ^ L.length = 0) :
    ∑ i ∈ s, u i * x i ^ (L.map (p ^ ·)).sum = 0 := by
  induction L generalizing u with
  | nil => simpa using h 0
  | cons j L ih =>
    rw [List.map_cons, List.sum_cons]
    have hstep (a : K) :
        ∑ i ∈ s, (u i * x i^(p^j)) * ev p a (x i)^L.length = 0 := by
      have hh : ∀ b : K, ∑ i ∈ s, (u i * ev p a (x i)^L.length) * ev p b (x i) = 0 :=
        fun b => polar x u s (e:=L.length) hL h a b
      have ht := trace_extract x (fun i => u i * ev p a (x i)^L.length) s j hh
      refine Eq.trans (sum_congr rfl ?_) ht
      intro i _
      ring
    have hh := ih (fun i => u i * x i^(p^j)) (by simp at hL; omega) hstep
    simpa only [pow_add,mul_assoc] using hh


omit [CharP K p] [FiniteDimensional (ZMod p) K] in
theorem ev_pow (b z : K) : ev p b z ^ (p-1) =
    if Algebra.trace (ZMod p) K (b*z) ≠ 0 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  unfold ev
  rw [← map_pow]
  split
  · rename_i h
    have hg := FiniteField.pow_card_sub_one_eq_one _ h
    rw [ZMod.card] at hg
    rw [hg, map_one]
  · rename_i h
    rw [not_not.mp h, zero_pow (by omega), map_zero]

theorem vanish (x : ι → K) (s : Finset ι) (d : ℕ)
    (h : ∀ a : K, p^d ∣ wt p x s a)
    (hs : d = 0 → p ∣ s.card) (L : List ℕ) (hL : L.length = d * (p-1)) :
    ∑ i ∈ s, x i ^ (L.map (p ^ ·)).sum = 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  induction d generalizing s L with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by simpa using hL)
    simp [this, (CharP.cast_eq_zero_iff K p _).mpr (hs rfl)]
  | succ d ih =>
    let A := L.take (p-1)
    let B := L.drop (p-1)
    rw [Nat.succ_mul] at hL
    have ha : A.length = p-1 := by simp [A, List.length_take, hL]
    have hb : B.length = d * (p-1) := by simp [B,List.length_drop,hL]
    let u (i : ι) := x i ^ (B.map (p ^ ·)).sum
    have hh (b : K) : ∑ i ∈ s, u i * ev p b (x i) ^ A.length = 0 := by
      have hd := slice_dvd x s b d h
      have hc (h0 : d = 0) : p ∣ (s.filter fun i => Algebra.trace (ZMod p) K (b*x i) ≠ 0).card := by
        have ht := h b
        rw [h0, zero_add, pow_one] at ht
        rwa [wt_count] at ht
      have ht := ih _ hd hc B hb
      rw [sum_filter] at ht
      simp only [ha, ev_pow, mul_ite, mul_one, mul_zero, u]
      exact ht
    have hv := pull x u s A (by omega) hh
    have hl : (L.map (p ^ ·)).sum = (B.map (p ^ ·)).sum + (A.map (p ^ ·)).sum := by
      have hy : (L.map (p ^ ·)).sum = ((A ++ B).map (p ^ ·)).sum :=
        congrArg (fun q : List ℕ => (q.map (p ^ ·)).sum) (List.take_append_drop (p-1) L).symm
      rw [hy, List.map_append, List.sum_append, add_comm]
    simp only [hl, pow_add]
    exact hv


theorem trace_bound {m len n z : ℕ} (hz : 0 < z)
    (hlenp : ¬p ∣ len) (hN : len ∣ n) (ξ : GaloisField p m)
    (hξ : IsPrimitiveRoot ξ len) (L : List ℕ)
    (ll : L.length = z * (p-1)) (hl : (L.map (p ^ ·)).sum = n)
    (h : ∀ a, p^z ∣ weight (len:=len) ξ a) : False := by
  classical
  let x (i : Fin len) := ξ ^ i.val
  have hw (a : GaloisField p m) : p^z ∣ wt p x univ a := by
    rw [wt_count]
    exact h a
  have hh := vanish x univ z hw (by omega) L ll
  rw [hl] at hh
  have hpow : ξ ^ n = 1 := by
    obtain ⟨d,rfl⟩ := hN
    rw [pow_mul, hξ.pow_eq_one, one_pow]
  have key (i : Fin len) : x i ^ n = 1 := by
    rw [show x i = ξ ^ i.val from rfl, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  simp only [key, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  exact hlenp ((CharP.cast_eq_zero_iff (GaloisField p m) p len).mp hh)

end
end TraceOrbit

namespace TraceOrbit
open Finset
open OMA.S_oeis_a205798
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [Algebra (ZMod p) K]
variable {ι : Type}

/-- A sum of b (possibly repeated) powers of p. -/
def Enc (p n b : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = b ∧ (L.map (p ^ ·)).sum = n

variable {a b d n u j k : ℕ}
omit [Fact p.Prime] in
theorem Enc.add {c e : ℕ} (ha : Enc p a b) (hc : Enc p c e) : Enc p (a+c) (b+e) := by
  obtain ⟨A,ha,ha'⟩ := ha
  obtain ⟨C,hc,hc'⟩ := hc
  exact ⟨A ++ C, by simp [ha,hc], by simp [ha',hc']⟩

omit [Fact p.Prime] in
theorem Enc.scale (h : Enc p a b) (d : ℕ) : Enc p (p^d*a) b := by
  obtain ⟨A,ha,ha'⟩ := h
  refine ⟨A.map (d+·), by simp [ha], ?_⟩
  rw [← ha',List.map_map]
  clear ha ha'
  induction A with
  | nil => simp
  | cons t A ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, pow_add, mul_add] at *
    rw [ih]

def digitCost (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e+1, n => n % p + digitCost p e (n/p)

omit [Fact p.Prime] in
theorem of_digits (hp : 1 < p) (hd : n < p^d) : Enc p n (digitCost p d n) := by
  induction d generalizing n with
  | zero =>
    have hn : n = 0 := by simp at hd; exact hd
    exact ⟨[], by simp [digitCost], by simp [hn]⟩
  | succ d ih =>
    have hdiv : n/p < p^d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rwa [pow_succ] at hd
    have h1 : Enc p (n%p) (n%p) := by
      refine ⟨List.replicate (n%p) 0, by simp, ?_⟩
      simp [List.map_replicate,List.sum_replicate]
    have hh := h1.add ((ih hdiv).scale 1)
    simpa only [pow_one, Nat.mod_add_div, digitCost] using hh

omit [Fact p.Prime] in
theorem repeat_digits (hp : 1 < p) (en : Enc p n b)
    (he : u*n = j*(p^d-1)) (s : ℕ) :
    ∃ N, Enc p N (s*b) ∧ u*N = j*(p^(d*s)-1) := by
  induction s with
  | zero => exact ⟨0, ⟨[],by simp,by simp⟩, by simp⟩
  | succ s ih =>
    obtain ⟨N,hN,hu⟩ := ih
    rw [Nat.succ_mul]
    refine ⟨N+p^(d*s)*n,hN.add (en.scale _),?_⟩
    have hg : p^(d*(s+1))-1 = (p^(d*s)-1) + p^(d*s)*(p^d-1) := by
      rw [mul_add,mul_one,pow_add,Nat.mul_sub_left_distrib,mul_one]
      have hn : 0 < p^(d*s) := by positivity
      have ht : p^(d*s) ≤ p^(d*s)*p^d := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [hg,mul_add u,hu,mul_left_comm u,he]
    ring

omit [Fact p.Prime] in
theorem period_bound {M m : ℕ} (h0 : 1 < M) (hd : 0 < d)
    (he : p^d % M = 1) (hmin : ∀ i : Fin d, 0 < i.val → p^i.val % M ≠ 1)
    (hp : 1 < p) (hm : M ∣ p^m-1) : d ∣ m := by
  have hpos : 1 ≤ p^m := Nat.one_le_pow _ _ (by omega)
  have hh : p^m % M = 1 := by
    calc
      _ = ((p^m-1)+1) % M := by rw [Nat.sub_add_cancel hpos]
      _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,
        Nat.mod_eq_of_lt h0,zero_add,Nat.mod_eq_of_lt h0]
  have hh' : p^(m%d) % M = 1 := by
    calc
      _ = p^m % M := by
        conv_rhs => rw [← Nat.mod_add_div m d, pow_add, pow_mul,
          Nat.mul_mod, Nat.pow_mod (p^d), he, one_pow,Nat.mod_eq_of_lt h0,mul_one,Nat.mod_mod]
      _ = 1 := hh
  by_contra hc
  exact hmin ⟨m%d,Nat.mod_lt m hd⟩ (Nat.pos_of_ne_zero (fun h => hc (Nat.dvd_of_mod_eq_zero h))) hh'


omit [Fact p.Prime] in
theorem gap_forces_power {m c h z u v : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hc : 0 < c) (hcu : c < u) (hh : 0 < h)
    (moment : p*c*(u-c)*h^2 = (u-1)*p^(m-1))
    (hv : p^v ∣ u-1) (hz : 2*z ≤ m)
    (large : u^2 < 4 * p^(m-2*z+v)) : p^z ∣ h := by
  have hu : 0 < u-c := by omega
  have h0 : p^(v+(m-1)) ∣ p * (c*(u-c)) * h^2 := by
    rw [pow_add, ← mul_assoc p c,moment]
    exact mul_dvd_mul hv dvd_rfl
  have hc0 : c*(u-c) ≠ 0 := by positivity
  have h1 : 4 * (c*(u-c)) ≤ u^2 := by
    have he := Nat.add_sub_of_le hcu.le
    conv_rhs => rw [← he]
    have ht : ∀ a b : ℕ, 4 * (a*b) ≤ (a+b)^2 := by
      intro a b
      rcases le_total a b with hab|hab
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
        nlinarith
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
        nlinarith
    exact ht _ _
  have hlo : c*(u-c) < p^(m-2*z+v) := by omega
  have hf : (c*(u-c)).factorization p < m-2*z+v := by
    by_contra! ht
    exact (not_le.mpr hlo) (Nat.le_of_dvd (by positivity)
      ((hp.pow_dvd_iff_le_factorization hc0).mpr ht))
  rw [hp.pow_dvd_iff_le_factorization (by have := hp.pos; positivity),
    Nat.factorization_mul (mul_ne_zero hp.ne_zero hc0) (by positivity),
    Nat.factorization_mul hp.ne_zero hc0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, hp.factorization_self,
    Finsupp.smul_apply, smul_eq_mul] at h0
  rw [hp.pow_dvd_iff_le_factorization hh.ne']
  omega

omit [Fact p.Prime] in
theorem indiv {m : ℕ} (hp : p.Prime) (hm : 0 < m) : ¬p ∣ p^m-1 := by
  intro h
  have h0 : p ∣ p^m := dvd_pow_self p hm.ne'
  have h1 : 1 ≤ p^m := Nat.one_le_pow _ _ hp.pos
  have := (Nat.dvd_add_right h).mp (show p ∣ (p^m - 1) + 1 by rwa [Nat.sub_add_cancel h1])
  exact hp.not_dvd_one this

theorem both_weights {m len u A h c z : ℕ}
    (pu : ¬p ∣ u) (hz : 2*z ≤ m) (hm : 0 < m)
    (eqn : u*A+c*h = p^(m-1)) (hgap : p^z ∣ h)
    (ξ : GaloisField p m)
    (he : {v : ℕ | 0 < v ∧ ∃ α, weight (len:=len) ξ α=v} = {(p-1)*A,(p-1)*(A+h)})
    (a : GaloisField p m) : p^z ∣ weight (len:=len) ξ a := by
  have hu : p.Coprime u := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr pu
  have hae : p^z ∣ A := by
    apply (hu.pow_left z).dvd_of_dvd_mul_left
    rw [← Nat.dvd_add_left (dvd_mul_of_dvd_right hgap c), eqn]
    exact pow_dvd_pow _ (by omega)
  by_cases hn : weight (len:=len) ξ a = 0
  · rw [hn]
    exact dvd_zero _
  have hv : weight (len:=len) ξ a ∈ {v : ℕ | 0 < v ∧ ∃ α, weight (len:=len) ξ α = v} :=
    ⟨Nat.pos_of_ne_zero hn, a, rfl⟩
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with H|H
  · rw [H]
    exact dvd_mul_of_dvd_right hae _
  · rw [H]
    exact dvd_mul_of_dvd_right (dvd_add hae hgap) _


def certified (p u : ℕ) : Prop :=
  ∃ d t j a v : ℕ,
    let n := (p^d-1)*j/u
    1 < d ∧ 1 < u ∧ 1 < u*(p-1) ∧ p^d % (u*(p-1)) = 1 ∧
    (∀ i : Fin d, 0 < i.val → p^i.val % (u*(p-1)) ≠ 1) ∧
    0 < t ∧ 2*t ≤ d ∧ n < p^d ∧ digitCost p d n = t*(p-1) ∧
    u*n = j*(p^d-1) ∧
    (a = 1 ∨ a = 3 ∧ p^d-1 = u*(p-1)) ∧
    p^v ∣ u-1 ∧ u^2 < 4 * p^((d-2*t)*a+v)

theorem check_pairs {P U : ℕ}
    (h : (P,U) ∈ ([(2,7),(7,9),(3,13),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(41,46),(37,49),(11,49)] : List (ℕ×ℕ))) : certified P U := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨3,1,1,3,1,by decide⟩
  · exact ⟨9,3,3,1,0,by decide⟩
  · exact ⟨3,1,1,3,1,by decide⟩
  · exact ⟨10,3,1,1,0,by decide⟩
  · exact ⟨25,5,5,1,0,by decide⟩
  · exact ⟨27,9,9,1,0,by decide⟩
  · exact ⟨3,1,1,3,1,by decide⟩
  · exact ⟨15,6,1,1,0,by decide⟩
  · exact ⟨5,1,1,3,1,by decide⟩
  · exact ⟨15,5,11,1,0,by decide⟩
  · exact ⟨22,8,2,1,0,by decide⟩
  · exact ⟨21,7,7,1,0,by decide⟩
  · exact ⟨21,7,7,1,0,by decide⟩


omit [Fact p.Prime] in
theorem from_cert {m len u : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hu : u*len = p^m-1)
    (hdiv : p-1 ∣ len) (minimal : ∀ r : ℕ, 0 < r → r < m → ¬len ∣ p^r-1)
    (odd : Odd m) (hc : certified p u) :
    ∃ z v N, 0 < z ∧ 2*z ≤ m ∧ p^v ∣ u-1 ∧ u^2 < 4 * p^(m-2*z+v) ∧
      len ∣ N ∧ Enc p N (z*(p-1)) := by
  obtain ⟨d,t,j,a,v,hc⟩ := hc
  let n := (p^d-1)*j/u
  dsimp only at hc
  obtain ⟨hd,hu1,hmo,hpow,hmin,ht,htd,hn,he,hnj,ha,hv,hb⟩ := hc
  have divM : u*(p-1) ∣ p^m-1 := hu ▸ mul_dvd_mul_left u hdiv
  obtain ⟨s,es⟩ := period_bound hmo (by omega) hpow hmin hp.one_lt divM
  have hs : 0 < s := Nat.pos_of_ne_zero (by intro hs; simp [hs] at es;omega)
  have has : a ≤ s := by
    rcases ha with rfl|⟨rfl,hsub⟩
    · exact hs
    have hs1 : s ≠ 1 := by
      intro hs1
      have hm' : m = d := by simpa [hs1] using es
      have hl : len = p-1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u)
        (by simpa only [hm', hsub] using hu)
      exact minimal 1 (by decide) (by omega) (by rw [pow_one,hl])
    have hs2 : s ≠ 2 := by
      intro hs2
      rw [es,hs2] at odd
      exact (Nat.not_odd_iff_even.mpr (even_two.mul_left d)) odd
    omega
  have hcost : Enc p n (t*(p-1)) := he ▸ of_digits hp.one_lt hn
  obtain ⟨N,hen,heq⟩ := repeat_digits hp.one_lt hcost hnj s
  rw [← es, ← hu, mul_left_comm j u] at heq
  refine ⟨s*t, v, N, by positivity, ?_, hv, ?_, ?_, ?_⟩
  · rw [es,mul_comm s t]
    simpa only [mul_assoc] using Nat.mul_le_mul_right s htd
  · refine hb.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos ?_))
    rw [es, mul_comm s t, ← mul_assoc, ← Nat.sub_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ has) _
  · have hh := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) heq
    exact ⟨j, hh.trans (mul_comm j len)⟩
  · rwa [mul_assoc]

end
end TraceOrbit

theorem OMA.solution : OMA.R_oeis_a205798_R1.H1 := by
  intro p m len hp hm _ hlen hdiv hmin u _ ho hpairs ξ hξ A h c _ hh hc hcu he1 he2 eq
  have hp' : p.Prime := hp.out
  have he : u*len = p^m-1 := Nat.div_mul_cancel hlen
  obtain ⟨z,v,N,hz,hzm,hv,hbd,hN,L,hL,hS⟩ := TraceOrbit.from_cert hp' hm he hdiv hmin ho
    (TraceOrbit.check_pairs hpairs)
  have hd := TraceOrbit.gap_forces_power hp' hm hc hcu hh he2 hv hzm hbd
  have hn : ¬p ∣ u := fun h => TraceOrbit.indiv hp' hm (he ▸ dvd_mul_of_dvd_left h len)
  have hn' : ¬p ∣ len := fun h => TraceOrbit.indiv hp' hm (dvd_trans h hlen)
  exact TraceOrbit.trace_bound hz hn' hN ξ hξ L hL hS
    (TraceOrbit.both_weights hn hzm hm he1 hd ξ eq)
