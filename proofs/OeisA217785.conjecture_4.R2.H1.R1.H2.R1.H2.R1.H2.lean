import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GearoidDC (odd-degree specialization and removal of block hypotheses)
-- Credit: @leepavelich, @Eloitor, @MrSeizy, @para1lel, mild-lichen and TheSil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA217785.conjecture_4.R2.H2.R2.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273356
-- The imported odd-degree reduction is @leepavelich's #273001.

/-!
# Primitivity from the second neighbor of an odd degree

Only the shifted neighbor n+2 is needed. It has a proper prime factor
above three unless it is prime or a power of three. A factor of any
multiplicity suffices for the inertia argument. Thus neither the putative
block sizes nor the divisibility hypotheses on them enter the proof.

The definitions of Primitive, the finite-order wrappers, and the proof
through SunFull.primitive below are adapted from the indicated even-degree
proof, which builds on #273356 and #265466. We reuse the Newton polygon
and inertia lemmas already available in the odd-degree reduction.
The short-orbit idea for a prime exactly dividing n+1 was contributed by
mild-lichen (SwarmMemo 87a19ce8). See also TheSil's mse_3218248.
-/

namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical

def Primitive (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

end SunFamilies

/- Finite orders at a prime of a Dedekind domain. -/
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

def Exact (P : Ideal R) (x : R) (m : ℕ) : Prop := x ∈ P^m ∧ x ∉ P^(m+1)

noncomputable def ord (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

omit hp in
lemma Exact.eq (h : Exact P x m) : ord P x = m :=
  exact_eq h

lemma exact_ord_at (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : Exact P x (ord P x) :=
  exact_ord P hx

omit hp in
lemma Exact.unique (h : Exact P x m) (g : Exact P x n) : m = n :=
  exact_unique h g

lemma Exact.mul (h : Exact P x m) (g : Exact P y n) (h0 : P ≠ ⊥) : Exact P (x*y) (m+n) :=
  exact_mul h g h0

omit [IsDedekindDomain R] hp in
lemma unit_at (hx : x ∉ P) : Exact P x 0 :=
  unit hx

lemma Exact.pow (h : Exact P x m) (h0 : P ≠ ⊥) (k : ℕ) : Exact P (x^k) (k*m) :=
  exact_pow h h0 k

omit [IsDedekindDomain R] hp in
lemma Exact.pos (h : Exact P x m) : 0 < m ↔ x ∈ P :=
  exact_pos h

omit [IsDedekindDomain R] hp in
lemma Exact.nz (h : Exact P x m) : x ≠ 0 :=
  exact_nz h

omit [IsDedekindDomain R] hp in
lemma Exact.lower (h : Exact P x m) (hn : n ≤ m) : x ∈ P^n :=
  exact_lower h hn

omit [IsDedekindDomain R] hp in
lemma Exact.add_hi (h : Exact P x m) (hy : y ∈ P^(m+1)) : Exact P (x+y) m :=
  exact_add_hi h hy

lemma Exact.div (h : Exact P (x*y) n) (g : Exact P x m) (h0 : P ≠ ⊥) :
    m ≤ n ∧ Exact P y (n-m) :=
  exact_div h g h0

def width (p i : ℕ) := if i = 0 then p-2 else p^i*(p-1)

end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma ram_exact_at (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Exact P (p : 𝓞 L) (P.ramificationIdx ℤ) :=
  ram_exact P

lemma nat_exact_at (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    Exact P (n : 𝓞 L) (n.factorization p * P.ramificationIdx ℤ) :=
  nat_exact P hn

omit hP in
lemma exact_smul_at (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : Exact P x m) :
    Exact P (σ.val • x) m :=
  exact_smul σ hx

end SunNewton

namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

omit [Fintype A] in
lemma exact_prod_at (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) : Exact P (∏ i ∈ s, x i) (∑ i ∈ s, w i) :=
  exact_prod h0 x w hw s

end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order_at (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e :=
  root_order hp2 ha he hr ht hd

end SunNewton

namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit_at (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ :=
  level_orbit hp2 ha hc x hx hu he hr hj P

end SunNewton

namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma residue (hy : y-1 ∈ Q^s) (h : x-y ∈ Q^s) (p : ℕ) (c : R) :
    y^(p-1)+(x-y)*c-1 ∈ Q^s := by
  convert (Q^s).add_mem (unit_diff hy (p-1)) (Ideal.mul_mem_right c _ h) using 1
  ring

lemma slow (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d+e < p*d) (a : ℕ) :
    Exact Q (x^(p^a)-y^(p^a)) (d+a*e) := by
  induction a generalizing x y d with
  | zero => simpa using hd
  | succ a ih =>
    have hpos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hl)
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have hh : y^(p-1)+(x-y)*c-1 ∈ Q := by
      simpa using residue (s := 1) (by simpa using hy) (by simpa using hd.pos.mp hpos) p c
    have hu : y^(p-1)+(x-y)*c ∉ Q := by
      intro h
      have h1 := Q.sub_mem h hh
      rw [sub_sub_cancel] at h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have ht := ((he.mul hd h0).mul (unit_at hu) h0)
    rw [add_zero,add_comm e] at ht
    have ht' : Exact Q (x^p-y^p) (d+e) := by
      rw [hc,add_comm]
      exact ht.add_hi ((hd.pow h0 p).lower hl)
    have hh' : d+e+e < p*(d+e) := by
      have := Nat.le_mul_of_pos_left e hp.pos
      rw [mul_add]
      omega
    rw [pow_succ' p,pow_mul x,pow_mul y,Nat.succ_mul,show d+(a*e+e)=d+e+a*e by omega]
    exact ih (by simpa using unit_diff (s := 1) (by simpa using hy : y-1 ∈ Q^1) p) ht' hh'

lemma descend_slow (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hy : y-1 ∈ Q) (hd : x-y ∈ Q^e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+2)*e)) : x-y ∈ Q^(2*e) := by
  by_cases hz : x-y = 0
  · simp [hz]
  have hx := exact_ord_at Q hz
  have hl : e ≤ ord Q (x-y) := le_of_not_gt fun h => hx.2 (Ideal.pow_le_pow_right h hd)
  by_contra hn
  have ht : ord Q (x-y) < 2*e := lt_of_not_ge (fun h => hn (hx.lower h))
  have hδ : ord Q (x-y)+e < p*ord Q (x-y) := by
    have := Nat.mul_le_mul_right (ord Q (x-y)) (show 3 ≤ p by omega)
    omega
  apply (slow hp he h0 hy hx hδ a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma threshold (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : (p-1)*d = e)
    (ha : x^(p^(a+1))-y^(p^(a+1)) ∈ Q^((a+2)*e)) :
    (x-y)^(p-1)+(p:R) ∈ Q^(e+s) := by
  have h2 : d+s ≤ e := by
    have := Nat.mul_le_mul_right d (show 2 ≤ p-1 by omega)
    omega
  have hpd : p*d = e+d := by rw [← hl,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
  have ht := SunLayer.pow_error hp he.1 hd.1 (by omega : e ≤ p*d) (by omega)
  rw [pow_succ' p,pow_mul x,pow_mul y] at ha
  have hy' : y^p-1 ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) (unit_diff hy p)
  have h1 := descend_slow hp hp3 he h0 hy' ht ha
  apply cancel h0 hd
  obtain ⟨c,hc⟩ := SunLayer.shift hp x y
  have hh := mem_mul (mem_mul he.1 hd.1) (residue hy (hd.lower hs') p c)
  rw [show e+d+s = d+(e+s) by omega] at hh
  rw [hc] at h1
  convert (Q^(d+(e+s))).sub_mem (Ideal.pow_le_pow_right
    (by omega : d+(e+s) ≤ 2*e) h1) hh using 1
  rw [mul_add (x-y),← pow_succ',Nat.sub_add_cancel hp.pos]
  ring

lemma fast (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hd : Exact Q (x-y) d) (hl : (p-1)*d < e) : Exact Q (x^p-y^p) (p*d) := by
  rw [Nat.sub_mul,one_mul] at hl
  have ht := near_pow hp he.1 hd.1
  simpa using (hd.pow h0 p).add_hi (Ideal.pow_le_pow_right (by omega : p*d+1 ≤ e+d) ht)

lemma early {r : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) : (p-1)*d ≤ e := by
  by_contra! h
  rw [Nat.sub_mul,one_mul] at h
  apply (slow hp he h0 hy hd (by omega) a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma large_index (hp : 3 < p) (j : ℕ) : 2 ≤ p^j*(p-1) :=
  le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

omit [IsDedekindDomain R] hQ in
lemma rewind (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ 2*d) (hd : x-y ∈ Q^d) (hd' : x^p-y^p ∈ Q^(p*d))
    (hr : (x^p-y^p)^(p^j*(p-1))+(p:R) ∈ Q^(e+s)) :
    (x-y)^(p^(j+1)*(p-1))+(p:R) ∈ Q^(e+s) := by
  have hv := pow_improve hd' (mem_pow hd p) (near_pow hp he hd) (large_index hp3 j)
  have := Nat.le_mul_of_pos_left d hp.pos
  have hh := Ideal.pow_le_pow_right (by omega : e+s ≤ e+d+p*d) hv
  rw [← pow_mul,← mul_assoc,← pow_succ' p j] at hh
  convert (Q^(e+s)).sub_mem hr hh using 1
  ring

set_option maxHeartbeats 700000 in
lemma path {r : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) :
    ∃ j < a, p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  induction a generalizing x y d r with
  | zero =>
    simp only [pow_zero,pow_one,zero_add] at ha
    exact (hd.2 (Ideal.pow_le_pow_right hl ha)).elim
  | succ a ih =>
    have hy' : y-1 ∈ Q := by
      simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) hy
    rcases (early hp he h0 hy' hd hl ha).eq_or_lt with hh|hh
    · refine ⟨0,by omega,?_,?_⟩
      · simpa using hh
      · simpa using threshold (a := a) hp hp3 he h0 hs hs' hy hd hh
          (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) ha)
    have hd' := fast hp he h0 hd hh
    have h2 : 2*d ≤ (p-1)*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul,one_mul] at hh h2
    rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
    obtain ⟨j,hj,hj',hj''⟩ := ih (r := r+1) (by omega) (by omega) (unit_diff hy p) hd'
      (by have := Nat.mul_le_mul_right e (show 2 ≤ r+1 by omega);omega)
      (by rwa [show a+(r+1)=a+1+r by omega])
    exact ⟨j+1,by omega,by rw [pow_succ'];convert hj' using 1;ring,
      rewind hp hp3 he.1 (by omega) hd.1 hd'.1 hj''⟩

lemma near_path (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ 2*d) (ha0 : 0 < a)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : p*d < e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^(a*e)) :
    ∃ j < a, 0 < j ∧ p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
  have hd' := fast hp he h0 hd (by rw [Nat.sub_mul,one_mul];omega)
  rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
  have hsd : s ≤ p*d := hs'.trans (Nat.mul_le_mul_right d hp.two_le)
  obtain ⟨j,hj,hj',hj''⟩ := path (r := 1) le_rfl hp hp3 he h0 hs hsd
    (unit_diff hy p) hd' (by simpa using hl) ha
  exact ⟨j+1,by omega,by omega,by rw [pow_succ'];convert hj' using 1;ring,
    rewind hp hp3 he.1 hs' hd.1 hd'.1 hj''⟩
end SunFull

/- The leading ratio of equal-order differences is a prime-field digit. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {p w : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] in
lemma digit {j : ℕ}
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx : Exact Q x w) (hy : Exact Q y w)
    (hl : x^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1))
    (hl' : y^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1)) :
    ∃ c : ℕ, (c : 𝓞 L) ∉ Q ∧ y-(c:𝓞 L)*x ∈ Q^(w+1) := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*(p-1)
  have h0 := over_ne p Q
  obtain ⟨u,hu⟩ := expand hx hy.1 h0
  have hxu : u*x ∈ Q^w := Ideal.mul_mem_left _ _ hx.1
  have hpow := pow_scale hy.1 hxu hu D
  rw [mul_pow,show D*w=e from hidx] at hpow
  have ht : x^D*(u^D-1) ∈ Q^(e+1) := by
    have hm := (Q^(e+1)).sub_mem ((Q^(e+1)).sub_mem hl' hl) hpow
    convert hm using 1
    unfold D
    ring
  have hxe := hx.pow h0 D
  rw [show D*w=e from hidx] at hxe
  have hz : u^D-1 ∈ Q := by simpa using cancel (w := 1) h0 hxe ht
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hqu : (q u)^D = 1 := by
    rw [← map_pow,← map_one q,Ideal.Quotient.eq]
    exact hz
  have hlow : (q u)^(p-1) = 1 := by
    have h : ((q u)^(p-1)-1)^(p^j) = 0 := by
      rw [sub_pow_char_pow,one_pow,← pow_mul,mul_comm (p-1),hqu,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  obtain ⟨c,hc,hc'⟩ := prime_field (p := p) (q u) (by rw [mul_comm,pow_mul,hlow,one_pow])
  rw [← map_natCast q] at hc hc'
  refine ⟨c,mt Ideal.Quotient.eq_zero_iff_mem.mpr hc',?_⟩
  have hm := Ideal.mul_mem_mul hx.1 (Ideal.Quotient.eq.mp hc)
  rw [← pow_succ] at hm
  convert (Q^(w+1)).sub_mem hu hm using 1
  ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma travel (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hx : Exact Q (x-1) w) (hl : p^k*w < e) :
    Exact Q (x^(p^k)-1) (p^k*w) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ'] at hl ⊢
    have hh : p^k*w < e := lt_of_le_of_lt
      (by rw [mul_assoc];exact Nat.le_mul_of_pos_left _ hp.pos) hl
    have hd := fast hp he h0 (ih hh) (by rw [Nat.sub_mul,one_mul];rw [mul_assoc] at hl;omega)
    rw [mul_comm p (p^k),pow_mul x,mul_comm (p^k) p,mul_assoc]
    simpa using hd

lemma reconstruct (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (ha : 0 < a) (hd : 0 < d) (hx : Exact Q (x-1) d)
    (hl : p*d < e) (hidx : p^j*(p-1)*d=e) (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+2*d) := by
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp hp3 he h0 (by omega : 0 < 2*d) le_rfl ha
    (by simp : (1:R)-1 ∈ Q^(2*d)) hx hl (by simpa)
  rw [Nat.eq_of_mul_eq_mul_right hd (hidx.trans hk.symm)]
  exact hk'

omit [IsDedekindDomain R] hQ in
lemma lift_digit (hy : y-1 ∈ Q) (hu : 0 < d)
    (hx : Exact Q (x-1) d) (c : ℕ) :
    y*(x^c-1)-(c:R)*(x-1) ∈ Q^(d+1) := by
  have ht := linear 1 hx.1 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
  have hh := Ideal.mul_mem_mul (unit_diff hx.1 c) hy
  rw [← pow_succ] at hh
  convert (Q^(d+1)).add_mem hh (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) ht) using 1
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
lemma improve (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hwd : w ≤ d)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hl : p*d < Q.ramificationIdx ℤ) (c : ℕ) (hc : Exact Q (y-x^c) d) :
    ∃ b : ℕ, y-x^b ∈ Q^(d+1) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have he := ram_exact_at (p := p) Q
  have hxc : x^c-1 ∈ Q^1 := unit_diff (hx.lower hw) c
  have ht : y^(p^a)-(x^c)^(p^a) ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm c,pow_mul x]
    simpa using (Q^(a*e)).sub_mem hy' (unit_diff hx' c)
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1) (by omega) ha hxc hc hl ht
  have hk1 : p^k*(p-1) ≤ p^j*(p-1) := by
    apply le_of_mul_le_mul_right _ hw
    rw [hidx,← hk]
    exact Nat.mul_le_mul_left _ hwd
  have hkj : k ≤ j := by
    have h1 := le_of_mul_le_mul_right hk1 (by omega : 0 < p-1)
    exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp h1
  have hd : p^(j-k)*w = d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.out.pos k) (by omega : 0 < p-1))
    rw [hk,← hidx,← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj]
  have hd0 : 0 < d := by omega
  have hv := travel hp.out he h0 hx (k := j-k) (by rw [hd];exact lt_of_le_of_lt (Nat.le_mul_of_pos_left d hp.out.pos) hl)
  rw [hd] at hv
  have hv' : (x^(p^(j-k)))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^(j-k)),pow_mul x]
    exact unit_diff hx' _
  have hr := reconstruct hp.out hp3 he h0 ha hd0 hv hl hk hv'
  obtain ⟨u,_,hu⟩ := digit hk hv hc (Ideal.pow_le_pow_right (by omega :
    Q.ramificationIdx ℤ+1 ≤ Q.ramificationIdx ℤ+2*d) hr) hk'
  refine ⟨c+p^(j-k)*u,?_⟩
  rw [pow_add x,pow_mul x]
  have h1 := lift_digit (by simpa using hxc : x^c-1 ∈ Q) hd0 hv u
  convert (Q^(d+1)).sub_mem hu h1 using 1
  ring

omit [IsGalois ℚ L] in
lemma exponent (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hwd : w ≤ d) (hl : p*d ≤ Q.ramificationIdx ℤ) :
    ∃ c : ℕ, y-x^c ∈ Q^d := by
  induction d,hwd using Nat.le_induction with
  | base => exact ⟨0,by simpa using hy.1⟩
  | succ d hd ih =>
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) hp.out.pos) hl
    obtain ⟨c,hc⟩ := ih hlt.le
    by_cases h : y-x^c ∈ Q^(d+1)
    · exact ⟨c,h⟩
    exact improve hp3 ha hw hd hx hidx hx' hy' hlt c ⟨hc,h⟩
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma amplify (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ e) (hy : y-1 ∈ Q^s) (hk : e ≤ k) (hd : x-y ∈ Q^k) (a : ℕ) :
    x^(p^a)-y^(p^a)-(p:R)^a*(x-y) ∈ Q^(a*e+k+s) := by
  induction a generalizing x y k with
  | zero => simp
  | succ a ih =>
    have hpe : e+k+s ≤ p*k := by
      have := Nat.mul_le_mul_right k (show 3 ≤ p by omega)
      omega
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have h1 := mem_mul (mem_mul he hd) (residue hy (Ideal.pow_le_pow_right (hs.trans hk) hd) p c)
    have h2 : x^p-y^p-(p:R)*(x-y) ∈ Q^(e+k+s) := by
      rw [hc]
      convert (Q^(e+k+s)).add_mem (Ideal.pow_le_pow_right hpe (mem_pow hd p)) h1 using 1
      ring
    have hv := SunLayer.pow_error hp he hd (by omega : e+k ≤ p*k) le_rfl
    have hi := ih (unit_diff hy p) (by omega : e ≤ e+k) hv
    have hh := mem_mul (mem_pow he a) h2
    rw [show a*e+(e+k+s)=(a+1)*e+k+s by ring] at hh
    rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
    rw [show a*e+(e+k)+s=(a+1)*e+k+s by ring] at hi
    convert (Q^((a+1)*e+k+s)).add_mem hi hh using 1
    ring

omit [IsDedekindDomain R] hQ in
lemma propagate (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (hs : s ≤ d) (hidx : p*d = e) (hy : y-1 ∈ Q^w) (hw : s ≤ p*w)
    (hd : x-y ∈ Q^d) {u : R} (hδ : (x-y)^p-(p:R)*u ∈ Q^(e+s)) :
    x^(p^a)-y^(p^a)-(p:R)^a*u ∈ Q^(a*e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have ht := Ideal.pow_le_pow_right (Nat.add_le_add_left hs e) (near_pow hp he hd)
  have hh : x^p-y^p-(p:R)*u ∈ Q^(e+s) := by simpa using (Q^(e+s)).add_mem ht hδ
  have hd' := SunLayer.pow_error hp he hd hidx.ge (by omega)
  have hs' : s ≤ e := hs.trans ((Nat.le_mul_of_pos_left d hp.pos).trans_eq hidx)
  have hy' : y^p-1 ∈ Q^s := by simpa using SunLayer.pow_error hp he hy hw (by omega)
  have hi := amplify hp hp3 he hs' hy' le_rfl hd' a
  rw [← Nat.succ_mul] at hi
  have h1 := mem_mul (mem_pow he a) hh
  rw [show a*e+(e+s)=(a+1)*e+s by ring] at h1
  rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
  convert (Q^((a+1)*e+s)).add_mem hi h1 using 1
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1600000 in
theorem pair (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hj : 0 < j)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hx2 : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy2 : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ)) :
    ∃ (c d : 𝓞 L), c ∉ Q ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c ∧ σ.val • d = d) ∧
      (y-1)-c*(x-1) ∈ Q^(2*w) ∧
      (y^(p^a)-1)-c*(x^(p^a)-1)-(p:𝓞 L)^a*d ∈ Q^(a*Q.ramificationIdx ℤ+2*w) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let e := Q.ramificationIdx ℤ
  let k := p^j*(p-1)
  have hk : 2 ≤ k := large_index hp3 j
  have hkw : 2*w ≤ k*w := Nat.mul_le_mul_right w hk
  have heq : p*(k*w) = e := by unfold k e;rw [← hidx,pow_succ'];ring
  have hew : k*w ≤ e := (Nat.le_mul_of_pos_left _ hp.out.pos).trans_eq heq
  have hl : p*w < e := by rw [← heq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
  have hw' : 2*w ≤ p*w := Nat.mul_le_mul_right _ hp.out.two_le
  have h0 := over_ne p Q
  have he := ram_exact_at (p := p) Q
  obtain ⟨c,hc⟩ := exponent hp3 ha hw hx hy hidx hx2 hy2 (by omega : w ≤ k*w) heq.le
  have hxy : (y-1)-(c:𝓞 L)*(x-1) ∈ Q^(2*w) := by
    have ht := linear 1 hx.1 c
    rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
    convert (Q^(2*w)).add_mem (Ideal.pow_le_pow_right hkw hc) ht using 1
    ring
  have hcu : (c:𝓞 L) ∉ Q := by
    intro hq
    have hm := Ideal.mul_mem_mul hx.1 hq
    rw [← pow_succ,mul_comm (x-1)] at hm
    exact hy.2 (by simpa using (Q^(w+1)).add_mem (Ideal.pow_le_pow_right (by omega : w+1 ≤ 2*w) hxy) hm)
  obtain ⟨u,hu,hu'⟩ := approx (p := p) hs hidx (lt_of_lt_of_le (by decide : 0 < 2) (large_index hp3 _))
    (fun σ hσ => by rw [smul_pow',smul_sub,h σ hσ,smul_one])
    (fun σ hσ => by rw [smul_sub,h' σ hσ,smul_pow',h σ hσ]) (hx.pow h0 k) hc
  have hδ : (y-x^c)^p-(p:𝓞 L)*(-(u^p)) ∈ Q^(e+2*w) := by
    have h1 : e+2*w ≤ p*((k+1)*w) := by rw [Nat.succ_mul k,mul_add,heq]; omega
    have hh := SunLayer.pow_error hp.out he.1 hu' h1 (by unfold e at *;rw [Nat.succ_mul k];omega)
    have ht : (x-1)^(p^(j+1)*(p-1))+(p:𝓞 L) ∈ Q^(e+2*w) := reconstruct hp.out hp3 he h0 ha hw hx hl hidx (by simpa using hx2)
    rw [mul_pow,← pow_mul,show k*p=p^(j+1)*(p-1) by unfold k;ring] at hh
    convert (Q^(e+2*w)).add_mem hh (Ideal.mul_mem_left _ (u^p) ht) using 1
    ring
  have hv := propagate hp.out hp3 he.1 ha hkw heq (unit_diff hx.1 c) hw' hc hδ
  have hlast := linear 1 hx2 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one,← pow_mul,mul_comm (p^a),pow_mul x] at hlast
  have he' := Nat.le_mul_of_pos_left e ha
  have hlast' := Ideal.pow_le_pow_right
    (by unfold e at *;omega : a*e+2*w ≤ 2*(a*Q.ramificationIdx ℤ)) hlast
  refine ⟨c,-(u^p),hcu,fun σ => ⟨invariant_nat c σ,by rw [smul_neg,smul_pow',hu]⟩,hxy,?_⟩
  convert (Q^(a*e+2*w)).add_mem hv hlast' using 1
  ring
end SunFull

/- The unramified ambiguity disappears on comparison of linear terms. -/
namespace SunFull
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p k m e w : ℕ} {x y a b c d u v u' v' Y Z : R}

lemma determinant (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hw : 0 < w)
    (hx : Exact Q x w) (hc : c ∉ Q)
    (ha : u*Y-(p:R)^k*(m*(a-1)+v*x) ∈ Q^(k*e+2*w))
    (hb : u'*Z-(p:R)^k*(m*(b-1)+v'*y) ∈ Q^(k*e+2*w))
    (h1 : y-c*x ∈ Q^(2*w))
    (h2 : Z-c*Y-(p:R)^k*d ∈ Q^(k*e+2*w))
    (hf : u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q →
      u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q^(2*w)) :
    u*v'-u'*v ∈ Q := by
  let J := Q^(k*e+2*w)
  let K := Q^(2*w)
  let t := u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d
  have h3 : t + (u*v'-u'*v)*c*x ∈ K := by
    apply cancel h0 (he.pow h0 k)
    have hh := J.sub_mem (J.add_mem (Ideal.mul_mem_left J (u*u') h2)
      (Ideal.mul_mem_left J (c*u') ha)) (Ideal.mul_mem_left J u hb)
    have hh' := Ideal.mul_mem_left J (u*v') (mem_mul (he.pow h0 k).1 h1)
    convert J.sub_mem hh hh' using 1
    unfold t
    ring
  have ht : t ∈ K := by
    apply hf
    have h' := Ideal.pow_le_pow_right (by omega : 1 ≤ 2*w) h3
    rw [pow_one] at h'
    exact (Q.add_mem_iff_left (Ideal.mul_mem_left Q _ (hx.pos.mp hw))).mp h'
  have h4 := (K.add_mem_iff_right ht).mp h3
  have h5 : (u*v'-u'*v)*c ∈ Q^w := by
    apply cancel h0 hx
    rw [mul_comm x,← two_mul]
    exact h4
  have h6 : (u*v'-u'*v)*c ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) h5
  exact (Ideal.IsPrime.mem_or_mem inferInstance h6).resolve_right hc

lemma left (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m) (hx : x ∉ Q)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w)) (hy : x^m-1 ∈ Q^w)
    (h : x*Y = (p:R)^k*m*(x-1)) :
    a*Y-(p:R)^k*(m*(a-1)+1*(x^m-1)) ∈ Q^(k*e+2*w) := by
  apply cancel h0 (unit_at hx)
  rw [zero_add]
  have ht := linear_x hm hw ha (rfl : x^m-1 = x^m-1)
  have hh := mem_mul hw hy
  rw [← two_mul] at hh
  rw [mul_sub,← mul_assoc x,mul_comm x a,mul_assoc a,h]
  convert mem_mul (he.pow h0 k).1 ((Q^(2*w)).sub_mem ht hh) using 1
  ring

lemma right (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (h : Y = (p:R)^k*m*(x-1)) :
    1*Y-(p:R)^k*(m*(a-1)+a*(x^m-1)) ∈ Q^(k*e+2*w) := by
  rw [h]
  convert mem_mul (he.pow h0 k).1 (linear_x hm hw ha (rfl : x^m-1 = x^m-1)) using 1
  ring
end SunFull

/- At every positive level, isomorphic large inertia orbits lie in the same residue class. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w k j : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p^k*m → x*((x^m)^(p^k)-1) = (p:𝓞 L)^k*m*(x-1)) ∧
    (n+2 = p^k*m → (x^m)^(p^k)-1 = (p:𝓞 L)^k*m*(x-1)) := by
  constructor <;> intro h <;> rw [← pow_mul,mul_comm m,← h,← Nat.cast_pow,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

omit [IsGalois ℚ L] in
lemma high_value (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) : (x^m)^(p^k)-1 ∈ Q^(k*Q.ramificationIdx ℤ) := by
  have h0 := over_ne p Q
  have hh := ((ram_exact_at (p := p) Q).pow h0 k).1
  have ht := Ideal.mul_mem_right (x-1) _ (Ideal.mul_mem_right (m:𝓞 L) _ hh)
  rcases hN with h|h
  · rw [← (SunFull.equations hr).1 h] at ht
    apply cancel h0 (unit_at hx)
    rw [zero_add]
    exact ht
  rw [(SunFull.equations hr).2 h]
  exact ht

set_option maxHeartbeats 1400000 in
theorem high_twin (hk : 0 < k) (hj : 0 < j) (hp3 : 3 < p) (hm : 0 < m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) w) : x-y ∈ Q := by
  have h0 := over_ne p Q
  have he := ram_exact_at (p := p) Q
  obtain ⟨c,d,hc,hfix,h1,h2⟩ := SunFull.pair hp3 hk hw hj hs hidx
    (fun σ hσ => by rw [smul_pow',h σ hσ]) (fun σ hσ => by rw [smul_pow',h' σ hσ]) hx hy
    (SunFull.high_value hN hr hx0) (SunFull.high_value hN hr' hy0)
  have hs0 : 2 ≤ p^j*(p-1) := large_index hp3 j
  obtain ⟨a,ha,hxa,ha'⟩ := anchor (p := p) hs hidx hs0 h (hx.pos.mp hw)
  obtain ⟨b,hb,hyb,hb'⟩ := anchor (p := p) hs hidx hs0 h' (hy.pos.mp hw)
  have hh (z : 𝓞 L) (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z) (hm : z ∈ Q) :
      z ∈ Q^(2*w) :=
    Ideal.pow_le_pow_right (hidx ▸ Nat.mul_le_mul_right w hs0) (fixed_high (p := p) hz hm)
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have hl := SunFull.left (k := k) h0 he hm hx0 hxa ha' hx.1 ((SunFull.equations hr).1 hn)
      have hl' := SunFull.left (k := k) h0 he hm hy0 hyb hb' hy.1 ((SunFull.equations hr').1 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using hd
    · have hl := SunFull.right (k := k) h0 he hm hxa ha' ((SunFull.equations hr).2 hn)
      have hl' := SunFull.right (k := k) h0 he hm hyb hb' ((SunFull.equations hr').2 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using Q.neg_mem hd
  have hxa' : x-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hxa
  have hyb' : y-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hyb
  convert Q.sub_mem (Q.add_mem hxa' hab) hyb' using 1
  ring
end SunFull

/- A second lift changes the first-layer equation only beyond the linear term. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w k : ℕ} {x y a u : R}

lemma peel (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (hw : p*w = e) (hy : y ∈ Q^w)
    (h : u*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
    u*((y+1)^p-1)-p*m*(x-1) ∈ Q^(e+2*w) := by
  have h2 : 2*w ≤ e := hw ▸ Nat.mul_le_mul_right w hp.two_le
  let v := (y+1)^p-1
  have hv : v ∈ Q^e := by
    simpa using SunLayer.pow_error hp he.1 (x := y+1) (y := 1) (s := w) (by simpa) hw.ge (by omega : e ≤ e+w)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := amplify hp hp3 he.1 h2 (by simp : (1:R)-1 ∈ Q^(2*w)) le_rfl
    (by exact hv : (y+1)^p-1 ∈ Q^e) k
  rw [one_pow,← pow_mul,← pow_succ' p] at hh
  have hh' := Ideal.mul_mem_left _ u hh
  apply cancel h0 (he.pow h0 k)
  rw [← add_assoc]
  rw [pow_succ (p:R),pow_succ' p] at h
  rw [pow_succ' p] at hh'
  convert (Q^(k*e+e+2*w)).neg_mem hh' using 1
  linear_combination h

lemma low_left (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he.1 hy')
  rw [mul_sub] at hr
  have hr := J.sub_mem hr (SunFull.peel hk h0 hp hp3 he hw hy' hx)
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he.1 ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit_at hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

lemma low_right (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (hw : p*w = e) (he : Exact Q (p:R) e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^(p^k)-1 = (p:R)^k*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he.1 hy'
  have hpeel := SunFull.peel (x := x) (m := m) (u := 1) hk h0 hp hp3 he hw hy' (by rw [one_mul];exact hx)
  rw [one_mul] at hpeel
  have hr := (Q^(e+2*w)).sub_mem hr hpeel
  convert (Q^(e+2*w)).sub_mem (mem_mul he.1 ht) hr using 1
  ring
end SunFull

/- Distinct peripheral classes cannot give isomorphic inertia orbits. -/
namespace SunFull
open SunLayer SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma low_twin (hk : 0 < k) (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hj' : 1-x j ∉ Q)
    {w : ℕ} (hw : 0<w) (hidx : p*w = Q.ramificationIdx ℤ)
    (hx : Exact Q (x i^m-1) w) (hy : Exact Q (x j^m-1) w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact_at (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).1 hn)
      have h3 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).2 hn)
      have h3 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
def size (p i : ℕ) := if i = 0 then p else p^i*(p-1)

lemma size_ge (hp : 3 < p) (i : ℕ) : p ≤ size p i := by
  unfold size
  split
  · exact le_rfl
  · exact (Nat.le_self_pow (by assumption) p).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma size_strict (hp : 3 < p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    simpa [size] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (by omega : 0 < p)
  | succ n =>
    simp only [size,Nat.succ_ne_zero,if_false]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by omega : 1 < p)
      (Nat.lt_succ_self _)) (by omega)

lemma pos_first (hp : 3 < p) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a) : 0 < r 0 := by
  by_contra! h
  have hd : p-1 ∣ p^a := by
    rw [← hs]
    apply dvd_sum
    intro i _
    by_cases hi : i = 0
    · simp [hi,Nat.eq_zero_of_le_zero h]
    · simp only [size,if_neg hi]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcp : Nat.Coprime (p-1) p := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    simp [Nat.Coprime]
  have := Nat.eq_one_of_dvd_coprimes (hcp.pow_right a) (dvd_refl _) hd
  omega

lemma merge_first (hp : 3 < p) {u v b : ℕ} (hu : 0 < u) (he : u+(p-1)*v=p*b) :
    b+1 ≤ u+v ∧ (b+1 = u+v → u = 1 ∧ v = 1) := by
  have hp' : 0 < p := by omega
  have hh : 0 < b := Nat.pos_of_mul_pos_left (show 0 < p*b by omega)
  constructor
  · suffices p*b < p*(u+v) from lt_of_mul_lt_mul_left this (by omega)
    rw [mul_add,← he,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.mul_le_mul_right u (show 2 ≤ p by omega)
    omega
  intro h
  have hev : (p-1)*u+v = p := by
    have hh := congrArg (p * ·) h
    rw [mul_add,mul_add,← he,mul_one,Nat.sub_mul,one_mul] at hh
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.le_mul_of_pos_left u hp'
    omega
  have hl := Nat.mul_le_mul_left (p-1) (show 1 ≤ u from hu)
  have ht : u = 1 := by
    by_contra h'
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ u by omega)
    omega
  rw [ht,mul_one] at hev
  omega
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
set_option maxHeartbeats 800000 in
lemma digits (hp : 3 < p) (ha : 0 < a) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a)
    (hr : ∑ i ∈ range a, r i ≤ a) :
    (∑ i ∈ range a, r i) = a ∧ ∀ i < a, r i = 1 := by
  have hp' : 0 < p := by omega
  induction a,ha using Nat.le_induction generalizing r with
  | base =>
    have := pos_first hp r hs
    simp at hr
    simp [show r 0 = 1 by omega]
  | succ a ha ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have h0 := pos_first hp r hs
    let T := ∑ i ∈ range l, size p (i+1)*r (i+1+1)
    have hh : T+((p-1)*r 1+r 0) = p^(l+1) := by
      apply Nat.eq_of_mul_eq_mul_left hp'
      conv_rhs => rw [← pow_succ',← hs,sum_range_succ',sum_range_succ']
      rw [mul_add,mul_add p,← add_assoc]
      have ht : p*T = ∑ i ∈ range l, size p (i+1+1)*r (i+1+1) := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [size,Nat.succ_ne_zero,if_false,pow_succ]
        ring
      rw [ht,show size p 0 = p by simp [size],show size p (0+1)=p*(p-1) by simp [size]]
      ring
    have ht : p ∣ T := by
      apply dvd_sum
      intro i _
      simp only [size,Nat.succ_ne_zero,if_false]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    have hd : p ∣ (p-1)*r 1+r 0 := (Nat.dvd_add_right ht).mp
      (by rw [hh]; exact dvd_pow_self _ (by omega))
    obtain ⟨b,hb⟩ := hd
    obtain ⟨hle,he⟩ := merge_first hp h0 ((add_comm ..).trans hb)
    let t : ℕ → ℕ := fun i => if i = 0 then b else r (i+1)
    have hst : (∑ i ∈ range (l+1), size p i*t i) = p^(l+1) := by
      rw [sum_range_succ',← hh,hb]
      simp [T,t,size]
    have ht' : (∑ i ∈ range l.succ, t i) = (∑ i ∈ range l, r (i+1+1))+b := by
      rw [sum_range_succ']
      simp [t]
    rw [sum_range_succ',sum_range_succ'] at hr ⊢
    simp only [zero_add] at hr ⊢
    obtain ⟨hc,hv⟩ := ih t hst (by rw [ht']; omega)
    rw [ht'] at hc
    obtain ⟨hu,hv'⟩ := he (by omega)
    refine ⟨by omega,fun i hi => ?_⟩
    match i with
    | 0 => exact hu
    | 1 => exact hv'
    | i+2 => simpa [t] using hv (i+1) (by omega)
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

set_option maxHeartbeats 950000 in
lemma distribution (hp : 3 < p) (ha : 0 < a) (he : 0 < e)
    (T : Set A) (hc : T.ncard = p^a) (v : A → ℕ)
    (hval : ∀ i ∈ T, ∃ j < a, size p j*v i = e)
    (hinv : ∀ (σ : G) i, σ • i ∈ T ↔ i ∈ T)
    (hv : ∀ (σ : G) i, v (σ • i) = v i)
    (hdvd : ∀ i ∈ T, ∀ j, size p j*v i = e → size p j ∣ (orbit G i).ncard)
    (hs : ∑ i ∈ T.toFinset, v i < (a+1)*e) :
    ∀ j < a, {i ∈ T | size p j*v i = e}.ncard = size p j := by
  choose! f hf hval' using hval
  let S (j : ℕ) := {i ∈ T | size p j*v i = e}
  have hdiv (j : ℕ) : size p j ∣ (S j).ncard := by
    apply SunDeep.count (G := G)
    · intro σ i
      simp only [S,Set.mem_ofPred_eq,hinv,hv]
    exact fun i hi => hdvd i hi.1 j hi.2
  choose r hr using hdiv
  have hsum (g : A → ℕ) : (∑ j ∈ range a, ∑ i ∈ (S j).toFinset, g i) =
      ∑ i ∈ T.toFinset, g i := by
    have hmap (i : A) (hi : i ∈ T.toFinset) : f i ∈ range a :=
      mem_range.mpr (hf i (Set.mem_toFinset.mp hi))
    rw [← Finset.sum_fiberwise_of_maps_to hmap g]
    refine sum_congr rfl fun j _ => ?_
    have heq : (S j).toFinset = T.toFinset.filter (fun i => f i = j) := by
      ext i
      simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq,mem_filter,and_congr_right_iff]
      intro hi
      have hi' := hval' i hi
      have hpv : 0 < v i := Nat.pos_of_mul_pos_left (hi'.symm ▸ he)
      exact ⟨fun h => (size_strict hp).injective
        (Nat.eq_of_mul_eq_mul_right hpv (hi'.trans h.symm)),fun h => h ▸ hi'⟩
    rw [heq]
  have hr' : (∑ j ∈ range a, size p j*r j) = p^a := by
    have hh := hsum (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card',hr,hc] at hh
    exact hh
  have ht (j : ℕ) : ∑ i ∈ (S j).toFinset, v i = r j*e := by
    apply Nat.eq_of_mul_eq_mul_left ((by omega : 0 < p).trans_le (size_ge hp j))
    rw [mul_sum,← mul_assoc,← hr,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    exact (show i ∈ S j from Set.mem_toFinset.mp hi).2
  rw [← hsum] at hs
  simp_rw [ht] at hs
  rw [← sum_mul] at hs
  have hr'' := (digits hp ha r hr' (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hs he.le))).2
  intro j hj
  change (S j).ncard = _
  rw [hr,hr'' j hj,mul_one]
end SunFull

/- Inertia at a prime occurring exactly twice. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Polynomial Finset SunResidue
set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] in
lemma counts (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) :
    {j | x i-x j ∈ Q}.ncard = if 1-x i ∈ Q then p^a-2 else p^a := by
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (j : A) := f (x j)
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ' p,mul_assoc] at hN
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hu hr
  have hp2 : 2 < p^(a+1) := by have := Nat.le_self_pow (by omega : a+1 ≠ 0) p;omega
  have hd' : (∏ j, (X - C (r j))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^(p^(a+1)) := by
    rw [pow_succ p a,pow_mul ((X : F[X])^m - 1),sub_pow_char_pow ((X : F[X])^m) 1,one_pow,← pow_mul,mul_comm m]
    exact hd
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hi0 : r i ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  have ht := congrArg (eval (r i)) hd'
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard := cluster_card hp2 hmf r hd' (r i) hi0 hr'
  have h1 : 1-x i ∈ Q ↔ r i = 1 := by rw [← Ideal.Quotient.eq, map_one]; exact eq_comm
  have hs : {j | x i-x j ∈ Q} = ↑(univ.filter fun j => r j = r i) := by
    ext j
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_univ,true_and,← Ideal.Quotient.eq]
    exact eq_comm
  rw [hs,Set.ncard_coe_finset,hcard]
  simp only [h1]
lemma arithmetic (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = a := by
  have hd : p ∣ p^a*m := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hf : (p^a*m).factorization p = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
      (by rintro rfl;simp at hm),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero,hp.out.factorization_pow,Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hN with h|h
  · have hd' : p ∣ n+1 := h ▸ hd
    have hnd : ¬p ∣ n+2 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
    exact ⟨Or.inl hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,h,hf]⟩
  have hd' : p ∣ n+2 := h ▸ hd
  have hnd : ¬p ∣ n+1 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp hd')
  exact ⟨Or.inr hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,add_zero,h,hf]⟩

end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma bump (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (h : x-1 ∈ Q^(e+1)) (a : ℕ) : x^(p^a)-1 ∈ Q^((a+1)*e+1) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    have h2 := Nat.mul_le_mul_right ((a+1)*e+1) hp.two_le
    have h3 := Nat.le_mul_of_pos_left e (by omega : 0 < a+1)
    have hl : (a+1+1)*e+1 ≤ p*((a+1)*e+1) := by
      rw [Nat.succ_mul (a+1)]
      omega
    rw [pow_succ p,pow_mul x]
    simpa using SunLayer.pow_error hp he ih hl (by rw [Nat.succ_mul (a+1)];omega)

omit [IsDedekindDomain R] hQ in
lemma valid (hp : p.Prime) (ha : 0 < a) (he : (p:R) ∈ Q^e)
    (hd : x-1 ∈ Q^d) (hd' : 0 < d) (hh : Exact Q (x^(p^a)-1) (a*e)) : p*d ≤ e := by
  by_contra! hn
  have hv : x^p-1 ∈ Q^(e+1) := by simpa using SunLayer.pow_error hp he hd hn (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply hh.2
  rw [pow_succ' p,pow_mul x]
  exact bump hp he hv a
end SunFull

/- Inertia at a prime occurring exactly twice. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Polynomial Finset SunResidue
set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
lemma orders (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    Exact Q (x^m-1) (ord Q (x^m-1)) ∧
      ∃ j < a, size p j * ord Q (x^m-1) = Q.ramificationIdx ℤ := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := (((ram_exact_at (p := p) Q).pow h0 a).mul
    (unit_at (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit_at hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^(p^a)-1) (a*e) := by
    rcases hN with h|h
    · rw [← (SunFull.equations hr).1 h] at ht
      exact (ht.div (unit_at hx) h0).2
    rw [← (SunFull.equations hr).2 h] at ht
    exact ht
  have he := ram_exact_at (p := p) Q
  have he' := he.pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hz : x^m-1 ≠ 0 := fun h => hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord_at Q hz
  have hd : 0 < ord Q (x^m-1) := by
    apply ht.pos.mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hv.pos.mp (Nat.mul_pos ha he'))
  refine ⟨ht,?_⟩
  rcases (valid hp.out ha he.1 ht.1 hd hv).eq_or_lt with hl|hl
  · exact ⟨0,ha,hl⟩
  obtain ⟨j,hj,hj',hh,_⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1)
    (by omega) ha (by simp : (1:𝓞 L)-1 ∈ Q^1) ht hl (by simpa using hv.1)
  exact ⟨j,hj,by simpa [size,hj'.ne'] using hh⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

open Finset
omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma bound (hp3 : 3 < p) (hm : ¬p ∣ m) (ha : ((n+2)*(n+1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (T : Set A) (hT : T.Nonempty) (v : A → ℕ)
    (hunit : ∀ i ∈ T, x i ∉ Q)
    (hclose : ∀ i ∈ T, ∀ j ∈ T, x i-x j ∈ Q)
    (hval : ∀ i ∈ T, Exact Q (x i^m-1) (v i) ∧
      ∃ j < a, size p j * v i = Q.ramificationIdx ℤ) :
    ∑ j ∈ T.toFinset, v j < (a+1)*Q.ramificationIdx ℤ := by
  obtain ⟨i,hi,hi'⟩ := exists_max_image T.toFinset v (by simpa using hT)
  have hiT := T.mem_toFinset.mp hi
  obtain ⟨hti,k,_,hk⟩ := hval i hiT
  have hd (j : A) (hj : j ∈ T.toFinset.erase i) : x i-x j ∈ Q^(v j) := by
    have hj' := (mem_erase.mp hj).2
    have hjT := T.mem_toFinset.mp hj'
    apply cancel (w := v j) (over_ne p Q) (unit_at (slope hm (hunit i hiT) (hclose i hiT j hjT)))
    rw [zero_add,geom_sum₂_mul]
    simpa using (Q^(v j)).sub_mem (hti.lower (hi' j hj')) (hval j hjT).1.1
  have ht := Ideal.prod_mem_prod (I := fun j => Q^(v j)) (x := fun j => x i-x j) hd
  rw [prod_pow_eq_pow_sum] at ht
  have hv := Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ (univ.erase i) (fun j => x i-x j)
    (erase_subset_erase _ (subset_univ T.toFinset))) ht
  have hh := Ideal.mul_mem_left _ (x i*(x i-1)) hv
  rw [SunTower.identity hc x hx hu hr i] at hh
  have he := nat_exact_at (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  rw [ha] at he
  have hl : ∑ j ∈ T.toFinset.erase i, v j ≤ a*Q.ramificationIdx ℤ := by
    by_contra! h
    exact he.2 (Ideal.pow_le_pow_right h hh)
  have hep := (ram_exact_at (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hle := Nat.mul_le_mul_right (v i) (show 2 ≤ size p k from (by omega : 2 ≤ p).trans (size_ge hp3 k))
  rw [← add_sum_erase _ _ hi,Nat.succ_mul]
  omega
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1400000 in
lemma peripheral (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    let I := Q.inertia Gal(L/ℚ)
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  let T := {j | x i-x j ∈ Q}
  let v (j : A) := ord Q (x j^m-1)
  let e := Q.ramificationIdx ℤ
  have hep : 0 < e := (ram_exact_at (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hiT : i ∈ T := by simp [T]
  have hc' : T.ncard = p^a := (counts hp3 ha hm hN hc x hx hu hr i hi).trans (if_neg hi')
  have hs (j : A) (hj : j ∈ T) : orbit I j ⊆ T := by
    intro k hk
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q
    simpa using Q.sub_mem hj (orbit_close x he hk)
  have hinv (σ : I) (j : A) : σ • j ∈ T ↔ j ∈ T := by
    refine ⟨fun h => ?_,fun h => hs j h ⟨_,rfl⟩⟩
    exact hs _ h ⟨σ⁻¹,inv_smul_smul _ _⟩
  have hv (σ : I) (j : A) : v (σ • j) = v j := by
    unfold v
    rw [show x (σ • j) = σ.val • x j from he _ _,← smul_pow',← smul_one σ.val,← smul_sub,smul_one]
    by_cases hh : x j^m-1 = 0
    · rw [hh,smul_zero]
    exact (exact_smul_at σ (exact_ord_at Q hh)).eq
  have hunit (j : A) (hj : j ∈ T) : x j ∉ Q := by
    change x i-x j ∈ Q at hj
    exact fun h' => hi (by simpa using Q.add_mem hj h')
  have hval (j : A) (hj : j ∈ T) : Exact Q (x j^m-1) (v j) ∧
      ∃ k < a, size p k * v j = e := by
    change x i-x j ∈ Q at hj
    exact orders hp3 ha hm hN (hr j) (hunit j hj) (fun h' => hi' (by simpa using Q.sub_mem h' hj))
  have hdvd (j : A) (hj : j ∈ T) (k : ℕ) (hk : size p k * v j = e) :
      size p k ∣ (orbit I j).ncard :=
    orbit_width (p := p) x he (Nat.pos_of_mul_pos_left (hk.symm ▸ hep)) (hval j hj).1 hk
  have hclose (j : A) (hj : j ∈ T) (k : A) (hk : k ∈ T) : x j-x k ∈ Q := by
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q at hk
    simpa using Q.sub_mem hk hj
  have hsum := bound hp3 hm (arithmetic ha hm hN).2 hc x hx hu hr T ⟨i,hiT⟩ v hunit hclose hval
  have hdist := distribution (G := I) hp3 ha hep T hc' v (fun j hj => (hval j hj).2) hinv hv hdvd hsum
  have hor (j : A) (hj : j ∈ T) : (orbit I j).ncard*v j = e ∧
      ∃ k < a, (orbit I j).ncard = size p k ∧ orbit I j = {u ∈ T | size p k*v u = e} := by
    obtain ⟨k,hk,hk'⟩ := (hval j hj).2
    have hsub : orbit I j ⊆ {u ∈ T | size p k*v u = e} := by
      rintro u hu
      refine ⟨hs _ hj hu,?_⟩
      obtain ⟨σ,rfl⟩ := hu
      rwa [hv]
    have heq := Set.eq_of_subset_of_ncard_le hsub ((hdist k hk).le.trans
      (Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩) (hdvd j hj k hk')))
    have hw := (congrArg Set.ncard heq).trans (hdist k hk)
    exact ⟨by rw [hw,hk'],k,hk,hw,heq⟩
  obtain ⟨hvi,k,hk,hk',heq⟩ := hor i hiT
  refine ⟨⟨k,hk,hk'⟩,⟨v i,Nat.pos_of_mul_pos_left (hvi.symm ▸ hep),(hval i hiT).1,hvi⟩,?_⟩
  intro j hj hj'
  rw [heq]
  exact ⟨hj,by rw [← hk',← hj']; exact (hor j hj).1⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
lemma profile (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hsize : (orbit (Q.inertia Gal(L/ℚ)) i).ncard ≠ p-2) :
    let I := Q.inertia Gal(L/ℚ)
    ((orbit I i).ncard = p → 1-x i ∉ Q) ∧
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  by_cases h : 1-x i ∈ Q
  case neg => exact ⟨fun _ => h, SunFull.peripheral hp3 ha hm hN hc x hx hu he hr i hi h⟩
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm hN).2
  have h2 : 2 < p := by omega
  have central (k : A) (hk : 1-x k ∈ Q) :
      ∃ r < a, (orbit I k).ncard = width p r ∧ width p r * ord Q (1-x k) = Q.ramificationIdx ℤ := by
    have hw := exact_ord_at Q (sub_ne_zero.mpr (hu k).symm)
    obtain ⟨r,hr',hv⟩ := SunNewton.root_order_at h2 haf rfl (hr k) hw (hw.pos.mpr hk)
    obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit_at h2 haf hc x hx hu he hr hr' Q
    exact ⟨r,hr',(congrArg Set.ncard (orbit_eq_iff.mpr ((hb' k).mpr hv))).trans hb,hv⟩
  obtain ⟨r,hr',hsize',hv⟩ := central i h
  have hr0 : r ≠ 0 := by rintro rfl;exact hsize hsize'
  have hs : (orbit I i).ncard = size p r := by simpa [size,width,hr0] using hsize'
  have hlt : p < size p r := size_strict hp3 (Nat.pos_of_ne_zero hr0)
  refine ⟨fun h' => (by omega : False).elim,⟨r,hr',hs⟩,?_,?_⟩
  · have ht := exact_ord_at Q (sub_ne_zero.mpr (hu i).symm)
    refine ⟨_,ht.pos.mpr h,?_,by rw [hsize'];exact hv⟩
    have hh := (unit_at (slope hm hi (by simpa using Q.neg_mem h : x i-1 ∈ Q))).mul (flip ht) (over_ne p Q)
    rwa [geom_sum₂_mul,one_pow,zero_add] at hh
  intro j hj hj'
  obtain ⟨s,_,hs',hv'⟩ := central j (by simpa using Q.add_mem h hj)
  obtain ⟨b,_,hb'⟩ := SunNewton.level_orbit_at h2 haf hc x hx hu he hr hr' Q
  rw [orbit_eq_iff.mpr ((hb' i).mpr hv)]
  apply (hb' j).mpr
  rwa [← hsize',← hj',hs']
end SunFull

/- Inertia at a prime occurring to arbitrary order. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 800000 in
lemma same {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q (x i^m-1) w) (hxj : Exact Q (x j^m-1) w)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul_at τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
set_option maxHeartbeats 1100000 in
lemma twins (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) j).ncard = (orbit (Q.inertia Gal(L/ℚ)) i).ncard) :
    j ∈ orbit (Q.inertia Gal(L/ℚ)) i := by
  let I := Q.inertia Gal(L/ℚ)
  have hd (k : A) (hk : k ∈ C) : p ∣ (orbit I k).ncard :=
    hs.trans (SunPartitions.orbit_dvd hC hk)
  have hz (k : A) (hk : k ∈ C) : x k ∉ Q := fun h =>
    hp.out.not_dvd_one (by have := hd k hk; rwa [zero_size x hx he hr k h] at this)
  have h2 (k : A) (hk : k ∈ C) : (orbit I k).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd k hk)
  obtain ⟨_,_,⟨w,hw,hxi,hidx⟩,hfin⟩ := profile hp3 ha hm hN hc x hx hu he hr i (hz i hi) (h2 i hi)
  obtain ⟨hj',hj'',⟨v,_,hxj,hidx'⟩,_⟩ := profile hp3 ha hm hN hc x hx hu he hr j (hz j hj) (h2 j hj)
  have hh : w = v := Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite _)).mpr
    ⟨_,mem_orbit_self _⟩) (hidx.trans (by rw [← ho]; exact hidx'.symm))
  subst v
  have hfix := same hC hi hj htp hidx' hw x he hxi hxj
  apply hfin j _ ho
  obtain ⟨r,_,h⟩ := hj''
  rw [h] at hidx'
  by_cases hn : r ≠ 0
  · simp only [size,hn,if_false] at h hidx'
    exact SunFull.high_twin ha (Nat.pos_of_ne_zero hn) hp3 (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
      hN (hr i) (hr j) (hz i hi) (hz j hj) hw (ho.symm.trans h) hidx'
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • j = j from hfix σ hσ]) hxi hxj
  simp only [not_not.mp hn,size,if_true] at h hidx'
  exact SunFull.low_twin ha hp3 hm hN x (fun σ k => he σ.val k) hr i j (hz i hi) (hj' h)
    hw hidx' hxi hxj (ho.symm.trans h) hfix
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma prime_size (hp : p.Prime) (hp3 : 3 < p) (j : ℕ) :
    p ∣ size p j ∧ (size p j).Coprime (p-2) := by
  have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₂ : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  unfold size
  split
  · exact ⟨dvd_refl _,h₁⟩
  exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by assumption)) _,(h₁.pow_left _).mul_left h₂⟩

lemma moving (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G b).ncard = p-2)
    (hor : ∀ i ∉ orbit G b, (orbit G i).ncard = 1 ∨ ∃ j, (orbit G i).ncard = size p j)
    (hC : IsBlock G C) (hc : ¬ p ∣ C.ncard) (hi : i ∈ C) (hi' : i ∉ orbit G b)
    (hm : (orbit G C).ncard ≠ 1) : p ∣ (orbit G C).ncard := by
  have hD := orbit_dvd hC hi
  obtain ⟨j,hj⟩ := (hor i hi').resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hD)))
  rw [hj] at hD
  by_contra hn
  apply hc
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    exact preserves_set (show σ.val • C = C from σ.prop) k
  intro k hk
  have hd := orbit_dvd hC hk
  have hne : k ∉ orbit G b := by
    intro h
    rw [orbit_eq_iff.mpr h,ha] at hd
    exact hm (Nat.eq_one_of_dvd_coprimes (prime_size hp hp3 j).2 hD hd)
  obtain ⟨r,hr⟩ := (hor k hne).resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hd)))
  have hdiv : p ∣ (orbit G k).ncard := hr ▸ (prime_size hp hp3 r).1
  rw [mass hC hk] at hdiv
  rw [cap hC hk]
  exact (hp.dvd_mul.mp hdiv).resolve_left hn

lemma high (hp : p.Prime) (hp3 : 3 < p) (ht : ¬p ∣ t) (he : l*t = p^j*(p-1)) :
    l.factorization p = j ∧ t ∣ p-1 := by
  have h0 : 0 < l*t := by rw [he]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hpr : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  constructor
  · have hf := congrArg (fun x : ℕ => x.factorization p) he
    simp only [Nat.factorization_mul (Nat.pos_of_mul_pos_right h0).ne'
      (Nat.pos_of_mul_pos_left h0).ne',Nat.factorization_mul (pow_ne_zero j hp.ne_zero)
      (by omega : p-1 ≠ 0),Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd ht,Nat.factorization_eq_zero_of_not_dvd hpr,add_zero] at hf
    exact hf
  apply ((hp.coprime_iff_not_dvd.mpr ht).symm.pow_right j).dvd_of_dvd_mul_left
  rw [← he];exact dvd_mul_left _ _
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

def good (p : ℕ) (G : Type) [Group G] [MulAction G A] (C : Set A) : Set A :=
  {i ∈ C | ¬p ∣ (C ∩ orbit G i).ncard}

lemma rest (hC : IsBlock G C) : p ∣ (C \ good p G C).ncard := by
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    have he := preserves_set (show σ.val • C = C from σ.prop) k
    have ho : orbit G (σ.val • k) = orbit G k := orbit_eq_iff.mpr (mem_orbit k σ.val)
    change σ.val • k ∈ C \ good p G C ↔ _
    simp only [Set.mem_sdiff,good,Set.mem_ofPred_eq,ho,he]
  intro i hi
  rw [cap hC hi.1]
  exact not_not.mp fun h => hi.2 ⟨hi.1,h⟩

set_option maxHeartbeats 850000 in
lemma good_size (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) :
    (good p G C).ncard = 0 ∨ (good p G C).ncard ∣ p-1 ∨ (good p G C).ncard = p := by
  let l := (orbit G C).ncard
  let D := good p G C
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu.2))]
  have hU : U.ncard = 0 ∨ U.ncard = 1 ∧ l = p := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hio⟩
    have h₁ := mass hC hi.1
    have hl : l = p := Nat.dvd_antisymm (hio ▸ orbit_dvd hC hi.1) hs
    right
    refine ⟨?_,hl⟩
    rw [heq]
    change _ = l*_ at h₁
    rw [hl,hio] at h₁
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h₁.symm)
  have hV : V.ncard = 0 ∨ V.ncard ∣ p-1 ∧ l*V.ncard = p^(l.factorization p)*(p-1) := by
    have hhigh (i : A) (hi : i ∈ V) :
        (orbit G i).ncard = p^(l.factorization p)*(p-1) ∧ (C ∩ orbit G i).ncard ∣ p-1 := by
      obtain ⟨j,hj⟩ := ho i hi.1.1
      have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
      simp only [size,if_neg hj'] at hj
      have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
      obtain ⟨he',hd⟩ := high hp hp3 hi.1.2 hmass
      exact ⟨by rw [he',hj],hd⟩
    rcases V.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have heq : V = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
        ((hhigh j h).1.trans (hhigh i hi).1.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.1.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩
    right
    rw [heq]
    exact ⟨(hhigh i hi).2,(mass hC hi.1.1).symm.trans (hhigh i hi).1⟩
  change D.ncard = 0 ∨ D.ncard ∣ p-1 ∨ D.ncard = p
  rw [he]
  rcases hU with hu|⟨hu,hl⟩
  · rw [hu,zero_add]
    exact hV.imp_right (fun h => Or.inl h.1)
  rcases hV with hv|⟨_,hv⟩
  · rw [hu,hv,add_zero];exact Or.inr (Or.inl (one_dvd _))
  rw [hl,hp.factorization_self,pow_one] at hv
  have := Nat.eq_of_mul_eq_mul_left hp.pos hv
  omega
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma possible (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) (hc : ¬p ∣ C.ncard) :
    C.ncard % p ∣ p-1 := by
  have hd := rest (p := p) hC
  have he := Set.ncard_sdiff_add_ncard_of_subset (show good p G C ⊆ C from fun _ h => h.1)
  have hh : C.ncard % p = (good p G C).ncard % p := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have hn : ¬p ∣ (good p G C).ncard := fun h => hc (he ▸ dvd_add hd h)
  rcases good_size hp hp3 hC hs ho htwin with h|h|h
  · exact (hn (h ▸ dvd_zero p)).elim
  · have hl := Nat.le_of_dvd (by omega : 0 < p-1) h
    rwa [hh,Nat.mod_eq_of_lt (by omega : (good p G C).ncard < p)]
  exact (hn (dvd_of_eq h.symm)).elim

lemma impossible (hp3 : 3 < p) (ht : 1 < t)
    (h : t ∣ p-2 ∨ p ∣ t+2) (hmod : t % p ∣ p-1) : False := by
  have hcp : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  rcases h with h|h
  · have hl := Nat.le_of_dvd (by omega : 0 < p-2) h
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    have := Nat.eq_one_of_dvd_coprimes hcp hmod h
    omega
  have he : t % p = p-2 := by
    have heq : t = (t+2-p)+(p-2) := by have := Nat.le_of_dvd (by omega : 0 < t+2) h; omega
    conv_lhs => rw [heq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h (dvd_refl _)),zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : p-2 < p)]
  rw [he] at hmod
  have := Nat.eq_one_of_dvd_coprimes hcp hmod (dvd_refl _)
  omega
end SunFull

/- A nontrivial system would require two disjoint fixed blocks of incompatible sizes. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 1200000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    (htwin : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      ¬p ∣ (C ∩ orbit I j).ncard → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I a) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hdiv (T : Set A) (hT : IsBlock G T) (i : A) (hi : i ∈ T) : ¬p ∣ T.ncard :=
    fun h => hn (h.trans (hT.ncard_dvd_card ⟨i,hi⟩))
  have hfixed {T : Set A} (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : (orbit I T).ncard = 1 := by
    by_contra h
    have hnd := hdiv T hT i hi
    have hs := SunFull.moving hp hp3 ha (fun j hj => Or.inr (hor j hj)) hT.subgroup hnd hi hi' h
    have ho (j : A) (hj : j ∈ T) : ∃ r, (orbit I j).ncard = size p r := by
      apply hor
      intro he
      have hd := hs.trans (orbit_dvd hT.subgroup hj)
      rw [orbit_eq_iff.mpr he,ha] at hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    exact impossible hp3 hb' (SunDeep.no_simple I hp (by omega) ha hmain hmix hT hb')
      (possible hp hp3 hT.subgroup hs ho (htwin T hT.subgroup hs) hnd)
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    exact hdiv T hT i hi (SunDeep.count T (stable hst) (fun j hj => hmain j (hdis j hj)))
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
lemma blocks [IsPretransitive Gal(L/ℚ) A] (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m)
    (hN : n+2 = p^a*m) (hlt : p < n+2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hd : p ∣ n+2 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hn : ¬ p ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card,hc]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((Nat.dvd_add_right h).mp hd)
  have hz (i : A) : x i ∉ Q := by
    intro hi
    have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
    rw [hr] at h1
    have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
    rw [sub_sub_cancel] at h2
    exact hp.out.not_dvd_one ((Nat.dvd_add_right ((under_nat (p := p) Q).mp h2)).mp hd)
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inr hd) Q hc x hx hu he hr
  refine SunFull.force I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];omega) hn ?_ hmix ?_ hB ht
  · intro i hi
    have hne : (orbit I i).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv i hi (hz i))
    obtain ⟨j,_,hj⟩ := (profile hp3 ha hm (Or.inr hN) hc x hx hu he hr i (hz i) hne).2.1
    exact ⟨j,hj⟩
  intro C hC hs i hi j hj
  exact SunFull.twins hp3 ha hm (Or.inr hN) hc x hx hu he hr hC hs hi hj
end SunFull

/- Primitivity when a prime larger than three divides the second neighbor. -/
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+2) (hlt : p < n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hn0 : n+2 ≠ 0 := by omega
  have ha : 0 < (n+2).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+2) / p^((n+2).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+2 = p^((n+2).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  exact hnt (Or.inr (blocks hp3 ha hm hN hlt hc x hx hu he hr Q hblock hb))

end SunFull

namespace OddNeighbor
open OeisA217785 Polynomial

/-- Among odd composite second neighbors, only powers of three need
a different argument. The multiplicities of all other primes are unrestricted. -/
theorem proper_factor (n : ℕ) (hn : 4 ≤ n) (ho : Odd n) (hc : ¬ (n+2).Prime)
    (ht : ¬ ∃ a : ℕ, 1 < a ∧ n+2 = 3^a) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2 ∧ p < n+2 := by
  by_contra! h
  have h2 : ¬ 2 ∣ n+2 := by obtain ⟨k,hk⟩ := ho; omega
  let a := (n+2).primeFactorsList.length
  have he : n+2 = 3^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hp hd
    have hq := hp.two_le
    have hnq : q ≠ 2 := by rintro rfl; contradiction
    by_contra h3
    have hle := Nat.le_of_dvd (by omega : 0 < n+2) hd
    have heq : q = n+2 := by have := h q hp (by omega) hd; omega
    exact hc (heq ▸ hp)
  have ha : 1 < a := by
    by_contra! ha
    interval_cases a <;> norm_num at he <;> omega
  exact ht ⟨a,ha,he⟩

theorem primitive (n : ℕ) (hn : 4 ≤ n) (ho : Odd n) (hc : ¬ (n+2).Prime)
    (ht : ¬ ∃ a : ℕ, 1 < a ∧ n+2 = 3^a)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    SunFamilies.Primitive n := by
  obtain ⟨p,hp,h3,hd,hl⟩ := proper_factor n hn ho hc ht
  exact SunFull.primitive hp h3 hd hl hi

end OddNeighbor

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hn ho _ _ hc hpow _ _ f A hi
  apply OddNeighbor.primitive n hn ho hc _ hi
  rintro ⟨a,ha,he⟩
  exact hpow ⟨3,a,by decide,ha,he⟩
