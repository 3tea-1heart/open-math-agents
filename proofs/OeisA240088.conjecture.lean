import FormalConjectures.OEIS.«240088»

-- Problem: OeisA240088.conjecture
-- Upstream: FormalConjectures/OEIS/240088.lean
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)

/-!
# Every natural number is a triangular number plus a square plus a pentagonal number

This proves the assertion for ordinary indices i, j, k ≥ 0, including n = 0.
The sequence A240088 is due to Robert G. Wilson v. The positivity question
was recorded there by N. J. A. Sloane, citing Zhi-Wei Sun's Conjecture 1.1
from 2009. See https://oeis.org/A240088 and Sun, *On universal sums of
polygonal numbers*, https://doi.org/10.1007/s11425-015-4994-4 .

## Argument

Set D = 12n+2. Choose a primitive representative of D by three squares
and orient its signs and order so that y is even and x-y ≡ y-z ≡ -1 mod 6.
Each difference can serve as 6k-1 through a quadratic identity. If neither
can, x+6 < y and y+6 < z. Under a hypothetical failure the same strict
inequalities must hold on the entire orbit obtained by flipping the unique
coordinate divisible by 3 and then reflecting in the plane x+y+z = 0.

Code an orbit by the indices of the flipped coordinates. After L steps the
first row of the product clearing denominators has norm squared 3^(2L),
first entry prime to 3 and scalar product divisible by 3^L with every
vector of this code. Two such representatives have equal scalar product
to D modulo 3^L, by the cross product identity and the orientation mod 3.
If D < 3^L this forces equality of the vectors.

The strict gap inequalities cut out cones. An impossible word is certified
by four gap rows with a positive linear dependence, verified by determinants.
In particular only 561 words of length 17 need be retained. For D ≥ 3^30
the resulting bound on a parity class of the sphere contradicts Rows.lower.

For D < 3^30 choose the least length-60 code among primitive representatives.
No prefix can exceed a suffix of the same length in any initial segment.
This leaves 238 possible words. For each, two independent short vectors in
the dual congruence force the representative onto a line. Primitivity then
determines D. The only possibilities left are 2, 50 and 1337138, each
disposed of by an explicit triple.

The tables are hints only. The verifier starts with the empty word,
tries all three children, and removes one only on a proved contradiction.
All exclusions, bounds and line calculations are checked by the kernel.

## Earlier work

The three-square change of variables and sector obstruction also appear in
@julianibarz's OeisA240088.conjecture.R2. The reflection dynamics, word
bounds and finite search below give the missing global argument directly.
The arithmetic input is the generic lower bound in @s-d-h's work on A284343.
The PowerEight part below reproduces that proof through Rows.lower with the
import changed, retaining the references and license. It includes the ELEM
determinant argument of the boundaries-of-class contributors and earlier
Left to Solve proofs for A004432, A279522, A282091 and Legendre's theorem,
including work by @deepqntm, @amurthy04, @yongukpark and @JamesSlash.
-/

section
-- Arithmetic lower bound and primitive ternary vectors from @s-d-h’s A284343.R2.H3
-- https://github.com/lefttosolve2/open-math-agents/pull/300814 , head 6fda770354e9f7685243946a3a2cb6ab0fbbae2b
-- Retained through the theorem Rows.lower. Original source and license notices below.
-- Credit: @s-d-h
section
namespace PowerEight
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H2.lean (via LTS Wiki)
-- The three-square theorem below is from merged proofs/mo-302465.R1.H1.lean.
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).
open MeasureTheory
namespace OMAmo302465R1H1Legendre
/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m)) :
    ∀ k:ℕ,(k % 8=1∨k % 8=2∨k % 8=3∨k % 8=5∨k % 8=6) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=k):=by
  intro k hk
  obtain ⟨m,s,hsm,hm⟩:=Nat.sq_mul_squarefree k
  have hs:s % 2=1:=by
    by_contra hs
    obtain ⟨t,rfl⟩:∃ t,s=2*t:=⟨s / 2,by omega⟩
    have:k=4*(t ^ 2*m):=by rw [← hsm]; ring
    omega
  have hs8:s ^ 2 % 8=1:=by
    have h8:s % 8=1∨s % 8=3∨s % 8=5∨s % 8=7:=by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod,h]
  have hmk:m % 8=k % 8:=by
    rw [← hsm,Nat.mul_mod,hs8]; simp
  obtain ⟨x,y,z,hxyz⟩:=T m hm (by omega)
  exact ⟨s*x,s*y,s*z,by rw [← hsm,← hxyz]; ring⟩
lemma dvd_of_dvd_sq_add (p:ℕ) [Fact p.Prime] (hp:p % 4=3) (m R:ℤ)
    (hmR:(p:ℤ) ∣ m - R ^ 2) (hpm:¬ (p:ℤ) ∣ m) (e y:ℤ)
    (h:(p:ℤ) ∣ e ^ 2+m*y ^ 2):(p:ℤ) ∣ e∧(p:ℤ) ∣ y:=by
  have hm':(m:ZMod p)=(R:ZMod p) ^ 2:=by
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR:(R:ZMod p) ≠ 0:=by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hm',hR]
    simp
  have h':(e:ZMod p) ^ 2+(R:ZMod p) ^ 2*(y:ZMod p) ^ 2=0:=by
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2+m*y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy:(y:ZMod p)=0:=by
    by_contra hy
    have hRy:(R:ZMod p)*(y:ZMod p) ≠ 0:=mul_ne_zero hR hy
    have hsq:IsSquare (-1:ZMod p):=by
      refine ⟨(e:ZMod p)*((R:ZMod p)*(y:ZMod p))⁻¹,?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he:(e:ZMod p)=0:=by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
lemma even_padicValNat_sq_add (p:ℕ) [Fact p.Prime] (hp:p % 4=3) (m R:ℤ)
    (hmR:(p:ℤ) ∣ m - R ^ 2) (hpm:¬ (p:ℤ) ∣ m) :
    ∀ (N:ℕ) (e y:ℤ),(N:ℤ)=e ^ 2+m*y ^ 2 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0:N=0
    · subst hN0; simp
    by_cases hpN:p ∣ N
    · have hpN':(p:ℤ) ∣ e ^ 2+m*y ^ 2:=by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e',rfl⟩,⟨y',rfl⟩⟩:=dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp:p.Prime:=Fact.out
      have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hpp.ne_zero
      have hdvd:(p ^ 2:ℕ) ∣ N:=by
        have:((p ^ 2:ℕ):ℤ) ∣ (N:ℤ) :=
          ⟨e' ^ 2+m*y' ^ 2,by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N',rfl⟩:=hdvd
      have hN'0:N' ≠ 0:=by rintro rfl; simp at hN0
      have hN':(N':ℤ)=e' ^ 2+m*y' ^ 2:=by
        have h2:(p:ℤ) ^ 2*(N':ℤ)=(p:ℤ) ^ 2*(e' ^ 2+m*y' ^ 2):=by
          have:=hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt:N' < p ^ 2*N':=by
        have h1:1 < p ^ 2:=Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev:=ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0,padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero
lemma form_is_two_squares (m Q:ℕ) (hQ0:0 < Q) (hm:Squarefree m) (hQm:m ∣ Q+1)
    (hQ:∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) (G:ℕ) (R e y:ℤ)
    (h1:(m:ℤ)=R ^ 2+G) (h2:(Q:ℤ)*G=e ^ 2+m*y ^ 2) (h3:(m:ℤ) ∣ R - e) :
    ∃ u w:ℕ,G=u ^ 2+w ^ 2:=by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp,hpG,hG0⟩:=Nat.mem_primeFactors.mp hp
  have:Fact p.Prime:=⟨hpp⟩
  have hpG':(p:ℤ) ∣ (G:ℤ):=by exact_mod_cast hpG
  have hprime:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hpp
  have hp0:(p:ℤ) ≠ 0:=hprime.ne_zero
  have hpm:¬ (p:ℤ) ∣ m:=by
    intro hpm
    have hpR:(p:ℤ) ∣ R:=by
      have hR2:(p:ℤ) ∣ R ^ 2:=by
        have:R ^ 2=m - G:=by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe:(p:ℤ) ∣ e:=by
      have hRe:(p:ℤ) ∣ R - e:=dvd_trans hpm h3
      have h:=dvd_sub hpR hRe
      simpa using h
    obtain ⟨R',rfl⟩:=hpR
    obtain ⟨e',rfl⟩:=hpe
    obtain ⟨G',hG'⟩:=hpG'
    obtain ⟨m',hm'⟩:=hpm
    have e1:m'=p*R' ^ 2+G':=by
      apply mul_left_cancel₀ hp0
      rw [← hm',h1,hG']; ring
    have e2:G'*(Q - y ^ 2)=p*(e' ^ 2+R' ^ 2*y ^ 2):=by
      apply mul_left_cancel₀ hp0
      have h2':=h2
      rw [hG',hm',e1] at h2'
      linear_combination h2'
    have hdvd:(p:ℤ) ∣ G'*(Q - y ^ 2):=⟨_,e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p:(p:ℤ) ∣ m':=by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'',rfl⟩:=hm'p
      have hsq:p*p ∣ m:=by
        have:((p*p:ℕ):ℤ) ∣ (m:ℤ):=⟨m'',by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu:=hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1:(p:ℤ) ∣ (Q:ℤ)+1:=by
        have hmQ:(m:ℤ) ∣ ((Q+1:ℕ):ℤ):=by exact_mod_cast hQm
        have hpm':(p:ℤ) ∣ (m:ℤ):=⟨m',hm'⟩
        have:=dvd_trans hpm' hmQ
        simpa using this
      have hy1:(p:ℤ) ∣ y ^ 2+1:=by
        have h:=dvd_sub hQ1 hQy
        have e:(Q:ℤ)+1 - (Q - y ^ 2)=y ^ 2+1:=by ring
        rwa [e] at h
      have hz:((y:ZMod p)) ^ 2+1=0:=by
        have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2+1) p).mpr hy1
        push_cast at h; exact h
      have hsq:IsSquare (-1:ZMod p):=⟨(y:ZMod p),by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR:(p:ℤ) ∣ m - R ^ 2:=by
    have:(m:ℤ) - R ^ 2=G:=by linear_combination h1
    rw [this]; exact hpG'
  have hev:=even_padicValNat_sq_add p hp4 m R hmR hpm (Q*G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0,padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4),zero_add] at hev
  exact hev
lemma mink (m Q:ℕ) (b:ℤ) (hm0:0 < m) (hQ0:0 < Q) :
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0) ∧
      (Q:ℤ)*(Q*x+b*y+m*z) ^ 2+(Q*x+b*y) ^ 2+m*y ^ 2 < 2*m*Q:=by
  classical
  have hQr:(0:ℝ) < Q:=by exact_mod_cast hQ0
  have hmr:(0:ℝ) < m:=by exact_mod_cast hm0
  obtain ⟨a,ha0,ha2⟩:∃ a:ℝ,0 < a∧a ^ 2=Q :=
    ⟨Real.sqrt Q,Real.sqrt_pos.mpr hQr,Real.sq_sqrt hQr.le⟩
  obtain ⟨c,hc0,hc2⟩:∃ c:ℝ,0 < c∧c ^ 2=m :=
    ⟨Real.sqrt m,Real.sqrt_pos.mpr hmr,Real.sq_sqrt hmr.le⟩
  obtain ⟨r,hr0,hr2⟩:∃ r:ℝ,0 < r∧r ^ 2=2*m*Q :=
    ⟨Real.sqrt (2*m*Q),Real.sqrt_pos.mpr (by positivity),Real.sq_sqrt (by positivity)⟩
  let M:Matrix (Fin 3) (Fin 3) ℝ := !![a*Q,a*b,a*m; Q,b,0; 0,c,0]
  have hdet:M.det=a*c*m*Q:=by
    simp [M,Matrix.det_fin_three]
    ring
  let f:(Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ):=Matrix.toLin' M
  have hfdet:LinearMap.det f=a*c*m*Q:=by
    rw [LinearMap.det_toLin',hdet]
  have hdpos:0 < a*c*m*Q:=by positivity
  let g:(Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B:Set (Fin 3 → ℝ):=g ⁻¹' (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r)
  let s:Set (Fin 3 → ℝ):=f ⁻¹' B
  have hBvol:volume B=ENNReal.ofReal r ^ 3*ENNReal.ofReal (Real.pi*4 / 3):=by
    have h1:=(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x:=(0:EuclideanSpace ℝ (Fin 3))) (ε:=r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol:volume s =
      ENNReal.ofReal |(a*c*m*Q)⁻¹| * (ENNReal.ofReal r ^ 3*ENNReal.ofReal (Real.pi*4 / 3)):=by
    have h1:=Measure.addHaar_preimage_linearMap (volume:Measure (Fin 3 → ℝ)) (f:=f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet,hBvol] at h1
    exact h1
  have fund:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume:Measure (Fin 3 → ℝ))
  have hF:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
    simp
  have h_symm:∀ v ∈ s,-v ∈ s:=by
    intro v hv
    simp only [s,B,Set.mem_preimage,mem_ball_zero_iff,map_neg,norm_neg] at hv ⊢
    exact hv
  have h_conv:Convex ℝ s :=
    ((convex_ball (0:EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s:=by
    rw [hF,hsvol,Module.finrank_fin_fun,one_mul,← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    have h8:(2:ENNReal) ^ 3=ENNReal.ofReal 8:=by norm_num
    rw [h8,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac:(a*c) ^ 2=m*Q:=by rw [mul_pow,ha2,hc2]; ring
    have hr3:r ^ 3=2*(a*c) ^ 2*r:=by
      have:r ^ 3=r ^ 2*r:=by ring
      rw [this,hr2,hac]; ring
    have hrac:14 / 10*(a*c) < r:=by
      have h0:0 < a*c:=by positivity
      by_contra hcon
      have hcon':=not_lt.mp hcon
      have h1:r ^ 2 ≤ (14 / 10*(a*c)) ^ 2:=by gcongr
      have h2:(14 / 10*(a*c)) ^ 2=196 / 100*((m:ℝ)*Q):=by
        rw [mul_pow,hac]; norm_num
      have hmQ:0 < (m:ℝ)*Q:=by positivity
      rw [hr2,h2] at h1
      nlinarith
    have hpi:(3:ℝ) < Real.pi:=Real.pi_gt_three
    have hden:a*c*m*Q=(a*c) ^ 3:=by
      have:a*c*m*Q=(a*c)*(m*Q):=by ring
      rw [this,← hac]; ring
    rw [hden,hr3]
    have h0:0 < a*c:=by positivity
    rw [show ((a*c) ^ 3)⁻¹*(2*(a*c) ^ 2*r*(Real.pi*4 / 3)) =
      (8*(r*Real.pi)) / (3*(a*c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount:Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup:=by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x,hx0,hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem:=x.2
  have hint:=((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x:Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0,hn0⟩:=hint 0
  obtain ⟨n1,hn1⟩:=hint 1
  obtain ⟨n2,hn2⟩:=hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq,eq_intCast] at hn0 hn1 hn2
  refine ⟨n0,n1,n2,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0,h0]
    · simp [← hn1,h1]
    · simp [← hn2,h2]
  · have hnorm : ‖g (f (x:Fin 3 → ℝ))‖ < r:=by
      simpa [s,B] using hxs
    have hsq : ‖g (f (x:Fin 3 → ℝ))‖ ^ 2 < r ^ 2:=by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq,hr2,Fin.sum_univ_three] at hsq
    have e0:(g (f (x:Fin 3 → ℝ))) 0=a*Q*n0+a*b*n1+a*m*n2:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn0,hn1,hn2]
    have e1:(g (f (x:Fin 3 → ℝ))) 1=Q*n0+b*n1:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn0,hn1]
    have e2:(g (f (x:Fin 3 → ℝ))) 2=c*n1:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn1]
    rw [e0,e1,e2] at hsq
    have key:((Q:ℝ)*(Q*n0+b*n1+m*n2) ^ 2+(Q*n0+b*n1) ^ 2+m*n1 ^ 2) <
        2*m*Q:=by
      have:(a*Q*n0+a*b*n1+a*m*n2) ^ 2+(Q*n0+b*n1) ^ 2+(c*n1) ^ 2 =
          (Q:ℝ)*(Q*n0+b*n1+m*n2) ^ 2+(Q*n0+b*n1) ^ 2+m*n1 ^ 2:=by
        rw [← ha2,← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key
/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q:ℕ) (b h:ℤ) (hm0:0 < m) (hQ0:0 < Q) (hm:Squarefree m)
    (hQm:m ∣ Q+1) (hQ:∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q)
    (hb:(Q:ℤ)*h=b ^ 2+m):(∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m):=by
  obtain ⟨x,y,z,hne,hlt⟩:=mink m Q b hm0 hQ0
  have hQz:(0:ℤ) < Q:=by exact_mod_cast hQ0
  have hmz:(0:ℤ) < m:=by exact_mod_cast hm0
  obtain ⟨e,he⟩:∃ e:ℤ,e=Q*x+b*y:=⟨_,rfl⟩
  obtain ⟨R,hR⟩:∃ R:ℤ,R=e+m*z:=⟨_,rfl⟩
  obtain ⟨Gi,hGi⟩:∃ Gi:ℤ,Gi=Q*x ^ 2+2*b*x*y+h*y ^ 2:=⟨_,rfl⟩
  have hlt':(Q:ℤ)*R ^ 2+e ^ 2+m*y ^ 2 < 2*m*Q:=by
    rw [hR,he]; exact hlt
  have hQG:(Q:ℤ)*Gi=e ^ 2+m*y ^ 2:=by
    rw [hGi,he]; linear_combination y ^ 2*hb
  have hG0:0 ≤ Gi:=by
    by_contra hneg
    have h1:(Q:ℤ)*Gi < 0:=mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2:0 ≤ e ^ 2+(m:ℤ)*y ^ 2:=by positivity
    linarith
  have hF2:R ^ 2+Gi < 2*m:=by
    by_contra hcon
    have h1:(Q:ℤ)*(2*m) ≤ Q*(R ^ 2+Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos:0 < R ^ 2+Gi:=by
    by_contra hcon
    have hR2:R ^ 2=0:=by nlinarith [sq_nonneg R]
    have hGi0:Gi=0:=by nlinarith [sq_nonneg R]
    have hR0:R=0:=by simpa using hR2
    have hsum:e ^ 2+(m:ℤ)*y ^ 2=0:=by rw [← hQG,hGi0]; ring
    have hy0:y=0:=by
      by_contra hy
      have h1:0 < y ^ 2:=by positivity
      have h2:0 < (m:ℤ)*y ^ 2:=mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0:e=0:=by
      rw [hy0] at hsum
      have:e ^ 2=0:=by linarith
      simpa using this
    have hx0:x=0:=by
      rw [he0,hy0] at he
      have h1:(Q:ℤ)*x=0:=by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0:z=0:=by
      rw [hR0,he0] at hR
      have h1:(m:ℤ)*z=0:=by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0,hy0,hz0⟩
  obtain ⟨k,hk⟩:=hQm
  have hk':(Q:ℤ)+1=m*k:=by exact_mod_cast hk
  have hmF:(m:ℤ) ∣ R ^ 2+Gi:=by
    have h1:(m:ℤ) ∣ Q*(R ^ 2+Gi):=by
      refine ⟨k*e ^ 2+2*Q*e*z+Q*m*z ^ 2+y ^ 2,?_⟩
      rw [hR]
      linear_combination hQG+e ^ 2*hk'
    have hcop:IsCoprime (m:ℤ) (Q:ℤ):=⟨k,-1,by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm:R ^ 2+Gi=m:=by
    obtain ⟨t,ht⟩:=hmF
    have ht0:0 < t:=by
      by_contra hcon
      have:(m:ℤ)*t ≤ 0:=mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2:t < 2:=by
      by_contra hcon
      have:(m:ℤ)*2 ≤ m*t:=mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1:t=1:=by omega
    rw [ht,ht1,mul_one]
  obtain ⟨G,hG⟩:∃ G:ℕ,(G:ℤ)=Gi:=⟨Gi.toNat,Int.toNat_of_nonneg hG0⟩
  obtain ⟨u,w,huw⟩:=form_is_two_squares m Q hQ0 hm ⟨k,hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z,by rw [hR]; ring⟩
  refine ⟨R.natAbs,u,w,?_⟩
  have hcast:((R.natAbs ^ 2+u ^ 2+w ^ 2:ℕ):ℤ)=(m:ℤ):=by
    have hG':(G:ℤ)=(u:ℤ) ^ 2+(w:ℤ) ^ 2:=by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast
/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2+m`. -/
lemma exists_sq_add_dvd (q:ℕ) (m:ℤ) (hsq:IsSquare ((-m:ℤ):ZMod q)) :
    ∃ b:ℤ,(q:ℤ) ∣ b ^ 2+m:=by
  obtain ⟨r,hr⟩:=hsq
  obtain ⟨b,rfl⟩:=ZMod.intCast_surjective r
  refine ⟨b,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr
/-- If `m ∣ a+1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a:ℤ) (m:ℕ) (hdvd:(m:ℤ) ∣ a+1) :
    jacobiSym a m=jacobiSym (-1) m:=by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have:a - -1=a+1:=by ring
  rw [this]; exact hdvd
/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m:ℕ) (hm4:m % 4=1) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=4*j+1:=⟨m / 4,by omega⟩
  have hcop:IsCoprime (8*(j:ℤ)+1) ((4*(4*j+1):ℕ):ℤ) :=
    ⟨-(8*j+3),4*j+1,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(4*j+1)*t:=⟨_,rfl⟩
  have hq4:q % 4=1:=by
    have:(q:ℤ)=8*j+1 - 4*T:=by rw [hT]; linear_combination -ht
    omega
  have hdvd:((4*j+1:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨2 - 4*t,by push_cast; linear_combination -ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd (4*j+1):=Nat.odd_iff.mpr (by omega)
  have hJ:jacobiSym (-((4*j+1:ℕ):ℤ)) q=1:=by
    have h1 : -((4*j+1:ℕ):ℤ)=(-1)*((4*j+1:ℕ):ℤ):=by ring
    rw [h1,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd,jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b,h,hbh⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q,b,h,hq.pos,?_,?_,by rw [hbh]⟩
  · have:((4*j+1:ℕ):ℤ) ∣ ((q+1:ℕ):ℤ):=by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m:ℕ) (hm4:m % 4=2) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=4*j+2:=⟨m / 4,by omega⟩
  have hcop:IsCoprime (4*(j:ℤ)+1) ((4*(4*j+2):ℕ):ℤ) :=
    ⟨4*j+1,-j,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(2*j+1)*t:=⟨_,rfl⟩
  have hqT:(q:ℤ)=4*j+1 - 8*T:=by rw [hT]; linear_combination -ht
  have hq4:q % 4=1:=by omega
  have hdvd:((4*j+2:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨1 - 4*t,by push_cast; linear_combination -ht⟩
  have hdvd1:((2*j+1:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨2*(1 - 4*t),by push_cast; linear_combination -ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hm1odd:Odd (2*j+1):=Nat.odd_iff.mpr (by omega)
  have hJ:jacobiSym (-((4*j+2:ℕ):ℤ)) q=1:=by
    have h1 : -((4*j+2:ℕ):ℤ)=(-1)*(2*((2*j+1:ℕ):ℤ)):=by push_cast; ring
    rw [h1,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4,jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1,jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four]
    have hj:j % 2=0∨j % 2=1:=by omega
    rcases hj with hj | hj
    · have e1:q % 8=1:=by omega
      have e2:(2*j+1) % 4=1:=by omega
      have e3:q % 2=1:=by omega
      have e4:(2*j+1) % 2=1:=by omega
      simp [e1,e2,e3,e4]
    · have e1:q % 8=5:=by omega
      have e2:(2*j+1) % 4=3:=by omega
      have e3:q % 2=1:=by omega
      have e4:(2*j+1) % 2=1:=by omega
      simp [e1,e2,e3,e4]
  obtain ⟨b,h,hbh⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q,b,h,hq.pos,?_,?_,by rw [hbh]⟩
  · have:((4*j+2:ℕ):ℤ) ∣ ((q+1:ℕ):ℤ):=by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m:ℕ) (hm8:m % 8=3) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=8*j+3:=⟨m / 8,by omega⟩
  have hcop:IsCoprime (4*(j:ℤ)+1) ((4*(8*j+3):ℕ):ℤ) :=
    ⟨8*j+1,-j,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(8*j+3)*t:=⟨_,rfl⟩
  have hqT:(q:ℤ)=4*j+1 - 4*T:=by rw [hT]; linear_combination -ht
  have hq4:q % 4=1:=by omega
  have hdvd:((8*j+3:ℕ):ℤ) ∣ 2*(q:ℤ)+1 :=
    ⟨1 - 8*t,by push_cast; linear_combination -2*ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd (8*j+3):=Nat.odd_iff.mpr (by omega)
  have hJq:jacobiSym (q:ℤ) (8*j+3)=1:=by
    have h2:jacobiSym (2*(q:ℤ)) (8*j+3)=jacobiSym (-1) (8*j+3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left,jacobiSym.at_two hmodd,jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1:(8*j+3) % 8=3:=by omega
    have e2:(8*j+3) % 4=3:=by omega
    have e3:(8*j+3) % 2=1:=by omega
    simp [e1,e2,e3] at h2
    linarith
  have hJ:jacobiSym (-((8*j+3:ℕ):ℤ)) q=1:=by
    have h1 : -((8*j+3:ℕ):ℤ)=(-1)*((8*j+3:ℕ):ℤ):=by ring
    rw [h1,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,hJq]
    norm_num
  obtain ⟨b0,hb0⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b,hbodd,hb⟩:∃ b:ℤ,b % 2=1∧(q:ℤ) ∣ b ^ 2+((8*j+3:ℕ):ℤ):=by
    by_cases hpar:b0 % 2=1
    · exact ⟨b0,hpar,hb0⟩
    · refine ⟨b0+q,by omega,?_⟩
      obtain ⟨c,hc⟩:=hb0
      exact ⟨c+2*b0+q,by linear_combination hc⟩
  have h2dvd:(2:ℤ) ∣ b ^ 2+((8*j+3:ℕ):ℤ):=by
    obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨b / 2,by omega⟩
    exact ⟨2*k ^ 2+2*k+4*j+2,by rw [hk]; push_cast; ring⟩
  have hcop2:IsCoprime (2:ℤ) (q:ℤ):=by
    obtain ⟨s,hs⟩:∃ s:ℤ,(q:ℤ)=2*s+1:=⟨(q:ℤ) / 2,by omega⟩
    exact ⟨-s,1,by rw [hs]; ring⟩
  obtain ⟨h,hh⟩:=hcop2.mul_dvd h2dvd hb
  refine ⟨2*q,b,h,by have:=hq.pos; omega,?_,?_,by push_cast at hh ⊢; linarith⟩
  · have:((8*j+3:ℕ):ℤ) ∣ ((2*q+1:ℕ):ℤ):=by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega
/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m:ℕ) (hm:Squarefree m)
    (h8:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6):(∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m):=by
  have hm0:0 < m:=by omega
  have hcases:m % 4=1∨m % 4=2∨m % 8=3:=by omega
  rcases hcases with h | h | h
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
/-- Full sufficiency of Legendre's three-square theorem for all `n:ℕ`. -/
theorem legendre_three_squares :
    ∀ n:ℕ,(∀ a b:ℕ,n ≠ 4 ^ a*(8*b+7)) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=n):=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0,0,0,by norm_num⟩
    by_cases h4:4 ∣ n
    · obtain ⟨m,rfl⟩:=h4
      have hm_lt:m < 4*m:=by omega
      have hm_ne:∀ a b:ℕ,m ≠ 4 ^ a*(8*b+7):=by
        intro a b hm
        apply hne (a+1) b
        rw [hm,pow_succ]
        ring
      obtain ⟨x,y,z,hxyz⟩:=ih m hm_lt hm_ne
      exact ⟨2*x,2*y,2*z,by linarith [hxyz]⟩
    · have hmod8:n % 8=1∨n % 8=2∨n % 8=3∨n % 8=5∨n % 8=6:=by
        have hnot4:n % 4 ≠ 0:=fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7:n % 8 ≠ 7:=by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero,one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8
end OMAmo302465R1H1Legendre
end PowerEight
end
namespace PowerEight
lemma sq_four (a:ℤ): a^2%4=a%2:= by
  have eq: a^2%4=(a%4)^2%4:= by rw [sq,sq,Int.mul_emod]
  rw [eq,show a%2=a%4%2 by omega]
  have m:= Int.emod_nonneg a (show (4:ℤ)≠0 by decide)
  have k:= Int.emod_lt_of_pos a (show (0:ℤ)<4 by decide)
  interval_cases a%4 <;> decide
lemma sq_three (a:ℤ): a%3=0∧a^2%3=0∨a%3≠0∧a^2%3=1:= by
  rw [sq,Int.mul_emod a a 3]
  have m:= Int.emod_nonneg a (show (3:ℤ)≠0 by decide)
  have k:= Int.emod_lt_of_pos a (show (0:ℤ)<3 by decide)
  interval_cases a%3 <;> decide
end PowerEight
namespace PowerEight
def Three:= ∀ n:ℕ,(∀ i j:ℕ,n ≠ 4 ^ i*(8*j+7)) →
  (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=n)
namespace Eleven
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104
-- Adapted the odd prime diagonal lemma from the proof of A282091.
theorem iPrime {p:ℕ} (hp: p.Prime): Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
def diag (a b c d:ℤ):= a^2+b^2-c^2-d^2
theorem qpick {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) :
    ∃ a b c d:ℤ,a^2+b^2+c^2+d^2=p∧¬ (p:ℤ) ∣ diag a b c d:= by
  obtain ⟨a,b,c,d,h1⟩:= Nat.sum_four_squares p
  have h0: ∃ a b c d:ℤ,a^2+b^2+c^2+d^2=p :=
    ⟨a,b,c,d,by exact_mod_cast h1⟩
  obtain ⟨w,x,y,z,h⟩:= h0
  by_contra! he
  have hi: (p:ℤ) ∣ w^2+x^2+y^2+z^2:= by rw [h]
  have e1:= he w x y z h
  have e2:= he w y x z (by linarith only [h])
  have e3:= he w z x y (by linarith only [h])
  unfold diag at e1 e2 e3
  have n2: ¬ (p:ℤ) ∣ 2:= by
    intro e
    have ep: p ∣ 2:= by exact_mod_cast e
    have:= Nat.le_of_dvd (by decide: 0 < 2) ep
    have:= hp.two_le
    omega
  have div (r:ℤ) (hr: (p:ℤ) ∣ 2*(2*r^2)): (p:ℤ)^2 ∣ r^2:= by
    have e:= ((iPrime hp).dvd_or_dvd hr).resolve_left n2
    exact pow_dvd_pow_of_dvd ((iPrime hp).dvd_of_dvd_pow (((iPrime hp).dvd_or_dvd e).resolve_left n2)) 2
  have hw: (p:ℤ)^2 ∣ w^2:= by
    apply div
    rw [show 2*(2*w^2)=(w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx: (p:ℤ)^2 ∣ x^2:= by
    apply div
    rw [show 2*(2*x^2)=(w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy: (p:ℤ)^2 ∣ y^2:= by
    apply div
    rw [show 2*(2*y^2)=(w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz: (p:ℤ)^2 ∣ z^2:= by
    apply div
    rw [show 2*(2*z^2)=(w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_sub (dvd_sub hi e1) e2) e3
  have e:= dvd_add (dvd_add (dvd_add hw hx) hy) hz
  rw [h] at e
  have ep: p^2 ∣ p:= by exact_mod_cast e
  have:= Nat.le_of_dvd hp.pos ep
  nlinarith [hp.two_le]
end Eleven
namespace Fan
structure Vec where
  x:ℤ
  y:ℤ
  z:ℤ
  deriving DecidableEq
def dot (r v: Vec):= r.x*v.x+r.y*v.y+r.z*v.z
def sm (s:ℤ) (v: Vec): Vec:= ⟨s*v.x,s*v.y,s*v.z⟩
def add (v w: Vec): Vec:= ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def sub (v w: Vec): Vec:= ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩
def neg (v: Vec):= sm (-1) v
structure Mat where
  a: Vec
  b: Vec
  c: Vec
  deriving DecidableEq
def act (R: Mat) (v: Vec): Vec:= ⟨dot R.a v,dot R.b v,dot R.c v⟩
def lin (r: Vec) (R: Mat):= add (add (sm r.x R.a) (sm r.y R.b)) (sm r.z R.c)
def comp (R S: Mat): Mat:= ⟨lin R.a S,lin R.b S,lin R.c S⟩
def N (v: Vec):= dot v v
def Dvd (p:ℤ) (v: Vec):= p ∣ v.x∧p ∣ v.y∧p ∣ v.z
instance (p:ℤ) (v: Vec): Decidable (Dvd p v):= by unfold Dvd; infer_instance
def Along (p:ℤ) (v z: Vec):= ∃ k:ℤ,Dvd p (sub v (sm k z))
lemma dot_right (r v: Vec) (k:ℤ): dot r (sm k v)=k*dot r v:= by
  unfold dot sm;dsimp;ring
lemma act_sm (R: Mat) (v: Vec) (k:ℤ): act R (sm k v)=sm k (act R v):= by
  simp only [act,dot_right]
  rfl
lemma dvd_act {p:ℤ} {v: Vec} (R: Mat) (h: Dvd p v): Dvd p (act R v):= by
  have aux (r: Vec): p ∣ dot r v :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right h.2.2 _)
  exact ⟨aux _,aux _,aux _⟩
def quat (a b c d:ℤ): Mat :=
  ⟨⟨a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c)⟩,
   ⟨2*(b*c+a*d),a^2+c^2-b^2-d^2,2*(c*d-a*b)⟩,
   ⟨2*(b*d-a*c),2*(c*d+a*b),a^2+d^2-b^2-c^2⟩⟩
namespace Bound
lemma mul_witness {p:ℤ} {v: Vec} (h: Dvd p v): ∃ w,v=sm p w:= by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩:= h
  exact ⟨⟨x,y,z⟩,by cases v;simp only [sm,Vec.mk.injEq];exact ⟨hx,hy,hz⟩⟩
end Bound
end Fan
namespace Fan.Lane
def Clean (v: Vec): Prop:= ∀ p:ℕ,p.Prime → ¬Dvd p v
lemma no_large {x:ℤ} {v: Vec} (c: Clean v)
    (hx: x ∣ v.x) (hy: x ∣ v.y) (hz: x ∣ v.z): x^2 ≤ 1:= by
  by_cases g: x.natAbs=1
  · have h: x=1∨x= -1:= by omega
    rcases h with rfl|rfl <;> decide
  obtain ⟨p,hp,h⟩:= Nat.exists_prime_and_dvd g
  have d: (p:ℤ) ∣ x:= by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  exact (c p hp ⟨d.trans hx,d.trans hy,d.trans hz⟩).elim
end Fan.Lane
namespace Fan.Lane
lemma clean_move {p:ℕ} {S R: Mat} (hp: p.Prime)
    (he: ∀ w,act S (act R w)=sm ((p:ℤ)^2) w)
    {v: Vec} (hv: Clean v) (hx: ¬ (p:ℤ) ∣ (act R v).x) :
    Clean (act R v):= by
  intro q hq h
  by_cases hg: q=p
  · subst q;exact hx h.1
  have h1:= dvd_act S h
  rw [he] at h1
  have t: ¬ (q:ℤ) ∣ (p:ℤ)^2:= by
    intro d
    have j: q∣p:= by exact_mod_cast (Eleven.iPrime hq).dvd_of_dvd_pow d
    exact hg ((Nat.prime_dvd_prime_iff_eq hq hp).mp j)
  have g {x:ℤ} (a: (q:ℤ)∣(p:ℤ)^2*x): (q:ℤ)∣x :=
    ((Eleven.iPrime hq).dvd_or_dvd a).resolve_left t
  exact hv q hq ⟨g h1.1,g h1.2.1,g h1.2.2⟩
lemma orient_x {p:ℕ} (hp: p.Prime) {v: Vec} (hv: Clean v) :
    ∃ w,Clean w∧N w=N v∧¬(p:ℤ) ∣ w.x:= by
  by_cases h: (p:ℤ) ∣ v.x
  · by_cases g: (p:ℤ) ∣ v.y
    · exact ⟨⟨v.z,v.x,v.y⟩,fun q hq e => hv q hq ⟨e.2.1,e.2.2,e.1⟩,
        by simp only [N,dot];ring,fun i => hv p hp ⟨h,g,i⟩⟩
    exact ⟨⟨v.y,v.z,v.x⟩,fun q hq e => hv q hq ⟨e.2.2,e.1,e.2.1⟩,
      by simp only [N,dot];ring,g⟩
  exact ⟨v,hv,rfl,h⟩
theorem raise_prime {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) {v: Vec} (hv: Clean v) :
    ∃ w,Clean w∧N w=(p:ℤ)^2*N v:= by
  obtain ⟨z,hz,hn,hx⟩:= orient_x hp hv
  obtain ⟨a,b,c,d,eq,nd⟩:= Eleven.qpick hp ho
  let R:= quat a b c d
  have he (w: Vec): act (quat a (-b) (-c) (-d)) (act R w)=sm ((p:ℤ)^2) w:= by
    rw [← eq]
    simp only [R,quat,sm,act,dot]
    congr 1 <;> ring
  have mag (w: Vec): N (act R w)=(p:ℤ)^2*N w:= by
    rw [← eq]
    simp only [R,quat,N,dot,act]
    ring
  by_cases h: (p:ℤ) ∣ (act R z).x
  · let u: Vec:= ⟨-z.x,z.y,z.z⟩
    have nu: N u=N z:= by simp [u,N,dot]
    have hu: Clean u:= fun q hq e => hz q hq ⟨by simpa [u] using e.1,e.2⟩
    refine ⟨act R u,clean_move hp he hu ?_,by rw [mag,nu,hn]⟩
    intro g
    have k: (p:ℤ) ∣ 2*(Eleven.diag a b c d*z.x):= by
      rw [show 2*(Eleven.diag a b c d*z.x)=(act R z).x-(act R u).x by
        simp only [act,R,u,dot,quat,Eleven.diag];ring]
      exact dvd_sub h g
    have j:= Eleven.iPrime hp
    have l:= (j.dvd_or_dvd k).resolve_right (fun q => hx ((j.dvd_or_dvd q).resolve_left nd))
    have o:= Nat.le_of_dvd (by decide: 0<2) (show p ∣ 2 by exact_mod_cast l)
    have:= hp.two_le
    omega
  exact ⟨act R z,clean_move hp he hz h,by rw [mag,hn]⟩
end Fan.Lane
namespace Fan.Lane
theorem primitive (three: Three) {n:ℕ} (hn: n%4=1∨n%4=2∨n%8=3) :
    ∃ v,Clean v∧N v=(n:ℤ):= by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have leg (i j:ℕ): n ≠ 4^i*(8*j+7):= by
      cases i with
      | zero => simp;omega
      | succ i => rw [pow_succ',mul_assoc]; omega
    obtain ⟨a,b,c,g⟩:= three n leg
    let v: Vec:= ⟨a,b,c⟩
    have h: N v=n:= by simp only [N,dot,v,← sq];exact_mod_cast g
    by_cases cv: Clean v
    · exact ⟨v,cv,h⟩
    unfold Clean at cv
    push Not at cv
    obtain ⟨p,hp,⟨x,e⟩,⟨y,f⟩,⟨z,j⟩⟩:= cv
    have d: (p:ℤ)^2 ∣ n:= by
      refine ⟨x^2+y^2+z^2,?_⟩
      rw [← h]
      simp only [N,dot,e,f,j]
      ring
    obtain ⟨m,eq⟩:= (show p^2 ∣ n by exact_mod_cast d)
    have b0: p≠2:= by rintro rfl;norm_num at eq;omega
    have b1: p%2=1:= hp.eq_two_or_odd.resolve_left b0
    have b2: p^2%4=1:= by
      have u: p^2%4=(p%4)^2%4:= by rw [sq,sq,Nat.mul_mod]
      rw [u]
      have t: p%4=1∨p%4=3:= by omega
      rcases t with t|t <;> rw [t] <;> decide
    have s: n%4=m%4:= by rw [eq,Nat.mul_mod,b2,one_mul,Nat.mod_mod]
    have t: p^2%8=1:= by
      rw [sq,Nat.mul_mod]
      rcases (by omega: p%8=1∨p%8=3∨p%8=5∨p%8=7) with h|h|h|h <;> rw [h] <;> decide
    have e8: n%8=m%8:= by rw [eq,Nat.mul_mod,t,one_mul,Nat.mod_mod]
    have m0: 0 < m:= by omega
    have lt: m<n:= by
      rw [eq]
      exact lt_mul_of_one_lt_left m0 (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨w,hw,mw⟩:= ih m lt (by omega)
    obtain ⟨u,hu,nu⟩:= raise_prime hp b0 hw
    exact ⟨u,hu,by rw [nu,mw,eq];push_cast;rfl⟩
end Fan.Lane
namespace Fan.Ham
lemma clean_dvd {n a:ℤ} {v: Vec} (hs: Lane.Clean v) (hp: 0<N v)
    (hx: n∣a*v.x) (hy: n∣a*v.y) (hz: n∣a*v.z): n∣a:= by
  have all {x y:ℤ} (h: n∣a*x) (e: n∣a*y): n∣a*↑(Int.gcd x y):= by
    rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left e _)
  let d:= Int.gcd v.x v.y
  let g:= Int.gcd (d:ℤ) v.z
  have gd: (g:ℤ) ∣ (d:ℤ):= Int.gcd_dvd_left _ _
  have gx:= gd.trans (Int.gcd_dvd_left v.x v.y)
  have gy:= gd.trans (Int.gcd_dvd_right v.x v.y)
  have gz: (g:ℤ) ∣ v.z:= Int.gcd_dvd_right _ _
  have hh:= Lane.no_large hs gx gy gz
  have h0: (g:ℤ)≠0:= by
    intro e
    rw [e,zero_dvd_iff] at gx gy gz
    simp [N,dot,gx,gy,gz] at hp
  have eq: (g:ℤ)=1:= by nlinarith only [hh,show (1:ℤ)≤g by omega]
  have b: n∣a*↑g:= all (all hx hy) hz
  rwa [eq,mul_one] at b
end Fan.Ham
namespace Fan.Beam
lemma dlin (M: Mat) (a v: Vec): dot (lin a M) v=dot a (act M v):= by
  simp only [dot,act,add,sm,lin];ring
end Fan.Beam
end PowerEight
namespace PowerEight.Fan
lemma act_comp (R S:Mat) (v:Vec):act (comp R S) v=act R (act S v):=by
  simp only [act,comp,Beam.dlin]
lemma act_sub (R:Mat) (v w:Vec):act R (sub v w)=sub (act R v) (act R w):=by
  simp only [act,sub,dot]
  congr 1 <;> ring
end PowerEight.Fan
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004432.R1.H1.R1.H4.lean (via LTS Wiki)
-- The lift, Abel summation, Frobenius determinant and prime mass estimates
-- come from that file, which incorporates proofs/oeis-a004432.lean.
-- The comparison below is modified to allow every small splitting prime.
namespace A004432ShortVectors
open MeasureTheory Module
open scoped ENNReal
abbrev Coordinates:=EuclideanSpace ℝ (Fin 4)
/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
abbrev exists_short_vector (p:ℕ) (hp:0 < p)
    (L:Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc:ZLattice.covolume L=(p:ℝ) ^ 2) :
    ∃ v:L,v ≠ 0 ∧ ‖(v:Coordinates)‖ ^ 2 < 2*(p:ℝ):=by
  let b:=Free.chooseBasis ℤ L
  let F:=ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund:=ZLattice.isAddFundamentalDomain b (volume:Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite:volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF:volume F=ENNReal.ofReal ((p:ℝ) ^ 2):=by
    rw [← hc,ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def,ENNReal.ofReal_toReal hFfinite]
  let r:=Real.sqrt (2*(p:ℝ))
  let B:=Metric.ball (0:Coordinates) r
  have hpr:0 < (p:ℝ):=by exact_mod_cast hp
  have hr:0 ≤ r:=Real.sqrt_nonneg _
  have hrsq:r ^ 2=2*(p:ℝ):=Real.sq_sqrt (by positivity)
  have hvol:volume F*2 ^ finrank ℝ Coordinates < volume B:=by
    have hf:finrank ℝ Coordinates=4:=by simp [Coordinates]
    have hball:=InnerProductSpace.volume_ball_of_dim_even (k:=2) (by omega :
      finrank ℝ Coordinates=2*2) (0:Coordinates) r
    change volume B=_ at hball
    rw [hF,hball,hf,← ENNReal.ofReal_pow hr]
    have h16:(2:ℝ≥0∞) ^ 4=ENNReal.ofReal 16:=by norm_num
    rw [h16,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi:8 < Real.pi ^ 2:=by nlinarith [Real.pi_gt_three]
    have hnum:=mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4=(r ^ 2) ^ 2 by ring,hrsq]
    norm_num
    nlinarith
  have hsymm:∀ x ∈ B,-x ∈ B:=by
    intro x hx
    simpa [B,Metric.mem_ball,dist_zero_right] using hx
  have:Countable ↥L.toAddSubgroup:=by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v,hv,hnorm⟩:=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L:=L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v:Coordinates)‖ < r:=by
    simpa only [B,Metric.mem_ball,dist_zero_right] using hnorm
  refine ⟨v,hv,?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)
/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
abbrev exists_vector_of_squared_norm (p:ℕ) (hp:0 < p)
    (L:Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc:ZLattice.covolume L=(p:ℝ) ^ 2)
    (hdiv:∀ v:L,∃ k:ℤ,‖(v:Coordinates)‖ ^ 2=(p:ℝ)*(k:ℝ)) :
    ∃ v:L,‖(v:Coordinates)‖ ^ 2=(p:ℝ):=by
  obtain ⟨v,hv,hlt⟩:=exists_short_vector p hp L hc
  obtain ⟨k,hk⟩:=hdiv v
  have hp':(0:ℝ) < p:=by exact_mod_cast hp
  have hv':(v:Coordinates) ≠ 0:=fun h => hv (Subtype.ext h)
  have hpos:0 < ‖(v:Coordinates)‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos:(0:ℝ) < (k:ℝ):=pos_of_mul_pos_right hpos hp'.le
  have hklt:(k:ℝ) < 2:=by
    rw [mul_comm (2:ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0:(0:ℤ) < k:=by exact_mod_cast hkpos
  have hk2:k < (2:ℤ):=by exact_mod_cast hklt
  have hki:k=1:=by omega
  exact ⟨v,by simpa [hki] using hk⟩
end A004432ShortVectors
open Module Matrix MeasureTheory
namespace A004432Congruence
/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B:ℝ):Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]
private abbrev det_generators (p A B:ℝ) :
    (generators p A B).det=p ^ 2:=by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four,generators,pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide:¬ _ ) hij)
/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
abbrev exists_norm_lift (p:ℕ) (hp:0 < p) (A B:ℤ)
    (hab:(A:ZMod p)^2+(B:ZMod p)^2+1=0) :
    ∃ r s t u:ℤ,r^2+s^2+t^2+u^2=(p:ℤ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s - (A:ZMod p)*t:=by
  classical
  let M:=generators (p:ℝ) (A:ℝ) (B:ℝ)
  have hd:M.det=(p:ℝ)^2:=det_generators _ _ _
  have hne:M.det ≠ 0:=by rw [hd]; positivity
  let b:=basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b=M.row:=coe_basisOfPiSpaceOfLinearIndependent _
  let L:=Submodule.span ℤ (Set.range b)
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 4 => ℝ)
  let LE:=ZLattice.comap ℝ L e.toLinearMap
  have hcov:ZLattice.covolume LE=(p:ℝ)^2:=by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e:=e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain,hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v:LE):∃ r s t u:ℤ,
      (v:A004432ShortVectors.Coordinates) 0=(r:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 1=(u:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 2=(s:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 3=(t:ℝ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s - (A:ZMod p)*t:=by
    have hmem:e v.val ∈ Submodule.span ℤ (Set.range b):=v.property
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i:Fin 4):=congrFun hc i
    refine ⟨p*c 0+A*c 2+B*c 3,c 2,c 3,p*c 1+B*c 2 - A*c 3,
      ?_,?_,?_,?_,?_,?_⟩
    · have h:=hcoords 0
      simp [Fin.sum_univ_four,M,generators,Matrix.row,e] at h
      push_cast
      linarith
    · have h:=hcoords 1
      simp [Fin.sum_univ_four,M,generators,Matrix.row,e] at h
      push_cast
      linarith
    · have h:=hcoords 2
      simpa [Fin.sum_univ_four,M,generators,Matrix.row,e] using h.symm
    · have h:=hcoords 3
      simpa [Fin.sum_univ_four,M,generators,Matrix.row,e] using h.symm
    · simp
    · simp
  have normCoords (v:LE) (r s t u:ℤ)
      (hr:(v:A004432ShortVectors.Coordinates) 0=(r:ℝ))
      (hu:(v:A004432ShortVectors.Coordinates) 1=(u:ℝ))
      (hs:(v:A004432ShortVectors.Coordinates) 2=(s:ℝ))
      (ht:(v:A004432ShortVectors.Coordinates) 3=(t:ℝ)) :
      ‖(v:A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2:ℤ):ℝ):=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,hr,hu,hs,ht]
    push_cast
    ring
  have hdiv (v:LE):∃ k:ℤ,‖(v:A004432ShortVectors.Coordinates)‖^2 =
      (p:ℝ)*(k:ℝ):=by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩:=integerCoords v
    have hz:((r^2+s^2+t^2+u^2:ℤ):ZMod p)=0:=by
      push_cast
      rw [h₁,h₂]
      linear_combination ((s:ZMod p)^2+(t:ZMod p)^2)*hab
    obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k,(normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩:=A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩:=integerCoords v
  refine ⟨r,s,t,u,?_,h₁,h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv
end A004432Congruence
/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
/- ELEM/Defs.lean -/
section
open QuadraticAlgebra
namespace A004432Det
def cq (q:ℕ):ℕ:=q / 4
abbrev OK (c:ℕ):Type:=QuadraticAlgebra ℤ (-(c:ℤ)) 0
abbrev Fp2 (c p:ℕ):Type:=QuadraticAlgebra (ZMod p) (-(c:ZMod p)) 0
def IsInert (c p:ℕ):Prop:=∀ r:ZMod p,r ^ 2 ≠ -(c:ZMod p)+0*r
instance instFactField {c p:ℕ} [h:Fact (IsInert c p)] :
    Fact (∀ r:ZMod p,r ^ 2 ≠ -(c:ZMod p)+0*r):=h
noncomputable def A (x:ℕ):ℝ := ∑ p ∈ Nat.primesLE x,Real.log p / p
open Classical in
noncomputable def Iinert (q x:ℕ):ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => 64 < p∧IsInert (cq q) p),Real.log p / p
noncomputable def B:ℝ := ∑' p:Nat.Primes,Real.log (p:ℕ) / ((p:ℕ):ℝ) ^ 2
def Sof (R:ℕ):ℕ:=R / 64
def Jof (R:ℕ):ℕ:=(R+255) / 256
noncomputable def A0 (q R:ℕ):ℕ := ⌈Real.sqrt (R*Real.sqrt q)⌉₊
noncomputable def B0 (q R:ℕ):ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊
abbrev Row (R:ℕ):Type:=Fin R × Fin (Sof R)
abbrev Node (q R:ℕ):Type:=Fin (2*A0 q R+1) × Fin (2*B0 q R+1)
abbrev Col (q R:ℕ):Type:=Node q R × Fin (Jof R)
noncomputable def node (q R:ℕ) (n:Node q R):OK (cq q) :=
  ⟨(n.1:ℤ) - A0 q R,(n.2:ℤ) - B0 q R⟩
noncomputable def M (q R:ℕ):Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1:ℕ).descFactorial (zk.2:ℕ):OK (cq q))*node q R zk.1 ^ ((rs.1:ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2:ℕ)
noncomputable def minor (q R:ℕ) (f:Row R → Col q R):OK (cq q) :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R:ℕ) (f:Row R → Col q R):ℝ :=
  ((QuadraticAlgebra.norm (minor q R f):ℤ):ℝ)
end A004432Det
end
/- ELEM/Hypotheses.lean -/
section
open Real
namespace A004432Det
structure AnalyticSetting (q:ℕ):Prop where
  large:32768 ≤ q
  four:4 ∣ q
def LemmaTwoA:Prop :=
  ∀ m:ℕ,2 ≤ m → Real.log m - 7 / 3 < A m∧A m < Real.log m+3 / 2
def LemmaTwoTheta:Prop :=
  ∀ x:ℝ,1 ≤ x → Chebyshev.theta x < 3 / 2*x
def Nonvanishing:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∃ f:Row R → Col q R,minor q R f ≠ 0
def SizeBound:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∀ f:Row R → Col q R,minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R) ≤
        131/256*Real.log R+129/512*Real.log q+129/128*Real.log 2+6*Real.log R / R
def DivisibilityBound:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∀ f:Row R → Col q R,minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2*Sof R) - 5/2 ≤
        Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R)
end A004432Det
end
/- ELEM/Frobenius.lean -/
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p:ℕ}
def redHom (c p:ℕ):OK c →+* Fp2 c p where
  toFun z:=⟨(z.re:ZMod p),(z.im:ZMod p)⟩
  map_one':=by ext <;> simp
  map_mul' z w:=by ext <;> simp
  map_zero':=by ext <;> simp
  map_add' z w:=by ext <;> simp
@[simp] theorem redHom_re (z:OK c):(redHom c p z).re=(z.re:ZMod p):=rfl
@[simp] theorem redHom_im (z:OK c):(redHom c p z).im=(z.im:ZMod p):=rfl
abbrev redHom_star (z:OK c):redHom c p (star z)=star (redHom c p z):=by
  ext <;> simp
abbrev natCast_dvd_of_redHom_eq_zero {w:OK c} (h:redHom c p w=0):(p:OK c) ∣ w:=by
  have hre:(w.re:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.re h
  have him:(w.im:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p:OK c)=algebraMap ℤ (OK c) (p:ℤ) by simp,algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp:Fact p.Prime] [hi:Fact (IsInert c p)]
instance:CharP (Fp2 c p) p:=charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq:star (ω:Fp2 c p) = -ω:=by
  ext <;> simp
abbrev omega_sq_eq:(ω:Fp2 c p) ^ 2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
  ext <;> simp [pow_two]
abbrev omega_pow_ne_omega:(ω:Fp2 c p) ^ p ≠ ω:=by
  intro h
  have:NeZero p:=⟨hp.out.ne_zero⟩
  set F:=Fp2 c p
  set ι:=algebraMap (ZMod p) F
  have hP:(X ^ p - X:F[X]) ≠ 0:=FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot:(ω:F) ∉ Finset.univ.image ι:=by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    intro x hx
    have had:(0:ZMod p)=1:=congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z:Finset F:=insert ω (Finset.univ.image ι)
  have hcard:Z.card=p+1:=by
    rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ,ZMod.card]
  have hsub:Z.val ⊆ (X ^ p - X:F[X]).roots:=by
    intro z hz
    rw [mem_roots hP,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x,-,rfl⟩:=Finset.mem_image.mp hz
      rw [← map_pow,ZMod.pow_card]
  have:=card_le_degree_of_subset_roots hsub
  rw [hcard,FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
abbrev omega_pow_eq_star:(ω:Fp2 c p) ^ p=star ω:=by
  set u:=(ω:Fp2 c p) ^ p with hu
  have hu2:u ^ 2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
    calc
      u ^ 2=((ω:Fp2 c p)^2)^p:=by rw [hu,←pow_mul,←pow_mul,mul_comm]
      _=(algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)))^p:=by rw [omega_sq_eq]
      _=_:=by rw [←map_pow,ZMod.pow_card]
  have hprod:(u - ω)*(u - star ω)=0:=by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c:=c) (p:=p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
abbrev pow_char_eq_star (w:Fp2 c p):w ^ p=star w:=by
  have hw:w=algebraMap (ZMod p) (Fp2 c p) w.re+algebraMap (ZMod p) (Fp2 c p) w.im*ω:=by
    ext <;> simp
  rw [hw,add_pow_char,mul_pow,← map_pow,← map_pow,ZMod.pow_card,ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
abbrev frobenius_dvd (hp:p.Prime) (hi:IsInert c p) (z:OK c) :
    (p:OK c) ∣ z ^ p - star z:=by
  have:=Fact.mk hp
  have:=Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub,map_pow,redHom_star,pow_char_eq_star,sub_self]
end A004432Det
end
/- ELEM/Nonvanishing/Minor.lean -/
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero {K:Type*} [Field K] {m n:Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A:Matrix m n K) (hA:LinearIndependent K A.row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩:=exists_linearIndependent' K A.col
  have:Finite κ:=Finite.of_injective a ha
  have:Fintype κ:=Fintype.ofFinite κ
  have hcard:Fintype.card m=Fintype.card κ:=by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli,Set.finrank,hspan,
      ← rank_eq_finrank_span_cols,hA.rank_matrix]
  let e:m ≃ κ:=Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  have hcol:(A.submatrix id (a ∘ e)).col=A.col ∘ a ∘ e:=by
    ext j i; rfl
  have hli':LinearIndependent K (A.submatrix id (a ∘ e)).col:=by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [CommRing F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] (A:Matrix m n S) (f:m → n)
    (h:((A.map φ).submatrix id f).det ≠ 0):(A.submatrix id f).det ≠ 0:=by
  intro h0
  apply h
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,h0,map_zero]
abbrev exists_det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [Field F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] (A:Matrix m n S)
    (hA:LinearIndependent F (A.map φ).row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  obtain ⟨f,hf,hdet⟩:=exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f,hf,det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
/- ELEM/Nonvanishing/Hermite.lean -/
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) {t:K} {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ k < J,(derivative^[k] G).eval t=0):J ≤ G.rootMultiplicity t:=by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) (Z:Finset K) {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ z ∈ Z,∀ k < J,(derivative^[k] G).eval z=0) :
    Z.card*J ≤ G.natDegree:=by
  classical
  have hle:J • Z.val ≤ G.roots:=by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul,count_roots]
    by_cases ha:a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha,mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha,mul_zero]
      exact Nat.zero_le _
  calc Z.card*J=Multiset.card (J • Z.val):=by
        rw [Multiset.card_nsmul,mul_comm]; rfl
    _ ≤ Multiset.card G.roots:=Multiset.card_le_card hle
    _ ≤ G.natDegree:=card_roots' G
abbrev eq_zero_of_iterate_derivative_charP {K:Type*} [Field K] (p:ℕ) [CharP K p]
    {G:K[X]} (Z:Finset K) {J:ℕ} (hJp:J ≤ p) (hdeg:G.natDegree < Z.card*J)
    (hvan:∀ z ∈ Z,∀ k < J,(derivative^[k] G).eval z=0):G=0:=by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
abbrev descFactorial_add_mul_cast {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ):(((r+R*s).descFactorial k:ℕ):K)=((r.descFactorial k:ℕ):K):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
    by_cases hk:k ≤ r
    · rw [show r+R*s - k=(r - k)+R*s by omega,Nat.cast_add,Nat.cast_mul,
        CharP.cast_eq_zero K R,zero_mul,add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero,mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ) (x:K) :
    (derivative^[k] (X ^ (r+R*s):K[X])).eval x
      = ((r.descFactorial k:ℕ):K)*x ^ (r - k)*(x ^ R) ^ s:=by
  rw [iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_natCast,eval_pow,eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk:k ≤ r
  · rw [show r+R*s - k=(r - k)+R*s by omega,pow_add,pow_mul,mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K:Type*} [CommRing K] {ι:Type*} (R S J:ℕ) (x w:ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1:ℕ).descFactorial c.2:ℕ):K)*x c.1 ^ ((p.1:ℕ) - c.2)
    * w c.1 ^ (p.2:ℕ)
abbrev add_mul_injective {R S:ℕ} {p q:Fin R × Fin S}
    (h:(p.1:ℕ)+R*p.2=q.1+R*q.2):p=q:=by
  have hR:0 < R:=p.1.pos
  have h1:(p.1:ℕ)=q.1:=by
    have:=congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1.isLt,Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2:(p.2:ℕ)=q.2:=by
    have:=congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt p.1.isLt,Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent {K:Type*} [Field K] (R:ℕ) [CharP K R]
    {S J:ℕ} {ι:Type*} [Fintype ι] (hJR:J ≤ R) (hRS:R*S ≤ Fintype.card ι*J)
    (x:ι → K) (hx:Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row:=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0:0 < R*S:=Nat.mul_pos p.1.pos p.2.pos
  let G:K[X] := ∑ q:Fin R × Fin S,C (g q)*X ^ ((q.1:ℕ)+R*q.2)
  have hval:∀ i:ι,∀ k:Fin J,(derivative^[k] G).eval (x i)=0:=by
    intro i k
    have h1:=congrFun hg (i,k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1
    rw [← h1,iterate_derivative_sum,eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul,eval_mul,eval_C,eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row,derivMatrix,mul_assoc]
  have hdeg:G.natDegree < (Finset.univ.image x).card*J:=by
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=R*S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1:=q.1.isLt
    have hq2:=q.2.isLt
    have:R*(q.2:ℕ)+R ≤ R*S:=by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG:G=0:=by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hz
    exact hval i ⟨k,hk⟩
  have hcoeff:=congrArg (fun P:K[X] => P.coeff ((p.1:ℕ)+R*p.2)) hG
  simp only [G,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp
end A004432Det
end
/- ELEM/Nonvanishing/Params.lean -/
section
open QuadraticAlgebra
namespace A004432Det
abbrev Jof_le {R:ℕ} (hR:1 ≤ R):Jof R ≤ R:=by
  unfold Jof; omega
abbrev le_A0_mul_B0 {q:ℕ} (R:ℕ) (hq:0 < q):R ≤ A0 q R*B0 q R:=by
  have hsq:0 < √(q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have key:(R:ℝ) ≤ (A0 q R:ℝ)*B0 q R:=by
    calc (R:ℝ) = √((R:ℝ) * √q) * √((R:ℝ) / √q):=by
          rw [← Real.sqrt_mul (by positivity),
            show (R:ℝ) * √q*(R / √q)=R*R by field_simp,Real.sqrt_mul_self hR0]
      _ ≤ A0 q R*B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
abbrev four_mul_le_card_node {q:ℕ} (R:ℕ) (hq:0 < q) :
    4*R ≤ Fintype.card (Node q R):=by
  have h:=le_A0_mul_B0 R hq
  simp only [Node,Fintype.card_prod,Fintype.card_fin]
  nlinarith
abbrev R_mul_Sof_le {q:ℕ} (R:ℕ) (hq:0 < q) :
    R*Sof R ≤ Fintype.card (Node q R)*Jof R:=by
  have hn:=four_mul_le_card_node R hq
  have h12:64*Sof R ≤ R:=by unfold Sof; omega
  have h48:R ≤ 256*Jof R:=by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 by norm_num)
  calc 256*(R*Sof R)=4*R*(64*Sof R):=by ring
    _ ≤ 4*R*R:=Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R)*(256*Jof R):=Nat.mul_le_mul hn h48
    _=256*(Fintype.card (Node q R)*Jof R):=by ring
abbrev two_ceil_sqrt_add_one_le {x:ℝ} {R:ℕ} (hx:16*x ≤ (R:ℝ) ^ 2)
    (hR:6 ≤ R):2 * ⌈√x⌉₊ + 1 ≤ R:=by
  have hR6:(6:ℝ) ≤ R:=by exact_mod_cast hR
  have hs : √x ≤ (R:ℝ) / 4:=by
    rw [Real.sqrt_le_left (by positivity)]
    have:((R:ℝ) / 4) ^ 2=(R:ℝ) ^ 2 / 16:=by ring
    rw [this]; linarith
  have hc:(⌈√x⌉₊ : ℝ) < √x+1:=Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have:((2 * ⌈√x⌉₊ + 1:ℕ):ℝ) < R:=by push_cast; linarith
  exact (by exact_mod_cast this:2 * ⌈√x⌉₊ + 1 < R).le
abbrev sixteen_mul_lt {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):16*q < R∧16 ≤ R:=by
  constructor <;> nlinarith
abbrev two_A0_add_one_le {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):2*A0 q R+1 ≤ R:=by
  obtain ⟨h16q,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have hsq : √(q:ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q':(16:ℝ)*q < R:=by exact_mod_cast h16q
  have hmain:16*((R:ℝ) * √q) ≤ (R:ℝ) ^ 2:=by
    have:16 * √(q:ℝ) ≤ R:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):2*B0 q R+1 ≤ R:=by
  obtain ⟨-,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have h16':(16:ℝ) ≤ R:=by exact_mod_cast h16
  have h1:(1:ℝ) ≤ √(q:ℝ):=by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv:(R:ℝ) / √q ≤ R:=div_le_self hR0 h1
  have hmain:16*((R:ℝ) / √q) ≤ (R:ℝ) ^ 2:=by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective {q R:ℕ} (hA:2*A0 q R+1 ≤ R) (hB:2*B0 q R+1 ≤ R) :
    Function.Injective (fun n:Node q R => redHom (cq q) R (node q R n)):=by
  intro n n' h
  have hre:=congrArg QuadraticAlgebra.re h
  have him:=congrArg QuadraticAlgebra.im h
  simp only [redHom_re,redHom_im,node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1:=n.1.isLt
  have h1':=n'.1.isLt
  have h2:=n.2.isLt
  have h2':=n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
/- ELEM/Nonvanishing/Main.lean -/
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M (q R:ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R):=by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply,M,derivMatrix,map_mul,map_pow,map_natCast,redHom_star,
    pow_char_eq_star]
abbrev nonvanishing:Nonvanishing:=by
  intro q R hq hR hi h4 _h5
  have:=Fact.mk hR
  have:=Fact.mk hi
  have hq3:16 ≤ q:=le_trans (by norm_num) hq.large
  have hLI:LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row:=by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f,-,hf⟩:=exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f,hf⟩
end A004432Det
end
/- ELEM/Size/Leibniz.lean -/
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod {n:Type*} [Fintype n] [DecidableEq n]
    (A:Matrix n n ℂ) (b:n → ℝ) (hb:∀ i j,‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
  calc ‖A.det‖ = ‖∑ σ:Perm n,Perm.sign σ • ∏ i,A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ:Perm n,‖Perm.sign σ • ∏ i,A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ:Perm n,∏ i,‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h,norm_prod]
    _ ≤ ∑ σ:Perm n,∏ i,b (σ i):=by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ:Perm n,∏ i,b i:=by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _=((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
        simp [Fintype.card_perm]
end A004432Det.Size
end
/- ELEM/Size/Embedding.lean -/
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi (c:ℕ):ℂ:=⟨0,Real.sqrt c⟩
abbrev psi_mul_psi {c:ℕ} (_hc:1 ≤ c) :
    psi c*psi c=(-(c:ℤ)) • (1:ℂ)+(0:ℤ) • psi c:=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  apply Complex.ext <;> simp [psi,zsmul_eq_mul,hs]
noncomputable def emb (c:ℕ) (hc:1 ≤ c):OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c,psi_mul_psi hc⟩
abbrev emb_apply {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    emb c hc z=(z.re:ℂ)+(z.im:ℂ)*psi c:=by
  simp [emb,zsmul_eq_mul]
abbrev normSq_emb {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    Complex.normSq (emb c hc z)=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  rw [emb_apply,Complex.normSq_apply,QuadraticAlgebra.norm_def]
  simp only [psi,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im]
  push_cast
  linear_combination (z.im:ℝ)^2*hs
abbrev norm_emb_sq {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc z‖ ^ 2=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  rw [← normSq_emb hc z,Complex.normSq_eq_norm_sq]
abbrev norm_emb_star {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2:=by
    rw [norm_emb_sq,norm_emb_sq,QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
/- ELEM/Size/Bound.lean -/
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul {q:ℕ} (h:4 ∣ q):4*cq q=q:=by
  unfold cq; omega
abbrev two_mul_sum_le (R S:ℕ) :
    2 * ∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) ≤ R*S*(R+S):=by
  have hR:=Finset.sum_range_id_mul_two R
  have hS:=Finset.sum_range_id_mul_two S
  have eR : ∑ i:Fin R,(i:ℕ) = ∑ i ∈ range R,i:=Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i:Fin S,(i:ℕ) = ∑ i ∈ range S,i:=Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) =
      S * ∑ i:Fin R,(i:ℕ)+R * ∑ i:Fin S,(i:ℕ):=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Finset.mul_sum]
  rw [hsum,eR,eS]
  have h1:R*(R - 1) ≤ R*R:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2:S*(S - 1) ≤ S*S:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R:ℕ):ℝ:=2*Real.sqrt (R*Real.sqrt q)
abbrev params {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) :
    181 ≤ Real.sqrt q∧100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R*Real.sqrt q)=Real.sqrt (R / Real.sqrt q)*Real.sqrt q ∧
      10000*Real.sqrt q ≤ R:=by
  have hqR:(32768:ℝ) ≤ q:=by exact_mod_cast hq
  have hq4R:(64:ℝ)*q < R:=by exact_mod_cast hq4
  set u:ℝ:=Real.sqrt q with hu
  have hu0:0 ≤ u:=Real.sqrt_nonneg _
  have hu2:u ^ 2=q:=Real.sq_sqrt (by positivity)
  have hu181:181 ≤ u:=by nlinarith
  have huq:u ≤ q:=by nlinarith
  have hRu:10000*u ≤ R:=by nlinarith
  have ht0:0 ≤ Real.sqrt (R / u):=Real.sqrt_nonneg _
  have ht2:Real.sqrt (R / u) ^ 2=R / u:=Real.sq_sqrt (by positivity)
  refine ⟨hu181,?_,?_,hRu⟩
  · have h:(10000:ℝ) ≤ R / u:=by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h:(Real.sqrt (R / u)*u) ^ 2=R*u:=by
      rw [mul_pow,ht2]; field_simp
    rw [← h,Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R):1 ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  unfold Tof; rw [hst]; nlinarith
abbrev Tof_le {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R):Tof q R ≤ R:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hs0:0 ≤ Real.sqrt (R*Real.sqrt q):=Real.sqrt_nonneg _
  have hs2:Real.sqrt (R*Real.sqrt q) ^ 2=R*Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  unfold Tof
  nlinarith
abbrev log_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) :
    Real.log (Tof q R)=Real.log 2+Real.log R / 2+Real.log q / 4:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hR:(0:ℝ) < R:=by linarith
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hs:0 < Real.sqrt (R*Real.sqrt q):=Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne',Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity),Real.log_sqrt hq0.le]
  ring
abbrev node_sq_le {u t a b c:ℝ} (hu:181 ≤ u) (ht:100 ≤ t) (hc:c=u^2/4)
    (ha:a^2≤(t*u+1)^2) (hb:b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2:=by
  have hbig:(100:ℝ)*181 ≤ t*u:=mul_le_mul ht hu (by norm_num) (by linarith)
  have hA:(t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB:(t+1)^2 ≤ (2*t)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB':=mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity:0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le {x A s:ℝ} (hx0:0 ≤ x) (hx:x ≤ 2*A) (hA:A < s+1) :
    (x - A) ^ 2 ≤ (s+1) ^ 2:=by
  have h1:(x - A) ^ 2 ≤ A ^ 2:=by nlinarith
  nlinarith
abbrev norm_node_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (n:Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  have hcR:4*(cq q:ℝ)=q:=by exact_mod_cast cq_four_mul hq4div
  have hu2:Real.sqrt q ^ 2=q:=Real.sq_sqrt (Nat.cast_nonneg _)
  have hc:(cq q:ℝ)=Real.sqrt q ^ 2 / 4:=by rw [hu2]; linarith
  have hi:((n.1:ℕ):ℝ) ≤ 2*(A0 q R:ℝ):=by
    have:=n.1.isLt; exact_mod_cast (by omega:(n.1:ℕ) ≤ 2*A0 q R)
  have hj:((n.2:ℕ):ℝ) ≤ 2*(B0 q R:ℝ):=by
    have:=n.2.isLt; exact_mod_cast (by omega:(n.2:ℕ) ≤ 2*B0 q R)
  have hA0:(A0 q R:ℝ) < Real.sqrt (R*Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0:(B0 q R:ℝ) < Real.sqrt (R / Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha:=sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb:=sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key:((QuadraticAlgebra.norm (node q R n):ℤ):ℝ) ≤ Tof q R ^ 2:=by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0:0 ≤ Tof q R:=by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R:ℕ) (i:Row R):ℝ :=
  Tof q R ^ ((i.1:ℕ)+(i.2:ℕ))*((R:ℝ) / Tof q R) ^ Jof R
abbrev entry_real_le {R T e:ℝ} {r s k J Rn:ℕ} (hRn:(Rn:ℝ)=R) (hT1:1 ≤ T)
    (hRT:1 ≤ R / T) (he0:0 ≤ e) (he:e ≤ T) (hr:r < Rn) (hk:k ≤ J) :
    ((r.descFactorial k:ℕ):ℝ)*e ^ (r - k)*e ^ s ≤ T ^ (r+s)*(R / T) ^ J:=by
  have hT0:0 < T:=by linarith
  have hR0:0 ≤ R:=by
    have:=(le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr:k ≤ r
  · have hd:((r.descFactorial k:ℕ):ℝ) ≤ R ^ k:=by
      have h1:r.descFactorial k ≤ r ^ k:=Nat.descFactorial_le_pow r k
      have h2:r ^ k ≤ Rn ^ k:=Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk:R ^ k=(R / T) ^ k*T ^ k:=by
      rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow:T ^ (r - k)*T ^ k=T ^ r:=by
      rw [← pow_add,Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k:ℕ):ℝ)*e ^ (r - k)*e ^ s
        ≤ R ^ k*T ^ (r - k)*T ^ s:=by
          have h1:=pow_le_pow_left₀ he0 he (r - k)
          have h2:=pow_le_pow_left₀ he0 he s
          have h3:0 ≤ R ^ k:=pow_nonneg hR0 k
          have h4:0 ≤ T ^ (r - k):=by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _=(R / T) ^ k*(T ^ (r - k)*T ^ k)*T ^ s:=by rw [hRk]; ring
      _=(R / T) ^ k*T ^ (r+s):=by rw [hpow,pow_add]; ring
      _ ≤ (R / T) ^ J*T ^ (r+s):=by
          gcongr
      _=T ^ (r+s)*(R / T) ^ J:=by ring
  · have hd:r.descFactorial k=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have:0 ≤ T ^ (r+s)*(R / T) ^ J:=by positivity
    simpa using this
abbrev norm_entry_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) (i j:Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ) / Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  have he:=norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_emb_star,Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i:=by
  have h:=norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1:OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard:Fintype.card (Row R)=R*Sof R:=by simp [Row]
  rw [hcard,← RingHom.map_det] at h
  exact h
abbrev log_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) (i:Row R) :
    Real.log (rowBound q R i)=(((i.1:ℕ)+(i.2:ℕ):ℕ):ℝ)*Real.log (Tof q R) +
      (Jof R:ℝ)*(Real.log R - Real.log (Tof q R)):=by
  have hT0:0 < Tof q R:=by linarith [one_le_Tof hq hq4]
  have hR0:(0:ℝ) < R:=by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) (i:Row R) :
    1 ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ) / Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (f:Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2*(Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i)):=by
  have hc1:1 ≤ cq q:=by have:=cq_four_mul hq4div; omega
  have hD:=norm_minor_le hq hq4div hq4 hc1 f
  have hb1:=one_le_rowBound hq hq4
  have hprod1:1 ≤ ∏ i,rowBound q R i:=by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1:(1:ℝ) ≤ ((R*Sof R).factorial:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1:=one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP:Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) =
      Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i):=by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i]:rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta:Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2:=by
    rw [norm_emb_sq]; rfl
  have hle:Delta q R f ≤ (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) ^ 2:=by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0:ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0,Real.log_zero]
    have:=Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _=2*Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i):=by
          rw [Real.log_pow]; norm_num
abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq:ℝ} (hR:0 < R) (hS:0 < S)
    (hS12:S*64 ≤ R) (hJ48:J*256 ≤ R+255) (hlT0:0 ≤ lT) (hlTR:lT ≤ lR)
    (hlN:lN ≤ 2*lR) (hsm:2*sm ≤ R*S*(R+S)) (hlF:lF ≤ R*S*lN)
    (hlB:lB=sm*lT+R*S*(J*(lR - lT)))
    (hY:Y ≤ 2*(lF+lB)) (hlT:lT=l2+lR / 2+lq / 4) :
    Y / (R ^ 2*S) ≤ 131/256*lR+129/512*lq+129/128*l2+6*lR / R:=by
  rw [div_le_iff₀ (by positivity)]
  have hRS0:0 ≤ R*S:=by positivity
  have pa:2*lF ≤ 4*(R*S*lR):=by nlinarith
  have pb:2*sm*lT ≤ 65 / 64*(R ^ 2*S*lT):=by
    have h1:=mul_le_mul_of_nonneg_right hsm hlT0
    have h2:R*S*(R+S) ≤ 65 / 64*(R ^ 2*S):=by nlinarith
    have h3:=mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc:2*(R*S*(J*(lR - lT))) ≤ R ^ 2*S*(lR - lT) / 128+2*(R*S*lR):=by
    have hd:0 ≤ lR - lT:=by linarith
    have h1:J ≤ R / 256+1:=by linarith
    have h2:0 ≤ R*S*(lR - lT):=mul_nonneg hRS0 hd
    have h3:0 ≤ R*S*lT:=mul_nonneg hRS0 hlT0
    have h4:=mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs:(131/256*lR+129/512*lq+129/128*l2+6*lR / R)*(R ^ 2*S) =
      R ^ 2*S*(129/128*lT+lR / 128)+6*(R*S*lR):=by
    rw [hlT]; field_simp; ring
  rw [hrhs,hlB] at *
  nlinarith
abbrev sizeBound:A004432Det.SizeBound:=by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0:=hq.large
  have hq4div:=hq.four
  have hT1:=one_le_Tof hq0 hq4
  have hTR:=Tof_le hq0 hq4
  have hR0:(0:ℝ) < R:=by linarith
  have hS1:1 ≤ Sof R:=by
    have h:(64:ℝ) ≤ R:=by
      obtain ⟨hu,-,-,hRu⟩:=params hq0 hq4
      linarith
    have:64 ≤ R:=by exact_mod_cast h
    unfold Sof; omega
  have hSpos:(0:ℝ) < Sof R:=by exact_mod_cast hS1
  have hS12:(Sof R:ℝ)*64 ≤ R:=by exact_mod_cast Nat.div_mul_le_self R 64
  have hJ48:(Jof R:ℝ)*256 ≤ R+255:=by
    have:(R+255) / 256*256 ≤ R+255:=Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR:((R*Sof R:ℕ):ℝ)=R*Sof R:=by push_cast; ring
  have hNpos:(0:ℝ) < ((R*Sof R:ℕ):ℝ):=by rw [hNR]; positivity
  have hlogfac:Real.log ((R*Sof R).factorial:ℝ) ≤
      (R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
    have h:((R*Sof R).factorial:ℝ) ≤ ((R*Sof R:ℕ):ℝ) ^ (R*Sof R):=by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R*Sof R).factorial:ℝ)
        ≤ Real.log (((R*Sof R:ℕ):ℝ) ^ (R*Sof R)):=Real.log_le_log (by positivity) h
      _=(R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
          rw [Real.log_pow,hNR]
  have hlN:Real.log ((R*Sof R:ℕ):ℝ) ≤ 2*Real.log R:=by
    have h:((R*Sof R:ℕ):ℝ) ≤ (R:ℝ) ^ 2:=by
      rw [hNR]
      have:(Sof R:ℝ) ≤ R:=by linarith
      nlinarith
    calc Real.log ((R*Sof R:ℕ):ℝ) ≤ Real.log ((R:ℝ) ^ 2):=Real.log_le_log hNpos h
      _=2*Real.log R:=by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i:Row R,Real.log (rowBound q R i) =
      ((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ)*Real.log (Tof q R) +
        (R:ℝ)*Sof R*((Jof R:ℝ)*(Real.log R - Real.log (Tof q R))):=by
    simp only [log_rowBound hq0 hq4,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp [Row,Finset.sum_add_distrib]
    ring
  have hsum2:2*((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ) ≤
      (R:ℝ)*Sof R*(R+Sof R):=by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)
end A004432Det.Size
end
/- ELEM/Divisibility/Det.lean -/
section
open Matrix
namespace A004432Det.Divisibility
abbrev det_eq_one_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0):U.det=1:=by
  classical
  let e:Fin R × Fin S ≃ Lex (Fin R × Fin S):=toLex
  rw [← det_reindex_self e U]
  have htri:(reindex e e U).IsLowerTriangular:=by
    intro i j hij
    have hij':i < j:=hij
    simp only [reindex_apply,submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1:(ofLex j).1 < (ofLex i).1:=h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2,-⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply,submatrix_apply]
  exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ} {ι:Type*}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0)
    (M:Matrix (Fin R × Fin S) ι K) (f:Fin R × Fin S → ι) :
    ((U*M).submatrix id f).det=(M.submatrix id f).det:=by
  have h:(U*M).submatrix id f=U*M.submatrix id f:=by
    ext i j
    simp [Matrix.mul_apply]
  rw [h,det_mul,det_eq_one_of_fst_unitriangular U hdiag hlow,one_mul]
abbrev pow_sum_dvd_det {K:Type*} [CommRing K] {m:Type*} [Fintype m] [DecidableEq m]
    (A:Matrix m m K) (x:K) (e:m → ℕ) (h:∀ i j,x ^ e i ∣ A i j) :
    x ^ (∑ i,e i) ∣ A.det:=by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end A004432Det.Divisibility
end
/- ELEM/Divisibility/Rows.lean -/
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K:Type*} [CommRing K]
abbrev iterate_derivative_add' (k:ℕ) (a b:K[X]) :
    derivative^[k] (a+b)=derivative^[k] a+derivative^[k] b:=by
  simp_rw [← Module.End.pow_apply,map_add]
abbrev pow_dvd_eval_iterate_derivative (p:ℕ) {z t:K} (hz:(p:K) ∣ z ^ p - t) :
    ∀ (h k:ℕ) (G:K[X]),(p:K) ^ h ∣ (derivative^[k] (G*(X ^ p - C t) ^ h)).eval z:=by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero,id_eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd:derivative (G*(X ^ p - C t) ^ (h+1)) =
          derivative G*(X ^ p - C t) ^ (h+1) +
            C (p:K)*((G*C ((h+1:ℕ):K)*X ^ (p - 1))*(X ^ p - C t) ^ h):=by
        rw [derivative_mul,derivative_pow,derivative_sub,derivative_X_pow,derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply,hd,iterate_derivative_add',iterate_derivative_C_mul,
        eval_add,eval_mul,eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row (p r s h:ℕ) (hph:p*h ≤ r) (t:K) :
    C (t ^ s)*X ^ (r - p*h)*(X ^ p - C t) ^ h =
      ∑ i ∈ range (h+1),C ((-1) ^ i*(h.choose i:K)*t ^ (s+i))*X ^ (r - p*i):=by
  rw [show (X ^ p - C t:K[X]) = -C t+X ^ p by ring,add_pow,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih:i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi:p*i ≤ p*h:=Nat.mul_le_mul_left p hih
  have hsplit:r - p*i=(r - p*h)+p*(h - i):=by
    rw [Nat.mul_sub]
    generalize p*i=a at *
    generalize p*h=b at *
    omega
  rw [hsplit]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,pow_add,pow_mul]
  ring
abbrev eval_iterate_derivative_row (p r s h k:ℕ) (hph:p*h ≤ r) (z t:K) :
    (derivative^[k] (C (t ^ s)*X ^ (r - p*h)*(X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h+1),(-1) ^ i*(h.choose i:K) *
        (((r - p*i).descFactorial k:ℕ)*z ^ (r - p*i - k)*t ^ (s+i)):=by
  rw [expand_row p r s h hph,iterate_derivative_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_C,
    eval_mul,eval_natCast,eval_pow,eval_X]
  ring
end poly
def hgt (p S r s:ℕ):ℕ:=min (r / p) (S - 1 - s)
abbrev mul_hgt_le (p S r s:ℕ):p*hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K:Type*) [CommRing K] (R S p:ℕ):Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2:ℕ) ≤ b.2∧(b.2:ℕ) - a.2 ≤ hgt p S a.1 a.2∧(b.1:ℕ)+p*((b.2:ℕ) - a.2)=a.1
    then (-1) ^ ((b.2:ℕ) - a.2)*((hgt p S a.1 a.2).choose ((b.2:ℕ) - a.2):K) else 0
abbrev Umat_diag (K:Type*) [CommRing K] (R S p:ℕ) (a:Fin R × Fin S) :
    Umat K R S p a a=1:=by
  simp [Umat]
abbrev Umat_low (K:Type*) [CommRing K] (R S p:ℕ) (hp:0 < p) (a b:Fin R × Fin S)
    (hab:a ≠ b) (hlt:¬ (b.1 < a.1)):Umat K R S p a b=0:=by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1,-,h3⟩
  rcases Nat.eq_zero_or_pos ((b.2:ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0,mul_zero,add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have:0 < p*((b.2:ℕ) - a.2):=Nat.mul_pos hp h0
    show (b.1:ℕ) < a.1
    omega
variable (q R:ℕ)
noncomputable def Mtil (p:ℕ):Matrix (Row R) (Col q R) (OK (cq q)):=fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2:ℕ)) *
      X ^ ((rs.1:ℕ) - p*hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul (p:ℕ) (rs:Row R) (zk:Col q R) (y:Fin (Sof R)) :
    ∑ x:Fin R,Umat (OK (cq q)) R (Sof R) p rs (x,y)*M q R (x,y) zk =
      if (rs.2:ℕ) ≤ y∧(y:ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y:ℕ) - rs.2)*((hgt p (Sof R) rs.1 rs.2).choose ((y:ℕ) - rs.2):OK (cq q)) *
          ((((rs.1:ℕ) - p*((y:ℕ) - rs.2)).descFactorial zk.2:ℕ) *
            node q R zk.1 ^ ((rs.1:ℕ) - p*((y:ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y:ℕ))
      else 0:=by
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s
  split_ifs with hc
  · have hle:p*((y:ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt:(r:ℕ) - p*((y:ℕ) - s) < R:=by omega
    rw [sum_eq_single ⟨(r:ℕ) - p*((y:ℕ) - s),hlt⟩]
    · rw [Umat,if_pos ⟨hc.1,hc.2,by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat,if_neg,zero_mul]
      rintro ⟨-,-,h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat,if_neg (fun h' => hc ⟨h'.1,h'.2.1⟩),zero_mul]
abbrev Umat_mul_M (p:ℕ):Umat (OK (cq q)) R (Sof R) p*M q R=Mtil q R p:=by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r,s) zk]
  rw [Mtil,eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F:ℕ → OK (cq q):=fun y =>
    if (s:ℕ) ≤ y∧y - s ≤ h then
      (-1) ^ (y - s)*(h.choose (y - s):OK (cq q)) *
        ((((r:ℕ) - p*(y - s)).descFactorial zk.2:ℕ) *
          node q R zk.1 ^ ((r:ℕ) - p*(y - s) - zk.2)*star (node q R zk.1) ^ y)
    else 0 with hF
  have hS:(s:ℕ)+(h+1) ≤ Sof R:=by
    have:h ≤ Sof R - 1 - s:=min_le_right _ _
    have:=s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub:Ico (s:ℕ) (s+(h+1)) ⊆ range (Sof R):=by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi':i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left,le_add_iff_nonneg_right,zero_le,true_and,hi',if_true]
  · intro y _ hy
    simp only [mem_Ico,not_and,not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1,h2⟩
    have:=hy h1
    omega
abbrev minor_eq_det_Mtil {p:ℕ} (hp:0 < p) (f:Row R → Col q R) :
    minor q R f=((Mtil q R p).submatrix id f).det:=by
  rw [minor,← Umat_mul_M q R p,det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p) (f:Row R → Col q R) :
    (p:OK (cq q)) ^ (∑ i:Row R,hgt p (Sof R) i.1 i.2) ∣ minor q R f:=by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i:Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p)
    (f:Row R → Col q R) :
    (p:ℤ) ^ (2 * ∑ i:Row R,hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f):=by
  obtain ⟨y,hy⟩:=pow_dvd_minor q R hp hi f
  rw [hy,map_mul,map_pow,QuadraticAlgebra.norm_natCast,← pow_mul]
  exact dvd_mul_right _ _
end A004432Det.Divisibility
end
/- ELEM/Divisibility/Count.lean -/
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real (n:ℕ):2 * ∑ j ∈ range n,(j:ℝ)=n*((n:ℝ) - 1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring
abbrev two_mul_sum_min_ge (k S:ℕ) :
    2*(S:ℝ)*k - (k:ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S,((min k j:ℕ):ℝ):=by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S,((min k j:ℕ):ℝ) = ∑ j ∈ range S,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    rw [this,two_mul_sum_range_id_real]
    have:(S:ℝ) ≤ k:=by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k,((min k j:ℕ):ℝ) = ∑ j ∈ range k,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S,((min k j:ℕ):ℝ) = ∑ j ∈ Ico k S,(k:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1,h2,mul_add,two_mul_sum_range_id_real,sum_const,Nat.card_Ico,nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
abbrev floor_sum_ge (p:ℕ) (hp:0 < p) (R:ℕ) :
    (R:ℝ)*((R:ℝ) - p) ≤ 2*p * ∑ r ∈ range R,((r / p:ℕ):ℝ):=by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0:0 ≤ ∑ r ∈ range R,((r / p:ℕ):ℝ):=sum_nonneg fun _ _ => Nat.cast_nonneg _
      have:((R:ℝ) - p) < 0:=by
        have:(R:ℝ) < p:=by exact_mod_cast hRp
        linarith
      have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
      have hp0:(0:ℝ) ≤ p:=Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hRp
      have hm:m < p+m:=by omega
      have ihm:=ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p,((x / p:ℕ):ℝ)=0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx),Nat.cast_zero]
      have hstep:∀ x:ℕ,(((p+x) / p:ℕ):ℝ)=((x / p:ℕ):ℝ)+1:=fun x => by
        rw [add_comm p x,Nat.add_div_right x hp,Nat.cast_add,Nat.cast_one]
      rw [hzero,sum_congr rfl fun x _ => hstep x,sum_add_distrib,sum_const,card_range,
        nsmul_eq_mul,mul_one,Nat.cast_add]
      nlinarith
abbrev sum_range_sq_le (R:ℕ) : ∑ r ∈ range R,((r:ℝ)) ^ 2 ≤ (R:ℝ) ^ 3 / 3:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev sum_range_le (R:ℕ) : ∑ r ∈ range R,(r:ℝ) ≤ (R:ℝ) ^ 2 / 2:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev two_mul_sum_hgt_ge (p R S:ℕ) (hp:0 < p) :
    (S:ℝ)*R*(R - p) / p - (R:ℝ) ^ 3 / (3*p ^ 2) - (R:ℝ) ^ 2 / (2*p) ≤
      2 * ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
  have hp':(0:ℝ) < p:=by exact_mod_cast hp
  have hrow:∀ r:Fin R,∑ s:Fin S,(hgt p S r s:ℝ) =
      ((∑ j ∈ range S,min ((r:ℕ) / p) j:ℕ):ℝ):=by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r:ℕ) / p) j) S
  have hper:∀ r:ℕ,2*(S:ℝ)*((r / p:ℕ):ℝ) - ((r:ℝ) / p) ^ 2 - (r:ℝ) / p ≤
      2*((∑ j ∈ range S,min (r / p) j:ℕ):ℝ):=by
    intro r
    have hk0:(0:ℝ) ≤ ((r / p:ℕ):ℝ):=Nat.cast_nonneg _
    have hk:((r / p:ℕ):ℝ) ≤ (r:ℝ) / p:=Nat.cast_div_le
    generalize r / p=k at hk hk0 ⊢
    have h1:=two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S,min (r / p) j:ℕ):ℝ)) R]
  have hfl:(R:ℝ)*(R - p) ≤ 2*p * ∑ r ∈ range R,((r / p:ℕ):ℝ) :=
    floor_sum_ge p hp R
  have hsum:=sum_le_sum fun r (_:r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R,(2*(S:ℝ)*((r / p:ℕ):ℝ) - ((r:ℝ) / p) ^ 2 - (r:ℝ) / p) =
      2*S * ∑ r ∈ range R,((r / p:ℕ):ℝ) - (∑ r ∈ range R,(r:ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R,(r:ℝ)) / p:=by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_div,sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1:(S:ℝ)*R*(R - p) / p ≤ 2*S * ∑ r ∈ range R,((r / p:ℕ):ℝ):=by
    rw [div_le_iff₀ hp']
    have:(0:ℝ) ≤ S:=Nat.cast_nonneg _
    nlinarith
  have a2:(∑ r ∈ range R,(r:ℝ) ^ 2) / p ^ 2 ≤ (R:ℝ) ^ 3 / (3*p ^ 2):=by
    rw [show (R:ℝ) ^ 3 / (3*p ^ 2)=(R:ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3:(∑ r ∈ range R,(r:ℝ)) / p ≤ (R:ℝ) ^ 2 / (2*p):=by
    rw [show (R:ℝ) ^ 2 / (2*p)=(R:ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end A004432Det.Divisibility
end
/- ELEM/Primes/Numerics.lean -/
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq:log 4=2*log 2:=by
  rw [show (4:ℝ)=2 ^ 2 by norm_num,Real.log_pow]
  norm_num
abbrev log_four_lt_three_halves:log 4 < 3 / 2:=by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
abbrev log_three_lt:log 3 < 5 / 3*log 2:=by
  have h:log ((3:ℝ) ^ 3) < log ((2:ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev log_five_lt:log 5 < 7 / 3*log 2:=by
  have h:log ((5:ℝ) ^ 3) < log ((2:ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev three_halves_lt_log_seven:3 / 2 < log 7:=by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3:exp 3 < 49:=by
    have he:exp 3=exp 1 ^ 3:=by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1:=exp_one_lt_d9
    have h0:=(exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286:ℝ) ^ 3:=by gcongr
      _ < 49:=by norm_num
  have hsq:exp (3 / 2) ^ 2=exp 3:=by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]
end A004432Det.Primes
end
/- ELEM/Primes/Theta.lean -/
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul {x:ℝ} (hx:0 < x):Chebyshev.theta x < 3 / 2*x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n) :
    ∑ p ∈ s,log (p:ℝ) ≤ Chebyshev.theta n:=by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n)
    (hn:0 < n) : ∑ p ∈ s,log (p:ℝ) < 3 / 2*n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
/- ELEM/Primes/SumLogDivSq.lean -/
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound:ℝ :=
  log 2 / 4+log 3 / 9+log 5 / 25+(log 5+1) / 10
abbrev sumLogDivSqBound_lt:sumLogDivSqBound < 2 / 3:=by
  unfold sumLogDivSqBound
  linarith [log_three_lt,log_five_lt,log_two_lt_d9]
abbrev two_mul_log_div_sq_le {n:ℝ} (hn:7 ≤ n) :
    2*(log n / n ^ 2) ≤ (log (n - 2)+1) / (n - 2) - (log n+1) / n:=by
  have ha:0 < n - 2:=by linarith
  have hn0:0 < n:=by linarith
  have h1:(n - 2)*log n - 2 ≤ (n - 2)*log (n - 2):=by
    have h:=Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h':n / (n - 2) - 1=2 / (n - 2):=by field_simp; ring
    rw [h'] at h
    have h'':=mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl:3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2:n ≤ (n - 2)*log n:=by nlinarith
  have key:(n - 2)*((n - 2)*(2*log n+(log n+1)*n)) ≤
      (n - 2)*((log (n - 2)+1)*n ^ 2):=by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key':(n - 2)*(2*log n+(log n+1)*n) ≤ (log (n - 2)+1)*n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq:(2*log n+(log n+1)*n) / n ^ 2 ≤ (log (n - 2)+1) / (n - 2):=by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he:(2*log n+(log n+1)*n) / n ^ 2=2*(log n / n ^ 2)+(log n+1) / n:=by
    field_simp
  linarith
abbrev sum_odd_tail_le (K:ℕ) :
    ∑ k ∈ range K,log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2 ≤
      (log 5+1) / 10:=by
  set G:ℕ → ℝ:=fun k => (log ((2*k+5:ℕ):ℝ)+1) / ((2*k+5:ℕ):ℝ) with hG
  have hstep:∀ k,2*(log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2) ≤
      G k - G (k+1):=by
    intro k
    have h7:(7:ℝ) ≤ ((2*k+7:ℕ):ℝ):=by push_cast; linarith [k.cast_nonneg (α:=ℝ)]
    have h:=two_mul_log_div_sq_le h7
    have e1:((2*k+7:ℕ):ℝ) - 2=((2*k+5:ℕ):ℝ):=by push_cast; ring
    have e2:((2*(k+1)+5:ℕ):ℝ)=((2*k+7:ℕ):ℝ):=by push_cast; ring
    rw [e1] at h
    simp only [hG,e2]
    exact h
  have htel:=Finset.sum_range_sub' G K
  have hGK:0 ≤ G K:=by
    simp only [hG]
    have:(1:ℝ) ≤ ((2*K+5:ℕ):ℝ):=by push_cast; linarith [K.cast_nonneg (α:=ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0:G 0=(log 5+1) / 5:=by norm_num [hG]
  have hsum:=Finset.sum_le_sum fun k (_:k ∈ range K) => hstep k
  rw [← Finset.mul_sum,htel,hG0] at hsum
  linarith
abbrev sum_log_div_sq_le {s:Finset ℕ} (hs:∀ p ∈ s,p.Prime) :
    ∑ p ∈ s,log (p:ℝ) / (p:ℝ) ^ 2 ≤ sumLogDivSqBound:=by
  set f:ℕ → ℝ:=fun p => log (p:ℝ) / (p:ℝ) ^ 2 with hf
  have hf0:∀ p,0 ≤ f p:=fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K:=s.sup id+1
  set img:=(range K).image (fun k => 2*k+7)
  have hsub:s ⊆ {2,3,5} ∪ img:=by
    intro p hp
    have hpp:=hs p hp
    have hle:p ≤ s.sup id:=Finset.le_sup (f:=id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35:p=3∨p=5
      · rcases h35 with h | h <;> simp [h]
      · have h7:7 ≤ p:=by
          have h2le:=hpp.two_le
          obtain ⟨j,hj⟩:=hodd
          push Not at h35
          have h4:p ≠ 4:=by omega
          have h6:p ≠ 6:=by omega
          omega
        apply Finset.mem_union_right
        simp only [img,Finset.mem_image,Finset.mem_range]
        obtain ⟨j,hj⟩:=hodd
        refine ⟨(p - 7) / 2,by omega,by omega⟩
  have hdisj:Disjoint ({2,3,5}:Finset ℕ) img:=by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img,Finset.mem_image] at hb
    obtain ⟨k,_,rfl⟩:=hb
    simp at ha
  have hinj:Set.InjOn (fun k => 2*k+7) (range K:Set ℕ):=by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s,f p ≤ ∑ p ∈ {2,3,5} ∪ img,f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2,3,5}:Finset ℕ),f p + ∑ p ∈ img,f p:=sum_union hdisj
    _=(log 2 / 4+log 3 / 9+log 5 / 25) +
          ∑ k ∈ range K,log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2:=by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4+log 3 / 9+log 5 / 25)+(log 5+1) / 10:=by
        linarith [sum_odd_tail_le K]
    _=sumLogDivSqBound:=by unfold sumLogDivSqBound; ring
abbrev sum_log_div_sq_lt_two_thirds {s:Finset ℕ} (hs:∀ p ∈ s,p.Prime) :
    ∑ p ∈ s,log (p:ℝ) / (p:ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
abbrev tail64 (K:ℕ) :
    ∑ k ∈ range K,log ((2*k+65:ℕ):ℝ) / ((2*k+65:ℕ):ℝ) ^ 2 ≤
      (log 63+1) / 126:=by
  set G:ℕ → ℝ:=fun k => (log ((2*k+63:ℕ):ℝ)+1) / ((2*k+63:ℕ):ℝ) with hG
  have hstep:∀ k,2*(log ((2*k+65:ℕ):ℝ) / ((2*k+65:ℕ):ℝ) ^ 2) ≤
      G k - G (k+1):=by
    intro k
    have h7:(7:ℝ) ≤ ((2*k+65:ℕ):ℝ):=by push_cast; linarith [k.cast_nonneg (α:=ℝ)]
    have h:=two_mul_log_div_sq_le h7
    have e1:((2*k+65:ℕ):ℝ) - 2=((2*k+63:ℕ):ℝ):=by push_cast; ring
    have e2:((2*(k+1)+63:ℕ):ℝ)=((2*k+65:ℕ):ℝ):=by push_cast; ring
    rw [e1] at h
    simp only [hG,e2]
    exact h
  have htel:=Finset.sum_range_sub' G K
  have hGK:0 ≤ G K:=by
    simp only [hG]
    have:(1:ℝ) ≤ ((2*K+63:ℕ):ℝ):=by push_cast; linarith [K.cast_nonneg (α:=ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0:G 0=(log 63+1) / 63:=by norm_num [hG]
  have hsum:=Finset.sum_le_sum fun k (_:k ∈ range K) => hstep k
  rw [← Finset.mul_sum,htel,hG0] at hsum
  linarith
abbrev large_primes {P:Finset ℕ} (hp:∀ p ∈ P,p.Prime) (hb:∀ p ∈ P,64<p) :
    ∑ p ∈ P,log (p:ℝ) / (p:ℝ) ^ 2 < 1 / 24:=by
  let a:=range (P.sup id+1)
  have s:P ⊆ a.image (fun k => 2*k+65):=by
    intro p h
    have l:p ≤ P.sup id:=Finset.le_sup (f:=id) h
    have:=hb p h
    rcases (hp p h).eq_two_or_odd' with r|⟨j,e⟩
    · omega
    exact mem_image.mpr ⟨(p-65)/2,mem_range.mpr (by omega),by omega⟩
  have i:Set.InjOn (fun k => 2*k+65) (a:Set ℕ):=by intro x _ y _ h;simp only at h;omega
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg s
    (fun p _ _ => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)))
  rw [sum_image i]
  apply (tail64 _).trans_lt
  have g:=log_le_log (by norm_num:(0:ℝ)<63) (show (63:ℝ)≤2^6 by norm_num)
  rw [log_pow] at g
  norm_num at g
  linarith [log_two_lt_d9]
end A004432Det.Primes
end
/- ELEM/Divisibility/Main.lean -/
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero {c:ℕ} (hc:1 ≤ c) {z:OK c} (hz:z ≠ 0) :
    0 < QuadraticAlgebra.norm z:=by
  rw [QuadraticAlgebra.norm_def]
  have hc':(1:ℤ) ≤ c:=by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre:z.re ≠ 0:=by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero,sub_zero,add_zero]
    exact mul_self_pos.mpr hre
  · have h1:0 < z.im*z.im:=mul_self_pos.mpr him
    have hcpos:(0:ℤ) < c:=by omega
    nlinarith only [mul_pos hcpos h1,sq_nonneg z.re]
variable (q R:ℕ)
abbrev divisibility_of_subset (hq:AnalyticSetting q) (hq4:64*q < R)
    (f:Row R → Col q R) (hf:minor q R f ≠ 0) (P:Finset ℕ) (hPR:P ⊆ Nat.primesLE R)
    (hPi:∀ p ∈ P,IsInert (cq q) p) (h3:∀ p ∈ P,64<p) :
    (∑ p ∈ P,Real.log p / p) - (∑ p ∈ P,Real.log p / p) / (2*Sof R) - 5/2 ≤
      Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R):=by
  classical
  have hPp:∀ p ∈ P,p.Prime:=fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR:4096 ≤ R:=by
    have h1:32768 ≤ q:=hq.large
    omega
  have hS0:0 < Sof R:=by unfold Sof; omega
  have hS13:R ≤ 65*Sof R:=by unfold Sof; omega
  set S:=Sof R with hSdef
  set H:ℕ → ℕ:=fun p => ∑ i:Row R,hgt p (Sof R) i.1 i.2 with hH
  set N:=QuadraticAlgebra.norm (minor q R f) with hN
  have hc:1 ≤ cq q:=by unfold cq; have:=hq.large; omega
  have hNpos:0 < N:=norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P,(p:ℤ) ^ (2*H p) ∣ N:=by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P,(p:ℤ) ^ (2*H p) ≤ N:=Int.le_of_dvd hNpos hdvd
  have hpow:∀ p ∈ P,(0:ℝ) < (p:ℝ) ^ (2*H p):=fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P,2*(H p:ℝ)*Real.log p ≤ Real.log (Delta q R f):=by
    have e : ∑ p ∈ P,2*(H p:ℝ)*Real.log p=Real.log (∏ p ∈ P,(p:ℝ) ^ (2*H p)):=by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e,Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0:(0:ℝ) < R:=by exact_mod_cast (show 0 < R by omega)
  have hSr:(0:ℝ) < S:=by exact_mod_cast hS0
  have hterm:∀ p ∈ P,
      (S:ℝ)*R ^ 2*(Real.log p / p) - S*R*Real.log p - (R:ℝ) ^ 3 / 3*(Real.log p / p ^ 2)
        - (R:ℝ) ^ 2 / 2*(Real.log p / p) ≤ 2*(H p:ℝ)*Real.log p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hPp p hp).pos
    have hlogp:0 ≤ Real.log p:=Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13:=two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc:(H p:ℝ) = ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e:(S:ℝ)*R ^ 2*(Real.log p / p) - S*R*Real.log p -
        (R:ℝ) ^ 3 / 3*(Real.log p / p ^ 2) - (R:ℝ) ^ 2 / 2*(Real.log p / p) =
        ((S:ℝ)*R*(R - p) / p - (R:ℝ) ^ 3 / (3*p ^ 2) - (R:ℝ) ^ 2 / (2*p)) *
          Real.log p:=by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum:=sum_le_sum hterm
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P,Real.log p < 3 / 2*R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P,Real.log p / (p:ℝ) ^ 2 < 1 / 24:=A004432Det.Primes.large_primes hPp h3
  have hI:0 ≤ ∑ p ∈ P,Real.log p / p:=sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P,Real.log p / p
  set θ := ∑ p ∈ P,Real.log p
  set B := ∑ p ∈ P,Real.log p / (p:ℝ) ^ 2
  have t1:(S:ℝ)*R*θ ≤ S*R*(3 / 2*R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2:(R:ℝ) ^ 3 / 3*B ≤ (R:ℝ) ^ 3 / 3*(1 / 24) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3:(R:ℝ) ^ 3 ≤ (R:ℝ) ^ 2*(65*S):=by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e:(I - I / (2*S) - 5/2)*((R:ℝ) ^ 2*S) =
      S*R ^ 2*I - (R:ℝ) ^ 2 / 2*I - 5/2*R ^ 2*S:=by
    field_simp
  rw [e]
  nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound:DivisibilityBound:=by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    (fun p hp => (mem_filter.mp hp).2.2) (fun p hp => (mem_filter.mp hp).2.1)
end A004432Det
end
/- ELEM/Primes/Mertens.lean -/
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
abbrev log_factorial_eq_sum (m:ℕ) :
    log ((m !:ℕ):ℝ) = ∑ p ∈ primesLE m,((m !).factorization p:ℝ)*log (p:ℝ):=by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization,Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1,hp.1⟩
abbrev factorization_factorial_mul_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    (p - 1)*(m !).factorization p ≤ m:=by
  have:=Fact.mk hp
  rw [Nat.factorization_def _ hp,sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
abbrev div_le_factorization_factorial {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m / p ≤ (m !).factorization p:=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb:Nat.log p m < m+1:=Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1:1 ∈ Ico 1 (m+1):=by simp; omega
  have:=Finset.single_le_sum (f:=fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
abbrev factorization_factorial_mul_log_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    ((m !).factorization p:ℝ)*log (p:ℝ) ≤
      m*(log (p:ℝ) / p)+2*m*(log (p:ℝ) / (p:ℝ) ^ 2):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp1:(0:ℝ) < (p:ℝ) - 1:=by linarith
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hv:((p:ℝ) - 1)*((m !).factorization p:ℝ) ≤ m:=by
    have:=(Nat.cast_le (α:=ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at this
  have hdiv:((m !).factorization p:ℝ) ≤ m / ((p:ℝ) - 1):=by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac:(m:ℝ) / ((p:ℝ) - 1) ≤ m / p+2*m / (p:ℝ) ^ 2:=by
    have hm:(0:ℝ) ≤ m:=m.cast_nonneg
    have hp0:(0:ℝ) < p:=by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity),div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2),mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p:ℝ)*log (p:ℝ) ≤ (m / p+2*m / (p:ℝ) ^ 2)*log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _=m*(log (p:ℝ) / p)+2*m*(log (p:ℝ) / (p:ℝ) ^ 2):=by ring
abbrev mul_log_div_sub_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m*(log (p:ℝ) / p) - log (p:ℝ) ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hfl:(m:ℝ) / p - 1 ≤ ((m / p:ℕ):ℝ):=by
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv:(m:ℝ) / p - 1 ≤ ((m !).factorization p:ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m*(log (p:ℝ) / p) - log (p:ℝ)=((m:ℝ) / p - 1)*log p:=by ring
    _ ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial (m:ℕ) :
    (m:ℝ)*log m - m ≤ log ((m !:ℕ):ℝ):=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:=Real.pow_div_factorial_le_exp (m:ℝ) hm0.le m
  have h':=Real.log_le_log (by positivity) h
  rw [Real.log_exp,Real.log_div (by positivity) hf0.ne',Real.log_pow] at h'
  linarith
abbrev log_factorial_le_mul_log (m:ℕ):log ((m !:ℕ):ℝ) ≤ m*log m:=by
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:((m !:ℕ):ℝ) ≤ (m:ℝ) ^ m:=by exact_mod_cast Nat.factorial_le_pow m
  have:=Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
abbrev log_sub_lt_sum_log_div {m:ℕ} (hm:1 ≤ m) :
    log (m:ℝ) - 7 / 3 < ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hB:=sum_log_div_sq_lt_two_thirds (s:=primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum:log ((m !:ℕ):ℝ) ≤
      m * ∑ p ∈ primesLE m,log (p:ℝ) / p +
        2*m * ∑ p ∈ primesLE m,log (p:ℝ) / (p:ℝ) ^ 2:=by
    rw [log_factorial_eq_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow:=mul_log_sub_le_log_factorial m
  have:(m:ℝ)*(log m - 7 / 3) < m * ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add {m:ℕ} (hm:1 ≤ m) :
    ∑ p ∈ primesLE m,log (p:ℝ) / p < log (m:ℝ)+3 / 2:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hθ:=sum_log_lt_three_halves_mul (s:=primesLE m) (n:=m) (subset_refl _) hm
  have hsum:m * ∑ p ∈ primesLE m,log (p:ℝ) / p - ∑ p ∈ primesLE m,log (p:ℝ) ≤
      log ((m !:ℕ):ℝ):=by
    rw [log_factorial_eq_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup:=log_factorial_le_mul_log m
  have:(m:ℝ) * ∑ p ∈ primesLE m,log (p:ℝ) / p < m*(log m+3 / 2):=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_Ioc_eq_sub {m n:ℕ} (hmn:m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime,log (p:ℝ) / p =
      ∑ p ∈ primesLE n,log (p:ℝ) / p - ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
  rw [eq_sub_iff_add_eq,← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp:p.Prime <;> simp only [mem_filter,mem_Ioc,mem_primesLE,hp,and_true,
      and_false,false_and]
    omega
  · ext p
    by_cases hp:p.Prime <;> simp only [mem_filter,mem_primesLE,not_lt,hp,and_true,
      and_false,false_and]
    omega
abbrev log_sub_log_sub_lt_sum_Ioc {m n:ℕ} (hm:1 ≤ m) (hmn:m ≤ n) :
    log (n:ℝ) - log (m:ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime,log (p:ℝ) / p:=by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn),sum_log_div_lt_log_add hm]
abbrev sum_log_div_lt_log_add_of_subset {s:Finset ℕ} {n:ℕ} (hs:s ⊆ primesLE n)
    (hn:1 ≤ n) : ∑ p ∈ s,log (p:ℝ) / p < log (n:ℝ)+3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)
end A004432Det.Primes
end
/- ELEM/Primes/LemmaTwo.lean -/
section
namespace A004432Det.Primes
abbrev lemmaTwoTheta:A004432Det.LemmaTwoTheta:=fun _ hx =>
  theta_lt_three_halves_mul (by linarith)
abbrev lemmaTwoA:A004432Det.LemmaTwoA:=fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega),sum_log_div_lt_log_add (by omega)⟩
end A004432Det.Primes
end
namespace A004432Det
/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R:ℕ} (hn:8192 ≤ n) (hR:R.Prime)
    (hi:IsInert n R) (hlo:64*(4*n) < R) (hhi:R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-5/2 ≤
      131/256*Real.log R+129/512*Real.log (4*n:ℕ)+129/128*Real.log 2+6*Real.log R/R:=by
  have hq:AnalyticSetting (4*n):=⟨by omega,dvd_mul_right _ _⟩
  have he:IsInert (cq (4*n)) R:=by simpa [cq] using hi
  obtain ⟨f,hf⟩:=nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432Spacing
open Real Finset MeasureTheory
private abbrev rd {x:ℝ} (hx:0 < x) :
    HasDerivAt (fun t:ℝ => log t/t) ((1-log x)/x^2) x:=by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'
lemma root_weight (v:ℕ → ℝ) (hv:∀ p,0 ≤ v p) {a b A B:ℝ}
    (hA:0 ≤ A) (ha:exp 1 ≤ a) (hab:a ≤ b)
    (hN:∀ t ∈ Set.Icc a b,∑ k ∈ Icc 0 ⌊t⌋₊,v k ≤ A*√t+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,(log (k:ℝ)/k)*v k ≤
      A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2):=by
  let f (t:ℝ):=log t/t
  let N (t:ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊,v k
  let G (t:ℝ):=A*√t+B*t
  let H (t:ℝ):=A*(2*(log t+1)/√t)+B*(log t-log t^2/2)
  have ha0:=(exp_pos 1).trans_le ha
  have hloga:1 ≤ log a:=by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t:ℝ) (ht:t ∈ Set.Icc a b):0 < t:=ha0.trans_le ht.1
  have hdiff (t:ℝ) (ht:t ∈ Set.Icc a b):DifferentiableAt ℝ f t :=
    (rd (hpos t ht)).differentiableAt
  have hdf (t:ℝ) (ht:t ∈ Set.Icc a b):deriv f t=(1-log t)/t^2 :=
    (rd (hpos t ht)).deriv
  have hcont:ContinuousOn (fun t:ℝ => (1-log t)/t^2) (Set.Icc a b):=by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint:IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont:ContinuousOn G (Set.Icc a b):=by dsimp [G]; fun_prop
  have hGint:IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint:IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b,deriv f t*G t ≤ ∫ t in Set.Ioc a b,deriv f t*N t:=by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem:t ∈ Set.Icc a b:=⟨ht.1.le,ht.2⟩
    have hneg:deriv f t ≤ 0:=by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b,deriv f t*G t=H b-H a:=by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h:=Real.hasDerivAt_log (hpos t ht).ne'
      have ht0:=hpos t ht
      have u:=Real.hasDerivAt_sqrt ht0.ne'
      have hh:HasDerivAt (fun x:ℝ => 2*(log x+1)/√x)
          ((1-log t)/t^2*√t) t:=by
        apply (((h.add_const 1).const_mul 2).fun_div u (sqrt_pos.mpr ht0).ne').congr_deriv
        have hr:=sqrt_pos.mpr ht0
        have hs:=sq_sqrt ht0.le
        generalize √t=r at hr hs ⊢
        rw [← hs]
        field_simp
        <;> ring
      have hd:=(hh.const_mul A).add ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0:=ha0.trans_le hab
  have hfb:0 ≤ f b:=div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN:=mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop:0 ≤ f a*N a:=mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he:=sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b,deriv f t*N t at he
  have he':f b*G b-(H b-H a) ≤ A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2):=by
    dsimp [f,G,H]
    have b1:1 ≤ log b:=hloga.trans (log_le_log ha0 hab)
    have ub:A*(log b/b*√b) ≤ A*(2*(log b+1)/√b):=by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hb0 (sqrt_pos.mpr hb0),mul_assoc,← sq,sq_sqrt hb0.le]
      nlinarith
    have u:log b/b*b=log b:=div_mul_cancel₀ _ hb0.ne'
    have v:=congrArg (fun x => B*x) u
    linarith only [ub,v]
  apply le_trans _ he' 
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith
end A004432Spacing
namespace A004432PrimeMass
open Classical Finset Real A004432Det
def Split (n p:ℕ):=p.Prime∧64 < p∧∃ r:ZMod p,r ≠ 0∧r^2+(n:ZMod p)=0
noncomputable def weight (p:ℕ):ℝ:=log (p:ℝ)/p
lemma W (p:ℕ):0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
noncomputable def tp (R:ℕ) := ∑ p ∈ Nat.primesLE R,weight p
lemma small:3/2 ≤ tp 16∧tp 16 ≤ 19/10:=by
  have f:Nat.primesLE 16={2,3,5,7,11,13}:=by decide +kernel
  have g (x:ℝ) (a:ℕ) (b:(2:ℝ)^a≤x) (c:x≤2^(a+1)) :
      a*log 2≤log x∧log x≤(a+1)*log 2:=by
    have z:=log_le_log (by positivity) b
    have u:=log_le_log (lt_of_lt_of_le (by positivity) b) c
    rw [log_pow] at z u
    push_cast at u
    exact ⟨z,u⟩
  have u:=g 5 2 (by norm_num) (by norm_num)
  have v:=g 7 2 (by norm_num) (by norm_num)
  have r:=g 11 3 (by norm_num) (by norm_num)
  have s:=g 13 3 (by norm_num) (by norm_num)
  norm_num at u v r s
  unfold tp
  rw [f]
  norm_num [weight]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_three_lt_d9,Real.log_three_gt_d9]
private abbrev factor_log_le {n:ℕ} (hn:0 < n) :
    (∑ p ∈ n.primeFactors,log (p:ℝ)) ≤ log n:=by
  have hpos:0 < ∏ p ∈ n.primeFactors,p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle:=Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog:=Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors,p:ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors,p:ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod,Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
abbrev determinant_errors {R S I:ℝ} (hR:100000000 ≤ R) (hS:R ≤ 80*S)
    (hI:I ≤ Real.log R+3/2) :
    I/(2*S)+6*Real.log R/R ≤ 1/20:=by
  have hR₀:0 < R:=by linarith
  have hS₀:0 < 2*S:=by linarith
  have hlog:0 ≤ Real.log R:=Real.log_nonneg (by linarith)
  have hs₀:=Real.sqrt_pos.mpr hR₀
  have hsq:=Real.sq_sqrt hR₀.le
  have hs:10000 ≤ Real.sqrt R:=Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy:Real.log R ≤ 2*Real.sqrt R:=by
    have hlog':=Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac:I/(2*S) ≤ (40*(Real.log R+3/2))/R:=by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr:=mul_le_mul_of_nonneg_right hI hR₀.le
    have hr':=mul_le_mul_of_nonneg_left hS (by linarith:0 ≤ Real.log R+3/2)
    nlinarith only [hr,hr']
  calc
    I/(2*S)+6*Real.log R/R ≤ (40*(Real.log R+3/2))/R+6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1/20:=by
      rw [← add_div,div_le_iff₀ hR₀]
      have hr:=mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy,hs,hsq,hr]
lemma small64:tp 64 ≤ 69/20:=by
  let P:Finset ℕ:={17,19,23,29,31,37,41,43,47,53,59,61}
  have h:Nat.primesLE 64=Nat.primesLE 16 ∪ P:=by decide +kernel
  have g:Disjoint (Nat.primesLE 16) P:=by decide +kernel
  have l : ∑ p∈P,weight p ≤ ∑ p∈P,6*log 2/(p:ℝ):=by
    apply sum_le_sum
    intro p hp
    have j:p∈Nat.primesLE 64:=h.symm ▸ mem_union_right _ hp
    obtain ⟨a,b⟩:=Nat.mem_primesLE.mp j
    have c:=log_le_log (Nat.cast_pos.mpr b.pos:(0:ℝ)<p) (show (p:ℝ)≤2^6 by exact_mod_cast a)
    rw [log_pow] at c
    norm_num at c
    exact div_le_div_of_nonneg_right c (by positivity)
  unfold tp
  rw [h,sum_union g]
  have t:=small.2
  unfold tp at t
  have b:(∑ p∈P,6*log 2/(p:ℝ))≤31/20:=by
    norm_num [P]
    linarith [Real.log_two_lt_d9]
  linarith [Real.log_two_lt_d9]
noncomputable def bank (n R:ℕ):=(Nat.primesLE R).filter (Split n)
noncomputable def ink (n R:ℕ):=(Nat.primesLE R).filter (fun p => 64 < p∧IsInert n p)
lemma pay {n R:ℕ} (hn:10^8 ≤ n) :
    tp R ≤ (∑ p ∈ bank n R,weight p)+tp 64+(∑ p ∈ ink n R,weight p)+log n/65:=by
  let h:=(Nat.primesLE R).filter fun p => 64<p∧p∣n
  have he:(∑ p ∈ h,weight p) ≤ log n/65:=by
    have f:h ⊆ n.primeFactors:=by
      intro p hp
      obtain ⟨g,_,a⟩:=mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE g,a,by omega⟩
    rw [le_div_iff₀ (by norm_num),Finset.sum_mul]
    apply le_trans _ (factor_log_le (show 0<n by omega))
    refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_le_sum_of_subset_of_nonneg f (fun p _ _ => log_natCast_nonneg p))
    have u:(65:ℝ)≤p:=by exact_mod_cast (show 65 ≤ p from (mem_filter.mp hp).2.1)
    unfold weight
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith:(0:ℝ)<p)]
    exact mul_le_mul_of_nonneg_left u (log_natCast_nonneg _)
  have s:Nat.primesLE R ⊆ bank n R ∪ Nat.primesLE 64 ∪ ink n R ∪ h:=by
    intro p hp
    have pr:=Nat.prime_of_mem_primesLE hp
    by_cases b:64 < p
    · by_cases d:p ∣ n
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,b,d⟩)
      refine mem_union_left _ ?_
      by_cases a:IsInert n p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega,a⟩)
      unfold IsInert at a
      push Not at a
      obtain ⟨r,hr⟩:=a
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,pr,b,r,?_,?_⟩))
      · rintro rfl
        apply d
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using hr.symm
      · simp at hr
        exact eq_neg_iff_add_eq_zero.mp hr
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (Nat.mem_primesLE.mpr ⟨by omega,pr⟩)))
  have u (a b:Finset ℕ) : ∑ p ∈ a ∪ b,weight p ≤ (∑ p ∈ a,weight p)+(∑ p ∈ b,weight p):=by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => W p)
  exact (sum_le_sum_of_subset_of_nonneg s (fun p _ _ => W p)).trans
    ((u _ _).trans (add_le_add ((u _ _).trans (add_le_add_left (u _ _) _)) he))
lemma mass {n:ℕ} (hn:10^8 ≤ n) (ht:29 ≤ log (4*n:ℕ)) :
    177/200*log (4*n:ℕ) ≤ ∑ p ∈ bank n ((4*n)^3),weight p:=by
  let q:=4*n
  let R:=q^3
  let t:=log (q:ℝ)
  have t0:29 ≤ t:=ht
  have kq:64 ≤ q:=by unfold q;omega
  have r1:2 ≤ 64*q:=by omega
  have r2:64*q≤R:=by unfold R;nlinarith [Nat.pow_le_pow_right (show 0<q by omega) (by decide:2≤3)]
  have h2:2≤R:=r1.trans r2
  have low:3*t-7/3 < tp R:=by
    have g:=(Primes.lemmaTwoA R h2).1
    dsimp [R] at *
    rw [Nat.cast_pow,log_pow] at g
    norm_num only [Nat.cast_ofNat] at g
    exact g
  change 177/200*t ≤ ∑ p ∈ bank n R,weight p
  let a:=(ink n R).filter fun p => 64*q<p
  by_cases e:a.Nonempty
  · let m:=a.max' e
    have ma:m ∈ a:=max'_mem a e
    obtain ⟨mi,ml⟩:=mem_filter.mp ma
    obtain ⟨mp,g,mt⟩:=mem_filter.mp mi
    obtain ⟨mr,pr⟩:=Nat.mem_primesLE.mp mp
    have sub:ink n R ⊆ ink n m:=by
      intro p hp
      obtain ⟨u,h⟩:=mem_filter.mp hp
      apply mem_filter.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primesLE u⟩,h⟩
      by_cases l:64*q<p
      · exact le_max' a p (mem_filter.mpr ⟨hp,l⟩)
      omega
    have up:=sum_le_sum_of_subset_of_nonneg (f:=weight) sub (fun p _ _ => W p)
    have um:(∑ p ∈ ink n m,weight p) ≤ log m+3/2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => W p)).trans
        (Primes.lemmaTwoA m pr.two_le).2.le
    have hb:m ≤ q^5:=mr.trans (Nat.pow_le_pow_right (by omega) (by decide:3 ≤ 5))
    have hD:=inert_weight_bound (by omega:8192≤n) pr mt ml hb
    have eq:Iinert (4*n) m = ∑ p ∈ ink n m,weight p:=by
      change (∑ p ∈ ink (cq (4*n)) m,weight p)=_
      rw [show cq (4*n)=n by unfold cq;omega]
    rw [eq] at hD
    have mm:10^8≤ m:=by unfold q at *;omega
    have er:=determinant_errors (by exact_mod_cast mm:(100000000:ℝ)≤ m)
      (show (m:ℝ)≤80*(Sof m:ℝ) by exact_mod_cast (show m≤80*Sof m by unfold Sof;omega)) um
    have big:log m ≤ 3*t:=by
      have j:=log_le_log (by positivity:(0:ℝ)< m) (Nat.cast_le.mpr mr)
      unfold R at j
      rw [Nat.cast_pow,log_pow] at j
      norm_num only [Nat.cast_ofNat] at j
      exact j
    have nl:log n ≤ t:=log_le_log (by positivity) (by exact_mod_cast (show n≤q by unfold q;omega))
    have k:=pay (R:=R) hn
    change _ ≤ 131/256*log m+129/512*t+_+_ at hD
    linarith only [t0,low,up,hD,er,big,nl,k,small64,Real.log_two_lt_d9]
  have sub:Nat.primesLE R ⊆ Nat.primesLE (64*q) ∪ bank n R:=by
    intro p hp
    have pr:=Nat.prime_of_mem_primesLE hp
    by_cases h:p ≤ 64*q
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    have l:n<p:=by unfold q at *;omega
    have m:¬ IsInert n p:=fun u =>
      e ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by omega,u⟩,by omega⟩⟩
    unfold IsInert at m
    push Not at m
    obtain ⟨r,hr⟩:=m
    refine mem_union_right _ (mem_filter.mpr ⟨hp,pr,by omega,r,?_,?_⟩)
    · rintro rfl
      have b:=(ZMod.natCast_eq_zero_iff n p).mp (by simpa using hr.symm)
      exact (not_le_of_gt l) (Nat.le_of_dvd (by omega) b)
    · simp at hr
      exact eq_neg_iff_add_eq_zero.mp hr
  have z:tp R ≤ tp (64*q)+(∑ p ∈ bank n R,weight p):=by
    unfold tp
    rw [← sum_union_inter]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => W p)).trans
      (le_add_of_nonneg_right (sum_nonneg fun p _ => W p))
  have j:=(Primes.lemmaTwoA _ r1).2
  change tp (64*q)<log ((↑(64*q:ℕ)):ℝ)+3/2 at j
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),show (↑(64:ℕ):ℝ)=2^6 by norm_num,log_pow] at j
  norm_num only [Nat.cast_ofNat] at j
  change tp (64*q)<6*log 2+t+3/2 at j
  linarith [Real.log_two_lt_d9]
end A004432PrimeMass
namespace PowerEight
namespace Fan.Ham
structure Q where
  r:ℤ
  x:ℤ
  y:ℤ
  z:ℤ
def mul (a b:Q):Q :=
  ⟨a.r*b.r-a.x*b.x-a.y*b.y-a.z*b.z,
   a.r*b.x+a.x*b.r+a.y*b.z-a.z*b.y,
   a.r*b.y+a.y*b.r+a.z*b.x-a.x*b.z,
   a.r*b.z+a.z*b.r+a.x*b.y-a.y*b.x⟩
def bar (a:Q):Q:=⟨a.r,-a.x,-a.y,-a.z⟩
def mag (a:Q):=a.r^2+a.x^2+a.y^2+a.z^2
def pureQ (v:Vec):Q:=⟨0,v.x,v.y,v.z⟩
def spin (a:Q) (v w:Vec):=mul a (pureQ v)=mul (pureQ w) a
def line (v:Vec) (x y:ℤ):Q:=⟨x,y*v.x,y*v.y,y*v.z⟩
def sizeQ (n:ℤ) (q:Q):Q:=⟨n*q.r,n*q.x,n*q.y,n*q.z⟩
lemma assoc (a b c:Q):mul (mul a b) c=mul a (mul b c):=by
  simp only [mul];congr 1 <;> ring
lemma rev (a b:Q):bar (mul a b)=mul (bar b) (bar a):=by
  simp only [mul,bar];congr 1 <;> ring
lemma back {a:Q} {v w:Vec} (h:spin a v w):spin (bar a) w v:=by
  simp only [spin,mul,bar,pureQ,Q.mk.injEq] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
lemma together {a b:Q} {v w z:Vec} (h:spin a v w) (g:spin b z v) :
    spin (mul a b) z w:=by
  unfold spin at *
  rw [assoc,g,← assoc,h,assoc]
lemma factor (a b:Q):mag (mul (bar a) b)=mag a*mag b:=by
  simp only [mag,mul,bar];ring
lemma mag_line {v:Vec} {n:ℤ} (hv:N v=n) (a b:ℤ) :
    mag (line v a b)=a^2+n*b^2:=by
  rw [← hv]
  simp only [mag,line,N,dot];ring
lemma rotate_zero {F:Type*} [Field F] (x y z A B r s t u:F)
    (hab:A^2+B^2+1=0) (h : -B*x+A*y+z=0)
    (hr:r=A*s+B*t) (hu:u=B*s-A*t) :
    (r^2+s^2-t^2-u^2)*x+2*(s*t+r*u)*y+2*(s*u-r*t)*z=0 ∧
    2*(s*t-r*u)*x+(r^2+t^2-s^2-u^2)*y+2*(t*u+r*s)*z=0 ∧
    2*(s*u+r*t)*x+2*(t*u-r*s)*y+(r^2+u^2-s^2-t^2)*z=0:=by
  rw [hr,hu]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((s^2-t^2)*x+2*s*t*y)*hab+2*(B*(s^2-t^2)-2*A*s*t)*h
  · linear_combination (2*s*t*x-(s^2-t^2)*y)*hab+2*(A*(s^2-t^2)+2*B*s*t)*h
  · linear_combination ((s^2+t^2)*z)*hab-2*(s^2+t^2)*h
def turn (r s t u:ℤ) (v:Vec):Vec :=
  ⟨(r^2+s^2-t^2-u^2)*v.x+2*(s*t+r*u)*v.y+2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x+(r^2+t^2-s^2-u^2)*v.y+2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x+2*(t*u-r*s)*v.y+(r^2+u^2-s^2-t^2)*v.z⟩
lemma turn_div {p:ℕ} [Fact p.Prime] {A B:ZMod p} (v:Vec) (r s t u:ℤ)
    (hab:A^2+B^2+1=0) (h : -B*v.x+A*v.y+v.z=0)
    (hr:(r:ZMod p)=A*s+B*t) (hu:(u:ZMod p)=B*s-A*t):Dvd p (turn r s t u v):=by
  have e:=rotate_zero _ _ _ _ _ _ _ _ _ hab h hr hu
  simp only [Dvd,turn,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact e
def cyc (v:Vec):Vec:=⟨v.y,v.z,v.x⟩
lemma cyc_mag (v:Vec):N (cyc v)=N v:=by simp only [N,dot,cyc];ring
def Lift:=∀ (p:ℕ),0<p → ∀ A B:ℤ,
    (A:ZMod p)^2+(B:ZMod p)^2+1=0 →
    ∃ r s t u:ℤ,r^2+s^2+t^2+u^2=(p:ℤ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s-(A:ZMod p)*t
end Fan.Ham
namespace Fan.Ham
open Real
lemma centreClean {n:ℤ} {v:Vec} (hv:N v=n) (hp:0<n) (hs:Lane.Clean v)
    {q:Q} (g:spin q v v):∃ x y:ℤ,q=line v x y:=by
  let a:=q.x*v.x+q.y*v.y+q.z*v.z
  simp only [spin,mul,pureQ,Q.mk.injEq] at g
  have xy:q.x*v.y=q.y*v.x:=by linarith
  have yz:q.y*v.z=q.z*v.y:=by linarith
  have zx:q.z*v.x=q.x*v.z:=by linarith
  simp only [N,dot] at hv
  have ex:a*v.x=n*q.x:=by unfold a;rw [← hv];linear_combination -v.y*xy+v.z*zx
  have ey:a*v.y=n*q.y:=by unfold a;rw [← hv];linear_combination v.x*xy-v.z*yz
  have ez:a*v.z=n*q.z:=by unfold a;rw [← hv];linear_combination -v.x*zx+v.y*yz
  obtain ⟨y,hy⟩:=clean_dvd (n:=n) (a:=a) hs (lt_of_lt_of_eq hp hv.symm)
    ⟨q.x,ex⟩ ⟨q.y,ey⟩ ⟨q.z,ez⟩
  rw [hy,mul_assoc] at ex ey ez
  refine ⟨q.r,y,?_⟩
  change Q.mk q.r q.x q.y q.z=_
  simp only [line,Q.mk.injEq]
  exact ⟨trivial,(mul_left_cancel₀ hp.ne' ex).symm,(mul_left_cancel₀ hp.ne' ey).symm,
    (mul_left_cancel₀ hp.ne' ez).symm⟩
end Fan.Ham
end PowerEight
open Finset
namespace PowerEight.Fan.Ham
namespace Rows
/-- A spinor with prescribed eigenvalue modulo the prime. -/
def Eigen (p:ℕ) (k:ZMod p) (v:Vec) (a:Q):Prop :=
  let b:=mul a (pureQ v)
  (b.r:ZMod p) = -k*a.r∧(b.x:ZMod p) = -k*a.x ∧
  (b.y:ZMod p) = -k*a.y∧(b.z:ZMod p) = -k*a.z
lemma eigen_poly {F:Type*} [Field F] (x y z A B r s t u k:F)
    (h : -B*x+A*y+z=0) (ha:A*x+B*y=k)
    (hb:A*z-y=k*B) (hc:B*z+x= -k*A)
    (hr:r=A*s+B*t) (hu:u=B*s-A*t) :
    s*x+t*y+u*z= -k*r∧r*x-t*z+u*y=k*s ∧
    r*y+s*z-u*x=k*t∧r*z-s*y+t*x=k*u:=by
  rw [hr,hu]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination s*hc - t*hb
  · linear_combination s*ha - t*h
  · linear_combination t*ha+s*h
  · linear_combination s*hb+t*hc
lemma eigen_plane {F:Type*} [Field F] (x y z k:F)
    (h:x^2+y^2≠0) (g:k^2+(x^2+y^2+z^2)=0) :
    ∃ A B,A^2+B^2+1=0 ∧ -B*x+A*y+z=0∧A*x+B*y=k∧A*z-y=k*B∧B*z+x= -k*A:=by
  refine ⟨(-y*z+k*x)/(x^2+y^2),(x*z+k*y)/(x^2+y^2),?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination (x^2+y^2)*g
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination -y*g
  · field_simp
    linear_combination x*g
def ToPoint (p:ℕ) (v:Vec) (k:ZMod p) :=
  ∃ (w:Vec) (a:Q),N w=N v∧mag a=p∧spin a v w∧Eigen p k v a
def cycle (a:Q):Q:=⟨a.r,a.y,a.z,a.x⟩
lemma cycle_point {p:ℕ} {v:Vec} {k:ZMod p} (H:ToPoint p v k) :
    ToPoint p (cyc v) k:=by
  obtain ⟨w,a,e,b,g,h⟩:=H
  refine ⟨cyc w,cycle a,by rw [cyc_mag,cyc_mag,e],?_,?_,?_⟩
  · simp only [mag,cycle] at *;linarith
  · simp only [spin,mul,pureQ,cyc,cycle,Q.mk.injEq] at g ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · have rot:mul (cycle a) (pureQ (cyc v))=cycle (mul a (pureQ v)):=by
      simp only [mul,pureQ,cycle,cyc];congr 1; ring
    unfold Eigen at h ⊢
    rw [rot]
    exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
lemma turns_eigen {p:ℕ} (hp:0<p) (r s t u:ℤ)
    (hq:r^2+s^2+t^2+u^2=(p:ℤ)) {v:Vec} (e:Dvd p (turn r s t u v)) :
    ∃ w,N w=N v∧spin (bar ⟨r,s,t,u⟩) v w:=by
  obtain ⟨w,hw⟩:=Bound.mul_witness e
  have p0:(p:ℤ)≠0:=by omega
  let a:=bar ⟨r,s,t,u⟩
  refine ⟨w,?_,?_⟩
  · have eq:N (turn r s t u v)=(r^2+s^2+t^2+u^2)^2*N v:=by
      simp only [turn,N,dot];ring
    rw [hw,hq] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    rw [← eq];simp only [N,dot,sm];ring
  have eq:sizeQ (r^2+s^2+t^2+u^2) (mul a (pureQ v)) =
      mul (pureQ (turn r s t u v)) a:=by
    simp only [a,sizeQ,bar,mul,pureQ,turn];congr 1 <;> ring
  rw [hw,hq] at eq
  have e:sizeQ p (mul a (pureQ v))=sizeQ p (mul (pureQ w) a):=by
    rw [eq];simp only [sizeQ,mul,pureQ,sm];congr 1 <;> ring
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' p0] at e
  simp only [spin,mul,Q.mk.injEq]
  exact e
lemma eigen_source (L:Lift) {p:ℕ} (hp:p.Prime) (ho:2<p)
    (k:ZMod p) (hk:k≠0) {v:Vec} (g:k^2+(N v:ZMod p)=0) :
    ToPoint p v k:=by
  let _:Fact p.Prime:=⟨hp⟩
  have aux (u:Vec) (e:N u=N v) (h:(u.x:ZMod p)^2+(u.y:ZMod p)^2≠0) :
      ToPoint p u k:=by
    have eu:k^2+((u.x:ZMod p)^2+(u.y:ZMod p)^2+(u.z:ZMod p)^2)=0:=by
      rw [← e] at g
      simpa [N,dot,sq] using g
    obtain ⟨A,B,a,b,b1,b2,b3⟩:=eigen_plane _ _ _ _ h eu
    have cast (z:ZMod p):((z.val:ℤ):ZMod p)=z:=by simp
    obtain ⟨r,s,t,f,n,m,o⟩:=L p hp.pos A.val B.val (by rw [cast,cast];exact a)
    rw [cast,cast] at m o
    obtain ⟨w,g1,g2⟩:=turns_eigen hp.pos r s t f n (turn_div u r s t f a b m o)
    refine ⟨w,bar ⟨r,s,t,f⟩,g1,by simpa [mag,bar] using n,g2,?_⟩
    have H:=eigen_poly _ _ _ _ _ _ _ _ _ _ b b1 b2 b3 m o
    simp only [Eigen,mul,pureQ,bar]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · convert H.1 using 1;ring
    · convert H.2.1 using 1 <;> ring
    · convert H.2.2.1 using 1 <;> ring
    · convert H.2.2.2 using 1 <;> ring
  by_cases a:(v.x:ZMod p)^2+(v.y:ZMod p)^2≠0
  · exact aux v rfl a
  by_cases b:(v.y:ZMod p)^2+(v.z:ZMod p)^2≠0
  · exact cycle_point (cycle_point (aux (cyc v) (cyc_mag _) b))
  have c:(v.z:ZMod p)^2+(v.x:ZMod p)^2≠0:=by
    intro f
    have two:(2:ZMod p)≠0:=by
      have h:=ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt h.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have j:k^2+((v.x:ZMod p)^2+(v.y:ZMod p)^2+(v.z:ZMod p)^2)=0:=by
      simpa [N,dot,sq] using g
    apply (mul_ne_zero two (pow_ne_zero 2 hk))
    push Not at a b
    linear_combination 2*j-a-b-f
  exact cycle_point (aux (cyc (cyc v)) (by rw [cyc_mag,cyc_mag]) c)
/-- The eight integral units act on the left. -/
def base (i:Fin 4):Q :=
  if i.val=0 then ⟨1,0,0,0⟩ else if i.val=1 then ⟨0,1,0,0⟩ else
  if i.val=2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩
def unit (i:Fin 4 × Bool):=sizeQ (if i.2 then 1 else -1) (base i.1)
def flipU (i:Fin 4 × Bool) (w:Vec):Vec :=
  ⟨if i.1.val=0∨i.1.val=1 then w.x else -w.x,
   if i.1.val=0∨i.1.val=2 then w.y else -w.y,
   if i.1.val=0∨i.1.val=3 then w.z else -w.z⟩
lemma unit_good (i:Fin 4 × Bool) (w:Vec) :
    spin (unit i) w (flipU i w)∧N (flipU i w)=N w∧mag (unit i)=1:=by
  rcases i with ⟨i,j⟩
  fin_cases i <;> cases j <;> norm_num [spin,mul,unit,base,flipU,sizeQ,mag,N,dot,pureQ,Q.mk.injEq]
lemma unit_unique {i j:Fin 4 × Bool} (e:unit i=unit j):i=j:=by
  have chk:∀ a b:Fin 4 × Bool,
      (unit a).r=(unit b).r → (unit a).x=(unit b).x →
      (unit a).y=(unit b).y → (unit a).z=(unit b).z → a=b:=by decide +kernel
  exact chk _ _ (congrArg Q.r e) (congrArg Q.x e) (congrArg Q.y e) (congrArg Q.z e)
lemma eigen_unit {p:ℕ} {k:ZMod p} {v:Vec} {a:Q} (h:Eigen p k v a)
    (i:Q):Eigen p k v (mul i a):=by
  unfold Eigen
  rw [assoc]
  let b:=mul a (pureQ v)
  change (b.r:ZMod p) = -k*a.r∧(b.x:ZMod p) = -k*a.x ∧
    (b.y:ZMod p) = -k*a.y∧(b.z:ZMod p) = -k*a.z at h
  change ((mul i b).r:ZMod p)=_∧((mul i b).x:ZMod p)=_ ∧
    ((mul i b).y:ZMod p)=_∧((mul i b).z:ZMod p)=_
  simp only [mul]
  push_cast
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨by ring,by ring,by ring,by ring⟩
lemma eigen_unique {p:ℕ} (hp:p.Prime) {k l:ZMod p} {v:Vec} {a:Q}
    (m:Squarefree (mag a)) (h:Eigen p k v a) (g:Eigen p l v a):k=l:=by
  let _:Fact p.Prime:=⟨hp⟩
  by_contra z
  have step {x:ℤ} (e : -k*(x:ZMod p) = -l*x):(p:ℤ)∣x:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hx
    exact z (neg_injective (mul_right_cancel₀ hx e))
  obtain ⟨a1,e1⟩:=step (h.1.symm.trans g.1)
  obtain ⟨a2,e2⟩:=step (h.2.1.symm.trans g.2.1)
  obtain ⟨a3,e3⟩:=step (h.2.2.1.symm.trans g.2.2.1)
  obtain ⟨a4,e4⟩:=step (h.2.2.2.symm.trans g.2.2.2)
  apply (Eleven.iPrime hp).not_unit (m _ ?_)
  refine ⟨a1^2+a2^2+a3^2+a4^2,?_⟩
  unfold mag
  rw [e1,e2,e3,e4]
  ring
lemma cancel_spin (a b c:Q) (h:0 < mag c) (e:mul a c=mul b c):a=b:=by
  have inv (q:Q):mul (mul q c) (bar c)=sizeQ (mag c) q:=by
    simp only [mul,sizeQ,bar,mag];congr 1 <;> ring
  have u:=inv a
  rw [e,inv] at u
  cases a;cases b
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' h.ne'] at u
  symm; simp only [Q.mk.injEq]; exact u
abbrev Label:=Bool × Fin 4 × Bool
theorem seed (L:Lift) {v:Vec} {D p:ℕ} (hv:N v=D)
    (sp:A004432PrimeMass.Split D p) :
    ∃ (l:Bool → ZMod p) (W:Bool → Vec) (A:Bool → Q),
      Function.Injective l∧∀ b,N (W b)=N v∧mag (A b)=p∧spin (A b) v (W b)∧Eigen p (l b) v (A b):=by
  obtain ⟨hp,ho0,k,hk,h⟩:=sp
  have ho:2<p:=by omega
  let _:Fact p.Prime:=⟨hp⟩
  let l:Bool → ZMod p:=fun d => if d then k else -k
  have inj:Function.Injective l:=by
    have h2:(2:ZMod p)≠0:=by
      have e:=ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt e.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have g:k≠ -k:=fun e => mul_ne_zero h2 hk (by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr e)
    rintro (_|_) (_|_) e <;> first | rfl | exact (g e).elim | exact (g e.symm).elim
  have pnt (b:Bool):ToPoint p v (l b):=by
    apply eigen_source L hp ho
    · cases b <;> simpa [l] using hk
    · rw [hv]
      cases b <;> simpa [l] using h
  unfold ToPoint at pnt
  choose W A hs using pnt
  exact ⟨l,W,A,inj,hs⟩
theorem supply (L:Lift) {v:Vec} {D p:ℕ} (hv:N v=D)
    (sp:A004432PrimeMass.Split D p) :
    ∃ (W:Label → Vec) (A:Label → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=p∧spin (A i) v (W i):=by
  have hp:=sp.1
  obtain ⟨l,W,A,inj,hs⟩:=seed L hv sp
  let a (i:Label):=mul (unit i.2) (A i.1)
  have eq (i:Label):mag (a i)=p:=by
    have g:=factor (bar (unit i.2)) (A i.1)
    rw [show bar (bar (unit i.2))=unit i.2 by simp [bar],
      show mag (bar (unit i.2))=1 by simpa [bar,mag] using (unit_good i.2 v).2.2,
      one_mul,(hs i.1).2.1] at g
    exact g
  refine ⟨fun i => flipU i.2 (W i.1),a,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have e1:b=c:=by
      apply inj
      apply eigen_unique hp (a:=a (b,i)) (by rw [eq (b,i)]; exact (Eleven.iPrime hp).squarefree) (eigen_unit (hs b).2.2.2 (unit i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (unit j)
    subst c
    have e2:i=j:=unit_unique (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1];exact_mod_cast hp.pos) e)
    rw [e2]
  · intro i
    have hU:=unit_good i.2 (W i.1)
    exact ⟨hU.2.1.trans ((hs _).1.trans hv),eq i,together hU.1 (hs _).2.2.1⟩
open A004432PrimeMass
lemma prod_sf {p q:ℕ} (a:p.Prime) (b:q.Prime) (h:p≠q) :
    Squarefree ((p:ℤ)*q):=by
  have z:=Eleven.iPrime a
  refine squarefree_mul_iff.mpr ⟨z.irreducible.isRelPrime_iff_not_dvd.mpr ?_,
    z.squarefree,(Eleven.iPrime b).squarefree⟩
  exact fun e => h ((Nat.prime_dvd_prime_iff_eq a b).mp (by exact_mod_cast e))
theorem supply2 (L:Lift) {v:Vec} {D p q:ℕ} (hv:N v=D)
    (sp:Split D p) (sq:Split D q) (h:p≠q) :
    ∃ (W:Bool × Label → Vec) (A:Bool × Label → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=(↑(p*q):ℤ)∧spin (A i) v (W i):=by
  obtain ⟨l,W,A,inj,hs⟩:=seed L hv sq
  choose V B HB using fun i => supply L ((hs i).1.trans hv) sp
  let f (i:Bool × Label):=mul (B i.1 i.2) (A i.1)
  have o (i:Bool × Label):mag (f i)=(p:ℤ)*q:=by
    have g:=factor (bar (B i.1 i.2)) (A i.1)
    rw [show bar (bar (B i.1 i.2))=B i.1 i.2 by simp [bar],
      show mag (bar (B i.1 i.2))=p by simpa [bar,mag] using ((HB i.1).2 i.2).2.1,
      (hs i.1).2.1] at g
    exact g
  refine ⟨fun i => V i.1 i.2,f,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have u:b=c:=by
      apply inj
      apply eigen_unique sq.1 (a:=f (b,i)) (by rw [o]; exact prod_sf sp.1 sq.1 h)
        (eigen_unit (hs b).2.2.2 (B b i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (B c j)
    subst c
    have t:i=j:=(HB b).1 (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1]; exact_mod_cast sq.1.pos) e)
    rw [t]
  · intro i
    have a:=(HB i.1).2 i.2
    exact ⟨a.1,by rw [o,Nat.cast_mul],together a.2.2 (hs _).2.2.1⟩
def drift (r b c d:ℤ) (v:Vec):Vec :=
  ⟨-(c^2+d^2)*v.x+(b*c-r*d)*v.y+(b*d+r*c)*v.z,
   (b*c+r*d)*v.x-(b^2+d^2)*v.y+(c*d-r*b)*v.z,
   (b*d-r*c)*v.x+(c*d+r*b)*v.y-(b^2+c^2)*v.z⟩
def total (v:Vec):=v.x+v.y+v.z
lemma drift_sum (r b c d:ℤ) {v:Vec} (x:v.x%2=1) (y:v.y%2=1) (z:v.z%2=1) :
    2 ∣ total (drift r b c d v):=by
  let u:=Vec.mk (v.x/2) (v.y/2) (v.z/2)
  have eq:v=⟨2*u.x+1,2*u.y+1,2*u.z+1⟩:=by
    cases v; simp only [u,Vec.mk.injEq] at *;omega
  refine ⟨total (drift r b c d u)+b*c+b*d+c*d-b^2-c^2-d^2,?_⟩
  conv => lhs; rw [eq]
  simp only [drift,total]
  ring
lemma drift_eq {a:Q} {v w:Vec} (h:spin a v w) :
    sm (mag a) (sub w v)=sm 2 (drift a.r a.x a.y a.z v):=by
  have g:=congrArg (fun b => mul b (bar a)) h
  unfold spin at h
  change mul (mul a (pureQ v)) (bar a)=mul (mul (pureQ w) a) (bar a) at g
  simp only [mul,bar,pureQ,Q.mk.injEq] at g
  simp only [sm,sub,mag,drift,Vec.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -g.2.1
  · linear_combination -g.2.2.1
  · linear_combination -g.2.2.2
def congruent (v w:Vec):=w.x%2=v.x%2∧w.y%2=v.y%2∧w.z%2=v.z%2 ∧
    (v.x%2=1 → v.y%2=1 → v.z%2=1 → total w%4=total v%4)
lemma odd_spin {a:Q} {v w:Vec} (h:spin a v w) (o:mag a%2=1):congruent v w:=by
  let u:=drift a.r a.x a.y a.z v
  have g:sm (mag a) (sub w v)=sm 2 u:=drift_eq h
  simp only [sm,sub,Vec.mk.injEq] at g
  have h1 {x y:ℤ} (e:mag a*x=2*y):2 ∣ x:=by
    have k:(mag a*x)%2=0:=by rw [e];omega
    rw [Int.mul_emod,o,one_mul] at k
    omega
  have p:=h1 g.1
  have q:=h1 g.2.1
  have r:=h1 g.2.2
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x y z
  have b:2∣total u:=drift_sum _ _ _ _ x y z
  have e:mag a*(total w-total v)=2*total u:=by
    unfold total;linear_combination g.1+g.2.1+g.2.2
  have k:(mag a*(total w-total v))%4=0:=by rw [e];omega
  rw [Int.mul_emod] at k
  rcases (by omega:mag a%4=1∨mag a%4=3) with t | t <;> rw [t] at k <;> omega
end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows
variable {ι:Type*} {S:Finset ι} {D r:ℕ} {P:ι → ℕ} {X Y:ι → ℤ}
lemma weight_fibres {α β:Type*} [DecidableEq β] (f:α → β) (S:Finset α)
    {B:ℝ} (h:∀ w ∈ S.image f,((S.filter (fun v => f v=w)).card:ℝ)≤B) :
    (S.card:ℝ) ≤ (S.image f).card*B:=by
  rw [Finset.card_eq_sum_card_image f S,Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans (by rw [Finset.sum_const,nsmul_eq_mul])
def Reg (r:ℕ):=Squarefree (r:ℤ)∧(r:ℤ)%2=1∧¬ (3:ℤ)∣r
noncomputable def loss (D:ℕ):ℝ:=if D%3=0 then 3/2 else 1
lemma loss_ge (D:ℕ):1 ≤ loss D:=by unfold loss;split <;> norm_num
structure Chart (S:Finset ι) (D r:ℕ) (P:ι → ℕ) (X Y:ι → ℤ):Prop where
  prime:Reg r
  large:3<r
  res:D%3≠1
  eqn:∀ i∈S,X i ^ 2+D*Y i ^ 2=(r:ℤ)*P i
  primes:∀ i∈S,Reg (P i)∧3<P i
  unique:∀ i∈S,∀ j∈S,X i=X j → Y i=Y j → i=j
  stride:∀ i∈S,∀ j∈S,Y i=Y j → (r:ℤ) ∣ X i-X j
lemma coordinates {w v:Vec} (hv:N v=D) (hd:0<D) (hs:Lane.Clean v)
    (hm:D%3≠1) {A:ι → Q} (inj:Set.InjOn A S)
    (pv:∀ i∈S,Reg (P i)∧3<P i∧mag (A i)=P i∧spin (A i) v w)
    {b:ι} (hb:b∈S) :
    ∃ X Y,Chart S D (P b) P X Y:=by
  have hD:(0:ℤ)<D:=by omega
  have h (i:ι):∃ x y:ℤ,i∈S → mul (bar (A b)) (A i)=line v x y:=by
    by_cases l:i∈S
    · obtain ⟨x,y,e⟩:=centreClean hv hD hs (together (back (pv _ hb).2.2.2) (pv _ l).2.2.2)
      exact ⟨x,y,fun _ => e⟩
    · exact ⟨0,0,fun g => (l g).elim⟩
  choose x y hh using h
  have hp:=(pv _ hb).1
  have hr:=(pv _ hb).2.2.1
  refine ⟨x,y,hp,(pv _ hb).2.1,hm,?_,fun i hi => ⟨(pv _ hi).1,(pv _ hi).2.1⟩,?_,?_⟩
  · intro i hi
    have g:=factor (A b) (A i)
    rw [hh i hi,mag_line hv,hr,(pv i hi).2.2.1] at g
    exact g
  · intro i hi j hj e f
    have hq:mul (bar (A b)) (A i)=mul (bar (A b)) (A j):=by
      rw [hh i hi,hh j hj,e,f]
    have e1:=congrArg bar hq
    rw [rev,rev] at e1
    have hmag:0 < mag (bar (bar (A b))):=by
      simp only [bar,mag,neg_neg]
      unfold mag at hr
      rw [hr]
      have:=(pv _ hb).2.1;omega
    have e2:=cancel_spin _ _ _ hmag e1
    apply inj hi hj
    have e3:=congrArg bar e2
    simpa only [bar,neg_neg] using e3
  · intro i hi j hj eq
    let subQ:Q:=⟨(A i).r-(A j).r,(A i).x-(A j).x,(A i).y-(A j).y,(A i).z-(A j).z⟩
    have eq2:mul (bar (A b)) subQ=line v (x i-x j) 0:=by
      have q:=hh i hi
      rw [eq] at q
      have g:=hh j hj
      simp only [mul,line,Q.mk.injEq] at g q ⊢
      unfold subQ
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    have f:=factor (A b) subQ
    rw [eq2,mag_line hv,hr] at f
    exact (hp.1.dvd_pow_iff_dvd (by decide:2≠0)).mp (show (P b:ℤ) ∣ (x i-x j)^2 from ⟨mag subQ,by simpa using f⟩)
lemma Chart.at_zero (c:Chart S D r P X Y) :
    (S.filter (fun i => Y i=0)).card ≤ 2:=by
  let U:=S.filter (fun i => Y i=0)
  have bound:U.image X ⊆ ({(r:ℤ),-(r:ℤ)}:Finset ℤ):=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨hi,e⟩:=mem_filter.mp hi
    have g:=c.eqn i hi
    rw [e,zero_pow (by decide:2≠0),mul_zero,add_zero] at g
    have a:r=P i:=by
      have div {a b:ℕ} (ha:Reg a) (l:3<a) (eq:X i^2=(a:ℤ)*b):a∣b:=by
        have u:(a:ℤ) ∣ X i:=(ha.1.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨b,eq⟩
        obtain ⟨w,h⟩:=u
        rw [h,mul_pow,sq (a:ℤ),mul_assoc] at eq
        have e:=mul_left_cancel₀ (show (a:ℤ)≠0 by omega) eq
        exact_mod_cast (show (a:ℤ)∣(b:ℤ) from ⟨w^2,e.symm⟩)
      exact Nat.dvd_antisymm (div c.prime c.large g)
        (div (c.primes _ hi).1 (c.primes _ hi).2 (g.trans (mul_comm _ _)))
    rw [← a,← sq] at g
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp g
  have inj:Set.InjOn X U:=by
    intro i hi j hj e
    obtain ⟨hi,a⟩:=mem_filter.mp hi
    obtain ⟨hj,b⟩:=mem_filter.mp hj
    exact c.unique i hi j hj e (a.trans b.symm)
  change U.card ≤ 2
  rw [← card_image_of_injOn inj]
  apply (card_le_card bound).trans
  exact (card_insert_le _ _).trans (by simp)
lemma odd_large {p:ℕ} (hp:p.Prime) (h:3<p):(p:ℤ)%2=1∧¬(3:ℤ)∣p:=by
  have h2:=hp.eq_two_or_odd
  have h3:¬3∣p:=fun u => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).mp u)
  omega
lemma Chart.res3 (c:Chart S D r P X Y) (i:ι) (hi:i∈S) :
    (X i % 3=0 ↔ D%3 ≠ 0∧Y i %3 ≠ 0):=by
  have e:¬(3:ℤ) ∣ (r:ℤ)*P i:=by
    rw [(by decide:Prime (3:ℤ)).dvd_mul]
    exact not_or.mpr ⟨c.prime.2.2,
      (c.primes _ hi).1.2.2⟩
  rw [← c.eqn _ hi,Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod] at e
  have:=sq_three (X i)
  have:=sq_three (Y i)
  have:=c.res
  rcases (by omega:(D:ℤ)%3=0∨(D:ℤ)%3=2) with t|t <;> rw [t] at e <;> omega
lemma Chart.res2 (c:Chart S D r P X Y) (i:ι) (hi:i∈S) :
    (X i)%2+(D:ℤ)*Y i^2 ≡ 1 [ZMOD 2]:=by
  have e:=congrArg (fun x:ℤ => x%2) (c.eqn i hi)
  have u:=sq_four (X i)
  have h:((r:ℤ)*P i)%2=1:=by
    rw [Int.mul_emod,c.prime.2.1,
      (c.primes _ hi).1.2.1]
    decide
  unfold Int.ModEq;omega
lemma Chart.sep (c:Chart S D r P X Y)
    (i:ι) (hi:i∈S) (j:ι) (hj:j∈S) (hij:i≠j)
    (e:Y i=Y j) (z:X i%3=X j%3):6*(r:ℤ) ≤ |X i-X j| := by
  have ne:X i-X j≠0:=fun h => hij (c.unique i hi j hj (sub_eq_zero.mp h) e)
  have h1:=c.res2 i hi
  have h2:=c.res2 j hj
  rw [e] at h1
  unfold Int.ModEq at h1 h2
  have h6:(6:ℤ) ∣ X i-X j:=by omega
  have d:6*(r:ℤ) ∣ X i-X j:=by
    have h2:=(show Prime (2:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr
      (show ¬ (2:ℤ) ∣ r by have:=c.prime.2.1;omega)
    have h3:=(show Prime (3:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr c.prime.2.2
    have h:IsRelPrime (6:ℤ) r:=h2.mul_left h3
    exact h.mul_dvd h6 (c.stride i hi j hj e)
  exact Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (X i-X j) with g|g <;> rw [g]; exact d; exact dvd_neg.mpr d)
open Real
lemma count_line {S:Finset ι} (f:ι → ℝ) (B:ℝ)
    (h:∀ i ∈ S,|f i|≤B) (sep:∀ i ∈ S,∀ j ∈ S,i≠j → 1≤|f i-f j|)
    (hb:0≤B):(S.card:ℝ) ≤ 1+2*B:=by
  let code:=fun i => ⌊f i+B⌋₊
  have nonneg (i:ι) (hi:i ∈ S):0≤f i+B:=by
    linarith [(abs_le.mp (h i hi)).1]
  have c:S.card ≤ (Finset.range (⌊2*B⌋₊+1)).card:=by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (h i hi)).2]))
    · intro i hi j hj e
      by_contra n
      have u:=sep i hi j hj n
      have a:=Nat.floor_le (nonneg i hi)
      have b:=Nat.floor_le (nonneg j hj)
      have x:=Nat.lt_floor_add_one (f i+B)
      have y:=Nat.lt_floor_add_one (f j+B)
      unfold code at e
      rw [e] at a x
      apply (not_lt_of_ge u)
      rw [abs_lt];constructor <;> linarith
  rw [Finset.card_range] at c
  have e:(S.card:ℝ) ≤ (⌊2*B⌋₊:ℝ)+1:=by exact_mod_cast c
  linarith [Nat.floor_le (show 0≤2*B by positivity)]
noncomputable def row (r:ℕ) (U d z:ℝ):=1 + √(U^2-(d*z)^2)/(3*r)
lemma Chart.single (c:Chart S D r P X Y) {T:ℝ}
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (U d:ℝ)
    (hu:U^2=r*T) (hd:d^2=D) (y:ℤ) :
    ((S.filter (fun i => Y i=y)).card:ℝ) ≤
    row r U d y+if D%3=0∨(3:ℤ)∣y then row r U d y else 0:=by
  let H:=S.filter (fun i => Y i=y)
  let f:=fun i => X i % 3
  have rp:(0:ℝ)<r:=by exact_mod_cast (show 0<r by have:=c.large;omega)
  have b:(H.card:ℝ) ≤ (H.image f).card*row r U d y:=by
    apply weight_fibres
    intro k _
    let V := √(U^2-(d*y)^2)
    have aux:=(show 1+2*(V/(6*r))=row r U d y by
      unfold row V
      ring)
    rw [← aux]
    apply count_line (fun i => X i/(6*(r:ℝ)))
    · intro i hi
      obtain ⟨hi,_⟩:=mem_filter.mp hi
      obtain ⟨hi,hy⟩:=mem_filter.mp hi
      have e:(X i:ℝ)^2+D*(y:ℝ)^2=(r:ℝ)*P i:=by
        have eq:=c.eqn i hi
        rw [hy] at eq
        exact_mod_cast eq
      rw [abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,hu,mul_pow,hd]
      linarith [mul_le_mul_of_nonneg_left (ub i hi) rp.le]
    · intro i hi j hj n
      obtain ⟨h1,e1⟩:=mem_filter.mp hi
      obtain ⟨h2,e2⟩:=mem_filter.mp hj
      obtain ⟨hi,y1⟩:=mem_filter.mp h1
      obtain ⟨hj,y2⟩:=mem_filter.mp h2
      have l:=c.sep i hi j hj n (y1.trans y2.symm) (e1.trans e2.symm)
      rw [← sub_div,abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity),
        one_le_div (by positivity)]
      exact_mod_cast l
    · unfold V; positivity
  have h0:0 ≤ row r U d y:=by unfold row;positivity
  by_cases m:D%3=0∨(3:ℤ)∣y
  · have u:H.image f ⊆ ({1,2}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨hi,e⟩:=mem_filter.mp hi
      simp only [mem_insert,mem_singleton,f]
      have t:=c.res3 _ hi
      rw [e] at t
      omega
    have us:((H.image f).card:ℝ) ≤ 2:=by
      exact_mod_cast (card_le_card u).trans (by decide:({1,2}:Finset ℤ).card ≤ 2)
    rw [if_pos m,← two_mul]
    exact b.trans (mul_le_mul_of_nonneg_right us h0)
  · have u:H.image f ⊆ ({0}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨hi,e⟩:=mem_filter.mp hi
      exact mem_singleton.mpr ((c.res3 _ hi).mpr (by rw [e];omega))
    have us:((H.image f).card:ℝ) ≤ 1:=by
      exact_mod_cast (card_le_card u).trans (by decide:({0}:Finset ℤ).card ≤ 1)
    rw [if_neg m,add_zero]
    exact b.trans (mul_le_of_le_one_left h0 us)
/-- A circumscribed quadratic gives 49/60 in place of the area π/4. -/
lemma arc_telescope {U d:ℝ} (_u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    120*d*U*(∑ j ∈ range a,√(U^2-(d*(j+1:ℝ))^2)) ≤
      123*(d*a)*U^2 - 25*(d*a)^3:=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add]
    push_cast at ha ⊢
    have h1:d*a ≤ U:=by linarith
    refine (add_le_add (ih h1) (le_refl _)).trans ?_
    let z:=d*(a+1:ℝ)
    have zl:0≤z:=by unfold z;positivity
    have hh:0 ≤ U^2-z^2:=by
      exact sub_nonneg.mpr (pow_le_pow_left₀ zl ha 2)
    have v:120*U*√(U^2-z^2) ≤ 123*U^2-75*z^2:=by
      nlinarith [Real.sq_sqrt hh,sq_nonneg (5*√(U^2-z^2)-4*U)]
    have b:0 ≤ d^3*a:=by positivity
    have k:=mul_le_mul_of_nonneg_left v h.le
    unfold z at k
    linarith only [k,b,show (0:ℝ)≤d^3 by positivity]
lemma arc_sum {U d:ℝ} (u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    (∑ j ∈ range a,√(U^2-(d*(j+1:ℝ))^2)) ≤ 49*U^2/(60*d):=by
  have b:=arc_telescope u h a ha
  have p:123*(d*a)*U^2-25*(d*a)^3 ≤ 98*U^3:=by
    have x:0 ≤ d*a:=by positivity
    have e:=sub_nonneg.mpr ha
    have w:0 ≤ 98*U^2-25*(d*a)*U-25*(d*a)^2:=by
      nlinarith [mul_le_mul_of_nonneg_right ha u.le]
    linarith only [mul_nonneg e w]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*U by positivity)
  linarith only [b,p]
lemma rows_sum (r:ℕ) {U d:ℝ} (u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    (∑ j ∈ range a,row r U d (j+1:ℝ)) ≤ U/d+49*U^2/(180*r*d):=by
  simp only [row,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  apply add_le_add ((le_div_iff₀ h).mpr (by linarith))
  refine (div_le_div_of_nonneg_right (arc_sum u h a ha) (show 0≤3*(r:ℝ) by positivity)).trans ?_
  rw [div_div]
  exact le_of_eq (by ring)
lemma triple_sum (r:ℕ) (U d:ℝ) (a:ℕ) :
    (∑ j ∈ range a,if (3:ℤ) ∣ (j:ℤ)+1 then row r U d (j+1:ℝ) else 0) =
      ∑ j ∈ range (a/3),row r U (3*d) (j+1:ℝ):=by
  rw [← sum_filter]
  refine sum_bij' (fun j _ => j/3) (fun j _ => 3*j+2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_range];intros;omega
  · intro j h
    simp only [mem_filter,mem_range] at h
    have e:(j:ℝ)+1=3*((↑(j/3):ℝ)+1):=by exact_mod_cast (show j+1=3*(j/3+1) by omega)
    rw [e]
    simp only [row]
    ring_nf
lemma Chart.both (c:Chart S D r P X Y) {T:ℝ}
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (U d:ℝ)
    (hu:U^2=r*T) (hd:d^2=D) (j:ℕ) :
    (((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)).card:ℝ) ≤
      2*(row r U d (j+1:ℝ)+if D%3=0∨(3:ℤ)∣(j:ℤ)+1 then row r U d (j+1:ℝ) else 0):=by
  classical
  let a:=(j:ℤ)+1
  have sub:((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)) ⊆
      S.filter (fun i => Y i=a) ∪ S.filter (fun i => Y i= -a):=by
    intro i hi
    simp only [mem_filter,mem_union,a] at hi ⊢
    obtain ⟨⟨hi,e⟩,b⟩:=hi
    rcases (show Y i=(j:ℤ)+1∨Y i= -((j:ℤ)+1) by omega) with k|k
    · exact .inl ⟨hi,k⟩
    · exact .inr ⟨hi,k⟩
  have e:=card_le_card sub |>.trans (card_union_le _ _)
  have z:=c.single ub U d hu hd a
  have w:=c.single ub U d hu hd (-a)
  have neg:row r U d (-((a:ℤ):ℝ))=row r U d (a:ℝ):=by simp [row]
  simp only [Int.cast_neg,neg,dvd_neg] at w
  unfold a at z w
  push_cast at z w
  rw [two_mul]
  apply le_trans _ (add_le_add z w)
  exact_mod_cast e
theorem Chart.total (c:Chart S D r P X Y) {T:ℝ} (hT:0<T)
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (hD:0<D) :
    (S.card:ℝ) ≤ 2+2*(loss D*(4/3 * √(r*T)/√D+49/135*T/√D)):=by
  let U := √(r*T)
  let d := √(D:ℝ)
  have rp:0<r:=(show 0<r by have:=c.large;omega)
  have u:0 < U:=by unfold U;positivity
  have h:0 < d:=by unfold d;positivity
  have hu:U^2=r*T:=Real.sq_sqrt (by positivity)
  have hd:d^2=D:=Real.sq_sqrt (by positivity)
  let a := ⌊U/d⌋₊
  have ha:d*a ≤ U:=by rw [mul_comm]; exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  let G:=S.filter (fun i => Y i≠0)
  have g:Set.MapsTo (fun i => (Y i).natAbs-1) (G:Set ι) (range a:Set ℕ):=by
    intro i hi
    obtain ⟨hi,b⟩:=mem_filter.mp hi
    have e:(X i:ℝ)^2+D*(Y i:ℝ)^2=(r:ℝ)*P i:=by exact_mod_cast c.eqn i hi
    have k:(↑(Y i).natAbs:ℝ) ≤ U/d:=by
      rw [le_div_iff₀ h]
      apply le_of_sq_le_sq _ u.le
      have j:((Y i).natAbs:ℝ) = |(Y i:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      rw [mul_pow,hd,hu,j,sq_abs]
      linarith [sq_nonneg (X i:ℝ),mul_le_mul_of_nonneg_left (ub i hi) (show (0:ℝ)≤r by positivity)]
    have f:(Y i).natAbs ≤ a:=Nat.le_floor k
    exact mem_range.mpr (show (Y i).natAbs-1 < a by omega)
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => Y i=0),Nat.cast_add]
  refine add_le_add (by exact_mod_cast c.at_zero) ?_
  change (G.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise g,Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun j _ => c.both ub U d hu hd j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases m:D%3=0
  · simp only [m,true_or,if_true,loss]
    refine (add_le_add (rows_sum r u h a ha) (rows_sum r u h a ha)).trans ?_
    change _ ≤ 3/2*(4/3*U/d+49/135*T/d)
    rw [hu]
    exact le_of_eq (by field_simp;ring)
  simp only [m,false_or,triple_sum,loss,if_false,one_mul]
  have h3:3*d*(a/3:ℕ) ≤ U:=by
    have e:(3:ℝ)*(a/3:ℕ) ≤ a:=by exact_mod_cast (show 3*(a/3)≤a by omega)
    linarith [mul_le_mul_of_nonneg_left e h.le]
  refine (add_le_add (rows_sum r u h a ha) (rows_sum r u (by positivity:0<3*d) _ h3)).trans ?_
  change _ ≤ 4/3*U/d+49/135*T/d
  rw [hu]
  exact le_of_eq (by field_simp;ring)
end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows
variable {ι:Type*} {S:Finset ι} {D r:ℕ} {P:ι → ℕ} {X Y:ι → ℤ}
open Real
lemma Chart.subset (c:Chart S D r P X Y) {F:Finset ι} (g:F ⊆ S) :
    Chart F D r P X Y where
  prime:=c.prime
  large:=c.large
  res:=c.res
  eqn i e:=c.eqn i (g e)
  primes i e:=c.primes i (g e)
  unique i h j k:=c.unique i (g h) j (g k)
  stride i h j k:=c.stride i (g h) j (g k)
open A004432PrimeMass
lemma Chart.linear (c:Chart S D r P X Y) {T:ℝ} (hT:0<T)
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (hD:0<D) (big:20≤r)
    (b : √(D:ℝ) ≤ r) (m:(r:ℝ)-1 ≤ T) :
    (S.card:ℝ) ≤ (loss D*5*√((r:ℝ)-1)/√D)*√T+(loss D*(91/125)/√D)*T:=by
  apply le_trans (c.total hT ub hD)
  have pos:0<√(D:ℝ):=by positivity
  set a:=(r:ℝ)-1
  have j:20≤(r:ℝ):=by exact_mod_cast big
  have g:0<a:=by unfold a;linarith
  have z:(r:ℝ) ≤ 16/15*a:=by unfold a;linarith
  have e : √(r*T) ≤ 16/15*(√a*√T):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt g.le,Real.sq_sqrt hT.le]
    nlinarith only [mul_le_mul_of_nonneg_right z hT.le,mul_nonneg g.le hT.le]
  have l : √(D:ℝ) ≤ 16/15*(√a*√T):=by
    apply (b.trans z).trans
    have r:=Real.sqrt_le_sqrt m
    nlinarith only [mul_le_mul_of_nonneg_left r (sqrt_nonneg a),Real.sq_sqrt g.le,sq (√a)]
  have d:=loss_ge D
  have p:0≤loss D:=by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right d pos.le,mul_le_mul_of_nonneg_left e p,
    mul_le_mul_of_nonneg_left l p,mul_nonneg p hT.le,pos]
noncomputable def rate (R D:ℕ):=loss D*(91/250*log (R:ℝ)^2+90)/√D
lemma w_arithmetic (a:ℝ) (R D:ℕ) (hs:0<D) (ha:0<a) :
    loss D*5*√a/√D*(2*(log a+1)/√a)+(loss D*(91/125)/√D)*(log a+(log (R:ℝ)^2-log a^2)/2) ≤
      rate R D:=by
  unfold rate
  have p:0 < loss D:=by linarith [loss_ge D]
  have g:=Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [sq_nonneg (91*log a-1341)]
lemma Chart.weigh (c:Chart S D r P X Y) {R:ℕ}
    (lo:∀ i∈S,r≤P i) (ub:∀ i∈S,P i≤R)
    (hD:0<D) (big:20≤r) (b : √(D:ℝ) ≤ r) (le:r≤R) :
    ∑ i∈S,weight (P i) ≤ rate R D:=by
  have l:0<loss D:=by linarith [loss_ge D]
  let a:=(r:ℝ)-1
  have e:exp 1 ≤ a:=by unfold a;linarith [Real.exp_one_lt_three,show (20:ℝ)≤r by exact_mod_cast big]
  have g:a≤(R:ℝ):=by unfold a;linarith [show (r:ℝ)≤R by exact_mod_cast le]
  have h:0<a:=(exp_pos _).trans_le e
  let B:=fun k => ((S.filter (fun i => P i=k)).card:ℝ)
  have count (t:ℝ) (ht:t∈Set.Icc a (R:ℝ)) :
      ∑ k ∈ Icc 0 ⌊t⌋₊,B k ≤ (loss D*5*√a/√D)*√t+(loss D*(91/125)/√D)*t:=by
    unfold B
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    apply (c.subset (filter_subset _ _)).linear (h.trans_le ht.1) _ hD big b ht.1
    intro i hi
    have hi':=(mem_Icc.mp (mem_filter.mp hi).2).2
    exact (Nat.cast_le.mpr hi').trans (Nat.floor_le (h.le.trans ht.1))
  have W:=A004432Spacing.root_weight B (fun k => Nat.cast_nonneg _) (by positivity:0 ≤ loss D*5*√a/√D) e g count
  rw [Nat.floor_natCast] at W
  have loc:∀ i ∈ S,P i∈Ioc ⌊a⌋₊ R:=by
    intro i hi
    refine mem_Ioc.mpr ⟨?_,ub _ hi⟩
    have m:(↑⌊a⌋₊:ℝ) < r:=(Nat.floor_le h.le).trans_lt (by unfold a;linarith)
    exact lt_of_lt_of_le (by exact_mod_cast m : ⌊a⌋₊ < r) (lo _ hi)
  rw [← sum_fiberwise_of_maps_to loc]
  apply le_trans _ (W.trans (w_arithmetic a _ _ hD h))
  apply sum_le_sum
  intro k _
  have u : ∑ i ∈ S.filter (fun i => P i=k),A004432PrimeMass.weight (P i) =
      ∑ _i ∈ S.filter (fun i => P i=k),A004432PrimeMass.weight k :=
    sum_congr rfl (fun _ l => by rw [(mem_filter.mp l).2])
  rw [u,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl
lemma rate_pos (R D:ℕ):0≤rate R D:=by
  have p:0 < loss D:=by linarith [loss_ge D]
  unfold rate; positivity
lemma weigh_target {v w:Vec} (hv:N v=D) (hd:400≤D)
    (hs:Lane.Clean v) (hm:D%3≠1) {R:ℕ}
    {A:ι → Q} (inj:Set.InjOn A S)
    (pv:∀ i∈S,Reg (P i)∧mag (A i)=P i∧spin (A i) v w)
    (lo:∀ i∈S,√(D:ℝ) ≤ P i) (ub:∀ i∈S,P i≤R) :
    ∑ i∈S,weight (P i) ≤ rate R D:=by
  have hl (i) (hi:i∈S):20≤P i:=by
    have b:(20:ℝ) ≤ √(D:ℝ):=by
      apply Real.le_sqrt_of_sq_le;norm_num;exact_mod_cast hd
    exact_mod_cast b.trans (lo _ hi)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact rate_pos _ _
  obtain ⟨b,hb,m⟩:=S.exists_min_image P h
  have hD:0<D:=by omega
  obtain ⟨X,Y,C⟩:=coordinates hv hD hs hm inj (P:=P)
    (fun i hi => ⟨(pv i hi).1,lt_of_lt_of_le (by decide:3<20) (hl _ hi),(pv _ hi).2⟩) hb
  exact C.weigh m ub hD (hl _ hb) (lo _ hb) (ub _ hb)
def Pool (v:Vec) (D r k:ℕ):=∃ S:Finset Q,S.card=k ∧
  ∀ a∈S,mag a=r∧∃ w,N w=D∧spin a v w
lemma pool {I:Type} [Fintype I] {v:Vec} {k:ℕ} (hk:(univ:Finset I).card=k)
    (x:∃ (W:I → Vec) (A:I → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=r∧spin (A i) v (W i)):Pool v D r k:=by
  classical
  obtain ⟨W,A,e,h⟩:=x
  refine ⟨univ.image A,(card_image_of_injective _ e).trans hk,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩:=mem_image.mp ha
  exact ⟨(h i).2.1,W i,(h i).1,(h i).2.2⟩
def Maximal (v:Vec) (D B:ℕ) :=
  ∀ S:Finset Vec,(∀ w∈S,N w=D∧congruent v w) → S.card≤B
lemma aggregate {v:Vec} (hv:N v=D) (hd:400≤D) (hs:Lane.Clean v)
    (hm:D%3≠1) {B R:ℕ} (cap:Maximal v D B)
    {k:ι → ℕ} (inj:Set.InjOn P S)
    (ok:∀ i∈S,Reg (P i) ∧ √(D:ℝ) ≤ P i∧P i ≤ R∧Pool v D (P i) (k i)) :
    ∑ i∈S,k i*weight (P i) ≤ B*rate R D:=by
  classical
  have haveT (i:ι):∃ T:Finset Q,i ∈ S → T.card=k i ∧
      ∀ a∈T,mag a=P i∧∃ w,N w=D∧spin a v w:=by
    by_cases h:i∈S
    · obtain ⟨T,g⟩:=(ok i h).2.2.2
      exact ⟨T,fun _ => g⟩
    exact ⟨∅,fun e => (h e).elim⟩
  choose T hT using haveT
  let G:=S.biUnion T
  let p (a:Q):=(mag a).toNat
  have each (a:Q) (ha:a ∈ G) :
      (Reg (p a) ∧ √(D:ℝ) ≤ p a∧p a≤R)∧mag a=p a∧∃ w,N w=D∧spin a v w:=by
    obtain ⟨i,h,l⟩:=mem_biUnion.mp ha
    have j:=(hT i h).2 a l
    rw [show p a=P i by unfold p;rw [j.1,Int.toNat_natCast]]
    have g:=ok i h
    exact ⟨⟨g.1,g.2.1,g.2.2.1⟩,j⟩
  have haveW (a:Q):∃ w,a∈G → N w=D∧spin a v w:=by
    by_cases h:a∈G
    · obtain ⟨w,l⟩:=(each a h).2.2
      exact ⟨w,fun _ => l⟩
    exact ⟨v,fun e => (h e).elim⟩
  choose w hw using haveW
  have c:(G.image w).card ≤ B:=by
    apply cap
    intro b hb
    obtain ⟨a,h,rfl⟩:=mem_image.mp hb
    exact ⟨(hw _ h).1,odd_spin (hw _ h).2 (by rw [(each a h).2.1];exact (each a h).1.1.2.1)⟩
  have b (x) (_hx:x∈G.image w) :
      ∑ a ∈ G.filter (fun a => w a=x),weight (p a) ≤ rate R D:=by
    apply weigh_target (w:=x) hv hd hs hm (A:=id) (fun _ _ _ _ e => e)
    · intro a ha
      obtain ⟨h,g⟩:=mem_filter.mp ha
      exact ⟨(each a h).1.1,(each a h).2.1,g ▸ (hw a h).2⟩
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.1
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.2
  have u:=Finset.sum_le_sum b
  rw [sum_fiberwise_of_maps_to (fun a (h:a∈G) => mem_image_of_mem w h)
    (fun a => weight (p a)),sum_const,nsmul_eq_mul] at u
  apply le_trans _ (u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (rate_pos _ _)))
  have dis:(S:Set ι).PairwiseDisjoint T:=by
    intro i hi j hj ne
    rw [Function.onFun,disjoint_left]
    intro a e f
    exact ne (inj hi hj (by exact_mod_cast ((hT i hi).2 a e).1.symm.trans ((hT j hj).2 a f).1))
  unfold G
  rw [sum_biUnion dis]
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  rw [← (hT i hi).1,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun a h => by unfold p;rw [((hT i hi).2 a h).1,Int.toNat_natCast]
lemma reg {p:ℕ} (s:Split D p):Reg p :=
  ⟨(Eleven.iPrime s.1).squarefree,odd_large s.1 (by have:=s.2.1;omega)⟩
lemma packed (L:Lift) {v:Vec} (hv:N v=D) (hd:400≤D) (hs:Lane.Clean v)
    (hm:D%3≠1) {B R:ℕ} (cap:Maximal v D B)
    (H A:Finset ℕ)
    (h:∀ p∈H,Split D p ∧ √(D:ℝ) ≤ p∧p≤R)
    (g:∀ q∈A,Split D q∧∀ p∈H,q<p∧p*q≤R) :
    16*(∑ p∈H,weight p)+32*(∑ p∈H,∑ q∈A,weight (p*q)) ≤ B*rate R D:=by
  let S:=H.disjSum (H ×ˢ A)
  let f:ℕ ⊕ ℕ × ℕ → ℕ:=Sum.elim id (fun a => a.1*a.2)
  let k:ℕ ⊕ ℕ × ℕ → ℕ:=Sum.elim (fun _ => 16) (fun _ => 32)
  have ne {p r s:ℕ} (a:p∈H) (b:r∈H) (c:s∈A) (e:p=r*s):False:=by
    have u:=(h p a).1.1
    have t:=(Nat.prime_dvd_prime_iff_eq (h r b).1.1 u).mp (show r∣p by rw [e]; exact dvd_mul_right _ _)
    have l:r<r*s:=lt_mul_of_one_lt_right (h r b).1.1.pos (g s c).1.1.one_lt
    omega
  have ij:Set.InjOn f S:=by
    rintro (p|⟨p,q⟩) hp (r|⟨r,s⟩) hr e <;>
      simp only [S,mem_coe,inl_mem_disjSum,inr_mem_disjSum,mem_product] at hp hr
    · exact congrArg Sum.inl (show p=r from e)
    · exact (ne hp hr.1 hr.2 e).elim
    · exact (ne hr hp.1 hp.2 e.symm).elim
    · change p*q=r*s at e
      have pr:=(h p hp.1).1.1
      have l:s<p:=((g s hr.2).2 p hp.1).1
      have x:=(pr.dvd_mul.mp (show p∣r*s by rw [←e];exact dvd_mul_right _ _)).resolve_right
        (Nat.not_dvd_of_pos_of_lt (g s hr.2).1.1.pos l)
      have y:=(Nat.prime_dvd_prime_iff_eq pr (h r hr.1).1.1).mp x
      subst r
      rw [mul_left_cancel₀ pr.ne_zero e]
  have ok:∀ i∈S,Reg (f i) ∧ √(D:ℝ) ≤ f i∧f i≤R∧Pool v D (f i) (k i):=by
    rintro (p|⟨p,q⟩) hi
    · obtain ⟨a,b,d⟩:=h _ (inl_mem_disjSum.mp hi)
      exact ⟨reg a,b,d,pool (k:=16) (I:=Label) (by decide) (supply L hv a)⟩
    obtain ⟨hp,hq⟩:=mem_product.mp (inr_mem_disjSum.mp hi)
    obtain ⟨a,b,_⟩:=h p hp
    obtain ⟨e,u⟩:=g q hq
    obtain ⟨l,t⟩:=u p hp
    have y:=l.ne'
    have w:Reg (p*q):=by
      unfold Reg; rw [Nat.cast_mul]
      refine ⟨prod_sf a.1 e.1 y,?_,?_⟩
      · rw [Int.mul_emod,(reg a).2.1,(reg e).2.1];decide
      · rw [(show Prime (3:ℤ) by decide).dvd_mul]
        exact not_or.mpr ⟨(reg a).2.2,(reg e).2.2⟩
    exact ⟨w,b.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right p e.1.pos)),t,
      pool (k:=32) (I:=Bool × Label) (by decide) (supply2 L hv a e y)⟩
  have j:=aggregate hv hd hs hm cap ij ok
  unfold S at j
  rw [sum_disjSum,sum_product] at j
  simpa only [Finset.mul_sum,k,f,Sum.elim_inl,Sum.elim_inr,id_eq,Nat.cast_ofNat] using j
lemma two_log {m n:ℕ} {t:ℝ} (a:0< m) (b:0<n)
    (x:log m≤3*t) (y:2*log n≤t) :
    7/3*weight m*weight n ≤ t*weight (m*n):=by
  unfold weight
  have i:0<(m:ℝ):=by positivity
  have j:0<(n:ℝ):=by positivity
  rw [Nat.cast_mul,log_mul i.ne' j.ne']
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right x (log_natCast_nonneg n),
    mul_le_mul_of_nonneg_right y (log_natCast_nonneg m)]
lemma upper_log {B R D:ℕ} {t M y:ℝ} (h:M ≤ B*rate R D) (ht:29≤t)
    (hd:0<D) (m:log R ≤ y*t)
    (hB:B*loss D*t≤19/5*√D) :
    M*t ≤ 19/5*(91/250*(y*t)^2+90):=by
  have s:0<√(D:ℝ):=by positivity
  have a:0<t:=by linarith
  have b:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg R) m 2)
    (show (0:ℝ)≤91/250 by norm_num)
  apply (mul_le_mul_of_nonneg_right h a.le).trans
  unfold rate
  have f:=mul_le_mul_of_nonneg_right hB
    (show 0≤91/250*log (R:ℝ)^2+90 by positivity)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ s]
  nlinarith only [f,mul_le_mul_of_nonneg_right b s.le]
lemma mix {s x z t:ℝ} (h:29≤t) (m:177/200*t ≤ s+x) (u:x≤t/2)
    (i:7/3*s*x≤t*z) (a:16*s*t≤19/5*(91/250*(3*t)^2+90))
    (b:(16*s+32*z)*t≤19/5*(91/250*(7/2*t)^2+90)):False:=by
  have e:29^2≤t^2:=by nlinarith
  by_cases l:40*x≤3*t
  · nlinarith only [e,a,mul_le_mul_of_nonneg_right (show 81/100*t≤ s by linarith) (by linarith:0≤t)]
  nlinarith only [b,i,e,mul_le_mul_of_nonneg_right m (show 0≤16*t+224/3*x by linarith),
    mul_nonneg (show 0≤40*x-3*t by linarith) (show 0≤t-2*x by linarith)]
open Classical
lemma half_log {L D:ℕ} (hl:16≤L) (hd:(L:ℝ)≤√D) :
    ∑ p∈bank D L,weight p ≤ log (4*D:ℕ)/2:=by
  have h:Disjoint (bank D L) (Nat.primesLE 16):=by
    rw [disjoint_left]
    intro p hp h
    exact (not_le_of_gt (mem_filter.mp hp).2.2.1) ((Nat.mem_primesLE.mp h).1.trans (by decide))
  have g:bank D L ∪ Nat.primesLE 16 ⊆ Nat.primesLE L:=by
    intro p hp
    rcases mem_union.mp hp with b|b
    · exact (mem_filter.mp b).1
    obtain ⟨u,e⟩:=Nat.mem_primesLE.mp b
    exact Nat.mem_primesLE.mpr ⟨u.trans hl,e⟩
  have f:=sum_le_sum_of_subset_of_nonneg (f:=weight) g (fun p _ _ => W p)
  rw [sum_union h] at f
  have b:tp L < log L+3/2:=(A004432Det.Primes.lemmaTwoA L (by omega)).2
  have d:(L:ℝ)^2≤((4*D:ℕ):ℝ):=by
    have j:=pow_le_pow_left₀ (Nat.cast_nonneg L) hd 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have z:=log_le_log (by positivity) d
  rw [log_pow] at z
  push_cast only [Nat.cast_ofNat] at z
  change _+tp 16 ≤ tp L at f
  linarith [small.1]
lemma lower_aux {v:Vec} (hv:N v=D) (hs:Lane.Clean v) (hm:D%3≠1)
    (hd:10^8≤D) (ht:29≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B)
    (R L:ℕ) (u:L≤R) (hl:16≤L) (l:(L:ℝ)≤√(D:ℝ)) (l' : √(D:ℝ)< L+1)
    (y:log R=3*log (4*D:ℕ)) (z:2*log L≤log (4*D:ℕ))
    (hmass:177/200*log (4*D:ℕ) ≤ ∑ p∈bank D R,weight p) :
    19/5*√D < B*loss D*log (4*D:ℕ):=by
  by_contra! c
  let t:=log (4*D:ℕ)
  let A:=bank D L
  let H:=bank D R \ A
  have ds:0<D:=by omega
  have sub:A⊆bank D R:=by
    intro p hp
    obtain ⟨a,g⟩:=mem_filter.mp hp
    obtain ⟨b,f⟩:=Nat.mem_primesLE.mp a
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b.trans u,f⟩,g⟩
  have a (q) (hq:q∈A):Split D q∧q≤L:=by
    obtain ⟨b,f⟩:=mem_filter.mp hq
    exact ⟨f,(Nat.mem_primesLE.mp b).1⟩
  have h (p) (hp:p∈H):Split D p∧L<p∧p≤R:=by
    obtain ⟨b,j⟩:=mem_sdiff.mp hp
    obtain ⟨m,o⟩:=mem_filter.mp b
    exact ⟨o,lt_of_not_ge (fun e => j (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨e,o.1⟩,o⟩)),
      (Nat.mem_primesLE.mp m).1⟩
  have g (p) (hp:p∈H):Split D p ∧ √(D:ℝ) ≤ p∧p≤R :=
    ⟨(h p hp).1,l'.le.trans (by exact_mod_cast (h p hp).2.1),(h p hp).2.2⟩
  have Lft:Lift:=A004432Congruence.exists_norm_lift
  have f:=packed Lft hv (by omega) hs hm cap H ∅ g (by simp)
  simp only [sum_empty,sum_const_zero,mul_zero,add_zero] at f
  have b:=packed Lft hv (by omega) hs hm cap H A (R:=R*L)
    (fun p hp => ⟨(g p hp).1,(g p hp).2.1,(g p hp).2.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩)
    (fun q hq => ⟨(a q hq).1,fun p hp => ⟨lt_of_le_of_lt (a q hq).2 (h p hp).2.1,
      Nat.mul_le_mul (h p hp).2.2 (a q hq).2⟩⟩)
  have w:log (↑(R*L):ℝ)≤7/2*t:=by
    have r1:0 < (R:ℝ):=Nat.cast_pos.mpr (by omega)
    have l1:0 < (L:ℝ):=Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul,log_mul r1.ne' l1.ne',y]
    unfold t
    linarith only [z]
  have he:=hmass
  rw [← sum_sdiff sub] at he
  refine mix ht he (half_log hl l) ?_ (upper_log f ht ds (le_of_eq y) c)
    (upper_log b ht ds w c)
  conv => lhs; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have i:=(h p hp).1.1.pos
  have j:=(a q hq).1.1.pos
  exact two_log i j ((log_le_log (by positivity) (Nat.cast_le.mpr (h p hp).2.2)).trans y.le)
    (by linarith only [z,log_le_log (by positivity:0<(q:ℝ)) (Nat.cast_le.mpr (a q hq).2)])
theorem lower {v:Vec} (hv:N v=D) (hs:Lane.Clean v) (hm:D%3≠1)
    (hd:10^8≤D) (ht:29≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B) :
    19/5*√D < B*loss D*log (4*D:ℕ):=by
  let L := ⌊√(D:ℝ)⌋₊
  let R:=(4*D)^3
  let t:=log (4*D:ℕ)
  have hl:16≤L:=Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast (by omega:256≤D)))
  have l:(L:ℝ)≤√(D:ℝ):=Nat.floor_le (by positivity)
  have l2:(L:ℝ)^2≤((4*D:ℕ):ℝ):=by
    have j:=pow_le_pow_left₀ (Nat.cast_nonneg L) l 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have u:L ≤ R:=by
    have l3:L^2 ≤ 4*D:=Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_pow];exact l2)
    have j:L ≤ L^2:=Nat.le_pow (by decide)
    have e:4*D ≤ (4*D)^3:=Nat.le_pow (by decide)
    exact j.trans (l3.trans e)
  have y:log R=3*t:=by
    unfold R
    rw [Nat.cast_pow,log_pow];norm_num [t]
  have z:2*log L≤t:=by
    have e:=log_le_log (by positivity) l2
    rw [log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    exact e
  exact lower_aux hv hs hm hd ht cap R L u hl l (Nat.lt_floor_add_one _) y z (mass hd ht)
end Rows
end PowerEight.Fan.Ham
end

/-! # The triangular, square and pentagonal form

Take D = 12n+2. Orient a three-square representation as (x,y,z)
with y even and x-y and y-z both -1 (mod 6). Either difference
at least -1 gives the desired nonnegative pentagonal index.

The reflection changing the sign of the unique coordinate divisible
by 3 and the reflection perpendicular to (1,1,1) preserve orientation.
On a hypothetical exception these moves preserve strict increasing
order. This constrains the sequence of their indices.
-/

namespace PolygonalWalk
open PowerEight PowerEight.Fan

def Good (D : ℤ) : Prop :=
  ∃ i j k : ℤ, 0 ≤ k ∧ 2*D = (6*k-1)^2 + 3*(2*i+1)^2 + 24*j^2

def Phase (v : Vec) : Prop :=
  v.y%2=0 ∧ (v.x-v.y)%6=5 ∧ (v.y-v.z)%6=5

def Frame (D : ℤ) (v : Vec) : Prop := N v = D ∧ Phase v

variable {v w : Vec} {D : ℤ}

lemma Phase.three (h : Phase v) : (v.x+v.y+v.z)%3=0 := by
  unfold Phase at h
  omega

lemma Frame.sorted (h : Frame D v) (no : ¬Good D) :
    v.x + 6 < v.y ∧ v.y + 6 < v.z := by
  obtain ⟨e,h⟩ := h
  unfold Phase at h
  simp only [N,dot] at e
  let j := (v.x+v.y+v.z)/6
  have a : 6*j=v.x+v.y+v.z := by unfold j; omega
  constructor
  · by_contra! bad
    let k := (v.x-v.y+1)/6
    let i := (v.x+v.y-2*v.z-3)/6
    have b : 6*k-1 = v.x-v.y := by unfold k; omega
    have c : 3*(2*i+1) = v.x+v.y-2*v.z := by unfold i; omega
    apply no
    refine ⟨i,j,k,by unfold k; omega,?_⟩
    rw [← e, b]
    have f : (6*j)^2=(v.x+v.y+v.z)^2 := by rw [a]
    have g : (3*(2*i+1))^2=(v.x+v.y-2*v.z)^2 := by rw [c]
    linarith only [f,g]
  · by_contra! bad
    let k := (v.y-v.z+1)/6
    let i := (2*v.x-v.y-v.z-3)/6
    have b : 6*k-1 = v.y-v.z := by unfold k; omega
    have c : 3*(2*i+1) = 2*v.x-v.y-v.z := by unfold i; omega
    apply no
    refine ⟨i,j,k,by unfold k; omega,?_⟩
    rw [← e, b]
    have f : (6*j)^2=(v.x+v.y+v.z)^2 := by rw [a]
    have g : (3*(2*i+1))^2=(2*v.x-v.y-v.z)^2 := by rw [c]
    linarith only [f,g]

/-- The four changes of signs of determinant +1. -/
def signs (j : ℕ) (v : Vec) : Vec :=
  if j=0 then v else if j=1 then ⟨-v.x,-v.y,v.z⟩
  else if j=2 then ⟨-v.x,v.y,-v.z⟩ else ⟨v.x,-v.y,-v.z⟩

lemma signs_inv (j : ℕ) (v : Vec) : signs j (signs j v) = v := by
  unfold signs
  split_ifs <;> simp

lemma norm_signs (j : ℕ) (v : Vec) : N (signs j v) = N v := by
  unfold signs
  split_ifs <;> simp [N,dot]

lemma clean_signs (j : ℕ) (c : Lane.Clean v) : Lane.Clean (signs j v) := by
  intro p hp h
  apply c p hp
  unfold signs at h
  split_ifs at h <;> simpa [Fan.Dvd] using h

lemma oddEnds (e : N v = D) (d : D%12=2) (b : v.y%2=0) :
    v.x%2=1 ∧ v.z%2=1 := by
  have p := sq_four v.x
  have q := sq_four v.y
  have r := sq_four v.z
  simp only [N,dot,← sq] at e
  omega

instance phaseDec (v : Vec) : Decidable (Phase v) := by
  unfold Phase; infer_instance

def residues (a b c : Fin 3) : Vec := ⟨2*a.val+1,2*b.val,2*c.val+1⟩

lemma tab : ∀ a b c : Fin 3, N (residues a b c)%3=2 →
    ∃ i : Fin 4, Phase (signs i.val (residues a b c)) := by
  decide +kernel

lemma phase_transfer (h : Phase v) (x : w.x%6=v.x%6)
    (y : w.y%6=v.y%6) (z : w.z%6=v.z%6) : Phase w := by
  unfold Phase at *
  have ax : (w.x-w.y)%6=(v.x-v.y)%6 := Int.ModEq.sub x y
  have ay : (w.y-w.z)%6=(v.y-v.z)%6 := Int.ModEq.sub y z
  omega

lemma orient (e : N v = D) (d : D%12=2) (b : v.y%2=0) :
    ∃ i : ℕ, i<4 ∧ Frame D (signs i v) := by
  obtain ⟨l,r⟩ := oddEnds e d b
  let x : Fin 3 := ⟨(v.x%6/2).toNat,by omega⟩
  let y : Fin 3 := ⟨(v.y%6/2).toNat,by omega⟩
  let z : Fin 3 := ⟨(v.z%6/2).toNat,by omega⟩
  let w := residues x y z
  have hx : v.x%6=w.x := by simp only [w,residues,x]; omega
  have hy : v.y%6=w.y := by simp only [w,residues,y]; omega
  have hz : v.z%6=w.z := by simp only [w,residues,z]; omega
  have h1 : Int.ModEq 3 v.x w.x := by change v.x%3=w.x%3; omega
  have h2 : Int.ModEq 3 v.y w.y := by change v.y%3=w.y%3; omega
  have h3 : Int.ModEq 3 v.z w.z := by change v.z%3=w.z%3; omega
  have m : N v%3=N w%3 := ((h1.mul h1).add (h2.mul h2)).add (h3.mul h3)
  obtain ⟨i,s⟩ := tab x y z (by change N w%3=2; omega)
  refine ⟨i.val,i.isLt,(norm_signs _ _).trans e,?_⟩
  change Phase (signs i.val w) at s
  have jx : Int.ModEq 6 v.x w.x := by change v.x%6=w.x%6; omega
  have jy : Int.ModEq 6 v.y w.y := by change v.y%6=w.y%6; omega
  have jz : Int.ModEq 6 v.z w.z := by change v.z%6=w.z%6; omega
  apply phase_transfer s <;> unfold signs <;> split_ifs <;>
    first | exact jx | exact jy | exact jz | exact jx.neg | exact jy.neg | exact jz.neg

lemma start {m : ℕ} (d : m%12=2) :
    ∃ v, Frame m v ∧ Lane.Clean v := by
  obtain ⟨v,c,e⟩ := Lane.primitive OMAmo302465R1H1Legendre.legendre_three_squares
                    (n:=m) (by omega)
  have a : v.y%2=0 ∨ v.x%2=0 ∨ v.z%2=0 := by
    have l := sq_four v.x
    have j := sq_four v.y
    have r := sq_four v.z
    simp only [N,dot,← sq] at e
    omega
  obtain ⟨w,h,k,b⟩ : ∃ w, N w = m ∧ Lane.Clean w ∧ w.y%2=0 := by
    rcases a with a|a|a
    · exact ⟨v,e,c,a⟩
    · refine ⟨⟨v.y,v.x,v.z⟩,?_,?_,a⟩
      · simp only [N,dot] at *
        linarith
      · intro p hp u
        exact c p hp ⟨u.2.1,u.1,u.2.2⟩
    · refine ⟨⟨v.x,v.z,v.y⟩,?_,?_,a⟩
      · simp only [N,dot] at *
        linarith
      · intro p hp u
        exact c p hp ⟨u.1,u.2.2,u.2.1⟩
  obtain ⟨i,_,g⟩ := orient h (by omega) b
  exact ⟨_,g,clean_signs i k⟩

def idx (v : Vec) : ℕ := if v.x%3=0 then 0 else if v.y%3=0 then 1 else 2

def flipAt (i : ℕ) (v : Vec) : Vec :=
  if i=0 then ⟨-v.x,v.y,v.z⟩ else if i=1 then ⟨v.x,-v.y,v.z⟩ else ⟨v.x,v.y,-v.z⟩

lemma idx_lt (v : Vec) : idx v < 3 := by
  unfold idx; split_ifs <;> decide

lemma flip_phase (h : Phase v) : Phase (flipAt (idx v) v) := by
  have gz : v.x%3=0 ∨ v.y%3=0 ∨ v.z%3=0 := by
    unfold Phase at h
    rcases (by omega : v.y%3=0 ∨ v.y%3=1 ∨ v.y%3=2) with j|j|j <;> omega
  unfold idx
  split_ifs <;> apply phase_transfer h <;> norm_num [flipAt] <;> omega

lemma flip_norm (v : Vec) (i : ℕ) : N (flipAt i v) = N v := by
  unfold flipAt
  split_ifs <;> simp [N,dot]

lemma flip_clean (c : Lane.Clean v) (i : ℕ) : Lane.Clean (flipAt i v) := by
  intro p hp h
  apply c p hp
  unfold flipAt at h
  split_ifs at h <;> simpa [Fan.Dvd] using h

def refl3 (v : Vec) : Vec :=
  let c := 2*((v.x+v.y+v.z)/3)
  ⟨v.x-c,v.y-c,v.z-c⟩

lemma refl_phase (h : Phase v) : Phase (refl3 v) := by
  simp only [Phase,refl3] at *
  omega

lemma refl_norm (h : Phase v) : N (refl3 v) = N v := by
  let t := (v.x+v.y+v.z)/3
  have a : 3*t = v.x + v.y + v.z := by
    have := h.three
    unfold t; omega
  change N ⟨v.x-2*t,v.y-2*t,v.z-2*t⟩ = _
  simp only [N,dot]
  linear_combination 4*t*a

lemma refl_clean (h : Phase v) (c : Lane.Clean v) : Lane.Clean (refl3 v) := by
  rintro p hp ⟨l,m,r⟩
  let w := refl3 v
  by_cases g : (p:ℤ) ∣ 3
  · have t : p=3 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hp.two_le).mp (by exact_mod_cast g)
    subst p
    have eq := refl_phase h
    unfold Phase at eq
    norm_num only [Nat.cast_ofNat] at l m
    omega
  apply c p hp
  have s := dvd_add (dvd_add l m) r
  have s' : (p:ℤ) ∣ 2*(w.x+w.y+w.z) := dvd_mul_of_dvd_right s _
  have pr := Eleven.iPrime hp
  have t := h.three
  have get (u q : ℤ) (uq : 3*u = 3*q - 2*(w.x+w.y+w.z)) (pq : (p:ℤ) ∣ q) :
      (p:ℤ) ∣ u := by
    apply (pr.dvd_mul.mp (show (p:ℤ) ∣ 3*u from
      uq.symm ▸ dvd_sub (dvd_mul_of_dvd_right pq 3) s')).resolve_left g
  refine ⟨get v.x w.x ?_ l,get v.y w.y ?_ m,get v.z w.z ?_ r⟩ <;>
    simp only [w,refl3] <;> omega

def move (v : Vec) := refl3 (flipAt (idx v) v)

lemma Frame.move_frame (e : Frame D v) : Frame D (move v) :=
  ⟨(refl_norm (flip_phase e.2)).trans ((flip_norm _ _).trans e.1),
    refl_phase (flip_phase e.2)⟩

lemma move_clean (e : Frame D v) (c : Lane.Clean v) : Lane.Clean (move v) :=
  refl_clean (flip_phase e.2) (flip_clean c _)

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan

variable {v w : Vec} {D : ℤ}

def state (v : Vec) : ℕ → Vec
  | 0 => v
  | k+1 => move (state v k)

def code (v : Vec) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * code v k + idx (state v k)

lemma Frame.iter (h : Frame D v) (k : ℕ) : Frame D (state v k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.move_frame

lemma Frame.clean_iter (h : Frame D v) (c : Lane.Clean v) (k : ℕ) :
    Lane.Clean (state v k) := by
  induction k with
  | zero => exact c
  | succ k ih => exact move_clean (h.iter k) ih

lemma state_add (v : Vec) (a b : ℕ) :
    state v (a+b) = state (state v a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,state,ih,state]

lemma code_add (v : Vec) (a b : ℕ) :
    code v (a+b) = code v a * 4^b + code (state v a) b := by
  induction b with
  | zero => simp [code]
  | succ b ih =>
    rw [Nat.add_succ,code,ih,state_add,code,pow_succ]
    ring

lemma code_lt (v : Vec) (n : ℕ) : code v n < 4^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := idx_lt (state v n)
    rw [code,pow_succ]
    omega

lemma code_div4 (v : Vec) (n : ℕ) : code v (n+1)/4=code v n := by
  have h := idx_lt (state v n)
  rw [code]
  omega

lemma code_mod4 (v : Vec) (n : ℕ) : code v (n+1)%4=idx (state v n) := by
  have h := idx_lt (state v n)
  rw [code]
  omega

lemma code_div (v : Vec) (a b : ℕ) : code v (a+b) / 4^b = code v a := by
  have e := code_lt (state v a) b
  rw [code_add,Nat.mul_comm, Nat.mul_add_div (by positivity),Nat.div_eq_of_lt e,Nat.add_zero]

lemma code_mod (v : Vec) (a b : ℕ) : code v (a+b) % 4^b = code (state v a) b := by
  have e := code_lt (state v a) b
  rw [code_add,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt e]

/-- Pull back a linear form across one step, clearing its denominator 3. -/
def pull (i : ℕ) (r : Vec) : Vec :=
  let u := 2 * (r.x+r.y+r.z)
  flipAt i ⟨3*r.x-u,3*r.y-u,3*r.z-u⟩

def back : ℕ → ℕ → Vec → Vec
  | 0, _, r => r
  | k+1, c, r => back k (c/4) (pull (c%4) r)

lemma pull_dot (h : Phase v) (r : Vec) :
    dot (pull (idx v) r) v = 3*dot r (move v) := by
  let w := flipAt (idx v) v
  have m : (w.x+w.y+w.z)%3=0 := (flip_phase h).three
  have p : 3*((w.x+w.y+w.z)/3)=w.x+w.y+w.z := by omega
  have t : dot (pull (idx v) r) v =
      3*dot r w - 2*(r.x+r.y+r.z)*(w.x+w.y+w.z) := by
    simp only [w,pull,flipAt,dot]
    split_ifs <;> simp only <;> ring
  rw [t]
  change _ = 3*dot r (refl3 w)
  simp only [dot,refl3]
  linear_combination 2*(r.x+r.y+r.z)*p

lemma back_dot (h : Frame D v) (n : ℕ) (r : Vec) :
    dot (back n (code v n) r) v = 3^n * dot r (state v n) := by
  induction n generalizing r with
  | zero => simp [back,state]
  | succ n ih =>
    rw [back,code_div4,code_mod4,ih,pull_dot (h.iter n).2,state,pow_succ,mul_assoc]

lemma pull_norm (i : ℕ) (r : Vec) : N (pull i r) = 9*N r := by
  unfold pull
  rw [flip_norm]
  simp only [N,dot]
  ring

lemma back_norm (n c : ℕ) (r : Vec) :
    N (back n c r) = 9^n*N r := by
  induction n generalizing c r with
  | zero => simp [back]
  | succ n ih => rw [back,ih,pull_norm,pow_succ,mul_assoc]

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan

variable {v w r : Vec} {D : ℤ}

def axis (n c : ℕ) := back n c ⟨1,0,0⟩

lemma axis_div (h : Frame D v) (n : ℕ) :
    (3:ℤ)^n ∣ dot (axis n (code v n)) v :=
  ⟨_,back_dot h _ _⟩

lemma axis_norm (n c : ℕ) : N (axis n c) = (3^n:ℤ)^2 := by
  unfold axis
  rw [back_norm,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num [N,dot]

lemma back_unit (n c : ℕ) (r : Vec) (h : (r.x+r.y+r.z)%3=1) (x : ¬ 3 ∣ r.x) :
    ¬ 3 ∣ (back n c r).x := by
  induction n generalizing c r with
  | zero => exact x
  | succ n ih =>
    rw [back]
    apply ih <;> unfold pull flipAt <;> split_ifs <;> simp only <;> omega

def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

def det (a b c : Vec) : ℤ := dot (cross a b) c

lemma cross_sq (a b : Vec) :
    N (cross a b) = N a * N b - (dot a b)^2 := by
  simp only [N,dot,cross]
  ring

lemma cross_mod {m : ℤ} (a : m ∣ dot r v) (b : m ∣ dot r w) (nr : m ∣ N r) :
    m ∣ r.x^2 * N (cross v w) := by
  let u := cross v w
  have hy : Int.ModEq m (r.x*u.y) (r.y*u.x) := by
    apply Int.modEq_iff_dvd.mpr
    have eq : r.y*u.x - r.x*u.y = w.z*dot r v - v.z*dot r w := by
      simp only [u,cross,dot]; ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have hz : Int.ModEq m (r.x*u.z) (r.z*u.x) := by
    apply Int.modEq_iff_dvd.mpr
    have eq : r.z*u.x - r.x*u.z = v.y*dot r w - w.y*dot r v := by
      simp only [u,cross,dot]; ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _)
  have h1 : Int.ModEq m (r.x^2 * N u) (N r * u.x^2) := by
    have hx : Int.ModEq m ((r.x*u.x)^2) ((r.x*u.x)^2) := .refl _
    convert (hx.add (hy.pow 2)).add (hz.pow 2) using 1 <;>
      simp only [N,dot] <;> ring
  exact Int.modEq_zero_iff_dvd.mp (h1.trans (Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left nr _)))

lemma pair_residues (d : D%12=2) (h : Frame D v) (k : Frame D w) :
    2 ∣ (D - dot v w) ∧ ¬3 ∣ (D + dot v w) := by
  have a : N (sub v w) = 2*(D-dot v w) := by
    have j := h.1; have l := k.1
    simp only [sub,N,dot] at j l ⊢
    linarith only [j,l]
  have hv := h.2
  have hw := k.2
  unfold Phase at hv hw
  let t := sub v w
  have y : Int.ModEq 3 t.x t.y := by
    change (v.x-w.x)%3=(v.y-w.y)%3; omega
  have z : Int.ModEq 3 t.z t.y := by
    change (v.z-w.z)%3=(v.y-w.y)%3; omega
  have p : N t %3 = (t.y*t.y+t.y*t.y+t.y*t.y)%3 :=
    ((y.mul y).add (Int.ModEq.refl _)).add (z.mul z)
  change N t = _ at a
  constructor
  · have l := sq_four t.x; have m := sq_four t.y; have n := sq_four t.z
    have e : t.x%2=0 ∧ t.y%2=0 ∧ t.z%2=0 := by
      simp only [t,sub]; omega
    simp only [N,dot,← sq] at a
    unfold dot
    omega
  · omega

lemma norm_nonneg (a : Vec) : 0 ≤ N a := by
  simp only [N,dot,← sq]; positivity

lemma norm_zero {a : Vec} (h : N a = 0) : a.x=0 ∧ a.y=0 ∧ a.z=0 := by
  simp only [N,dot,← sq] at h
  have e := sq_nonneg a.x; have f := sq_nonneg a.y; have g := sq_nonneg a.z
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
         sq_eq_zero_iff.mp (by linarith)⟩

/-- The first row of the product cuts out a primitive isotropic
congruence. On this congruence equal-length ordered representatives
have scalar product congruent to D modulo the full denominator. -/
lemma code_injective (d : D%12=2) (h : Frame D v) (k : Frame D w)
    (n : ℕ) (hn : D < 3^n) (e : code v n = code w n) : v=w := by
  let r := axis n (code v n)
  have pr : Prime (3:ℤ) := Eleven.iPrime (by decide : Nat.Prime 3)
  have hx : ¬3 ∣ r.x := back_unit n _ ⟨1,0,0⟩ (by decide) (by decide)
  have ca := axis_div h n
  have cb := axis_div k n
  rw [← e] at cb
  have nr : (3:ℤ)^n ∣ N r := by
    unfold r
    rw [axis_norm]
    exact dvd_pow_self _ (by decide)
  have f := cross_mod ca cb nr
  have g := ((pr.coprime_iff_not_dvd.mpr hx).pow_right.pow_left).dvd_of_dvd_mul_left f
  rw [cross_sq,h.1,k.1,← sq,sq_sub_sq] at g
  obtain ⟨t,u⟩ := pair_residues d h k
  have q := (pr.coprime_iff_not_dvd.mpr u).pow_left.dvd_of_dvd_mul_left g
  have b : ¬ 3 ∣ (2:ℤ) := by decide
  have c := ((pr.coprime_iff_not_dvd.mpr b).pow_left).symm.mul_dvd t q
  have m : N (sub v w) = 2*(D-dot v w) := by
    have x := h.1; have y := k.1
    simp only [sub,N,dot] at x y ⊢
    linarith only [x,y]
  have p : 0 ≤ D-dot v w := by linarith only [norm_nonneg (sub v w),m]
  have a : D-dot v w < 2*3^n := by
    have x := h.1; have y := k.1; have z := norm_nonneg (add v w)
    simp only [add,N,dot] at x y z ⊢
    linarith only [x,y,z,hn]
  have b : D-dot v w = 0 := by
    by_contra! u
    exact (not_le.mpr a) (Int.le_of_dvd (by omega) c)
  rw [b,mul_zero] at m
  have u := norm_zero m
  cases v; cases w
  simpa [sub,sub_eq_zero] using u

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan

variable {v w : Vec} {D : ℤ}

lemma code_prefix (v : Vec) {l n : ℕ} (h : l ≤ n) :
    code v n / 4^(n-l) = code v l := by
  simpa only [Nat.add_sub_of_le h] using code_div v l (n-l)

lemma code_suffix (v : Vec) {l n : ℕ} (h : l ≤ n) :
    code v n % 4^l = code (state v (n-l)) l := by
  simpa only [Nat.sub_add_cancel h] using code_mod v (n-l) l

/-- A row of the homogeneous strict inequalities cut out by a word.
The consecutive gaps are positive under the hypothesis of failure. -/
def gap (n c i : ℕ) : Vec :=
  let t := min n (i/2)
  back t (c/4^(n-t)) (if i%2=0 then ⟨-1,1,0⟩ else ⟨0,-1,1⟩)

lemma gap_pos (h : Frame D v) (no : ¬ Good D) (n i : ℕ) :
    0 < dot (gap n (code v n) i) v := by
  unfold gap
  simp only [code_prefix v (min_le_left _ _),back_dot h]
  apply mul_pos (by positivity)
  have a := (h.iter (min n (i/2))).sorted no
  split_ifs <;> simp [dot] <;> omega

def excludes (a b c d : Vec) : Bool :=
  decide (0 < det a b c ∧ det b c d ≤ 0 ∧ det c a d ≤ 0 ∧ det a b d ≤ 0)

lemma excludes_false {a b c d : Vec} (f : 0 < dot a v) (g : 0 < dot b v)
    (i : 0 < dot c v) (j : 0 < dot d v) : excludes a b c d ≠ true := by
  unfold excludes
  rw [Ne,decide_eq_true_iff]
  rintro ⟨k,l,m,n⟩
  have e : det a b c * dot d v =
      det b c d * dot a v + det c a d * dot b v + det a b d * dot c v := by
    simp only [det,dot,cross]
    ring
  linarith only [e,mul_pos k j,mul_nonpos_of_nonpos_of_nonneg l f.le,
    mul_nonpos_of_nonpos_of_nonneg m g.le,mul_nonpos_of_nonpos_of_nonneg n i.le]

/-- A certificate consists of the word length (6 bits), the digits
padded to 120 bits, and four row numbers of 7 bits each. -/
def forbids (s : ℕ) : Bool :=
  let f := gap (s%64) (s/64 % 2^120)
  excludes (f (s/2^126%128)) (f (s/2^133%128)) (f (s/2^140%128)) (f (s/2^147%128))

lemma forbidden (h : Frame D v) (no : ¬ Good D) {s : ℕ} (f : forbids s) :
    code v (s%64) ≠ s/64 % 2^120 := by
  intro a
  unfold forbids at f
  rw [← a] at f
  exact excludes_false (gap_pos h no _ _) (gap_pos h no _ _)
    (gap_pos h no _ _) (gap_pos h no _ _) f

/-- For the bounded part it suffices to retain words minimal among
the representatives, hence no larger than any shift at equal length. -/
def Least (D : ℤ) (v : Vec) (N : ℕ) : Prop :=
  ∀ w, Frame D w → Lane.Clean w → code v N ≤ code w N

lemma least_exists {D : ℕ} (d : D%12=2) (N : ℕ) :
    ∃ v, Frame D v ∧ Lane.Clean v ∧ Least D v N := by
  classical
  have ex : ∃ c, ∃ v, Frame D v ∧ Lane.Clean v ∧ code v N = c := by
    obtain ⟨v,h,g⟩ := start d
    exact ⟨_,v,h,g,rfl⟩
  obtain ⟨v,h,g,e⟩ := Nat.find_spec ex
  refine ⟨v,h,g,fun w k t => ?_⟩
  rw [e]
  exact Nat.find_min' ex ⟨w,k,t,rfl⟩

lemma Least.suffix {N n l : ℕ} (m : Least D v N) (h : Frame D v) (g : Lane.Clean v)
    (k : n ≤ N) (a : l ≤ n) :
    code v n / 4^(n-l) ≤ code v n % 4^l := by
  rw [code_prefix v a,code_suffix v a]
  have c := m _ (h.iter (n-l)) (h.clean_iter g (n-l))
  have b := Nat.div_le_div_right (c:=4^(N-l)) c
  rw [code_prefix v (a.trans k),code_prefix _ (a.trans k)] at b
  exact b

end PolygonalWalk

namespace PolygonalWalk

def approved (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => approved f n && f n

lemma approved_at {f : ℕ → Bool} {n i : ℕ} (p : approved f n) (h : i<n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [approved,Bool.and_eq_true] at p
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e.symm ▸ p.2
    · exact ih p.1 e

/-- Cylinder exclusions grouped in batches of 16. No trust in
the enumeration is needed. Every entry is validated independently. -/
def bookData : ℕ → ℕ
  | 0 => 0x140858000000000000000000000000000005414405120000000000000000000000000000005041604200000000000000000000000000000121146021a0000000000000000000000000000188461024100000000000000000000000000000016106030200000000000000000000000000001224610041800000000000000000000000000000941058106000000000000000000000000000009585120420000000000000000000000000000009610505160000000000000000000000000000062450e041000000000000000000000000000000110c301060000000000000000000000000000009030c1c1000000000000000000000000000000060c3030e00000000000000000000000000000064308082800000000000000000000000000000000828106000000000000000000000000000000282
  | 1 => 0x220418000000000000000000000000000955620701060000000000000000000000000000955071c3c1000000000000000000000000000005561c603020000000000000000000000000000161461e042000000000000000000000000000025561c60d0c000000000000000000000000000005506180418000000000000000000000000000095418808020000000000000000000000000002261481a1c0800000000000000000000000000009561860d040000000000000000000000000000055862824a800000000000000000000000000222552891304000000000000000000000000000622249200420000000000000000000000000000488920c192c00000000000000000000000001889524c20442800000000000000000000000000062212078106000000000000000000000000000089887
  | 2 => 0x2c14b800000000000000000000000001888842c9130a0000000000000000000000000001555891c087800000000000000000000000000008481cb810600000000000000000000000000955558b325c08000000000000000000000000048856130a010600000000000000000000000000255550a202c88000000000000000000000000000212520a811400000000000000000000000000255558a201888000000000000000000000000000526220901080000000000000000000000000009555092a0440000000000000000000000000008885528802220000000000000000000000000000555082604180000000000000000000000000025556246021a0000000000000000000000000000149461c147800000000000000000000000000005541c98302000000000000000000000000000488849
  | 3 => 0x282ca8000000000000000000000000001555428b062e00000000000000000000000000155558b34041800000000000000000000000025555543480702000000000000000000000000000161208300420000000000000000000000000095555430b032e00000000000000000000000000622224b2e042000000000000000000000000001222262cb810400000000000000000000000000488884b302008000000000000000000000000048888930a0e0200000000000000000000000000225550a285410000000000000000000000000001555628c810600000000000000000000000002555558c240898000000000000000000000000000555424913060000000000000000000000000006158492c1c0800000000000000000000000002555542cf012800000000000000000000000088889524f
  | 4 => 0x3e041800000000000000000000000255555563cf011400000000000000000000000095555550f346c10000000000000000000000000055555634a811400000000000000000000000000154888a240410000000000000000000000000001254924e810800000000000000000000000025555558e380418000000000000000000000000955555438b810400000000000000000000000000584988b2c08b800000000000000000000000000555542cc190a00000000000000000000000000555558c360420000000000000000000000000122222134e010400000000000000000000000012222224e3414d8000000000000000000000000188888934c093200000000000000000000000001888884c306410000000000000000000000000061588930a062a00000000000000000000000000055588a
  | 5 => 0x46042000000000000000000000002555555564510106000000000000000000000009555555511460c08000000000000000000000012222222144f1f1400000000000000000000000061588888f301c080000000000000000000000000584985312054a000000000000000000000018888562212421c08000000000000000000000009555555641001060000000000000000000000025555555103c7c7000000000000000000000000188888893ce1d0600000000000000000000000018888884e2834a8000000000000000000000000005588828c023200000000000000000000000000555550c448ca0000000000000000000000014884988845001080000000000000000000000012222222503e3c0800000000000000000000000122222213d3014e000000000000000000000088888888993
  | 6 => 0x281c08000000000000000000000000009554829403020000000000000000000001222222222544e042000000000000000000000012222222214ce1d0400000000000000000000000005555558e3018c8000000000000000000000000052612530c830200000000000000000000000001254884c2c08b800000000000000000000000000849852d28108000000000000000000000012222548892448c10000000000000000000000018888888944b032e00000000000000000000000000526120b408428000000000000000000000006222222140e1d2e00000000000000000000000018498898e6a900800000000000000000088888888952226928106000000000000000000000025555555592346c10000000000000000000000000184988834a0f2a00000000000000000000000000085558a
  | 7 => 0x580420000000000000000000009555555555459396020000000000000000000000988955555933c7c5800000000000000000000000055555563cf023e00000000000000000000000015555550f380438000000000000000000000000988984938b810600000000000000000000000000898494b50a45000000000000000000000061588885615158106000000000000000000000955555555595541c0800000000000000000000255555555545548114000000000000000000000255555555594500418000000000000000000000955555555451601040000000000000000000012222222222565604a0000000000000000000001222222222155381060000000000000000000000955555555934c042000000000000000000000025555555544ce053a00000000000000000000000005555550e
  | 8 => 0x4084100000000000000000000000015555556410210c0000000000000000000000005555555103c7ca800000000000000000000000088885613cd880200000000000000000000000008984988d48740800000000000000000000005522158894952b120000000000000000000006126225488954c153800000000000000000000018888888894cf011600000000000000000000000049522220f2e049000000000000000000000000002622212cb132e00000000000000000000000000122224b600420000000000000000000048888888888961426020000000000000000000001555555552545c041800000000000000000002555555555545d381100000000000000000000000498498555535e200800000000000000000001222222222215d68106000000000000000000002555555555596
  | 9 => 0x448c1000000000000000000000000555555564510546000000000000000000000001555555511408450000000000000000000000002126126240f811600000000000000000000000058498494f683c0800000000000000000048888888888896998104000000000000000000048888888888859540440000000000000000000002221588984955515560000000000000000000002222158895556e042000000000000000000255555555555566db010600000000000000000095555555555551b6a1c08000000000000000000955555555555669a010600000000000000000025555555555551a6604180000000000000000002555555555556659011400000000000000000009555555555551962042000000000000000000009555555555566180106000000000000000000025555555555518
  | 10 => 0x5009480000000000000000000006222222221512024a0000000000000000000000055555555123c28f800000000000000000000000149849853cd990200000000000000000000000008884984d360c08000000000000000000000000126122235c030200000000000000000122222222222225c6e042000000000000000000122222222222216d427520000000000000000000001555555558546829a8000000000000000000615888856225569c810600000000000000000255555555555559c5604b00000000000000000000015488562222555811c0000000000000000000004955555849954885280000000000000000000000222548889491810600000000000000000000000895555589146540800000000000000000000001622612224510146000000000000000000000005849849891
  | 11 => 0x387430000000000000000000000000122126138d1b1200000000000000000000000002126120d6c25b800000000000000000088952212622556df3f1400000000000000006158888562254885f6a0450000000000000000000552215888856169a012c00000000000000000016225555555525a5c397800000000000000000001889522158895d72f1200000000000000000000622222222225758b4180000000000000000000062222222221592094a000000000000000000000018895221552346cc00000000000000000000000000889849354810e0000000000000000000001548849889947cfc2800000000000000018498895221262267d2070200000000000000000000001612612615268d55000000000000000000012612622548856951556000000000000000000000622222222255
  | 12 => 0x5e1c0800000000000000000001612612612625e2450a0000000000000018888888856225488625cbd6800000000000000000001561255555625dd097600000000000000000612622555555551d7009c8000000000000000006222222222222171b056e00000000000000000062222222222225b54ac48000000000000000000000889522126155581280000000000000000000008888952215556839a800000000000000000062222222222216921c4a000000000000000000000015622548852640d980000000000000000001888888888889658310a0000000000000000000188888888888585004580000000000000000000004952222549511010400000000000000000000000588952215144091800000000000000000000000855555484500116000000000000000000000002261261210
  | 13 => 0x545d58000000000000000000001562254888855d811400000000000000000955555554884985d7a0420000000000000000095555555555555679e010600000000000000002555555555555551e720540000000000000000009889522222222671d870200000000000000000955555555555559d74041800000000000000002555555555555547570158000000000000000000005526155555217507d4800000000000000000000052612622555112302000000000000000000000008984984951448c18000000000000000000000014885622545123060000000000000000000000021261261514260080000000000000000000000095261262410880200000000000000000000000226126159038044000000000000000000000000049848843a64d120000000000001849889522126225488a6
  | 14 => 0x74ed8000000000000000001555555555548857600114000000000000000154885622215889560888228000000000000006126225555555555689a0b6a00000000000000000015622548889525a8a041800000000000000955555555555555568a207020000000000000025555555555555555227cfda800000000000000018895221588885617e2010800000000000000122222222548856226286045000000000000000255555555555555568610106000000000000000955555555555555521720420000000000000000004888952212622672081060000000000000002555555555555555a080042000000000000000095555555555555548150f560000000000000000000006155555261157e041800000000000000025555555555555567df100200000000000000009555555555555551f
  | 15 => 0x7cfc1000000000000000018888888888888897ddb10200000000000000000555555555558895d68d5980000000000000000005261261261262696010600000000000000000000226126126121678f428000000000000000062222222222222179401280000000000000000000002261261261544e200800000000000000000000022612612624d50356000000000000000000000526126126155520438000000000000000000000988984885551429240000000000000000000001498498498946a0458000000000000000000495222254885569429040000000000000000000000488888889944c9c1800000000000000000000004888888884d18f020000000000000000000000088849889514084c8000000000000000000000001584984842a55860000000000188952212622548849889aa
  | 16 => 0x8c163800000000000001888888888888888898e381500000000000000098895222222225488a3984a6800000000000012615888856225488899a49b020000000000000255555555555555555a49004180000000000000955555555555555554922098a0000000000000018888888888888888625cbc1000000000000000000000855555498555da351e00000000000000000015622555555555a7205a0000000000000000009889848856222172381060000000000000095555555555555555a38c042000000000000002555555555555555548e1038600000000000000062222222222222226168d4b800000000000000000052215555555616a0412a0000000000000001888888888888888605ea40800000000000000000002261261261255da354e00000000000000000015555555588955a
  | 17 => 0x7e0c0800000000000000012222222222222217d3024e000000000000000000000022222222113a204200000000000095555555555555555556a28010600000000000255555555555555555552878042000000000000000004888888888888897a535960000000000000622548856222158895659e1c0800000000000255555555555555555569e70106000000000000955555555555555555527980410000000000000588888888562254888999701060000000000000000000089555558495579a041800000000000095555555555555555569a601140000000000002555555555555555555268c263800000000000001889522158888562268d4011600000000000000000000016125552615496042000000000000025555555555555555569650106000000000000095555555555555555525
  | 18 => 0x88200800000000000000488888888888888898a5812c00000000000005522158888562254886588162800000000000000558895555555488558ab81140000000000955555555555555555555abac04180000000002555555555555555555554ae18104000000000000000488888888888888861aa04180000000000955555555555555555556aaa010800000000002555555555555555555552a8004a00000000000000004888888888888889827159e000000000000612622555555555555567ad5e080000000000498498895221262254885ae041160000000000000001562254888952215606e045000000000000000000154884988952226e5011c000000000000055261555552615555565a604180000000000255555555555555555556a692402000000000009555555555555555555529
  | 19 => 0xc004500000000955555555555555555555554c26010800000000000012222222222222222226668d52800000000000000000022222222158886af81080000000095555555555555555555555afbc04180000000255555555555555555555554be58f02000000000000048888888888888888865babc080000000095555555555555555555556bae010600000000255555555555555555555552e900c08000000000000048888888888888888992d81060000000009555555555555555555555adb404200000000025555555555555555555554b638108000000000000004888888888888888863b84ae80000000012615888856225488888889bab816000000000009849849849856222158896bb204180000000009555555555555555555556b2c070200000000025555555555555555555552c
  | 20 => 0x54195800000000000000000000055555555565550256000000000000000000000155555555515500c0800000000000000000000049555555555142904000000000000000000000055555555594502d480000000000000000000001555555554513270a0000000000000000000000155555555934c093800000000000000000000005555555544d10346000000000000000000000005261261211408448000000000000000000000002126125442d017400000000095221262254884988952216dce04180000025555555555555555555555556cf281080000002555555555555555555555555b2c804180000009555555555555555555555554cb187020000000955555555555555555555555b1c404180000002555555555555555555555554c7081060000000255555555555555555555555b0
  | 21 => 0x6804f8000000000000000000495555555488569b036e00000000000000000012222222254889b68d410000000000000000000155555555555669a350c00000000000000000005555555555551a481928000000000000000000000052612612549933160000000000000000000155555555555996409980000000000000000000555555555554658310400000000000000000000555555555559860158800000000000000000001555555555546172f040000000000000000000015555555555975004180000000000000000000009888888884516011000000000000000000000125555555525658b4280000000000000000000015555555556596025a0000000000000000000005555555555164c9c0800000000000000000000026222222224d39002000000000000000000000095555588993
  | 22 => 0x7c45f800000000000000005555555555555567df027e00000000000000001555555555555551f6a9808000000000000000000555555554885569c012c00000000000000000262254888952211c720480000000000000000009888888885622671f2e7e00000000000000001221588984985555f78f410000000000000000015555555555555679e057a00000000000000000555555555555551e6c05b800000000000000000262222222158886dd3b0400000000000000000155555555555559d74ec30000000000000000005555555555555475c027200000000000000000055555555555551c7045c8000000000000000001222222225488471c297200000000000000000048856222222211c6cdc1000000000000000000055555555555566db056e00000000000000000015555555555551b
  | 23 => 0x820458000000000000000988955555554885681b370c00000000000000000052612612612615b8ca63800000000000000488562222222158888e2068a0000000000000005555555555555555a2880a28000000000000001555555555555555489402520000000000000000000001855555555546a380800000000000000000055221555555556a24506000000000000000488498898488562262850c1000000000000000055555555555555568610b860000000000000001555555555555555214c9ce000000000000000000000015555549844de011600000000000000002622555555552211e810428000000000000000155555555555555682002820000000000000000555555555555555207c045800000000000000012548889522158897dd8b0200000000000000000588955555555555d
  | 24 => 0x891428000000000000006225488562222222189b373400000000000000000055889555558499b8d0c0800000000000002555555552212622558de3d1400000000000000001498498498498495e68041800000000000000000089849849849856950f560000000000000000000001584955555556cdc1000000000000000000088952222222266e3812c000000000000005889555555555588963952c10000000000000055555555555555555696505960000000000000155555555555555555259124100000000000000155555555555555556924493400000000000000555555555555555552458b44800000000000000000000615555555615a3470a0000000000000015555555555555555a38c0a3800000000000000555555555555555548d51c56000000000000000000000555555261595
  | 25 => 0x76d40800000000000000002261261261261257654b1c000000000000062222222222222222265a144100000000000015555555555555555556a2805a200000000000055555555555555555552868d4f0000000000000000000615555555622569c040200000000000000000226126126126121c560410000000000000000000001612612612556402920000000000000188888888888888888649d3c1000000000000055555555555555555569e74f0c0000000000001555555555555555555275004980000000000000000000005849849848524012600000000000001622548888888952216499345800000000000015555555555555555569a6029a00000000000005555555555555555552660ad8800000000000000000005555552615566233f02000000000000009889522225488562263
  | 26 => 0x88900800000000000000955555555558898498a801a20000000000026225488895261555552287c05a800000000000000022612612612622557df812800000000000000008984984984984989f9d3c1000000000000188888888888888888899ea550a0000000000055555555555555555555aaa80aa80000000000155555555555555555554aa2040200000000000000154885555555588956284821800000000000000088952212622548858664d0a000000000000188888888888888888866a496980000000000055555555555555555556a6902a6000000000001555555555555555555529543808000000000000000000002549855555556681160000000000002622548889522158888a69a4c0800000000000098895222222222222229a381080000000000000048889522126225488a3
  | 27 => 0xc00b080000000155555555555555555555554c2ba4020000000000555555554885622215889ab945e58000000000000156225488895221588995d870200000000000000000584984984984989dbd7c100000000055555555555555555555556bef05be00000000155555555555555555555552fb974100000000015555555555555555555556bae5d5c00000000055555555555555555555552ea954700000000000622222221588952222548aad5b0a0000000001555555555555555555555adb40ad80000000005555555555555555555554b6245040000000000000008895222222225488a2b01ac80000000001555555555555555555556b2c02b200000000005555555555555555555552cad5c100000000000555555555555555555556aeb0bae00000000001555555555555555555552b
  | 28 => 0xd1a4100000015555555555555555555555556d34690c000000555555555555555555555555534c03b080000000622222221588952222549855c3302ce0000001555555555555555555555555339e0c0800000000000122222222222222222219f265040000000555555555555555555555555b2c817280000001555555555555555555555554cae4aba00000000188888888562254888952612eb976b00000000061262254884988955555554bb163040000000155555555555555555555555b1c58c300000000555555555555555555555554c664d0600000000000014888888895221588886658b410000000000000000000002126126126259e011600000000000000001612612612612615eb56e980000000018888888888888952215889b7061160000000055555555555555555555555b0
  | 29 => 0xde04180002555555555555555555555555556df701080000955555555555555555555555555376c700800000000000000000126126155612556f681060000255555555555555555555555555b6d840080000955555555555555555555555554db581080000095555555555555555555555555b5d404180000255555555555555555555555554d7611da0000055555555555555555555555555b6d80b680000155555555555555555555555554db2652a000000184988955555555555548849872c148080000000552615888856225488888889c3487020000025555555555555555555555555b4d004180000095555555555555555555555554d356b040000015555555555555555555555555b5d417580000055555555555555555555555554d7560d6000001555552215888856225488895275
  | 30 => 0x6849a8000000000000000000122126225488569327220000000000000000000000155555221135e047800000000000000000001221588952215d51d56000000000000000000000126155555255501948000000000000000000000122126225551327140000000000000000000000126155555534820080000000000000000000000488562255493272e000000000000000000000012215555513448c70000000000000000000000008898488547027c20000000088885622548888888888888b074cdd8000000000000000005555555588984976ac70200000000002254888952215888888886ae604180025555555555555555555555555556e790702000955555555555555555555555555539e204500009555555555555555555555555556e380106000255555555555555555555555555538
  | 31 => 0x820538000000000000000955498555554985682201080000000000000012215889522222222628cfa3800000000000000488562221588952218d82a020000000000000000000155555612555186c6c0800000000000000000154985558498496df016800000000000000004885622548889525f802a0800000000000000012215555555622548151d020000000000000000000005555558495157cfc3000000000000000004884988952212617de3d1400000000000000000488555555558899e4e740800000000000000000000015555561264d4291400000000000000000000014985558495470e4b8000000000000000001221588885622671c357200000000000000000048849889522225c6cdce800000000000000000049855555488556d80702000000000000000000025552615555558
  | 32 => 0xa954900000000000122126225488498895221aa64d94000000000000188885622548888888966850c30000000000000001498498498498498585a900200000000000000000022215888888889a810418000000000000000526126126126126282803a20000000000004885622215849555558a8889628000000000000001555555555522126189f3f5400000000000000005261262254884985f8e050800000000000002555261555552615568e5816800000000000004885622548889522156599349000000000000012215888888888888889a60a9a0000000000000488562221588952222264c253800000000000000000000018498495554e549960000000000000122126225488498895658c200800000000000001221588952222548848e4494a000000000000004884988952222222224
  | 33 => 0xb55ed80000000004884988952212622548889b6903a6000000000006222222222222222222269b164b80000000001261555552215888856226b2041580000000000000001849889522158888a091241800000000000005261261261261261259260196000000000000122225488562222222166ae06880000000001254888952215888856226ae681760000000000001222254885622215849a6800418000000000000000898498498498498582c59840000000000488562221588955555849ac880a2800000000000000622548849889848848a5012c000000000000055261261261255526165aa3c080000000000488888889522158888562aab576600000000001221588885622555555556bac1ab80000000000488562221588952222549ada276a00000000000000000014884988984889a
  | 34 => 0xbc9ef80000000048856222222222222254884beb05ae00000000006222222222222222222226bae04380000000002622548889522158888561aebb20200000000009889522225488555555556b981a6800000000000052612612612612612629ad030200000000049522225488562221588952d88200800000000000000898498498498498488ad88020000000004885622548889522158888adb620080000000012215889522222222222221b5b870200000000000000000058498498498495b7415d80000000000000000056125555561254768514a000000000000555555555548849889568a826a80000000000622222222222222222221aa50a9600000000000005261262254884988956568059000000000000000000058498498498486a4a4020000000000000262261221588888888a4
  | 35 => 0x9604180000000000002261261261261261262970014200000001221588952222548856226127080da080000000000000001588955555554884831630c000000012215888856225488895221571806a0800000000000000015849555558495548140b5200000000000000000000015622612615468d48800000000000000000022254888888886ad5b1c00000000062222222222222222222226d88041800000000000000888562222222158888a5017a000000000000055555584955555849565b164180000000006222222222222222222221b2c018600000000026225488895221555552612c99344800000000000022254884988952212619ae81960000000012222222254885622215849ae60198800000000000000000001556125555556238128000000000000008984984984984984963
  | 36 => 0xb566d80000000005622548889522158888561b7303ce000000122158888562255555555221573800410000000000000000584984984984984882f5f0400000000622222222222222222222226fbe05300000000262254888888888888856226bea05aa00000000001498498498498498498496a98200800000000000089849849849849849859ae5d0a00000000188888888888888888888886e8e04f000000000000002221588888888562268db013600000000000000000055221555552611b760420000000000000000025498555554985676d5b1200000000062254885622222222222226db56c480000000018895221588885622548888b6e870200000000255555555221262254884986ea41a980000000000149849849849849849856a700f02000000012222222254885622215849570
  | 37 => 0xc417180000001888888888888888888888889c66bb020000000000002222222222222215889a68204d80000000000000009526155555261556831010e0000000988952222548856222158895718205b8000000000000000952215555555622682c06b20000000001498498498498498498498acb806680000000048889522158888888849888ba80802000000000002261261556126126126128a070080000000000089849849849849849848a2187020000000000000005849849849849849616a049800000000000000000098898488562256b025c2000000018888888888888888888888870952de000000000000015555549855555498559700120000000025552615888856225488895230c21c080000000955498555554985555549856c2d81080000000004888952212622548849889ad
  | 38 => 0x8e059000000000000001612612612612612628f66d9e000004885622215849555558495555576d9b6d80000122158888561255526126126125db611da0000048849889848856222222215889b6d9b4100000122126225488888889522126226daa080200000000001222222222222222222226ac80b280000006222222222222222222222221ca581040000000000000552212622548849889a5b44ad80000000014984984984984984984985b6c09b200000000008895221262254884988956c6c69b800000000000000000156125552612616e9811600000000000898498498498498498496986050800000000000000222158898488562258572f0c000000000000000000005261261261217d5ae380000048849889522126225488888888d698104000000000004888888888888888888869
  | 39 => 0xda07180000488562254888952215888856226db601da0000122158888888856225488888889b6900410000000000000058498498498498498592b810800000000004888888888888888888886bcc57380000018888888888888888888888889ce851040000000000008555554985622215889a8cc07380000026225488895221555555562255ced580200000000095221588885622548889526dd967680000126155555221588885622548888da681700000000000001548849889522158888a6ce1c080000025552615555526155555261556cf581160000049522225488562221588955555b5d9b4180000122222222548856222222215889daabe020000000000226126155612612612615aaaa06600000000000898498498498895221261ab60ada000004885622215889522225488562276
  | 40 => 0xd607080000255555622548889522158888561d705fc2000000014984988952212622548849870c01b080000000526126126126126126126125c2c080200000000022612612612612612612616c940458000000000000161255526126225488595b2f6e00000000000000000055889848856221bde40080001221262222222158895222222225dec010400000000012222222222222222222226cd1a4180000062222222222222222222222221d376f0a0000155555555555555555555555555b7dc0b780000555555555555555555555555554df342ce0000006126225488498895555555555b3d01c080000095555555488498895221262255d263a9a000000000000188885622548889526126809a08000000000000000155612555556125482b81060000000000898498498498498498498ab
  | 41 => 0xc098080000000888895221588888888888888c128140000000000000000000000022215888852e005080004885622548888888888888888888e39734e0001221588888888888889522158888b9981c0800000000000058498498498498498489aeb10200000000155555555556226122158896ecc97380000005555555555488498895221261cdf017600000000000000009889848856226125fb63c080000000012222222222222222222221b756b12000006222222222222222222222222275e1c4100001555555555555555555555555556e380be2000055555555555555555555555555538a956300000000000215888856225488888889a9a814600000000000000000016225488498899ad0cf480000062254884988952222222254885d172f50000000000000000000002126126126157
  | 42 => 0xd98b680000622548856222158895222254884db635da0000188952215888856225488498895768c823800000000000000555849555558495548ee012800000000226126126126126126126122e98044000000000000088856226122158898499a94da6000000000001584984984984984984969b804200000000048888888888888888888889bb66d0a000018888888888888888888888888876e41b980005555555555555555555555555556e7902e6000155555555555555555555555555539ad5d280000000001555555558895222254884af6019c000026225488895261555552615555576da04580000988952222548856222158895221dadd20200000000048888888888888562254886dd9b4080000988888888562254888888895221db939e60001261588885622548888888888888b9
  | 43 => 0xeddf000055555488562221588952222548855ef76f120000612622548849889522126225488b7cc2b380000014984984984984984984984985cfa01a200125488895221588885622555555553a7c055800000000000000016126122158898497ef810600000000898498498498498498498496fa954b80000000000158498498498555849848a9d3b0c00000000000000000526126126126121dbe0c080000000122222222222222222222221bf703de000062222222222222222222222222277e9d5280015555555622548889522158888561eba750a0005555555555555555555555555555bae80ba80015555555555555555555555555554eb52402000005555555548856222158895222235d80b680000622548888888952215888888884da3438e000000000000002225488498895222263
  | 44 => 0xe404f80025555562255555555221262254884e7163ba0000000558895222254885622215889b1b204500000000005522126225488498895222b306182000000018498895221588885622548870a955f80000000000612612555261262254885ab05d02000000022612612612622548849889570a604580000000000161261261261261261262a5f3f1600000000000000005588984984984989fea04180095555555555555555555555555556eba010800255555555555555555555555555553ac090080000000488888888888888888888889c380ee2000188888888888888888888888888878eddc100055555555555555555555555555556efb773400155555555555555555555555555553bda07400000555498562221588952222549856dad02b60000000006158888562254888952215ad
  | 45 => 0xee6c080255555555555555555555555555556efb010600955555555555555555555555555553bc604200000001222222222222222222222221c7905e6000622222222222222222222222222279e5cdd00018888562254888952615888856225e7c79040055555555555555555555555555555bcf017c80155555555555555555555555555554f39014c000988952222222222222158895222239e1c5000006225488562222222222222222222e3901a8000988952212622555555552215555539e19f880006126225555555555555221262255e3815e2000184988952212622555555555555578
  | _ => 0

def book (i : ℕ) : ℕ := (bookData (i/16) >>> (154*(i%16))) % 2^154

lemma book_valid (i : ℕ) (h : i < 732) : forbids (book i) :=
  approved_at (f:= fun j => forbids (book j)) (by decide +kernel) h

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan

variable {v : Vec} {D : ℤ} {lex : Bool} {n m : ℕ}

/-- A nonzero hint below 64 points to a smaller suffix. A larger
one points to a forbidden suffix. Failed tests simply keep the word. -/
def reject (lex : Bool) (n c q : ℕ) : Bool :=
  if q=0 then false else
  if q<64 then lex && decide (q ≤ n ∧ c%4^q < c/4^(n-q))
  else
    let f := book (q-64)
    decide (q-64 < 732 ∧ f%64 ≤ n ∧ c%4^(f%64) = f/64 % 2^120)

lemma reject_false (h : Frame D v) (no : ¬Good D)
    (p : lex = true → Lane.Clean v ∧ Least D v m) (k : n ≤ m) (q : ℕ) :
    reject lex n (code v n) q = false := by
  by_contra! a
  rw [Ne,Bool.not_eq_false] at a
  unfold reject at a
  split_ifs at a with b c
  · rw [Bool.and_eq_true,decide_eq_true_iff] at a
    obtain ⟨g,e⟩ := p a.1
    exact (e.suffix h g k a.2.1).not_gt a.2.2
  · simp only [decide_eq_true_iff] at a
    have u := a.2.2
    rw [code_suffix v a.2.1] at u
    exact forbidden (h.iter _) no (book_valid _ a.1) u

def push (lex : Bool) (n c q : ℕ) (xs : List ℕ) : List ℕ :=
  if reject lex n c q then xs else c::xs

lemma push_mem {x c q : ℕ} {xs : List ℕ} : x ∈ push lex n c q xs ↔
    x = c ∧ reject lex n c q = false ∨ x ∈ xs := by
  unfold push
  split <;> simp_all

def branch (lex : Bool) (n : ℕ) (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | c::xs =>
    push lex n (4*c) (q%1024) <|
    push lex n (4*c+1) ((q>>>10)%1024) <|
    push lex n (4*c+2) ((q>>>20)%1024) <|
    branch lex n (q>>>30) xs

lemma branch_mem {xs : List ℕ} {j c : ℕ} (a : c ∈ xs) (l : j<3)
    (b : ∀ q, reject lex n (4*c+j) q = false) (q : ℕ) :
    4*c+j ∈ branch lex n q xs := by
  induction xs generalizing q with
  | nil => contradiction
  | cons d xs ih =>
    rw [branch,push_mem,push_mem,push_mem]
    rcases List.mem_cons.mp a with rfl|a
    · interval_cases j
      · exact Or.inl ⟨rfl,b _⟩
      · exact Or.inr (Or.inl ⟨rfl,b _⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,b _⟩))
    · exact Or.inr (Or.inr (Or.inr (ih a _)))

def layer (lex : Bool) (data : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n+1 => branch lex (n+1) (data n) (layer lex data n)

lemma layer_mem (h : Frame D v) (no : ¬Good D)
    (p : lex = true → Lane.Clean v ∧ Least D v m) (k : n ≤ m) (data : ℕ → ℕ) :
    code v n ∈ layer lex data n := by
  induction n with
  | zero => simp [code,layer]
  | succ n ih =>
    rw [layer,code]
    apply branch_mem (ih (by omega)) (idx_lt _)
    intro q
    rw [← code]
    exact reject_false h no p k q

end PolygonalWalk

namespace PolygonalWalk

/-- Hints for counting all words up to length 17. There are ten bits
per child in lexicographic order at each level. -/
def wide : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x4000000000000000000041
  | 2 => 0x44000001044010800000000000011441100000004300000
  | 3 => 0x401080011c00124400000010c00000000004110042000000000000045104400000000000110000004112c001380011441
  | 4 => 0x41120000000000044000001044b0004e00045104401180010c0000000000411004200000000000004510440000000000011000134411004200047000491000000043000000000013c4000000
  | 5 => 0x401180010c00000570005900045104401080011c00124400000010c00000000004f10000000001304112c0013800114411004600043170000000010440108000000000000114411000000000188440004d104401080011c00124401280000000104480000000000110000004112c00138001144110042000560005a000001100013441
  | 6 => 0x1304112c00138001144116c00178400000014000104480000000000110000004112c00138001144110042000560005a00000110001344110000000000004f10000000001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280000000104480000000000104401180010c00000570005900045104401080011c00124400000010c00000000004f100001b4000004117400184401080011c001244012800
  | 7 => 0x40000000000013c400000017c0000000188440004d104431600015c0016400114411004200047000491000000043000000000013c400006d000001045d000611004200047000491004a00000000440005110440108001580016800000440004d1044000000100001f0001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280019c00104000004110046000430000015c0016400114411005300043000000004c1044b0004e000451045b0005e100000005000041120000000000044000001044b0004e00045104401080015800168001a444100460004317000000001900000041120000000000041
  | 8 => 0x440005110440108001580016800000440004d10463000660004510440108001004a000001144116c00178400000014000104480000000000110000004112c00138001144110042000560005a00069110401180010c5c000000006400000104480000000000104401080011c001244015000000721045d000611004200047000491004a000000004400051104000004410000000400007c0004c10400114411004600043170000000010440108000000000000114411000000000188440004d10440108001004a00067000410000010443000001005300043000000004c1044b0004e000451045b0005e1008b000001804112c00138001144110000000000004f100000005f0000000062110001344110c58000570005900045104401080011c00124400000010c00000000004f100001b400000411740018440108000004c1040011441100420006e0007310046000430000015c001640011441100530004300000
  | 9 => 0x401080011c001244015000000721045d000611004200047000491004a000680006a100002bc670004100000104400000017c001d800188440004d104431600015c0016400114411004200047000491000000043000000006513c400006d000001045d000611004200000130410004510440108001b8001cc401180010c000005700059000451044014c0010c00000500004112000000000004110046000000006400000104480000000000104401080011c001244015000100420004700049000001100014441000001104000095100001f0001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280019c001048c0004110c000004014c0010c000004b0004e00045104001804112c00138001144110000000000004f100000005f000000004d10440000000000013c400006d00000110001444110042000560005a00000110001344118c001980011441100420004012800000451045b0005e100000005000041120550000000044000001044b0004e00045104401080015800168001a44410046000431700028000190000004110000000400007c20000104750007f0004c1044b0004e000451045b0005e1008b000001804112c001380011441
  | 10 => 0x5000041120000000031c41100460000000064000001044800000000001046c00071000621104300000100530004300000000ba110001344118c0019840108001004a000001144116c00178400000014000104481540000000110000004112c00138001144110042000001a44410046000431700028000190000004110000000400007c20000104750007f0004c1044b0004e000451045b0005e1008b000001804112c00138001144110c58000570005900045104401e80010c001bc0013041100420006e0007310046000430000015c00164001144110053000430000014000104480000000000104880004112000000401080011c00124401500010042000470004900000110000004410000254400007c0004c10400114411004600043170000000010440108000000000000114411000000000188440004d10440108001004a000670004123000104430000010c000004b0004e00045104001804112c0013800114410000013c40000a610000000000004f100001b400000440005110440108001580016800000440004d10463000660004510440128001e400110001e04110042000560005a00069110401080011c001244015000000721045d000611004200047000491004a000680006a100002bc670004100000104400000017c001d800188440004d104431600000045104401080011c00124400000010c00000001944f100001b400000411740018440108000004c10400114411b8001cc401180010ca9000000004400051104000004410c5c0007e0008710000000000004f100000005f000000004d10440318000000013c400006d
  | 11 => 0x431600015c0016400114411007a0000013041100420006e0007310046000430000015c0016400114411005300043000001d0001ec401080012c001380011441000601044b0004e0004510440108001004a000680006a19c001040000041100000005f0007600062110001344110c5800000114411004200047000491000000043000000006513c400006d0000010440108000004c10400114411b8001cc401180010ca9000000004400051104000004410c5c0007e0008710000000000004f100000005f000000004d10440318000000013c400006d000451045b0005e10052000002084112c00138402040020000104750007f0004c1044b0004e000451045b0005e1008b000001804112c00138001144110c58000570005900045104401e80010c001bc4326c0015c00164001144114000104480000000000104880004112000000401080011c00124401080011c001240000044000001104000095100001f0001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280019c001048c0004110c00000430000012c00138001144112c0013800114410000013c40000a610000000000004f100001b4401080015800168002ac441e400110001e04110042000560005a00069110401080011c001244015000000721045d000611004200047000491004a000680006a100002bc002a84111c00124401dc000006b1045d00061100420005000041120000000031c41100460000000064000001044800000000001046c00071000621104300000100530004300000000ba110001344118c0019840108001004a0000011441100000005000041120550000000044000001044b0004e00045104401080000069110401180010c5c000a000064000001044000000100001f0750007f0004c104001144110042000470004910054000401080011c0012400114412180025000000440005110440108001580016800000440004d104630006600045104401280000078104401080015800168001a444
  | 12 => 0x1144116c00178401480000082104402040020000104750007f0004c1044b0004e000451045b0005e1008b000001804112c001380011441000001f467000410000013c40000a610000000000004f100001b4cc00041000001046c0007110c000004014c0010c00000002e8440004d104630006610042000401280000045104400000014000104481540000000110000004112c00138001144110042000001a444100460004317000000ec1044000000100001f0750007f0004c104001144110042000470004910054000401080011c0012400114412180025000000440005110440108001580016800000440004d104630006600045104401280000078104401080015800168001a444100000005f000760004d1044020c000006513c001444110c5c0007e0008710000284000004f100000005f000000004d10440318000000013c400006d000451045b0005e10052000002084112c00138001144116c001784022c0010c58000570005900045104401e80010c001bc4326c0015c00164001144114000104480000022000104480000010042000470004910042000470004900000110000004410000254400007c0004c10400114411004600043170000000010440108000000000000114411000000000188440004d10440108001004a000670004123000104430000010c000004b0004e000451044b0004e00045104000004f10000298000004f100001b4401080015800168002ac441e400110001e04110042000560005a00069110001c84117400184401080011c00124401dc000006b1045d00061100420005000041120000000031c411004600000000640000010448000003ac001046c00071000621104014c0012055000002144110046000a00006400000104431600015c0016400114411007a0000013041100420006e0007310046000430000015c0016400114411005300043000001d0001ec401080012c001380011441000601044b0004e0004510440108001004a000680006a19c001040000041100f500000188440004d104431600000045104401080011c00124400000010c00000001944f100001b40000041100420000013041000451046e0007310046000432a400000001100014441000001107e000871000000040000fe14000104480000000000104880004112000000400007c23400000401080011c001244015000000721045d000611004200047000491004a000680006a100002bc002a84110077000001ac41174001844010800
  | 13 => 0x402ec0017c001d8001344110083000001444110c5c0007e0008710000284000004f100000005f000000004d10440318000000013c400006d100420008a0008910c00000401080015800168002ac441e400110001e04110042000560005a0006911043000001005300043000001d0001ec4b0004e00045104001804112c0013800114411004200040128001a0001a8670004100000104403d40000062110001344110c5800000114411004200047000491000000043000000006513c400006d0000010440108000004c10400114411004600000000440005110400000441f80021c4000000100003f85000041120000000000041220001044800000100001f08d0000010042000470004910054000001c84117400184401080011c0012440128001a0001a840000af000aa104401dc000006b1045d0006110042000002e8440004d10463000661004a00000258411004200040150000004510486000942900011040108001580016800000440004d104630006600045104401280000078104401080015800168001a444100000005f000760004d1044020c000006513c400000017c000000013441000451045b0005e10052000002084112c00138001144116c001784022c0010c580005700059000451044326c0015c00164001144114000104480000022000104480000010042000470004910042000470004900000110000004410000254400007c0004c10400114411004600043170000000010440108000000000000114411000000000188440004d10440108001004a000670004123000104430000010c000004b0004e000451044b0004e00045104000004f10000298000004f100001b4401080015800168002ac4410042000560005a00069110001c84117400184401080011c00124401dc000006b1045d0006110042000401180000000190000004112055000002144110046000a00006400000104431600015c0016400114411007a0000013041100420006e0007310046000430000015c00164001144110c00444740007b1004200000180410004510440210000004c1046e0007310046000432a400000451045b0005e1005200000208411008100080000411d4001fc001304112c00138001144116c001784022c00000601044b0004e00045104000007d19c00104000004f1000029840000000000013c400006d3300010400000411b0001c443000001005300043000000004d10440108001004a0000011441100000005000041120550000000044000001044b0004e00045104401080000069110401180010c5c000003b04110000000400007c1d4001fc001304100045104401080011c00124401500010042000470004921800250000004400051104000004410c58000570005900045104401e80010c001bc4326c0015c00164001144100000110ac000b0000451045000041120000000031c411004600000000640000010448000003ac001046c00071000621104014c0000085104401180028000190003fc41
  | 14 => 0x1344118c0019840128000009610440150000004510486000942900011040108001580016800000440004d104630006600045104401280000078104401080015800168001a444000001048f0008e12c001380011441000721045d0006110042000470004910077000001ac4117400184401080012c001380011441000601044b0004e00045104000007d0000013c40000a610000000000004f100001b4cc00041000001046c0007110c000004014c0010c00000001344110042000401280000045104401c00014000104481540000000110000004112c00138001144110042000001a444100460004317000000ec1044000000100001f0001304110042000470004910054000401080011c00124860009400000110001444100000110431600015c0016400114411007a000430006f10c9b00057000590004510400000442b0002c00011441140001044800000000c7104401180000000190000004112000000eb000411b0001c4001884410053000002144110046000a000064000ff10440108001004a000680006a000001044025c00000001049c00041100001f08d0000011c00124001c84117400184401080011c0012440128001a0001a840000af000aa104401dc000006b1045d0006110042000002e8440004d10463000661004a00000258411004200000370440004d1046300066000451044012800100000005f000760004d1044020c000006513c400000017c000000013441000451045b0005e10052000001144116c001784022c0010c580005700059000451044326c0015c00164001144114000104480000022000104480000010042000470004910042000470004900000110000004410000254400007c0004c10400114411004600043170000000010440108000000000000114411000000000188440004d10440108001004a000670004123000104430000010c000004b0004e000451044b0004e00045104000004f10000298000004f100001b4401080015800168002ac4410042000560005a00069110001c8411740018440108000006b1045d0006110042000401180000000190000004112055000002144110046000a000064000001040013041100420006e0007310046000433b4000004510440210000004c1046e0007310046000432a400000451045b0005e1005200000208411008100080000411d4001fc001304112c00138001144116c001784022c0012c00138000007d19c0010440000c810000000002444110000000750007f0004c1040011441100bb0005f000760004d1044020c000005110443170001f80021c40000a10000013c400000017c000000013441100c6000000004f100001b4401080022800224430000010042000560005a000ab110790004400078104401080015800168001a44410c000004014c0010c00000740007b12c001380011441000601044b0004e00045104401280019c001040000041100f500000188440004d104431600000045104401080011c00124400000010c00000001944f100001b40033441100420000013041000451044011800000001100014441000001107e000871000000040000fe140001044800000000001048800041120000008d0000010042000470004910054000401080011c00124001144116c001784014800000821044b0004e000451045b0005e1008b000401080011c00124bd000bc10000000431600015c0016400114411007a0000013041100420006e0007310046000430000015c00164001144110c00444740007b1004200000180411008400000130411b8001cc4011800
  | 15 => 0x40128001a0001a80000041100970009c00041100001f08d0000011c00124001c84117400184401080011c0012440128001a0001a840000af000aa104401dc000006b1045d0006110042000401180010c5c00099000980000013c40000a610046000000006444c0010448154000008510440118002800019000000414480013c4000100100c6000000004f100001b4401080022800224401080015800168002ac441e400110001e04110042000560005a0006911043000001005300043000001d0001ec4b0004e00045104001804112c0013800114411004a000670004100000104403d4000004d104431600000045104401080011c00124400000010c00000001944f100001b40033441100420000013041000451044011800000001100014441000001104000000140001044800000000001048800041120000008d0000010042000470004910054000401080011c00124001144116c001784014800000821044b0004e000451045b0005e1008b000401080011c00124bd000bc10000000431600015c0016400114411007a0000013041100420006e0007310046000430000015c00164001144110c00444740007b1004200000180411008400000130411b8001cc40118003300010400000411b0001c44014c0010c00000002944110046000431700010c001bc00000442b0002c0001144112000000401180000000190000004112000000eb000411b0001c4001884410053000002144110046000a000064000ff10440108001004a000680006a000001044025c000000010440108001004a000680006a100002bc002a841000ba110001344118c001984012800000961044010800000dc110001344118c0019800114411004a000400000017c001d80013441100000005f000000004d104001144116c001784014800000451045b0005e1008b000431600015c00164001144110c9b000570005900045104500004112000000880004112000000401080011c00124401080011c001240000044000001104000095100001f0001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280019c001048c0004110c00000430000012c00138001144112c0013800114410000013c40000a60000013c400006d10042000560005a000ab110401080015800168001a444000721045d0006110042000001ac411740018440108001004600000000640000010440118002800019000000410004c10440108001b8001cc401180010ced00000114411008400000130411b8001cc401180010ca9000402040020000104750007f0004c104001144110000000002444110000000750007f0004c1040011441100bb0005f000760004d1044020c000005110443170001f80021c40000a10000013c400000017c0000000134410000013c40108002280022443000001e40011000188440004d10440248000000011000144411f80021c4000000100003f8001344118c0019840128000009610440150000004510486000942900011040108001580016800000440004d104630006600045104401280000078104401080015800168001a444000001048f0008e12c001380011441000721045d0006110042000470004910077000001ac4117400184401080012c001380011441000601044b0004e00045104000007d0000013c40000a610000000000004f100001b4000004110c000004014c0010c00000001344110042000401280000045104401c00014000104481540000000110000004112c00138001144110042000001a44410046000003b04110000000400007c0004c104401080011c00124401500010042000470004921800250000004400051104000004410c58000570005900045104401e80010c001bc4326c0015c0016400114412b0002c00011441140001044800000000c7104dd000411200061c400000017c001d8001344110083000001944f100004c45f000000004d104880004112000000cf000ce000621100013441000451045b0005e1005200000208411008100080000411d4001fc001304112c00138001144116c001784022c0012c00138000007d19c0010440000c80009110440000001d4001fc0013041
  | 16 => 0x411b0001c44014c0010c00000002944110c001bc00000442b0002c0001144112000000401180000000190000004112000000eb000411b0001c4001884410053000002144110046000a000064000ff1040013041000451049f0009e10042000560005a000ab1100013041100420006e0007310ced00000114411008400000130411b8001cc401180010ca9000560005a00116110001e04110042000560005a00069110e20004123c00238001c84117400184401080011c00124401dc000006b1045d00061100420004b0004e00045104001804112c001380011441000001f4000004f1000029840000000000013c400006d0000010443000001005300043000000004d104401280000045104401c00014000104481540000000110000004112c00138001144110042000001a44410046000003b04110000000400007c0004c104401080011c00124401500010042000470004900132110001444110c58000570005900045104401e80010c001bc4326c0015c0016400114412b0002c00011441140001044800000000c7104dd000411200061c400000017c001d8001344110083000001944f100004c45f000000004d104880004112000000cf000ce000621100013441000451045b0005e1005200000208411008100080000411d4001fc001304112c00138001144116c001784022c0012c00138000007d19c0010440000c80009110440000001d4001fc001304110c000004014c0010c00000740007b000601044b0004e000451044029c000004c104001144112c00138401080011c00124bd000bc100000005700059000451040013041100420006e0007310046000430000015c00164001144110c00444740007b1004200000180411008400000130411b8001cc401180033000104e1000411b0001c44014c0010d02000002944110046000431700038000104eb000411b0001c400188441005300040108001004a000680006a000001044025c000000010440108001004a000680006a100002bc002a841000ba110001344118c001984012800000dc110001344118c0019800114411004a000400000017c001d80013441100000005f000000004d104001144116c001784014800000451045b0005e1008b000431600015c00164001144110c9b000570005900045104500004112000000880004112000000401080011c00124401080011c001240000044000001104000095100001f0001304100045104401180010c5c000000004110042000000000000045104400000000062110001344110042000401280019c001048c0004110c00000430000012c00138001144112c0013800114410000013c40000a60000013c400006d10042000560005a000ab110401080015800168001a444000721045d0006110042000001ac411740018440108001004600000000640000010440118002800019000000410004c10440108001b8001cc401180010ced00000130411b8001cc401180010ca9000402040020000104750007f0004c104001144110000000002444110000000750007f0004c10400114410005110443170001f80021c40000a11000062000188440004d10440248000011511000144411f80021c4000093100003f8001344118c0019840128000009610440150000004510486000942900011040108001580016800000440004d104630006600045104401280010042000560005a000001048f0008e12c00138001144111c0012440108001004a00000274411004200047000491005400086000940000011000144410000011040128001a0001a80000041100970009c00041100001f08d0000011c00124001c84117400184401080011c0012440128001a0001a840000af000aa104401dc000006b1045d0006110042000401180010c5c00099000980000013c40000a610046000000006444c0010448154000008510440118002800019000000414480013c4000100100c6000000004f100001b4401080022800224401080015800168002ac441e400110001e04110042000560005a000691104014c0010e270004b0004e00045104001804112c0013800114411004a000670004100000104403d4000004d104431600000045104401080011c00124400000010c00000001944f100001b4003344110042000001304110046000000004400051104000004410000000500004112000000000004122000104480000023400000401080011c001244015000100420004700049000451045b0005e10052000002084112c00138001144116c001784022c002f4002f0400010110c58000570005900045104401e80010d140005700059000ba110001344118c001984012800000961044010800000dc110630006600045104401280010c9b000570005900045104df000de100420004012800100bb0005f000760004d1044020c000005110443170001f80021c40000a10000013c400000017c0000000134410000013c40108002280022443000001e40011040248000000011000144411f80021c4000000
  | _ => 0
def bound : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x3
  | 2 => 0x7
  | 3 => 0xd
  | 4 => 0x15
  | 5 => 0x23
  | 6 => 0x31
  | 7 => 0x45
  | 8 => 0x5f
  | 9 => 0x7d
  | 10 => 0x9f
  | 11 => 0xc9
  | 12 => 0xf3
  | 13 => 0x123
  | 14 => 0x15b
  | 15 => 0x199
  | 16 => 0x1e5
  | 17 => 0x231
  | _ => 0

lemma layer_bound (n : ℕ) (hn : n < 18) :
    (layer false wide n).length ≤ bound n :=
  of_decide_eq_true (approved_at
    (f:=fun j => decide ((layer false wide j).length ≤ bound j))
    (by decide +kernel) hn)

/-- Hints for the minimal-rotation search up to length 60. -/
def deep : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x4000401000000040000041
  | 2 => 0x100420040000001100000004300000
  | 3 => 0x10042004000000100000110000080212c001380011402
  | 4 => 0x401080100000004401080011c0012440000000000013c4000000
  | 5 => 0x10042004000000100002008480000000000110000080210042000560005a000001100013402
  | 6 => 0x401080100000004401180315c00164000080210042000470004910000000000000217400184401080011c001244012800
  | 7 => 0x10042004000000116c001784000003140020084800000000001100000802100460004317003000001900000002120000000000002
  | 8 => 0x10042004000000117c00000001880415c001640000802100420004700049100000000013002100420006e0007310046000430000015c001640011402100530004300000
  | 9 => 0x10042004000000118c001980000802100420005b0005e10000000500080212055000000004400002008400000020000008750007f0004c0084b0004e000040085b0005e1008b000001800212c001380001002
  | 10 => 0x1004200400000011a0001a8400000319c020085f0007600062110000080200002008401080011c00124400000000000110001440210c5c00c7e0008710000000000004f100000145f000000004d00840318000000013c400006d
  | 11 => 0x1004200400000011b0001c4001880418c0019840108001004a014400000014002008481540000000110000080210042000470004910054000860009400000110001440210042000560005a00006018630006600045008401280000078008401080015800168001a444
  | 12 => 0x401080100000004740007b10042000680006a19c02008001884400002008000080210042000470004910000000500000212000000000000223400000401080011c001244015000000720085d0006110042000680006a100002bc002a80210077000001ac02174001844010800
  | 13 => 0x100420040000001000001f467008021b0001c440108001004a000400000014002008481540000000110000080210c5800c570005900045008401e80010c0000cac000b0000450085000002120000000031c02100460000000064000000086c00071000621104014c0000085008401180028000190003fc02
  | 14 => 0x401080100000004401080022800224740007b19c02008000080200062110000080200002008401080011c00124400000016c001784014800000820084b000042f4002f0400000010c58000570005900045008401e8000004c00840108001b8001cc401180010c00000740007b1004200000180021008400000130021b8001cc4011800
  | 15 => 0x401080100000004000080223c00238000007d1005301c40108001004a000401c00014002008481540000000110000080217c001d8001340210083000000140533c0033800188440004d008000100216c00178401480000082008402040020000008750007f0004c0084b0004e00004008000007d19c0000840000c80009100840000001d4001fc0013002
  | 16 => 0x401080100000004401180326400260401080022800224670080200002008000080200002008401080011c00124400000018c00198401280000096008401080037c0037840108001004a000402ec0517c001d8001340210083000001440210c5c0007e0008710000284000004f1000001440108002280022443000001e40011040248000000011000144021f80021c4000000
  | 17 => 0x4010801000000049f0009e388020088f0008e10053000401280010070000500080212055000000004400002008680006a000000084025c000000700800000ee19c000088c0000218c001984012800000960084015000000040088600094290001104010800158001680001806000000088f0008e12c00138000100211c001240027402100420004700049100540008600094000001100014402
  | 18 => 0x100420040000001288000009900098000020080000802000020080000802100420004700049100000006c00071100530004340803000a50084011800100420018a0018910c0000c43000031a0001a80000002100970009c00002100000148d8a80011c00124001c80217400184401080010046000431700026400260000004f100000144815400100004cc5000002122290000000002234008a0401080011c001244015000
  | 19 => 0x1004200400000012c8002c4000080227c002784038c0910053000401280010070000500080212055000900004400002008740007b000600084029c000000900800000026300062c4b0000412c000106c00071100530004300000000a5008430006f000060180011402120000004011800000c219000000020004c008000100227c00278401080015800168002ac0600045009340004410c5800000114021007a000430006f2b0002c050000021222b0000031c02
  | 20 => 0x1004200400000012d8002d4400000328800000000080200002008000080200002008470004910000000000007d10000000000000210000268401180010c5c00d8f0018e0000001400000051d0001ec001800212c001380001002100a70004b0004e10042000408b00015c0016400114020004c00840108001004600043000001000025440000052898d000001c802174001844010800101030004700049000040084014800000820084b0004e2f4002f0431600000045008401e800
  | 21 => 0x401080100000004b8000b700062010b2000b1000020084038c00100530004012800100700004815400240001100000802100420008a000891e400110001e002100c9000430000300000110001300264c00648401080015800018401080015800018be0007d10000000003d84f1000001591000020006513c88000020004d0085b0005e10052000402040020000008001300212c00138000100264000110e4000060004500840118000000019000000020004d008481540010000000001340210083000001944f33c003380001002100520000020802
  | 22 => 0x100420040000001300002fc40108002d8002d4400000000002008000080200002008000080200002008470004910000000e20000223c00238470004910077000003bc0212c00010401080011c00124400009565800000001c8021740001c001ac021740001c8a000891e400110001e00210042000000180610c00654401080010c9b024401280017c001d8001340200051008431700010000284000004f10000014470004911c0001c40650000004c00840108001b8001cc401180010ced000401280000045008002e84400006008401280000096008401080037c00378402ec000004d0084020c00
  | 23 => 0x40108010000000400000c319c02008b8000b70006211000008021007702c4038c0010053000401280010070000481540024000110000080210c5c00c9900098120550000021402100f00000001405140000084800000000001119800197000450084011800000000204011800280000208f0008e11c00124401dc000006b008401080012c00138002e4022300000863000661004a000401500000004008a40004410042000560005a0000601848000001200002000134021008100080000021d4001fc001300200004008a8000021007000040108001004a000008b402100970000000002000003b800018021004a0000025802
  | 24 => 0x401080100000004401080034400340c0000bf100420004012805000020080000802000020080000802000020084700049100000009f0009e000450084021000000f7008401080010c5800c570005900045008401080011c001259a00199100c40000013002100420006e000090004c0086e0000926400260481540000085008401180000008008001944f10046000430022e1a0001a8ca0000227000008400000511c00124001c80217400184401080015c00164001140215c0002440128000005100843170001f80021c40000a11000001443000000004d008cc00002384000084014c00000a5008401180010c5c0004010800628006244012800000000084025c00
  | 25 => 0x10042004000000100002008d3000d20000030c6700802100770004038c0010053000401280010070000481540024000110000080228800000400000000091008403e000000070085b0005e100520005000002120000019d0019c0004d008402040020000008750000a100cb000750000a27c0027800114021008400000130021004600040108000004c0084b0004e1b0001c4433c40010c001bc0001806120000004011800000c2190000000216c00178401480016c000288c0000210054000000100221800250a4000440019b0184b0004e00004008401280010c000004300009000600084029c000004c0080001002000000098c0018b000000084014c0010e2f0000029402
  | 26 => 0x1004200400000011004600cd5000d410042000d1000d000002008000080200002008a30080200002008000080211c0012440000002c8002c40011402000621100013402100920000041002100460005f000760004d008431600315c0016400114026840068040128000005100843170031f80002c00144021f80002ca200000100000000024402100f90000002802000cd008400009a0023113c740007b000040084b0004e10042000570005900045008001300210042000401180010c000005f000760004d0085f0000b10d9f0009c00002100000148d8c00011c0012440108000013513c4000005678000084b0004e000040084b0000a10000000000000210000268400007c10046000431700063c006384014c0010c000000018002000040084029c00
  | 27 => 0x401080100000004d7000d600002008d3000d210084034401dc00100e300040128001007000048154002400011000008022d8002d4403e8001004200040128000009d00840414000000900863000661004a0005b0005e1005200000001a423000008401500021800030401500021800030b2000b10004500800188440004d008402480000051008400000b10046000000004410042000be0007d10000014001944f220000085b0005e10052000402040020000008001300212c00138000100218c00198401280018c00030000100210c001bc008d006000450084845c004d80000840108000006901843001a34480013c40001000000b02c790004400078008403240010c0068a3300044000001100013002000040099300192000600084b0004e00004008408c800100001b59100002
  | 28 => 0x401080100000004e60000010046000d5000d400002008000080228c02008000080200002008470004910000000b8000b70004d00867000022a00000840000000010700840000001a0001a8000000217c001d8001340210042001a6001a510c0000c9c0000223400000e50000223400000b6000b51000000040108001004a000002740210054000000000c0004c008401080011c00124001ac02228002240001806100420004326c0017c001d8001340200051008431700010000284000004f10000014680006a00106008680000d100000144b0004e10042000400011800045008434e0000006b008401080012c00138560005a00116110401080011c00124401dc00000ef0084b0004e11c00124401080011c001244000095100001f19600000100c6000004dc4f1000002c001e002000691104300195
  | 29 => 0x4010801000000051a0011900002008000080235c003584021000100770004012800100700004815400240001100000802300002fc401280010c0000c430000300000110002b4021010a00000000440000b0086c0007110053000434080318c001984012800000e8009a9001a812c0001043000032b0002c0000380210c0000cac000b00000e008b8000b700062110001340219c00008a80000210000000000000210042000470000d1000069c5000002120e7000401180023c002384010800000b9008000100218c0019840128001005400000010022900011040108001580016800018061b0001c44014c001b000038001a4060006513c880000200062110401480000004008401180000109008004204f1740018440108000000d008481540000085008403c0000006513c48000002200000848000008d80011235000446600065c00114020007800840108000000c030401dc00100420004b0004e
  | 30 => 0x10042004000000147400470403100310000014e60000000002008000080228c02008000080200002008470004910000000006c0c3230000084b0000412c00010401080011c00124402b8000010b008401080011c0012440150001d0001ec00180021a0001a8004180210046001af001ae001ad0144b000042f4002f0400000f12c00010bd000bc10000404c0000bf10042000401280010c0000043001ac46c00110002b4021007a000430006f1400000848000006ac0011043160000004500800130022640026000000021004600040000051a0001a8ca0000227000008400000511c00124001c8021740018440108001d0001ec00180021d00003c4010800100420004326c00100420000013402100000140013002100460004010800001aa191390000210046000001140210084000003dc02100420005700059000450084326c0015c00164001140211c00124470004966800664403100010077000001ac0210042000002140200237008001944f
  | 31 => 0x4010801000000052100120000000191a0011900002008402480f100840004012800100700004815400240001100000802100420004300003000050140001405140000084815400000b300840000001400000848360000000d008000007d100000006c000711005300000130026cc006c8401080000065014cf000ce00010040001940533c0033800188440000030c6700002230000084b0004e000040084b0004e11c00124402b800000820084b0004e10c5800057000590000f0084700049000040084014800100cb0009f0009e10046000432a4000004c00800018061b0001c4433c40010c001bc0001806120000004011800000c21900000002000001f4400011f000100400047802000b9008000100219c00008401280000000018406c4000004c008001ac0210042000434e8000000f008408e80000091008403e000000cd0085b0005e10052000000100216c001784022c00120008e448002386740067000134020008500840118000000e0084021000100460004010800
  | 32 => 0x401080100000005240012310042000470000747400470403100000002008a30080200002008000080211c001244000000000e80084b0000410042000401080010c5800c0011402100b400090000440013b008431600300045008401e800100420008a000891e400110001e0021d0001ec001800210000255b7001b60006b008401080037c00378401080010042000df000de1004200040108003440034043001b510c006d0000004f10000014000004f12055000002cc0210083000001944f000040085b0005e100520004836000100d9014001340200051008a20010c0004c00800010021000026840108001d0001ec000100212c00138401080015c0016400114020004c0084010800100460004300000100420008a000891e40011040108001004600040118001023b014430012232800008401080011c0001c00144021000024c4011800200000080001002100000400013402100920000041002100460005f000760004d008400013117c00000001340215c0016457000596840068040128001008400000130021004600000244020004c0080033402
  | 33 => 0x4010801000000052700126140020084850008484004800000802100920004012800100700004815400240001100000802100460000001405000070080001c0210070000003040211c00124404fc00100520000003c02388000088f0008e11c00124401dc00000001f4400011f0013e111bc001bb10046000002e402001ba3b86700002000fb008006e4ee19c00008003a00234c003484b0004e12c00138401080015800168000180610042000560005a00045008402d000000960084010800100bb0145f000760001100800114021004a00040150002c8002c4400009310000014000004438000008be0007d10000014001944f220000085b0005e10052000402040020000008001300212c001380001002388000088f0008e11c001250d000020004c008001300212c0013843000004f40000848000081005400125000440004c0084317000100004f000044111004a000002740210105000001300218c001984012800000dc110630006600045008401280016c001785b0005e000006908c0000200091008406e0000001000840248001000024c4011800
  | 34 => 0x1004200400000014ac004a924001231004a014000080228c020080000802000020084700049100000000013002100420004011800100460000013402100c5000481540000142008001340210083000431700326400260481540000085008401080022800224790004410042001c2001c10004c008401180010042000430000310046000401080010c0000c401180035400351c00004f6fc0013c001c8021740018440108000006b0085d0006110070000003040210097000004a40218c00198401280010052000003f00239400008b6000b53cc00110000180610042000470004910cf203c8a0008900006018401080010c9b0005f000760004d008001440210c5c00040000a10000013c400000510c5c00099000981205500043170001000024c400009a8fc0013c4b0004e00004008436f80015c00024000000211c00124404a00000004008005044410042000a8000021023e0000041c02100006f4680006a0023d00840108001a0001a840000af000aa0085f0007617c008f04010800698006944300000100920000014402100000440027402000001100013002
  | 35 => 0x401080100000005460014549c0049840000111004a000401c000120550009000044000020084000095000070080002402000090084012800000da0080011402101440004012800000110089f0009e000450084021000388000088f0008e11c001245000002714007104032c000004c0080070c0212c000100013002001430084b000040004c008d7000d615800168560005a10046000000006444c080084011800280001900013402100c5000002940210046000680006a00000008001340210053000430006f2e0002dc4700049100420005000002120e70008f0008e10042000002e4020000400863000661004a000401500000004008a40004410042000560005a00006018000100227c00278001140200004008f40004400000110560005a000f613c4000005000040085b0000a1007a000430006f120fd0000014402100001f04010800140000084300241000ad0084042800000001106c0007110053000e0000021b0001c4001884410053000630006618c00198003a0026a4006a04b0004e00004008002740210054000000481210000900401080011c0012440001a7
  | 36 => 0x1004200400000015300052d2b0012a72400048a30080200002008000080211c001244000000001c8110401180010081028400000a000000084036c001007000000528020010e0084025c0028800000400000000091008431700326400260481540010c5800dc7001c600051008400009a100460000000005100002684011800001490144000095398000005d00061174001840013002100420006e000730004c0086e000731004a0000036802100a700000130021b0001c44014c0010c000004012800000600084b0004e300002fc48000003740e008431600000045008990009800000008401180010000014680006a328000089c00002100000144700049000720085d0006110042000400000528948000404b00010000014470004910042000470004917400184401080000069018400000517e43000002080212c00138001140210054000000004400000008431600012c00138402b8000010b008401080011c00124740007b00060008433c8001d0001ec401080000060008680006a1a0001a840118006bc006b8006b44f100001b4400013300147008401080046c00110500000212242001ab00044
  | 37 => 0x10042004000000154400541460014511c0004c40128001007000048154002400011000008021004200000024020011502c4014c0010dd400c003a4020004d0084053c00100530000004c022c8002c40011402000621100013402100920009f0009e00045009d3001d21005400000000440004c00840108001580001800000440004c0084010800000001111a0011900045009d10006428000190402040020000008750007f101d0000750007f538000084036c00001cf008400009a1d0001ec001800212c0013800010020010e00840534000006513d2d000c315c00164001140200004008401480027c00278401180010ca90000013002000060186c0007110cf1000430006f00006018480000010046000003086400000009ce00006000450080013402390000184873400140000084839c0091c00190001ac021004200000730060000c0084020c000006513c401480000000008401080011c00124401180010dcb00000010020024613c002cc02100009145000002120d8000000007d100009100001002001ca1f46700002100003206c000711b0001c400130026cc006c840108000006911134000441007a000500000211c001244316000000450084700049
  | 38 => 0x100420040000001554005514c0014b12055000a30080200002008000080211c001244000000140000084032c0a100420000018002100ea0004012800001d80080018002100a7000b6000b5100fa00040108001004a000002740228948000404b00075c00758e50000210042000470004910000254001c8021740001c401080011c00124400009500072008401080011c001251d0011c100c40006e000731b8001cc001440210c5c0007e00087000510087e0008710c00000003a402100c900153000442f8001f44000000000f613c400000510053000001e00210042000d1000d016c001784014800100d9014001340228800430001300200004008400009a10042000740007b000040084b0004e10042000570005900045008001300210042000401180010c000004700007100fa000401280011c0001c001140210c5800000114021b8001cc40118000024800840108001000003400258021004200000134021007a000430006f2200000848000000004c0080001002100000004010800100b4000900004410c580000011402100420008a000891e40011040001d51004200043548001e400110740007b1d0001ec40000956dc006d8001ac02100420004700049000820084316000120550000001002100520004836000
  | 39 => 0x40108010000000559001585440054000008021004a000401c000120550009000044000020084316003140000084038c0000000008a300002101de0004055c0093000008b8000b70004d00867000022a0000084000000000450080013402774007704300003140000084839c00001db11040118000000002050000021212e00000000441004600050000021214000121001200004d008750007f1d4001fc401500000004008860009410054000860009412c001380001002100ea000003bc0211c001248a000891e400110001e00210042000000180600060008401dc00000fb008d3000d217c001d800134021004a000b2000b11000024c400000500000110e0000022f8001f440000050006513c880000216c0017840148001008100080000020004c0084b0004e0000400848558080004d008a8000021200002040148000000400840148001d4001fc0013002100460024b000020000e0384025c00000000084012800000820084b0004e10c9b00057000590004500840000a110000768002e84400006008001ac02000c10084700049000040084014800388000088f0008e11c00124007644492800008000100211c00124000007d000001f4004f8446f0006ec401180000249008481540010083000000100200045008402ec000004d0080011402
  | 40 => 0x4010801000000055d0015c55400550401c00028c020080000802000020084700049100000004316003000780084056c0010c0000c4300003001e6008001e00210c0000cc0000bf1004a000430000310c0000c0093844000ad008403e8001004a001e5001e412c0001043160030004500840108000004c00840108001b800024431600300045008401080011c00124001300210c5800000114024900048c40128001f80021c7e00087270000084000005235e3001e20000223400000004204f10000015e100002100f0000485680023c00238470004910077000001ac021004200040000000008500840118003540035063000661004a000003f0022d8002d4f30004400006018401080011c00124433c800228002240001806100420004326c0017c001d8001340200051008431700010000284000004f10000014401280010c0000057000090004d00840364050004d0087e00087100f9000001300210e4d0004010800000a5008401180010c5c001e00000210083000001944f000040085b0005e1008b000a400044001df11040108001004a0004011800100c50004815400100d9000001340210c5c000990009812055000401080010c5c00040000a612055000401080022800224401080022800224401080070800704001300210046000001140200096008402ec001007000000018021004a0004014800
  | 41 => 0x40108010000000561001605640056000008021004a000401c00012055000900004400002008401dc000015f0084b0000412c00010407ac00100770004b00004001b030c8c0000212c000104b0000410042000402b8000004d008a8000027a8007a400194051005200050000021008100080000021d400028401480014000008487a00010081000000100210052001270012623000008860009421800250430006f00006018001140210c001bcac000b000045008401080000006018430015e000f700800114022640026048154000008500840118000000800879000440007800840210000004c008d7000d61a0001a9100000210053000b8000b711c001244010800140000084839c00000040088f0008e10042000002e4020000400863000661004a000401500000004008a40004410042000560005a000060188c0000212c00138000100216c0002840128001004a0008600094000510084000093000040086700002100a70000013002000040084379c00000960084010800100000005f000000004d008470004910042000cc00002384000080013002000da0080011402000060084012800000040089f0009e000450090f0000200004008002ac4400045008e20000223c002390d0000223c002385000002714007104032c000004c008401c0001009700000018020004d00840128000024f0080013402
  | 42 => 0x401080100000005690016857400570401280028c02008000080200002008470004910000000002140210167000000140500005014000000200085008000140510042000430000300005014000140514000008002cc021004a00043000037c4007c040108000004d00843160030005100843170031f80002c001340210c5800c001140200051008407bc050004d0092b0012a10d2f0008d00000234000004b0004e1004200040001ee12c00138bd000bc10000404001ac02100420004b0004e100f8000401480027c00278001140210084000001300210046000470004910077000002440210000268e6598001b0001c4435940000060008c0000bf12000000dd0000210c58000001140210000014990009800000008401180010000014680006a328000089c00002100000144700049000720085d000611004200043000000016413c400000517c0002d6300002000fc0088d5880010054000f30004410000014439500000000008400009a100000140001002100970025300002000dc110000180218c0019800114021004a000487b4007b000008430000010c000244000000100db000401c0001004a0000043802100001f0a294800102510004300000100001f0401080010103000431700026400260431700026400260431600071c0071800144021000024c0013402000a500840128001004a0025000002100530004012800
  | 43 => 0x4010801000000056c0016b58400581f4008021004a000401c0001205500090000440000200840210000016a008401080010042000409780010c0000c402100010042000003a00212c000104010800100420004316003100b40008c0000212c00011f3001f2000fb008401280010054000860000c1004a00040148001005400040128005180051400010022b0002c000114022b0002c000114020006513c880200200062110001944f33c0033800188441004600000020020006513c00410020004d008a200000100000000024402100f90000002802120550000021402100920025d0004400045008740007b0000400840534004b40030c5700059000450084345000000040084014800000060189f0009e10046000432a4000004c00800018061b0001c4433c40010c001bc0001806120000004011800000c2190000000212c00138000100210042000001a40618c0003043000001005300000114029700000847000490025b0180001002100c9000439680096400112580000610000014002940210c5c00040108001004a000680006a100002bc002a802000450084395c0012c00138000100212c00028004544400051008003a4020004d008e10000210053002560004400045008001340212c0013800010023900011000000020004d008000100227c00278000100227c00278000100274c0074840150003d0001104012800100a70000000002538000084300255000600080043802
  | 44 => 0x40108010000000571001705a4005a0a30080200002008000080211c00124400000000091008405bc00000070080001c02002630084b00004000910080001c02100460000001405000070080001c02000c1008430000300164015f6001f510046000003f002270000088d588000016e00800134022700000800418025300052c40000052f4002f040001182f4002f0400010110042000401080010042000df000de1004200000130021004600040108001010500040128002c8002c400114020006211000134021009200000144021000002c001140210084000002740211c0012440310002f8001f4400000500078008d1000d016c0017840148000000400840364050004d008401080028800430001300200004008400009a10042000740007b000040084b0004e10042000570005900045008001300210042000401180010c00000005b44f10000014001ac0210042000680000d12c00138000100200060008400011810c001bc4898800100420004000005000ef008000100211c001244700007000690184029c0000004008e0000023ac000086c00071000621104014c001005200000010024480013c40001000000b02c401080010054000403a8001004a0004300009000600084700049100fa00040128000000013c400026111c00124401180010ced0004012800100001f0a252000100001f0a26340010000001d7001d63940000847000496780000a600000210053000430000010c000004b0004e1025f0004014c00
  | 45 => 0x40108010000000576001755b0005ac401280010070000481540024000110000080210092000005d0021004600040118001026e00000014051009200040118000004c0084010800100460004011800100c50004b0000410042001f9001f80004c0084014c0010c0000c000380210053000401280010c0000c4014c0054400540000180633c00338001884433c003380018844000b900867000020026d008009b0ee19c00008404a0000000a00800334020010700800000022d8002d440000001004200040128000009d00840150004c00003040001f700091008405cc001212e000001340222800224000180610077000d3000d217c001d8001340210000014401280043c00008b2000b11000024c400000500172110e0000022f8001f440000050006513c880000216c0017840148001008100080000020004c0084b0004e000040084010800000690184011800001090086c0000e000f613c400000510000000001884412c0013800114029ac000080005006100f00004000005120009a84800000100420000000002100001f0433c80010c00024740007b1004200000180020004d00840002691580016800458441004200050000029a0000080099c0228c000084b0000a1015700048558000004d008a80000210042000560005a0026611048002650004c00800010022a000009ce0004400045008e40004400045008002e84400006009dd001dc10c001bc489900010c0068c43001a2000600084b0004e000040084b0004e00004008004dc4f000780080018002
  | 46 => 0x1004200400000015e4005e1710017028c02008000080200002008470004910000000002740210177000000240200009008009d4021004200000274020000900840000950000700800024020000900800368020016d014001ac027ec007e8400009a000600084b000041000003c0018002001060084b0000400060009550015410042000df000de10042000df000de10042000401180010c00488401180010042000430027400051008400000b1004600040428001005300043408002e0002dc00188440004d00867000022a000008400000000000008470000d000621104024800000ad00800114021004a0008f0008e1004200000214023540035063000661004a0000001806000fc00843000152d8002d4f30004400006018401080010cf20008a0008900006018401080010c9b0005f000760004d008001440210c5c00040000a10000013c40000050006b00840108000004c00840118001d00003c40108000006901879000440007800840108000006513c401480010c000004010800000f7008001a40615c00164570005900009008009cc02100c900043000009c800110000100212c00028009c47d19c0000840000c81004a000009c0441740018440108000000d008431600010c001bc4056c0010c009bc0002c0b0007800800114021004a0004300000000720085d0006110042000570005910000284400018810c000004700049100fa00047000491019400040108001004a001e5001e412c00138001140212c001384b0004e100c6000004dc4f1000002c004204f100001b44010800100770004000000
  | 47 => 0x1004200400000015f0005ed76001751004a000401c0001205500090000440000200840002790017a008400000a10201000409e000000070084000000100009dc0072044100460004020400100000004036c00100420004011800800007fdfe000441000000000194050001004040000001005300000194051000047d590015800008008006e8ee19c00008006e4ee19c00008001300212c001380013002001430084b0004e10054000000000c0004c0080042c02000600080001002300002fc40108001004a000430000010c006b11b00044000ad008401e80010c001bc4800000100420000027402100ae000401480023000008990009800000008402100035c00358680006a440000084010800100530004b000162e0002dc4700049100420005000002000040088f0008e10042000002e4020000400863000661004a000401500000004008a40004410042000560005a0000601840118000011e008407f4000004c00800040100006b008401080011c00124401dc0019c0000840108000004d0084b0004e000040080000002100f8000401080016c001785b0005e1008b0004011800000ef0084b0004e000040084700049100007540002c0b1004200043548001e400110ca0000210042000006a8644e4000084011800000040084b0004e0015f0084b0004e10042000401dc001008b0008c0000212c0013800010021004600000308647f0000085b0005e290001100066c4412c00138000100212156000001340212276000001340233000008e1000027a8007a4001944f10052000004204f0006513c001e00210042000000300c10042000001a4440006b00800214021e400110001e002
  | 48 => 0x401080100000005800017f5e4005e0a30080200002008000080211c00124400000072400110405f8000000002c0002c0200288008401180000000110002b402a1c001104010800000090080002c02001151100002c02000e9008001ac020004c00a060020511c0012479000440007800840108001004200079000440007800800180021004200079000445740057040118001004200043001221004200043002861000026a850004f1000026840118000014913c008100210042000470000d100005f440a100010000a0c40000050000030c6700002230000084b0004e000040084b0004e11c00124402b800000820084b0004e15c001640003c0219c000084000000000b3008001340210d2f0009f0009e10046000432a40000091008e6598001b0001c4435940080c1400800180020000005cc0000bf12000000dd0000210c5800040000052640026000000021004600040000051a0001a8ca0000227000008400000511c00124001c8021740018440108000004c0084011800000510084000093100420004011800002820084815400000850084300122001290084012800a040013c400000510046000433b40000104008003b00217c001d85f000000000b0080013002100f0000001944f100001b448a0000001d9110401080043400008000100211c00124433c4009fc00008401080010d3a0000003c021027e000001944f10167000004204f0000d00800214020004d008430027d0027c13c400006d0004c008401080010e020005f0027b11c0012440108000013513c400006d00045008401280000045008401280010e7a00043000097c4007c040108000004d008401080010042000401dc000006b00840108000006b008401080010046000402100011c00124401dc00
  | 49 => 0x100420040000001608006057c0017b1004a000401c0001205500090000440000200847000490020b008401080011c0003040150001028c0000002402100420004700049100ae0004700049140000084032c0010054000401080010054000403a80010046000407f40082800824484b80011c00124401dc00000b9008670000211c00124401dc001000047c002e40211c0012561001600000a0080070c0212c001380050c0212c0013800000441580016800000440004c00840108001007a0005000002120fd0028b000440013b00879000440000601840108003440034043001b510c006d0000004f10000014000004f12055000002cc0210083000001944f16c00178401480010c008200000044000ad008402d0001004a00000010022880081c001300200004008402480000045008740007b0000400840534001004200056000184b40030c570005900045008434500000004008000180627c00278401180010ca90000013002000060186c0007110cf1000430006f000060184800000100460000030864000000084032c000004c0084015000494001110d000020004c008401180000045008402100012c00138401180044000008560005a0028a018001300200004008404140010046000630006618c0019800114021004a0004000093000f7008401080000069110001140210042000000340210c5c00040000a612055000000100210e8900080000020000400840000100000600840108000016a00840108001004600040210001004a0004b0004e10042000001a44410081000800000200004008630006612117001360000210042000001a4441008b0008c000021008b0008c00002000040084b0000a7cc007c8003ec021004a000001ac02000cd00800214021004600000038021004600000424020004c0080024402120550000021402
  | 50 => 0x4010801000000058400183600005fca30080200002008000080211c0012440000001205500040000001400000848360000000d00800a5002100005f4500000212055000002cc02120d800043160030000b0089c0000214000008000000200000008001300200051008000020c00045008481540000085008401180010c0000c48154000008500879000441004600048154005a4005a0400000b1004600000a4c4f10046000005244f10042000470004917400184401080011c00124400009500072008002080210c580000003c0211c00124404fc0011c001244010800000e8008d3000d212c001384b0004e10042000560005a000060184010800158001680011402100b40000025802100420005f00076000110084b0004e100420004700049100ae00000304020016e00840000052c8002c44000093100000140027402100c4000be0007d10000014001e002000720085d00019344003405b0005e100520000001002100d9014401080028800430001300200004008400009a10042000740007b000040084b0004e10042000570005900045008001300210042000401180010c0000000144021000024c000000211c001244317000100f9000001300210000a480024402a440013c001300210c000005d000611004200040000a1100000140041c020004c008680006a1a0001a840000af0000d00a9000044100f80000033402100420004022c0043c00008401180000004008002ac4400045008400006d000040084317000100004f000044111004a00000a3c021016f000001ac020000f0080024402000aa00800a384f0006b008401080000051008431700010000a34680006a00045008434e0000006b00840108000004d00843000000004d0084367c0010000400000000b7d8007d4401180058c0000840118001004600040210000004c00840118000004c0084011800100000004024800000450084021000
  | 51 => 0x4010801000000058500000608006044012800100700004815400240001100000802000450089000044002a000843160030000e008401e8001029f0029e0004410c5800c0011402100b4000001140210054000430000310c5800c401e80010c0000c4056c0010c0000c4032c0010054000401080083c0083840148000004500840210000004c0084b0000400045008402100011c001240013002000450096c0016b3d0000300013002100420000013002100420005000002120e70029d000641400000848a7000a6c00110401180010083000000100210052000483600000142008481540000008008401180035400351c00004f6fc0013c001c8021740018440108000006b0085d0006110070000003040210097000004a40218c0019840128000020d13c500000212055000002cc02100c50004014c0000006018b6000b54c00011000018061017300000134022280022400018061007700040118000001a068d3000d217c001d80013402100000150f000022c8002c4400009310000014005c84438000008be0007d10000014001944f220000085b0005e10052000402040020000008001300212c00138000100210054000f4000441007a000430006f120fd000000100200051008400009300062110402480015800168400009a12c001380001002000c21929a000022900011000068061010a00040002991b0001c46c00071000621104014c0011c00124004100210046000003b0020004d00843002980000f008400007c100420004040c0000069110400029700004008005044410042000e10000210046000005d002100460004000000100920004014c001004200040118000010900840150000000400800a58441b0001c4401480000004008401180000109008401280012c0013800010021004a000000100200116110401080015800031f9001f80004c00843000000004c008001300200091008406e00000010008404a0000004c00800a5444000510080027402100007dc0024402
  | 52 => 0x401080100000006140021300002009840018328c02008000080200002008470004910000000401c00011c0012440aa800100520000003c02002a9008470004910070000003040210052000e50000212c00010002080212c000100057c0212c00010001440200000008003a00284800844001340210000000002440210000268000000510210000002440212055000400009a1012c001710017011c000344000095000720084000095000720084316000000450086e0007310c58000001140211c00124001300200096008402ec0500011008001140210144000001140210046000001300235c00358560005a15800168401180000000191130200210046000a0000640004d0084031400000a500840118001a0001a8000000210042000431600000045008402d000000da008001800210042000b8000b711c001244010800000ad008401280023c00238401080000085008001300210042000d5000d418c0019840128000000601843000002d8002d4f30004400006018401080010cf20008a0008900006018401080010c9b0005f000760004d008001440210c5c00040000a10000013c4000005394000084700049000820084b0004e00045008400000510054002a800044100420000027402174001855300044000f613c40000051004200043a9c0011c0012440108000010b008004c8441d0001ec740007b100420000003c02122a600040414000004c00840118001004a0004b0004e10000040e400044002a500800134021004200000a9044100001f040108001400000843000090004c008405dc000004c00800a8c4400011008002740200060008001ac020004c008401180027000008400007c10042000740007b0004d00840002a20004c0084011800000aa008005b44f100001b4002a802100001b440108000006b0085d0000d7ec007e8400009a12c0013800010021012800040001bd1009200000144021000004400144021000024c40108001005400040002a1000621104024800
  | 53 => 0x1004200400000018680086440310036140000040128001007000048154002400011000008020004d0084815400002bc00800040021008300040aec00120d80000013402100c5000001340210c0000c000140510083000000140510167000000140510054000401e80010c0000c40118008600085c40128000006211000134021009200000000441004200056000060004d00840248000004500aba000440004d0097600175120000380076c4410046000000004410046000000100210052000750007f000040084014800122b90004020400100970004012800100520000052802102b8000000280210000254e600000174001845d000610004c00840108001b8001cc00130021b8001cc4012800000da0084029c000004c0086c00071100530004361800000720080001002100700000030402100db00040002b700216008c0000bf12000000dd03802100ae0008c0000226400260000000210084000402040020000008d7000d61a0001a91000002100420004b0004e00004008b8000b711c00124401080014000008000100223c002384010800000b9008000100218c00198401280010054000000100229000110401080015800168000180610c001bc487340010083000001944f10052000e400006ad800008470004919c000084085400ad400190470004910042000001a406200000080001002121170013600002100000004010800ad0001f4007287d19c000084000010000450080041c02102b30000013002000aa00ab20004f000110444700049100460004012800002b1008401080000000110000000210c580004b0000a10000268005e802102010004010800100540004000000100003204011800102b0000001300210c001bc0000044abc0000800ab87d1004a00000ab444101b10000013002100530004010800000691104014c0000069111390000210046000a00000e800007fdfe00044000f613c400006d0005100aac000440009d0084015000000120484015000aac001105000002001470091b00044100420000027402
  | 54 => 0x4010801000000061c0021b8500084c000080228c0200800008020000200847000491000000040128000004500840b20001004a0000004402002c700800114021004a00000368021004a0004b0000410042000002580210042000005a80210042000e500002000820084b000040004c00ac6002c50016e00840108001004a0000027402100420004700049000720085d000071004a00000274021012c00047000491004a001790017815c0003c40108000004c008401080011c001240013002100d901400134021f80021c40364050004d00800114020005100800294020001300800134021014f00000134021000002c000004446800464001140274400190a0000641008100080000021d4001fc40740001d4001fd4e00002100db0000073c0210000268740007b00060008000100210046000403d4050004d0084031400000e9008790004410046002c4000c315c001640011402000b3008434bc0027c00278401180010ca90000024402000510084317000399660006c0007110d6500203000020000013c4000005300002fc480000037400008431600010000014990009800000008401180010000014680006a328000089c00002100000144700049000720085d00061100420004b0004e00045008002580210042000001340211c0001c430006f122c300043002c2000ad0086e000731215a000001ac0210042000431700010000014001140210d3800090000440013b008500000222800224401080010d52000790001110052000404280000051008400000010053000560005a1004200048002c10004c008a80000210046002c000002100420004700049100460004372c00000040080002c0bafc00110405f8000005100850000020001300abe00044000ad00879000440004c00800144021000024c4b0004e10042000470004910ebd000401080032800008401080000051008400009300060008001ac0210042000001800210042000434e8000004c0086e0000f81800814470004910042000001a444100540004700049100004cc0051c0210042000008100211c0012443160001007a000470004919c000084000000
  | 55 => 0x10042004000000187c0087a1a00219100c400040128001007000048154002400011000008027d000008401c000002d700800048021009700040b5800100520000000002100db0000043802000050140001c02100970000001c021016f0000001c0210c0000c4020c00000650144000095b5400b504014c0019c00008a800002102150005000002120e7000401180000000020a800002102d30000013402120e7000a8000025f0005ec5b0001014000008402040014000008487a000100810004012800218002504012800100520004015000100a70004014c001004a00000760021004a002d20000c1004200047000494740047040310001b8001cc6e000730005100843170001f80021c00144021f80021c43b4400000e9008403240054c00110be0007d1000000040000050004c0084012800000da008403a80011c001240013002344003405b0005e10052000402d00000004008a2002070004c00800010021009200040150000000400800114021d0001ec000100210ed000040108001580016800018064b40030c570005900045008434500000004008000180627c00278401180010ca90000013002000060186c0007110cf1000430006f00006018480000010046000003086400000008001944f100520004025c00002cf0084012800120000204b0004e000450084b0004e100ae000750007f000450084011800002ce0080001002002cd01840148000000400847000491013f000431600023c0023800000020000400847000120004d0080042c0210054000004c84400051008001800217400184500000215c0016440000a110c00000001300210ecc00088000021200000000130020000400840000001004200047000490020b008401500010c58000401e80011c00124402b80011c001244032c001005400125000440006513c88000021221d00000010024340000843b2c004f40000840150004940011040000c81004600000478021000032000478020000400840002ca1d4000420a002091212e000001ac02100420000000002120d800134000441007a00050000021007a000483f400000040080020802120550004300208002c9110002b402
  | 56 => 0x100420040000001884008821c0021b00002008a30080200002008000080211c00124400000010c0000c0013402102e90004014c000001300800ba0020004d0084014c0010dd400c003a40210053000401080010046000002940210046000005d002100460004b000040009600840108000013e112e7002e600060008430000310c0000c002b40210c5800c00114020004c00840108001b8000244300003000ad00840128000004500843002e5600005fc5f0001110c58000001440210c58000001140200051008003f002236e400000b8c020004d0089c00002000000080005402002e200840778002a000008470000d1400000848500004840048000134021d4001fc750007f100540000001002218002504015000218002500001002100ea000003bc0211c001248a000891e400110001e002000060184020400002e10084036c00b800000848154001000024cd3000d217c001d80013402000c100840000052c8002c44000093100000140027402270000084000005100c4000be0007d100000140001002000720085d0006110042000d1000d016c00178401480000004008403640510042000a20010c0004c00800010021000026840108001d0001ec000100212c00138401080015c0016400114020004c0084010800100460004300000100420000013402000a500840118007800000857000090006513c40148000000013c002cc021f80021c40148000004c00840118001000001440108000004d00840000051205500000508020000400899000981004600043170001000001448154001004a00040002df002de00840108001005400040000c8000c2190431600016c00178a40004412c0013800010021000024c000100210c9b00057000590004500840000a110000768002e8440000600800034021200000040002ddb70000080001002000150084815400000b3008481540000051008000000211c00124401080010c9b000001140210000b6c431700000004008436f8000000000847000491e400110001300210046000790004410046000400013c002da1107e000110000083000114021004600000b64021007a000430006f000450084700049000820084316000000820080011402102d80004020c00000450084b0004e10042000402b800
  | 57 => 0x10042004000000188c0088a1f0021e1004a014401280010070000481540024000110000080212c000104012800002f70080005002100a700040bd8001004a0000018002100ea0000018002000070080002402100a70000002402101770000002402000650144025c00002f50084010800bd000bcc40002f212c000104b00004100ae00040148001008100080000021d4000284b00004100ae000a800002100520004b0004e608006046300012000040084015000000040084014800100540004014c00000450084014c001004a000430006f100c900043002f1102f00004014c00001e600843002ef122ee00043160000004500924001231004a0007e000871f80021c9c00002100000148d78c00788000088d0000010000015e100002100f0000485680023c002384700049100770004010800000510084014c00000e9008430015e00045008f4000443540035063000661004a000403140000006018b6000b54c000110000180610173000430006f000060180013402228002240001806100000144011800000c2191fc0000234c003485f000760004d008400000543c00008b2000b11000024c400000500172110e0000022f8001f440000050006513c880000216c0017840148001008100080000020004c0084b0004e00004008003ec021004a0004029c000004c0084379c0016c0002840108000004d008401080015800168402d000218002500013402100f900000130020000001800000021004a0000000006000450084051000100bb0149f0009e0004c0080001002000ab01800050020000000890000441007a0005000002000c7008790004410042000000100217c00bb447000490013513c400006d3cc0011040002ec000040085b0005e1008b000a400044001df11040108001004a000401180015c00164001140224000110430006f102eb0004020c0000045008402d0000004500840150001007a000430006f120fd000002e402000040084022c00002ea1100001002100001b400010021007a000430006f120fd0004700049100cb000001300211c00124001300200141110401080021800048401080083c0083840148000004c0084011800000820084b0004e10052000481540010083000000100210083000401480000006008002580210070000008344f14000008002cc02
  | 58 => 0x401080100000007070030688400880a30080200002008000080211c00124400000000005014a3000021030500040000000001500800c1002000000084038c00898000084055c001004600040000150022400840000150017a008400017d100420000029402100460005000002c0c00c087900044c04000170000005000b300800134020005100843170031f80002c00bfc05000b300843000030004d008005904f6100060c6800013102250149c00002102250140013402270000080018002100004600018002001060084b0004e000ef0084b0004e000170080018002101eb0004b0004e0000f008000100210052001270012623000008860009421800250430006f00006018001140210c001bcac000b000045008000180610c00578003dc0200045008990009812055000002140200008008401500000060008403a80012c00138408400011c00124d7000d61a0001aafe00002000da00840108002e0002dc470004910042000002b40212c0013840108001004a0008f0008e1004200000018060004c008401080010e0206cd5000d418c0019840128000000601843000002d8002d4f30004400006018401080010cf20008a0008900006018401080010c9b0005f000760004d008001440210c5c00040000a10000013c400000510046001630000200224008400009a000040085f0000b001290084012800000720085d00061000c10088d588001004a00000144021000024c401080011c0001c401180010efd000ca0000210042000470000710070000005280228800bf04000095100000144010800101030004014c0010d8600047000490008200843160001007a00047000492000000840bec1618c001984845c0010042000001a44411c0012400be844100000005f000000004d008470004910042000cc00002384000080003c0216c00178401480011c001244b0004e000060080005c0210070000003040210103000e500002000820084b0004e00045008401180010000be4001340210042000400007c0006911040002f8000820084b0004e0004500848154000005100840000931205500040000931004200050000022340004c003a002848008440013402100f9000001300210083000001944f0004d008001140200096008402ec000009600800134021004a0004025c000004d008401080010c58000402d000
  | 59 => 0x100420040000001c6c00c6a23002221004a000401c00012055000900004400002008401080010c0000c00c64021e4001100005802100c900040c600010053000434080300078008430000300078008000240200317058403240000000058405f80000000110003ec02100a7000001300210c5800f160031511c00124560000615800018402d0001004a0004015000218000304010800100b40004b000041004a0004010800614000006c0001410c001bc401280010c001bc400000000062110400000010053000001944f100f0000001944f100770004000314c4c00008000004f10052000407bc050004d0092b0012a10d2f0008d0000023400c484b0004e1004200040001ee12c00138bd000bc10000404401080012c00138403e000100520009f0009e000450084021000100460009c00002100e300226000020006513c001340212311000e6c40001b0001c44361800100db0000085802300002fc480000037400008402b8000006513c880000223000008990009800000008401080010081000800000235c00358680006a44000008401080012c0013800010022e0002dc4700049100420005000002000040088f0008e10042000002e4020000400863000661004a000401500000004008a40004410042000560005a00006018001300210c00c3c4032400c3800110400000518c000304011800c340000840118000000019040314000004500800c30021005400130000442200000848874080004c008000100210f0b0013d000021200002000134021014f000b2000b164000110e400006000000080005802000600080001002120550004020c000000400800208021205500043170001a0001a800114020006b00840108001230a0004010800000dc110000180218c0019800114021004a000487b4007b000008430000010c00024400001017c001d8001340212055000001944f1004a0004025c000004d00840314000004d008430006f10083000001944f100520000013002000dc1104012800c2400008e40004410042000007304410083000001944f10052000001140210054000f40004400045008f400044c200000843160002b00005040118008600085c40128000005100840000930009600840108001004a000401c0001009700000018021009700040128003840000800294021004a000001c802000040080030402
  | _ => 0

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan

variable {v w r s : Vec} {D : ℤ}

/-- If two short dual vectors annihilate a primitive representative,
their exterior product is an integer multiple of that representative. -/
lemma normal_multiple (p : 0 < N v) (g : Lane.Clean v)
    (hr : dot r v = 0) (hs : dot s v = 0) : ∃ k, cross r s = sm k v := by
  let u := cross r s
  have a : u.y*v.z-u.z*v.y=0 := by
    simp only [u,cross,dot] at *
    linear_combination s.x*hr - r.x*hs
  have b : u.z*v.x-u.x*v.z=0 := by
    simp only [u,cross,dot] at *
    linear_combination s.y*hr - r.y*hs
  have c : u.x*v.y-u.y*v.x=0 := by
    simp only [u,cross,dot] at *
    linear_combination s.z*hr - r.z*hs
  have x : dot u v * v.x = N v * u.x := by
    simp only [N,dot]
    linear_combination v.z*b - v.y*c
  have y : dot u v * v.y = N v * u.y := by
    simp only [N,dot]
    linear_combination v.x*c - v.z*a
  have z : dot u v * v.z = N v * u.z := by
    simp only [N,dot]
    linear_combination v.y*a - v.x*b
  obtain ⟨k,h⟩ := Ham.clean_dvd (n:=N v) (a:=dot u v) g p
    ⟨_,x⟩ ⟨_,y⟩ ⟨_,z⟩
  rw [h,mul_assoc] at x y z
  refine ⟨k,?_⟩
  change u = sm k v
  have eq (w : Vec) : w = ⟨w.x,w.y,w.z⟩ := rfl
  rw [eq u]
  simp only [sm,Vec.mk.injEq]
  exact ⟨mul_left_cancel₀ p.ne' x.symm,
    mul_left_cancel₀ p.ne' y.symm, mul_left_cancel₀ p.ne' z.symm⟩

def content (w : Vec) : ℤ := Int.gcd (Int.gcd w.x w.y) w.z

lemma content_sq (p : 0 < N v) (g : Lane.Clean v) (k : ℤ) :
    (content (sm k v))^2 = k^2 := by
  let w := sm k v
  let d := content w
  have l : d ∣ (Int.gcd w.x w.y : ℤ) := Int.gcd_dvd_left _ _
  have a : d ∣ k := Ham.clean_dvd g p (l.trans (Int.gcd_dvd_left _ _))
    (l.trans (Int.gcd_dvd_right _ _)) (Int.gcd_dvd_right _ _)
  have b : k ∣ d := Int.dvd_coe_gcd
    (Int.dvd_coe_gcd (dvd_mul_right k v.x) (dvd_mul_right k v.y)) (dvd_mul_right k v.z)
  have h : d.natAbs = k.natAbs := Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr a) (Int.natAbs_dvd_natAbs.mpr b)
  change d^2=k^2
  rcases (by omega : d=k ∨ d= -k) with e|e
  · rw [e]
  · rw [e]; ring

def rayNorm (w : Vec) := N w / (content w)^2

lemma ray_norm (p : 0 < N v) (g : Lane.Clean v)
    (hr : dot r v = 0) (hs : dot s v = 0) (nz : 0 < N (cross r s)) :
    rayNorm (cross r s) = N v := by
  obtain ⟨k,e⟩ := normal_multiple p g hr hs
  have kn : k ≠ 0 := by
    intro t
    simp [e,t,N,dot,sm] at nz
  have t : N (sm k v) = k^2*N v := by
    simp only [N,dot,sm]
    ring
  rw [rayNorm,e,content_sq p g,t,Int.mul_ediv_cancel_left _ (pow_ne_zero _ kn)]

def cutoff : ℤ := 3^30
def modulus : ℤ := 3^60

def centered (a : ℤ) := (a+modulus/2)%modulus-modulus/2
def dual (w : Vec) (k : ℕ) : Vec :=
  ⟨centered (k*w.x),centered (k*w.y),centered (k*w.z)⟩

lemma centered_mod (a : ℤ) : Int.ModEq modulus (centered a) a := by
  have h : Int.ModEq modulus ((a+modulus/2)%modulus) (a+modulus/2) := by
    unfold Int.ModEq
    rw [Int.emod_emod]
  simpa only [centered,add_sub_cancel_right] using h.sub (Int.ModEq.refl (modulus/2))

lemma dual_div (k : ℕ) (j : modulus ∣ dot w v) : modulus ∣ dot (dual w k) v := by
  have f (x y : ℤ) := (centered_mod (k*x)).mul (Int.ModEq.refl y)
  have a : Int.ModEq modulus (dot (dual w k) v) (k*dot w v) := by
    simp only [dot,dual,mul_add,← mul_assoc]
    exact ((f _ _).add (f _ _)).add (f _ _)
  exact Int.modEq_zero_iff_dvd.mp (a.trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right j _)))

lemma short_zero (h : Frame D v) (e : D < cutoff)
    (p : modulus ∣ dot r v) (s : N r * cutoff < modulus^2) : dot r v = 0 := by
  have b := norm_nonneg (cross r v)
  rw [cross_sq,h.1] at b
  have x : (dot r v)^2 < modulus^2 :=
    lt_of_le_of_lt (by linarith only [b] : (dot r v)^2 ≤ N r * D)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left e.le (norm_nonneg r)) s)
  exact sq_eq_zero_iff.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (sq_nonneg _) x
    (pow_dvd_pow_of_dvd p 2))

def harmless (d : ℤ) : Prop := d%12 ≠ 2 ∨ cutoff ≤ d ∨ d=2 ∨ d=50 ∨ d=1337138

instance (d : ℤ) : Decidable (harmless d) := by unfold harmless; infer_instance

lemma harmless_good (h : harmless D) (r : D%12=2) (m : D < cutoff) : Good D := by
  rcases h with h | h | rfl | rfl | rfl
  · contradiction
  · exact (m.not_ge h).elim
  · exact ⟨0,0,0,by decide,by decide⟩
  · exact ⟨0,2,0,by decide,by decide⟩
  · exact ⟨101,326,1,by decide,by decide⟩

def shortCheck (c q : ℕ) : Bool :=
  let w := axis 60 c
  let r := dual w (q % 2^96)
  let s := dual w (q / 2^96)
  decide (N r * cutoff < modulus^2 ∧ N s * cutoff < modulus^2 ∧
    0 < N (cross r s) ∧ harmless (rayNorm (cross r s)))

lemma shortCheck_good (h : Frame D v) (g : Lane.Clean v)
    (p : 0 < D) (r : D%12=2) (m : D < cutoff)
    {q : ℕ} (ok : shortCheck (code v 60) q) : Good D := by
  simp only [shortCheck,decide_eq_true_iff] at ok
  obtain ⟨a,b,c,t⟩ := ok
  have u : modulus ∣ dot (axis 60 (code v 60)) v := axis_div h _
  have x := short_zero h m (dual_div _ u) a
  have y := short_zero h m (dual_div _ u) b
  rw [ray_norm (h.1.symm ▸ p) g x y c,h.1] at t
  exact harmless_good t r m

end PolygonalWalk

namespace PolygonalWalk

/-- Short dual multipliers, two per surviving minimal prefix.
The multipliers were found by three-dimensional lattice reduction.
Only divisibility, shortness and the resulting line norm matter. -/
def duals : ℕ → ℕ
  | 0 => 0x39cd6948b2f4e6590580c2f137185251babedcfbeb1cf9f275468e69048f4b07b1a2ae7d6f3c912ac17da038a76187a46cad06be8e71564a0891078f0c6ca8c7a44721ae6f0d28533cd88b585a6b24bc01032384613fb6a12a990b6832fa565a72b1df213f28cf3d4d0177fb53d86376761f9559067da8c52a370e183d677cf9a32253e22d856635209a51edbb4868a8036d54642d15a109d2d5588d465e0a831a0979934cd344b0425583baa251923097d3267f3f0d854188469149254b9b0285443552948ad725f1e4edf71aafb3b8777e868a416f49705212832acbc4e88556d1567375ef74c13c8a24bedbe7698307c36803cff60cba3364ecf9221609618065577769917fde0e7cad1b6dc3a09bf2bacc42601ecf86f595c7fadb744730
  | 1 => 0x6080f33dd05d48c6611d9d9a36174845590a8533b605e9454a0d048ad3001d34a7c2a5234f795eeada3279bd7df85d607f65fba5c9cef2f9b8a5df895a221d728ce7bdcb3e135b716a9ab6fc96fbfef14ed9023e0282c27bf856e91402a0a1d737b1cf28a06ff174a3d0cea26c50ef296747e852b48d082c760905c15a45e4d56805072710b6e1eea6ce51ddfd59d76533bf5c0b1afc871dcac1895f86b60547cea3bddd5b5b328d05702ac61169dbec4611c9bc0ef3b36721c380dffdad5e3403ea6c980950260e8ab51b157f5bcaeebd532b1109514ea80ff4572d2cb4a7a7890694990547220f1dc99f54c0bd24e97fb907f2b167fd7af9c76bfc2be5de612a1909062ff88361192b0b42e6b985602d5f603663a961f0ba5a405a7e3bd22d
  | 2 => 0x63a7418ecfe1f499b3dd987024dd56648943917d2ce1dfeb4feb728ea75f79697f736a3e74cb5ab999724e0d58644629076d81403a3a786f7a04e7ab6691968b0988528647206eba866ac99544c7352dcff6a38c8796345c5568f01a1afc4ca41af8d69f1d2be5e409aa228c613deb6a60ce3d179408cdbb2744b7cbc4d246a766193f3a4da805d7a79aa8e716e7f1d57deea5d4b599f3a74704ce801a6507c06dcb24b849658e2f7bae83df5c76cb250d7daed2039a7025241bf0d9f2a357cb707cfaf9899b035ea9d5e5284c306135e3d391fd46591c9e553d463c9b57e4028186135140664c9b3c463301660d01725f5765d1acb94b4fb9e9597b1203c05688a3b0912f31fcfe4eb1d5885a22454e81c8aa8e4645fea6ecd13910c5ec59cf
  | 3 => 0x33b742b592b1606f2cfb1fb37afb9833c34df043e84f08022aa8f791f028f3191a3180563d7d624a7e4f25691d9af2d6e401931037118a963d7f85b279a1a837a22b60dc1055c0c7727991de5f07a5c52a0448b0d74c9b6e29a8c5e0f70c9e44fef621ea175d2a96e75c72131bcee79667fdb4f01b7d214252fa437f2bfea91d52423ca4916dd1f147dc6ab78c494e53a95361429af1e543ab159c64a5cf28e4dda0e1ab76dd409152904ebc588a545e3a80ad451b84526435db72775058e3946cad589d04fa5d290c7afe20f08011afa6821ab39000a1e497deac72570626a98b74dd63efb361ef6b14c337b0aacf7709f548851756cfc69ad388c64c5ee4a0f3d3b52e4a66a933466383d9a4d7e071b56d77f888d72cc2595b840d256eca0
  | 4 => 0x7599bd7ceaf8f5445134b8344333ba6f6cff6501802476571be4cf6fb74ae0c40165359c1b15fdf8003dd5a0bcce371a18f4504950145f3b727e85794290c8530989c53afe73742b63a574572f06aa3dbbb3341d63d96ed862ef0e00a8a0545c4d80e40cdbb6db5219d6e67e0889e46f74d729377e1a1038469a96b25ef6834fb52f6231420eb0760d67b13468c526650c4ec5626ba667e03c6ff389274e78beab2284e64aee6bae060c1e75da53fc986e6a5d2462dbc8bff3711bc414cbd47b81c1653d75beaa8f3c616a9b5f922167ae1433d1863223e32a25c4b961ac34028a7727c7579141c830bbac631eee9baa3b4bc74803f792d7f688a365264a05898c930fefa180ec573d7e53c521e1aad3e46151903e73065993c19247ef7f8c6a
  | 5 => 0x6ea776ee5747b32a3523b2786bec2b07997f932914d1a6b1cf0e0aa19d8f012d2d385dc5307b03ba295f1acb349f7363eeaf51a15cbc7fa85d552b9630129977b604930be632e3b0a9026a604530cf8ed3a3b8706b80a6e780502c78c1e242e81c384f4512240c523351e1d03242660c839e9e1fe677d057e5751b0a7528bd2b85e2ccd4e660cc8ee4f1f747070b740004a33cfa3c8c41e3cdc87fd70e77021591635b6d6f0906409e537bfbd5d10b2b476690c6e019dcb6aaa7e9aba6bfdee39e31b3274a4e2d966f0aaf22892ad8efde26f0831c093713a46d2d7ca4bd4ed0488d5cb56c2104be581ea82d9253cc0697c1b89abc4d1a6365257d57dab31ab47cf7e48ec3c10cb2603cb17a168645e9d46348022e8cd7be71ae3f8c368704e
  | 6 => 0x69612a982fa9c19598ac8963749a8a8e9a41cb94fefd120f490cf7f1afe5765bfa456f706582bcbe174fa983b6e161552248fecaf523b7cb9ed3ac5430916cfe008cb4a04fd11e0143b4ea5dc6874257e31904ff80081499bb791d5c292e14c56f42eced09e5406e9e1253da8470905d3adfbfdbaf06f8bb6cbce0e9d065ac05b9ca430c056f384a1234120a5bf42d4f7f0f0ab2ccb5c163644f09de6b2a7f54c3dcb0b67e74d4c85e146c2abe0eb3db9c6ec5cd57596457a938a9ad9ad4a69e65917ff153c41c9b48e1e4802d80cd99fe9bbefd67e161bf53b66d5539a71dd327f1d1280290c070d28d11a78fbf47512ea268982609e4f78c565ff65c701eaa6f9ed8643d93329d7af62a46fd2f78fd96da49f84ab18bd7d56cbacc8d003b80
  | 7 => 0x1e24a100f1ce86c90726137554004775f55253d168b90a9831066c25a6517dc56810cbb174751f99237938bd784ccbc434b36e6583e3eaea246ef54a24dabb0961afc1309ee075637b5cb8db77237d3a20ec37495dbfd0b276a35ff011471d3982be35ec1b0bb9f86437a92486b64d1589b53d2184d1d7cd4ebf9a626ace5135a32fa397534f539b0c21b9165a11f61f4947ee7d72ed1e0a223e002e2866335132bf53ca48f738e228742969d030851ddfc847fd1dd4bbe49a84251fcebe0a1e7a4e95c8f302575e998e8cee48f3ab22249eab3f7924390c712a052c19f3f00a22bb0c5054d98b815c7135bd213688da47297b3e044fc61419e4ee691a2558af799c484b5e31d9686d6591adfcd13e184286e3e229107d7582f5899281d09686
  | 8 => 0x5cdb4d56c2f658d3928e1a9f3bdead369de83ede5b8883a83a45fa885a172e552e073d3e771238d3b43c493197044eae5eb8782744c42fa8f23f59031edc5ae3c043885fde39c42b153bca5714452fa3923768936c26304c5765e320905ffb843725c12a60474fcb0abb042f359e6f3e7ea61150555cba9d57f8201fe559c1ac99b8745f732130736a666cc521facc2b3ebd0bf1ac610a6cc491411857e0628368d6634d686195f43055125c04fa3871cad7c0796ab4b33626fd9c25fc457cc93b66fa199ef54e4845afdff61b21831e58c1408f8192a9ac41932989bcdfe75c919aa4e527292e93cbb7d802610e84584de380b9d36153fe963c5f28198ea8d601b18130ea00ac3168e0cf91c49f76ff549a4ff6531e972b7bc6747d6618d7f2
  | 9 => 0x110848a875139cd5b1627a8f3a51f05dfbef7c5eff1a62711e0cd5d8c9a99e2b0d3fdfc62dfe63299296c4b23bbf48cb33ad85bc18a09b82d007f36a5c9177a0e5a890a939b0f57a47925e99e42a9c4ca105ead44f287f382dc844a4e2643f7756cb38a818a41472d190db5d4003f7fe15c5e38d37aac1546a6e04aa9a0ded736d37470212847ab165aa95a14cfa38254821ad07a8fb98e88949f7c63ada0aef1affcf6accda08382729cb71464608205b06d580083a7b065b8073307696bca14441829792cb2b496ed2735d1203392908a3b59b21db5f9864c53a530c127193359a5fec1299a21534e520720f7aedf93ec13650a89842e8b3f022f404285a5204eafec5760610714ff59b0e8d9e3499218270785241cae284d4c697c19a48b0
  | 10 => 0x15fa2248329ca6f2e942adf91a5cb8c90e469fdef2bc06c837afde61922d4c92a0867b60414316c7c004f15301fa7e972a38637fe4a21aaad79ec6bf3afd8501fab068aaf98b7b1520aca9297a98d17a6d33c9a322bfdf9e6139f7ea9c296a9a629c49d1b4651f9d19c4dc76862944290520861d9df26a9661627c959a36e2b83fbb8b604328da3af09b6c3043aeadca563999479590d0557bdd45c67debb6c44e493c14392632d96aa9e3619a4ca3bd8816732767f070377f9c1a543c57c0431f8d5d41a4f1c0fa90137c67728da75dca37d1a4586211c53773ae107b2f1540455489211245cd82e178b8a15d7d024616f07071f674db9f735028054d94345e83b8a0e166f9ffeb3eca421cbdff0dfdd061263f3e44bae4f02a7583b2b58e07
  | 11 => 0x2d4a4ba1f9d01ceedc3cde5f50f8099e1dea0bf3700c0e78734a0cf6b4f92f35c732bbba26c1d7144cd06598bd4500145238720245b31c6049bbb9a014ced636eb7df8d8f4d5dc7738e13512511f754f26c53eca02a25afb359a4ca027b92a6545b9b4bfb4cc61e2196f582d661da6a448fc4070a8b287275ddfa04d400f2cf60b54a4dd673c6ae897ea4cb029c1104811e0282060190c0f726b0024064f7e9374285b4fb844ca3f43a6db1f43651a9caf0f621b7e757b90235f61bfbc95e650299f69e89daa73b9fd874c31289549bbfbfccc6d7e7df1082f47b5d7123832f923835ebe66cce34ae8b0b2b8521ede657e8ddc8c8ef278bd273e91327c0e14e1dde8fec9abdf6f5f7c8e41f3a31cd96b2e6b976244eedff92a8339e795c971e9
  | 12 => 0xcf4df798691b3659197cf5a3377cf8de05e36226d518a920a5b5331e4d33439d57ee80a0eb50053f34bbad98f22a8ba2f95bfac3479dd755a00654c0ed08b3a2c083b6cc7667257507c8b90c667a08d55c92a878607220e3d62207f9930387f539a3935d4c98421fa218d582e36550eaf5333a7db73bf4232278a6aab95375da394b3e0434842fda9bd9cad24abe64157b6573f160842bd33b885c138012d61deec034433c3a4607aaa6c4111acdf411f49b90e42329bb05cadaf31aa11a69f15a1733e813ea06f9d8545c7377711c7c63d76cc656134451aff2b9f5a828620b04543f183a248ed0d35f3ec6f1a6e643c9ace774a0e3fd5f4701c185310e7a81fe9aaf0853516f96845046da734bd44b598ed53215f8b97eca9b66ead16a694
  | 13 => 0x3a63beebf8915cc73dce78be6a6c4a44eacc2f05e13e736c465c27b56023b50be8ae07b010e71581c373f595f6ba94d508211420e3ac4e84a95bd2857eb15158d5b181b58775a4b12fde121ef817e035118a9e4e11ea05c0d088c3c673fd07a524649d5920727c02ea98518672a59463b58302a70392424533d765e78710eb95db7619ac41d16322c81f0e1fb35e08101acb6bdf46eaff0c04eb5584637192e07b94b60dec0ad3262f2605dcaf9109f613dc603b1d4aea4f63a6b1efa84998db864ded4ea6a807d7b4d74eca18eb75fc5cb525ba82a26ad71ad19bc4a86f74cea582042b3005fe8d5fb4fe63eccc0af42ccd4b8609a8dce4e60f5bee2cc00646a4a9afcef098fe3e2f02dcc367ed72ed4ab82feb7c4dd2d66f3aadf1dd168647
  | 14 => 0x7652ad4a021bfbd2961f946581ab616f01bab27bbe340f9b1604f641c5ae5390ca591b5d386837d9ac6d56a9a78823fc216c03807c2762068d2dbd6e6e2863be11bdd878a65e2ec654684a52ba416f48a7f3a15e7536d57479fc609668954eca1354e96ecccc4e6159f6d11a13969e0ce4cd51068f7e834171dbf72297a51459dcff85aa00a3bc764e44ba39015325e96f1020ed493bc8b7f6120b71457333f0d4a5d092f3d0229744b2b84e77163f4b92055ac11075e89e20a3ad46edcdc57b8753aee0e73688525061cb4f8286cfefac2c8133a047114c50f5167a0e5bbd76a4ac6ea67c7979e228f6719906e0dfde0b9be3cec51922d2363945ae3e19429d0dea209c9bd274a913c6aa3330c70cc9f0a0ec744a07ecb1083c7d7fe5bed6dd
  | 15 => 0x7d80f3d06f58e0f087099a8527b08be10ce6a8d493a29287635f577a75bfe27d2bde0891174bc6bef8580be4f02108cf773c28d66a513309de83c14f73e6179054644bd9925802fc88f5fed334ef818ea865e5fa6a46499693d87327b2eb34bf15928ede091f593cfa7986883b406578e2e7d1c98b8af3034a0ca8f1fa28a65441d0984d53aa3d8cda5ad9800caac8fe4078ee83fc0b38ca892c548a6e75c0b969add1a79f9637e559fd2ff9da5c1f2e21b209920c03b6beb54c8e1c4a62980961614d05c4c3fdc3e63a7ccd48a1302da7b971058d4a78a728e4956c4f9d72c1dacdd2e3084b3188b3c49ffa10db81a77801fc00d5032719a75e3bb809e091896dad5fa3847291a50dc9e24a3c8b4cadf1b905653203aff132af8252acd2b012
  | 16 => 0x1e24115af8312e1c417202f486881aa3eb2c300caacad3913b5f2716ce214d5823439820641d1902bea336a20ae14ef451644eb7ae88346cc856bd228ba638b2c8bf13af2c46f00591ed1f8501a622c4655ad1539b10f374c2854084fbd4ad64d80ccefe4ff0fa5a48390d013de1b0753f47a398644aa1338ac766b0b3c1b880049bb9156cc793966e1a5829722618f70400696c1cd28b7753ae84515cd5028b844750bfaa97aaf0dd99e10cf295139b593d8c784e979b8f334bf13475e68cf584550c4cd9d271ad57eaf5e1c0c3af23ad152c46570fa51001117f66d1d7f2d69f0ab5e0942947b6af3ba0dd9317d6016af0509aab391a3b71ddb3a7578e0f374fd4d54d79f82b57719bda44ab9bd135f1f25790c79f423a79bf7b16608e394
  | 17 => 0x793e8b78db863db08e4df303368ab1c93d79d2490757b8f43ba62b4947cadf88bf25c551274dc9aa0e1d7d91b049003a827f1f66531d51931dd0827d88ba7cbd604919a1d7b154375504b9896fb520b338ae16ff6bcac0b24d0de7d1a6249e6d55c3f56d68d477ef9abcb8334293e4e1d675042c3efcdc590d92706a2f76d31b43db9e1b53c78fc527d85f50683c6e8865328f565709b7aa272f83fd4385a2379123ef14ed6e758b60840bda92a0ccc4f431a3da35b93a47f604a670e6121ea72a5216e597182dc73afdfae04452575cb8e68eeb2663e441879ddcb1e6e16135f8bc9b7532e5402c54b2be509b96fff22709894f4e4eb1e648ed967c547d312b288576b277ccab7181bd1c48e87dfe2ec8c9c4ee7465793950796332250e9216
  | 18 => 0x5eaea999e6c0f9a94d0e8c6540631947a1e32cbc64fabea92fc9c00fa05f60594808c3f923a3252cc1fe2e4d7ca218393d0e6a28cfea25e7521b771a6714a295e5bfbe0209088e5b61cb8cd52364715f9bee28073f40029841fc3d39b75c833026c40a627f1744b94758a1ab527d82350735fe2c8a816a122f7299eea2550e81872c8e6c3c5a309b8fdd6b2cef45b5730e764ecb85c2995ee59fc26664d778d3cab1e038324200fa06bc56b8fda2f1705d53746835b666607e88c458e5432c5b87b09984714f8ff1137484cf6e9f28f58f3ebf2684a4bb5642a236250e0e53968bf2dfa6774ac10d65fd5a98ecb0fe165c430b5359cfb9d9b5fc200e75450e8698ce8e1a8fb4c0861264afa4b11d98343b8237f856f6495e35574407ab27b6dc
  | 19 => 0x49f0c4f1970384cfef50d4ce585b68d7073718c5cbbad77c015b483ce80c46c89a255a3c5613e4c27a3ae9adf74af5bf36c6d676d1b4a883c167fe6d344088693cbf051935bc5a2e1b679147879ac6d8ec5960e07425d3b1f083c8cbdcebafcd6b763f5bdbb6331c378f96982db1afbd640c36b547df018f575f9e41b2e62bbae04e26bb28f2b4a127f01c937a130fd85b02592cc410b8204b656a001926be17a8ca6815686232db652a3af917191b9553287b4c1349df57953bd9a3169d9ab76ffdd8b4fc7ef686c7d9c1ee0d8ff9a1c6d71db6bc1b144140fd299bbb347873b9f3e19704a5398f53dbd728a0aec753
  | _ => 0

def pairData (i : ℕ) := (duals (i/12) >>> (192*(i%12))) % 2^192

def screen (i : ℕ) : List ℕ → Bool
  | [] => true
  | c::xs => shortCheck c (pairData i) && screen (i+1) xs

lemma screen_mem {i c : ℕ} {xs : List ℕ} (s : screen i xs) (h : c ∈ xs) :
    ∃ q, shortCheck c q := by
  induction xs generalizing i with
  | nil => contradiction
  | cons d xs ih =>
    rw [screen,Bool.and_eq_true] at s
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,s.1⟩
    · exact ih s.2 h

lemma small_case {D : ℕ} (d : D%12=2) (m : (D:ℤ) < cutoff) : Good D := by
  by_contra no
  obtain ⟨v,h,g,k⟩ := least_exists d 60
  have e : code v 60 ∈ layer true deep 60 :=
    layer_mem h no (fun _ => ⟨g,k⟩) le_rfl deep
  have s : screen 0 (layer true deep 60) := by decide +kernel
  obtain ⟨q,p⟩ := screen_mem s e
  exact no (shortCheck_good h g (by omega) (by omega) m p)

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan Finset

variable {v : Vec} {D : ℤ}

def cost (n : ℕ) : ℕ := bound (n%17) * 561^(n/17)

lemma cost_step (n : ℕ) : cost (n+17) = cost n * 561 := by
  have a : (n+17)%17=n%17 := by omega
  have b : (n+17)/17=n/17+1 := by omega
  rw [cost,a,b,pow_succ,← mul_assoc,cost]

lemma layer_count (no : ¬ Good D) (n : ℕ) (hn : n < 18) :
    ∃ A : Finset ℕ, A.card ≤ bound n ∧ ∀ w, Frame D w → code w n ∈ A := by
  refine ⟨(layer false wide n).toFinset,
    (List.toFinset_card_le _).trans (layer_bound _ hn),?_⟩
  intro w h
  exact List.mem_toFinset.mpr (layer_mem h no (by simp) (le_refl n) wide)

lemma cost_bound (no : ¬ Good D) (n : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ cost n ∧ ∀ w, Frame D w → code w n ∈ A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases q : n < 17
    · simpa only [cost,Nat.mod_eq_of_lt q,Nat.div_eq_of_lt q,pow_zero,mul_one]
        using layer_count no n (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, n=k+17 := ⟨n-17,by omega⟩
    obtain ⟨A,t,p⟩ := ih k (by omega)
    obtain ⟨B,u,b⟩ := layer_count no 17 (by decide)
    have y : B.card ≤ 561 := u
    let f (z : ℕ × ℕ) := z.1*4^17+z.2
    refine ⟨(A ×ˢ B).image f,?_,?_⟩
    · rw [cost_step]
      apply card_image_le.trans
      rw [card_product]
      exact Nat.mul_le_mul t y
    · intro w h
      exact mem_image.mpr ⟨(code w k,code (state w k) 17),mem_product.mpr ⟨p w h,b _ (h.iter k)⟩,(code_add w k 17).symm⟩

lemma max_count {D : ℕ} (h : Frame D v) (no : ¬ Good D)
    (d : D%12=2) (n : ℕ) (k : D < 3^n) : Ham.Rows.Maximal v D (4*cost n) := by
  classical
  intro S a
  have d' : (D:ℤ)%12=2 := by omega
  have select (w : Vec) : ∃ i, w ∈ S → i < 4 ∧ Frame D (signs i w) := by
    by_cases e : w ∈ S
    · obtain ⟨u,t⟩ := a w e
      obtain ⟨i,j,l⟩ := orient u d' (t.2.1.trans h.2.1)
      exact ⟨i,fun _ => ⟨j,l⟩⟩
    · exact ⟨0,fun t => (e t).elim⟩
  choose i p using select
  let f (w : Vec) := (i w,code (signs (i w) w) n)
  have inj : Set.InjOn f S := by
    intro u hu w hw e
    obtain ⟨j,l⟩ := Prod.mk.inj e
    have eq := code_injective d' (p u hu).2 (p w hw).2 n (by exact_mod_cast k) l
    rw [j] at eq
    have g := congrArg (signs (i w)) eq
    rwa [signs_inv,signs_inv] at g
  obtain ⟨A,t,u⟩ := cost_bound no n
  have r : S.image f ⊆ range 4 ×ˢ A := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (p w hw).1,u _ (p w hw).2⟩
  rw [← card_image_of_injOn inj]
  apply (card_le_card r).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left 4 t

end PolygonalWalk

namespace PolygonalWalk
open PowerEight PowerEight.Fan Real

/-- Loss of a factor 561 every 17 steps, compared with the factor
3^(17/2) in the lower bound. Check the 17 starting residues exactly. -/
lemma cost_estimate (n : ℕ) (q : 31 ≤ n) :
    (40*n*cost n)^2 ≤ 19^2*3^(n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases t : n < 48
    · have h : ∀ i : Fin 17, (40*(31+i.val)*cost (31+i.val))^2 ≤
          19^2*3^(31+i.val-1) := by decide +kernel
      have e : 31+(n-31)=n := by omega
      simpa only [e] using h ⟨n-31,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, n=k+17 := ⟨n-17,by omega⟩
    have f := ih k (by omega) (by omega)
    rw [cost_step]
    calc
      _ ≤ (40*(2*k)*(cost k*561))^2 := by gcongr; omega
      _ = (40*k*cost k)^2 * (2*561)^2 := by ring
      _ ≤ (19^2*3^(k-1))*3^17 := Nat.mul_le_mul f (by decide)
      _ = _ := by rw [mul_assoc,← pow_add,show k-1+17=k+17-1 by omega]

lemma lower_log {D : ℕ} (u : 3^30 ≤ D) : 29 ≤ log (4*D:ℕ) := by
  have b : (3:ℝ)^30 ≤ ((4*D:ℕ):ℝ) := by exact_mod_cast (by omega : 3^30≤4*D)
  have h := log_le_log (by positivity) b
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_three_gt_d9]

lemma upper_log {D n : ℕ} (u : 0 < D) (v : D < 3^n) (w : 31 ≤ n) :
    log (4*D:ℕ) ≤ 2*(n:ℝ) := by
  have a : ((4*D:ℕ):ℝ) ≤ 4*3^n := by exact_mod_cast (Nat.mul_le_mul_left 4 v.le)
  have h := log_le_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  have y : 31 ≤ (n:ℝ) := by exact_mod_cast w
  have z := mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (Nat.cast_nonneg n)
  linarith only [h,y,z,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

lemma real_estimate {D n : ℕ} (v : 3^(n-1) ≤ D) (w : 31 ≤ n) :
    40*(n:ℝ)*cost n ≤ 19*√(D:ℝ) := by
  have a := (cost_estimate n w).trans (Nat.mul_le_mul_left (19^2) v)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (19:ℝ),Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast a

/-- The lower bound on the size of a parity class of the sphere
contradicts the upper bound from the itineraries. -/
lemma large_case {D : ℕ} (d : D%12=2) (u : 3^30 ≤ D) : Good D := by
  by_contra no
  obtain ⟨v,h,g⟩ := start d
  let n := Nat.log 3 D + 1
  have a : D < 3^n := Nat.lt_pow_succ_log_self (by decide) _
  have b : 3^(n-1) ≤ D := Nat.pow_log_le_self _ (by omega)
  have k : 31 ≤ n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) u)
  have t := Ham.Rows.lower h.1 g (by omega) (by omega) (lower_log u)
    (max_count h no d n a)
  have q : Ham.Rows.loss D = 1 := if_neg (by omega)
  rw [q,mul_one,Nat.cast_mul,Nat.cast_ofNat] at t
  have r := upper_log (by omega) a k
  have j := mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 4*cost n)
  linarith only [t,j,real_estimate b k]

theorem universal {D : ℕ} (d : D%12=2) : Good D := by
  by_cases h : 3^30 ≤ D
  · exact large_case d h
  · exact small_case d (by unfold cutoff; omega)

end PolygonalWalk

namespace PolygonalWalk
open Finset

lemma twice_tri (i : ℕ) :
    2*(Nat.triangular i:ℤ) = (i:ℤ)*(i+1) := by
  have h := even_iff_two_dvd.mp (Nat.even_mul_succ_self i)
  unfold Nat.triangular
  exact_mod_cast Nat.mul_div_cancel' h

lemma twice_pent (k : ℕ) :
    2*(Nat.polygonalNumber 5 k:ℤ) = (k:ℤ)*(3*k-1) := by
  have h : 2 ∣ 3*k*(k-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self k)) _
  have p : 2 * (Nat.polygonalNumber 5 k) = 3*k*(k-1)+2*k := by
    unfold Nat.polygonalNumber
    rw [mul_add,Nat.mul_div_cancel' h]
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.succ_sub_one] at p
    have m := congrArg (fun t : ℕ => (t:ℤ)) p
    push_cast at m ⊢
    linarith only [m]

lemma represented (n : ℕ) :
    ∃ i j k : ℕ, Nat.triangular i + j^2 + Nat.polygonalNumber 5 k = n := by
  obtain ⟨a,b,c,h,e⟩ := universal (D:=12*n+2) (by omega)
  obtain ⟨i,g⟩ : ∃ i : ℕ, (2*a+1)^2=(2*(i:ℤ)+1)^2 := by
    by_cases m : 0 ≤ a
    · exact ⟨a.toNat,by rw [Int.toNat_of_nonneg m]⟩
    · refine ⟨(-a-1).toNat,?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      ring
  let j := b.natAbs
  let k := c.toNat
  have r : b^2=(j:ℤ)^2 := by simp [j]
  have p : c=(k:ℤ) := (Int.toNat_of_nonneg h).symm
  rw [g,r,p] at e
  push_cast at e
  refine ⟨i,j,k,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  linarith only [e,twice_tri i,twice_pent k]

theorem positive (n : ℕ) : 0 < OeisA240088.a n := by
  obtain ⟨i,j,k,e⟩ := represented n
  have t : i ≤ Nat.triangular i := by
    have h : (i:ℤ) ≤ Nat.triangular i := by
      have a : 0 ≤ (i:ℤ)*((i:ℤ)-1) := by
        rcases Nat.eq_zero_or_pos i with rfl|r
        · norm_num
        · exact mul_nonneg (by omega) (by omega)
      linarith only [twice_tri i,a]
    exact_mod_cast h
  have u : j ≤ j^2 := Nat.le_pow (by decide)
  have v : k ≤ Nat.polygonalNumber 5 k := by unfold Nat.polygonalNumber; omega
  unfold OeisA240088.a
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_range.mpr (by omega),?_⟩
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_range.mpr (by omega),?_⟩
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,mem_range.mpr (by omega),?_⟩
  simp [e]

end PolygonalWalk

theorem OMA.solution : type_of% @OeisA240088.conjecture := by
  exact PolygonalWalk.positive
