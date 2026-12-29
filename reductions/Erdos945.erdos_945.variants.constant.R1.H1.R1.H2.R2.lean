import OMAReductions.R_Erdos945_erdos_945_variants_constant_R1_H1_R1
import Mathlib

-- Reduction Erdos945.erdos_945.variants.constant.R1.H1.R1.H2.R2 of step Erdos945.erdos_945.variants.constant.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-
Large square divisors in short intervals and repeated divisor counts

The parent by @LordMike asks for a uniform bound in (n,n+8h] on the number
of integers divisible by p² for a prime p>h. Call such integers hits.
Each position is counted once. H1 is proved here. H2 is open.

The reduction uses only eight polynomials x(x+g), with 1 ≤ g ≤ 8. In H2
one looks in short aligned blocks of length t² for square divisors d²
with d > t^(2b). There is no primality or CRT condition in the test.
A pair of hits at distance g supplies such a square by multiplication.
Hits with no successor in the next eight places are separated by at
least nine. The lemma cluster forces many bad blocks for the same g if
the count fails. The lemma prefix_bound proves that in any prefix at
most a fraction 2^(-142) of the aligned blocks violate the quadratic
bound for even one g. This does not exclude local concentrations.
The final transfer takes t = 1024(m+1), h = t^b.

Unconditional results

* nine_halves and H1_holds prove the count for h ≥ 2^160 and
  2^306 n² ≤ h^9. This improves the cubic range of the parent at large h.
* exceptions gives at most 2^(9r) failures through 2^(12r), including the
  end points, whenever h ≥ (64(12r+1))^16.
* local_exceptions bounds failures on [A,A+W] by 65 W^(3/4) for W = 2^(12r),
  r ≥ 1, A+2W ≤ 2^(27r), 8h ≤ W and h ≥ (64(27r+1))^16.
* pair_exceptions gives the same local estimate for the intervals having
  all divisor counts distinct. The lemmas squarefree_density and repeated
  show a stronger multiplicity result inside every good interval.

The first estimate uses integer determinants. For the three-point
spacing idea see the discussion of Roth and Nair in M. Pandey,
Squarefree numbers in short intervals, arXiv 2401.13981, section 2.
We include an elementary proof of the weaker power range needed here.
The finite-start estimate uses the distinct offset idea in the earlier
CRT reduction by @ordinarybob. Here the order of the moment varies with
the size of the primes and the count retains the incomplete last period.
The final divisor-count argument builds on the squarefree approach of
@LordMike and @marcusbuffett for Erdős 945.
-/

namespace OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1_H2_R2

open Finset
open scoped BigOperators Classical

/-- The large-square count up to an explicit power of the window length. Proved below. -/
def H1 : Prop := ∀ h n : ℕ, 2^160 ≤ h → 2^306*n^2 ≤ h^9 →
  ((Ioc n (n+8*h)).filter fun x =>
    ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ x).card < h

/-- A sparse-value estimate for eight fixed quadratics on aligned blocks. -/
def H2 : Prop := ∃ b : ℕ, 16 ≤ b ∧ ∀ t z g : ℕ, 1024 ≤ t → 1 ≤ g → g ≤ 8 →
  let a := z * t^2
  t^(3*b) ≤ a → a ≤ 2^t →
    1024 * ((Ioc a (a+t^2)).filter fun x =>
      ∃ d : ℕ, t^(2*b) < d ∧ d^2 ∣ x*(x+g)).card ≤ t^2

/-
Determinant estimates. For roots p in [D,2D), the cofactor k approximates
n/p² from above. Use the Vandermonde determinant with final column k.
After multiplication by the product of p² the main term in absolute
value is n times the Vandermonde product times the sum of the products
omitting one root. The identities tri_eq and quad_eq separate the two
signs. quantized is the integrality step.
-/

/-- If the normalized positive and negative sums approximate two integer values,
the signal exceeds the error and is at least half a unit after normalization. -/
lemma quantized {P A B U V W n H : ℕ}
    (eq : U = V + W)
    (lo : n * U ≤ P * A ∧ P * A ≤ (n+H) * U)
    (hi : n * V ≤ P * B ∧ P * B ≤ (n+H) * V)
    (big : H * V < n * W) (small : 2 * H * U ≤ P) :
    P ≤ 2 * n * W := by
  have strict : P * B < P * A := calc
    _ ≤ (n+H) * V := hi.2
    _ < n * U := by rw [add_mul,eq,mul_add]; omega
    _ ≤ P * A := lo.1
  have ab : B + 1 ≤ A := Nat.lt_of_mul_lt_mul_left strict
  have g := Nat.mul_le_mul_left P ab
  rw [mul_add,mul_one] at g
  have u := lo.2
  rw [add_mul,show n * U = n * V + n * W by rw [eq,mul_add]] at u
  rw [mul_assoc] at small ⊢
  omega

/-- Each chosen square yields an integer lying on the same side of n. -/

lemma term_bounds {n H p k : ℕ} (h : (n < k * p^2 ∧ k * p^2 ≤ n+H)) (y w : ℕ) :
    n * (w * y^2) ≤ (p*y)^2 * (w*k) ∧
    (p*y)^2 * (w*k) ≤ (n+H) * (w*y^2) := by
  rw [show (p*y)^2 * (w*k) = (k*p^2)*(w*y^2) by ring]
  exact ⟨Nat.mul_le_mul_right _ h.1.le,Nat.mul_le_mul_right _ h.2⟩

lemma add_bounds {n H P x y A B : ℕ}
    (u : n * x ≤ P * A ∧ P * A ≤ (n+H) * x)
    (v : n * y ≤ P * B ∧ P * B ≤ (n+H) * y) :
    n * (x+y) ≤ P * (A+B) ∧ P * (A+B) ≤ (n+H) * (x+y) := by
  simp only [mul_add]
  exact ⟨Nat.add_le_add u.1 v.1,Nat.add_le_add u.2 v.2⟩

lemma tri_eq {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    (c-b) * (b*c)^2 + (b-a) * (a*b)^2 =
    (c-a) * (a*c)^2 + ((b-a)*(c-a)*(c-b)) * (a*b+a*c+b*c) := by
  zify [ab,bc,ab.trans bc]
  ring

lemma triple {n H D a b c i j k : ℕ} (dpos : 0 < D)
    (da : D ≤ a) (ab : a + 64 ≤ b) (bc : b + 64 ≤ c) (cd : c ≤ 2*D)
    (ha : (n < i * a^2 ∧ i * a^2 ≤ n+H)) (hb : (n < j * b^2 ∧ j * b^2 ≤ n+H)) (hc : (n < k * c^2 ∧ k * c^2 ≤ n+H))
    (cost : H * D^2 ≤ 64 * n) (thin : 64 * H * (c-a) ≤ D^2) :
    D^4 ≤ 24 * n * (c-a)^3 := by
  have a1 : a ≤ b := by omega
  have b1 : b ≤ c := by omega
  have a2 : a ≤ 2*D := by omega
  have b2 : b ≤ 2*D := by omega
  have db : D ≤ b := by omega
  have s : 0 < c-a := by omega
  have np : 0 < n := by
    by_contra! hn
    have := ha.1
    have hZ : H = 0 := by
      have : H * D^2 ≤ 0 := by omega
      simpa [dpos.ne'] using this
    have := ha.2
    omega
  have sig : H * ((c-a) * (a*c)^2) < n * (((b-a)*(c-a)*(c-b)) * (a*b+a*c+b*c)) := by
    calc
      _ ≤ H * ((c-a) * ((2*D)*(2*D))^2) := by gcongr
      _ = 16 * (H*D^2) * ((c-a)*D^2) := by ring
      _ ≤ 16 * (64*n) * ((c-a)*D^2) := by gcongr
      _ < n * ((64*(c-a)*64)*(D*D)) := by
        have h : 0 < n*(c-a)*D^2 := by positivity
        nlinarith only [h]
      _ ≤ n * (((b-a)*(c-a)*(c-b)) * (a*b+a*c+b*c)) := by
        have d1 : 64 ≤ b-a := by omega
        have d2 : 64 ≤ c-b := by omega
        have e : D*D ≤ a*b+a*c+b*c := by
          exact le_trans (Nat.mul_le_mul da db) (by omega : a*b ≤ a*b+a*c+b*c)
        gcongr
  have low : D^6 ≤ (a*(b*c))^2 := by
    rw [show D^6=(D*(D*D))^2 by ring]
    have dc : D ≤ c := by omega
    gcongr
  have err : 2 * H * ((c-b)*(b*c)^2 + (b-a)*(a*b)^2) ≤ (a*(b*c))^2 := by
    have x : c-b ≤ c-a := by omega
    have y : b-a ≤ c-a := by omega
    calc
      _ ≤ 2 * H * ((c-a)*((2*D)*(2*D))^2 + (c-a)*((2*D)*(2*D))^2) := by gcongr
      _ = (64 * H * (c-a))*D^4 := by ring
      _ ≤ D^2 * D^4 := Nat.mul_le_mul_right _ thin
      _ = D^6 := by ring
      _ ≤ _ := low
  have m := term_bounds hb (a*c) (c-a)
  have r := term_bounds hc (a*b) (b-a)
  rw [show b*(a*c)=a*(b*c) by ring] at m
  rw [show c*(a*b)=a*(b*c) by ring] at r
  have val := quantized (tri_eq a1 b1) (add_bounds (term_bounds ha (b*c) (c-b)) r) m sig err
  have x : c-b ≤ c-a := by omega
  have y : b-a ≤ c-a := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^2 by positivity)
  calc
    _ = D^6 := by ring
    _ ≤ _ := low
    _ ≤ _ := val
    _ ≤ 2*n*(((c-a)*(c-a)*(c-a))*(2*D*(2*D)+2*D*(2*D)+2*D*(2*D))) := by
      gcongr
    _ = _ := by ring

lemma quad_eq {a b c d : ℕ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    ((c-b)*(d-b)*(d-c)) * (b*c*d)^2 + ((b-a)*(d-a)*(d-b)) * (a*b*d)^2 =
    (((c-a)*(d-a)*(d-c)) * (a*c*d)^2 + ((b-a)*(c-a)*(c-b)) * (a*b*c)^2) +
    (((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c))) * (a*b*c+a*b*d+a*c*d+b*c*d) := by
  zify [ab,bc,cd,ab.trans bc,bc.trans cd,(ab.trans bc).trans cd]
  ring

lemma separated_error {H D n G T x y z u v w : ℕ}
    (xd : x ≤ 2*D) (yd : y ≤ 2*D) (zd : z ≤ 2*D)
    (gu : G ≤ u) (gv : G ≤ v) (gw : G ≤ w)
    (s : 128 * H * D^3 < n * G^3) (t : 0 < T) (hd : 0 < D) :
    2 * H * (T * (x*y*z)^2) < n * (T * (u*v*w) * D^3) := by
  calc
    _ ≤ 2 * H * (T * (2*D*(2*D)*(2*D))^2) := by gcongr
    _ = 128 * H * D^3 * (T * D^3) := by ring
    _ < n * G^3 * (T * D^3) := Nat.mul_lt_mul_of_pos_right s (by positivity)
    _ = n * (T * (G*G*G) * D^3) := by ring
    _ ≤ n * (T * (u*v*w) * D^3) := by gcongr

lemma tri_le {a b c L : ℕ} (ab : a ≤ b) (bc : b ≤ c) (l : c-a ≤ L) :
    ((b-a)*(c-a)*(c-b)) ≤ L^3 := by
  have x : b-a ≤ L := by omega
  have y : c-b ≤ L := by omega
  rw [show L^3 = L*L*L by ring]
  gcongr

lemma quad_signal {n H D a b c d G : ℕ} (hd : 0 < D) (da : D ≤ a)
    (ag : a + G ≤ b) (bg : b + G ≤ c) (cg : c + G ≤ d) (dd : d ≤ 2*D)
    (gs : 128 * H * D^3 < n * G^3) :
    H * (((c-a)*(d-a)*(d-c)) * (a*c*d)^2 + ((b-a)*(c-a)*(c-b)) * (a*b*c)^2) <
      n * ((((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c))) * (a*b*c+a*b*d+a*c*d+b*c*d)) := by
  have gp : 0 < G := Nat.pos_of_ne_zero fun eq => by simp [eq] at gs
  have a2 : a ≤ 2*D := by omega
  have b2 : b ≤ 2*D := by omega
  have c2 : c ≤ 2*D := by omega
  have ta : 0 < ((c-a)*(d-a)*(d-c)) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have tb : 0 < ((b-a)*(c-a)*(c-b)) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have u := separated_error a2 c2 dd (by omega : G ≤ b-a)
    (by omega : G ≤ c-b) (by omega : G ≤ d-b) gs ta hd
  have v := separated_error a2 b2 c2 (by omega : G ≤ d-a)
    (by omega : G ≤ d-b) (by omega : G ≤ d-c) gs tb hd
  rw [show ((c-a)*(d-a)*(d-c)) * ((b-a)*(c-b)*(d-b)) = (((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c))) by ring] at u
  change 2*H*(((b-a)*(c-a)*(c-b)) * (a*b*c)^2) < n * ((((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c))) * D^3) at v
  have e : D^3 ≤ a*b*c+a*b*d+a*c*d+b*c*d := by
    have db : D ≤ b := by omega
    have dc : D ≤ c := by omega
    have h : D*D*D ≤ a*b*c := by gcongr
    rw [show D^3=D*D*D by ring]
    omega
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left n (Nat.mul_le_mul_left ((((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c)))) e))
  rw [mul_add]
  rw [mul_assoc] at u v
  omega

lemma quad_bound {n H D a b c d i j k l G : ℕ} (hd : 0 < D) (da : D ≤ a)
    (ag : a + G ≤ b) (bg : b + G ≤ c) (cg : c + G ≤ d) (dd : d ≤ 2*D)
    (ha : (n < i * a^2 ∧ i * a^2 ≤ n+H)) (hb : (n < j * b^2 ∧ j * b^2 ≤ n+H))
        (hc : (n < k * c^2 ∧ k * c^2 ≤ n+H)) (he : (n < l * d^2 ∧ l * d^2 ≤ n+H))
    (gs : 128 * H * D^3 < n * G^3) (thin : 256 * H * (d-a)^3 ≤ D^2) :
    D^5 ≤ 64 * n * (d-a)^6 := by
  have ab : a ≤ b := by omega
  have bc : b ≤ c := by omega
  have cd : c ≤ d := by omega
  have a2 : a ≤ 2*D := by omega
  have b2 : b ≤ 2*D := by omega
  have c2 : c ≤ 2*D := by omega
  have db : D ≤ b := by omega
  have dc : D ≤ c := by omega
  have de : D ≤ d := by omega
  have h₁ := term_bounds ha (b*c*d) (((c-b)*(d-b)*(d-c)))
  have h₂ := term_bounds hb (a*c*d) (((c-a)*(d-a)*(d-c)))
  have h₃ := term_bounds hc (a*b*d) (((b-a)*(d-a)*(d-b)))
  have h₄ := term_bounds he (a*b*c) (((b-a)*(c-a)*(c-b)))
  rw [show b*(a*c*d)=a*(b*c*d) by ring] at h₂
  rw [show c*(a*b*d)=a*(b*c*d) by ring] at h₃
  rw [show d*(a*b*c)=a*(b*c*d) by ring] at h₄
  have hU := add_bounds h₁ h₃
  have hV := add_bounds h₂ h₄
  have low : D^8 ≤ (a*(b*c*d))^2 := by
    rw [show D^8=(D*(D*D*D))^2 by ring]
    gcongr
  have err : 2*H*(((c-b)*(d-b)*(d-c)) * (b*c*d)^2 + ((b-a)*(d-a)*(d-b)) * (a*b*d)^2) ≤ (a*(b*c*d))^2 := by
    have t₁ := tri_le bc cd (by omega : d-b ≤ d-a)
    have t₂ := tri_le ab (bc.trans cd) (le_refl (d-a))
    calc
      _ ≤ 2*H*((d-a)^3 * (2*D*(2*D)*(2*D))^2 + (d-a)^3 * (2*D*(2*D)*(2*D))^2) := by gcongr
      _ = 256*H*(d-a)^3 * D^6 := by ring
      _ ≤ D^2 * D^6 := Nat.mul_le_mul_right _ thin
      _ = D^8 := by ring
      _ ≤ _ := low
  have sig := quad_signal hd da ag bg cg dd gs
  have val := quantized (quad_eq ab bc cd) hU hV sig err
  have qle : (((b-a)*(c-a)*(c-b)) * ((d-a)*(d-b)*(d-c))) ≤ (d-a)^6 := by
    have t := tri_le ab bc (by omega : c-a ≤ d-a)
    have e : d-b ≤ d-a := by omega
    have f : d-c ≤ d-a := by omega
    rw [show (d-a)^6 = (d-a)^3*((d-a)*(d-a)*(d-a)) by ring]
    gcongr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^3 by positivity)
  calc
    _ = D^8 := by ring
    _ ≤ _ := low
    _ ≤ _ := val
    _ ≤ 2*n*((d-a)^6*(2*D*(2*D)*(2*D)+2*D*(2*D)*(2*D)+
         2*D*(2*D)*(2*D)+2*D*(2*D)*(2*D))) := by gcongr
    _ = _ := by ring

/-
On a subinterval of length L with 64 S² L ≤ D, any three suitably spaced
roots force D S^6 < n. To use four roots we also need a lower bound on
each intervening gap. Apply the three-point result in 32 successive
groups to obtain it. This gives S^12 < nD when D ≤ S³. For D > S³
the first restriction already gives the second.
-/

lemma room₃ {S H D L : ℕ} (hs : 4 ≤ S) (h : H ≤ 8*D)
    (l : 64*S^2*L ≤ D) : 64*H*L ≤ D^2 := by
  have e : 8 ≤ S^2 := by nlinarith
  calc
    _ ≤ 64*(8*D)*L := by gcongr
    _ = 64*8*L*D := by ring
    _ ≤ 64*S^2*L*D := by gcongr
    _ ≤ D*D := Nat.mul_le_mul_right _ l
    _ = _ := by ring

lemma room₄ {S H D L : ℕ} (hs : 0 < S) (h : H ≤ S^3) (d : D ≤ S^3)
    (l : 64*S^2*L ≤ D) : 256*H*L^3 ≤ D^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S^3 by positivity)
  calc
    _ ≤ 256*S^3*L^3*S^3 := by gcongr
    _ = 256 * (S^2*L)^3 := by ring
    _ ≤ 64^3 * (S^2*L)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (64*S^2*L)^3 := by ring
    _ ≤ D^3 := by gcongr
    _ = D^2 * D := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ d

lemma triple_forces {S D L n : ℕ} (d : 0 < D) (l : 64*S^2*L ≤ D)
    (big : D^4 ≤ 24*n*L^3) : D*S^6 < n := by
  by_contra! h
  have f : 24*n*L^3 < D^4 := calc
    _ ≤ 24*(D*S^6)*L^3 := by gcongr
    _ = 24 * D * (S^2 * L)^3 := by ring
    _ < D^4 := by
      have a : 64^3 * (24 * D * (S^2*L)^3) ≤ 24 * D^4 := calc
        _ = 24*D*(64*S^2*L)^3 := by ring
        _ ≤ 24*D*D^3 := by gcongr
        _ = 24 * D^4 := by ring
      have : 0 < D^4 := by positivity
      omega
  exact (not_lt_of_ge big) f

lemma quad_forces {S D L n : ℕ} (d : 0 < D) (l : 64*S^2*L ≤ D)
    (big : D^5 ≤ 64*n*L^6) : S^12 < n*D := by
  by_contra! h
  have f : 64^6 * D^6 ≤ 64 * D^6 := calc
    _ = 64^6 * (D^5 * D) := by ring
    _ ≤ 64^6 * (64*n*L^6 * D) := by gcongr
    _ = 64 * (n*D) * (64*L)^6 := by ring
    _ ≤ 64 * S^12 * (64*L)^6 := by gcongr
    _ = 64 * (64*S^2*L)^6 := by ring
    _ ≤ 64 * D^6 := by gcongr
  have : 0 < D^6 := by positivity
  omega

lemma index_gap {T : ℕ} {f : ℕ → ℕ}
    (inc : ∀ i j, i < j → j < T → f i < f j) {i a : ℕ} (le : i+a < T) :
    f i + a ≤ f (i+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := inc (i+a) (i+(a+1)) (by omega) le
    specialize ih (by omega)
    omega

lemma growth {n H D T : ℕ} {f : ℕ → ℕ} (h : H ≤ 8*D) (d : 0 < D)
    (mono : ∀ i j, i < j → j < T → f i < f j)
    (localgap : ∀ i, i+128 < T → D^4 ≤ 24*n*(f (i+128) - f i)^3)
    {i : ℕ} (fin : i+4096 < T) :
    128 * H * D^3 < n * (f (i+4096)-f i)^3 := by
  let G := f (i+4096)-f i
  by_contra! bad
  have step (j : ℕ) (jlt : j+128 < T) : G+1 ≤ 32*(f (j+128)-f j) := by
    by_contra! fail
    have e : 32*(f (j+128)-f j) ≤ G := by omega
    have s : 32^3 * D^4 ≤ 24 * 128 * 8 * D^4 := calc
      _ ≤ 32^3 * (24*n*(f (j+128)-f j)^3) := Nat.mul_le_mul_left _ (localgap j jlt)
      _ = 24*(n*(32*(f (j+128)-f j))^3) := by ring
      _ ≤ 24*(n*G^3) := by gcongr
      _ ≤ 24*(128*H*D^3) := Nat.mul_le_mul_left _ bad
      _ ≤ 24*(128*(8*D)*D^3) := by gcongr
      _ = _ := by ring
    have : 0 < D^4 := by positivity
    omega
  have cover (z : ℕ) (hz : z ≤ 32) : z*(G+1) ≤ 32*(f (i+128*z)-f i) := by
    induction z with
    | zero => simp
    | succ z ih =>
      specialize ih (by omega)
      have r := step (i+128*z) (by omega)
      have left := index_gap mono (i:=i) (a:=128*z) (by omega)
      rw [Nat.succ_mul, Nat.mul_succ 128 z, ← add_assoc i]
      omega
  have r := cover 32 (by decide)
  rw [show 128*32=4096 by decide] at r
  unfold G at r
  omega

/-- A crowded subinterval forces both strict scale inequalities. -/
lemma crowded {n H D S : ℕ} (d : 0 < D) (hs : 4 ≤ S)
    (h : H ≤ 8*D) (scale : H ≤ S^3) (cost : H * D^2 ≤ 64*n)
    (P : Finset ℕ) (box : ∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ ∃ k, (n < k * p^2 ∧ k * p^2 ≤ n+H))
    (width : ∀ p ∈ P, ∀ q ∈ P, 64*S^2*(q-p) ≤ D)
    (cnt : 12288 < P.card) : D*S^6 < n ∧ S^12 < n*D := by
  let f : ℕ → ℕ := fun i => if hi : i < P.card then P.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have mem (i : ℕ) (hi : i < P.card) : f i ∈ P := by
    rw [show f i = P.orderEmbOfFin rfl ⟨i,hi⟩ by simp [f, hi]]
    apply orderEmbOfFin_mem
  have inc (i j : ℕ) (ij : i < j) (hj : j < P.card) : f i < f j := by
    have hi := ij.trans hj
    simp only [f, dif_pos hi, dif_pos hj]
    exact (P.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin P.card) < ⟨j,hj⟩ from ij)
  have bounds (i : ℕ) (hi : i < P.card) := box _ (mem i hi)
  have localgap (i) (hi : i+128 < P.card) : D^4 ≤ 24*n*(f (i+128)-f i)^3 := by
    obtain ⟨da,_,k₁,w₁⟩ := bounds i (by omega)
    obtain ⟨_,_,k₂,w₂⟩ := bounds (i+64) (by omega)
    obtain ⟨_,cd,k₃,w₃⟩ := bounds (i+128) hi
    have ab := index_gap inc (i:=i) (a:=64) (by omega)
    have bc := index_gap inc (i:=i+64) (a:=64) (by omega)
    rw [add_assoc,show 64+64=128 by decide] at bc
    exact triple d da ab bc cd w₁ w₂ w₃ cost
      (room₃ hs h (width _ (mem i (by omega)) _ (mem _ hi)))
  have far : D*S^6 < n := triple_forces d
    (width _ (mem 0 (by omega)) _ (mem (0+128) (by omega))) (localgap 0 (by omega))
  refine ⟨far,?_⟩
  have sp : 0 < S := by omega
  by_cases small : D ≤ S^3
  · have g (i : ℕ) (hi : i+4096 < P.card) := growth h d inc localgap hi
    let G := min (f 4096 - f 0) (min (f 8192 - f 4096) (f 12288 - f 8192))
    have sig : 128 * H * D^3 < n * G^3 := by
      unfold G
      rcases min_choice (f 4096 - f 0) (min (f 8192 - f 4096) (f 12288 - f 8192)) with e|e
      · rw [e]
        exact g 0 (by omega)
      rw [e]
      rcases min_choice (f 8192 - f 4096) (f 12288 - f 8192) with e|e
      · rw [e]
        exact g 4096 (by omega)
      rw [e]
      exact g 8192 (by omega)
    have gp : 0 < G := Nat.pos_of_ne_zero fun e => by simp [e] at sig
    have a : f 0 + G ≤ f 4096 := by unfold G at *; omega
    have b : f 4096 + G ≤ f 8192 := by unfold G at *; omega
    have c : f 8192 + G ≤ f 12288 := by unfold G at *; omega
    obtain ⟨da,_,i,w₁⟩ := bounds 0 (by omega)
    obtain ⟨_,_,j,w₂⟩ := bounds 4096 (by omega)
    obtain ⟨_,_,k,w₃⟩ := bounds 8192 (by omega)
    obtain ⟨_,ed,l,w₄⟩ := bounds 12288 cnt
    have dist := width _ (mem 0 (by omega)) _ (mem _ cnt)
    exact quad_forces d dist (quad_bound d da a b c ed w₁ w₂ w₃ w₄ sig (room₄ sp scale small dist))
  calc
    _ = (S^3*S^6)*S^3 := by ring
    _ ≤ (D*S^6)*D := by gcongr <;> omega
    _ < _ := Nat.mul_lt_mul_of_pos_right far d

lemma fiber_width {p q B D : ℕ} (hd : 0 < D)
    (same : B*p/D = B*q/D) : B*(q-p) ≤ D := by
  have hi := (Nat.div_lt_iff_lt_mul hd).mp (show B*q/D < B*p/D+1 by omega)
  rw [Nat.succ_mul] at hi
  have lo := Nat.div_mul_le_self (B*p) D
  rw [Nat.mul_sub]
  omega

lemma count_boxes {n H D S : ℕ} (d : 0 < D) (hs : 4 ≤ S)
    (h : H ≤ 8*D) (scale : H ≤ S^3) (cost : H * D^2 ≤ 64*n)
    (easy : n ≤ D*S^6 ∨ n*D ≤ S^12)
    (P : Finset ℕ) (box : ∀ p ∈ P, D ≤ p ∧ p < 2*D ∧ ∃ k, (n < k * p^2 ∧ k * p^2 ≤ n+H)) :
    P.card ≤ 1572864 * S^2 := by
  let B := 64*S^2
  have bp : 0 < B := by
    have : 0 < S := by omega
    unfold B
    positivity
  let f := fun p => B*p/D
  have hf (p) (hp : p ∈ P) : f p ∈ range (B*2) := by
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul d, mul_assoc B 2 D]
    exact Nat.mul_lt_mul_of_pos_left (box p hp).2.1 bp
  have hfib (j) (_ : j ∈ range (B*2)) : (P.filter fun p => f p = j).card ≤ 12288 := by
    by_contra! bad
    obtain ⟨x,y⟩ := crowded d hs h scale cost (P.filter fun p => f p = j)
      (fun p hp => by
        obtain ⟨a,b,c⟩ := box p (mem_filter.mp hp).1
        exact ⟨a,b.le,c⟩)
      (fun p hp q hq => fiber_width d ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) bad
    omega
  have count := card_le_mul_card_image_of_maps_to hf 12288 hfib
  rw [card_range] at count
  unfold B at count
  exact count.trans_eq (by ring)

lemma one_hit {p x y n H : ℕ} (big : H < p*p) (hx : x ∈ Ioc n (n+H))
    (hy : y ∈ Ioc n (n+H)) (a : p*p ∣ x) (b : p*p ∣ y) : x=y := by
  have order {u v : ℕ} (hu : u ∈ Ioc n (n+H)) (hv : v ∈ Ioc n (n+H))
      (c : p*p ∣ u) (d : p*p ∣ v) : v ≤ u := by
    by_contra! lt
    have g := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub d c)
    obtain ⟨_,_⟩ := mem_Ioc.mp hu
    obtain ⟨_,_⟩ := mem_Ioc.mp hv
    omega
  exact le_antisymm (order hy hx b a) (order hx hy a b)

lemma band_bound {n H D S : ℕ} (d : 9 ≤ D) (hs : 4 ≤ S)
    (h : H ≤ 8*D) (scale : H ≤ S^3) (cost : H * D^2 ≤ 64*n)
    (easy : n ≤ D*S^6 ∨ n*D ≤ S^12) :
    ((Ioc n (n+H)).filter fun q => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ q).card ≤ 1572864 * S^2 := by
  let P := (Ico D (2*D)).filter (fun p => ∃ k, (n < k * p^2 ∧ k * p^2 ≤ n+H))
  have hp (p) (w : p ∈ P) : D ≤ p ∧ p < 2*D ∧ ∃ k, (n < k * p^2 ∧ k * p^2 ≤ n+H) := by
    have t := mem_filter.mp w
    exact ⟨(mem_Ico.mp t.1).1,(mem_Ico.mp t.1).2,t.2⟩
  apply le_trans _ (count_boxes (by omega) hs h scale cost easy _ hp)
  have data (x) (hx : x ∈ ((Ioc n (n+H)).filter fun q => ∃ p :
        ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ q)) : ∃ p ∈ P, p*p ∣ x := by
    obtain ⟨mem,p,_,le,lt,dv⟩ := mem_filter.mp hx
    refine ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨le,lt⟩,?_⟩,dv⟩
    obtain ⟨k,rfl⟩ := dv
    exact ⟨k, by simpa only [pow_two,mul_comm k] using mem_Ioc.mp mem⟩
  choose! p pm dv using data
  apply card_le_card_of_injOn p (fun x hx => pm x hx)
  intro x hx y hy e
  change p x = p y at e
  have w := (hp _ (pm x hx)).1
  exact one_hit (by nlinarith : H < p x*p x) (mem_filter.mp hx).1
    (mem_filter.mp hy).1 (dv x hx) (by rw [e]; exact dv y hy)

lemma cofactor_space {k p r n h : ℕ} (lo : h ≤ p) (first : n < k*p^2)
    (diff : p < r) (rem : p%4 = r%4) : n+8*h < k*r^2 := by
  have dist : p+4 ≤ r := by omega
  have kp : 1 ≤ k := by
    by_contra! z
    have : k = 0 := by omega
    simp [this] at first
  have : 8*h + p^2 ≤ r^2 := by nlinarith
  have x := Nat.mul_le_mul_left k this
  have y := Nat.mul_le_mul_right (8*h) kp
  rw [mul_add] at x
  omega

lemma low_card (n h : ℕ) : ((Ioc n (n+8*h)).filter fun q =>
        ∃ p k : ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=q).card ≤ h/2 + 8 := by
  have get (x) (hx : x ∈ ((Ioc n (n+8*h)).filter fun q => ∃ p k : ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=q)) :
      ∃ p k : ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=x := (mem_filter.mp hx).2
  choose! p k hd ku eq using get
  have mem (x) (hx : x ∈ ((Ioc n (n+8*h)).filter fun q => ∃ p k : ℕ, h ≤ p
        ∧ k ≤ h/8+1 ∧ k*p^2=q)) : n < k x * (p x)^2 ∧ k x * (p x)^2 ≤ n+8*h := by
    rw [eq x hx]
    exact mem_Ioc.mp (mem_filter.mp hx).1
  let f := fun x => 4*k x + p x%4
  have maps (x) (hx : x ∈ ((Ioc n (n+8*h)).filter fun q => ∃ p k :
        ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=q)) : f x ∈ range (h/2+8) := by
    have := ku x hx
    rw [mem_range]
    unfold f
    omega
  rw [← card_range (h/2+8)]
  apply card_le_card_of_injOn f (fun x hx => maps x hx)
  intro x hx y hy e
  change 4*k x + p x%4 = 4*k y + p y%4 at e
  have kk : k x = k y := by omega
  have m : p x%4 = p y%4 := by omega
  have u := mem x hx
  have v := mem y hy
  rw [← kk] at v
  rcases lt_trichotomy (p x) (p y) with lt|same|gt
  · exact False.elim ((not_lt_of_ge v.2) (cofactor_space (hd x hx) u.1 lt m))
  · exact (eq x hx).symm.trans (by rw [same,kk,eq y hy])
  exact False.elim ((not_lt_of_ge u.2) (cofactor_space (hd y hy) v.1 gt m.symm))

lemma into_low {x n h p D : ℕ} (hh : 9 ≤ h) (hd : h ≤ D) (le : D ≤ p)
    (high : 64*n < 8*h*D^2)
    (hx : x ∈ Ioc n (n+8*h)) (dv : p*p ∣ x) : x ∈ ((Ioc n (n+8*h)).filter
        fun q => ∃ p k : ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=q) := by
  obtain ⟨k,rfl⟩ := dv
  have eq : k*p^2=p*p*k := by ring
  refine mem_filter.mpr ⟨hx,p,k,hd.trans le,?_,eq⟩
  have dp : D^2 ≤ p^2 := by gcongr
  have dd : 8*h ≤ D^2 := by nlinarith
  have lim := (mem_Ioc.mp hx).2
  rw [← eq] at lim
  have small : (8*k)*D^2 ≤ (h+8)*D^2 := by
    have h₀ : k * D^2 ≤ n + D^2 :=
      (Nat.mul_le_mul_left k dp).trans (lim.trans <| Nat.add_le_add_left dd n)
    rw [mul_assoc,add_mul]
    rw [mul_assoc] at high
    omega
  have : 8*k ≤ h+8 :=
    Nat.le_of_mul_le_mul_right small (Nat.pow_pos (by omega : 0 < D))
  omega

lemma dyad {p h m : ℕ} (hh : 0 < h) (lo : h ≤ p) (up : p ≤ 2^m) :
    ∃ j ∈ range (m+1), h*2^j ≤ p ∧ p < 2*(h*2^j) := by
  let j := Nat.log 2 (p/h)
  have pos : 0 < p/h := (Nat.div_pos lo hh)
  have a : 2^j ≤ p/h := Nat.pow_log_le_self 2 pos.ne'
  have b : p/h < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small : 2^j ≤ 2^m := a.trans ((Nat.div_le_self ..).trans up)
  have jm : j ≤ m := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp small
  refine ⟨j,mem_range.mpr (by omega),?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hh).mp a
  have t := (Nat.div_lt_iff_lt_mul hh).mp b
  exact lt_of_lt_of_eq t (by ring)

lemma dyad_low {j : ℕ} (h : ℕ) : h ≤ h*2^j :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma dyadic_sum {m n h : ℕ} (hh : 9 ≤ h) (cap : n ≤ 2^m) (bound : ℕ → ℕ)
    (bands : ∀ j ∈ range (m+1), 8*h*(h*2^j)^2 ≤ 64*n →
      ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card ≤ bound j) :
    ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p
        ∧ p*p ∣ q).card ≤ h/2+8 + ∑ j ∈ range (m+1), bound j := by
  let B := fun j : ℕ =>
    if 8*h*(h*2^j)^2 ≤ 64*n then ((Ioc n (n+8*h)).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q) else ∅
  have cover : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q) ⊆
        ((Ioc n (n+8*h)).filter fun q => ∃ p k : ℕ, h ≤ p ∧ k ≤ h/8+1 ∧ k*p^2=q) ∪ (range (m+1)).biUnion B := by
    intro x hx
    obtain ⟨mem,p,pr,big,dv⟩ := mem_filter.mp hx
    have px : p*p ≤ x := Nat.le_of_dvd (by have := (mem_Ioc.mp mem).1; omega) dv
    have pn : p ≤ n := by
      have t := (mem_Ioc.mp mem).2
      nlinarith
    obtain ⟨j,hj,dp,pd⟩ := dyad (by omega : 0 < h) big.le (pn.trans cap)
    by_cases cost : 8*h*(h*2^j)^2 ≤ 64*n
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨j,hj,?_⟩
      simp only [B,if_pos cost]
      exact mem_filter.mpr ⟨mem,p,pr,dp,pd,dv⟩
    exact mem_union_left _ (into_low hh (dyad_low _) dp (by omega) mem dv)
  apply le_trans ((card_le_card cover).trans (card_union_le ..))
  apply Nat.add_le_add (low_card n h)
  refine le_trans card_biUnion_le ?_
  apply sum_le_sum
  intro j hj
  unfold B
  split
  · exact bands j hj ‹_›
  simp

/-
Sum over bands D = h 2^j. For n ≤ 2^(9r) with h between 2^(32+2r) and
2^(34+2r), the transition between the two determinant bounds occurs near
j = r−32. Reduce the exponent of S by one for every twelve indices away
from there. Each level occurs at most 24 times. The remaining bands with
very small cofactors have already been included in low_card.
-/

lemma power_regime {h n r j : ℕ} (hr : 64 ≤ r)
    (lo : 2^(32+2*r) ≤ h) (hi : h ≤ 2^(34+2*r)) (up : n ≤ 2^(9*r))
    (cost : 8*h*(h*2^j)^2 ≤ 64*n) :
    4 ≤ 2^(r+1 - ((j-(r-32)) + (r-32-j))/12) ∧ 8*h ≤ (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^3 ∧
      (n ≤ h*2^j*(2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^6 ∨ n*(h*2^j)
          ≤ (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^12) := by
  have ij : 3+3*(32+2*r)+2*j ≤ 6+9*r := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    calc
      _ = 8*2^(32+2*r)*(2^(32+2*r)*2^j)^2 := by ring
      _ ≤ 8*h*(h*2^j)^2 := by gcongr
      _ ≤ 64*n := cost
      _ ≤ 64*2^(9*r) := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · change 2^2 ≤ 2^(r+1 - ((j-(r-32)) + (r-32-j))/12)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 8*2^(34+2*r) := by gcongr
      _ = 2^(3+(34+2*r)) := by ring
      _ ≤ 2^((r+1 - ((j-(r-32)) + (r-32-j))/12)*3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]
  by_cases side : r-32 ≤ j
  · left
    calc
      _ ≤ 2^(9*r) := up
      _ ≤ 2^((32+2*r)+j+(r+1 - ((j-(r-32)) + (r-32-j))/12)*6) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^(32+2*r)*2^j*(2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^6 := by rw [pow_add,pow_add,pow_mul]
      _ ≤ _ := by gcongr
  right
  calc
    _ ≤ 2^(9*r)*(2^(34+2*r)*2^j) := by gcongr
    _ = 2^(9*r+(34+2*r+j)) := by rw [pow_add 2 (9*r),pow_add 2 (34+2*r)]
    _ ≤ 2^((r+1 - ((j-(r-32)) + (r-32-j))/12)*12) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]

lemma level_fibers (r i : ℕ) :
    ((range (9*r+1)).filter fun j => (r+1 - ((j-(r-32)) + (r-32-j))/12) = i).card ≤ 24 := by
  let f := fun j : ℕ => if j < r-32 then j%12 else 12+j%12
  rw [← card_range 24]
  apply card_le_card_of_injOn f
  · intro j _
    exact mem_range.mpr (by unfold f; split <;> omega)
  intro j hj k hk e
  obtain ⟨j1,j2⟩ := mem_filter.mp hj
  obtain ⟨k1,k2⟩ := mem_filter.mp hk
  rw [mem_range] at j1 k1
  unfold f at e
  split at e <;> split at e <;> omega

lemma sum_four (r : ℕ) : ∑ i ∈ range (r+1), (4:ℕ)^i ≤ 2*4^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,pow_succ]
    omega

lemma level_sum (r : ℕ) :
    (∑ j ∈ range (9*r+1), (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^2) ≤ 192*4^r := by
  have maps : Set.MapsTo (fun j => (r+1 - ((j-(r-32)) + (r-32-j))/12))
        (range (9*r+1) : Set ℕ) (range ((r+1)+1) : Set ℕ) :=
    fun j _ => mem_range.mpr (by dsimp only; omega)
  calc
    _ = ∑ i ∈ range ((r+1)+1), ∑ j ∈ (range (9*r+1)).filter (fun j => (r+1 - ((j-(r-32)) + (r-32-j))/12) = i),
        (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^2 := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ i ∈ range ((r+1)+1), 24*4^i := by
      apply sum_le_sum
      intro i _
      have h (j : ℕ) (hj : j ∈ (range (9*r+1)).filter (fun j => (r+1 - ((j-(r-32)) + (r-32-j))/12) = i)) :
          (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^2 = 4^i := by
        rw [(mem_filter.mp hj).2,← pow_mul,mul_comm i,pow_mul,show (2:ℕ)^2=4 by decide]
      rw [sum_congr rfl h,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (level_fibers r i)
    _ ≤ 192*4^r := by
      rw [← mul_sum]
      have u := sum_four (r+1)
      rw [pow_succ] at u
      omega

lemma select_level {h n : ℕ} (hh : 2^160 ≤ h) (size : 2^306*n^2 ≤ h^9) :
    ∃ r : ℕ, 64 ≤ r ∧ 2^(32+2*r) ≤ h ∧ h ≤ 2^(34+2*r) ∧ n ≤ 2^(9*r) := by
  let r := (Nat.log 2 h - 32) / 2
  have pos : 0 < h := by omega
  have e : 160 ≤ Nat.log 2 h := (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr hh
  have lo : 2^(32+2*r) ≤ h := le_trans
    (Nat.pow_le_pow_right (by decide) (show 32+2*r ≤ Nat.log 2 h by unfold r; omega))
    (Nat.pow_log_le_self 2 pos.ne')
  have hi : h ≤ 2^(34+2*r) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
  refine ⟨r,by unfold r; omega,lo,hi,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^306)
  calc
    _ ≤ h^9 := size
    _ ≤ (2^(34+2*r))^9 := by gcongr
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      omega

/-- A uniform large-square bound of order n^(2/9) in the interval length. -/
lemma nine_halves {n h : ℕ} (hh : 2^160 ≤ h) (size : 2^306*n^2 ≤ h^9) :
    ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h := by
  obtain ⟨r,hr,lo,hi,cap⟩ := select_level hh size
  let b := fun j => 1572864 * (2^(r+1 - ((j-(r-32)) + (r-32-j))/12))^2
  have cover (j) (_ : j ∈ range (9*r+1)) (cost : 8*h*(h*2^j)^2 ≤ 64*n) :
      ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card ≤ b j := by
    obtain ⟨hs,scale,side⟩ := power_regime hr lo hi cap cost
    have dl : h ≤ h * 2^j := dyad_low h
    exact band_bound (by omega) hs (by omega) scale cost side
  apply lt_of_le_of_lt (dyadic_sum (by omega) cap b cover)
  unfold b
  rw [← mul_sum]
  have u := level_sum r
  have z : 4294967296*4^r ≤ h := by
    rw [show (4:ℕ)^r = 2^(2*r) by rw [pow_mul]; rfl]
    rw [pow_add] at lo
    exact lo
  omega

theorem H1_holds : H1 := fun _ _ hh size => nine_halves hh size

/-
Finite intervals of starts. For a specified set of k offsets record
their prime witnesses and the quotient of the translated start by D^(2k).
Two starts with the same witnesses differ by a multiple of the product
of their k distinct prime squares. This makes the record injective.
Double count the k-element subsets and choose the least positive k
with D^k ≥ 2^(4r).
-/

lemma offsets_card (n H D : ℕ) : ((Ioc 0 H).filter fun i => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i).card
        = ((Ioc n (n+H)).filter fun q => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ q).card := by
  apply card_bij' (fun i _ => n+i) (fun x _ => x-n)
  · intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    obtain ⟨_,_⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),e⟩
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨_,_⟩ := mem_Ioc.mp h
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega),?_⟩
    rwa [show n+(x-n) = x by omega]
  · intro i _
    omega
  intro x hx
  have := (mem_Ioc.mp (mem_filter.mp hx).1).1
  omega

lemma divide_all {ι : Type*} (s : Finset ι) (u : ι → ℕ) (z : ℕ)
    (co : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (u i).Coprime (u j))
    (dv : ∀ i ∈ s, u i ∣ z) : (∏ i ∈ s, u i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have top := mem_insert_self i s
    have cop : (u i).Coprime (∏ j ∈ s,u j) :=
      Nat.Coprime.prod_right fun j hj => co i top j (mem_insert_of_mem hj)
        (fun same => hi (same ▸ hj))
    apply cop.mul_dvd_of_dvd_of_dvd (dv i top)
    exact ih (fun a ha b hb => co a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun a ha => dv a (mem_insert_of_mem ha))

lemma far_apart {D m n H : ℕ} (s : Finset ℕ) (p : s → ℕ)
    (big : H < D^2)
    (ok : ∀ i, i.val ∈ Ioc 0 H ∧ (p i).Prime ∧ D ≤ p i ∧
      p i*p i ∣ m+i.val ∧ p i*p i ∣ n+i.val) (lt : m < n) :
    (D^s.card)^2 ≤ n-m := by
  have inj : Function.Injective p := by
    intro i j h
    obtain ⟨mi,_,di,dv,_⟩ := ok i
    obtain ⟨mj,_,_,dv',_⟩ := ok j
    have tag : H < p i*p i := big.trans_le (by rw [←pow_two]; gcongr)
    have a := mem_Ioc.mp mi
    have b := mem_Ioc.mp mj
    have ii := one_hit tag (show m+i.val ∈ Ioc m (m+H) from mem_Ioc.mpr (by omega))
      (show m+j.val ∈ Ioc m (m+H) from mem_Ioc.mpr (by omega)) dv (by rw [h]; exact dv')
    exact Subtype.ext (Nat.add_left_cancel ii)
  have cop (i : s) (_ : i ∈ univ) (j : s) (_ : j ∈ univ) (ne : i ≠ j) :
      (p i ^ 2).Coprime (p j ^ 2) :=
    (((Nat.coprime_primes (ok i).2.1 (ok j).2.1).mpr (inj.ne ne)).pow_left 2).pow_right 2
  have dv (i : s) (_ : i ∈ univ) : (p i)^2 ∣ n-m := by
    have d := Nat.dvd_sub (ok i).2.2.2.2 (ok i).2.2.2.1
    rwa [Nat.add_sub_add_right,← pow_two] at d
  have a := divide_all univ (fun i => p i ^ 2) (n-m) cop dv
  apply le_trans _ (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) a)
  have w : ∏ _ : s,D^2 ≤ ∏ i : s,p i^2 := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    Nat.pow_le_pow_left (ok i).2.2.1 2
  simpa only [prod_const, card_univ, Fintype.card_coe, ← pow_mul, mul_comm 2 s.card] using w

lemma assignment_bound {D A X H : ℕ} (big : H < D^2) (s T : Finset ℕ)
    (cap : ∀ n ∈ T, A ≤ n ∧ n ≤ A+X) :
    (T.filter fun n => s ⊆ ((Ioc 0 H).filter fun i => ∃ p : ℕ, p.Prime ∧ D
        ≤ p ∧ p < 2*D ∧ p*p ∣ n+i)).card ≤ D^s.card * (X / (D^s.card)^2 + 1) := by
  let V := T.filter fun n => s ⊆ ((Ioc 0 H).filter fun i => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i)
  let P := Ico D (2*D)
  have data (x : V) (i : s) :
      ∃ p : P, i.val ∈ Ioc 0 H ∧ p.val.Prime ∧ D ≤ p.val ∧ p.val*p.val ∣ x.val+i.val := by
    have u := (mem_filter.mp x.property).2 i.property
    obtain ⟨a,p,b,c,d,e⟩ := mem_filter.mp u
    exact ⟨⟨p,mem_Ico.mpr ⟨c,d⟩⟩,a,b,c,e⟩
  choose p ok using data
  let M := (D^s.card)^2
  have dp : 0 < D := by by_contra! d; simp [show D=0 by omega] at big
  have mp : 0 < M := by unfold M; positivity
  let W := (univ : Finset (s → P)) ×ˢ range (X / M + 1)
  let f : V → W := fun x => ⟨(p x,(x.val-A)/M),mem_product.mpr ⟨mem_univ _,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (by have h := cap x.val (mem_filter.mp x.property).1; omega : x.val-A ≤ X)))⟩⟩
  have step (x y : V) (eq : f x = f y) : y.val ≤ x.val := by
    by_contra! lt
    have e : (p x,(x.val-A)/M) = (p y,(y.val-A)/M) := congrArg Subtype.val eq
    have ab := Prod.mk.inj e
    have sep : M ≤ y.val-x.val := by
      apply far_apart s (fun i => (p x i).val) big _ lt
      intro i
      obtain ⟨a,b,c,d⟩ := ok x i
      refine ⟨a,b,c,d,?_⟩
      rw [ab.1]
      exact (ok y i).2.2.2
    have bound := (Nat.div_lt_iff_lt_mul mp).mp
      (show (y.val-A)/M < (x.val-A)/M + 1 from Nat.lt_succ_of_le ab.2.ge)
    rw [Nat.succ_mul] at bound
    have := Nat.div_mul_le_self (x.val-A) M
    have c := cap x.val (mem_filter.mp x.property).1
    omega
  have inj : Function.Injective f :=
    fun x y eq => Subtype.ext (le_antisymm (step y x eq.symm) (step x y eq))
  have cnt := card_le_card_of_injective inj
  have pc : P.card = D := by unfold P; rw [Nat.card_Ico]; omega
  simpa only [W,M,card_product,card_univ,Fintype.card_fun,Fintype.card_coe,pc,card_range] using cnt

lemma incidence_bound {D A X H L : ℕ} (big : H < D^2) (k : ℕ) (T : Finset ℕ)
    (cap : ∀ n ∈ T, A ≤ n ∧ n ≤ A+X) (hit : ∀ n ∈ T, L ≤ ((Ioc n (n+H)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ q).card) :
    T.card * L.choose k ≤ H.choose k * (D^k * (X / (D^k)^2+1)) := by
  let F := (Ioc 0 H).powersetCard k
  have exact_count (n) : (F.filter (fun s => s ⊆ ((Ioc 0 H).filter
        fun i => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i))) =
      ((Ioc 0 H).filter fun i => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i).powersetCard k := by
    ext s
    have sub : ((Ioc 0 H).filter fun i => ∃ p : ℕ, p.Prime ∧ D
        ≤ p ∧ p < 2*D ∧ p*p ∣ n+i) ⊆ Ioc 0 H := filter_subset ..
    simp only [F,mem_filter,mem_powersetCard]
    exact ⟨fun w => ⟨w.2,w.1.2⟩, fun w => ⟨⟨w.1.trans sub,w.2⟩,w.1⟩⟩
  calc
    _ = ∑ _n ∈ T,L.choose k := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ n ∈ T, (F.filter fun s => s ⊆ ((Ioc 0 H).filter fun i =>
        ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i)).card := by
      apply sum_le_sum
      intro n hn
      rw [exact_count,card_powersetCard,offsets_card]
      exact Nat.choose_le_choose k (hit n hn)
    _ = ∑ s ∈ F, (T.filter fun n => s ⊆ ((Ioc 0 H).filter fun i =>
        ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ n+i)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _s ∈ F, D^k * (X / (D^k)^2+1) := by
      apply sum_le_sum
      intro s hs
      have eq : s.card = k := (mem_powersetCard.mp hs).2
      simpa only [eq] using assignment_bound big s T cap
    _ = _ := by simp [F]

lemma choose_ratio {H L C k : ℕ} (q : H ≤ C*(L+1-k)) :
    H.choose k ≤ C^k*L.choose k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  calc
    _ = H.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose H k).symm
    _ ≤ H^k := Nat.descFactorial_le_pow H k
    _ ≤ (C*(L+1-k))^k := by gcongr
    _ = C^k*(L+1-k)^k := mul_pow ..
    _ ≤ C^k*L.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial L k)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

lemma pick_order {D r : ℕ} (lo : 2 ≤ D) (hi : D ≤ 2^(8*r)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12*r+1 ∧ 2^(4*r) ≤ D^k ∧ D^k ≤ 2^(8*r) := by
  have ex : ∃ k : ℕ, 1 ≤ k ∧ 2^(4*r) ≤ D^k :=
    ⟨4*r+1,by omega,by gcongr <;> omega⟩
  let k := Nat.find ex
  have spec : 1 ≤ k ∧ 2^(4*r) ≤ D^k := Nat.find_spec ex
  have ub : k ≤ 4*r+1 := Nat.find_min' ex ⟨by omega,by gcongr <;> omega⟩
  refine ⟨k,spec.1,by omega,spec.2,?_⟩
  by_cases one : k=1
  · rw [one,pow_one]
    exact hi
  have left : D^(k-1) < 2^(4*r) := by
    by_contra! w
    have z : k ≤ k-1 := Nat.find_min' ex ⟨by omega,w⟩
    omega
  calc
    _ ≤ D^((k-1)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (D^(k-1))^2 := pow_mul ..
    _ ≤ (2^(4*r))^2 := by gcongr
    _ = 2^(8*r) := by rw [← pow_mul, show 4*r*2=8*r by omega]

lemma small_factor {D k r t : ℕ} (tp : 0 < t) (wide : (64*t)^16 ≤ D) (kp : 1 ≤ k)
    (cap : D^k ≤ 2^(8*r)) : 2*t*(64*t)^k ≤ 2^r := by
  have lower : 2*t ≤ (64*t)^k := le_trans (by omega) (Nat.le_self_pow (by omega) (64*t))
  have q : ((64*t)^k)^2 ≤ 2^r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    calc
      _ = ((64*t)^16)^k := by
        rw [← pow_mul,← pow_mul,← pow_mul,show k*(2*8)=16*k by omega]
      _ ≤ D^k := Nat.pow_le_pow_left wide _
      _ ≤ 2^(8*r) := cap
      _ = _ := by rw [mul_comm 8 r,pow_mul]
  exact (Nat.mul_le_mul_right _ lower).trans (by rw [←pow_two]; exact q)

lemma enough_hits {h t k : ℕ} (tp : 0 < t) (wide : (64*t)^16 ≤ h)
    (kt : k ≤ t) : k ≤ h/(4*t) ∧ 8*h ≤ 64*t*(h/(4*t)+1-k) := by
  have v : 8*t*k ≤ h := calc
    _ ≤ 64*t*(64*t) := by gcongr <;> omega
    _ = (64*t)^2 := by ring
    _ ≤ (64*t)^16 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ ≤ h := wide
  have kl : k ≤ h/(4*t) := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*t)).mpr (by
    rw [mul_comm k]
    exact (Nat.mul_le_mul_right _ (by omega : 4*t ≤ 8*t)).trans v)
  refine ⟨kl,?_⟩
  have q := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*t)).mp
    (show h/(4*t)<h/(4*t)+1 by omega)
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith only [v,q]

lemma order_cost {r E : ℕ} (lo : 2^(4*r) ≤ E) (hi : E ≤ 2^(8*r)) :
    E * (2^(12*r)/E^2+1) ≤ 2 * 2^(8*r) := by
  have ep : 0 < E := lt_of_lt_of_le (by positivity) lo
  have half : E * (2^(12*r)/E^2) ≤ 2^(8*r) := by
    apply Nat.le_of_mul_le_mul_right _ ep
    calc
      _ = 2^(12*r)/E^2 * E^2 := by ring
      _ ≤ 2^(12*r) := Nat.div_mul_le_self ..
      _ = 2^(8*r)*2^(4*r) := by rw [←pow_add,show 8*r+4*r=12*r by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  rw [mul_add,mul_one]
  omega

lemma few_starts {h D A r t : ℕ} (tr : 12*r+1 ≤ t) (wide : (64*t)^16 ≤ h) (hd : h ≤ D)
    (top : D ≤ 2^(8*r)) (T : Finset ℕ) (cap : ∀ n ∈ T, A ≤ n ∧ n ≤ A+2^(12*r))
    (hit : ∀ n ∈ T, h/(4*t) ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p < 2*D ∧ p*p ∣ q).card) :
    t * T.card ≤ 2^(9*r) := by
  have tp : 0 < t := by omega
  have hh : 64 ≤ h := le_trans (by omega : 64 ≤ 64*t)
    ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans wide)
  have big : 8*h < D^2 := by nlinarith
  obtain ⟨k,kp,kt,lo,hi⟩ := pick_order (by omega : 2 ≤ D) top
  obtain ⟨kl,comp⟩ := enough_hits tp wide (kt.trans tr)
  have mult := small_factor tp (wide.trans hd) kp hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos kl)
  let L := h/(4*t)
  calc
    _ = t * (T.card * L.choose k) := by rw [mul_assoc]
    _ ≤ t * ((8*h).choose k*(D^k*(2^(12*r)/(D^k)^2+1))) :=
      Nat.mul_le_mul_left t (incidence_bound big k T cap hit)
    _ ≤ t * (( (64*t)^k * L.choose k)*(2*2^(8*r))) :=
      Nat.mul_le_mul_left t (Nat.mul_le_mul (choose_ratio comp) (order_cost lo hi))
    _ = (2*t*(64*t)^k) * 2^(8*r) * L.choose k := by ring
    _ ≤ 2^r * 2^(8*r) * L.choose k := by gcongr
    _ = _ := by rw [←pow_add,show r+8*r=9*r by omega]

lemma heavy_band {h n m : ℕ} (hh : 64 ≤ h) (cap : n ≤ 2^m)
    (bad : h ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card) :
    ∃ j ∈ range (m+1), 8*h*(h*2^j)^2 ≤ 64*n ∧
      h/(4*(m+1)) ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p :
          ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card := by
  by_contra! none
  have b := dyadic_sum (by omega) cap (fun _ => h/(4*(m+1))) (h:=h)
    (fun j hj cost => (none j hj cost).le)
  rw [sum_const,card_range,smul_eq_mul] at b
  have w := Nat.mul_div_le h (4*(m+1))
  rw [mul_assoc] at w
  omega

/-- A bound on actual starts in the initial interval, with the incomplete periods included. -/
lemma exceptions {h r : ℕ} (wide : (64*(12*r+1))^16 ≤ h) :
    ((Icc 0 (2^(12*r))).filter fun n => h ≤ ((Ioc n (n+8*h)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card).card ≤ 2^(9*r) := by
  have hh : 64 ≤ h := le_trans (by omega : 64 ≤ 64*(12*r+1))
    ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans wide)
  let W := Icc 0 (2^(12*r))
  let B := fun j => W.filter fun n => 8*h*(h*2^j)^2 ≤ 64*n ∧
    h/(4*(12*r+1)) ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card
  have cover : (W.filter fun n => h ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p :
        ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card) ⊆ (range (12*r+1)).biUnion B := by
    intro n hn
    obtain ⟨hn,bad⟩ := mem_filter.mp hn
    obtain ⟨j,hj,a,b⟩ := heavy_band hh (mem_Icc.mp hn).2 bad
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,a,b⟩⟩
  have lim (j : ℕ) (_ : j ∈ range (12*r+1)) : (B j).card ≤ 2^(9*r)/(12*r+1) := by
    rcases (B j).eq_empty_or_nonempty with emp|⟨x,hx⟩
    · simp [emp]
    have hd : h*2^j ≤ 2^(6*r) := by
      have w := mem_filter.mp hx
      have c := (mem_Icc.mp w.1).2
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
      calc
        _ ≤ 8*h*(h*2^j)^2 := by gcongr; omega
        _ ≤ 64*x := w.2.1
        _ ≤ 64*2^(12*r) := by gcongr
        _ = _ := by rw [←pow_mul,show 6*r*2=12*r by omega]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 12*r+1)).mpr
    rw [mul_comm]
    exact few_starts (A:=0) (r:=r) le_rfl wide (dyad_low h)
      (hd.trans (Nat.pow_le_pow_right (by decide) (by omega))) (B j)
      (fun n hn => by simpa only [zero_add] using mem_Icc.mp (mem_filter.mp hn).1)
      (fun n hn => (mem_filter.mp hn).2.2)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ range (12*r+1),2^(9*r)/(12*r+1) := sum_le_sum lim
    _ ≤ _ := by rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_div_le ..

/-- A square exceeding h^4 in the polynomial product forces a square exceeding
h^2 on one of the two values after multiplication by the fixed gap. -/
lemma split_square {x g d h : ℕ} (hd : h^2 < d) (dv : d^2 ∣ x*(x+g)) :
    (∃ u : ℕ, h < u ∧ u^2 ∣ g*x) ∨ (∃ u : ℕ, h < u ∧ u^2 ∣ g*(x+g)) := by
  have dp : 0 < d := Nat.zero_lt_of_lt hd
  have dc : d ∣ x*(x+g) := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dv
  have co := Nat.gcd_mul_right_dvd_mul_gcd d x (x+g)
  rw [Nat.gcd_eq_left dc] at co
  have bound := Nat.le_of_dvd (Nat.mul_pos
    (Nat.gcd_pos_of_pos_left x dp) (Nat.gcd_pos_of_pos_left (x+g) dp)) co
  by_cases a : h < d.gcd x
  · left
    refine ⟨d.gcd x,a,?_⟩
    have f := Nat.dvd_sub ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d x) 2).trans dv)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right d x) 2)
    rwa [mul_add,← pow_two,Nat.add_sub_cancel_left,mul_comm] at f
  right
  have b : h < d.gcd (x+g) := by
    by_contra! bad
    have := bound.trans (Nat.mul_le_mul (le_of_not_gt a) bad)
    rw [← pow_two] at this
    omega
  refine ⟨d.gcd (x+g),b,?_⟩
  have f := Nat.dvd_sub (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right d (x+g)) 2)
    ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d (x+g)) 2).trans dv)
  rwa [pow_two (x+g),add_mul,Nat.add_sub_cancel_left] at f

lemma telescoping (L h B : ℕ) (hp : 0 < h) :
    (∑ i ∈ range B, L / (h+i+1)^2) + L/(h+B) ≤ L/h := by
  induction B with
  | zero => simp
  | succ b ih =>
    let d := h+b
    have dp : 0 < d := by unfold d; omega
    let q := L/(d+1)
    have step : L/(d+1)^2 + q ≤ L/d := by
      rw [pow_two,← Nat.div_div_eq_div_mul]
      apply (Nat.le_div_iff_mul_le dp).mpr
      change (q/(d+1)+q)*d ≤ L
      rw [add_mul]
      have v : q/(d+1)*d ≤ q :=
        (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)
      calc
        _ ≤ q + q*d := Nat.add_le_add_right v _
        _ = q*(d+1) := by ring
        _ ≤ _ := Nat.div_mul_le_self L (d+1)
    rw [sum_range_succ,add_assoc,← add_assoc h b 1]
    exact (Nat.add_le_add_left step _).trans ih

lemma multiple_bound (a L b : ℕ) (bp : 0 < b) :
    ((Ioc a (a+L)).filter fun x => b ∣ x).card ≤ L/b + (if a=0 then 0 else 1) := by
  have ub : ((Ioc a (a+L)).filter fun x => b ∣ x).card ≤ (Ioc (a/b) ((a+L)/b)).card := by
    apply card_le_card_of_injOn (fun x => x/b)
    · intro x hx
      obtain ⟨h,dv⟩ := mem_filter.mp hx
      obtain ⟨lt,le⟩ := mem_Ioc.mp h
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul bp).mpr
        (by rwa [Nat.div_mul_cancel dv]),Nat.div_le_div_right le⟩
    intro x hx y hy eq
    exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
      ((congrArg (fun a => a*b) eq).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  apply ub.trans
  rw [Nat.card_Ioc]
  by_cases z : a=0
  · simp [z]
  rw [if_neg z,Nat.add_div bp]
  generalize L/b = q
  generalize a/b = v
  split <;> omega

lemma heavy_bound (a L h : ℕ) (hp : 0 < h) :
    ((Ioc a (a+L)).filter fun x => ∃ u : ℕ, h < u ∧ u^2 ∣ x).card ≤ L/h + (if a=0 then 0 else Nat.sqrt (a+L)) := by
  let B := Nat.sqrt (a+L)
  let F := fun i => (Ioc a (a+L)).filter fun x => (h+i+1)^2 ∣ x
  have cover : ((Ioc a (a+L)).filter fun x => ∃ u : ℕ, h < u ∧ u^2 ∣ x) ⊆ (range B).biUnion F := by
    intro x hx
    obtain ⟨mem,u,w,dv⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    have t : u ≤ B := Nat.le_sqrt.mpr (by rw [←pow_two]; exact (Nat.le_of_dvd (by omega) dv).trans hi)
    apply mem_biUnion.mpr
    refine ⟨u-h-1,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,?_⟩⟩
    rwa [show h+(u-h-1)+1 = u by omega]
  calc
    _ ≤ _ := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ i ∈ range B,(L/(h+i+1)^2 + (if a=0 then 0 else 1)) :=
      sum_le_sum fun _ _ => multiple_bound a L _ (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
      have t := telescoping L h B hp
      apply Nat.add_le_add ((Nat.le_add_right ..).trans t)
      split <;> simp [B]

/-
For a translated run the roots may be much larger than in the initial
interval. Above 2S² in an interval of length 2S⁴ ending by S⁹, label by
the root below S³. For larger roots use the cofactor k alone if k ≥ S
and also the root modulo S if k < S.
-/

lemma cofactor_info {S p k : ℕ} (sp : 1 ≤ S) (big : S^3 ≤ p) (cap : k*p^2 ≤ S^9) :
    k ≤ S^3 := by
  have pos : 0 < S := sp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (S^3)^2)
  calc
    _ ≤ k*p^2 := by gcongr
    _ ≤ S^9 := cap
    _ = _ := by ring

lemma label_info {S p k : ℕ} (sp : 1 ≤ S) :
    k < S → S^3+(k*S+p%S) < 2*S^3 := by
  intro kt
  have lt := Nat.mul_le_mul_right S (show k+1 ≤ S from kt)
  rw [Nat.succ_mul] at lt
  have t : S*S ≤ S^3 := by rw [← pow_two]; exact Nat.pow_le_pow_right sp (by decide)
  have e := Nat.mod_lt p sp
  omega

lemma label_ok {S p k : ℕ} (sp : 1 ≤ S) (cap : k*p^2 ≤ S^9) :
        (if p < S^3 then p else if k < S then S^3+(k*S+p%S) else 2*S^3+k) ≤ 3*S^3 := by
  split
  · omega
  next ge =>
    have kl := cofactor_info sp (le_of_not_gt ge) cap
    have m := label_info (p:=p) (k:=k) sp
    split <;> omega

lemma equal_label {S p q k l : ℕ} (sp : 1 ≤ S)
    (e : (if p < S^3 then p else if k < S then S^3+(k*S+p%S) else 2*S^3+k) =
         (if q < S^3 then q else if l < S then S^3+(l*S+q%S) else 2*S^3+l)) :
    p=q ∨ S^3 ≤ p ∧ S^3 ≤ q ∧ k=l ∧ (S ≤ k ∨ p%S=q%S) := by
  have one := label_info (p:=p) (k:=k) sp
  have two := label_info (p:=q) (k:=l) sp
  by_cases u : p < S^3
  · rw [if_pos u] at e
    split at e
    · exact Or.inl e
    split at e <;> omega
  by_cases v : q < S^3
  · rw [if_pos v,if_neg u] at e
    split at e <;> omega
  right
  refine ⟨le_of_not_gt u,le_of_not_gt v,?_⟩
  rw [if_neg u,if_neg v] at e
  split at e <;> split at e
  · have i : k ≤ l := by
      by_contra! r
      have j := Nat.mul_le_mul_right S (show l+1 ≤ k from r)
      rw [Nat.succ_mul] at j
      have := Nat.mod_lt q sp
      omega
    have j : l ≤ k := by
      by_contra! r
      have j := Nat.mul_le_mul_right S (show k+1 ≤ l from r)
      rw [Nat.succ_mul] at j
      have := Nat.mod_lt p sp
      omega
    have same := le_antisymm i j
    subst l
    omega
  all_goals omega

lemma root_distance {A S p q k : ℕ} (ap : A < k*p^2)
    (bq : k*q^2 ≤ A+2*S^4) (big : S^3 ≤ p)
    (cases : S ≤ k ∨ p%S=q%S) : q ≤ p := by
  by_contra! lt
  have kp : 1 ≤ k := by
    by_contra! z
    simp [show k=0 by omega] at ap
  have w : S ≤ k*(q-p) := by
    rcases cases with kl|e
    · exact kl.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt lt))
    have sl : S ≤ q-p := by
      have h : S ∣ q-p := (Nat.modEq_iff_dvd' lt.le).mp e
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt lt) h
    exact sl.trans (Nat.le_mul_of_pos_left _ kp)
  have kq : k*p^2+2*S^4 ≤ k*q^2 := calc
    _ = k*p^2 + 2*S*S^3 := by ring
    _ ≤ k*p^2 + 2*(k*(q-p))*p := by gcongr
    _ ≤ k*q^2 := by
      have r : q = p+(q-p) := (Nat.add_sub_of_le lt.le).symm
      nth_rw 2 [r]
      nlinarith only [Nat.zero_le (k*(q-p)^2)]
  omega

lemma high_card {A S : ℕ} (sp : 1 ≤ S) (top : A+2*S^4 ≤ S^9) :
    ((Ioc A (A+(2*S^4))).filter fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x).card ≤ 4*S^3 := by
  let V := ((Ioc A (A+(2*S^4))).filter fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x)
  have data (x) (hx : x ∈ V) : ∃ p k : ℕ, 2*S^2 < p ∧ k*p^2=x := by
    obtain ⟨_,p,hp,⟨k,e⟩⟩ := mem_filter.mp hx
    exact ⟨p,k,hp,by rw [e,mul_comm]⟩
  choose! p k high eq using data
  have mem (x) (hx : x ∈ V) : A < x ∧ x ≤ A+2*S^4 := mem_Ioc.mp (mem_filter.mp hx).1
  let f := fun x => (if (p x) < S^3 then (p x) else if (k x) < S then S^3+((k x)*S+(p x)%S) else 2*S^3+(k x))
  have maps (x) (hx : x ∈ V) : f x ∈ range (4*S^3) := by
    have v := label_ok sp (show k x * (p x)^2 ≤ S^9 by rw [eq x hx]; exact (mem x hx).2.trans top)
    have pos : 0 < S^3 := Nat.pow_pos sp
    unfold f
    exact mem_range.mpr (by omega)
  rw [← card_range (4*S^3)]
  apply card_le_card_of_injOn f (fun x hx => maps x hx)
  intro x hx y hy e
  rcases equal_label sp e with u|⟨a,b,c,g⟩
  · have up : 2*S^4 < p x * p x := calc
      _ < 4*S^4 := by have t : 0 < S^4 := Nat.pow_pos sp; omega
      _ = (2*S^2)*(2*S^2) := by ring
      _ ≤ _ := Nat.mul_le_mul (high x hx).le (high x hx).le
    have dx : p x * p x ∣ x := by rw [←pow_two]; exact ⟨k x,by rw [mul_comm,eq x hx]⟩
    have dy : p x * p x ∣ y := by rw [←pow_two,u]; exact ⟨k y,by rw [mul_comm,eq y hy]⟩
    exact one_hit up (mem_filter.mp hx).1 (mem_filter.mp hy).1 dx dy
  have i := mem x hx
  have j := mem y hy
  rw [← eq x hx] at i
  rw [← eq y hy,← c] at j
  have same := le_antisymm (root_distance j.1 i.2 b (g.imp_right Eq.symm))
    (root_distance i.1 j.2 a g)
  exact (eq x hx).symm.trans (by rw [same,c,eq y hy])

lemma dense_starts {h : ℕ} (hp : 0 < h) (T V : Finset ℕ)
    (hit : ∀ n ∈ T, h ≤ 2 * (V.filter (fun x => n < x ∧ x ≤ n+8*h)).card) :
    T.card ≤ 16 * V.card := by
  have count (x : ℕ) : (T.filter (fun n => n < x ∧ x ≤ n+8*h)).card ≤ 8*h := by
    conv_rhs => rw [← card_range (8*h)]
    apply card_le_card_of_injOn (fun n => x-n-1)
    · intro n hn
      have z := (mem_filter.mp hn).2
      exact mem_range.mpr (show x-n-1 < 8*h by omega)
    intro n hn m hm e
    have a := (mem_filter.mp hn).2
    have b := (mem_filter.mp hm).2
    change x-n-1 = x-m-1 at e
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _ ∈ T,h := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ n ∈ T, 2*(V.filter fun x => n < x ∧ x ≤ n+8*h).card := sum_le_sum hit
    _ = 2 * ∑ x ∈ V, (T.filter fun n => n < x ∧ x ≤ n+8*h).card := by
      rw [← mul_sum]
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ 2 * ∑ _x ∈ V, 8*h := Nat.mul_le_mul_left _ (sum_le_sum fun x _ => count x)
    _ = _ := by rw [sum_const,smul_eq_mul]; ring

lemma high_starts {A S h : ℕ} (sp : 1 ≤ S) (top : A+2*S^4 ≤ S^9) (hp : 0 < h)
    (len : 8*h ≤ S^4) :
    ((Icc A (A+S^4)).filter fun n => h ≤ 2*((Ioc n (n+8*h)).filter
        fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x).card).card ≤ 64*S^3 := by
  let T := (Icc A (A+S^4)).filter fun n => h ≤ 2*((Ioc n (n+8*h)).filter fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x).card
  let V := ((Ioc A (A+(2*S^4))).filter fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x)
  have hit (n) (hn : n ∈ T) : h ≤ 2 * (V.filter (fun x => n < x ∧ x ≤ n+8*h)).card := by
    obtain ⟨mem,hi⟩ := mem_filter.mp hn
    have b := mem_Icc.mp mem
    apply hi.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨u,q⟩ := mem_filter.mp hx
    have w := mem_Ioc.mp u
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),q⟩,w⟩
  exact (dense_starts hp T V hit).trans ((Nat.mul_le_mul_left 16 (high_card sp top)).trans_eq (by ring))

lemma high_or_band {m n h Y : ℕ} (hh : 9 ≤ h) (cap : n ≤ 2^m)
    (bad : h ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card) :
    h ≤ 2*((Ioc n (n+8*h)).filter fun x => ∃ u : ℕ, Y < u ∧ u^2 ∣ x).card ∨
    ∃ j ∈ range (m+1), h*2^j ≤ Y ∧ h/(4*(m+1)) ≤ ((Ioc n (n+8*h)).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card := by
  let B := fun j : ℕ => if h*2^j ≤ Y then ((Ioc n (n+8*h)).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q) else ∅
  have cover : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q) ⊆
        ((Ioc n (n+8*h)).filter fun x => ∃ u : ℕ, Y < u ∧ u^2 ∣ x) ∪ (range (m+1)).biUnion B := by
    intro x hx
    obtain ⟨mem,p,pr,big,dv⟩ := mem_filter.mp hx
    by_cases yp : Y < p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,p,yp,by rwa [pow_two]⟩)
    have px : p*p ≤ x := Nat.le_of_dvd (by have := (mem_Ioc.mp mem).1; omega) dv
    have pn : p ≤ n := by
      have t := (mem_Ioc.mp mem).2
      nlinarith
    obtain ⟨j,hj,dp,pd⟩ := dyad (by omega : 0 < h) big.le (pn.trans cap)
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨j,hj,?_⟩
    simp only [B,if_pos (by omega : h*2^j ≤ Y)]
    exact mem_filter.mpr ⟨mem,p,pr,dp,pd,dv⟩
  by_contra! fail
  have lim (j) (hj : j ∈ range (m+1)) : (B j).card ≤ h/(4*(m+1)) := by
    unfold B
    split
    · exact (fail.2 j hj ‹_›).le
    simp
  have msum : ((range (m+1)).biUnion B).card ≤ (m+1)*(h/(4*(m+1))) := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum lim)
    rw [sum_const,card_range,smul_eq_mul]
  have w := Nat.mul_div_le h (4*(m+1))
  rw [mul_assoc] at w
  have v := (card_le_card cover).trans (card_union_le ..)
  omega

/-- Number of failing starts on any length 2^(12r) run, with both endpoints
included, through 2^(27r) with a further 2^(12r) margin on the right. -/
lemma local_exceptions {h A r : ℕ} (hr : 1 ≤ r) (wide : (64*(27*r+1))^16 ≤ h)
    (len : 8*h ≤ 2^(12*r)) (top : A+2*2^(12*r) ≤ 2^(27*r)) :
    ((Icc A (A+2^(12*r))).filter fun n => h ≤ ((Ioc n (n+8*h)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card).card ≤ 65*2^(9*r) := by
  have hh : 64 ≤ h := le_trans (by omega : 64 ≤ 64*(27*r+1))
    ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans wide)
  let S := 2^(3*r)
  have sp : 1 ≤ S := Nat.one_le_pow _ _ (by decide)
  have id₄ : S^4 = 2^(12*r) := by unfold S; rw [← pow_mul,show 3*r*4=12*r by omega]
  have id₉ : S^9 = 2^(27*r) := by unfold S; rw [← pow_mul,show 3*r*9=27*r by omega]
  have id₃ : S^3 = 2^(9*r) := by unfold S; rw [← pow_mul,show 3*r*3=9*r by omega]
  let W := Icc A (A+2^(12*r))
  let Q := W.filter fun n => h ≤ 2 * ((Ioc n (n+8*h)).filter fun x => ∃ u : ℕ, (2*S^2) < u ∧ u^2 ∣ x).card
  have q : Q.card ≤ 64*2^(9*r) := by
    have e := high_starts sp (h:=h) (A:=A) (by rw [id₄,id₉]; exact top) (by omega)
      (by rw [id₄]; exact len)
    rwa [id₄,id₃] at e
  let B := fun j => W.filter fun n => h*2^j ≤ 2*S^2 ∧
    h/(4*(27*r+1)) ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ (h*2^j) ≤ p ∧ p < 2*(h*2^j) ∧ p*p ∣ q).card
  have cover : (W.filter fun n => h ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p :
        ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card) ⊆ Q ∪ (range (27*r+1)).biUnion B := by
    intro n hn
    obtain ⟨hn,bad⟩ := mem_filter.mp hn
    have p := mem_Icc.mp hn
    rcases high_or_band (by omega) (by omega : n ≤ 2^(27*r)) bad (Y:=2*S^2) with u|⟨j,hj,a,b⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,u⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,a,b⟩⟩)
  have lim (j : ℕ) (_ : j ∈ range (27*r+1)) : (B j).card ≤ 2^(9*r)/(27*r+1) := by
    rcases (B j).eq_empty_or_nonempty with emp|⟨x,hx⟩
    · simp [emp]
    have hd : h*2^j ≤ 2^(8*r) := calc
      _ ≤ 2*S^2 := (mem_filter.mp hx).2.1
      _ = 2^(3*r*2+1) := by unfold S; rw [←pow_mul,pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 27*r+1)).mpr
    rw [mul_comm]
    exact few_starts (A:=A) (r:=r) (by omega) wide (dyad_low h) hd (B j)
      (fun n hn => mem_Icc.mp (mem_filter.mp hn).1)
      (fun n hn => (mem_filter.mp hn).2.2)
  have small : ((range (27*r+1)).biUnion B).card ≤ 2^(9*r) := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum lim)
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_div_le ..
  exact ((card_le_card cover).trans (card_union_le ..)).trans
    ((Nat.add_le_add q small).trans_eq (by ring))

/-- Once the large-square estimate holds, at least one term in 24 is squarefree. -/
lemma squarefree_density {h n : ℕ} (_hh : 64 ≤ h) (ok : ((Ioc n (n+8*h)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h) :
    h ≤ 3 * ((Ioc n (n+8*h)).filter Squarefree).card := by
  let I := Ioc n (n+8*h)
  let F := fun i : ℕ => I.filter fun x => (3+i+1)^2 ∣ x
  let C := fun d : ℕ => I.filter (fun x => d ∣ x)
  have cover : I ⊆ I.filter Squarefree ∪ ((Ioc n (n+8*h)).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q) ∪ C 4 ∪ C 9 ∪ (range h).biUnion F := by
    intro x hx
    by_cases sq : Squarefree x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hx,sq⟩))))
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,pr,dv⟩ := sq
    by_cases hp : h < p
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hx,p,pr,hp,dv⟩))))
    by_cases p2 : p = 2
    · subst p
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,dv⟩)))
    by_cases p3 : p = 3
    · subst p
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,dv⟩))
    have two := pr.two_le
    apply mem_union_right
    refine mem_biUnion.mpr ⟨p-4,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [show 3+(p-4)+1=p by omega,pow_two]
  have b (d) (dp : 0 < d) : (C d).card ≤ (8*h)/d+1 :=
    (multiple_bound n (8*h) d dp).trans (by split <;> omega)
  have e : ((range h).biUnion F).card ≤ (8*h)/3+h := by
    calc
      _ ≤ ∑ i ∈ range h,(F i).card := card_biUnion_le
      _ ≤ ∑ i ∈ range h,((8*h)/(3+i+1)^2+1) := sum_le_sum fun i _ => b _ (by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
        exact Nat.add_le_add_right ((Nat.le_add_right ..).trans (telescoping (8*h) 3 h (by decide))) _
  have eq : I.card = 8*h := by simp [I]
  have u := card_union_le (I.filter Squarefree) ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q)
  have v := card_union_le (I.filter Squarefree ∪ ((Ioc n (n+8*h)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q)) (C 4)
  have w := card_union_le (I.filter Squarefree ∪ ((Ioc n (n+8*h)).filter
        fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q) ∪ C 4) (C 9)
  have y := (card_le_card cover).trans (card_union_le ..)
  have a := b 4 (by decide)
  have c := b 9 (by decide)
  change h ≤ 3 * (I.filter Squarefree).card
  omega

lemma count_squarefree {x : ℕ} (hx : Squarefree x) : x.divisors.card = 2^x.primeFactors.card := by
  rw [Nat.card_divisors hx.ne_zero]
  calc
    _ = ∏ _p ∈ x.primeFactors, (2:ℕ) := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hx pr dv]
    _ = _ := by simp

/-- A single divisor count occurs with multiplicity at least floor(h/(3*(m+1))). -/
lemma repeated {m h n : ℕ} (hh : 64 ≤ h) (endpt : n+8*h ≤ 2^m)
    (ok : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h) :
    ∃ e ≤ m, h/(3*(m+1)) ≤
      ((Ioc n (n+8*h)).filter fun x => Squarefree x ∧ x.divisors.card = 2^e).card := by
  let F := (Ioc n (n+8*h)).filter Squarefree
  let f := fun x : ℕ => x.primeFactors.card
  have maps (x) (hx : x ∈ F) : f x ∈ range (m+1) := by
    obtain ⟨xi,sq⟩ := mem_filter.mp hx
    have le : 2^f x ≤ (2:ℕ)^m := by
      rw [← show x.divisors.card = 2^f x from count_squarefree sq]
      exact (Nat.card_divisors_le_self _).trans ((mem_Ioc.mp xi).2.trans endpt)
    exact mem_range.mpr (Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp le))
  have size : (range (m+1)).card * (h/(3*(m+1))) ≤ F.card := by
    rw [card_range]
    have z := Nat.mul_div_le h (3*(m+1))
    rw [mul_assoc] at z
    have v : h ≤ 3 * F.card := squarefree_density hh ok
    omega
  obtain ⟨e,he,cnt⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    (by exact ⟨0,mem_range.mpr (by omega)⟩) size
  refine ⟨e,Nat.le_of_lt_succ (mem_range.mp he),cnt.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨w,e'⟩ := mem_filter.mp hx
  obtain ⟨xi,sq⟩ := mem_filter.mp w
  exact mem_filter.mpr ⟨xi,sq,by rw [count_squarefree sq,←e']⟩

lemma good_pair {m h n : ℕ} (hh : 64 ≤ h) (many : 6*(m+1) ≤ h)
    (endpt : n+8*h ≤ 2^m) (ok : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h) :
    ∃ x ∈ Ioc n (n+8*h), ∃ y ∈ Ioc n (n+8*h), x ≠ y ∧ x.divisors.card = y.divisors.card := by
  obtain ⟨e,_,high⟩ := repeated hh endpt ok
  have u : 2 ≤ h/(3*(m+1)) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (u.trans high)
  obtain ⟨xi,_,ex⟩ := mem_filter.mp hx
  obtain ⟨yi,_,ey⟩ := mem_filter.mp hy
  exact ⟨x,xi,y,yi,ne,ex.trans ey.symm⟩

/-- In particular the same bound holds for intervals having no two distinct
integers with the same divisor count. -/
lemma pair_exceptions {h A r : ℕ} (hr : 1 ≤ r) (wide : (64*(27*r+1))^16 ≤ h)
    (len : 8*h ≤ 2^(12*r)) (top : A+2*2^(12*r) ≤ 2^(27*r)) :
    ((Icc A (A+2^(12*r))).filter fun n => Set.InjOn (fun x :
        ℕ => x.divisors.card) ↑(Ioc n (n+8*h))).card ≤ 65*2^(9*r) := by
  have hh := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans wide
  apply le_trans _ (local_exceptions hr wide len top)
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn
  obtain ⟨mem,no⟩ := hn
  have b := mem_Icc.mp mem
  refine mem_filter.mpr ⟨mem,le_of_not_gt ?_⟩
  intro ok
  obtain ⟨x,hx,y,hy,ne,same⟩ := good_pair (m:=27*r) (by omega) (by omega) (by omega) ok
  exact ne (no hx hy same)

/-
Quadratic test. Count the starts of pairs with a given gap. For every
prefix of M aligned blocks, at most 32768 M / h have more than a
1/1024 proportion of values with a square divisor exceeding h^4.
A failure on a long interval forces over h / (1536 L) such blocks of
length L for the same quadratic. H2 excludes them for L = t² in the
remaining range.
-/

lemma pair_product {n h x g : ℕ} (hx : x ∈ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p
        ∧ p*p ∣ q)) (hy : x+g ∈ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q)) :
    x ∈ ((Ioc n (n+8*h)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)) := by
  obtain ⟨mem,p,_,hp,dp⟩ := mem_filter.mp hx
  obtain ⟨_,q,_,hq,dq⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem,p*q,?_,?_⟩
  · rw [pow_two]
    exact (Nat.mul_le_mul_right h hp.le).trans_lt (Nat.mul_lt_mul_of_pos_left hq (Nat.zero_lt_of_lt hp))
  rw [mul_pow,pow_two,pow_two]
  exact Nat.mul_dvd_mul dp dq

lemma packed (n h : ℕ) :
    ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card ≤ 8*h/9+1 +
        ∑ g ∈ Icc 1 8, ((Ioc n (n+8*h)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card := by
  let U := ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).filter
        fun x => ∀ g ∈ Icc 1 8, x+g ∉ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q)
  have cover : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q) ⊆ U
        ∪ (Icc 1 8).biUnion (fun g => ((Ioc n (n+8*h)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g))) := by
    intro x hx
    by_cases alone : ∀ g ∈ Icc 1 8, x+g ∉ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,alone⟩)
    push Not at alone
    obtain ⟨g,mem,hy⟩ := alone
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem,pair_product hx hy⟩)
  have sparse : U.card ≤ 8*h/9+1 := by
    let f := fun x : ℕ => (x-n)/9
    have inj (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : f x = f y) : y ≤ x := by
      by_contra! lt
      have a := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
      have b := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
      unfold f at e
      apply (mem_filter.mp hx).2 (y-x) (mem_Icc.mpr (by omega))
      rw [Nat.add_sub_of_le lt.le]
      exact (mem_filter.mp hy).1
    rw [← card_range (8*h/9+1)]
    apply card_le_card_of_injOn f
    · intro x hx
      have a := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
      exact mem_range.mpr (by unfold f; omega)
    intro x hx y hy e
    exact le_antisymm (inj y hy x hx e.symm) (inj x hx y hy e)
  exact ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add sparse card_biUnion_le)

lemma quadratic_bound {g h : ℕ} (gp : 0 < g) (hp : 0 < h) (a L : ℕ) :
    ((Ioc a (a+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card ≤
      2 * (g*(L+g)/h + if a=0 then 0 else Nat.sqrt (g*(a+L+g))) := by
  let U := ((Ioc a (a+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g))
  let T := ((Ioc (g*a) ((g*a)+(g*(L+g)))).filter fun x => ∃ u : ℕ, h < u ∧ u^2 ∣ x)
  let R := fun j => U.filter (fun x => g*(x+j) ∈ T)
  have pair (x) (hx : x ∈ U) (j) (hj : j ≤ g) (dv : ∃ u, h < u ∧ u^2 ∣ g*(x+j)) :
      x ∈ R j := by
    have w := mem_Ioc.mp (mem_filter.mp hx).1
    apply mem_filter.mpr
    refine ⟨hx,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dv⟩⟩
    · exact Nat.mul_lt_mul_of_pos_left (by omega) gp
    rw [← mul_add]
    exact Nat.mul_le_mul_left g (by omega)
  have cover : U ⊆ R 0 ∪ R g := by
    intro x hx
    obtain ⟨_,d,e,dv⟩ := mem_filter.mp hx
    rcases split_square e dv with u|u
    · exact mem_union_left _ (pair x hx 0 (by omega) u)
    exact mem_union_right _ (pair x hx g le_rfl u)
  have inj (j) : (R j).card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => g*(x+j)) (fun _ hx => (mem_filter.mp hx).2)
    intro x hx y hy eq
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left gp eq)
  have t := heavy_bound (g*a) (g*(L+g)) h hp
  conv at t => rhs; rw [show g*a+g*(L+g)=g*(a+L+g) by ring]
  simp only [mul_eq_zero,gp.ne',false_or] at t
  rw [two_mul]
  exact ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add ((inj 0).trans t) ((inj g).trans t))

/-- In any M consecutive aligned blocks, count those violating the desired
fixed-gap bound for a specified threshold h. -/
lemma bad_blocks {g h : ℕ} (gp : 0 < g) (hp : 0 < h) (A M L : ℕ) :
    ((Ico A (A+M)).filter fun z => L < 1024 * ((Ioc (z*L) ((z*L)+L)).filter
        fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card).card * L ≤
      2048 * (g*(M*L+g)/h + if A*L=0 then 0 else Nat.sqrt (g*(A*L+M*L+g))) := by
  let F := fun z => ((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g))
  let B := (Ico A (A+M)).filter fun z => L < 1024*(F z).card
  have no (x i j : ℕ) (hx : x ∈ F i) (hy : x ∈ F j) (ij : i < j) : False := by
    have z := Nat.mul_le_mul_right L (show i+1 ≤ j from ij)
    rw [Nat.succ_mul] at z
    have u := mem_Ioc.mp (mem_filter.mp hx).1
    have v := mem_Ioc.mp (mem_filter.mp hy).1
    omega
  have dis : (B : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj ne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    exact (lt_or_gt_of_ne ne).elim (no x i j hx hy) (no x j i hy hx)
  have sub : B.biUnion F ⊆ ((Ioc (A*L) ((A*L)+(M*L))).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)) := by
    intro x hx
    obtain ⟨i,hi,w⟩ := mem_biUnion.mp hx
    obtain ⟨u,v⟩ := mem_Ico.mp (mem_filter.mp hi).1
    have a := Nat.mul_le_mul_right L u
    have b := Nat.mul_le_mul_right L (show i+1 ≤ A+M from v)
    rw [Nat.succ_mul,add_mul] at b
    obtain ⟨z,dv⟩ := mem_filter.mp w
    have := mem_Ioc.mp z
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),dv⟩
  calc
    _ = ∑ _z ∈ B,L := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ B,1024*(F z).card := sum_le_sum fun _ hz => (mem_filter.mp hz).2.le
    _ = 1024*(B.biUnion F).card := by rw [card_biUnion dis,mul_sum]
    _ ≤ 1024*((Ioc (A*L) ((A*L)+(M*L))).filter fun x => ∃ d : ℕ, (h^2) < d
        ∧ d^2 ∣ x*(x+g)).card := Nat.mul_le_mul_left _ (card_le_card sub)
    _ ≤ _ := by
      have r := quadratic_bound gp hp (A*L) (M*L)
      exact (Nat.mul_le_mul_left 1024 r).trans_eq (by ring)

lemma rare {g h M L : ℕ} (gl : 1 ≤ g) (gu : g ≤ 8) (hp : 0 < h)
    (mp : 1 ≤ M) (ll : 8 ≤ L) :
    h * ((Ico 0 M).filter fun z => L < 1024 * ((Ioc (z*L) ((z*L)+L)).filter
        fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card).card ≤
      32768*M := by
  have r := bad_blocks gl hp 0 M L
  simp only [zero_mul,zero_add,if_true,add_zero] at r
  have q : g ≤ M*L := gu.trans (ll.trans (Nat.le_mul_of_pos_left _ mp))
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  calc
    _ = h * (((Ico 0 M).filter fun z => L < 1024 * ((Ioc (z*L) ((z*L)+L)).filter
        fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card).card * L) :=
        mul_assoc ..
    _ ≤ h * (2048*(g*(M*L+g)/h)) := Nat.mul_le_mul_left h r
    _ = 2048*(h*(g*(M*L+g)/h)) := by ring
    _ ≤ 2048*(g*(M*L+g)) := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    _ ≤ 2048*(8*(M*L+M*L)) := by gcongr
    _ = _ := by ring

lemma aligned_cost {n L H g Y : ℕ} (lp : 0 < L) :
    let B := (Icc (n/L) ((n+H)/L)).filter fun z => L <
        1024*((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, Y < d ∧ d^2 ∣ x*(x+g)).card
    1024*((Ioc n (n+H)).filter fun x => ∃ d : ℕ, Y < d ∧ d^2 ∣ x*(x+g)).card ≤ H+2*L+1024*(B.card*L) := by
  intro B
  let Z := Icc (n/L) ((n+H)/L)
  let F := fun z => ((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, Y < d ∧ d^2 ∣ x*(x+g))
  have cover : ((Ioc n (n+H)).filter fun x => ∃ d : ℕ, Y < d ∧ d^2 ∣ x*(x+g)) ⊆ Z.biUnion F := by
    intro x hx
    obtain ⟨mem,t⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    let z := (x-1)/L
    have left : n/L ≤ z := Nat.div_le_div_right (by omega : n ≤ x-1)
    have right : z ≤ (n+H)/L := Nat.div_le_div_right (by omega : x-1 ≤ n+H)
    have z1 : z*L ≤ x-1 := Nat.div_mul_le_self ..
    have z2 := (Nat.div_lt_iff_lt_mul lp).mp (show (x-1)/L < z+1 by unfold z; omega)
    rw [Nat.succ_mul] at z2
    exact mem_biUnion.mpr ⟨z,mem_Icc.mpr ⟨left,right⟩,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),t⟩⟩
  calc
    _ ≤ 1024 * ∑ z ∈ Z, (F z).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ z ∈ Z, (L + if L < 1024*(F z).card then 1024*L else 0) := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      have len : (F z).card ≤ L :=
        (card_filter_le ..).trans (by simp)
      split <;> omega
    _ = Z.card * L + 1024*(B.card*L) := by
      rw [sum_add_distrib,sum_const,←sum_filter,sum_const,smul_eq_mul,smul_eq_mul]
      change Z.card * L + B.card*(1024*L) = _
      ring
    _ ≤ _ := by
      apply Nat.add_le_add_right
      unfold Z
      rw [Nat.card_Icc, Nat.sub_mul, Nat.succ_mul]
      have a := Nat.div_mul_le_self (n+H) L
      have b := (Nat.div_lt_iff_lt_mul lp).mp (show n/L < n/L+1 by omega)
      rw [Nat.succ_mul] at b
      omega

lemma cluster {h n L : ℕ} (hh : 64 ≤ h) (lp : 0 < L) (le : L ≤ h)
    (bad : h ≤ ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card) :
    ∃ g ∈ Icc 1 8, let B := (Icc (n/L) ((n+8*h)/L)).filter fun z =>
      L < 1024*((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card
    h < 1536*(B.card*L) := by
  have large_pair : ∃ g ∈ Icc 1 8, h < 96*((Ioc n (n+8*h)).filter
        fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card := by
    by_contra! low
    have s : 96*(∑ g ∈ Icc 1 8,((Ioc n (n+8*h)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card) ≤ 8*h := by
      rw [mul_sum]
      apply le_trans (sum_le_sum low)
      rw [sum_const,smul_eq_mul,Nat.card_Icc]
    have u := packed n h
    omega
  obtain ⟨g,hg,val⟩ := large_pair
  refine ⟨g,hg,?_⟩
  have w := aligned_cost (n:=n) (H:=8*h) (g:=g) (Y:=h^2) lp
  dsimp only at w ⊢
  omega

lemma from_blocks {n h L : ℕ} (hh : 64 ≤ h) (lp : 0 < L) (le : L ≤ h)
    (small : ∀ g ∈ Icc 1 8, ∀ z ∈ Icc (n/L) ((n+8*h)/L),
      1024*((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card
          ≤ L) : ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h := by
  by_contra! bad
  obtain ⟨g,hg,cl⟩ := cluster hh lp le bad
  have e : ((Icc (n/L) ((n+8*h)/L)).filter fun z =>
      L < 1024*((Ioc (z*L) ((z*L)+L)).filter fun x => ∃ d : ℕ, (h^2) < d ∧ d^2 ∣ x*(x+g)).card) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨m,q⟩ := mem_filter.mp hz
    exact (not_lt_of_ge (small g hg z m)) q
  dsimp only at cl
  simp [e] at cl

lemma cast_scale {t b : ℕ} (ht : 1024 ≤ t) (hb : 16 ≤ b) :
    2^160 ≤ t^b ∧ t^2 ≤ t^b := by
  have : 0 < t := by omega
  exact ⟨le_trans (by decide : 2^160 ≤ (1024:ℕ)^16) (by gcongr),
    Nat.pow_le_pow_right this (by omega)⟩

/-- An unconditional prefix bound for the union of the eight exceptional sets
in H2. This even counts blocks outside the requested range of starting points. -/
lemma prefix_bound {t b M : ℕ} (ht : 1024 ≤ t) (hb : 16 ≤ b) (mp : 1 ≤ M) :
    2^142 * ((Icc 1 8).biUnion fun g => (Ico 0 M).filter fun z =>
      t^2 < 1024 * ((Ioc (z*t^2) (z*t^2+t^2)).filter fun x =>
        ∃ d : ℕ, t^(2*b) < d ∧ d^2 ∣ x*(x+g)).card).card ≤ M := by
  let F := fun g : ℕ => (Ico 0 M).filter fun z =>
    t^2 < 1024 * ((Ioc (z*t^2) (z*t^2+t^2)).filter fun x =>
      ∃ d : ℕ, t^(2*b) < d ∧ d^2 ∣ x*(x+g)).card
  have h := (cast_scale ht hb).1
  have length : 8 ≤ t^2 := by nlinarith
  have each (g) (hg : g ∈ Icc 1 8) : 2^160*(F g).card ≤ 32768*M := by
    obtain ⟨l,u⟩ := mem_Icc.mp hg
    apply le_trans (Nat.mul_le_mul_right _ h)
    unfold F
    rw [mul_comm 2 b,pow_mul t b 2]
    exact rare l u (by omega) mp length
  have count : 2^160*((Icc 1 8).biUnion F).card ≤ 8*(32768*M) := by
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum]
    apply le_trans (sum_le_sum each)
    rw [sum_const,smul_eq_mul,Nat.card_Icc]
  change 2^142*((Icc 1 8).biUnion F).card ≤ M
  omega

lemma compare_power {a b h : ℕ} (e : a ≤ b*3) (w : 2^b ≤ h) : 2^a ≤ h^3 := by
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e)
  rw [pow_mul]
  exact Nat.pow_le_pow_left w _

lemma late_start {n h : ℕ} (hh : 2^160 ≤ h) (late : h^9 < 2^306*n^2) :
    2*h^3 < n := by
  by_contra! early
  have e : 2^308 ≤ h^3 := compare_power (by decide : 308 ≤ 160*3) hh
  apply (not_le_of_gt late)
  calc
    _ ≤ 2^306*(2*h^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left early _)
    _ = 2^308*h^6 := by rw [mul_pow,← mul_assoc,←pow_add,←pow_mul]
    _ ≤ h^3*h^6 := Nat.mul_le_mul_right _ e
    _ = h^9 := by ring

lemma global_bound (b : ℕ) (hb : 16 ≤ b)
    (local_est : ∀ t z g : ℕ, 1024 ≤ t → 1 ≤ g → g ≤ 8 →
      let a := z * t^2
      t^(3*b) ≤ a → a ≤ 2^t → 1024*((Ioc a (a+t^2)).filter
          fun x => ∃ d : ℕ, (t^(2*b)) < d ∧ d^2 ∣ x*(x+g)).card ≤ t^2)
    (initial : H1) (m n : ℕ) (cap : n ≤ 2^m) :
    ((Ioc n (n+8*((1024*(m+1))^b))).filter fun q => ∃ p : ℕ, p.Prime
        ∧ ((1024*(m+1))^b) < p ∧ p*p ∣ q).card < (1024*(m+1))^b := by
  let t := 1024*(m+1)
  have ht : 1024 ≤ t := by unfold t; omega
  let h := t^b
  obtain ⟨hh,lh⟩ := cast_scale ht hb
  change 2^160 ≤ h at hh
  change t^2 ≤ h at lh
  by_cases size : 2^306*n^2 ≤ h^9
  · exact initial h n hh size
  have far := late_start hh (by omega : h^9 < 2^306*n^2)
  have tp : 0 < t := by omega
  have lp : 0 < t^2 := by positivity
  change ((Ioc n (n+8*h)).filter fun q => ∃ p : ℕ, p.Prime ∧ h < p ∧ p*p ∣ q).card < h
  apply from_blocks (by omega) lp lh
  intro g hg z hz
  obtain ⟨g₁,g₂⟩ := mem_Icc.mp hg
  obtain ⟨lo,hi⟩ := mem_Icc.mp hz
  have alo : h^3 ≤ z*t^2 := by
    have bnd := (Nat.div_lt_iff_lt_mul lp).mp (show n/t^2 < z+1 by omega)
    rw [Nat.succ_mul] at bnd
    have : h ≤ h^3 := Nat.le_self_pow (by decide) h
    omega
  have ahi : z*t^2 ≤ 2^t := by
    have bnd := (Nat.le_div_iff_mul_le lp).mp hi
    have u : 8*h ≤ 2*h^3 := by
      have : 4 ≤ h^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_right h this]
    calc
      _ ≤ n+8*h := bnd
      _ ≤ 2^m*2 := by omega
      _ = 2^(m+1) := (pow_succ ..).symm
      _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  have w := local_est t z g ht g₁ g₂
  dsimp only at w
  rw [mul_comm 3 b,pow_mul t b 3,mul_comm 2 b,pow_mul t b 2] at w
  exact w alo ahi

theorem main : H1 → H2 → OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1.H2 := by
  rintro initial ⟨b,hb,local_est⟩
  refine ⟨b,8 * 1024^b,?_⟩
  intro m n cap
  let h := (1024*(m+1))^b
  have hh : 2^160 ≤ h := (cast_scale (by omega : 1024 ≤ 1024*(m+1)) hb).1
  have ht : 8 * 1024^b * (m+1)^b = 8*h := by unfold h; rw [mul_pow,mul_assoc]
  dsimp only
  rw [ht,show 8*h/8 = h by omega,show 8*h - 7*(8*h)/8 = h by omega]
  exact ⟨by omega,global_bound b hb local_est initial m n cap⟩

end OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1_H2_R2
