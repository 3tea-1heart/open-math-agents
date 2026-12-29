import OMAStatements.S_oeis_a036559

-- Problem: OEIS A036559
-- Upstream: statements/oeis-a036559.lean (formalization by @K0-3A)
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)

/-!
# The squared distances in Barlow packings

We prove the entire exception list conjectured by J. H. Conway and
N. J. A. Sloane in https://oeis.org/A036559. Their formula at
https://oeis.org/A036558 is exactly the predicate here. It uses
integer x,y,z and requires 3 ∣ n when |z| < 2. In particular, 1 is
excluded even though the unrestricted form represents it.

## Earlier work

The first section adapts @Air-crypto's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a036559.R1.lean .
It supplies the elementary exclusions, scaling, the case 3 ∣ n via
Legendre, and the equivalent signed-height problem for the other n.
See also @gabrielmontufar's signed-height observations credited in
the follow-up reduction R1.H2.R1, @perturbedmuffin's discussion of
the obstruction modulo 16 and scaling, and @scsa007316's treatment
of R1.H1. We use Legendre directly for this last input.

The arithmetic lower bound and coloring argument build on our proof
of OEIS A290342. The PowerEight section adapts @s-d-h's A284343.R2.H3
through Rows.lower, with the explicit low-threshold estimates and the
different residue classes mod 3 from our A290342 proof. Source and
license notices are retained below. These include the ELEM determinant
argument of the boundaries-of-class contributors and earlier Left to
Solve proofs for A004432, A279522, A282091 and Legendre's theorem,
including work by @deepqntm, @amurthy04, @yongukpark and @JamesSlash.

## The height argument

Assume 3 ∤ n, 4 ∤ n and n ≢ 10 mod 16. Take D = 6n for odd n,
D = 3n/2 for even n. Legendre and primitive lifting give a primitive
integer vector of squared length D. Permute its coordinates so that
the last has the parity of D. For each vector of the same parity
and length, first double it if n is even. Its squared length is now
6n. All coordinates are units mod 3, so choose their signs to give
a,b,c congruent to 1 mod 3.

If n is unattainable then |a+b+c| < 12. Put z = -(a+b+c)/6.
The congruence x² ≡ 2x-1 mod 9 for x ≡ 1 mod 3 forces z = 0
if n ≡ 1 mod 3 and z = 1 otherwise. Thus the height is fixed.

* Odd n. The integers U = -c/2-z and V = (b-a)/6 satisfy
  U² + 3V² = n-2z².
* Even n. Since D is odd we must have z = 1. The integers
  U = (b-a)/12 and V = (-c/2-1)/6 satisfy U² + 3V² = (n-2)/12.

In each case (U,V) determines the oriented vector. Write M for this
binary norm. Cover its solutions by k colors such that the determinant
of any two equally colored pairs is a multiple of M. It must then be
zero, so each color has at most two points. For a prime power p^e a
primitive solution lies on at most two lines when p > 3. A common
factor p reduces the exponent by two. At 2 at most three colors
suffice for every power, and at 3 one suffices. Combining the local
bounds yields k^5 ≤ 1500 M, improved to 24 M for odd M.

There are at most 16k vectors in the parity class after allowing all
eight sign changes. But for D ≥ 128000000 the arithmetic lower bound
shows that (5/2)√D < 24k log(4D). Since 6M ≤ D, this is impossible for
odd M. Even M requires n ≡ 2 mod 48, and 18M ≤ D rules out this case
as soon as D ≥ 1500000000.

## The remaining ranges

A set bit certifies n = x² + 3y² + 2z² with z ≥ 2, hence the witness
(x-y,2y,z) in the original form. The three sets of rows cover:
* odd n coprime to 3 below 21600000, by residues modulo 48;
* n ≡ 14 mod 24 below 86400000, by residues modulo 192;
* n ≡ 2 mod 48 below 1008000000, by residues modulo 1200.

The finite certificates and the exceptional values are all checked
in the Lean kernel. No outside computation is assumed.
-/

namespace BarlowInput

open OMA.S_oeis_a036559
private def norm (x y : ℤ) : ℤ := x^2+x*y+y^2
private def q (x y z : ℤ) : ℤ := norm x y + 2*z^2

private lemma norm_obstruction {m : ℕ} {n : ℤ}
    (h : ∀ a b : ZMod m, a^2+a*b+b^2 ≠ (n : ZMod m))
    {x y : ℤ} (he : norm x y = n) : False := by
  apply h (x : ZMod m) (y : ZMod m)
  simpa [norm] using congrArg (fun t : ℤ => (t : ZMod m)) he

private theorem parity_check : ∀ a b c : ZMod 4,
    a^2+a*b+b^2+2*c^2 = 0 → (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by
  decide +kernel

private lemma halve_coords {x y z : ℤ} (h : 4 ∣ q x y z) :
    ∃ u v w : ℤ, x = 2*u ∧ y = 2*v ∧ z = 2*w := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
  have hz := parity_check (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) (by simpa [q, norm] using hc)
  have he (t : ℤ) (ht : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 2) : t = 2*(t/2) := by
    rcases ht with ht|ht
    · have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 4).1 ht
      omega
    · have ht' : (t : ZMod 4) = ((2 : ℤ) : ZMod 4) := by simpa using ht
      have h2 := (ZMod.intCast_eq_intCast_iff' t 2 4).1 ht'
      norm_num at h2
      omega
  exact ⟨x/2,y/2,z/2,he x hz.1,he y hz.2.1,he z hz.2.2⟩

private theorem mod16_check : ∀ a b c : ZMod 16, a^2+a*b+b^2+2*c^2 ≠ 10 := by
  decide +kernel

private lemma mod16_obstruction {n : ℕ} (hn : n % 16 = 10) {x y z : ℤ} (he : (n:ℤ) = q x y z) :
    False := by
  have hc := congrArg (fun t : ℤ => (t : ZMod 16)) he.symm
  have hmod : ((n : ℤ) : ZMod 16) = ((10 : ℤ) : ZMod 16) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 16).2 (by exact_mod_cast hn)
  rw [hmod] at hc
  exact mod16_check x y z (by simpa [q,norm] using hc)

private lemma abs_bound {n x y z b : ℤ} (he : n = q x y z)
    (hb : 0 ≤ b) (hn : n < 2*b^2) : |z| < b := by
  have hnorm : 0 ≤ norm x y := by
    unfold norm
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  by_contra! hbad
  have hp : b^2 ≤ |z|^2 := pow_le_pow_left₀ hb hbad 2
  rw [sq_abs] at hp
  unfold q at he
  linarith

private lemma base_excluded_nonzero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13)
    {x y z : ℤ} (he : (n : ℤ) = q x y z) : z = 0 := by
  by_contra hne
  generalize hw : |z| = w
  have hw0 : 0 < w := hw ▸ abs_pos.mpr hne
  have hz : (n : ℤ) = norm x y + 2 * w^2 := by rw [← hw, sq_abs]; exact he
  rcases hn with rfl|rfl|rfl
  · have hu := abs_bound he (b := 1) (by norm_num) (by norm_num)
    omega
  · have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
    norm_num at hz
    linarith
  · have hu := abs_bound he (b := 3) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 3) (n := 11) (by decide +kernel) (x := x) (y := y)
      norm_num at hz
      linarith
    · apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
      norm_num at hz
      linarith


private lemma small_excluded {n : ℕ}
    (hn : n = 2 ∨ n = 5 ∨ n = 14 ∨ n = 23 ∨ n = 38 ∨ n = 230)
    {x y z : ℤ} (he : (n : ℤ) = q x y z)
    (hz : 2 ≤ |z| ∨ (3 : ℤ) ∣ (n : ℤ)) : False := by
  generalize hw : |z| = w
  rw [hw] at hz
  have hq : (n : ℤ) = norm x y + 2 * w^2 := by rw [← hw, sq_abs]; exact he
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    omega
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    omega
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 3) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 6) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 4) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 9) (n := 15) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 5) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 30) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 20) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 6) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 11) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 222) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 212) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 198) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 25) (n := 180) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 158) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 9) (n := 132) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 102) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 68) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 30) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith



def small (n : ℕ) : Prop := n ∈ ({2, 5, 14, 23, 38, 230} : Finset ℕ)
def core (n : ℕ) : Prop := n = 1 ∨ n = 7 ∨ n = 13 ∨ n % 16 = 10
private def excluded (n : ℕ) : Prop := small n ∨ ∃ e b : ℕ, n = 4 ^ e * b ∧ core b

private lemma descale (e b : ℕ) (x y z : ℤ) (h : ((4^e*b : ℕ) : ℤ) = q x y z) :
    ∃ u v w : ℤ, (b : ℤ) = q u v w ∧ z = 2^e*w := by
  induction e generalizing x y z with
  | zero => exact ⟨x,y,z,by simpa using h, by ring⟩
  | succ e ih =>
    have h4 : (4 : ℤ) ∣ q x y z := by
      rw [← h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      exact ⟨4^e*b, by ring⟩
    obtain ⟨x',y',z',rfl,rfl,rfl⟩ := halve_coords h4
    have h' : ((4^e*b : ℕ) : ℤ) = q x' y' z' := by
      norm_num [Nat.cast_mul, Nat.cast_pow, pow_succ', q, norm] at h ⊢
      linarith only [show 4 * (4 ^ e * (b : ℤ)) = 4 * (x' ^ 2 + x' * y' + y' ^ 2 + 2 * z' ^ 2) from by
        linear_combination h]
    obtain ⟨u,v,w,hb,hw⟩ := ih x' y' z' h'
    exact ⟨u,v,w,hb,by rw [hw, pow_succ']; ring⟩

private lemma exclusion_sound {n : ℕ} (hn : excluded n) : ¬ Attainable n := by
  rintro ⟨x,y,z,hq,hz⟩
  rcases hn with h|⟨e,b,rfl,h⟩
  · apply small_excluded (x := x) (y := y) (z := z) _ hq hz
    simpa [small, Finset.mem_insert, Finset.mem_singleton] using h
  · obtain ⟨u,v,w,hb,hw⟩ := descale e b x y z hq
    by_cases hm : b % 16 = 10
    · exact mod16_obstruction hm hb
    · have hw0 : w = 0 := base_excluded_nonzero
        (h.elim Or.inl (fun hb => hb.elim (fun e => Or.inr (Or.inl e)) (fun hb =>
          hb.elim (fun e => Or.inr (Or.inr e)) (fun hc => absurd hc hm)))) hb
      have hdiv := hz.resolve_left (by simp [hw, hw0])
      have hmod : Nat.ModEq 3 (4^e*b) b := by
        simpa using ((show Nat.ModEq 3 4 1 by decide).pow e).mul_right b
      have hbmod : b % 3 = 1 := by
        rcases h with rfl|rfl|rfl|hc <;> first | decide | exact absurd hc hm
      have hh : 3 ∣ 4^e*b := by exact_mod_cast hdiv
      have ht : (4^e*b) % 3 = 0 := Nat.mod_eq_zero_of_dvd hh
      change (4^e*b)%3 = b%3 at hmod
      omega

private lemma scale {n : ℕ} (h : Attainable n) : Attainable (4*n) := by
  rcases h with ⟨x,y,z,he,hz⟩
  refine ⟨2*x,2*y,2*z,?_,?_⟩
  · push_cast
    linear_combination 4 * he
  · rcases hz with hz|hz
    · left
      rw [abs_mul]
      norm_num
      omega
    · right
      exact_mod_cast (dvd_mul_of_dvd_right hz (4 : ℤ))

private lemma special_scale {n : ℕ} (h : small n) : Attainable (4*n) := by
  have hs : n = 2 ∨ n = 5 ∨ n = 14 ∨ n = 23 ∨ n = 38 ∨ n = 230 := by
    simpa [small, Finset.mem_insert, Finset.mem_singleton] using h
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨2,2,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨4,4,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨8,2,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨12,0,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨28,4,2,by norm_num,Or.inl (by norm_num)⟩

private lemma square_mod_two (x : ℤ) : (x^2) % 2 = x % 2 := by
  conv_lhs => rw [pow_two, Int.mul_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx|hx <;> norm_num [hx]

/-- A representation of 2m by three squares gives an admissible representation of 3m. -/
private lemma three_squares_at_multiple {m : ℕ} {u v w : ℤ}
    (h : 2 * (m : ℤ) = u^2 + v^2 + w^2) : Attainable (3*m) := by
  have hp : (w-u-v) % 2 = 0 := by
    have he : (u^2+v^2+w^2)%2 = 0 := by rw [← h]; omega
    have hu := square_mod_two u
    have hv := square_mod_two v
    have hw := square_mod_two w
    omega
  let z : ℤ := (w-u-v)/2
  refine ⟨u+w,v-u,z,?_,Or.inr (by exact_mod_cast (dvd_mul_right (3 : ℕ) m))⟩
  change ((3*m : ℕ) : ℤ) = q (u+w) (v-u) z
  push_cast
  have hw : w = u+v+2*z := by dsimp [z]; omega
  rw [hw] at h ⊢
  unfold q norm
  nlinarith only [h]

private lemma standard_input_suffices
    (h : ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → m % 16 ≠ 14 →
      ∃ u v w : ℤ, 2 * (m : ℤ) = u^2 + v^2 + w^2)
    {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hc : ¬ core n) (h3 : 3 ∣ n) : Attainable n := by
  obtain ⟨m,rfl⟩ := h3
  have hm : m % 16 ≠ 14 := by
    intro hm
    exact hc (Or.inr (Or.inr (Or.inr (by omega))))
  obtain ⟨u,v,w,hw⟩ := h m (by omega) (by omega) hm
  exact three_squares_at_multiple hw

def signedSquares (n : ℕ) : Prop :=
  ∃ a b c : ℤ, 6 * (n : ℤ) = a^2+b^2+c^2 ∧
    a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 1 ∧ 12 ≤ |a+b+c|

/-- For n not divisible by three the height restriction is precisely an absolute
signed-sum bound in a three-square representation. -/
theorem signed_squares_iff {n : ℕ} (h3 : ¬ 3 ∣ n) :
    signedSquares n ↔ Attainable n := by
  constructor
  · rintro ⟨a,b,c,h,ha,hb,hc,hs⟩
    have hpar : (a+b+c) % 2 = 0 := by
      have hh : (a^2+b^2+c^2)%2 = 0 := by rw [← h]; omega
      have ha' := square_mod_two a
      have hb' := square_mod_two b
      have hc' := square_mod_two c
      omega
    let x := (a-c)/3
    let y := (b-a)/3
    let z := -(a+b+c)/6
    have hx : a-c = 3*x := by dsimp [x]; omega
    have hy : b-a = 3*y := by dsimp [y]; omega
    have hz : -(a+b+c) = 6*z := by dsimp [z]; omega
    refine ⟨x,y,z,?_,Or.inl ?_⟩
    · change (n : ℤ) = q x y z
      rw [show a = x-y-2*z by omega, show b = x+2*y-2*z by omega,
        show c = -(2*x+y+2*z) by omega] at h
      unfold q norm
      nlinarith only [h]
    · have habs : |-(a+b+c)| = |6*z| := congrArg abs hz
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)] at habs
      omega
  · rintro ⟨x,y,z,h,hz⟩
    have hz2 := hz.resolve_right (fun hd => h3 (by exact_mod_cast hd))
    let a := x-y-2*z
    let b := x+2*y-2*z
    let c := -(2*x+y+2*z)
    have hq : 6 * (n : ℤ) = a^2+b^2+c^2 := by dsimp [a,b,c]; linear_combination 6*h
    have hab : a % 3 = b % 3 := by dsimp [a,b]; omega
    have hac : a % 3 = c % 3 := by dsimp [a,c]; omega
    have hs : 12 ≤ |a+b+c| := by
      have he : a+b+c = -6*z := by dsimp [a,b,c]; ring
      rw [he, abs_mul]
      norm_num
      omega
    have ha0 : a % 3 ≠ 0 := by
      intro ha
      have he1 : a = 3 * (a / 3) := by omega
      have he2 : b = 3 * (b / 3) := by omega
      have he3 : c = 3 * (c / 3) := by omega
      have hd : (9 : ℤ) ∣ 6 * (n : ℤ) := by
        refine ⟨(a/3)^2+(b/3)^2+(c/3)^2, ?_⟩
        calc
          6 * (n : ℤ) = a^2+b^2+c^2 := hq
          _ = (3*(a/3))^2+(3*(b/3))^2+(3*(c/3))^2 := by
            rw [← he1, ← he2, ← he3]
          _ = _ := by ring
      have h' : (3 : ℤ) ∣ (n : ℤ) := by omega
      exact h3 (by exact_mod_cast h')
    by_cases ha : a % 3 = 1
    · exact ⟨a,b,c,hq,ha,by omega,by omega,hs⟩
    · exact ⟨-a,-b,-c,by nlinarith only [hq],by omega,by omega,by omega,by
        rw [show -a + -b + -c = -(a+b+c) by ring, abs_neg]
        exact hs⟩

/-- The usual obstruction of the three-square theorem never occurs in H1. -/
theorem even_input_no_obstruction {m : ℕ} (h4 : ¬ 4 ∣ m) (h16 : m % 16 ≠ 14) :
    ¬ ∃ e k : ℕ, 2*m = 4^e*(8*k+7) := by
  rintro ⟨e,k,he⟩
  cases e with
  | zero => simp at he; omega
  | succ e =>
    cases e with
    | zero => norm_num at he; omega
    | succ e =>
      rw [pow_succ', pow_succ'] at he
      have h16mul : 2*m = 16*(4^e*(8*k+7)) := by linear_combination he
      omega

/-- The even, at-most-once-divisible-by-four special case of the three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → m % 16 ≠ 14 →
  ∃ u v w : ℤ, 2 * (m : ℤ) = u^2 + v^2 + w^2

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → ¬ small n → ¬ core n → ¬ 3 ∣ n →
  signedSquares n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036559.main := by
  intro h1 h2 n hn
  change ¬ Attainable n ↔ excluded n
  refine ⟨?_,exclusion_sound⟩
  have recover : ∀ t : ℕ, 0 < t → ¬ excluded t → Attainable t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht he
      by_cases h4 : 4 ∣ t
      · obtain ⟨b,rfl⟩ := h4
        by_cases hb : small b
        · exact special_scale hb
        · apply scale
          apply ih b (by omega) (by omega)
          rintro (hf|⟨e,c,hb',hc⟩)
          · exact hb hf
          · apply he
            right
            exact ⟨e+1,c,by rw [hb', pow_succ']; ring,hc⟩
      · have hs : ¬ small t := fun hs => he (Or.inl hs)
        have hc : ¬ core t := fun hc => he (Or.inr ⟨0,t,by simp,hc⟩)
        by_cases h3 : 3 ∣ t
        · exact standard_input_suffices h1 ht h4 hc h3
        · exact (signed_squares_iff h3).mp (h2 t ht h4 hs hc h3)
  exact fun ha => by by_contra hh; exact ha (recover n hn hh)

end BarlowInput

section
-- Arithmetic lower bound and primitive ternary vectors from @s-d-h’s A284343.R2.H3
-- https://github.com/lefttosolve2/open-math-agents/pull/300814 , head 6fda770354e9f7685243946a3a2cb6ab0fbbae2b
-- Adapted through Rows.lower. Original source and license notices below.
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
lemma mass {n:ℕ} (hn:10^8 ≤ n) (ht:20 ≤ log (4*n:ℕ)) :
    37/50*log (4*n:ℕ) ≤ ∑ p ∈ bank n ((4*n)^3),weight p:=by
  let q:=4*n
  let R:=q^3
  let t:=log (q:ℝ)
  have t0:20 ≤ t:=ht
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
  change 37/50*t ≤ ∑ p ∈ bank n R,weight p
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
noncomputable def loss (D:ℕ):ℝ:=if D%3=1 then 9/4 else 3/2
lemma loss_ge (D:ℕ):1 ≤ loss D:=by unfold loss;split <;> norm_num
structure Chart (S:Finset ι) (D r:ℕ) (P:ι → ℕ) (X Y:ι → ℤ):Prop where
  prime:Reg r
  large:3<r
  eqn:∀ i∈S,X i ^ 2+D*Y i ^ 2=(r:ℤ)*P i
  primes:∀ i∈S,Reg (P i)∧3<P i
  unique:∀ i∈S,∀ j∈S,X i=X j → Y i=Y j → i=j
  stride:∀ i∈S,∀ j∈S,Y i=Y j → (r:ℤ) ∣ X i-X j
lemma coordinates {w v:Vec} (hv:N v=D) (hd:0<D) (hs:Lane.Clean v)
     {A:ι → Q} (inj:Set.InjOn A S)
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
  refine ⟨x,y,hp,(pv _ hb).2.1,?_,fun i hi => ⟨(pv _ hi).1,(pv _ hi).2.1⟩,?_,?_⟩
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
lemma Chart.res3 (c:Chart S D r P X Y) (m:D%3≠1) (i:ι) (hi:i∈S) :
    (X i % 3=0 ↔ D%3 ≠ 0∧Y i %3 ≠ 0):=by
  have e:¬(3:ℤ) ∣ (r:ℤ)*P i:=by
    rw [(by decide:Prime (3:ℤ)).dvd_mul]
    exact not_or.mpr ⟨c.prime.2.2,
      (c.primes _ hi).1.2.2⟩
  rw [← c.eqn _ hi,Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod] at e
  have:=sq_three (X i)
  have:=sq_three (Y i)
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
    (4/3*loss D)*row r U d y:=by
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
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ h0
  unfold loss
  split
  next m =>
    have u:H.image f ⊆ ({0,1,2}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,_,rfl⟩:=mem_image.mp ha
      simp only [mem_insert,mem_singleton,f]
      omega
    have us:((H.image f).card:ℝ) ≤ 3:=by
      exact_mod_cast (card_le_card u).trans (by decide:({0,1,2}:Finset ℤ).card ≤ 3)
    linarith
  next m =>
    let d:ℤ:= if D%3≠0 ∧ y%3≠0 then 0 else 1
    have u:H.image f ⊆ ({d,if d=0 then 0 else 2}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨hi,e⟩:=mem_filter.mp hi
      simp only [mem_insert,mem_singleton,f,d]
      have t:=c.res3 m _ hi
      rw [e] at t
      split_ifs <;> omega
    have us:((H.image f).card:ℝ) ≤ 2:=by
      apply Nat.cast_le.mpr (card_le_card u) |>.trans
      exact_mod_cast (card_insert_le _ _).trans (by simp)
    linarith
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
lemma Chart.both (c:Chart S D r P X Y) {T:ℝ}
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (U d:ℝ)
    (hu:U^2=r*T) (hd:d^2=D) (j:ℕ) :
    (((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)).card:ℝ) ≤
      2*((4/3*loss D)*row r U d (j+1:ℝ)):=by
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
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have h0 : 0 ≤ 4/3*loss D := by linarith [loss_ge D]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left (rows_sum r u h a ha) h0).trans
  change _ ≤ loss D*(4/3*U/d+49/135*T/d)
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
    (hs:Lane.Clean v)  {R:ℕ}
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
  obtain ⟨X,Y,C⟩:=coordinates hv hD hs inj (P:=P)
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
     {B R:ℕ} (cap:Maximal v D B)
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
    apply weigh_target (w:=x) hv hd hs (A:=id) (fun _ _ _ _ e => e)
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
     {B R:ℕ} (cap:Maximal v D B)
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
  have j:=aggregate hv hd hs cap ij ok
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
lemma upper_log {B R D:ℕ} {t M y:ℝ} (h:M ≤ B*rate R D) (ht:20≤t)
    (hd:0<D) (m:log R ≤ y*t)
    (hB:B*loss D*t≤5/2*√D) :
    M*t ≤ 5/2*(91/250*(y*t)^2+90):=by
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
lemma mix {s x z t:ℝ} (h:20≤t) (m:37/50*t ≤ s+x) (u:x≤t/2)
    (i:7/3*s*x≤t*z) (a:16*s*t≤5/2*(91/250*(3*t)^2+90))
    (b:(16*s+32*z)*t≤5/2*(91/250*(7/2*t)^2+90)):False:=by
  have e:20^2≤t^2:=by nlinarith
  by_cases l:40*x≤3*t
  · nlinarith only [e,a,mul_le_mul_of_nonneg_right (show 66/100*t≤ s by linarith) (by linarith:0≤t)]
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
lemma lower_aux {v:Vec} (hv:N v=D) (hs:Lane.Clean v)
    (hd:10^8≤D) (ht:20≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B)
    (R L:ℕ) (u:L≤R) (hl:16≤L) (l:(L:ℝ)≤√(D:ℝ)) (l' : √(D:ℝ)< L+1)
    (y:log R=3*log (4*D:ℕ)) (z:2*log L≤log (4*D:ℕ))
    (hmass:37/50*log (4*D:ℕ) ≤ ∑ p∈bank D R,weight p) :
    5/2*√D < B*loss D*log (4*D:ℕ):=by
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
  have f:=packed Lft hv (by omega) hs cap H ∅ g (by simp)
  simp only [sum_empty,sum_const_zero,mul_zero,add_zero] at f
  have b:=packed Lft hv (by omega) hs cap H A (R:=R*L)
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
theorem lower {v:Vec} (hv:N v=D) (hs:Lane.Clean v)
    (hd:10^8≤D) (ht:20≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B) :
    5/2*√D < B*loss D*log (4*D:ℕ):=by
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
  exact lower_aux hv hs hd ht cap R L u hl l (Nat.lt_floor_add_one _) y z (mass hd ht)
end Rows
end PowerEight.Fan.Ham
end

/-! # A bound for a² + 3 b² by local lines

A color fixes a line modulo the modulus, in the sense that the
determinant of two vectors of the same color vanishes there.
For an odd prime, primitive vectors lie on at most two lines
modulo any power. Peeling off a common factor costs two powers.
-/

namespace MixedBound
abbrev Pair := ℤ × ℤ

def form (v : Pair) := v.1^2 + 3*v.2^2
def wedge (v w : Pair) := v.1*w.2 - w.1*v.2
def plus (v w : Pair) := v.1*w.2 + w.1*v.2
def cut (p : ℕ) (v : Pair) : Pair := (v.1/p,v.2/p)

def Tag (m k : ℕ) : Prop :=
  ∃ f : Pair → ℕ, (∀ v, f v < k) ∧
    ∀ v w, (m:ℤ) ∣ form v → (m:ℤ) ∣ form w → f v = f w → (m:ℤ) ∣ wedge v w

lemma tag_one : Tag 1 1 := by
  refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,?_⟩
  simp

lemma code_eq {a b c d k : ℕ} (hc : c<k) (hd : d<k) (h : a*k+c=b*k+d) :
    a=b ∧ c=d := by
  have aux {u v x : ℕ} (hv : u<v) (hx : x<k) : u*k+x < v*k :=
    calc
      _ < u*k+k := Nat.add_lt_add_left hx _
      _ = (u+1)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right k hv
  have e : a=b := by
    rcases lt_trichotomy a b with u|u|u
    · have := aux u hc; omega
    · exact u
    · have := aux u hd; omega
  subst b
  exact ⟨rfl,Nat.add_left_cancel h⟩

lemma tag_mul {a b u v : ℕ} (c : a.Coprime b) (g : Tag a u) (h : Tag b v) :
    Tag (a*b) (u*v) := by
  obtain ⟨i,h₁,t₁⟩ := g
  obtain ⟨j,h₂,t₂⟩ := h
  refine ⟨fun w => i w*v + j w,fun w => ?_,?_⟩
  · calc
      _ < i w*v+v := Nat.add_lt_add_left (h₂ w) _
      _ = (i w+1)*v := by ring
      _ ≤ _ := Nat.mul_le_mul_right v (h₁ w)
  intro x y h k e
  rw [Nat.cast_mul] at h k ⊢
  obtain ⟨r,s⟩ := code_eq (h₂ x) (h₂ y) e
  apply c.isCoprime.mul_dvd
  · exact t₁ x y (dvd_of_mul_right_dvd h) (dvd_of_mul_right_dvd k) r
  · exact t₂ x y (dvd_of_mul_left_dvd h) (dvd_of_mul_left_dvd k) s

variable {p e : ℕ} {v w : Pair}

lemma iPrime (hp : p.Prime) : Prime (p:ℤ) := by
  simpa [Int.prime_iff_natAbs_prime] using hp

lemma pbase (h : ((p^e:ℕ):ℤ) ∣ form v) (l : 0 < e) : (p:ℤ) ∣ form v := by
  rw [Nat.cast_pow] at h
  exact dvd_trans (dvd_pow_self _ l.ne') h

lemma vert (hp : p.Prime) (h : (p:ℤ) ∣ form v) (a : (p:ℤ) ∣ v.2) :
    (p:ℤ) ∣ v.1 := by
  have d : (p:ℤ) ∣ 3*v.2^2 := dvd_mul_of_dvd_right (dvd_pow a (by decide:2≠0)) _
  exact (iPrime hp).dvd_of_dvd_pow ((dvd_add_left d).mp h)

lemma vert_left (hp : p.Prime) (h : (p:ℤ) ∣ form v) (a : (p:ℤ) ∣ v.2) (w : Pair) :
    (p:ℤ) ∣ wedge v w :=
  dvd_sub (dvd_mul_of_dvd_left (vert hp h a) _) (dvd_mul_of_dvd_right a _)

lemma vert_right (hp : p.Prime) (h : (p:ℤ) ∣ form w) (a : (p:ℤ) ∣ w.2) (v : Pair) :
    (p:ℤ) ∣ wedge v w :=
  dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_left (vert hp h a) _)

lemma wedge_or_plus (hp : p.Prime) (ho : 3<p) (he : 0<e)
    (h : ((p^e:ℕ):ℤ) ∣ form v) (k : ((p^e:ℕ):ℤ) ∣ form w)
    (a : ¬(p:ℤ) ∣ v.2) (b : ¬(p:ℤ) ∣ w.2) :
    ((p^e:ℕ):ℤ) ∣ wedge v w ∨ ((p^e:ℕ):ℤ) ∣ plus v w := by
  have pp := iPrime hp
  have po : ¬ (p:ℤ) ∣ 2 := fun d =>
    (show ¬ (p:ℤ) ≤ 2 by omega) (Int.le_of_dvd (by decide:0<(2:ℤ)) d)
  have pt : ¬ (p:ℤ) ∣ 3 := fun d =>
    (show ¬ (p:ℤ) ≤ 3 by omega) (Int.le_of_dvd (by decide:0<(3:ℤ)) d)
  have nv : ¬(p:ℤ) ∣ v.1 := by
    intro hx
    have dd : (p:ℤ) ∣ v.1^2 := dvd_pow hx (by decide:2≠0)
    have d : (p:ℤ) ∣ 3*v.2^2 := (dvd_add_right dd).mp (pbase h he)
    exact a (pp.dvd_of_dvd_pow ((pp.dvd_mul.mp d).resolve_left pt))
  have prod : (p:ℤ)^e ∣ wedge v w * plus v w := by
    rw [show wedge v w * plus v w = form v * w.2^2 - form w * v.2^2 from
      by unfold wedge plus form; ring]
    rw [Nat.cast_pow] at h k
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left k _)
  rw [Nat.cast_pow]
  by_cases d : (p:ℤ) ∣ wedge v w
  · have n : ¬ (p:ℤ) ∣ plus v w := by
      intro q
      have dd := dvd_add d q
      rw [show wedge v w + plus v w = 2*v.1*w.2 from by unfold wedge plus;ring] at dd
      exact Or.elim (pp.dvd_mul.mp ((pp.dvd_mul.mp dd).resolve_right b)) po nv
    exact .inl ((pp.coprime_iff_not_dvd.mpr n).pow_left.dvd_of_dvd_mul_right prod)
  exact .inr ((pp.coprime_iff_not_dvd.mpr d).pow_left.dvd_of_dvd_mul_left prod)

lemma primitive_two (hp : p.Prime) (ho : 3<p) (he : 0<e) :
    ∃ g : Pair → ℕ, (∀ v, g v < 2) ∧ ∀ v w,
    ((p^e:ℕ):ℤ) ∣ form v → ((p^e:ℕ):ℤ) ∣ form w →
    ¬(p:ℤ) ∣ v.2 → ¬(p:ℤ) ∣ w.2 → g v = g w → ((p^e:ℕ):ℤ) ∣ wedge v w := by
  by_cases q : ∃ u : Pair, ((p^e:ℕ):ℤ) ∣ form u ∧ ¬(p:ℤ) ∣ u.2
  · obtain ⟨u,h,r⟩ := q
    let g (v : Pair) : ℕ := if ((p^e:ℕ):ℤ) ∣ wedge u v then 0 else 1
    refine ⟨g,fun _ => by unfold g;split <;> decide,?_⟩
    intro v w a b m n t
    have s : IsCoprime ((p^e:ℕ):ℤ) u.2 := by
      rw [Nat.cast_pow];exact ((iPrime hp).coprime_iff_not_dvd.mpr r).pow_left
    apply s.dvd_of_dvd_mul_left
    by_cases z : ((p^e:ℕ):ℤ) ∣ wedge u v
    · have y : ((p^e:ℕ):ℤ) ∣ wedge u w := by
        by_contra f
        simp only [g,if_pos z,if_neg f,zero_ne_one] at t
      rw [show u.2*wedge v w = wedge u w*v.2-wedge u v*w.2 from by unfold wedge; ring]
      exact dvd_sub (dvd_mul_of_dvd_left y _) (dvd_mul_of_dvd_left z _)
    · have y : ¬ ((p^e:ℕ):ℤ) ∣ wedge u w := by
        intro f
        simp only [g,if_neg z,if_pos f,one_ne_zero] at t
      have d := (wedge_or_plus hp ho he h a r m).resolve_left z
      have l := (wedge_or_plus hp ho he h b r n).resolve_left y
      rw [show u.2*wedge v w = plus u v*w.2-plus u w*v.2 from by unfold wedge plus; ring]
      exact dvd_sub (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_left l _)
  exact ⟨fun _ => 0,fun _ => (by decide : 0 < (2:ℕ)),fun v _ h _ d => (q ⟨v,h,d⟩).elim⟩

end MixedBound

namespace MixedBound

variable {p e : ℕ} {v w : Pair}

lemma cut_form (hp : p.Prime) (h : (p:ℤ) ∣ form v) (a : (p:ℤ) ∣ v.2) :
    form v = (p:ℤ)^2 * form (cut p v) := by
  have x : (p:ℤ)*(cut p v).1=v.1 := Int.mul_ediv_cancel' (vert hp h a)
  have y : (p:ℤ)*(cut p v).2=v.2 := Int.mul_ediv_cancel' a
  unfold form
  conv => lhs; rw [← x,← y]
  ring

lemma cut_wedge (hp : p.Prime) (h : (p:ℤ) ∣ form v) (a : (p:ℤ) ∣ v.2)
    (k : (p:ℤ) ∣ form w) (b : (p:ℤ) ∣ w.2) :
    wedge v w = (p:ℤ)^2 * wedge (cut p v) (cut p w) := by
  have x : (p:ℤ)*(cut p v).1=v.1 := Int.mul_ediv_cancel' (vert hp h a)
  have y : (p:ℤ)*(cut p v).2=v.2 := Int.mul_ediv_cancel' a
  have z : (p:ℤ)*(cut p w).1=w.1 := Int.mul_ediv_cancel' (vert hp k b)
  have t : (p:ℤ)*(cut p w).2=w.2 := Int.mul_ediv_cancel' b
  unfold wedge
  conv => lhs; rw [← x,← y,← z,← t]
  ring

lemma cut_norm (hp : p.Prime)
    (h : ((p^(e+2):ℕ):ℤ) ∣ form v) (a : (p:ℤ) ∣ v.2) :
    ((p^e:ℕ):ℤ) ∣ form (cut p v) := by
  have d := pbase h (by omega)
  rw [cut_form hp d a,pow_add,mul_comm,Nat.cast_mul,Nat.cast_pow (m:=p) (n:=2)] at h
  obtain ⟨t,ht⟩ := h
  refine ⟨t,mul_left_cancel₀ (pow_ne_zero 2 (iPrime hp).ne_zero) ?_⟩
  rw [ht,mul_assoc]

lemma cut_scale (hp : p.Prime) (h : ((p^(e+2):ℕ):ℤ) ∣ form v)
    (k : ((p^(e+2):ℕ):ℤ) ∣ form w)
    (a : (p:ℤ) ∣ v.2) (b : (p:ℤ) ∣ w.2)
    (d : ((p^e:ℕ):ℤ) ∣ wedge (cut p v) (cut p w)) :
    ((p^(e+2):ℕ):ℤ) ∣ wedge v w := by
  rw [cut_wedge hp (pbase h (by omega)) a (pbase k (by omega)) b,
    pow_add,mul_comm,Nat.cast_mul,Nat.cast_pow (m:=p) (n:=2)]
  exact mul_dvd_mul_left _ d

lemma odd_tag (hp : p.Prime) (ho : 3<p) (e : ℕ) :
    Tag (p^e) (e+1) := by
  induction e using Nat.twoStepInduction with
  | zero => simpa using tag_one
  | one =>
    obtain ⟨g,r,s⟩ := primitive_two hp ho (by decide:0<1)
    refine ⟨g,r,?_⟩
    intro v w h k t
    by_cases a : (p:ℤ) ∣ v.2
    · rw [pow_one]
      exact vert_left hp (pbase h (by decide)) a w
    by_cases b : (p:ℤ) ∣ w.2
    · rw [pow_one]
      exact vert_right hp (pbase k (by decide)) b v
    exact s v w h k a b t
  | more e ih _ =>
    obtain ⟨f,r,s⟩ := ih
    obtain ⟨g,u,z⟩ := primitive_two hp ho (by omega:0<e+2)
    let F (v : Pair) := if (p:ℤ) ∣ v.2 then f (cut p v)+2 else g v
    refine ⟨F,fun v => ?_,?_⟩
    · have := r (cut p v)
      have := u v
      unfold F;split <;> omega
    intro v w h k t
    unfold F at t
    split_ifs at t with a b b
    · exact cut_scale hp h k a b (s _ _ (cut_norm hp h a) (cut_norm hp k b) (by omega))
    · have := u w;omega
    · have := u v;omega
    · exact z v w h k a b t

def Rare (p : ℕ) : Prop := p=3 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=23 ∨ p=29

lemma odd_rare (h : Rare p) (o : p≠3) :
    ∀ a b : Fin p, (a.val^2+3*b.val^2)%p=0 → b.val=0 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals decide +kernel

lemma rare_vert (hp : p.Prime) (r : Rare p) (o : p≠3) (h : (p:ℤ) ∣ form v) :
    (p:ℤ) ∣ v.2 := by
  have ip : 0<(p:ℤ) := by exact_mod_cast hp.pos
  let u (x : ℤ) : Fin p :=
    ⟨(x%p).toNat,by have := Int.emod_lt_of_pos x ip;omega⟩
  have j (x : ℤ) : ((u x).val:ℤ)=x%p := by
    unfold u
    exact Int.toNat_of_nonneg (Int.emod_nonneg x ip.ne')
  have e : ((u v.1).val^2+3*(u v.2).val^2)%p=0 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod]
    push_cast
    rw [j,j]
    have l : v.1%p ≡ v.1 [ZMOD (p:ℤ)] := Int.emod_emod _ _
    have k : v.2%p ≡ v.2 [ZMOD (p:ℤ)] := Int.emod_emod _ _
    have g := (l.pow 2).add ((Int.ModEq.refl (3:ℤ)).mul (k.pow 2))
    exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_zero_iff_dvd.mp (g.trans (Int.modEq_zero_iff_dvd.mpr h)))
  have f := odd_rare r o (u v.1) (u v.2) e
  rw [Int.dvd_iff_emod_eq_zero,← j,f];rfl

lemma three_drop (h : (9:ℤ) ∣ form v) : (3:ℤ) ∣ v.2 := by
  have p : Prime (3:ℤ) := by decide
  have l : (3:ℤ) ∣ v.1 :=
    p.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_right (3:ℤ) (v.2^2))).mp
      (dvd_trans (by decide:(3:ℤ)∣9) h))
  have d : (9:ℤ) ∣ v.1^2 := pow_dvd_pow_of_dvd l 2
  have g : (9:ℤ) ∣ 3*v.2^2 := (dvd_add_right d).mp h
  exact p.dvd_of_dvd_pow (show (3:ℤ)∣v.2^2 by omega)

lemma rare_tag (hp : p.Prime) (r : Rare p) (e : ℕ) : Tag (p^e) 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simpa using tag_one
  | one =>
    rw [pow_one]
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,?_⟩
    intro v w h k _
    by_cases o : p=3
    · subst p
      have l (a : Pair) (q : ((3:ℕ):ℤ) ∣ form a) : ((3:ℕ):ℤ) ∣ a.1 :=
        (iPrime hp).dvd_of_dvd_pow
          ((dvd_add_left (dvd_mul_right ((3:ℕ):ℤ) (a.2^2))).mp q)
      exact dvd_sub (dvd_mul_of_dvd_left (l v h) _) (dvd_mul_of_dvd_left (l w k) _)
    exact vert_left hp h (rare_vert hp r o h) w
  | more e ih _ =>
    obtain ⟨f,t,g⟩ := ih
    refine ⟨fun v => f (cut p v),fun v => t _,?_⟩
    have u (v : Pair) (h : ((p^(e+2):ℕ):ℤ) ∣ form v) : (p:ℤ) ∣ v.2 := by
      by_cases o : p=3
      · subst p
        apply three_drop
        exact dvd_trans (by rw [pow_add,Nat.cast_mul];exact dvd_mul_left _ _) h
      exact rare_vert hp r o (pbase h (by omega))
    intro v w h k t
    exact cut_scale hp h k (u v h) (u w k)
      (g _ _ (cut_norm hp h (u v h)) (cut_norm hp k (u w k)) t)

lemma two_drop (h : (8:ℤ) ∣ form v) : (2:ℤ) ∣ v.2 := by
  have sq8 (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
    rw [sq,Int.mul_emod]
    have a : 0 ≤ x%8 := by omega
    have b : x%8<8 := by omega
    interval_cases x%8 <;> decide
  have a := sq8 v.1
  have b := sq8 v.2
  unfold form at h
  exact (show Prime (2:ℤ) by decide).dvd_of_dvd_pow (show (2:ℤ)∣v.2^2 by omega)

def phase (v : Pair) : ℕ := if 2 ∣ v.2 then 0 else if 4 ∣ v.1-v.2 then 1 else 2

lemma phase_dvd {v w : Pair} (h : (4:ℤ) ∣ form v) (k : (4:ℤ) ∣ form w)
    (e : phase v = phase w) : (4:ℤ) ∣ wedge v w := by
  have same (a : Pair) (m : (4:ℤ) ∣ form a) : 2 ∣ a.1 - a.2 := by
    have f (x : ℤ) : x^2 % 2 = x%2 := by
      rw [sq,Int.mul_emod]
      rcases (by omega:x%2=0 ∨ x%2=1) with l|l <;> rw [l] <;> decide
    have := f a.1
    have := f a.2
    unfold form at m
    omega
  have a := same v h
  have b := same w k
  have u : (2:ℤ) ∣ v.2 ∧ (2:ℤ) ∣ w.2 ∨
      (4:ℤ) ∣ v.1-v.2 ∧ (4:ℤ) ∣ w.1-w.2 ∨
      (4:ℤ) ∣ v.1+v.2 ∧ (4:ℤ) ∣ w.1+w.2 := by
    unfold phase at e
    split_ifs at e <;> omega
  unfold wedge
  rcases u with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩
  · have g : (2:ℤ) ∣ v.1 := by omega
    have t : (2:ℤ) ∣ w.1 := by omega
    exact dvd_sub (mul_dvd_mul g d) (mul_dvd_mul t c)
  · rw [show v.1*w.2-w.1*v.2=(v.1-v.2)*w.2-(w.1-w.2)*v.2 from by ring]
    exact dvd_sub (dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left d _)
  · rw [show v.1*w.2-w.1*v.2=(v.1+v.2)*w.2-(w.1+w.2)*v.2 from by ring]
    exact dvd_sub (dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left d _)

lemma two_one : Tag (2^1) 1 := by
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,?_⟩
    intro v w h k r
    norm_num only [pow_one,Nat.cast_ofNat] at h k ⊢
    have f (x : ℤ) : x^2 % 2 = x%2 := by
      rw [sq,Int.mul_emod]
      rcases (by omega:x%2=0 ∨ x%2=1) with l|l <;> rw [l] <;> decide
    have a := f v.1
    have b := f v.2
    have c := f w.1
    have d := f w.2
    unfold form at h k
    have j : (2:ℤ) ∣ v.1-v.2 := by omega
    have t : (2:ℤ) ∣ w.1-w.2 := by omega
    unfold wedge
    rw [show v.1*w.2-w.1*v.2=(v.1-v.2)*w.2-(w.1-w.2)*v.2 from by ring]
    exact dvd_sub (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left t _)

lemma two_tag (e : ℕ) : Tag (2^e) 3 := by
  have p : Nat.Prime 2 := by decide
  induction e using Nat.twoStepInduction with
  | zero => exact ⟨fun _ => 0,fun _ => (by decide:(0:ℕ)<3),fun v w _ _ _ => by simp⟩
  | one =>
    obtain ⟨f,c,g⟩ := two_one
    exact ⟨f,fun v => (c v).trans (by decide),g⟩
  | more e ih _ =>
    by_cases e0 : e=0
    · subst e
      refine ⟨phase,fun v => by unfold phase;split_ifs <;> decide,fun v w h k t => ?_⟩
      exact phase_dvd h k t
    obtain ⟨f,t,g⟩ := ih
    refine ⟨fun v => f (cut 2 v),fun v => t _,?_⟩
    have u (v : Pair) (h : ((2^(e+2):ℕ):ℤ) ∣ form v) : ((2:ℕ):ℤ) ∣ v.2 := by
      apply two_drop
      rw [Nat.cast_pow] at h
      exact dvd_trans (pow_dvd_pow (2:ℤ) (by omega:3≤e+2)) h
    intro v w h k t
    exact cut_scale p h k (u v h) (u w k)
      (g _ _ (cut_norm p h (u v h)) (cut_norm p k (u w k)) t)

end MixedBound

namespace MixedBound

/-! We use only low prime powers explicitly. Above 31 each local
factor (e+1) has fifth power at most p^e. -/
noncomputable def extra (n p : ℕ) (c : ℝ) := if p ∣ n then c else 1
noncomputable def budget (n : ℕ) := extra n 2 61 * extra n 7 5 *
  extra n 13 (5/2) * extra n 19 (17/10) * extra n 31 (26/25)

lemma extra_mul {a b p : ℕ} (u : a.Coprime b) (hp : p.Prime) (c : ℝ) :
    extra (a*b) p c = extra a p c * extra b p c := by
  have h : p∣a → ¬p∣b := by
    intro l m
    have t := Nat.dvd_gcd l m
    rw [u.gcd_eq_one] at t
    exact hp.ne_one (Nat.eq_one_of_dvd_one t)
  unfold extra
  simp only [hp.dvd_mul]
  by_cases d : p∣a
  · simp [d,h d]
  simp [d]

lemma budget_mul {a b : ℕ} (u : a.Coprime b) :
    budget (a*b) = budget a * budget b := by
  unfold budget
  rw [extra_mul u (by decide:Nat.Prime 2),extra_mul u (by decide:Nat.Prime 7),
      extra_mul u (by decide:Nat.Prime 13),extra_mul u (by decide:Nat.Prime 19),
      extra_mul u (by decide:Nat.Prime 31)]
  ring

lemma budget_upper (n : ℕ) : budget n ≤ 1500 := by
  unfold budget extra
  split_ifs <;> norm_num
lemma budget_upper' {n : ℕ} (u : ¬2∣n) : budget n ≤ 24 := by
  unfold budget extra
  rw [if_neg u]
  split_ifs <;> norm_num

lemma budget_lower (n : ℕ) : 1 ≤ budget n := by
  unfold budget extra
  split_ifs <;> norm_num

lemma bound_step {p k e : ℕ} (b : ℝ)
    (t : ((k:ℝ)+2)^5 ≤ p*((k:ℝ)+1)^5)
    (u : k≤e) (z : ((k:ℝ)+1)^5 ≤ b*(p:ℝ)^k) :
    ((e:ℝ)+1)^5 ≤ b*(p:ℝ)^e := by
  induction e, u using Nat.le_induction with
  | base => exact z
  | succ e a ih =>
    have q : ((e:ℝ)+2)*(k+1) ≤ ((k:ℝ)+2)*(e+1) := by
      linarith [show (k:ℝ) ≤ e by exact_mod_cast a]
    have f := pow_le_pow_left₀ (by positivity) q 5
    rw [mul_pow,mul_pow] at f
    rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num,pow_succ]
    apply le_of_mul_le_mul_right _ (by positivity:0<((k:ℝ)+1)^5)
    calc
      _ ≤ _ := f
      _ ≤ _ := mul_le_mul_of_nonneg_right t (by positivity)
      _ = (p:ℝ)*((k:ℝ)+1)^5*((e:ℝ)+1)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

lemma budget_seven (e : ℕ) (he : 0 < e) :
    ((e:ℝ)+1)^5 ≤ budget (7^e)*(7:ℝ)^e := by
  have b : (5:ℝ) ≤ budget (7^e) := by
    unfold budget extra
    rw [if_pos (dvd_pow_self 7 he.ne')]
    split_ifs <;> norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right b (by positivity))
  by_cases s : e<4
  · interval_cases e <;> norm_num
  exact bound_step (k:=4) (p:=7) _ (by norm_num) (by omega) (by norm_num)

lemma budget_big {p e : ℕ} (hp : 11≤p) (he : 0<e)
    (j : 32 ≤ budget (p^e)*(p:ℝ)) :
    ((e:ℝ)+1)^5 ≤ budget (p^e)*(p:ℝ)^e := by
  apply bound_step (k:=1) _ _ he
  · norm_num;exact j
  · norm_num; linarith [show (11:ℝ) ≤ p by exact_mod_cast hp]

instance rareDec (p : ℕ) : Decidable (Rare p) := by unfold Rare;infer_instance

lemma small_primes : ∀ p : Fin 32, p.val.Prime →
    Rare p.val ∨ p.val=2 ∨ p.val=7 ∨ p.val=13 ∨ p.val=19 ∨ p.val=31 := by
  decide +kernel

lemma budget_primes {p e : ℕ} (hp : p.Prime) (he : 0<e) (h : ¬ Rare p)
    (h2 : p ≠ 2) : ((e:ℝ)+1)^5 ≤ budget (p^e)*(p:ℝ)^e := by
  by_cases r : p<32
  · rcases (small_primes ⟨p,r⟩ hp).resolve_left h with a|a|a|a|a
    · exact (h2 a).elim
    · change p=7 at a
      subst p
      exact budget_seven _ he
    · change p=13 at a
      subst p
      apply budget_big (by decide) he
      unfold budget extra
      rw [if_pos (dvd_pow_self 13 he.ne')]
      split_ifs <;> norm_num
    · change p=19 at a
      subst p
      apply budget_big (by decide) he
      unfold budget extra
      rw [if_pos (dvd_pow_self 19 he.ne')]
      split_ifs <;> norm_num
    · change p=31 at a
      subst p
      apply budget_big (by decide) he
      unfold budget extra
      rw [if_pos (dvd_pow_self 31 he.ne')]
      split_ifs <;> norm_num
  apply budget_big (by omega) he
  have a : (32:ℝ) ≤ p := by exact_mod_cast le_of_not_gt r
  exact le_trans a (le_mul_of_one_le_left (by positivity) (budget_lower _))

lemma budget_two (e : ℕ) (he : 0<e) :
    ∃ k : ℕ, Tag (2^e) k ∧ (k:ℝ)^5 ≤ budget (2^e)*↑(2^e:ℕ) := by
  have b : (61:ℝ) ≤ budget (2^e) := by
    unfold budget extra
    rw [if_pos (dvd_pow_self 2 he.ne')]
    split_ifs <;> norm_num
  by_cases z : e=1
  · subst e
    refine ⟨1,two_one,?_⟩
    norm_num only [Nat.cast_one,one_pow,pow_one,Nat.cast_ofNat] at b ⊢
    linarith
  refine ⟨3,two_tag e,?_⟩
  have a : (4:ℝ) ≤ ↑(2^e:ℕ) := by
    exact_mod_cast (show 4≤2^e from Nat.pow_le_pow_right (by decide:0<2) (by omega:2≤e))
  exact (by norm_num : ((3:ℕ):ℝ)^5 ≤ 61*4).trans (mul_le_mul b a (by norm_num) (by linarith))

theorem tags (n : ℕ) (hn : 0<n) : ∃ k : ℕ, Tag n k ∧ (k:ℝ)^5 ≤ budget n*n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine ⟨1,tag_one,?_⟩
    simpa using budget_lower 1
  | prime_pow p e hp he =>
    by_cases h : Rare p
    · refine ⟨1,rare_tag hp h e,?_⟩
      have a : (1:ℝ) ≤ ↑(p^e:ℕ) := by exact_mod_cast hn
      rw [Nat.cast_one,one_pow]
      exact one_le_mul_of_one_le_of_one_le (budget_lower _) a
    by_cases h2 : p=2
    · subst p
      exact budget_two e he
    have o : 3<p := by have := hp.two_le; unfold Rare at h;omega
    refine ⟨e+1,odd_tag hp o _,?_⟩
    push_cast; exact budget_primes hp he h h2
  | coprime a b ha hb c u v =>
    obtain ⟨i,g,x⟩ := u (by omega)
    obtain ⟨j,h,y⟩ := v (by omega)
    refine ⟨i*j,tag_mul c g h,?_⟩
    rw [Nat.cast_mul,mul_pow,budget_mul c,Nat.cast_mul]
    have r := mul_le_mul x y (by positivity) (le_trans (by positivity) x)
    exact r.trans_eq (by ring)

theorem tags3 (n : ℕ) (hn : 0<n) :
    ∃ k : ℕ, Tag n k ∧ (k:ℝ)^5 ≤ 1500*n ∧ (¬2∣n → (k:ℝ)^5 ≤ 24*n) := by
  obtain ⟨k,h,t⟩ := tags n hn
  exact ⟨k,h,t.trans (mul_le_mul_of_nonneg_right (budget_upper _) (by positivity)),
    fun u => t.trans (mul_le_mul_of_nonneg_right (budget_upper' u) (by positivity))⟩
end MixedBound

namespace MixedBound

/-! On the ellipse of norm m, a color contains at most two points. -/

lemma wedge_vanish {v w : Pair} {m : ℕ} (h : form v=m) (k : form w=m)
    (d : (m:ℤ) ∣ wedge v w) :
    v=w ∨ (v.1= -w.1 ∧ v.2= -w.2) := by
  let t := v.1*w.1+3*v.2*w.2
  have a : t^2 + 3*wedge v w ^ 2 = (m:ℤ)^2 := by
    rw [sq (m:ℤ)]
    conv => rhs; lhs; rw [← h]
    conv => rhs; rhs; rw [← k]
    unfold form wedge t
    ring
  have b : wedge v w=0 := by
    by_contra ne
    have q : (m:ℤ) ≤ |wedge v w| :=
      Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (wedge v w) with j|j <;> rw [j];exact d;exact dvd_neg.mpr d)
    have u := pow_le_pow_left₀ (by positivity) q 2
    rw [sq_abs] at u
    nlinarith [sq_pos_of_ne_zero ne]
  rw [b] at a
  have e : t^2=(m:ℤ)^2 := by linarith
  unfold form at h k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with q|q
  · left
    unfold t at q
    have f : v.1-w.1=0 := by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne,sq_nonneg (v.2-w.2)]
    have g : v.2-w.2=0 := by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne,sq_nonneg (v.1-w.1)]
    exact Prod.ext (by omega) (by omega)
  · right
    unfold t at q
    have f : v.1+w.1=0 := by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne,sq_nonneg (v.2+w.2)]
    have g : v.2+w.2=0 := by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne,sq_nonneg (v.1+w.1)]
    omega

def side (v : Pair) : ℕ := if 0<v.1 ∨ (v.1=0 ∧ 0≤v.2) then 1 else 0

lemma lines {m k : ℕ} (g : Tag m k) :
    ∃ T : Finset Pair, T.card ≤ 2*k ∧ ∀ v, form v=m → v∈T := by
  classical
  obtain ⟨f,h,p⟩ := g
  let F (v : Pair) := f v*2+side v
  have s (v : Pair) : side v < 2 := by unfold side;split <;> decide
  have inj (v w : Pair) (a : form v=m) (b : form w=m) (e : F v=F w) : v=w := by
    obtain ⟨l,r⟩ := code_eq (s v) (s w) e
    rcases wedge_vanish a b (p v w (dvd_of_eq a.symm) (dvd_of_eq b.symm) l) with eq|⟨j,z⟩
    · exact eq
    unfold side at r
    split_ifs at r <;> apply Prod.ext <;> omega
  have pick (i : ℕ) : ∃ w : Pair, ∀ v, form v=m → F v=i → v=w := by
    by_cases r : ∃ w, form w=m ∧ F w=i
    · obtain ⟨w,p,l⟩ := r
      exact ⟨w,fun v u g => inj v w u p (g.trans l.symm)⟩
    exact ⟨(0,0), fun v u l => (r ⟨v,u,l⟩).elim⟩
  choose W q using pick
  refine ⟨(Finset.range (2*k)).image W,Finset.card_image_le.trans (by simp),?_⟩
  intro v hv
  have j := h v
  have l := s v
  exact Finset.mem_image.mpr ⟨F v,Finset.mem_range.mpr (by unfold F;omega),(q (F v) v hv rfl).symm⟩

end MixedBound

/-! Map a parity class on a primitive sphere into a binary ellipse.
The six signed-height units of the earlier reduction are useful here:
under nonattainability their oriented height is actually fixed. -/

namespace MixedBound
open PowerEight PowerEight.Fan Finset OMA.S_oeis_a036559 BarlowInput

lemma first_input : BarlowInput.H1 := by
  intro m _ h4 he
  obtain ⟨x,y,z,t⟩ := OMAmo302465R1H1Legendre.legendre_three_squares (2*m)
    (fun a b f => even_input_no_obstruction h4 he ⟨a,b,f⟩)
  exact ⟨x,y,z,by exact_mod_cast t.symm⟩

def D (n : ℕ) := if n%2=1 then 6*n else 3*n/2
def scale (n : ℕ) : ℤ := if n%2=1 then 1 else 2
def ht (n : ℕ) : ℤ := if n%3=1 then 0 else 1
def M (n : ℕ) := if n%2=1 then (if n%3=1 then n else n-2) else (n-2)/12

lemma seed {n : ℕ} (u : ¬ 4∣n) (j : n%16≠10) :
    ∃ v, N v=D n ∧ Lane.Clean v ∧ v.z%2=(D n:ℤ)%2 := by
  obtain ⟨v,c,e⟩ := Lane.primitive OMAmo302465R1H1Legendre.legendre_three_squares
                    (n:=D n) (by unfold D;split <;> omega)
  have a : v.z%2=(D n:ℤ)%2 ∨ v.x%2=(D n:ℤ)%2 ∨ v.y%2=(D n:ℤ)%2 := by
    have l := sq_four v.x
    have j := sq_four v.y
    have r := sq_four v.z
    simp only [N,dot,← sq] at e
    omega
  rcases a with a|a|a
  · exact ⟨v,e,c,a⟩
  · refine ⟨⟨v.z,v.y,v.x⟩,?_,?_,a⟩
    · simp only [N,dot] at *
      linarith
    · intro p hp f
      exact c p hp ⟨f.2.2,f.2.1,f.1⟩
  · refine ⟨⟨v.x,v.z,v.y⟩,?_,?_,a⟩
    · simp only [N,dot] at *
      linarith
    · intro p hp f
      exact c p hp ⟨f.1,f.2.2,f.2.1⟩

def signs : Finset ℤ := {1,-1}
lemma sig_mem {s : ℤ} : s∈signs ↔ s=1 ∨ s= -1 := by simp [signs]

lemma unit3 (x : ℤ) : x^2%3=1 ∨ x^2%9=0 := by
  rcases (by omega:x%3=0 ∨ x%3=1 ∨ x%3=2) with h|h|h
  · right
    rw [show x=3*(x/3) by omega,mul_pow]
    exact Int.mul_emod_right _ _
  · left;rw [sq,Int.mul_emod,h];decide
  · left;rw [sq,Int.mul_emod,h];decide

lemma orient (x : ℤ) (h : x^2%3=1) :
    ∃ s∈signs,(s*x)%3=1 := by
  rw [sq,Int.mul_emod] at h
  rcases (by omega:x%3=0 ∨ x%3=1 ∨ x%3=2) with e|e|e
  · rw [e] at h; contradiction
  · exact ⟨1,sig_mem.mpr (.inl rfl),by simpa using e⟩
  · exact ⟨-1,sig_mem.mpr (.inr rfl),by simp;omega⟩

lemma sign_sq {s : ℤ} (h : s∈signs) (x : ℤ) : (s*x)^2=x^2 := by
  rcases sig_mem.mp h with rfl|rfl <;> ring

lemma ht_value {n : ℕ} {a b c : ℤ}
    (h3 : ¬3∣n) (bad : ¬Attainable n)
    (h : 6*(n:ℤ)=a^2+b^2+c^2) (ha : a%3=1) (hb : b%3=1) (hc : c%3=1) :
    a+b+c= -6*ht n := by
  have l : |a+b+c|<12 := lt_of_not_ge (fun f => bad ((signed_squares_iff h3).mp
    ⟨a,b,c,h,ha,hb,hc,f⟩))
  rw [abs_lt] at l
  have s2 (x:ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases (by omega:x%2=0 ∨ x%2=1) with e|e <;> rw [e] <;> decide
  have j := s2 a
  have k := s2 b
  have t := s2 c
  have f (x:ℤ) (r : x%3=1) : x^2%9=(2*x-1)%9 := by
    have g : x^2 = 2*x-1 + (x-1)^2 := by ring
    have i : (x-1)^2=9*((x-1)/3)^2 := by
      calc
        _ = (3*((x-1)/3))^2 := congrArg (fun z:ℤ => z^2) (by omega)
        _ = _ := by ring
    omega
  have p := f a ha
  have q := f b hb
  have r := f c hc
  unfold ht;split <;> omega

lemma orient3 {a b c : ℤ} {n : ℕ} (u : ¬3∣n)
    (e : 6*(n:ℤ)=a^2+b^2+c^2) : a^2%3=1 ∧ b^2%3=1 ∧ c^2%3=1 := by
  have := unit3 a
  have := unit3 b
  have := unit3 c
  omega
end MixedBound

namespace MixedBound
open PowerEight PowerEight.Fan Finset OMA.S_oeis_a036559

def embed (n : ℕ) (p : Pair) : Vec :=
  if n%2=1 then
    ⟨p.1-3*p.2-2*ht n,p.1+3*p.2-2*ht n,-2*p.1-2*ht n⟩
  else
    ⟨3*p.2-3*p.1-1,3*p.2+3*p.1-1,-6*p.2-1⟩

lemma s2 (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (by omega:x%2=0 ∨ x%2=1) with h|h <;> rw [h] <;> decide

lemma slice {n : ℕ} (u : ¬4∣n) (v : ¬3∣n) (bad : ¬Attainable n)
    {x y z : ℤ} (h : x^2+y^2+z^2=(D n:ℤ)) (p : z%2=(D n:ℤ)%2)
    (a : (scale n*x)%3=1) (b : (scale n*y)%3=1) (c : (scale n*z)%3=1) :
    (n%2=1 ∨ n%3=2) ∧ ∃ q, form q=(M n:ℤ) ∧ embed n q=⟨x,y,z⟩ := by
  have t : (scale n)^2 * (D n:ℤ) = 6*n := by
    unfold D scale;split <;> push_cast <;> norm_num <;> omega
  have eq : 6*(n:ℤ)=(scale n*x)^2+(scale n*y)^2+(scale n*z)^2 := by
    rw [←t,←h];ring
  have j := ht_value v bad eq a b c
  unfold scale at *
  by_cases e : n%2=1
  · simp only [if_pos e,one_mul] at a b c j
    simp only [D,if_pos e,Nat.cast_mul,Nat.cast_ofNat] at h p
    let U := -z/2-ht n
    let V := (y-x)/6
    have X : x=U-3*V-2*ht n := by unfold U V;omega
    have Y : y=U+3*V-2*ht n := by unfold U V;omega
    have Z : z= -2*U-2*ht n := by unfold U;omega
    refine ⟨Or.inl e,(U,V),?_,?_⟩
    · have s : U^2+3*V^2+2*(ht n)^2=(n:ℤ) := by
        rw [X,Y,Z] at h
        linarith only [h]
      change U^2+3*V^2=(M n:ℤ)
      unfold M ht at *
      split_ifs at * <;> norm_num at * <;> omega
    · simp only [embed,if_pos e,Vec.mk.injEq]
      exact ⟨X.symm,Y.symm,Z.symm⟩
  · simp only [if_neg e] at a b c j
    have odd : (D n:ℤ)%2=1 := by unfold D;rw [if_neg e];omega
    have r := s2 x
    have s := s2 y
    have t := s2 z
    have l : ht n=1 := by unfold ht at *;split_ifs at * <;> omega
    let U := (y-x)/6
    let V := (-z-1)/6
    have X : x=3*V-3*U-1 := by unfold U V;omega
    have Y : y=3*V+3*U-1 := by unfold U V;omega
    have Z : z= -6*V-1 := by unfold V;omega
    refine ⟨Or.inr (by unfold ht at l; split at l <;> omega),(U,V),?_,?_⟩
    · have f : 18*(U^2+3*V^2)+3=(D n:ℤ) := by
        rw [X,Y,Z] at h
        linarith only [h]
      change U^2+3*V^2=(M n:ℤ)
      unfold M D at *
      rw [if_neg e];rw [if_neg e] at f;omega
    · simp only [embed,if_neg e,Vec.mk.injEq]
      exact ⟨X.symm,Y.symm,Z.symm⟩

def signed (n : ℕ) (p : Pair × ℤ × ℤ × ℤ) : Vec :=
  let q := embed n p.1
  ⟨p.2.1*q.x,p.2.2.1*q.y,p.2.2.2*q.z⟩

lemma fiber {n : ℕ} (h4 : ¬4∣n) (h3 : ¬3∣n) (bad : ¬Attainable n)
    {w : Vec} (e : N w=D n) (y : w.z%2=(D n:ℤ)%2) :
    (n%2=1 ∨ n%3=2) ∧ ∃ l a b c, form l=(M n:ℤ) ∧ a∈signs ∧ b∈signs ∧
      c∈signs ∧ signed n (l,a,b,c)=w := by
    simp only [N,dot,← sq] at e
    have t : (scale n)^2 * (D n:ℤ) = 6*n := by
      unfold D scale;split <;> push_cast <;> norm_num <;> omega
    have eq : 6*(n:ℤ)=(scale n*w.x)^2+(scale n*w.y)^2+(scale n*w.z)^2 := by
      rw [←t,←e];ring
    obtain ⟨a,b,c⟩ := orient3 h3 eq
    obtain ⟨a,A,X⟩ := orient _ a
    obtain ⟨b,B,Y⟩ := orient _ b
    obtain ⟨c,C,Z⟩ := orient _ c
    have E : (a*w.x)^2+(b*w.y)^2+(c*w.z)^2=(D n:ℤ) := by
      rw [sign_sq A,sign_sq B,sign_sq C]; exact e
    have P : (c*w.z)%2=(D n:ℤ)%2 := by
      rw [← s2,sign_sq C,s2,y]
    rw [mul_left_comm] at X Y Z
    obtain ⟨qn,l,l₀,l₁⟩ := slice h4 h3 bad E P X Y Z
    refine ⟨qn,l,a,b,c,l₀,A,B,C,?_⟩
    simp only [signed,l₁]
    have sgn {i : ℤ} (m : i∈signs) (x : ℤ) : i*(i*x)=x := by
      rcases sig_mem.mp m with rfl|rfl <;> ring
    rw [sgn A,sgn B,sgn C]

lemma upper {n k : ℕ} {v : Vec} (ev : v.z%2=(D n:ℤ)%2)
    (h4 : ¬4∣n) (h3 : ¬3∣n) (bad : ¬Attainable n)
    (g : Tag (M n) k) : Ham.Rows.Maximal v (D n) (16*k) := by
  obtain ⟨T,j,r⟩ := lines g
  intro S q
  have sub : S ⊆ (T ×ˢ signs ×ˢ signs ×ˢ signs).image (signed n) := by
    intro w hw
    obtain ⟨e,p⟩ := q w hw
    obtain ⟨_,l,a,b,c,l₀,A,B,C,h⟩ := fiber h4 h3 bad e (p.2.2.1.trans ev)
    exact mem_image.mpr ⟨(l,a,b,c),mem_product.mpr
      ⟨r _ l₀,mem_product.mpr ⟨A,mem_product.mpr ⟨B,C⟩⟩⟩,h⟩
  have y := (card_le_card sub).trans card_image_le
  rw [card_product,card_product,card_product,show signs.card=2 by decide] at y
  omega
end MixedBound

namespace MixedBound
open OMA.S_oeis_a036559 PowerEight.Fan PowerEight.Fan.Ham.Rows Real

lemma log_twenty {m : ℕ} (h : 128000000≤ m) : 20 ≤ log ((4*m:ℕ):ℝ) := by
  have r : (512000000:ℝ)≤↑(4*m:ℕ) := by exact_mod_cast (show 512000000 ≤ 4*m by omega)
  apply (le_log_iff_exp_le (by linarith)).mpr
  apply le_trans _ r
  have a : exp 1≤2.72 := by linarith [exp_one_lt_d9]
  have j := pow_le_pow_left₀ (exp_pos 1).le a 20
  rw [← exp_nat_mul] at j
  norm_num at j
  linarith

lemma exponential {m t : ℝ} (_hm : 0< m) (ht : 20≤t) (e : exp t=4*m) :
    (20*t)^10 ≤ (4*m)^3 := by
  have r : 400 ≤ exp 6 := by
    have h : (2.718:ℝ)≤exp 1 := by linarith [exp_one_gt_d9]
    have g := pow_le_pow_left₀ (by norm_num) h 6
    rw [← exp_nat_mul] at g
    norm_num at g
    linarith
  have l : t/20 ≤ exp (3/10*t-6) := by linarith [add_one_le_exp (3/10*t-6)]
  have a : 20*t ≤ exp (3/10*t) := by
    have z := mul_le_mul r l (by linarith) (exp_pos _).le
    rw [← exp_add,show 6+(3/10*t-6) = 3/10*t by ring] at z
    linarith
  apply le_trans (pow_le_pow_left₀ (by linarith) a 10)
  rw [← exp_nat_mul,← e,← exp_nat_mul]
  norm_num
  exact le_of_eq (by ring)

lemma wins {m t y : ℝ} (hm : 0< m) (ht : 20≤t) (e : exp t=4*m)
    (hy : 0≤y) (z : y^5=m) : 32*y*t ≤ 5/2*√m := by
  have tp : 0<t := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:10≠0)).mp
  have s : (32*y*t)^10 = 32^10*m^2*t^10 := by
    rw [← z];ring
  have r : (5/2*√m)^10 = (5/2:ℝ)^10*m^5 := by
    rw [mul_pow,show (√m)^10=((√m)^2)^5 by ring,sq_sqrt hm.le]
  rw [s,r]
  have u := mul_le_mul_of_nonneg_right (exponential hm ht e) (sq_nonneg m)
  linarith only [u,show 0≤ m^5 by positivity]


lemma log_high {m : ℕ} (h : 1500000000 ≤ m) : 45/2 ≤ log ((4*m:ℕ):ℝ) := by
  have r : (6000000000:ℝ)≤↑(4*m:ℕ) := by exact_mod_cast (show 6000000000≤4*m by omega)
  apply (le_log_iff_exp_le (by linarith)).mpr
  apply le_trans _ r
  apply (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide:2≠0)).mp
  have a : exp 1≤2.72 := by linarith [exp_one_lt_d9]
  have j := pow_le_pow_left₀ (exp_pos 1).le a 45
  rw [← exp_nat_mul] at j ⊢
  norm_num at j ⊢
  linarith only [j]
lemma expo_high {m t : ℝ} (_hm : 0< m) (ht : 45/2≤t) (e : exp t=4*m) :
    (36*t)^10 ≤ (4*m)^3 := by
  have r : 400 ≤ exp 6 := by
    have h : (2.718:ℝ)≤exp 1 := by linarith [exp_one_gt_d9]
    have g := pow_le_pow_left₀ (by norm_num) h 6
    rw [← exp_nat_mul] at g
    norm_num at g
    linarith
  have v : 21/10 ≤ exp (3/4) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide:4≠0)).mp
    have a : (2.718:ℝ)≤exp 1 := by linarith [exp_one_gt_d9]
    have j := pow_le_pow_left₀ (by norm_num) a 3
    rw [← exp_nat_mul] at j ⊢
    norm_num at j ⊢
    linarith only [j]
  have R : 840 ≤ exp (27/4) := by
    have q:=mul_le_mul r v (by norm_num) (exp_pos _).le
    rw [←exp_add] at q
    norm_num at q
    linarith only [q]
  have l : t/23 ≤ exp (3/10*t-27/4) := by linarith [add_one_le_exp (3/10*t-27/4)]
  have a : 36*t ≤ exp (3/10*t) := by
    have z := mul_le_mul R l (by linarith) (exp_pos _).le
    rw [← exp_add,show 27/4+(3/10*t-27/4) = 3/10*t by ring] at z
    linarith
  apply le_trans (pow_le_pow_left₀ (by linarith) a 10)
  rw [← exp_nat_mul,← e,← exp_nat_mul]
  norm_num
  exact le_of_eq (by ring)

lemma wins_high {m t y : ℝ} (hm : 0< m) (ht : 45/2≤t) (e : exp t=4*m)
    (hy : 0≤y) (z : y^5=m) : 59*y*t ≤ 5/2*√m := by
  have tp : 0<t := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:10≠0)).mp
  have s : (59*y*t)^10 = 59^10*m^2*t^10 := by
    rw [← z];ring
  have r : (5/2*√m)^10 = (5/2:ℝ)^10*m^5 := by
    rw [mul_pow,show (√m)^10=((√m)^2)^5 by ring,sq_sqrt hm.le]
  rw [s,r]
  have u := mul_le_mul_of_nonneg_right (expo_high hm ht e) (sq_nonneg m)
  linarith only [u,show 0≤ m^5 by positivity]

theorem large {n : ℕ} (h4 : ¬4∣n) (h3 : ¬3∣n) (f : n%16≠10)
    (dm : 128000000 ≤ D n)
    (de : 2 ∣ M n → 1500000000 ≤ D n) : Attainable n := by
  by_contra h
  obtain ⟨v,t,c,e⟩ := seed h4 f
  have pos : 0 < M n := by
    unfold M D at *
    split_ifs at * <;> omega
  obtain ⟨a,p,u,j⟩ := tags3 (M n) pos
  have ht := log_twenty dm
  have z := lower t c (by omega) ht (upper e h4 h3 h p)
  have dp : 0 < (D n:ℝ) := by exact_mod_cast (show 0<D n by omega)
  let y := (D n:ℝ) ^ ((5:ℕ):ℝ)⁻¹
  have root : y^5=(D n:ℝ) := rpow_inv_natCast_pow dp.le (by decide)
  have hp : 0≤y := by unfold y;positivity
  have ex : exp (log ((4*D n:ℕ):ℝ)) = 4*↑(D n) := by
    rw [exp_log (by exact_mod_cast (show 0<4*D n by omega))]
    push_cast;rfl
  have l : loss (D n)=3/2 := by
    unfold loss
    rw [if_neg (show D n%3≠1 by unfold D;split <;> omega)]
  rw [l,Nat.cast_mul,Nat.cast_ofNat] at z
  have hl : 0 ≤ log ((4*D n:ℕ):ℝ) := by linarith
  by_cases s : 2 ∣ M n
  · have d : 18*(M n:ℝ) ≤ D n := by
      exact_mod_cast (show 18*M n ≤ D n by unfold M D at *;split_ifs at * <;> omega)
    have x : 16*(a:ℝ)*(3/2) ≤ 59*y := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:5≠0)).mp
      rw [mul_pow,mul_pow,mul_pow,root]
      linarith only [u,d,dp]
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right x hl).trans
      (wins_high dp (log_high (de s)) ex hp root))) z
  have d : 6*(M n:ℝ) ≤ D n := by
    exact_mod_cast (show 6*M n ≤ D n by unfold M D;split_ifs <;> omega)
  have x : 16*(a:ℝ)*(3/2) ≤ 32*y := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:5≠0)).mp
    rw [mul_pow,mul_pow,mul_pow,root]
    linarith only [j s,d,dp]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right x hl).trans (wins dp ht ex hp root))) z

end MixedBound

/-! The remaining finite ranges are covered by bit vectors.

For each row n = G*i + r the three columns add the quotients of
x², 3y² and 2z² by G. Their chosen residues u,v,w have sum congruent
to r. We shift once more by the carry (u+v+w)/G. Each column samples
a few arithmetic progressions of inputs, checking both its residue
and its lower bound. Short lists of full triples fill the remaining bits.
All we need about a row is the soundness of a set bit. -/
namespace MixedBound.Bits
open OMA.S_oeis_a036559 BarlowInput

abbrev Triples := List (ℕ × ℕ × ℕ)

def bits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bits f i ||| f i

def shift (G c r m old a s j : ℕ) :=
  let x := a+s*j
  let b := c*x*x
  if m≤x ∧ b%G=r then old <<< (b/G) else 0

def column (G c r m old : ℕ) : Triples → ℕ
  | [] => 0
  | (a,s,k)::l => bits (shift G c r m old a s) k ||| column G c r m old l

def mainPart (G r u v w : ℕ) (X Y Z : Triples) :=
  let a := column G 1 u 0 1 X
  let b := column G 3 v 0 a Y
  let d := column G 2 w 2 b Z
  if (u+v+w)%G=r then d <<< ((u+v+w)/G) else 0

def bonus (G r : ℕ) : Triples → ℕ
  | [] => 0
  | (x,y,z)::l =>
    let b := x*x + 3*y*y + 2*z*z
    (if 2≤z ∧ b%G=r then 1 <<< (b/G) else 0) ||| bonus G r l

def skip (G r : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::l => (if b%G=r then 1 <<< (b/G) else 0) ||| skip G r l

def exc : List ℕ := [1,2,5,7,13,14,23,38,230]
def width (W : ℕ) := 2^W-1
def entry (G W r u v w : ℕ) (X Y Z L : Triples) :=
  (mainPart G r u v w X Y Z ||| bonus G r L ||| skip G r exc) &&& width W

lemma hit {f : ℕ → ℕ} {m n : ℕ} (h : (bits f m).testBit n=true) :
    ∃ i< m, (f i).testBit n=true := by
  induction m with
  | zero => simp only [bits,Nat.zero_testBit,Bool.false_eq_true] at h
  | succ m ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,u,f⟩ := ih h
      exact ⟨i,by omega,f⟩
    exact ⟨m,by omega,h⟩

lemma one {i j : ℕ} (h : (1 <<< i : ℕ).testBit j=true) : i=j := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  exact of_decide_eq_true h

lemma move {u i j : ℕ} (h : (u <<< i).testBit j=true) :
    i≤j ∧ u.testBit (j-i)=true := by
  rwa [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h

lemma peel {G c r m old i : ℕ} {L : Triples}
    (h : (column G c r m old L).testBit i=true) :
    ∃ x j, m≤x ∧ old.testBit j=true ∧ G*i+r=G*j+c*x*x := by
  induction L with
  | nil => simp only [column,Nat.zero_testBit,Bool.false_eq_true] at h
  | cons p l ih =>
    obtain ⟨a,s,k⟩ := p
    rw [column,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨u,_,f⟩ := hit h
      unfold shift at f
      dsimp only at f
      split at f
      next q =>
        obtain ⟨d,e⟩ := q
        obtain ⟨b,t⟩ := move f
        let x := a+s*u
        refine ⟨x,i-c*x*x/G,d,t,?_⟩
        have p := Nat.mod_add_div (c*x*x) G
        have k : c*x*x%G=r := e
        have f : c*x*x/G ≤ i := b
        rw [k] at p
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left G f
        omega
      next => simp only [Nat.zero_testBit,Bool.false_eq_true] at f
    exact ih h

lemma found {n x y z : ℕ} (g : 2≤z)
    (h : n = x*x+3*y*y+2*z*z) : Attainable n := by
  refine ⟨(x:ℤ)-y,2*(y:ℤ),z,?_,Or.inl ?_⟩
  · rw [h]
    push_cast
    ring
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast g

lemma major {n G r u v w : ℕ} {X Y Z : Triples} (e : n%G=r)
    (h : (mainPart G r u v w X Y Z).testBit (n/G)=true) : Attainable n := by
  unfold mainPart at h
  dsimp only at h
  split at h
  next q =>
    obtain ⟨t,m⟩ := move h
    obtain ⟨z,i,b,p,r₁⟩ := peel m
    obtain ⟨y,j,_,s,r₂⟩ := peel p
    obtain ⟨x,k,_,d,r₃⟩ := peel s
    have k0 : k=0 := (one (i:=0) (j:=k) (by simpa using d)).symm
    have l := Nat.mod_add_div n G
    rw [e] at l
    have f := Nat.mod_add_div (u+v+w) G
    rw [q] at f
    rw [k0,mul_zero,one_mul] at r₃
    rw [Nat.mul_sub] at r₁
    have := Nat.mul_le_mul_left G t
    exact found (x:=x) (y:=y) b (by omega)
  next => simp only [Nat.zero_testBit,Bool.false_eq_true] at h

lemma matchN {n G r b : ℕ} (e : n%G=r) (f : b%G=r) (g : b/G=n/G) : n=b := by
  have p := Nat.mod_add_div n G
  have q := Nat.mod_add_div b G
  rw [e] at p
  rw [f,g] at q
  exact p.symm.trans q

lemma minor {n G r : ℕ} {L : Triples} (e : n%G=r)
    (h : (bonus G r L).testBit (n/G)=true) : Attainable n := by
  induction L with
  | nil => simp only [bonus,Nat.zero_testBit,Bool.false_eq_true] at h
  | cons p l ih =>
    obtain ⟨x,y,z⟩ := p
    rw [bonus] at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next q => exact found (x:=x) (y:=y) q.1 (matchN e q.2 (one h))
      next => simp only [Nat.zero_testBit,Bool.false_eq_true] at h
    exact ih h

lemma exempt {n G r : ℕ} {L : List ℕ} (e : n%G=r)
    (h : (skip G r L).testBit (n/G)=true) : n∈L := by
  induction L with
  | nil => simp only [skip,Nat.zero_testBit,Bool.false_eq_true] at h
  | cons b l ih =>
    rw [skip,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next q => exact List.mem_cons.mpr (Or.inl (matchN e q (one h)))
      next => simp only [Nat.zero_testBit,Bool.false_eq_true] at h
    exact List.mem_cons.mpr (Or.inr (ih h))

lemma avoid {n : ℕ} (s : ¬small n) (c : ¬core n) : n∉exc := by
  simp only [small,Finset.mem_insert,Finset.mem_singleton,core] at s c
  simp only [exc,List.mem_cons,List.not_mem_nil]
  tauto

lemma verified {n G W r u v w : ℕ} {X Y Z L : Triples}
    (s : n∉exc) (p : n/G<W) (e : n%G=r) (cert : entry G W r u v w X Y Z L=width W) :
    Attainable n := by
  have z : (entry G W r u v w X Y Z L).testBit (n/G)=true := by
    rw [cert,width,Nat.testBit_two_pow_sub_one,decide_eq_true_iff];exact p
  rw [entry,Nat.testBit_and,Bool.and_eq_true] at z
  have y := z.1
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at y
  rcases y with (q|q)|q
  · exact major e q
  · exact minor e q
  · exact (s (exempt e q)).elim

end MixedBound.Bits

namespace MixedBound.Bits
open OMA.S_oeis_a036559

def hintsOdd0 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd0 : entry 48 450000 1 4 27 18
    [(2,12,388),(10,12,387)] [(3,8,336),(5,8,335)] [(3,6,548)] hintsOdd0 = width 450000 := by decide +kernel

def hintsOdd1 : Triples := [
  (3,6,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd1 : entry 48 450000 5 0 3 2
    [(0,12,388)] [(1,8,336),(7,8,335)] [(5,6,547),(7,6,547)] hintsOdd1 = width 450000 := by decide +kernel

def hintsOdd2 : Triples := [
  (2,3,6)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd2 : entry 48 450000 7 25 12 18
    [(5,24,194),(11,24,194),(13,24,194),(19,24,193)] [(2,4,671)] [(3,6,548)] hintsOdd2 = width 450000 := by decide +kernel

def hintsOdd3 : Triples := [
  (0,1,2),(12,3,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd3 : entry 48 450000 11 9 0 2
    [(3,24,194),(21,24,193)] [(0,4,671)] [(5,6,547),(7,6,547)] hintsOdd3 = width 450000 := by decide +kernel

def hintsOdd4 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd4 : entry 48 450000 13 16 27 18
    [(4,12,387),(8,12,387)] [(3,8,336),(5,8,335)] [(3,6,548)] hintsOdd4 = width 450000 := by decide +kernel

def hintsOdd5 : Triples := [
  (3,0,2),(3,4,2),(15,0,4),(9,12,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd5 : entry 48 450000 17 36 27 2
    [(6,12,387)] [(3,8,336),(5,8,335)] [(5,6,547),(7,6,547)] hintsOdd5 = width 450000 := by decide +kernel

def hintsOdd6 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd6 : entry 48 450000 19 1 0 18
    [(1,24,194),(7,24,194),(17,24,193),(23,24,193)] [(0,4,671)] [(3,6,548)] hintsOdd6 = width 450000 := by decide +kernel

def hintsOdd7 : Triples := [
  (6,9,4),(18,25,8)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd7 : entry 48 450000 23 9 12 2
    [(3,24,194),(21,24,193)] [(2,4,671)] [(5,6,547),(7,6,547)] hintsOdd7 = width 450000 := by decide +kernel

def hintsOdd8 : Triples := [
  (1,0,6)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd8 : entry 48 450000 25 4 3 18
    [(2,12,388),(10,12,387)] [(1,8,336),(7,8,335)] [(3,6,548)] hintsOdd8 = width 450000 := by decide +kernel

def hintsOdd9 : Triples := [
  (3,2,2)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd9 : entry 48 450000 29 0 27 2
    [(0,12,388)] [(3,8,336),(5,8,335)] [(5,6,547),(7,6,547)] hintsOdd9 = width 450000 := by decide +kernel

def hintsOdd10 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd10 : entry 48 450000 31 1 12 18
    [(1,24,194),(7,24,194),(17,24,193),(23,24,193)] [(2,4,671)] [(3,6,548)] hintsOdd10 = width 450000 := by decide +kernel

def hintsOdd11 : Triples := [
  (0,3,2),(0,5,2)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd11 : entry 48 450000 35 33 0 2
    [(9,24,194),(15,24,194)] [(0,4,671)] [(5,6,547),(7,6,547)] hintsOdd11 = width 450000 := by decide +kernel

def hintsOdd12 : Triples := [
  (7,2,6)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd12 : entry 48 450000 37 16 3 18
    [(4,12,387),(8,12,387)] [(1,8,336),(7,8,335)] [(3,6,548)] hintsOdd12 = width 450000 := by decide +kernel

def hintsOdd13 : Triples := [
  (3,0,4),(3,4,8),(21,0,4),(69,0,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd13 : entry 48 450000 41 36 3 2
    [(6,12,387)] [(1,8,336),(7,8,335)] [(5,6,547),(7,6,547)] hintsOdd13 = width 450000 := by decide +kernel

def hintsOdd14 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd14 : entry 48 450000 43 25 0 18
    [(5,24,194),(11,24,194),(13,24,194),(19,24,193)] [(0,4,671)] [(3,6,548)] hintsOdd14 = width 450000 := by decide +kernel

def hintsOdd15 : Triples := [
  (6,1,2),(6,3,4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowOdd15 : entry 48 450000 47 33 12 2
    [(9,24,194),(15,24,194)] [(2,4,671)] [(5,6,547),(7,6,547)] hintsOdd15 = width 450000 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma smallOdd {n : ℕ} (s : n∉exc) (a : n%6=1 ∨ n%6=5) (p : n<21600000) :
    Attainable n := by
  have t : n/48 < 450000 := by omega
  have b : n%48=1 ∨ n%48=5 ∨ n%48=7 ∨ n%48=11 ∨ n%48=13 ∨ n%48=17 ∨ n%48=19 ∨ n%48=23 ∨ n%48=25 ∨ n%48=29 ∨ n%48=31 ∨ n%48=35 ∨ n%48=37 ∨ n%48=41 ∨ n%48=43 ∨ n%48=47 := by omega
  rcases b with b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b
  · exact verified s t b rowOdd0
  · exact verified s t b rowOdd1
  · exact verified s t b rowOdd2
  · exact verified s t b rowOdd3
  · exact verified s t b rowOdd4
  · exact verified s t b rowOdd5
  · exact verified s t b rowOdd6
  · exact verified s t b rowOdd7
  · exact verified s t b rowOdd8
  · exact verified s t b rowOdd9
  · exact verified s t b rowOdd10
  · exact verified s t b rowOdd11
  · exact verified s t b rowOdd12
  · exact verified s t b rowOdd13
  · exact verified s t b rowOdd14
  · exact verified s t b rowOdd15

def hintsSide0 : Triples := [
  (15,3,13),(45,9,5),(51,9,5),(60,18,5),(63,13,19),(93,7,11),(111,21,17)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide0 : entry 192 450000 14 0 108 98
    [(0,24,388)] [(6,16,336),(10,16,335)] [(7,48,137),(23,48,137),(25,48,137),(41,48,137)] hintsSide0 = width 450000 := by decide +kernel

def hintsSide1 : Triples := [
  (33,7,19),(42,12,13),(51,3,25),(99,5,19),(102,4,13),(102,12,19),(186,4,13),
  (330,40,17)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide1 : entry 192 450000 38 132 48 50
    [(18,48,194),(30,48,194)] [(4,8,671)] [(5,48,137),(11,48,137),(37,48,137),(43,48,137)] hintsSide1 = width 450000 := by decide +kernel

def hintsSide2 : Triples := [
  (3,1,5),(12,2,7),(51,17,5),(69,23,5),(87,11,17),(93,1,5),(93,25,7),
  (144,2,5)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide2 : entry 192 450000 62 0 108 146
    [(0,24,388)] [(6,16,336),(10,16,335)] [(13,48,137),(19,48,137),(29,48,137),(35,48,137)] hintsSide2 = width 450000 := by decide +kernel

def hintsSide3 : Triples := [
  (6,0,5),(15,1,5),(18,0,13),(30,0,13),(54,0,5),(57,9,5),(69,5,11),
  (159,17,5)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide3 : entry 192 450000 86 132 48 98
    [(18,48,194),(30,48,194)] [(4,8,671)] [(7,48,137),(23,48,137),(25,48,137),(41,48,137)] hintsSide3 = width 450000 := by decide +kernel

def hintsSide4 : Triples := [
  (15,3,5),(21,1,5),(15,5,17),(36,6,5),(51,9,13),(69,15,5),(75,23,17)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide4 : entry 192 450000 110 0 12 98
    [(0,24,388)] [(2,16,336),(14,16,335)] [(7,48,137),(23,48,137),(25,48,137),(41,48,137)] hintsSide4 = width 450000 := by decide +kernel

def hintsSide5 : Triples := [
  (9,1,5),(15,1,7),(21,3,5),(27,5,7),(63,7,5),(69,13,5),(105,7,7),
  (138,12,11)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide5 : entry 192 450000 134 132 48 146
    [(18,48,194),(30,48,194)] [(4,8,671)] [(13,48,137),(19,48,137),(29,48,137),(35,48,137)] hintsSide5 = width 450000 := by decide +kernel

def hintsSide6 : Triples := [
  (27,9,13),(39,3,13),(48,14,13),(105,5,17),(132,10,7),(216,14,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide6 : entry 192 450000 158 0 108 50
    [(0,24,388)] [(6,16,336),(10,16,335)] [(5,48,137),(11,48,137),(37,48,137),(43,48,137)] hintsSide6 = width 450000 := by decide +kernel

def hintsSide7 : Triples := [
  (9,1,7),(30,4,17),(45,11,7),(63,15,13),(69,5,19),(105,15,17),(111,23,25)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowSide7 : entry 192 450000 182 132 0 50
    [(18,48,194),(30,48,194)] [(0,8,671)] [(5,48,137),(11,48,137),(37,48,137),(43,48,137)] hintsSide7 = width 450000 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma smallSide {n : ℕ} (s : n∉exc) (a : n%24=14) (p : n<86400000) :
    Attainable n := by
  have t : n/192 < 450000 := by omega
  have b : n%192=14 ∨ n%192=38 ∨ n%192=62 ∨ n%192=86 ∨ n%192=110 ∨ n%192=134 ∨ n%192=158 ∨ n%192=182 := by omega
  rcases b with b|b|b|b|b|b|b|b
  · exact verified s t b rowSide0
  · exact verified s t b rowSide1
  · exact verified s t b rowSide2
  · exact verified s t b rowSide3
  · exact verified s t b rowSide4
  · exact verified s t b rowSide5
  · exact verified s t b rowSide6
  · exact verified s t b rowSide7

def hintsDeep0 : Triples := [
  (24,4,17),(90,22,5),(114,6,7),(162,6,5),(198,10,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep0 : entry 1200 840000 2 0 1152 50
    [(0,60,530)] [(28,100,184),(72,100,183)] [(5,30,749),(25,30,748)] hintsDeep0 = width 840000 := by decide +kernel

def hintsDeep1 : Triples := [
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep1 : entry 1200 840000 50 0 0 50
    [(0,60,530)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep1 = width 840000 := by decide +kernel

def hintsDeep2 : Triples := [
  (84,8,5),(90,30,7),(102,18,31),(120,40,7),(138,38,19),(150,30,7),(240,80,7),
  (270,54,5),(330,10,7),(438,2,11)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep2 : entry 1200 840000 98 0 48 50
    [(0,60,530)] [(4,100,184),(96,100,183)] [(5,30,749),(25,30,748)] hintsDeep2 = width 840000 := by decide +kernel

def hintsDeep3 : Triples := [
  (6,2,7),(36,0,5),(48,8,5),(60,4,7),(66,2,17),(78,2,5),(84,8,7),
  (90,6,13),(96,12,7),(102,10,11),(108,12,5),(156,16,11),(180,4,7),(264,84,29),
  (330,6,13),(336,28,7),(354,62,7),(390,46,7),(390,66,17),(660,4,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep3 : entry 1200 840000 146 996 300 50
    [(114,300,106),(186,300,106)] [(10,20,917)] [(5,30,749),(25,30,748)] hintsDeep3 = width 840000 := by decide +kernel

def hintsDeep4 : Triples := [
  (12,0,5),(36,4,5),(48,8,7),(54,10,17),(66,14,5),(78,2,7),(84,0,13),
  (84,20,13),(90,22,11),(96,24,5),(108,12,7),(114,10,7),(108,28,17),(114,30,7),
  (120,28,11),(132,12,13),(192,4,29),(222,38,17),(252,28,13),(342,42,13),(354,90,17),
  (366,86,5),(402,46,11),(414,10,7),(570,182,31),(678,2,7),(696,100,17),(1416,360,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep4 : entry 1200 840000 194 1044 300 50
    [(138,300,106),(162,300,106)] [(10,20,917)] [(5,30,749),(25,30,748)] hintsDeep4 = width 840000 := by decide +kernel

def hintsDeep5 : Triples := [
  (84,4,13),(102,14,5),(108,24,5),(138,10,7),(144,16,37),(270,42,5),(264,56,13),
  (312,40,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep5 : entry 1200 840000 242 0 192 50
    [(0,60,530)] [(8,100,184),(92,100,183)] [(5,30,749),(25,30,748)] hintsDeep5 = width 840000 := by decide +kernel

def hintsDeep6 : Triples := [
  (12,4,7),(30,2,17),(48,4,13),(60,8,7),(78,6,7),(84,8,11),(96,12,11),
  (102,14,7),(108,24,7),(120,8,7),(108,36,13),(126,18,11),(162,6,13),(168,24,13),
  (174,18,11),(186,22,11),(204,12,11),(204,8,29),(210,22,13),(216,8,11),(222,26,17),
  (210,58,7),(240,16,19),(234,42,11),(228,56,7),(246,38,11),(258,26,7),(258,34,23),
  (264,28,11),(276,32,11),(282,14,17),(294,2,11),(288,36,23),(312,4,7),(300,56,29),
  (300,72,13),(300,84,19),(348,36,7),(342,54,17),(360,8,7),(372,24,17),(372,44,7),
  (360,72,13),(378,66,13),(390,46,11),(414,22,11),(432,16,7),(438,34,17),(450,2,17),
  (444,52,11),(462,6,13),(456,52,11),(468,24,13),(462,54,7),(438,106,37),(480,28,13),
  (468,76,13),(468,84,7),(492,4,17),(480,96,11),(510,2,17),(510,22,13),(510,54,11),
  (534,42,11),(492,136,13),(522,106,7),(552,36,7),(552,56,17),(600,8,7),(570,122,13),
  (528,176,17),(624,8,19),(630,58,7),(630,78,37),(588,156,13),(648,36,7),(648,64,7),
  (654,78,19),(678,46,23),(690,66,31),(666,142,11),(726,42,19),(660,208,7),(792,64,13),
  (786,102,29),(810,58,7),(822,106,7),(858,26,7),(870,62,23),(858,126,7),(876,88,29),
  (852,164,7),(906,102,11),(930,154,11),(1008,36,13),(972,244,7),(1092,76,7),(1092,124,7),
  (1104,212,11),(1230,206,29),(1332,44,23),(1176,372,41),(1302,314,7),(1470,142,7),(1518,114,17),
  (1410,358,7),(1590,34,19),(1590,254,11),(1704,172,19),(1704,212,11)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep6 : entry 1200 840000 290 0 528 962
    [(0,60,530)] [(24,100,184),(76,100,183)] [(41,150,150),(59,150,150),(91,150,150),(109,150,149)] hintsDeep6 = width 840000 := by decide +kernel

def hintsDeep7 : Triples := [
  (96,0,19),(96,32,5),(138,22,11),(150,14,25),(168,32,11),(234,62,5),(318,42,31),
  (510,86,5),(636,8,55),(732,32,11)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep7 : entry 1200 840000 338 0 0 338
    [(0,60,530)] [(0,20,917)] [(13,150,150),(37,150,150),(113,150,149),(137,150,149)] hintsDeep7 = width 840000 := by decide +kernel

def hintsDeep8 : Triples := [
  (18,2,5),(36,8,7),(48,12,5),(54,18,7),(66,14,11),(66,22,17),(78,22,5),
  (90,14,7),(96,12,13),(96,24,11),(96,32,7),(114,2,17),(108,32,5),(126,2,7),
  (126,18,13),(120,36,7),(138,10,11),(360,36,7),(342,82,5),(396,12,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep8 : entry 1200 840000 386 336 0 50
    [(144,300,106),(156,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep8 = width 840000 := by decide +kernel

def hintsDeep9 : Triples := [
  (18,2,7),(36,0,13),(48,12,7),(60,8,11),(156,40,7),(192,32,7),(198,42,13),
  (192,52,23),(252,64,11),(294,10,7),(288,52,17),(324,20,23),(312,92,7),(492,36,29)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep9 : entry 1200 840000 434 384 0 50
    [(72,300,106),(228,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep9 = width 840000 := by decide +kernel

def hintsDeep10 : Triples := [
  (84,4,17),(96,24,13),(114,14,7),(138,14,5),(168,44,35),(270,38,5),(384,64,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep10 : entry 1200 840000 482 0 432 50
    [(0,60,530)] [(12,100,184),(88,100,183)] [(5,30,749),(25,30,748)] hintsDeep10 = width 840000 := by decide +kernel

def hintsDeep11 : Triples := [
  (18,6,7),(36,8,11),(60,12,7),(72,4,7),(84,12,11),(90,14,11),(90,22,17),
  (108,16,7),(108,24,13),(120,36,11),(126,38,19),(138,26,23),(132,44,7),(162,14,7),
  (168,16,37),(168,44,7),(180,36,11),(186,42,11),(204,8,19),(210,14,11),(210,22,17),
  (216,12,11),(222,46,7),(234,38,11),(252,36,13),(252,64,13),(270,42,13),(282,6,7),
  (252,76,7),(270,78,17),(300,36,11),(342,14,17),(348,24,7),(354,18,11),(330,86,11),
  (360,36,11),(366,22,19),(378,46,7),(384,28,19),(378,54,7),(402,26,7),(402,74,7),
  (384,112,11),(426,62,19),(432,56,7),(438,46,13),(450,22,17),(456,28,11),(468,24,17),
  (468,44,7),(468,56,7),(486,2,31),(492,16,7),(444,132,31),(474,102,11),(480,92,37),
  (510,22,17),(510,58,13),(522,34,17),(528,36,23),(504,108,31),(492,136,17),(528,104,7),
  (558,26,13),(558,66,7),(522,154,7),(570,122,17),(600,88,7),(570,162,7),(660,88,7),
  (630,162,7),(690,14,11),(612,196,13),(714,2,19),(720,92,13),(660,208,13),(756,68,19),
  (774,38,19),(750,154,29),(768,124,17),(798,66,23),(780,136,11),(870,14,11),(810,194,19),
  (870,86,11),(864,128,29),(918,66,13),(912,124,23),(954,18,11),(888,204,13),(1002,34,23),
  (1014,2,31),(936,248,19),(1032,44,7),(1074,2,11),(1080,88,7),(1176,52,11),(1182,26,17),
  (1206,182,19),(1266,78,19),(1230,194,19),(1290,38,7),(1278,206,13),(1350,122,17),(1368,196,23),
  (1452,76,7),(1506,118,19),(1590,42,13),(1626,18,29),(1632,84,13),(1680,88,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep11 : entry 1200 840000 530 0 1152 578
    [(0,60,530)] [(28,100,184),(72,100,183)] [(17,150,150),(67,150,150),(83,150,150),(133,150,149)] hintsDeep11 = width 840000 := by decide +kernel

def hintsDeep12 : Triples := [
  (18,2,11),(90,10,17),(108,8,19),(108,32,11),(198,22,19),(210,10,17),(234,18,25),
  (264,12,25),(396,48,5),(438,98,19)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep12 : entry 1200 840000 578 0 528 50
    [(0,60,530)] [(24,100,184),(76,100,183)] [(5,30,749),(25,30,748)] hintsDeep12 = width 840000 := by decide +kernel

def hintsDeep13 : Triples := [
  (24,0,5),(42,2,5),(54,2,7),(54,18,13),(72,8,5),(78,10,11),(84,12,13),
  (84,24,11),(90,26,7),(102,18,5),(96,32,13),(114,14,11),(120,4,17),(144,48,17),
  (264,36,11),(300,4,17),(384,68,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep13 : entry 1200 840000 626 276 300 50
    [(126,300,106),(174,300,106)] [(10,20,917)] [(5,30,749),(25,30,748)] hintsDeep13 = width 840000 := by decide +kernel

def hintsDeep14 : Triples := [
  (24,4,5),(42,2,7),(54,6,5),(60,12,11),(72,8,7),(78,2,17),(84,16,5),
  (84,16,25),(90,22,19),(102,18,7),(108,16,11),(114,10,17),(114,26,5),(126,10,7),
  (228,8,7),(288,72,17),(318,30,5),(336,76,5),(378,78,13),(414,10,17)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep14 : entry 1200 840000 674 624 0 50
    [(132,300,106),(168,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep14 = width 840000 := by decide +kernel

def hintsDeep15 : Triples := [
  (84,16,7),(102,34,5),(132,20,7),(132,40,7),(186,26,43),(186,46,17),(198,66,35),
  (228,36,5),(288,0,17),(324,16,17),(324,84,17),(372,100,37),(408,56,5),(378,114,35),
  (438,10,17),(504,16,37),(552,16,5)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep15 : entry 1200 840000 722 0 0 722
    [(0,60,530)] [(0,20,917)] [(19,150,150),(31,150,150),(119,150,149),(131,150,149)] hintsDeep15 = width 840000 := by decide +kernel

def hintsDeep16 : Triples := [
  (18,6,13),(42,6,7),(48,16,7),(60,12,13),(66,18,11),(90,18,7),(108,16,13),
  (102,34,7),(120,12,13),(120,24,11),(132,4,7),(132,16,17),(138,46,17),(168,4,7),
  (168,16,17),(162,34,23),(174,22,11),(180,12,13),(198,26,13),(198,34,7),(204,12,31),
  (210,18,7),(192,56,7),(216,8,19),(222,14,7),(240,24,11),(240,32,7),(228,56,17),
  (246,18,29),(264,28,19),(270,26,11),(252,64,17),(270,74,11),(300,12,13),(288,64,13),
  (300,68,7),(318,34,17),(282,94,13),(312,76,7),(300,92,17),(330,54,19),(342,26,17),
  (324,72,11),(348,24,13),(330,82,7),(360,32,7),(372,56,17),(390,26,11),(390,74,11),
  (408,44,7),(414,22,19),(420,32,7),(432,4,7),(420,68,7),(420,92,17),(450,26,11),
  (444,52,19),(438,74,7),(420,108,17),(462,26,7),(462,86,13),(474,82,19),(510,26,11),
  (492,84,13),(510,62,13),(510,74,11),(510,82,7),(528,36,7),(540,32,7),(552,16,7),
  (582,6,13),(570,86,29),(582,94,13),(600,52,23),(642,6,7),(642,66,13),(588,164,13),
  (660,32,7),(660,68,7),(660,132,7),(678,114,7),(720,52,23),(720,92,17),(750,26,11),
  (738,114,13),(714,178,19),(750,118,43),(750,142,17),(804,52,11),(774,182,19),(840,32,7),
  (792,176,17),(828,136,7),(810,182,7),(888,36,13),(834,182,11),(888,104,17),(852,184,7),
  (930,42,17),(852,236,17),(906,158,11),(948,64,17),(948,164,17),(1008,116,13),(1020,96,19),
  (1062,14,13),(1026,182,19),(1002,226,13),(990,298,23),(1140,68,7),(1176,28,11),(1170,82,7),
  (1188,4,17),(1188,24,7),(1206,2,19),(1224,28,11),(1248,56,23),(1212,196,17),(1248,224,37),
  (1308,44,7),(1320,32,7),(1308,144,7),(1350,162,13),(1362,174,7),(1380,188,37),(1434,18,11),
  (1410,158,17),(1272,396,13),(1434,162,29),(1470,62,13),(1470,74,11),(1440,288,13),(1416,332,11),
  (1488,304,17),(1470,346,19),(1608,16,13),(1590,226,11),(1650,462,13),(2028,396,13),(2202,74,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep16 : entry 1200 840000 770 0 1152 818
    [(0,60,530)] [(28,100,184),(72,100,183)] [(47,150,150),(53,150,150),(97,150,150),(103,150,149)] hintsDeep16 = width 840000 := by decide +kernel

def hintsDeep17 : Triples := [
  (78,2,31),(96,28,5),(114,18,5),(132,28,11),(162,22,19)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep17 : entry 1200 840000 818 0 768 50
    [(0,60,530)] [(16,100,184),(84,100,183)] [(5,30,749),(25,30,748)] hintsDeep17 = width 840000 := by decide +kernel

def hintsDeep18 : Triples := [
  (24,8,7),(36,12,13),(54,10,5),(66,2,7),(72,12,5),(66,22,23),(84,16,11),
  (180,16,7),(306,22,17),(324,8,7),(534,34,11),(924,292,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep18 : entry 1200 840000 866 816 0 50
    [(96,300,106),(204,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep18 = width 840000 := by decide +kernel

def hintsDeep19 : Triples := [
  (24,0,13),(42,10,5),(54,10,7),(66,6,5),(72,12,7),(78,14,11),(78,22,17),
  (96,4,5),(102,2,7),(180,32,11),(318,46,11),(678,42,13)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep19 : entry 1200 840000 914 864 0 50
    [(108,300,106),(192,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep19 = width 840000 := by decide +kernel

def hintsDeep20 : Triples := [
  (30,2,5),(42,10,7),(72,0,17),(96,4,7),(108,20,7),(210,2,25),(216,44,7),
  (330,2,5),(348,0,23),(354,34,17),(432,0,13),(426,106,17),(534,6,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep20 : entry 1200 840000 962 0 0 962
    [(0,60,530)] [(0,20,917)] [(41,150,150),(59,150,150),(91,150,150),(109,150,149)] hintsDeep20 = width 840000 := by decide +kernel

def hintsDeep21 : Triples := [
  (30,2,7),(42,6,13),(66,2,11),(72,4,17),(90,2,7),(90,18,13),(102,6,7),
  (108,4,7),(120,16,11),(120,36,19),(132,36,7),(150,2,7),(150,18,13),(156,12,11),
  (168,36,7),(180,16,11),(192,4,7),(198,6,7),(198,34,13),(210,2,7),(198,66,13),
  (234,2,11),(228,36,13),(210,66,11),(258,14,23),(252,44,7),(270,2,7),(270,38,17),
  (270,66,11),(288,36,17),(282,54,13),(300,16,11),(300,48,7),(312,16,7),(330,18,13),
  (300,84,11),(342,54,7),(348,44,7),(318,94,17),(348,56,7),(360,48,7),(378,26,7),
  (384,48,11),(402,6,7),(378,94,47),(402,66,13),(384,112,19),(426,42,11),(408,96,7),
  (432,56,17),(444,12,11),(450,38,17),(456,28,31),(462,26,37),(468,24,23),(438,126,13),
  (462,94,23),(462,114,17),(510,34,11),(462,134,7),(480,116,11),(528,4,17),(528,36,13),
  (522,74,7),(510,118,13),(552,24,17),(552,44,7),(588,16,7),(588,36,17),(582,86,7),
  (582,114,7),(612,84,7),(630,38,17),(564,168,11),(618,86,7),(660,48,7),(672,36,13),
  (696,28,11),(702,6,7),(678,114,13),(648,176,17),(702,94,7),(654,178,11),(732,44,17),
  (750,38,17),(774,102,19),(780,88,17),(768,136,7),(792,96,7),(744,212,11),(840,116,11),
  (798,194,7),(912,44,23),(828,256,47),(936,92,31),(912,164,17),(1008,4,7),(1044,288,11),
  (1062,306,23),(1140,212,17),(1110,262,17),(1338,126,13),(1362,34,7),(1380,288,17),(1440,368,13),
  (1590,238,17),(1668,136,7),(2010,58,47)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep21 : entry 1200 840000 1010 0 1152 1058
    [(0,60,530)] [(28,100,184),(72,100,183)] [(23,150,150),(73,150,150),(77,150,150),(127,150,149)] hintsDeep21 = width 840000 := by decide +kernel

def hintsDeep22 : Triples := [
  (54,10,11),(66,22,25),(90,6,5),(132,8,11),(168,8,11),(198,2,11),(216,28,25),
  (240,56,5),(252,52,11),(306,82,35),(342,82,19),(360,56,5),(432,52,19),(444,32,25),
  (450,6,5),(462,58,31),(492,68,19)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep22 : entry 1200 840000 1058 0 0 1058
    [(0,60,530)] [(0,20,917)] [(23,150,150),(73,150,150),(77,150,150),(127,150,149)] hintsDeep22 = width 840000 := by decide +kernel

def hintsDeep23 : Triples := [
  (30,6,7),(42,10,11),(54,2,17),(66,10,5),(66,22,7),(174,14,11),(204,8,7),
  (246,58,7),(486,98,7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep23 : entry 1200 840000 1106 1056 0 50
    [(84,300,106),(216,300,106)] [(0,20,917)] [(5,30,749),(25,30,748)] hintsDeep23 = width 840000 := by decide +kernel

def hintsDeep24 : Triples := [
  (30,2,11),(48,0,5),(54,14,5),(66,10,7),(72,12,13),(84,4,5),(84,20,7),
  (96,0,13),(150,2,11),(162,34,11),(174,50,17),(330,38,19),(372,32,7),(708,128,37)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma rowDeep24 : entry 1200 840000 1154 804 300 50
    [(102,300,106),(198,300,106)] [(10,20,917)] [(5,30,749),(25,30,748)] hintsDeep24 = width 840000 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma smallDeep {n : ℕ} (s : n∉exc) (a : n%48=2) (p : n<1008000000) :
    Attainable n := by
  have t : n/1200 < 840000 := by omega
  have b : n%1200=2 ∨ n%1200=50 ∨ n%1200=98 ∨ n%1200=146 ∨ n%1200=194 ∨ n%1200=242 ∨ n%1200=290 ∨ n%1200=338 ∨ n%1200=386 ∨ n%1200=434 ∨ n%1200=482 ∨ n%1200=530 ∨ n%1200=578 ∨ n%1200=626 ∨ n%1200=674 ∨ n%1200=722 ∨ n%1200=770 ∨ n%1200=818 ∨ n%1200=866 ∨ n%1200=914 ∨ n%1200=962 ∨ n%1200=1010 ∨ n%1200=1058 ∨ n%1200=1106 ∨ n%1200=1154 := by omega
  rcases b with b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b|b
  · exact verified s t b rowDeep0
  · exact verified s t b rowDeep1
  · exact verified s t b rowDeep2
  · exact verified s t b rowDeep3
  · exact verified s t b rowDeep4
  · exact verified s t b rowDeep5
  · exact verified s t b rowDeep6
  · exact verified s t b rowDeep7
  · exact verified s t b rowDeep8
  · exact verified s t b rowDeep9
  · exact verified s t b rowDeep10
  · exact verified s t b rowDeep11
  · exact verified s t b rowDeep12
  · exact verified s t b rowDeep13
  · exact verified s t b rowDeep14
  · exact verified s t b rowDeep15
  · exact verified s t b rowDeep16
  · exact verified s t b rowDeep17
  · exact verified s t b rowDeep18
  · exact verified s t b rowDeep19
  · exact verified s t b rowDeep20
  · exact verified s t b rowDeep21
  · exact verified s t b rowDeep22
  · exact verified s t b rowDeep23
  · exact verified s t b rowDeep24

end MixedBound.Bits

namespace MixedBound
open OMA.S_oeis_a036559 BarlowInput

theorem second_input : BarlowInput.H2 := by
  intro n _ h4 hs hc h3
  apply (signed_squares_iff h3).mpr
  have b : n%16 ≠ 10 := fun x => hc (.inr (.inr (.inr x)))
  have s := Bits.avoid hs hc
  by_contra no
  obtain ⟨v,t,_,e⟩ := seed h4 b
  have h := (fiber h4 h3 no t e).1
  apply no
  by_cases o : n%2=1
  · rcases lt_or_ge n 21600000 with z|z
    · exact Bits.smallOdd s (by omega) z
    · apply large h4 h3 b
      · unfold D;split <;> omega
      · unfold M;split_ifs <;> omega
  have q : n%24=14 ∨ n%48=2 := by omega
  rcases q with q|q
  · rcases lt_or_ge n 86400000 with z|z
    · exact Bits.smallSide s q z
    · apply large h4 h3 b
      · unfold D;split <;> omega
      · unfold M;split_ifs <;> omega
  · rcases lt_or_ge n 1008000000 with z|z
    · exact Bits.smallDeep s q z
    · apply large h4 h3 b <;> unfold D <;> split <;> omega
end MixedBound

theorem OMA.solution : type_of% @OMA.S_oeis_a036559.main :=
  BarlowInput.main MixedBound.first_input MixedBound.second_input
