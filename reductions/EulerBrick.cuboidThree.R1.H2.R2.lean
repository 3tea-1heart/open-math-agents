import OMAReductions.R_EulerBrick_cuboidThree_R1
import Mathlib.NumberTheory.Padics.Complex

-- Credit: @kumagi
/-!
Quadratic factors of the auxiliary cuboid sextic. The root norm argument
follows Asiryan, arXiv:2611.10012, Lemma 1. Keeping both norms also
forces the gcd of the square of the middle coefficient and the absolute value
of the constant to be a fourth power. A mod 13 test then excludes whole residue classes.
-/
namespace OMA.R_EulerBrick_cuboidThree_R1_H2_R2
open Polynomial IsUltrametricDist

/-- For fixed a,b,c this is a finite divisor test. A nonzero divisor v
of F(0) and a divisor of F(-a²) determine the middle coefficient u. -/
def H1 : Prop := ∀ a b c : ℤ, gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b*c ≠ a^2 → a*c ≠ b^2 →
    ((a:ZMod 13) = 0 ∨ (b:ZMod 13) = 0 ∨ (c:ZMod 13) = 0 ∨
      (a:ZMod 13)^2 = (b:ZMod 13)^2 ∨ (a:ZMod 13)^2 = (c:ZMod 13)^2 ∨
      (b:ZMod 13)^2 = (c:ZMod 13)^2 ∨ (a:ZMod 13)^2 + (b:ZMod 13)^2 = 0 ∨
      (a:ZMod 13)^2 * (b:ZMod 13)^2 = (c:ZMod 13)^4) →
    ∀ u v : ℤ, v ∣ (a*b*c)^4 → (∃ s : ℕ, v.natAbs = s^2) →
    (∃ d : ℕ, Int.gcd (u^2) v = d^4) →
    (a^4-u*a^2+v) ∣ (2*a^2*(a^2-b^2)*(a^2-c^2))^2 →
    let A := a^2
    let B := b^2
    let D := c^2
    let L := fun i j k : ℤ => u*(u+i-j-k)-v+j*k-i*(j+k)
    let M := fun i j k : ℤ => v*(u+i-j-k)-i*j*k
    let w := fun i j k : ℤ => 2*L i j k*M i j k-u*(L i j k)^2
    let z := fun i j k : ℤ => (M i j k)^2-v*(L i j k)^2
    w A B D + w B A D ≠ w D A B ∨ z A B D + z B A D ≠ z D A B

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (x A B C : PadicAlgCl p),
    ((x-A)*(x+B)*(x+C))^2 + ((x-B)*(x+A)*(x+C))^2 - ((x-C)*(x+A)*(x+B))^2 = 0 →
    ‖x‖ = ‖A‖ ∨ ‖x‖ = ‖B‖ ∨ ‖x‖ = ‖C‖

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma add_size {x y : K} (ne : ‖x‖ ≠ ‖y‖) : ‖x+y‖ = max ‖x‖ ‖y‖ := by
  have a := norm_add_le_max (x+y) (-y)
  have b := norm_add_le_max (x+y) (-x)
  rw [add_neg_cancel_right, norm_neg] at a
  rw [add_comm x y, add_neg_cancel_right, norm_neg, add_comm y x] at b
  apply le_antisymm (norm_add_le_max x y)
  rcases lt_or_gt_of_ne ne with h|h
  · rw [max_eq_right h.le]
    exact (le_max_iff.mp b).resolve_right h.not_ge
  · rw [max_eq_left h.le]
    exact (le_max_iff.mp a).resolve_right h.not_ge

lemma ratio {x a : K} (ne : ‖x‖ ≠ ‖a‖) :
    x+a ≠ 0 ∧ ‖((x-a)/(x+a))^2-1‖ < 1 := by
  have prod : ‖x‖ * ‖a‖ < ‖x+a‖^2 := by
    rw [add_size ne, sq]
    rcases lt_or_gt_of_ne ne with h|h
    · rw [max_eq_right h.le]
      exact mul_lt_mul_of_pos_right h ((norm_nonneg x).trans_lt h)
    · rw [max_eq_left h.le]
      exact mul_lt_mul_of_pos_left h ((norm_nonneg a).trans_lt h)
  have hpos : 0 < ‖x+a‖^2 := (by positivity : 0 ≤ ‖x‖ * ‖a‖).trans_lt prod
  have hn : x+a ≠ 0 := by intro e; simp [e] at hpos
  refine ⟨hn,?_⟩
  rw [show ((x-a)/(x+a))^2-1 = -(4:K)*(x*a)/(x+a)^2 by field_simp; ring,
    norm_div, norm_pow, norm_mul, norm_neg, norm_mul, div_lt_one hpos]
  have four : ‖(4:K)‖ ≤ 1 := by simpa using norm_intCast_le_one K 4
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) four) prod
end

theorem H2_holds : H2 := by
  intro p hp x A B C h
  by_contra! e
  obtain ⟨ha,sa⟩ := ratio e.1
  obtain ⟨hb,sb⟩ := ratio e.2.1
  obtain ⟨hc,sc⟩ := ratio e.2.2
  have z := lt_of_le_of_lt (norm_add_le_max _ _) (max_lt sa sb)
  have t := lt_of_le_of_lt (norm_add_le_max _ _) (max_lt z (by rw [norm_neg]; exact sc :
    ‖-(((x-C)/(x+C))^2-1)‖ < 1))
  have eq : ((x-A)/(x+A))^2-1 + (((x-B)/(x+B))^2-1) +
      -(((x-C)/(x+C))^2-1) = -1 := by
    field_simp
    linear_combination h
  rw [eq, norm_neg, norm_one] at t
  exact (lt_irrefl _ t)

/-- Match the prime power divisors at each prime separately, allowing a
different local representative at each prime. -/
lemma local_power {m d : ℕ} (hm : m ≠ 0)
    (match_at : ∀ p : ℕ, p.Prime → ∃ k : ℤ, k ≠ 0 ∧
      ∀ n : ℕ, p^n ∣ m ↔ (p:ℤ)^n ∣ k^d) : ∃ t : ℕ, m = t^d := by
  have div (p : ℕ) (hp : p.Prime) : d ∣ m.factorization p := by
    obtain ⟨k,hk,h⟩ := match_at p hp
    have pos := pow_ne_zero d (Int.natAbs_ne_zero.mpr hk)
    have eq (n : ℕ) : n ≤ m.factorization p ↔ n ≤ (k.natAbs^d).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hm, ← hp.pow_dvd_iff_le_factorization pos, h,
        ← Int.natAbs_pow, ← Int.natCast_dvd, Nat.cast_pow]
    have r := le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)
    rw [r, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  refine ⟨∏ p ∈ m.primeFactors, p^(m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p^(m.factorization p) := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hm]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (div p (Nat.prime_of_mem_primeFactors hp))]

lemma normTest {p : ℕ} [Fact p.Prime] (k : ℤ) (n : ℕ) :
    ‖(k : PadicAlgCl p)‖ ≤ (p:ℝ)^(-(n:ℤ)) ↔ (p:ℤ)^n ∣ k := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_pow_iff_dvd k n

/-- The larger of the two root norms is determined by the trace and
product, including when the roots have equal norm and cancel in the sum. -/
lemma trace_size {K : Type*} [NormedField K] [IsUltrametricDist K] (x y : K) :
    max ‖(x+y)^2‖ ‖x*y‖ = (max ‖x‖ ‖y‖)^2 := by
  rw [norm_pow, norm_mul]
  by_cases eq : ‖x‖ = ‖y‖
  · have h := norm_add_le_max x y
    rw [eq, max_self] at h
    rw [eq, max_self, ← sq]
    exact max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)
  · rw [add_size eq, max_eq_left]
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)

lemma sizes {p : ℕ} [Fact p.Prime] (u v : ℤ)
    (localize : ∀ x : PadicAlgCl p, x^2 + u*x + v = 0 →
      ∃ i : ℤ, i ≠ 0 ∧ ‖x‖ = ‖(i : PadicAlgCl p)‖^2) :
    (∃ k : ℤ, k ≠ 0 ∧ ‖(v:PadicAlgCl p)‖ = ‖((k^2:ℤ) : PadicAlgCl p)‖) ∧
    (∃ k : ℤ, k ≠ 0 ∧ max ‖((u^2:ℤ):PadicAlgCl p)‖ ‖(v:PadicAlgCl p)‖ =
      ‖((k^4:ℤ) : PadicAlgCl p)‖) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((u:PadicAlgCl p)^2-4*v) (show 0 < 2 by decide)
  let x := (w-u)/2
  let y := (-w-u)/2
  have h : x+y = -u := by dsimp [x,y]; ring
  have e : x*y = v := by dsimp [x,y]; linear_combination -hw/4
  obtain ⟨i,hi,si⟩ := localize x (by linear_combination x*h - e)
  obtain ⟨j,hj,sj⟩ := localize y (by linear_combination y*h - e)
  constructor
  · refine ⟨i*j,mul_ne_zero hi hj,?_⟩
    rw [← e, norm_mul, si, sj, Int.cast_pow, Int.cast_mul, norm_pow, norm_mul, mul_pow]
  · rw [Int.cast_pow, ← neg_sq (u:PadicAlgCl p), ← h, ← e, trace_size]
    rcases le_total ‖x‖ ‖y‖ with l|l
    · refine ⟨j,hj,?_⟩
      rw [max_eq_right l,sj,Int.cast_pow,norm_pow,← pow_mul]
    · refine ⟨i,hi,?_⟩
      rw [max_eq_left l,si,Int.cast_pow,norm_pow,← pow_mul]

/-- For X²+uX+v, the content of u² and v is a fourth power.
The two roots are counted even if they coincide. -/
theorem joint (h : H2) {a b c u v : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hv : v ≠ 0) (dvd : X^2 + C u*X + C v ∣
    (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2)) :
    (∃ s : ℕ, v.natAbs = s^2) ∧ ∃ d : ℕ, Int.gcd (u^2) v = d^4 := by
  have locate (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p)
      (hx : x^2 + u*x + v = 0) : ∃ i : ℤ, i ≠ 0 ∧ ‖x‖ = ‖(i:PadicAlgCl p)‖^2 := by
    have eq := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom (PadicAlgCl p)) x dvd
      (by simpa only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom] using hx)
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_pow,
      Int.coe_castRingHom] at eq
    rcases h p x (a^2) (b^2) (c^2) eq with e|e|e
    · exact ⟨a,ha,e.trans (norm_pow ..)⟩
    · exact ⟨b,hb,e.trans (norm_pow ..)⟩
    · exact ⟨c,hc,e.trans (norm_pow ..)⟩
  constructor
  · apply local_power (Int.natAbs_ne_zero.mpr hv)
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,hk,e⟩ := (sizes u v (locate p)).1
    refine ⟨k,hk,fun n => ?_⟩
    rw [← Int.natCast_dvd, Nat.cast_pow, ← normTest, ← normTest, e]
  · apply local_power (fun hz => hv (Int.gcd_eq_zero_iff.mp hz).2)
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,hk,e⟩ := (sizes u v (locate p)).2
    refine ⟨k,hk,fun n => ?_⟩
    rw [Int.dvd_gcd_iff, Nat.cast_pow, ← normTest, ← normTest, ← normTest, ← max_le_iff, e]

/-- Reduce a single square in two stages to avoid expanding the sextic. -/
lemma one_term (u v A B D : ℤ) :
    let L := u*(u+A-B-D)-v+B*D-A*(B+D)
    let M := v*(u+A-B-D)-A*B*D
    X^2+C u*X+C v ∣ ((X-C A)*(X+C B)*(X+C D))^2 -
      (C (2*L*M-u*L^2)*X+C (M^2-v*L^2)) := by
  intro L M
  let g := (X-C A)*(X+C B)*(X+C D)
  let r := C L*X+C M
  let q := X^2+C u*X+C v
  have e : g-r = q*(X+C (B+D-A-u)) := by
    dsimp [g,r,q,L,M]
    simp only [map_add,map_sub,map_mul]
    ring
  have red : r^2-(C (2*L*M-u*L^2)*X+C (M^2-v*L^2)) = q*C L^2 := by
    dsimp [r,q]
    simp only [map_sub,map_mul,map_pow,map_ofNat]
    ring
  change q ∣ g^2-_
  rw [← sub_add_sub_cancel (g^2) (r^2), red, sq_sub_sq, e]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)

lemma linear_test (u v w z : ℤ) :
    X^2+C u*X+C v ∣ C w*X+C z ↔ w = 0 ∧ z = 0 := by
  constructor
  · intro h
    have deg : (X^2+C u*X+C v).natDegree = 2 := by compute_degree!
    have small : (C w*X+C z).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simpa using natDegree_C_mul_le w X) (by simp)
    have zero := eq_zero_of_dvd_of_natDegree_lt h (by omega)
    constructor
    · simpa only [coeff_add, coeff_C_mul_X, coeff_C, if_pos, if_neg, if_false, one_ne_zero, add_zero, coeff_zero] using congrArg (fun f : ℤ[X] => f.coeff 1) zero
    · simpa [coeff_C_mul_X,coeff_C] using congrArg (fun f : ℤ[X] => f.coeff 0) zero
  · rintro ⟨rfl,rfl⟩; simp

/-- The two integer tests detect divisibility exactly, including repeated roots. -/
lemma test_iff (a b c u v : ℤ) :
    (¬ X^2+C u*X+C v ∣
    (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2)) ↔
    let A := a^2
    let B := b^2
    let D := c^2
    let L := fun i j k : ℤ => u*(u+i-j-k)-v+j*k-i*(j+k)
    let M := fun i j k : ℤ => v*(u+i-j-k)-i*j*k
    let w := fun i j k : ℤ => 2*L i j k*M i j k-u*(L i j k)^2
    let z := fun i j k : ℤ => (M i j k)^2-v*(L i j k)^2
    w A B D + w B A D ≠ w D A B ∨ z A B D + z B A D ≠ z D A B := by
  let A := a^2
  let B := b^2
  let D := c^2
  let L := fun i j k : ℤ => u*(u+i-j-k)-v+j*k-i*(j+k)
  let M := fun i j k : ℤ => v*(u+i-j-k)-i*j*k
  let w := fun i j k : ℤ => 2*L i j k*M i j k-u*(L i j k)^2
  let z := fun i j k : ℤ => (M i j k)^2-v*(L i j k)^2
  let W := w A B D + w B A D - w D A B
  let Z := z A B D + z B A D - z D A B
  have red : X^2+C u*X+C v ∣
    (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2) - (C W*X+C Z) := by
    have r := dvd_sub (dvd_add (one_term u v A B D) (one_term u v B A D)) (one_term u v D A B)
    let t := fun i j k : ℤ => ((X-C i)*(X+C j)*(X+C k))^2
    change _ ∣ (t A B D-(C (w A B D)*X+C (z A B D)))+
      (t B A D-(C (w B A D)*X+C (z B A D)))-
      (t D A B-(C (w D A B)*X+C (z D A B))) at r
    change _ ∣ t A B D+t B A D-t D A B-(C W*X+C Z)
    dsimp only [W,Z]
    rw [map_sub C _ (w D A B),map_sub C _ (z D A B),map_add C (w A B D),map_add C (z A B D)]
    convert r using 1
    ring
  rw [dvd_iff_dvd_of_dvd_sub red, linear_test]
  change ¬ (W = 0 ∧ Z = 0) ↔ w A B D + w B A D ≠ w D A B ∨ z A B D + z B A D ≠ z D A B
  simp only [W,Z,sub_eq_zero]
  tauto


/- A signed square is required here. In the class (A,B,D)=(3,12,1)
the unfiltered congruences do have a solution (u,v)=(3,7). -/
set_option maxHeartbeats 4000000 in
lemma sieve13 :
    ∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 → a^2 ≠ b^2 → a^2 ≠ 1 → b^2 ≠ 1 →
    a^2+b^2 ≠ 0 → a^2*b^2 ≠ 1 →
    ∀ v : ZMod 13, (∃ t : ZMod 13, v = t^2 ∨ v = -t^2) →
    ∀ u : ZMod 13,
    let A := a^2
    let B := b^2
    let D := (1 : ZMod 13)
    let L := fun i j k : ZMod 13 => u*(u+i-j-k)-v+j*k-i*(j+k)
    let M := fun i j k : ZMod 13 => v*(u+i-j-k)-i*j*k
    let w := fun i j k : ZMod 13 => 2*L i j k*M i j k-u*(L i j k)^2
    let z := fun i j k : ZMod 13 => (M i j k)^2-v*(L i j k)^2
    w A B D + w B A D ≠ w D A B ∨ z A B D + z B A D ≠ z D A B := by
  decide +kernel
set_option maxHeartbeats 1600000 in
lemma normalized (a b c u v : ZMod 13)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : a^2 ≠ b^2)
    (ac : a^2 ≠ c^2) (bc : b^2 ≠ c^2)
    (plus : a^2+b^2 ≠ 0) (prod : a^2*b^2 ≠ c^4)
    (square : ∃ t : ZMod 13, v = t^2 ∨ v = -t^2) :
    let A := a^2
    let B := b^2
    let D := c^2
    let L := fun i j k : ZMod 13 => u*(u+i-j-k)-v+j*k-i*(j+k)
    let M := fun i j k : ZMod 13 => v*(u+i-j-k)-i*j*k
    let w := fun i j k : ZMod 13 => 2*L i j k*M i j k-u*(L i j k)^2
    let z := fun i j k : ZMod 13 => (M i j k)^2-v*(L i j k)^2
    w A B D + w B A D ≠ w D A B ∨ z A B D + z B A D ≠ z D A B := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have sc : ∃ t : ZMod 13, v/c^4 = t^2 ∨ v/c^4 = -t^2 := by
    obtain ⟨t,rfl|rfl⟩ := square
    · exact ⟨t/c^2, Or.inl (by rw [div_pow, ← pow_mul])⟩
    · exact ⟨t/c^2, Or.inr (by rw [neg_div, div_pow, ← pow_mul])⟩
  have g := sieve13 (a/c) (b/c) (div_ne_zero ha hc) (div_ne_zero hb hc)
    (by rw [div_pow,div_pow]; intro e; field_simp at e; exact ab e)
    (by rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero 2 hc)]; exact ac)
    (by rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero 2 hc)]; exact bc)
    (by rw [div_pow,div_pow,← add_div]; exact div_ne_zero plus (pow_ne_zero 2 hc))
    (by rw [div_pow,div_pow,div_mul_div_comm,← pow_add, ne_eq,
      div_eq_one_iff_eq (pow_ne_zero _ hc)]; exact prod)
    (v/c^4) sc (u/c^2)
  dsimp only
  by_contra! eq
  rcases g with left|right
  · apply left
    dsimp only
    field_simp
    linear_combination eq.1
  · apply right
    dsimp only
    field_simp
    linear_combination eq.2

/-- If the three squares are distinct units modulo 13, either the
first two sum to zero or their product is the square of the third. -/
theorem obstruction13 {a b c u v : ℤ} (square : ∃ s : ℕ, v.natAbs = s^2)
    (dv : X^2+C u*X+C v ∣
    (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2)) :
    ((a:ZMod 13) = 0 ∨ (b:ZMod 13) = 0 ∨ (c:ZMod 13) = 0 ∨
      (a:ZMod 13)^2 = (b:ZMod 13)^2 ∨ (a:ZMod 13)^2 = (c:ZMod 13)^2 ∨
      (b:ZMod 13)^2 = (c:ZMod 13)^2 ∨ (a:ZMod 13)^2 + (b:ZMod 13)^2 = 0 ∨
      (a:ZMod 13)^2 * (b:ZMod 13)^2 = (c:ZMod 13)^4) := by
  have sign : ∃ t : ZMod 13, (v:ZMod 13) = t^2 ∨ (v:ZMod 13) = -t^2 := by
    obtain ⟨s,hs⟩ := square
    refine ⟨s,?_⟩
    have r := congrArg (fun n : ℕ => (n:ℤ)) hs
    by_cases e : 0 ≤ v
    · rw [Int.natAbs_of_nonneg e, Nat.cast_pow] at r
      left; rw [r]; push_cast; rfl
    · rw [← Int.natAbs_neg v, Int.natAbs_of_nonneg (by omega : 0 ≤ -v), Nat.cast_pow] at r
      right; rw [show v = -((s:ℤ)^2) by omega]; push_cast; rfl
  have bad := mt (test_iff a b c u v).mpr (not_not.mpr dv)
  dsimp only at bad
  push Not at bad
  by_contra! e
  obtain ⟨ha,hb,hc,hab,hac,hbc,s,t⟩ := e
  rcases normalized a b c u v ha hb hc hab hac hbc s t sign with h|h
  · apply h
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 13)) bad.1
  · apply h
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 13)) bad.2

lemma coefficients {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {q : ℤ[X]} (hq : q.Monic) (deg : q.natDegree = 2)
    (dv : q ∣ (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2)) :
    ∃ u v : ℤ, v ∣ (a*b*c)^4 ∧ v ≠ 0 ∧ X^2+C u*X+C v ∣
    (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2) := by
  let u := q.coeff 1
  let v := q.coeff 0
  have form : q = X^2+C u*X+C v := by
    calc
      q = X^2 + ∑ i ∈ Finset.range 2, C (q.coeff i) * X^i := deg ▸ hq.as_sum
      _ = _ := by rw [Finset.sum_range_succ,Finset.sum_range_one]; dsimp [u,v]; ring
  rw [form] at dv
  have zero := eval_dvd (x := 0) dv
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at zero
  have zv : v ∣ (a*b*c)^4 := by
    convert zero using 1 <;> first | rfl | ring
  have hv : v ≠ 0 := by
    intro ne
    rw [ne,zero_dvd_iff] at zv
    exact (show (a*b*c)^4 ≠ 0 by positivity) zv
  exact ⟨u,v,zv,hv,dv⟩

/-- A necessary mod 13 condition on the parameters alone. -/
theorem necessary13 {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {q : ℤ[X]} (hq : q.Monic) (deg : q.natDegree = 2)
    (dv : q ∣ (((X - C (a^2)) * (X + C (b^2)) * (X + C (c^2)))^2
     + ((X - C (b^2)) * (X + C (a^2)) * (X + C (c^2)))^2
     - ((X - C (c^2)) * (X + C (a^2)) * (X + C (b^2)))^2)) :
    ((a:ZMod 13) = 0 ∨ (b:ZMod 13) = 0 ∨ (c:ZMod 13) = 0 ∨
      (a:ZMod 13)^2 = (b:ZMod 13)^2 ∨ (a:ZMod 13)^2 = (c:ZMod 13)^2 ∨
      (b:ZMod 13)^2 = (c:ZMod 13)^2 ∨ (a:ZMod 13)^2 + (b:ZMod 13)^2 = 0 ∨
      (a:ZMod 13)^2 * (b:ZMod 13)^2 = (c:ZMod 13)^4) := by
  obtain ⟨u,v,_,hv,fac⟩ := coefficients ha hb hc hq deg dv
  exact obstruction13 (joint H2_holds ha.ne' hb.ne' hc.ne' hv fac).1 fac

theorem main : H1 → H2 → OMA.R_EulerBrick_cuboidThree_R1.H2 := by
  intro test h a b c hg ha hb hc hab hbc hca h₁ h₂ q hq deg fac
  obtain ⟨u,v,zv,hv,dv⟩ := coefficients ha hb hc hq deg fac
  have pole := eval_dvd (x := -(a^2)) dv
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at pole
  have pv : (a^4-u*a^2+v) ∣ (2*a^2*(a^2-b^2)*(a^2-c^2))^2 := by
    convert pole using 1 <;> first | rfl | ring
  obtain ⟨square,fourth⟩ := joint h ha.ne' hb.ne' hc.ne' hv dv
  exact (test_iff a b c u v).mpr
    (test a b c hg ha hb hc hab hbc hca h₁ h₂ (obstruction13 square dv) u v zv square fourth pv) dv

theorem converse (h : OMA.R_EulerBrick_cuboidThree_R1.H2) : H1 := by
  intro a b c hg ha hb hc hab hbc hca h₁ h₂ _ u v _ _ _ _
  exact (test_iff a b c u v).mp
    (h a b c hg ha hb hc hab hbc hca h₁ h₂ _ (by monicity!) (by compute_degree!))

end OMA.R_EulerBrick_cuboidThree_R1_H2_R2
