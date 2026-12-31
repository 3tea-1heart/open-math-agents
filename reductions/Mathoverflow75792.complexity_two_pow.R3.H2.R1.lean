import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2
-- Credit: @MonMothma1ABY

/-
Take s = B factorial, with B large compared to the tolerance parameter.
If both 16s+1 and 17s+1 have short formulas, use a minimum-cost formula
at each exponent, preferring addition in a tie.

A proper product exposes a large additive divisor by multiplicative descent.
For an addition the dominant summand can be made a product. In that product
either a second nearly efficient sum occurs, or it has the form
2^r * 3^t * w with w^256 bounded by 2^(127e), where e pays for w.
The former two configurations are the only hypotheses. Both allow square-root
slack in the cost, and both concern only odd exponents above 130.

In the remaining case write 2^n = x + 2^r * 3^t * w + 1. The cost bounds give
x < 2^s and 3^t > 2^(2s). The two offsets contradict each other modulo
the smaller of the two powers of three.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1

open Mathoverflow75792

/-- The optimal cost is strictly lower than every additive split. The product has a
large factor built by adding a small offset to a genuine product. -/
def H1 : Prop :=
  ∀ n x u v z : ℕ, 130 < n → n % 2 = 1 → 0 < x → 2 ≤ u → u ≤ v →
    730 ≤ x+u*v → 730 ≤ z → (x+u*v)*z+1 = 2^n →
    x^17 < u*v → 2^(complexity x + complexity u + complexity v + 2) < (x+u*v)^2 →
    let b := complexity x + complexity u + complexity v + complexity z
    (∀ i j : ℕ, 0 < i → 0 < j → i+j = (x+u*v)*z → b < complexity i + complexity j) →
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i*j = (x+u*v)*z → b ≤ complexity i + complexity j) →
    2*n ≤ b + Nat.sqrt n

/-- An optimal addition with a large, nearly efficient inner sum and a
nontrivial multiplier. Ties between addition and multiplication go here. -/
def H2 : Prop :=
  ∀ n x r u v w : ℕ, 130 < n → n % 2 = 1 → 0 < x → 0 < r → 2 ≤ u → u ≤ v → 2 ≤ w →
    730 ≤ r+u*v → x+(r+u*v)*w+1 = 2^n →
    x^17 < (r+u*v)*w → r ≤ u*v →
    2^(127*(complexity r + complexity u + complexity v)) < (r+u*v)^256 →
    let b := complexity x + complexity r + complexity u + complexity v + complexity w
    (∀ i j : ℕ, 0 < i → 0 < j → i+j = x+(r+u*v)*w → b ≤ complexity i + complexity j) →
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i*j = x+(r+u*v)*w → b ≤ complexity i + complexity j) →
    2*n ≤ b + Nat.sqrt n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/Mathoverflow75792.complexity_two_pow.R1.H2.R3.lean#L27-L45 (via LTS Wiki)
theorem cube_bound {m k : ℕ} (h : Reachable m k) : m^3 ≤ 3^k := by
  have one (y B : ℕ) (h : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2, Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

-- An addition loses at least one unit of the cubic budget after subtracting 1.
theorem sum_cube {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c) :
    3 * (x+y-1)^3 ≤ 3^(a+c) := by
  obtain ⟨_,_,hx1,ha⟩ := hx.dec
  obtain ⟨_,_,hy1,hc⟩ := hy.dec
  by_cases h1 : x = 1
  · rw [h1, Nat.add_sub_cancel_left, pow_add]
    exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a by omega)) (cube_bound hy)
  by_cases h2 : y = 1
  · rw [h2, Nat.add_sub_cancel, add_comm a, pow_add]
    exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ c by omega)) (cube_bound hx)
  by_cases h4 : x+y = 4
  · rw [h4]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ a+c by
      have hx' := cube_bound hx
      have hy' := cube_bound hy
      have hx2 : x=2 := by omega
      have hy2 : y=2 := by omega
      rw [hx2] at hx'
      rw [hy2] at hy'
      have ha' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
        (lt_of_lt_of_le (by decide : 3 ^ 1 < 2 ^ 3) hx')
      have hc' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
        (lt_of_lt_of_le (by decide : 3 ^ 1 < 2 ^ 3) hy')
      omega)
  have hmul : 3*(x+y-1) ≤ 2*(x*y) := by
    have h : (x-2)*(y-2) ≥ 0 := Nat.zero_le _
    have hxx : 2 ≤ x := by omega
    have hyy : 2 ≤ y := by omega
    have hsum : 1 ≤ x+y := by omega
    have hh : 5 ≤ x+y := by omega
    zify [hxx,hyy,hsum] at h ⊢
    nlinarith
  have hpow := Nat.pow_le_pow_left hmul 3
  rw [mul_pow, mul_pow, mul_pow] at hpow
  have hcub := Nat.mul_le_mul (cube_bound hx) (cube_bound hy)
  rw [← pow_add] at hcub
  omega

-- Multiplication preserves the top three normalized cubic values and the gap below them.
lemma spectrum_mul {A B C D : ℕ}
    (h : A=B ∨ 9*A=8*B ∨ 81*A=64*B ∨ 729*A ≤ 512*B)
    (g : C=D ∨ 9*C=8*D ∨ 81*C=64*D ∨ 729*C ≤ 512*D) :
    A*C=B*D ∨ 9*(A*C)=8*(B*D) ∨ 81*(A*C)=64*(B*D) ∨ 729*(A*C) ≤ 512*(B*D) := by
  have hab : A ≤ B := by omega
  have hcd : C ≤ D := by omega
  rcases h with h | h | h | h
  · subst A
    rcases g with g | g | g | g
    · exact .inl (by rw [g])
    · exact .inr (.inl (by linear_combination B*g))
    · exact .inr (.inr (.inl (by linear_combination B*g)))
    · exact .inr (.inr (.inr (by linear_combination B*g)))
  · rcases g with g | g | g | g
    · subst C
      exact .inr (.inl (by linear_combination D*h))
    · exact .inr (.inr (.inl (by linear_combination 9*C*h+8*B*g)))
    · exact .inr (.inr (.inr (by linear_combination 81*C*h+8*B*g)))
    · exact .inr (.inr (.inr (by linear_combination 729*C*hab+B*g)))
  · rcases g with g | g | g | g
    · subst C
      exact .inr (.inr (.inl (by linear_combination D*h)))
    · exact .inr (.inr (.inr (by linear_combination 9*C*h+64*B*g)))
    · have hl : 9*C ≤ 8*D := by omega
      exact .inr (.inr (.inr (by linear_combination 9*C*h+64*B*hl)))
    · exact .inr (.inr (.inr (by linear_combination 729*C*hab+B*g)))
  · exact .inr (.inr (.inr (by linear_combination C*h+512*B*hcd)))

theorem spectrum {n b : ℕ} (h : Reachable n b) :
    n^3=3^b ∨ 9*n^3=8*3^b ∨ 81*n^3=64*3^b ∨ 729*n^3 ≤ 512*3^b := by
  induction h with
  | one => right; right; right; decide
  | @mul x y a c hx hy ihx ihy =>
    rw [mul_pow, pow_add]
    exact spectrum_mul ihx ihy
  | @add x y a c hx hy _ _ =>
    have hs := sum_cube hx hy
    have he := cube_bound (hx.add hy)
    obtain ⟨_,_,hx1,ha⟩ := hx.dec
    obtain ⟨_,_,hy1,hc⟩ := hy.dec
    by_cases h5 : 5 ≤ x+y
    · right; right; right
      have h := Nat.pow_le_pow_left (show 4*(x+y) ≤ 5*(x+y-1) by omega) 3
      rw [mul_pow, mul_pow] at h
      omega
    have hcost : x+y ≤ a+c := by
      by_contra! h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 3)
        (show a+c ≤ x+y-1 by omega)
      interval_cases x+y <;> norm_num at he h' <;> omega
    rcases eq_or_lt_of_le hcost with h | h
    · have h2 : 2 ≤ x+y := by omega
      rw [← h]
      interval_cases x+y <;> decide
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 3)
        (show x+y+1 ≤ a+c by omega)
      have h2 : 2 ≤ x+y := by omega
      right; right; right
      interval_cases x+y <;> norm_num at h' ⊢ <;> omega

-- Below 730 the only close calls are budgets 17, 18 and 19. For those three budgets the perfect
-- cubes on either side of a putative equality rule it out.
set_option maxRecDepth 4000 in
lemma window_certificate {d B : ℕ} (hlo : 5 ≤ d) (hhi : d < 730)
    (hb : B < 20) (hs : 2^(127*B) < d^256) (hc : 3*(d-1)^3 ≤ 3^B) :
    3^B < (2*(d-2))^3 ∧
    ¬ (3*(d-1)^3=3^B ∨ 9*(3*(d-1)^3)=8*3^B ∨ 81*(3*(d-1)^3)=64*3^B ∨
        729*(3*(d-1)^3) ≤ 512*3^B) := by
  let cap : ℕ → ℕ := fun b =>
    [0,1,1,2,4,5,7,10,13,19,28,39,57,82,117,169,244,345,487,687][b]?.getD 0
  have h5 : 4 < B := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    exact lt_of_lt_of_le (by decide : (3:ℕ)^4 < 3*4^3)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 4 ≤ d-1 by omega) 3)).trans hc)
  have ht : ∀ j : Fin 20, 4 < j.val →
      (cap j.val)^256 ≤ 2^(127*j.val) ∧
      (j.val ≤ 16 → 3^j.val < 3*(cap j.val)^3) ∧
      (17 ≤ j.val → 3^j.val < (2*(cap j.val-1))^3) := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ht ⟨B,hb⟩ h5
  have hd : cap B < d := (Nat.pow_lt_pow_iff_left (by decide : 256 ≠ 0)).mp (h1.trans_lt hs)
  have h17 : 17 ≤ B := by
    by_contra! h
    exact (not_le.mpr (h2 (by change B ≤ 16; omega)))
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show cap B ≤ d-1 by omega) 3)).trans hc)
  refine ⟨(h3 h17).trans_le (Nat.pow_le_pow_left (by change 2*(cap B-1) ≤ 2*(d-2); omega) _), ?_⟩
  have hz : cap B ≤ d-1 := by omega
  have hxl := Nat.pow_le_pow_left hz 3
  have hxu := Nat.pow_le_pow_left (show d-1 ≤ 728 by omega) 3
  have gap (j : ℕ) : (d-1)^3 ≤ j^3 ∨ (j+1)^3 ≤ (d-1)^3 := by
    rcases le_or_gt (d-1) j with e | e
    · exact .inl (Nat.pow_le_pow_left e _)
    · exact .inr (Nat.pow_le_pow_left e _)
  interval_cases B
  · have := gap 350
    change 345^3 ≤ _ at hxl
    omega
  · have := gap 505
    change 487^3 ≤ _ at hxl
    omega
  · have := gap 700
    change 687^3 ≤ _ at hxl
    omega

-- An additive node above 4 at this rate has value at least 730. The cutoff is attained by 1 +
-- 3^6.
theorem near_floor {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hxy : x ≤ y) (h5 : 5 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    730 ≤ x+y := by
  by_contra! hd
  have h20 : a+c < 20 := by
    have h := hs.trans_le (Nat.pow_le_pow_left (show x+y ≤ 729 by omega) 256)
    have he : 729^256 ≤ (2:ℕ)^(127*20) := by decide +kernel
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_le he)
    omega
  obtain ⟨hgt,hspec⟩ := window_certificate h5 hd h20 hs (sum_cube hx hy)
  have hx1 : x = 1 := by
    obtain ⟨_,_,h1,_⟩ := hx.dec
    by_contra hn
    have hx2 : 2 ≤ x := by omega
    have hy2 : 2 ≤ y := by omega
    have hprod : 2*(x+y-2) ≤ x*y := by
      have hp : 0 ≤ (x-2)*(y-2) := Nat.zero_le _
      zify [hx2,hy2,show 2 ≤ x+y by omega] at hp ⊢
      nlinarith
    have h := Nat.mul_le_mul (cube_bound hx) (cube_bound hy)
    rw [← mul_pow, ← pow_add] at h
    exact (not_le.mpr hgt) ((Nat.pow_le_pow_left hprod 3).trans h)
  apply hspec
  rw [hx1, Nat.add_sub_cancel_left, pow_add]
  obtain ⟨_,_,_,ha⟩ := hx.dec
  by_cases h : a = 1
  · rw [h, pow_one]
    have := spectrum hy
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ a by omega)
    have hh := Nat.mul_le_mul_right (3^c) hp
    have := cube_bound hy
    right; right; right
    omega

-- The offset in a nearly efficient addition costs much less than the larger child.
lemma near_ratio {x y a c : ℕ} (hy : Reachable y c) (hxy : x ≤ y)
    (hs : 2^(127*(a+c)) < (x+y)^256) : 381*a < 768 + 25*c := by
  have h3 : (3^c)^256 ≤ (2:ℕ)^(406*c) := by
    rw [← pow_mul, Nat.mul_comm c, pow_mul, pow_mul 2]
    apply Nat.pow_le_pow_left
    decide +kernel
  have h : 2^(127*(a+c)*3) < (2:ℕ)^(3*256+406*c) := by
    calc
      2^(127*(a+c)*3) = (2^(127*(a+c)))^3 := pow_mul _ _ _
      _ < ((x+y)^256)^3 := Nat.pow_lt_pow_left hs (by decide)
      _ ≤ ((2*y)^256)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
      _ = (2^(3*256)) * ((y^3)^256) := by
        rw [← pow_mul, show 256*3 = 3*256 by decide, pow_mul, mul_pow, mul_pow, ← pow_mul 2]
      _ ≤ 2^(3*256)*2^(406*c) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (cube_bound hy) _).trans h3)
      _ = _ := (pow_add _ _ _).symm
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

lemma large_cost {n b : ℕ} (h : Reachable n b) (hn : 730 ≤ n) : 19 ≤ b := by
  have hi : 3^18 < (3:ℕ)^b :=
    lt_of_lt_of_le (by decide : (3:ℕ)^18 < 730^3)
      ((Nat.pow_le_pow_left hn _).trans (cube_bound h))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hi

lemma larger_child {x u v a i j : ℕ} (hu : Reachable u i) (hv : Reachable v j)
    (hx : Reachable x a) (hxy : x ≤ u + v) (hij : i ≤ j) (he : 730 ≤ x+(u+v))
    (hs : 2^(127*(a+(i+j))) < (x+(u+v)) ^ 256) : x + u ≤ v := by
  have hc := large_cost (hx.add (hu.add hv)) he
  have h := near_ratio (hu.add hv) hxy hs
  by_contra! hlt
  have h' := near_ratio (hx.add hu) hlt.le
    (by rwa [show j+(a+i) = a+(i+j) by omega, show v+(x+u)=x+(u+v) by omega])
  omega

-- Transfer the less expensive child of a nested addition to the offset until the larger side is a
-- genuine product. All costs are preserved.
theorem end_product {x y a c : ℕ} (hy : Reachable y c) (hx : Reachable x a)
    (hxy : x ≤ y) (he : 730 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    ∃ r u v i j l : ℕ, 2 ≤ u ∧ u ≤ v ∧ r ≤ u*v ∧ r+u*v = x+y ∧ i+(j+l) = a+c ∧
      Reachable r i ∧ Reachable u j ∧ Reachable v l := by
  induction hy generalizing x a with
  | one =>
    omega
  | @add u v i j hu hv ihu ihv =>
    rcases le_total i j with hij | hji
    · have h := larger_child hu hv hx hxy hij he hs
      obtain ⟨r,s,t,b,c,d,h1,h2,h3,h4,h5,h6⟩ := ihv (hx.add hu) h (by omega)
        (by rwa [Nat.add_assoc a, Nat.add_assoc x])
      exact ⟨r,s,t,b,c,d,h1,h2,h3,by omega,by omega,h6⟩
    · rw [Nat.add_comm u v] at hxy he hs ⊢
      rw [Nat.add_comm i j] at hs ⊢
      have h := larger_child hv hu hx hxy hji he hs
      obtain ⟨r,s,t,b,c,d,h1,h2,h3,h4,h5,h6⟩ := ihu (hx.add hv) h (by omega)
        (by rwa [Nat.add_assoc a, Nat.add_assoc x])
      exact ⟨r,s,t,b,c,d,h1,h2,h3,by omega,by omega,h6⟩
  | @mul u v i j hu hv ihu ihv =>
    by_cases h1 : u = 1
    · subst u
      rw [one_mul] at hxy he hs ⊢
      have hx' : Reachable x (a+i) := by simpa using hx.mul hu
      obtain ⟨r,s,t,b,c,d,he,hf,hg,hh,hi,hj⟩ := ihv hx' hxy he (by rwa [Nat.add_assoc a])
      exact ⟨r,s,t,b,c,d,he,hf,hg,hh,by omega,hj⟩
    by_cases h2 : v = 1
    · subst v
      rw [mul_one] at hxy he hs ⊢
      have hx' : Reachable x (a+j) := by simpa using hx.mul hv
      obtain ⟨r,s,t,b,c,d,he,hf,hg,hh,hi,hj⟩ := ihu hx' hxy he
        (by rwa [show a+j+i = a+(i+j) by omega])
      exact ⟨r,s,t,b,c,d,he,hf,hg,hh,by omega,hj⟩
    obtain ⟨_,_,hu',_⟩ := hu.dec
    obtain ⟨_,_,hv',_⟩ := hv.dec
    rcases le_total u v with h | h
    · exact ⟨x,u,v,a,i,j,by omega,h,hxy,rfl,rfl,hx,hu,hv⟩
    · exact ⟨x,v,u,a,j,i,by omega,h,by rwa [mul_comm],by rw [mul_comm],by omega,hx,hv,hu⟩

lemma pack {x y a b : ℕ} (hx : Reachable x a ∨ x = 1 ∧ a = 0)
    (hy : Reachable y b ∨ y = 1 ∧ b = 0) :
    Reachable (x*y) (a+b) ∨ x*y = 1 ∧ a+b = 0 := by
  rcases hx with hx | ⟨rfl,rfl⟩
  · rcases hy with hy | ⟨rfl,rfl⟩
    · exact .inl (hx.mul hy)
    · exact .inl (by simpa)
  · simpa

-- Extract powers of two and three or expose a nearly efficient sum. Carry the exterior multiplier
-- z through the tree to keep the cofactor nontrivial.
theorem smooth_or_sum {n b z g : ℕ} (h : Reachable n b) (hz : Reachable z g) :
    (∃ r t w e : ℕ, 2^r*3^t*w = n ∧ 2*r+3*t+e ≤ b ∧
      (Reachable w e ∨ w=1 ∧ e=0) ∧ w^256 ≤ 2^(127*e)) ∨
    (∃ s v w j l e : ℕ, s ≤ v ∧ 730 ≤ s+v ∧ z ≤ w ∧ (s+v)*w = n*z ∧ j+l+e ≤ b+g ∧
      Reachable s j ∧ Reachable v l ∧ Reachable w e ∧
      2^(127*(j+l)) < (s+v)^256) := by
  induction h generalizing z g with
  | one => exact .inl ⟨0,0,1,0,rfl,by decide,.inr ⟨rfl,rfl⟩,by decide⟩
  | @add s v j l hs hv _ _ =>
    by_cases hh : (s+v)^256 ≤ 2^(127*(j+l))
    · exact .inl ⟨0,0,s+v,j+l,by simp,by simp,.inl (hs.add hv),hh⟩
    have h' := lt_of_not_ge hh
    obtain ⟨_,_,hs1,hj⟩ := hs.dec
    obtain ⟨_,_,hv1,hl⟩ := hv.dec
    by_cases h5 : 5 ≤ s+v
    · right
      rcases le_total s v with h | h
      · exact ⟨s,v,z,j,l,g,h,near_floor hs hv h h5 h',le_rfl,rfl,le_rfl,hs,hv,hz,h'⟩
      · rw [Nat.add_comm s v] at h5 h' ⊢
        rw [Nat.add_comm j l] at h' ⊢
        exact ⟨v,s,z,l,j,g,h,near_floor hv hs h h5 h',le_rfl,rfl,le_rfl,hv,hs,hz,h'⟩
    left
    have he := cube_bound (hs.add hv)
    have hb : s+v ≤ j+l := by
      by_contra! h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 3) (show j+l ≤ s+v-1 by omega)
      interval_cases s+v <;> norm_num at he h' <;> omega
    rcases (show s+v=2 ∨ s+v=3 ∨ s+v=4 by omega) with h | h | h
    · exact ⟨1,0,1,0,by simp [h],by omega,.inr ⟨rfl,rfl⟩,by decide⟩
    · exact ⟨0,1,1,0,by simp [h],by omega,.inr ⟨rfl,rfl⟩,by decide⟩
    · exact ⟨2,0,1,0,by norm_num [h],by omega,.inr ⟨rfl,rfl⟩,by decide⟩
  | @mul x y a b hx hy ihx ihy =>
    rcases ihx (hy.mul hz) with ⟨r,t,w,e,hval,hb,hw,hpow⟩ | ⟨s,v,w,j,l,e,hsv,h3,hlow,hn,hb,hs,hv,hw,hpow⟩
    · rcases ihy (hx.mul hz) with ⟨r',t',w',e',hval',hb',hw',hpow'⟩ | ⟨s,v,w',j,l,e',hsv,h3,hlow,hn,hb',hs,hv,hw',hpow'⟩
      · left
        refine ⟨r+r',t+t',w*w',e+e',?_,by omega,pack hw hw',?_⟩
        · rw [pow_add, pow_add, ← hval, ← hval']
          ring
        · rw [mul_pow, Nat.mul_add, pow_add]
          exact Nat.mul_le_mul hpow hpow'
      · obtain ⟨_,_,hx1,_⟩ := hx.dec
        have hzx : z ≤ x*z := by simpa using Nat.mul_le_mul_right z (show 1 ≤ x by omega)
        exact .inr ⟨s,v,w',j,l,e',hsv,h3,hzx.trans hlow,
          by rw [hn, ← mul_assoc, mul_comm y x],by omega,hs,hv,hw',hpow'⟩
    · obtain ⟨_,_,hy1,_⟩ := hy.dec
      have hzy : z ≤ y*z := by simpa using Nat.mul_le_mul_right z (show 1 ≤ y by omega)
      exact .inr ⟨s,v,w,j,l,e,hsv,h3,hzy.trans hlow,
        by rw [hn, ← mul_assoc],by omega,hs,hv,hw,hpow⟩

theorem product_split {x y a b : ℕ} (hx : Reachable x a) (hy : Reachable y b)
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) :
    (∃ r t w e : ℕ, 2^r*3^t*w = x*y ∧ 2*r+3*t+e ≤ a+b ∧ w^256 ≤ 2^(127*e)) ∨
    (∃ s v w j l e : ℕ, s ≤ v ∧ 730 ≤ s+v ∧ 2 ≤ w ∧ (s+v)*w = x*y ∧ j+l+e ≤ a+b ∧
      Reachable s j ∧ Reachable v l ∧ Reachable w e ∧ 2^(127*(j+l)) < (s+v)^256) := by
  rcases smooth_or_sum hx hy with ⟨r,t,w,e,he,hc,_,hp⟩ | ⟨s,v,z,j,l,g,h1,h2,h3,rest⟩
  · rcases smooth_or_sum hy hx with ⟨r',t',w',e',he',hc',_,hp'⟩ | ⟨s,v,z,j,l,g,h1,h2,h3,rest⟩
    · left
      refine ⟨r+r',t+t',w*w',e+e',?_,by omega,?_⟩
      · rw [pow_add,pow_add,← he,← he']
        ring
      · rw [mul_pow,Nat.mul_add,pow_add]
        exact Nat.mul_le_mul hp hp'
    · rw [Nat.mul_comm y x,Nat.add_comm b a] at rest
      exact .inr ⟨s,v,z,j,l,g,h1,h2,hx2.trans h3,rest⟩
  · exact .inr ⟨s,v,z,j,l,g,h1,h2,hy2.trans h3,rest⟩

-- The two exponents will both be 1 modulo B factorial. Euler's theorem then rules out every
-- divisor from 2 through B.
theorem factorial_rough {B n d : ℕ} (hn : 0 < n) (hf : B.factorial ∣ n-1)
    (hd : d ∣ 2^n-1) (hd1 : 1 < d) : B < d := by
  by_contra! h
  have h2 : 2 ∣ (2:ℕ)^n := dvd_pow_self 2 (by omega : n ≠ 0)
  have hc : Nat.Coprime 2 d := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hh
    have hu : 2 ∣ 1 := (Nat.dvd_sub_iff_right (Nat.one_le_pow n 2 (by decide)) h2).mp
      (dvd_trans hh hd)
    exact (by decide : ¬ (2:ℕ) ∣ 1) hu
  have ht : d.totient ∣ B.factorial :=
    Nat.dvd_factorial (Nat.totient_pos.mpr (by omega)) ((Nat.totient_le d).trans h)
  obtain ⟨j,hj⟩ := dvd_trans ht hf
  have hm : 2^(n-1) ≡ 1 [MOD d] := by
    rw [hj, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow j
  have hr : 2^n ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr hd).symm
  have hp := hm.mul_right 2
  rw [← pow_succ, Nat.sub_add_cancel hn, one_mul] at hp
  have he := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (hr.symm.trans hp)
  have : d ≤ 1 := Nat.le_of_dvd (by decide : 0 < 2-1) he
  omega

-- A strict multiplicative rate violation descends through products to an addition. Keep the other
-- factors and their total cost.
theorem sum_divisor {n b s t : ℕ} (h : Reachable n b) (hs : 2 ^ (t*b) < n ^ s) :
    ∃ x y a c z e : ℕ, x ≤ y ∧ (x+y)*z = n ∧ a + c + e = b ∧
      Reachable x a ∧ Reachable y c ∧ (Reachable z e ∨ z = 1 ∧ e = 0) ∧
      2 ^ (t*(a+c)) < (x+y) ^ s := by
  induction h with
  | one =>
    rw [one_pow] at hs
    exact False.elim ((Nat.not_lt_of_ge (Nat.one_le_pow _ _ (by decide : 0 < 2))) hs)
  | @add x y a c hx hy _ _ =>
    rcases le_total x y with hxy | hyx
    · exact ⟨x,y,a,c,1,0,hxy,mul_one _,rfl,hx,hy,.inr ⟨rfl,rfl⟩,hs⟩
    · rw [add_comm x y, add_comm a c] at hs
      exact ⟨y,x,c,a,1,0,hyx,by simp [add_comm],by simp [add_comm],hy,hx,.inr ⟨rfl,rfl⟩,hs⟩
  | @mul u v k l hu hv ihu ihv =>
    have split : 2 ^ (t*k) < u ^ s ∨ 2 ^ (t*l) < v ^ s := by
      rw [Nat.mul_add, pow_add, mul_pow] at hs
      by_contra! hh
      exact (not_le.mpr hs) (Nat.mul_le_mul hh.1 hh.2)
    rcases split with h | h
    · obtain ⟨x,y,a,c,z,e,hxy,heq,hcost,hx,hy,hz,hbig⟩ := ihu h
      refine ⟨x,y,a,c,z*v,e+l,hxy,by rw [← mul_assoc, heq],by omega,hx,hy,.inl ?_,hbig⟩
      rcases hz with hz | ⟨rfl,rfl⟩
      · exact hz.mul hv
      · simpa
    · obtain ⟨x,y,a,c,z,e,hxy,heq,hcost,hx,hy,hz,hbig⟩ := ihv h
      refine ⟨x,y,a,c,z*u,e+k,hxy,by rw [← mul_assoc, heq, mul_comm],by omega,hx,hy,.inl ?_,hbig⟩
      rcases hz with hz | ⟨rfl,rfl⟩
      · exact hz.mul hu
      · simpa

theorem short_mersenne {C p b : ℕ} (hC : 0 < C) (hp : 4*C ≤ p)
    (hb : C*b < (2*C-1)*p) :
    2 ^ (2*C*b) < (2^p-1) ^ (4*C-1) := by
  have hl : 2 ^ (p-1) ≤ 2^p - 1 := by
    have h : 0 < 2 ^ (p-1) := by positivity
    have he : 2 ^ p = 2 ^ (p-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have he : 2*C*b < (p-1)*(4*C-1) := by
    have h1 : 1 ≤ 2*C := by omega
    have h2 : 1 ≤ 4*C := by omega
    have h3 : 1 ≤ p := by omega
    zify [h1, h2, h3] at hb ⊢
    nlinarith
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hl (4*C-1))
  rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr he

-- The size of a divisor converts the fractional rate saving into an absolute saving.
theorem gain_from_divisor {C k d B : ℕ} (hC : 0 < C) (hd : 2 ^ (2*C*k) ≤ d)
    (hs : 2 ^ (2*C*B) < d ^ (4*C-1)) :
    2 ^ (B+k) < d ^ 2 := by
  have hk : 0 < 2 ^ (2*C*k) := by positivity
  have hi := Nat.mul_lt_mul_of_lt_of_le hs hd (hk.trans_le hd)
  rw [← pow_add, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 4*C)] at hi
  by_contra! hn
  apply (not_le.mpr hi)
  have hj := Nat.pow_le_pow_left hn (2*C)
  rw [← pow_mul, ← pow_mul, show 2*(2*C) = 4*C by ring, show (B+k)*(2*C)=2*C*B+2*C*k by ring] at hj
  exact hj

lemma promote {n b k : ℕ} (h : 2^(b+(k+2)) < n^2) :
    2^(127*b) < n^256 := by
  have ht := Nat.pow_lt_pow_left h (by decide : 128 ≠ 0)
  rw [← pow_mul, ← pow_mul] at ht
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) ht

theorem left_cost {x y a c k : ℕ} (hy : Reachable y c) (hxy : x ≤ y)
    (hs : 2 ^ (a+c+(k+2)) < (x+y) ^ 2) : 17*(a+k) < c := by
  have hx : 2 ^ (a+k+c) < y ^ 2 := by
    have hl := Nat.pow_le_pow_left (show x+y ≤ y*2 by omega) 2
    have hi := hs.trans_le hl
    rw [show a+c+(k+2)=a+k+c+2 by omega, pow_add, mul_pow] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have hl : 2 ^ ((a+k+c)*51) < 2 ^ (54*c) := by
    calc
      2 ^ ((a+k+c)*51) = (2 ^ (a+k+c)) ^ 51 := pow_mul _ _ _
      _ < (y ^ 2) ^ 51 := Nat.pow_lt_pow_left hx (by decide)
      _ = (y ^ 3) ^ 34 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (3 ^ c) ^ 34 := Nat.pow_le_pow_left (cube_bound hy) 34
      _ = (3 ^ 34) ^ c := by rw [← pow_mul, ← pow_mul, Nat.mul_comm c]
      _ ≤ (2 ^ 54) ^ c := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (54*c) := (pow_mul _ _ _).symm
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
  omega

lemma small_value {x y a c : ℕ} (hx : Reachable x a)
    (ha : 17*a < c) (hy : 2^(a+c) < y^2) : x^17 < y := by
  have hx3 : (x^17)^3 ≤ 2^(27*a) := by
    rw [← pow_mul, Nat.mul_comm 17, pow_mul]
    have ht := Nat.pow_le_pow_left (cube_bound hx) 17
    rw [← pow_mul 3, Nat.mul_comm a, pow_mul 3] at ht
    rw [pow_mul]
    exact ht.trans (Nat.pow_le_pow_left (by decide) _)
  have hz : ((x^17)^3)^2 < (y^3)^2 := by
    calc
      ((x^17)^3)^2 ≤ (2^(27*a))^2 := Nat.pow_le_pow_left hx3 2
      _ < (2^(a+c))^3 := by
        rw [← pow_mul, ← pow_mul]
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      _ ≤ (y^2)^3 := Nat.pow_le_pow_left hy.le _
      _ = (y^3)^2 := by rw [← pow_mul, ← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hz)

theorem enough_slack {C n b : ℕ} (hC : 0 < C) (hn : (2*C)^2 ≤ n)
    (hb : C*b < (2*C-1)*n) : b + Nat.sqrt n < 2*n := by
  have hh := Nat.sqrt_le n
  have h : C * Nat.sqrt n ≤ n := by
    have hl : C ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    exact (Nat.mul_le_mul_right _ hl).trans hh
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  have he : (2*C-1)*n+n = 2*C*n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*C)]
  nlinarith

-- If no optimal addition exists, expose a large additive divisor. A proper cofactor now
-- contradicts H1.
lemma initial_sum (hA : H1) {C n B b : ℕ} (hC : 0 < C)
    (hh : 4*C ≤ n) (hn : (2*C)^2 ≤ n) (hlarge : 130 < n) (ho : n%2=1) (hf : B.factorial ∣ n-1)
    (hB : 730 ≤ B) (hp : 2^(2*C*2) ≤ B)
    (hr : Reachable (2^n-1) b) (hb : C*b < (2*C-1)*n)
    (hopt : b ≤ complexity (2^n-1)) :
    ∃ x y a c : ℕ, x ≤ y ∧ x+y = 2^n-1 ∧ a+c ≤ b ∧ Reachable x a ∧ Reachable y c := by
  by_contra! hnadd
  have hlt (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i+j = 2^n-1) :
      b < complexity i + complexity j := by
    by_contra! hk
    rcases le_total i j with h | h
    · exact hnadd i j _ _ h hij hk (Reachable.complexity hi) (Reachable.complexity hj)
    · rw [add_comm] at hij hk
      exact hnadd j i _ _ h hij hk (Reachable.complexity hj) (Reachable.complexity hi)
  obtain ⟨r,y,i,c,z,e,hry,he,he',hr',hy,hz,hs⟩ :=
    sum_divisor hr (short_mersenne hC hh hb)
  have hd : B < r+y := by
    obtain ⟨_,_,hr1,_⟩ := hr'.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    exact factorial_rough (by omega) hf ⟨z,he.symm⟩ (by omega)
  have hgain := gain_from_divisor hC (hp.trans hd.le) hs
  obtain ⟨x,u,v,a,j,l,hu,huv,hxuv,hed,hcost,hx,hu',hv'⟩ :=
    end_product hy hr' hry (hB.trans hd.le) (promote (k:=0) hgain)
  rw [← hed, ← hcost] at hgain
  have ha : 17*a < j+l := left_cost (k:=0) (hu'.mul hv') hxuv hgain
  have hvv : 2^(a+(j+l)) < (u*v)^2 := by
    have hl := Nat.pow_le_pow_left (show x+u*v ≤ u*v*2 by omega) 2
    have hi := hgain.trans_le hl
    rw [pow_add, mul_pow] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have hsm := small_value hx ha hvv
  have hc := enough_slack hC hn hb
  have hpow : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  have heq : (x+u*v)*z + 1 = 2^n := by rw [hed, he, Nat.sub_add_cancel hpow]
  by_cases hz1 : z = 1
  · rw [hz1, mul_one] at he
    exact hnadd r y i c hry he (by omega) hr' hy
  rcases hz with hz | hz
  · obtain ⟨_,_,hzp,_⟩ := hz.dec
    obtain ⟨_,_,hxp,_⟩ := hx.dec
    have hzz : B < z := factorial_rough (by omega) hf
      ⟨r+y,by rw [mul_comm,he]⟩ (by omega)
    have h1 := hx.complexity_le
    have h2 := hu'.complexity_le
    have h3 := hv'.complexity_le
    have h4 := hz.complexity_le
    have hlo := hA n x u v z hlarge ho (by omega) hu huv (by omega) (by omega) heq hsm
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hgain)
    dsimp only at hlo
    apply (not_le.mpr hc)
    apply le_trans (hlo ?_ ?_) (by omega)
    · intro f g hfp hgp hfg
      rw [hed,he] at hfg
      exact lt_of_le_of_lt (by omega : complexity x + complexity u + complexity v + complexity z ≤ b)
        (hlt f g hfp hgp hfg)
    · intro f g hfp hgp hfg
      rw [hed,he] at hfg
      have hh := ((Reachable.complexity (show 0 < f by omega)).mul
        (Reachable.complexity (show 0 < g by omega))).complexity_le
      rw [hfg] at hh
      omega
  · exact hz1 hz.1

theorem whole_sum (hA : H1) {C n B b : ℕ} (hC : 0 < C)
    (hh : 4*C ≤ n) (hn : (2*C)^2 ≤ n) (hlarge : 130 < n) (ho : n%2=1) (hf : B.factorial ∣ n-1)
    (hB : 730 ≤ B) (hp : 2^(2*C*2) ≤ B)
    (hr : Reachable (2^n-1) b) (hb : C*b < (2*C-1)*n)
    (hopt : b ≤ complexity (2^n-1)) :
    ∃ x u v a j l : ℕ, 2 ≤ u ∧ u ≤ v ∧ x+u*v+1 = 2^n ∧
      Reachable x a ∧ Reachable u j ∧ Reachable v l ∧
      a+(j+l) ≤ b ∧ a+(j+l)+Nat.sqrt n < 2*n ∧ 17*a < j+l ∧
      2^(a+(j+l)) < (u*v)^2 ∧ x^17 < u*v := by
  obtain ⟨r,y,i,c,hry,he,he',hr',hy⟩ := initial_sum hA hC hh hn hlarge ho hf hB hp hr hb hopt
  have hs := short_mersenne hC hh hb
  rw [← he] at hs
  have hd : B < r+y := by
    obtain ⟨_,_,hr1,_⟩ := hr'.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    exact factorial_rough (by omega) hf (by rw [he]) (by omega)
  have hgain : 2^(i+c+2) < (r+y)^2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) (gain_from_divisor hC (hp.trans hd.le) hs)
  obtain ⟨x,u,v,a,j,l,hu,huv,hxuv,hed,hcost,hx,hu',hv'⟩ :=
    end_product hy hr' hry (hB.trans hd.le) (promote (k:=0) hgain)
  rw [← hed, ← hcost] at hgain
  have ha : 17*a < j+l := left_cost (k:=0) (hu'.mul hv') hxuv hgain
  have hvv : 2^(a+(j+l)) < (u*v)^2 := by
    have hl := Nat.pow_le_pow_left (show x+u*v ≤ u*v*2 by omega) 2
    have hi := hgain.trans_le hl
    rw [pow_add, mul_pow] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have hsm := small_value hx ha hvv
  have hc := enough_slack hC hn hb
  have hpow : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  have heq : x+u*v+1 = 2^n := by rw [hed, he, Nat.sub_add_cancel hpow]
  exact ⟨x,u,v,a,j,l,hu,huv,heq,hx,hu',hv',by omega,by omega,ha,hvv,hsm⟩

-- An inner sum from the product decomposition contradicts H2, since the original split was
-- optimal.
lemma no_nested (hB : H2) {x u v a j l n : ℕ} (hlarge : 130 < n) (ho : n%2=1)
    (heq : x+u*v+1 = 2^n) (hx : Reachable x a)
    (hc : a+(j+l)+Nat.sqrt n < 2*n) (hsm : x^17 < u*v)
    (hopt : a+(j+l) ≤ complexity (x+u*v))
    {s y w i c e : ℕ} (hsy : s ≤ y) (hd : 730 ≤ s+y) (hw2 : 2 ≤ w)
    (hm : (s+y)*w = u*v) (hk : i+c+e ≤ j+l)
    (hs : Reachable s i) (hy : Reachable y c) (hw : Reachable w e)
    (hnear : 2^(127*(i+c)) < (s+y)^256) : False := by
  obtain ⟨r,f,g,k,m,t,hf,hfg,hrfg,hval,hcost,hr,hf',hg'⟩ := end_product hy hs hsy hd hnear
  rw [← hval, ← hcost] at hnear
  have h1 := hx.complexity_le
  have h2 := hr.complexity_le
  have h3 := hf'.complexity_le
  have h4 := hg'.complexity_le
  have h5 := hw.complexity_le
  obtain ⟨_,_,hxp,_⟩ := hx.dec
  obtain ⟨_,_,hrp,_⟩ := hr.dec
  have h := hB n x r f g w hlarge ho (by omega) (by omega) hf hfg hw2 (by omega)
    (by rwa [hval,hm]) (by rwa [hval,hm]) hrfg
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hnear)
  dsimp only at h
  apply (not_le.mpr hc)
  apply le_trans (h ?_ ?_) (by omega)
  · intro I J hI hJ hsum
    have hl := ((Reachable.complexity hI).add (Reachable.complexity hJ)).complexity_le
    rw [hsum,hval,hm] at hl
    omega
  · intro I J hI hJ hprod
    have hl := ((Reachable.complexity (show 0 < I by omega)).mul
      (Reachable.complexity (show 0 < J by omega))).complexity_le
    rw [hprod,hval,hm] at hl
    omega

lemma twos_bound {x a y n r : ℕ} (hx : Reachable x a) (hy : 0 < y)
    (he : x+y+1 = 2^n) (hd : 2^r ∣ y) : r ≤ a := by
  have hrn : r ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_of_dvd hy hd).trans (by omega)
  have hp : 2^r ∣ x+1 := by
    apply (Nat.dvd_add_iff_left hd).mpr
    rw [show x+1+y = 2^n by omega]
    exact pow_dvd_pow _ hrn
  obtain ⟨_,_,_,hpos⟩ := hx.dec
  have hx' : x < 2^a := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply lt_of_le_of_lt (cube_bound hx)
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_of_dvd (by omega) hp).trans (by omega)

lemma offset_window {s n x a c : ℕ} (hx : Reachable x a)
    (ha : 17*a < c) (hn : n ≤ 17*s+1) (hb : a+c+2 ≤ 2*n) :
    x < 2^s := by
  have h : (x^3)^9 < ((2^s)^3)^9 := by
    calc
      (x^3)^9 ≤ (3^a)^9 := Nat.pow_le_pow_left (cube_bound hx) 9
      _ = 3^(a*9) := (pow_mul _ _ _).symm
      _ < 3^(17*s) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (by omega)
      _ ≤ 2^(27*s) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      _ = ((2^s)^3)^9 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((Nat.pow_lt_pow_iff_left (by decide : 9 ≠ 0)).mp h)

-- When there is no inner obstruction, the residual factor is inefficient enough to force many
-- powers of three.
lemma charge {r t w e a c : ℕ} (hc : 2*r+3*t+e ≤ c)
    (hw : w^256 ≤ 2^(127*e)) (hs : 2^(a+c) < (2^r*3^t*w)^2) :
    128*a + e < 22*t := by
  have h3 : (3^t)^256 ≤ (2:ℕ)^(406*t) := by
    rw [← pow_mul, Nat.mul_comm t, pow_mul, pow_mul 2]
    apply Nat.pow_le_pow_left
    decide +kernel
  have h : 2^((a+c)*128) < (2:ℕ)^((r*256+406*t)+127*e) := by
    calc
      2^((a+c)*128) = (2^(a+c))^128 := pow_mul _ _ _
      _ < ((2^r*3^t*w)^2)^128 := Nat.pow_lt_pow_left hs (by decide)
      _ = ((2^r)^256*(3^t)^256)*w^256 := by rw [← pow_mul, mul_pow, mul_pow]
      _ ≤ ((2^r)^256*2^(406*t))*2^(127*e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hw
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

lemma high_three {s r t w e a : ℕ} (hr : r ≤ a) (ht : 128*a + e < 22*t)
    (hw : w^256 ≤ 2^(127*e)) (hl : 2^(16*s) ≤ 2^r*3^t*w) :
    2^(2*s) < 3^t := by
  have hw2 : w^2 ≤ 2^e := by
    apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h22 : 2^(2*r+e) < (3^t)^14 := by
    apply lt_of_lt_of_le ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      (show 2*r+e < 22*t by omega))
    rw [pow_mul, ← pow_mul 3, Nat.mul_comm t, pow_mul 3]
    exact Nat.pow_le_pow_left (by decide) _
  have h : (2^(2*s))^16 < (3^t)^16 := by
    calc
      (2^(2*s))^16 = (2^(16*s))^2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (2^r*3^t*w)^2 := Nat.pow_le_pow_left hl 2
      _ = ((2^r)^2*w^2)*(3^t)^2 := by ring
      _ ≤ ((2^r)^2*2^e)*(3^t)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw2)
      _ = 2^(2*r+e)*(3^t)^2 := by rw [← pow_mul, Nat.mul_comm r, ← pow_add]
      _ < (3^t)^14*(3^t)^2 := Nat.mul_lt_mul_of_pos_right h22 (by positivity)
      _ = (3^t)^16 := (pow_add _ 14 2).symm
  exact (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp h

-- Each short formula yields a small offset and a large power of three dividing the rest.
theorem residue {s n x y a c r t w e : ℕ}
    (hlo : 16*s+1 ≤ n) (hhi : n ≤ 17*s+1)
    (he : x+y+1 = 2^n) (hx : Reachable x a) (hxy : x^17 < y)
    (ha : 17*a < c) (hb : a+c+Nat.sqrt n < 2*n) (hs : 2^(a+c) < y^2)
    (hval : 2^r*3^t*w = y) (hc : 2*r+3*t+e ≤ c) (hw : w^256 ≤ 2^(127*e)) :
    0 < x ∧ x < 2^s ∧ 2^(2*s) < 3^t ∧ 3^t ∣ y := by
  have hpos : 0 < y := by omega
  have hr := twos_bound hx hpos he (r:=r) (by rw [← hval]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ht := charge hc hw (by rwa [hval] : 2^(a+c) < (2^r*3^t*w)^2)
  have h16 : 2^(16*s) ≤ y := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hlo
    rw [pow_succ] at hl
    have hp : x ≤ x^17 := by simpa using Nat.pow_le_pow_right (show 0 < x by
      obtain ⟨_,_,hh,_⟩ := hx.dec; omega) (show 1 ≤ 17 by decide)
    omega
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  obtain ⟨_,_,hx1,_⟩ := hx.dec
  refine ⟨by omega,offset_window hx ha hhi (by omega),high_three hr ht hw (by rwa [hval]),?_⟩
  rw [← hval]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

-- Subtract after multiplying the first representation by 2^s. The difference of the shifted
-- offsets is strictly positive but smaller than their common modulus.
theorem incompatible {s x y x' y' t u : ℕ}
    (hn : x+y+1 = 2^(16*s+1)) (hm : x'+y'+1 = 2^(17*s+1))
    (hx : 0 < x) (hx1 : x < 2^s) (hx2 : x' < 2^s)
    (ht : 2^(2*s) < 3^t) (hu : 2^(2*s) < 3^u)
    (hy : 3^t ∣ y) (hy' : 3^u ∣ y') : False := by
  let d : ℕ := 3^(min t u)
  have hd : 2^(2*s) < d := by
    dsimp only [d]
    rcases le_total t u with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hd1 : d ∣ 2^s*y :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left t u)) hy) _
  have hd2 : d ∣ y' := dvd_trans (pow_dvd_pow _ (min_le_right t u)) hy'
  have hrel : x'+1 + y' = 2^s*(x+1) + 2^s*y := by
    rw [← Nat.mul_add, show x+1+y = 2^(16*s+1) by omega, ← pow_add,
      show s+(16*s+1) = 17*s+1 by omega]
    omega
  have hbig : x'+1 < 2^s*(x+1) := by
    have hi := Nat.mul_le_mul_left (2^s) (show 2 ≤ x+1 by omega)
    omega
  have hsmall : 2^s*(x+1) < d := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (show x+1 ≤ 2^s by omega))
    rwa [← pow_add, ← two_mul]
  have hmod : x'+1 ≡ 2^s*(x+1) [MOD d] := by
    have he1 := (Nat.modEq_zero_iff_dvd.mpr hd1).add_left (2^s*(x+1))
    have he2 := (Nat.modEq_zero_iff_dvd.mpr hd2).add_left (x'+1)
    rw [hrel] at he2
    exact he2.symm.trans he1
  exact hbig.ne (hmod.eq_of_lt_of_lt (hbig.trans hsmall) hsmall)

theorem obstruction (hA : H1) (hB : H2) {C n B b : ℕ} (hC : 0 < C)
    (hh : 4*C ≤ n) (hn : (2*C)^2 ≤ n) (ho : n%2=1) (hf : B.factorial ∣ n-1)
    (hB0 : 730 ≤ B) (hp : 2^(2*C*2) ≤ B)
    (hlo : 16*B.factorial+1 ≤ n) (hhi : n ≤ 17*B.factorial+1)
    (hr : Reachable (2^n-1) b) (hb : C*b < (2*C-1)*n) :
    ∃ x y t : ℕ, x+y+1 = 2^n ∧ 0 < x ∧ x < 2^B.factorial ∧
      2^(2*B.factorial) < 3^t ∧ 3^t ∣ y := by
  have hpos : 0 < 2^n-1 := by
    obtain ⟨_,_,hh',_⟩ := hr.dec
    omega
  have hlarge : 130 < n := by
    have := Nat.self_le_factorial B
    omega
  have hmin := hr.complexity_le
  have hb' := lt_of_le_of_lt (Nat.mul_le_mul_left C hmin) hb
  obtain ⟨x,u,v,a,j,l,hu,huv,heq,hx,hu',hv',hopt,hc,ha,hs,hsm⟩ :=
    whole_sum hA hC hh hn hlarge ho hf hB0 hp (Reachable.complexity hpos) hb' le_rfl
  rw [show 2^n-1 = x+u*v by omega] at hopt
  rcases product_split hu' hv' hu (hu.trans huv) with
    ⟨r,t,w,e,hval,he,hpow⟩ | ⟨s,y,w,i,c,e,hsy,hd,hw2,hm,hk,hs',hy,hw,hnear⟩
  · exact ⟨x,u*v,t,heq,residue hlo hhi heq hx hsm ha hc hs hval he hpow⟩
  · exact False.elim (no_nested hB hlarge ho heq hx hc hsm hopt hsy hd hw2 hm hk hs' hy hw hnear)

theorem paired (hA : H1) (hB : H2) :
    ∀ C : ℕ, 0 < C → ∃ m : ℕ, C ≤ m ∧
      ∀ b : ℕ, Reachable (2^m-1) b → (2*C-1)*m ≤ C*b := by
  intro C hC
  let B := max (max 730 (2^(2*C*2))) (max ((2*C)^2) (4*C))
  let s := B.factorial
  have hB0 : 730 ≤ B := le_max_of_le_left (le_max_left _ _)
  have hp : 2^(2*C*2) ≤ B := le_max_of_le_left (le_max_right _ _)
  have hc : (2*C)^2 ≤ B := le_max_of_le_right (le_max_left _ _)
  have h4 : 4*C ≤ B := le_max_of_le_right (le_max_right _ _)
  have hbs : B ≤ s := Nat.self_le_factorial B
  have hs2 : 2 ∣ s := Nat.dvd_factorial (by decide) (by omega)
  have hs : s%2=0 := Nat.mod_eq_zero_of_dvd hs2
  by_contra! bad
  have get (n : ℕ) (ho : n%2=1) (hf : s ∣ n-1)
      (hl : 16*s+1 ≤ n) (hu : n ≤ 17*s+1) :
      ∃ x y t : ℕ, x+y+1 = 2^n ∧ 0 < x ∧ x < 2^s ∧ 2^(2*s) < 3^t ∧ 3^t ∣ y := by
    obtain ⟨b,hr,hb⟩ := bad n (by omega)
    exact obstruction hA hB hC (by omega) (by omega) ho hf hB0 hp hl hu hr hb
  obtain ⟨x,y,t,he,hx,h1,ht,hy⟩ := get (16*s+1) (by omega)
    (by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _) (by omega) (by omega)
  obtain ⟨x',y',u,he',_,h2,hu,hy'⟩ := get (17*s+1) (by omega)
    (by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _) (by omega) (by omega)
  exact incompatible he he' hx h1 h2 ht hu hy hy'

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3.H2 := paired

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1
