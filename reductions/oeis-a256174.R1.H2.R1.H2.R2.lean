import OMAReductions.R_oeis_a256174_R1_H2_R1

-- Reduction oeis-a256174.R1.H2.R1.H2.R2 of step oeis-a256174.R1.H2.R1.H2
-- Credit: @PythonProgrammer77
/-
Two restrictions on positive balanced runs. First, take a prime power
dividing N which does not divide the product of the two endpoint runs.
A return needs a neighboring pair of runs divisible by this prime power
or one run divisible by the next power of the same prime. Second, the
exceptional prime 83 in the cofactor-three test is excluded for every
positive exponent by combining projections with a real order estimate.

Based on the run convention and modular projection in the parent reduction
by @minimumnz, and the fixed-cofactor method of @thehalvo. The splits below
do not depend on pending reductions of this problem.
-/

namespace OMA.R_oeis_a256174_R1_H2_R1_H2_R2
open OMA.S_oeis_a256174

/-- A full prime power missing at the ends occurs with excess exponent
in at least one interior run. -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b →
    (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
    (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b+1 = 3 * p ^ e →
      p ∣ 1059118675701801114400 ∧ p ≠ 83) →
    ∀ (a d : ℕ) (ms : List ℕ), 3 ≤ ms.length →
    let rs := a :: (ms ++ [d])
    let n := b*(b+1)
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let missing := fun p e : ℕ =>
      p.Prime ∧ 0 < e ∧ p^e ∣ n ∧ ¬ p^(e+1) ∣ n ∧ ¬ p^e ∣ a*d
    (∀ r ∈ rs, 0 < r) → t.1 = t.2 → t.1 < b →
    (∀ p e m : ℕ, p.Prime → n = p^e*m →
      let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+((m:ℤ))*z.2, ((m:ℤ))*z.1) else (z.1,0)) (1,1))
      (w.1:ZMod p) = (w.2:ZMod p)) →
    (∃ p e : ℕ, missing p e ∧ ∃ r ∈ ms, p^(e+1) ∣ r) →
    (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (n:ℕ)) 1) ≠ 1

/-- With no excess, every missing prime power must occur twice in a
row inside the word, and at least one such prime power is missing. -/
def H2 : Prop :=
  ∀ b : ℕ, 0 < b →
    (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
    (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b+1 = 3 * p ^ e →
      p ∣ 1059118675701801114400 ∧ p ≠ 83) →
    ∀ (a d : ℕ) (ms : List ℕ), 3 ≤ ms.length →
    let rs := a :: (ms ++ [d])
    let n := b*(b+1)
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let missing := fun p e : ℕ =>
      p.Prime ∧ 0 < e ∧ p^e ∣ n ∧ ¬ p^(e+1) ∣ n ∧ ¬ p^e ∣ a*d
    (∀ r ∈ rs, 0 < r) → t.1 = t.2 → t.1 < b →
    (∀ p e m : ℕ, p.Prime → n = p^e*m →
      let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+((m:ℤ))*z.2, ((m:ℤ))*z.1) else (z.1,0)) (1,1))
      (w.1:ZMod p) = (w.2:ZMod p)) →
    (∃ p e : ℕ, missing p e) →
    (∀ p e : ℕ, missing p e → (∀ r ∈ ms, ¬ p^(e+1) ∣ r) ∧
      ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ p^e ∣ u ∧ p^e ∣ v) →
    (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (n:ℕ)) 1) ≠ 1

/-- Moving a positive summand past a pair of inversions. -/
theorem split_inverse {u A B r : ℚ} (hu : 0 < u) (ha : 0 < A)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (h : u ≤ B + A) :
    (u⁻¹ + r)⁻¹ ≤ B + (A⁻¹ + r)⁻¹ := by
  have formula (a : ℚ) (hp : 0 < a) : (a⁻¹ + r)⁻¹ = a / (1 + a*r) := by
    field_simp
  rw [formula u hu, formula A ha]
  field_simp
  nlinarith only [h, show 0 ≤ B*u*r by positivity,
    show 0 ≤ B*A*r by positivity, show 0 ≤ B*u*A*r^2 by positivity]

/-- For any input and either parity the two extreme orders bound every word. -/
theorem sandwich (N : ℕ) (hn : 0 < N) (rs : List ℕ) (z : ℚ) (hz : 0 < z) :
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let v := (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) z)
    ∃ a : ℚ, (a = z ∨ a = z⁻¹) ∧ 0 < v ∧
      v ≤ (t.1:ℚ)/N + (a⁻¹ + (t.2:ℚ)/N)⁻¹ ∧
      v⁻¹ ≤ (t.2:ℚ)/N + (a + (t.1:ℚ)/N)⁻¹ := by
  induction rs with
  | nil => exact ⟨z,Or.inl rfl,hz,by simp,by simp⟩
  | cons r rs ih =>
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    let v := (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) z)
    obtain ⟨a,ha,hv,h₁,h₂⟩ := ih
    have ap : 0 < a := by rcases ha with rfl | rfl <;> positivity
    change 0 < v at hv
    change v ≤ (t.1:ℚ)/N + (a⁻¹ + (t.2:ℚ)/N)⁻¹ at h₁
    change v⁻¹ ≤ (t.2:ℚ)/N + (a + (t.1:ℚ)/N)⁻¹ at h₂
    refine ⟨a⁻¹, ?_, ?_, ?_, ?_⟩
    · rcases ha with h | h
      · exact Or.inr (congrArg Inv.inv h)
      · exact Or.inl (by rw [h, inv_inv])
    · change 0 < v⁻¹ + (r:ℚ)/N
      positivity
    · change v⁻¹ + (r:ℚ)/N ≤ ((↑(t.2+r):ℚ)/N) + (a⁻¹⁻¹ + (t.1:ℚ)/N)⁻¹
      rw [inv_inv, Nat.cast_add, add_div]
      linarith only [h₂]
    · change (v⁻¹ + (r:ℚ)/N)⁻¹ ≤ (t.1:ℚ)/N + (a⁻¹ + (↑(t.2+r):ℚ)/N)⁻¹
      have e := split_inverse hv (by positivity : 0 < (a⁻¹ + (t.2:ℚ)/N)⁻¹)
        (by positivity : 0 ≤ (t.1:ℚ)/N) (by positivity : 0 ≤ (r:ℚ)/N) h₁
      rw [inv_inv] at e
      rw [Nat.cast_add, add_div, ← add_assoc]
      exact e

theorem two_up {x z : ℚ} (hx : 0 < x) (hz : 0 < z) (h : z⁻¹ ≤ 1 + x^2) :
    1 < (z⁻¹ + x)⁻¹ + x := by
  have v : (1 + x^2 + x)⁻¹ ≤ (z⁻¹ + x)⁻¹ :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left h x) |>.trans_eq (one_div _)
      |>.trans' (le_of_eq (one_div _).symm)
  have w : 1 < (1 + x^2 + x)⁻¹ + x := by
    field_simp
    nlinarith only [show 0 < x^3 by positivity]
  exact w.trans_le (add_le_add_left v x)

/-- Four equal runs give a gap larger than any balanced remainder of
the same scale can recover. -/
theorem four_gap {x : ℚ} (hx : 0 < x) (small : x ≤ 1/5) :
    let z := ((((1:ℚ)⁻¹ + x)⁻¹ + x)⁻¹ + x)⁻¹ + x
    1 < z ∧ ∀ w : ℚ, 0 ≤ w → w ≤ x → w + (z+w)⁻¹ < 1 := by
  intro z
  have h : z = 1 + x^2 * (2+x^2) / (1+2*x+x^2+x^3) := by
    dsimp only [z]
    rw [inv_one]
    field_simp
    ring
  have hz : 1 < z := by rw [h]; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨hz, ?_⟩
  intro w hw wx
  have aux : x + (z+x)⁻¹ < 1 := by
    have a : x^3 ≤ (1/5:ℚ)^3 := pow_le_pow_left₀ hx.le small 3
    have b : 0 < x^2 * (1 - 4*x - 2*x^3) :=
      mul_pos (by positivity) (by linarith)
    rw [h]
    field_simp
    nlinarith only [b]
  have pos : 0 < z := by linarith
  refine lt_of_le_of_lt ?_ aux
  have p : 1 ≤ (z+w)*(z+x) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have q := mul_nonneg (sub_nonneg.mpr wx) (sub_nonneg.mpr p)
  field_simp
  nlinarith only [q]

theorem balanced_four (N q : ℕ) (hn : 0 < N) (hq : 0 < q) (tiny : 5*q ≤ N)
    (rs : List ℕ) (h : (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1 = (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).2)
    (small : (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1 ≤ q) :
    (([q,q,q,q] ++ rs).foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) 1) ≠ 1 ∧ ((rs ++ [q,q,q,q]).foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) 1) ≠ 1 := by
  let x : ℚ := (q:ℚ) / N
  let w : ℚ := ((rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1:ℚ) / N
  have xp : 0 < x := by unfold x; positivity
  have xs : x ≤ 1/5 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by rw [mul_comm q, one_mul]; exact tiny : q*5 ≤ 1*N)
  have wp : 0 ≤ w := by unfold w; positivity
  have wx : w ≤ x :=
    div_le_div_of_nonneg_right (by exact_mod_cast small) (by positivity)
  constructor
  · let v := (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) 1)
    obtain ⟨a,ha,hv,_,hv'⟩ := sandwich N hn rs 1 one_pos
    have ae : a = 1 := by simpa using ha
    rw [ae,← h] at hv'
    have lo : v⁻¹ ≤ 1 + x^2 := by
      change v⁻¹ ≤ w + (1+w)⁻¹ at hv'
      apply hv'.trans
      apply le_trans _ (add_le_add le_rfl (pow_le_pow_left₀ wp wx 2))
      field_simp
      nlinarith only [show 0 ≤ w^3 by positivity]
    have t := two_up xp hv lo
    have b : ((v⁻¹+x)⁻¹+x)⁻¹ ≤ 1+x^2 := by
      apply le_trans (inv_le_one_of_one_le₀ t.le)
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [List.foldr_append]
    exact (two_up xp (zero_lt_one.trans t) b).ne'
  · obtain ⟨hz,gap⟩ := four_gap xp xs
    let z := (([q,q,q,q] : List ℕ).foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) 1)
    change 1 < z at hz
    have cap : w + (z+w)⁻¹ < 1 := gap w wp wx
    have pos := zero_lt_one.trans hz
    obtain ⟨a,ha,hv,u₁,u₂⟩ := sandwich N hn rs z pos
    rw [← h] at u₁ u₂
    rw [List.foldr_append]
    intro eq
    change (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) z) = 1 at eq
    rcases ha with ha|ha
    · rw [eq, inv_one,ha] at u₂
      exact (not_lt_of_ge u₂) cap
    · rw [eq,ha,inv_inv] at u₁
      exact (not_lt_of_ge u₁) cap

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156460
-- Credit: @minimumnz (strip and weights, and the coordinate method adapted below)
/-- Strip common powers of p from a low run without dividing by a nonunit
inside the residue field. -/
theorem strip (p : ℕ) (hp : 0 < p) (e r : ℕ) (h : ¬ p ^ e ∣ r) :
    ∃ t a d : ℕ, 0 < t ∧ r = t * a ∧ p ^ e = t * d ∧ ¬ p ∣ a ∧ p ∣ d := by
  induction e generalizing r with
  | zero => simp at h
  | succ e ih =>
    by_cases hr : p ∣ r
    · obtain ⟨k, rfl⟩ := hr
      have hk : ¬ p ^ e ∣ k := by
        rintro ⟨l, rfl⟩; apply h; exact ⟨l, by rw [pow_succ', Nat.mul_assoc]⟩
      obtain ⟨t, a, d, ht, ha, hd, hpa, hpd⟩ := ih k hk
      exact ⟨p * t, a, d, by positivity, by rw [ha]; ring, by rw [pow_succ', hd]; ring, hpa, hpd⟩
    · exact ⟨1, r, p ^ (e + 1), by decide, by simp, by simp, hr, by rw [pow_succ']; exact dvd_mul_right _ _⟩

theorem weights (rs : List ℕ) (q : ℕ) :
    let cost := (rs.map fun r => r / q).sum
    let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
    cost ≤ t.1 / q + t.2 / q := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons] at *
    generalize rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0) = t at *
    have h : t.2 / q + r / q ≤ (t.2 + r) / q := Nat.div_add_div_le_add_div
    omega

/-- A word of arbitrary length gives the same ratio as two positive
integers whose residues are read by the projection calculation up to
a common nonzero factor. -/
theorem shadow_lift (p e m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (j : ℤ) (hj : (m : ZMod p) = (j : ZMod p))
    (rs : List ℕ) (pos : ∀ r ∈ rs, 0 < r) :
    let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+(j)*z.2, (j)*z.1) else (z.1,0)) (1,1))
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
      (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (p ^ e * m:ℕ)) 1) = (A:ℚ) / B ∧
      ∃ u : ZMod p, u ≠ 0 ∧
        (A:ZMod p) = u * w.1 ∧ (B:ZMod p) = u * w.2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < p ^ e := by positivity
  induction rs with
  | nil => exact ⟨1,1,by decide,by decide,by simp,1,one_ne_zero,by simp,by simp⟩
  | cons r rs ih =>
    have hr := pos r (by simp)
    obtain ⟨A,B,hA,hB,hv,u,hu,ha,hb⟩ := ih (fun i hi => pos i (by simp [hi]))
    simp only [List.foldr_cons,hv]
    generalize (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+(j)*z.2, (j)*z.1) else (z.1,0)) (1,1)) = w at ha hb ⊢
    by_cases hdiv : p ^ e ∣ r
    · rw [if_pos hdiv]
      obtain ⟨k,rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ hq]
      refine ⟨k*A + m*B,m*A,by positivity,by positivity,?_,u,hu,?_,?_⟩
      · push_cast
        field_simp
        ring
      · push_cast
        rw [ha,hb,hj]
        ring
      · push_cast
        rw [ha,hj]
        ring
    · rw [if_neg hdiv]
      obtain ⟨t,a,d,ht,er,eqn,unit,zero⟩ := strip p hp e r hdiv
      have hd : 0 < d := by rw [eqn] at hq; exact Nat.pos_of_mul_pos_left hq
      have ha' : (a : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using unit
      have hd' : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr zero
      refine ⟨a*A+d*m*B,d*m*A,by positivity,by positivity,?_,(a:ZMod p)*u,
        mul_ne_zero ha' hu,?_,?_⟩
      · rw [er,eqn]
        push_cast
        field_simp
        ring
      · push_cast
        rw [ha,hd']
        ring
      · push_cast
        rw [hd']
        ring

theorem shadow_eq (p e m : ℕ) [Fact p.Prime] (hm : 0 < m)
    (j : ℤ) (hj : (m : ZMod p) = (j : ZMod p))
    (rs : List ℕ) (pos : ∀ r ∈ rs, 0 < r) (ret : (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (p ^ e * m:ℕ)) 1) = 1) :
    let w := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+(j)*z.2, (j)*z.1) else (z.1,0)) (1,1))
    (w.1:ZMod p) = (w.2:ZMod p) := by
  obtain ⟨A,B,_,hB,hv,u,hu,ha,hb⟩ := shadow_lift p e m hm j hj rs pos
  have eq : A = B := by
    rw [ret,eq_div_iff (by positivity : (B:ℚ) ≠ 0),one_mul] at hv
    exact_mod_cast hv.symm
  exact mul_left_cancel₀ hu (ha.symm.trans ((congrArg Nat.cast eq).trans hb))

/-- Augment the finite projection by the length of the initial block
of unit weights. We retain a literal prefix, including its position. -/
theorem marked_lift (q : ℕ) (hq : 0 < q)
    (S : ℕ → List (ℤ × ℤ × ℕ)) (start : (1, 0, 0) ∈ S 0)
    (low : ∀ h x y c, (x,y,c) ∈ S h → (x,0,0) ∈ S h)
    (high : ∀ h x y c, (x,y,c) ∈ S h ∨ (x=1 ∧ y=1 ∧ c=0) →
      ∀ k : ℕ, k=1 ∨ k=2 → ((k:ℤ)*x + (-3)*y, (-3)*x, if k=1 then c+1 else 0) ∈ S (h+k))
    (rs : List ℕ) (pos : ∀ r ∈ rs, 0 < r) (short : ∀ r ∈ rs, r < 3*q) :
    let z := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(-3)*z.2, (-3)*z.1) else (z.1,0)) (1,1))
    ∃ h c : ℕ, h ≤ (rs.map fun r => r / q).sum ∧
      ((z.1,z.2,c) ∈ S h ∨ (rs=[] ∧ z.1=1 ∧ z.2=1 ∧ c=0)) ∧
      ∃ tail, rs = List.replicate c q ++ tail := by
  induction rs with
  | nil => exact ⟨0,0,le_rfl,Or.inr ⟨rfl,rfl,rfl,rfl⟩,[],rfl⟩
  | cons r rs ih =>
    have hr := pos r (by simp)
    have hs := short r (by simp)
    obtain ⟨h,c,hc,mem,tail,ht⟩ := ih (fun i hi => pos i (by simp [hi]))
      (fun i hi => short i (by simp [hi]))
    simp only [List.foldr_cons,List.map_cons,List.sum_cons]
    by_cases dv : q ∣ r
    · rw [if_pos dv]
      obtain ⟨k,rfl⟩ := dv
      rw [Nat.mul_div_cancel_left _ hq]
      have hk : k = 1 ∨ k = 2 := by
        have : k < 3 := Nat.lt_of_mul_lt_mul_left
          (by simpa [Nat.mul_comm] using hs : q*k < q*3)
        have : 0 < k := Nat.pos_of_mul_pos_left hr
        omega
      refine ⟨h+k,if k=1 then c+1 else 0,by omega,
        Or.inl (high _ _ _ _ (mem.imp_right fun he => he.2) _ hk),?_⟩
      rcases hk with rfl|rfl
      · exact ⟨tail,by simp [List.replicate_succ,ht]⟩
      · exact ⟨q * 2 :: rs,by simp⟩
    · rw [if_neg dv]
      refine ⟨h,0,hc.trans (Nat.le_add_left _ _),Or.inl ?_,r :: rs,rfl⟩
      rcases mem with a|⟨rfl,_,_,_⟩
      · exact low _ _ _ _ a
      · have hh : h = 0 := Nat.eq_zero_of_le_zero hc
        rw [hh]
        exact start

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156460
-- Credit: @minimumnz (layer construction, adapted to retain the initial run count)
/- The only way for the final coordinates to agree modulo 83 with
parameter −3 is a prefix of four consecutive q's. -/
set_option maxRecDepth 8192 in
theorem marked_table (q : ℕ) (hq : 0 < q)
    (rs : List ℕ) (ne : rs ≠ []) (pos : ∀ r ∈ rs, 0 < r) (short : ∀ r ∈ rs, r < 3*q)
    (budget : (rs.map fun r => r / q).sum ≤ 4)
    (eq : let z := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(-3)*z.2, (-3)*z.1) else (z.1,0)) (1,1)); (z.1:ZMod 83) = (z.2:ZMod 83)) :
    ∃ tail, rs = [q,q,q,q] ++ tail := by
  let next := fun (k : ℕ) (xs : List (ℤ × ℤ × ℕ)) =>
    (((1,1,0)::xs).flatMap fun v =>
      [((k:ℤ)*v.1 + (-3)*v.2.1, (-3)*v.1, if k=1 then v.2.2+1 else 0),
        ((k:ℤ)*v.1 + (-3)*v.2.1, 0, 0)])
  let layers : ℕ → List (ℤ × ℤ × ℕ) × List (ℤ × ℤ × ℕ) := fun h =>
    Nat.rec ([],[(1,0,0)]) (fun i t => (t.2,t.2 ++ next 1 t.2 ++
      (if i=0 then [] else next 2 t.1))) h
  let S := fun h => (layers h).2
  have succ (h : ℕ) : S (h+1) = S h ++ next 1 (S h) ++
      (if h=0 then [] else next 2 (layers h).1) := rfl
  have extend (h : ℕ) : S h ⊆ S (h+1) := by intro v hv; rw [succ]; simp [hv]
  have nextLow (k : ℕ) (xs : List (ℤ × ℤ × ℕ)) (x y : ℤ) (c : ℕ)
      (h : (x,y,c) ∈ next k xs) : (x,0,0) ∈ next k xs := by
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨v,hv,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem ⊢
    rcases mem with h|h <;> simp [h.1]
  have low (h : ℕ) (x y : ℤ) (c : ℕ) : (x,y,c) ∈ S h → (x,0,0) ∈ S h := by
    induction h with
    | zero => simp [S,layers]; tauto
    | succ h ih =>
      rw [succ]
      split <;> simp only [List.mem_append,List.not_mem_nil,or_false] <;> grind
  have high (h : ℕ) (x y : ℤ) (c : ℕ)
      (mem : (x,y,c) ∈ S h ∨ (x=1 ∧ y=1 ∧ c=0))
      (k : ℕ) (hk : k=1 ∨ k=2) :
      ((k:ℤ)*x + (-3)*y, (-3)*x, if k=1 then c+1 else 0) ∈ S (h+k) := by
    have v : (x,y,c) ∈ (1,1,0)::S h := by
      simpa [List.mem_cons,Prod.mk.injEq,or_comm] using mem
    have u : ((k:ℤ)*x + (-3)*y, (-3)*x, if k=1 then c+1 else 0) ∈ next k (S h) :=
      List.mem_flatMap.mpr ⟨(x,y,c),v,by simp⟩
    rcases hk with rfl|rfl
    · rw [succ]; simp_all
    · rw [show h+2=(h+1)+1 by omega, succ (h+1), if_neg (by omega)]
      exact List.mem_append_right _ u
  obtain ⟨h,c,hcost,mem,tail,ht⟩ := marked_lift q hq S (by simp [S,layers]) low high rs pos short
  let z := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(-3)*z.2, (-3)*z.1) else (z.1,0)) (1,1))
  have memb : (z.1,z.2,c) ∈ S h := mem.elim id (fun bad => (ne bad.1).elim)
  have incl : ∀ a b : ℕ, a ≤ b → S a ⊆ S b := by
    intro a b hab
    induction hab with
    | refl => exact fun _ hm => hm
    | step _ ih => exact List.Subset.trans ih (extend _)
  have table : (S 4).all (fun v => decide ((83:ℤ) ∣ v.1-v.2.1 → v.2.2=4)) = true := by
    decide
  have t := of_decide_eq_true (List.all_eq_true.mp table _ (incl h 4 (by omega) memb))
  have zero : ((z.1-z.2:ℤ):ZMod 83) = 0 := by
    change (z.1:ZMod 83) = (z.2:ZMod 83) at eq
    push_cast
    rw [eq,sub_self]
  have hpd : (83:ℤ) ∣ z.1-z.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have hc : c=4 := t hpd
  rw [hc] at ht
  exact ⟨tail,ht⟩

/-- The sign change conjugates the transpose at every step. -/
theorem reflect_shadow (q : ℕ) (rs : List ℕ) (a b : ℤ × ℤ) :
    let x := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(3)*z.2, (3)*z.1) else (z.1,0)) a)
    let y := (rs.reverse.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(-3)*z.2, (-3)*z.1) else (z.1,0)) b)
    x.1*b.1 - x.2*b.2 = a.1*y.1 - a.2*y.2 := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    let L := fun (r : ℕ) (z : ℤ × ℤ) =>
      if q ∣ r then ((↑(r/q):ℤ)*z.1 + (-3)*z.2, (-3)*z.1) else (z.1,0)
    have eq := ih (L r b)
    simp only [List.foldr_cons,List.reverse_cons,List.foldr_append,List.foldr_nil]
    apply Eq.trans _ eq
    dsimp [L]
    split <;> simp only <;> ring

theorem four_swap (q : ℕ) (rs : List ℕ) :
    let t := (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0))
    ((rs ++ [q,q,q,q]).foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)) = (t.1+2*q,t.2+2*q) := by
  induction rs with
  | nil => simp; omega
  | cons r rs ih =>
    simp only [List.cons_append,List.foldr_cons,ih,Prod.mk.injEq]
    exact ⟨Nat.add_right_comm _ _ _, trivial⟩

/-- When the sign is positive transfer the prefix calculation to the
other end of the word using the transpose identity. -/
theorem project_end (q : ℕ) (hq : 0 < q)
    (rs : List ℕ) (ne : rs ≠ []) (pos : ∀ r ∈ rs, 0 < r) (short : ∀ r ∈ rs, r < 3*q)
    (budget : (rs.map fun r => r / q).sum ≤ 4)
    (eq : let z := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(3)*z.2, (3)*z.1) else (z.1,0)) (1,1)); (z.1:ZMod 83) = (z.2:ZMod 83)) :
    ∃ tail, rs = tail ++ [q,q,q,q] := by
  have e := reflect_shadow q rs (1,1) (1,1)
  simp only [mul_one,one_mul] at e
  let z := (rs.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(3)*z.2, (3)*z.1) else (z.1,0)) (1,1))
  let y := (rs.reverse.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(-3)*z.2, (-3)*z.1) else (z.1,0)) (1,1))
  change z.1 - z.2 = y.1 - y.2 at e
  change (z.1:ZMod 83) = (z.2:ZMod 83) at eq
  have ey : (y.1:ZMod 83) = (y.2:ZMod 83) := by
    have v := congrArg (fun t : ℤ => (t:ZMod 83)) e
    push_cast at v
    rw [eq, sub_self] at v
    exact sub_eq_zero.mp v.symm
  obtain ⟨tail,ht⟩ := marked_table q hq rs.reverse (by simpa using ne)
    (by simpa using pos) (by simpa using short)
    (by simpa [List.map_reverse] using budget) ey
  exact ⟨tail.reverse,by simpa using congrArg List.reverse ht⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156460
-- Credit: @minimumnz (runCounts and the cofactor-three substitutions below)
theorem runCounts (rs : List ℕ) :
    let t := rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)
    t.1 + t.2 = rs.sum ∧ ∀ r ∈ rs, r ≤ max t.1 t.2 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    dsimp only [List.foldr_cons, List.sum_cons] at *
    obtain ⟨h, h'⟩ := ih
    constructor
    · omega
    · intro i hi
      rcases List.mem_cons.mp hi with e|e
      · omega
      · have := h' i e; omega

/-- Both signs of the cofactor-three family at the exceptional prime 83.
No restriction on the number of positive runs is used. -/
theorem at83 (b e : ℕ) (he : 0 < e)
    (form : b = 3 * 83 ^ e ∨ b+1 = 3 * 83 ^ e)
    (rs : List ℕ) (ne : rs ≠ []) (pos : ∀ r ∈ rs, 0 < r)
    (bal : (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1 = (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).2) (small : (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1 < b) :
    (rs.foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (b*(b+1):ℕ)) 1) ≠ 1 := by
  let _ : Fact (Nat.Prime 83) := ⟨by decide⟩
  let q : ℕ := 83 ^ e
  have hq : 0 < q := by unfold q; positivity
  have zero : (q:ZMod 83) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 83 he.ne')
  change b = 3*q ∨ b+1 = 3*q at form
  have hb : 0 < b := by omega
  have hn : 0 < b*(b+1) := by positivity
  have tiny : 5*q ≤ b*(b+1) := by nlinarith [show 2*q ≤ b by omega]
  have counts := runCounts rs
  have w := weights rs q
  have short (r : ℕ) (mem : r ∈ rs) : r < 3*q := by
    have := counts.2 r mem
    omega
  have budget : (rs.map fun r => r / q).sum ≤ 4 := by
    have ht : (rs.foldr (fun r (t : ℕ × ℕ) => (t.2 + r, t.1)) (0, 0)).1 / q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    dsimp only at w
    rw [bal] at ht w
    omega
  intro ret
  rcases form with f|f
  · have eqn : b*(b+1) = 83^e * (3*(b+1)) := by change b = 3*83^e at f; rw [f]; ring
    have eqm : ((3*(b+1):ℕ):ZMod 83) = ((3:ℤ):ZMod 83) := by
      rw [f]; push_cast; rw [zero]; ring
    have aux := ret
    rw [eqn] at aux
    obtain ⟨tail,ht⟩ := project_end q hq rs ne pos short budget
      (shadow_eq 83 e (3*(b+1)) (by positivity) 3 eqm rs pos aux)
    rw [ht,four_swap] at bal small
    rw [ht] at ret
    exact (balanced_four _ q hn hq tiny tail (by omega) (by omega)).2 ret
  · have eqn : b*(b+1) = 83^e * (3*b) := by
      change b+1 = 3*83^e at f
      rw [f]; ring
    have eqm : ((3*b:ℕ):ZMod 83) = ((-3:ℤ):ZMod 83) := by
      have h := congrArg (fun i : ℕ => (i:ZMod 83)) f
      push_cast at h ⊢
      rw [zero] at h
      linear_combination 3*h
    have aux := ret
    rw [eqn] at aux
    obtain ⟨tail,ht⟩ := marked_table q hq rs ne pos short budget
      (shadow_eq 83 e (3*b) (by positivity) (-3) eqm rs pos aux)
    rw [ht] at bal small ret
    simp only [List.cons_append,List.nil_append,List.foldr_cons] at bal small
    exact (balanced_four _ q hn hq tiny tail (by omega) (by omega)).1 ret

/-- Some full prime power is missing from the endpoint product. -/
theorem absent_power (N d : ℕ) (hd : 0 < d) (h : d < N) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p^e ∣ N ∧ ¬ p^(e+1) ∣ N ∧ ¬ p^e ∣ d := by
  have bad := Nat.not_dvd_of_pos_of_lt hd h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at bad
  push Not at bad
  obtain ⟨p,k,hp,hk,no⟩ := bad
  have hn : N ≠ 0 := by omega
  have le := (hp.pow_dvd_iff_le_factorization hn).mp hk
  have kn : k ≠ 0 := by
    intro e
    rw [e,pow_zero] at no
    exact no (one_dvd _)
  exact ⟨p,N.factorization p,hp,by omega,Nat.ordProj_dvd N p,
    fun dv => by have := (hp.pow_dvd_iff_le_factorization hn).mp dv; omega,
    fun dv => no (dvd_trans (pow_dvd_pow p le) dv)⟩

/-- Between two low endpoints, isolated multiples of q with no extra
factor p preserve a nonzero first coordinate after reduction. -/
theorem isolated (p q d : ℕ) [Fact p.Prime] (_hp : 0 < q)
    (hd : ¬ q ∣ d) (j : ℤ) (ms : List ℕ)
    (single : ∀ r ∈ ms, ¬ q*p ∣ r)
    (pairs : ¬ ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ q ∣ u ∧ q ∣ v) :
    let z := ((ms ++ [d]).foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if q ∣ r then ((↑(r / (q:ℕ)):ℤ)*z.1+(j)*z.2, (j)*z.1) else (z.1,0)) (1,1))
    (z.1:ZMod p) ≠ 0 ∧ ((¬ q ∣ ms.headD d) → z.2 = 0) := by
  induction ms with
  | nil => simp [hd]
  | cons a ms ih =>
    have one (r : ℕ) (hr : r ∈ ms) := single r (by simp [hr])
    have many : ¬ ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ q ∣ u ∧ q ∣ v := by
      rintro ⟨l,r,u,v,e,hu,hv⟩
      exact pairs ⟨a::l,r,u,v,by simp [e],hu,hv⟩
    obtain ⟨nz,low⟩ := ih one many
    simp only [List.cons_append,List.foldr_cons,List.headD_cons]
    by_cases high : q ∣ a
    · have notNext : ¬ q ∣ ms.headD d := by
        cases ms with
        | nil => exact hd
        | cons v vs => exact fun h => pairs ⟨[],vs,a,v,rfl,high,h⟩
      have na : ¬ p ∣ a/q := by
        intro h
        apply single a (by simp)
        exact (mul_dvd_mul_left q h).trans (dvd_of_eq (Nat.mul_div_cancel' high))
      have unit : ((↑(a/q):ℤ):ZMod p) ≠ 0 := by
        rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
        exact na
      rw [if_pos high]
      refine ⟨?_,fun h => (h high).elim⟩
      dsimp only
      rw [low notNext,mul_zero,add_zero,Int.cast_mul]
      exact mul_ne_zero unit nz
    · rw [if_neg high]
      exact ⟨nz,fun _ => rfl⟩

/-- This works for every missing endpoint prime power, even for
non-pronic bases. The two alternatives concern only interior runs. -/
theorem obstruction (p e N a d : ℕ) (hp : p.Prime) (hn : 0 < N)
    (hdiv : p^e ∣ N) (avoid : ¬ p^e ∣ a*d)
    (ms : List ℕ) (pos : ∀ r ∈ a::(ms ++ [d]), 0 < r)
    (ret : ((a::(ms ++ [d])).foldr (fun (r : ℕ) (z : ℚ) => z⁻¹ + r / (N:ℕ)) 1) = 1) :
    (∃ r ∈ ms, p^(e+1) ∣ r) ∨
      ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ p^e ∣ u ∧ p^e ∣ v := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm := Nat.pos_of_mul_pos_left hn
  have hq := Nat.pos_of_mul_pos_right hn
  let _ : Fact p.Prime := ⟨hp⟩
  have s := shadow_eq p e m hm m (by simp) _ pos ret
  have ha : ¬ p^e ∣ a := fun h => avoid (dvd_mul_of_dvd_left h _)
  have hd : ¬ p^e ∣ d := fun h => avoid (dvd_mul_of_dvd_right h _)
  simp only [List.foldr_cons,if_neg ha,Int.cast_zero] at s
  by_contra! h
  obtain ⟨single,pairs⟩ := h
  have none : ¬ ∃ (l r : List ℕ) (u v : ℕ), ms = l ++ u::v::r ∧ p^e ∣ u ∧ p^e ∣ v := by
    rintro ⟨l,r,u,v,eq,hu,hv⟩
    exact pairs l r u v eq hu hv
  exact (isolated p (p^e) d hq hd m ms (by simpa only [pow_succ] using single) none).1 s

theorem main : H1 → H2 → OMA.R_oeis_a256174_R1_H2_R1.H2 := by
  intro h₁ h₂ b hb factors old rs len pos
  dsimp only
  intro bal small ret
  have ne : rs ≠ [] := by intro h; simp [h] at len
  have refined (p e : ℕ) (hp : p.Prime) (he : 0 < e)
      (f : b = 3*p^e ∨ b+1 = 3*p^e) : p ∣ 1059118675701801114400 ∧ p ≠ 83 := by
    refine ⟨old p e hp he f,?_⟩
    rintro rfl
    exact at83 b e he f rs ne pos bal small ret
  obtain ⟨a,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
  have hy : ys ≠ [] := by rintro rfl; simp at len
  have decomp : ∃ (ms : List ℕ) (d : ℕ), ys = ms ++ [d] :=
    ⟨ys.dropLast,ys.getLast hy,(List.dropLast_append_getLast hy).symm⟩
  obtain ⟨ms,d,rfl⟩ := decomp
  let w := a :: (ms ++ [d])
  let n := b*(b+1)
  have ml : 3 ≤ ms.length := by simp at len; omega
  have size := runCounts w
  have ha : a < b := by
    have := size.2 a (by simp [w])
    unfold w at this
    omega
  have hd : d < b := by
    have := size.2 d (by simp [w])
    unfold w at this
    omega
  have ap := pos a (by simp)
  have dp := pos d (by simp)
  have hn : 0 < n := by unfold n; positivity
  have lt : a*d < n :=
    Nat.mul_lt_mul_of_lt_of_lt ha (lt_trans hd (Nat.lt_succ_self b))
  let missing := fun p e : ℕ =>
    p.Prime ∧ 0 < e ∧ p^e ∣ n ∧ ¬ p^(e+1) ∣ n ∧ ¬ p^e ∣ a*d
  have ex : ∃ p e, missing p e := absent_power n (a*d) (by positivity) lt
  have modular (p e m : ℕ) (hp : p.Prime) (prod : n = p^e*m) :
      let z := (w.foldr (fun (r : ℕ) (z : ℤ × ℤ) =>
        if p^e ∣ r then ((↑(r / (p^e:ℕ)):ℤ)*z.1+((m:ℤ))*z.2, ((m:ℤ))*z.1) else (z.1,0)) (1,1))
      (z.1:ZMod p) = (z.2:ZMod p) := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hm := Nat.pos_of_mul_pos_left (show 0 < p^e*m by rw [← prod]; exact hn)
    apply shadow_eq p e m hm _ (by simp) w pos
    rw [← prod]
    exact ret
  by_cases h : ∃ p e, missing p e ∧ ∃ r ∈ ms, p^(e+1) ∣ r
  · exact h₁ b hb factors refined a d ms ml pos bal small modular h ret
  · apply h₂ b hb factors refined a d ms ml pos bal small modular ex _ ret
    intro p e bad
    have none : ¬ ∃ r ∈ ms, p^(e+1) ∣ r := fun g => h ⟨p,e,bad,g⟩
    exact ⟨fun r hr hdiv => none ⟨r,hr,hdiv⟩,
      (obstruction p e n a d bad.1 hn bad.2.2.1 bad.2.2.2.2 ms pos ret).resolve_left none⟩

end OMA.R_oeis_a256174_R1_H2_R1_H2_R2
